/*
 * battery_tray.c - Modern battery percentage tray indicator
 *
 * - Reads /sys/class/power_supply directly (no upower / no daemon).
 * - Draws its own live tray icon (medium dark blue, shows the percentage).
 * - Draws its own toast notifications (no notification daemon needed) at
 *   50% (medium), 20% (low), 8% (critical) and when the charger is
 *   plugged in / unplugged.
 * - Estimates the time left until empty (discharging) or full (charging).
 *
 * Time estimate method:
 *   remaining energy / smoothed power draw, where
 *   - energy and power come from energy_now/power_now (uWh/uW) or, if the
 *     driver exposes charge instead, charge_now/current_now (uAh/uA);
 *   - the instantaneous draw is smoothed with a time-based exponential
 *     moving average (EMA_TAU_S) so brief CPU spikes don't make the
 *     number jump around, while real load changes still show up quickly;
 *   - if the driver reports no usable power/current, the draw is derived
 *     from how fast the stored energy changed over the last few minutes;
 *   - "remaining" uses the battery's real full capacity (energy_full), not
 *     the design capacity, so a worn battery is handled correctly;
 *   - when charging, the last part (above TAPER_START) is slowed down to
 *     model the constant-voltage taper that Li-ion chargers use.
 *   The estimator resets whenever the charge/discharge state changes.
 *
 * Build:
 *   gcc -O2 -Wall battery_tray.c -o battery_tray $(pkg-config --cflags --libs gtk+-3.0) -lm
 *
 * Needs a system tray that supports the classic XEmbed tray protocol
 * (XFCE, MATE, LXQt, Cinnamon, i3bar/polybar tray, KDE, ...). On GNOME
 * install a tray extension.
 */

#include <gtk/gtk.h>
#include <dirent.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define POLL_SECONDS   2
#define LEVEL_MEDIUM   50
#define LEVEL_LOW      20
#define LEVEL_CRITICAL 8
#define TOAST_MS       6000
#define TOAST_W        340
#define TOAST_H        78
#define TOAST_GAP      10

/* Time-estimate tuning */
#define EMA_TAU_S      60.0    /* smoothing time constant for the draw        */
#define HIST_WINDOW_S  300     /* history used when the driver gives no rate  */
#define HIST_MIN_S     90      /* min span of history before it is trusted    */
#define MAX_HIST       200
#define SETTLE_S       30      /* show "(estimating)" for this long           */
#define TAPER_START    0.80    /* charging slows down above this fraction     */
#define TAPER_FACTOR   0.50    /* average charge rate in that last stretch    */
#define MAX_HOURS      99.0

/* Palette: medium dark blue */
#define BLUE_R 0.106
#define BLUE_G 0.310
#define BLUE_B 0.612

typedef enum { T_INFO, T_MEDIUM, T_LOW, T_CRITICAL } ToastKind;

static GtkStatusIcon *tray = NULL;
static char bat_path[512] = "";
static char ac_paths[8][512];
static int  ac_count = 0;

static int  icon_size = 24;
static int  cur_pct = -1;
static gboolean cur_plugged = FALSE;
static char cur_status[32] = "Unknown";

static gboolean first_run = TRUE;
static gboolean last_plugged = FALSE;
static gboolean n50 = FALSE, n20 = FALSE, n8 = FALSE;
static int active_toasts = 0;

/* Energy readings (uWh or uAh - the unit cancels out in the estimate) */
static double g_now  = -1;     /* energy/charge now        */
static double g_full = -1;     /* energy/charge when full  */
static double g_rate = -1;     /* power/current, absolute  */

/* Estimator state */
static int      est_dir = 0;            /* -1 discharging, +1 charging, 0 none */
static gboolean ema_valid = FALSE;
static double   ema_rate = 0;
static gint64   ema_t = 0;
static gint64   est_start = 0;
static double   est_secs = -1;          /* <0 = unknown */
static gint64   h_t[MAX_HIST];
static double   h_e[MAX_HIST];
static int      h_n = 0;

/* ---------- sysfs helpers ---------- */

static gboolean read_line(const char *path, char *out, size_t n)
{
    FILE *f = fopen(path, "r");
    if (!f) return FALSE;
    if (!fgets(out, (int)n, f)) { fclose(f); return FALSE; }
    fclose(f);
    out[strcspn(out, "\r\n")] = 0;
    return TRUE;
}

static gboolean read_double(const char *dir, const char *file, double *v)
{
    char p[600], buf[64];
    snprintf(p, sizeof p, "%s/%s", dir, file);
    if (!read_line(p, buf, sizeof buf)) return FALSE;
    *v = atof(buf);
    return TRUE;
}

static void find_supplies(void)
{
    const char *base = "/sys/class/power_supply";
    DIR *d = opendir(base);
    struct dirent *e;
    if (!d) return;

    while ((e = readdir(d))) {
        char p[512], type[64], scope[64];
        if (e->d_name[0] == '.') continue;

        snprintf(p, sizeof p, "%s/%s/type", base, e->d_name);
        if (!read_line(p, type, sizeof type)) continue;

        if (!strcmp(type, "Battery")) {
            snprintf(p, sizeof p, "%s/%s/scope", base, e->d_name);
            if (read_line(p, scope, sizeof scope) && !strcmp(scope, "Device"))
                continue;               /* skip mouse / keyboard batteries */
            if (!bat_path[0])
                snprintf(bat_path, sizeof bat_path, "%s/%s", base, e->d_name);
        } else if (!strcmp(type, "Mains") && ac_count < 8) {
            snprintf(ac_paths[ac_count++], 512, "%s/%s/online", base, e->d_name);
        }
    }
    closedir(d);
}

static gboolean read_battery(int *pct, gboolean *plugged, char *status, size_t sn)
{
    char p[600], buf[64];

    if (!bat_path[0]) return FALSE;

    snprintf(p, sizeof p, "%s/capacity", bat_path);
    if (!read_line(p, buf, sizeof buf)) return FALSE;
    *pct = atoi(buf);
    if (*pct < 0) *pct = 0;
    if (*pct > 100) *pct = 100;

    snprintf(p, sizeof p, "%s/status", bat_path);
    if (!read_line(p, status, sn)) snprintf(status, sn, "Unknown");

    if (ac_count > 0) {
        *plugged = FALSE;
        for (int i = 0; i < ac_count; i++)
            if (read_line(ac_paths[i], buf, sizeof buf) && atoi(buf) == 1)
                *plugged = TRUE;
    } else {
        *plugged = strcmp(status, "Discharging") != 0;
    }
    return TRUE;
}

/* Read stored energy, full capacity and current draw. Prefers the
 * energy_* files; falls back to charge_* (current based) files. */
static void read_energy(void)
{
    double v;
    g_now = g_full = g_rate = -1;

    if (read_double(bat_path, "energy_now", &g_now) &&
        read_double(bat_path, "energy_full", &g_full)) {
        if (read_double(bat_path, "power_now", &v)) g_rate = fabs(v);
    } else if (read_double(bat_path, "charge_now", &g_now) &&
               read_double(bat_path, "charge_full", &g_full)) {
        if (read_double(bat_path, "current_now", &v)) g_rate = fabs(v);
    } else {
        g_now = g_full = -1;
    }
    if (g_full <= 0) g_now = g_full = -1;
}

/* ---------- time-left estimation ---------- */

static void hist_drop_first(void)
{
    memmove(h_t, h_t + 1, (size_t)(h_n - 1) * sizeof h_t[0]);
    memmove(h_e, h_e + 1, (size_t)(h_n - 1) * sizeof h_e[0]);
    h_n--;
}

static void estimator_reset(int dir, gint64 t)
{
    est_dir = dir;
    ema_valid = FALSE;
    ema_rate = 0;
    h_n = 0;
    est_start = t;
    est_secs = -1;
}

static void update_estimate(const char *status)
{
    gint64 t = g_get_monotonic_time();
    int dir = !strcmp(status, "Discharging") ? -1 :
              !strcmp(status, "Charging")    ?  1 : 0;

    if (dir != est_dir || est_start == 0)
        estimator_reset(dir, t);

    est_secs = -1;
    if (dir == 0 || g_now < 0) return;

    /* Keep a short history of stored energy */
    if (h_n == 0 || t - h_t[h_n - 1] >= 1000000) {
        if (h_n == MAX_HIST) hist_drop_first();
        h_t[h_n] = t;
        h_e[h_n] = g_now;
        h_n++;
    }
    while (h_n > 1 && t - h_t[0] > (gint64)HIST_WINDOW_S * 1000000)
        hist_drop_first();

    /* Instantaneous draw: driver value, else derived from energy change */
    double inst = -1;
    if (g_rate > 0) {
        inst = g_rate;
    } else if (h_n >= 2) {
        double dt = (h_t[h_n - 1] - h_t[0]) / 1e6;
        double dE = h_e[h_n - 1] - h_e[0];
        if (dt >= HIST_MIN_S && ((dir < 0 && dE < 0) || (dir > 0 && dE > 0)))
            inst = fabs(dE) / (dt / 3600.0);
    }
    if (inst <= 0) return;

    /* Time-based EMA, so the smoothing doesn't depend on the poll rate */
    if (!ema_valid) {
        ema_rate = inst;
        ema_valid = TRUE;
    } else {
        double dt = (t - ema_t) / 1e6;
        double alpha = 1.0 - exp(-dt / EMA_TAU_S);
        ema_rate += alpha * (inst - ema_rate);
    }
    ema_t = t;
    if (ema_rate <= 0) return;

    double hours;
    if (dir < 0) {
        hours = g_now / ema_rate;
    } else {
        double e80 = TAPER_START * g_full;
        if (g_now < e80)
            hours = (e80 - g_now) / ema_rate +
                    (g_full - e80) / (ema_rate * TAPER_FACTOR);
        else
            hours = (g_full - g_now) / ema_rate;
        if (hours < 0) hours = 0;
    }

    if (hours > MAX_HOURS) return;
    est_secs = hours * 3600.0;
}

static void fmt_duration(double secs, char *out, size_t n)
{
    int min = (int)(secs / 60.0 + 0.5);
    if (min < 1)       snprintf(out, n, "less than 1 min");
    else if (min < 60) snprintf(out, n, "%d min", min);
    else               snprintf(out, n, "%d h %02d min", min / 60, min % 60);
}

/* Human readable line, e.g. "2 h 14 min remaining". Empty if not applicable. */
static void time_text(char *out, size_t n)
{
    char d[48];
    out[0] = 0;

    if (!strcmp(cur_status, "Full")) { snprintf(out, n, "Fully charged"); return; }
    if (est_dir == 0) return;

    if (est_secs < 0) { snprintf(out, n, "Calculating time %s...",
                                 est_dir < 0 ? "remaining" : "to full"); return; }

    fmt_duration(est_secs, d, sizeof d);
    gboolean settling = (g_get_monotonic_time() - est_start) < (gint64)SETTLE_S * 1000000;
    snprintf(out, n, "%s%s %s%s",
             settling ? "~" : "", d,
             est_dir < 0 ? "remaining" : "until full",
             settling ? " (estimating)" : "");
}

/* Appends " (about X left)" to a toast body when discharging. */
static void append_time_left(char *body, size_t n)
{
    char d[48];
    size_t len = strlen(body);
    if (est_dir >= 0 || est_secs < 0 || len >= n) return;
    fmt_duration(est_secs, d, sizeof d);
    snprintf(body + len, n - len, " (about %s left)", d);
}

/* ---------- tray icon rendering ---------- */

static void rounded_rect(cairo_t *cr, double x, double y, double w, double h, double r)
{
    cairo_new_sub_path(cr);
    cairo_arc(cr, x + w - r, y + r,     r, -G_PI / 2, 0);
    cairo_arc(cr, x + w - r, y + h - r, r, 0, G_PI / 2);
    cairo_arc(cr, x + r,     y + h - r, r, G_PI / 2, G_PI);
    cairo_arc(cr, x + r,     y + r,     r, G_PI, 3 * G_PI / 2);
    cairo_close_path(cr);
}

static GdkPixbuf *render_icon(int size, int pct, gboolean plugged)
{
    cairo_surface_t *s = cairo_image_surface_create(CAIRO_FORMAT_ARGB32, size, size);
    cairo_t *cr = cairo_create(s);
    char txt[8];
    double r = BLUE_R, g = BLUE_G, b = BLUE_B;

    if (!plugged && pct <= LEVEL_CRITICAL)      { r = 0.72; g = 0.15; b = 0.20; }
    else if (!plugged && pct <= LEVEL_LOW)      { r = 0.80; g = 0.42; b = 0.10; }

    /* Background tile with a subtle vertical gradient */
    cairo_pattern_t *grad = cairo_pattern_create_linear(0, 0, 0, size);
    cairo_pattern_add_color_stop_rgb(grad, 0, r * 1.25 > 1 ? 1 : r * 1.25,
                                              g * 1.25 > 1 ? 1 : g * 1.25,
                                              b * 1.25 > 1 ? 1 : b * 1.25);
    cairo_pattern_add_color_stop_rgb(grad, 1, r * 0.80, g * 0.80, b * 0.80);
    rounded_rect(cr, 0.5, 0.5, size - 1, size - 1, size * 0.24);
    cairo_set_source(cr, grad);
    cairo_fill(cr);
    cairo_pattern_destroy(grad);

    /* Level bar along the bottom */
    double pad = size * 0.14;
    double bh  = size * 0.11;
    double bw  = size - 2 * pad;
    double by  = size - pad - bh + size * 0.02;
    cairo_set_source_rgba(cr, 1, 1, 1, 0.25);
    rounded_rect(cr, pad, by, bw, bh, bh / 2);
    cairo_fill(cr);
    if (plugged) cairo_set_source_rgb(cr, 0.40, 0.95, 0.60);
    else         cairo_set_source_rgb(cr, 1, 1, 1);
    if (pct > 0) {
        double fw = bw * pct / 100.0;
        if (fw < bh) fw = bh;
        rounded_rect(cr, pad, by, fw, bh, bh / 2);
        cairo_fill(cr);
    }

    /* Percentage text */
    snprintf(txt, sizeof txt, "%d", pct);
    cairo_select_font_face(cr, "Sans", CAIRO_FONT_SLANT_NORMAL, CAIRO_FONT_WEIGHT_BOLD);
    cairo_set_font_size(cr, size * (pct >= 100 ? 0.44 : 0.58));
    cairo_text_extents_t ex;
    cairo_text_extents(cr, txt, &ex);
    double tx = (size - ex.width) / 2 - ex.x_bearing;
    double avail = by - size * 0.04;
    double ty = (avail - ex.height) / 2 - ex.y_bearing + size * 0.04;
    cairo_set_source_rgb(cr, 1, 1, 1);
    cairo_move_to(cr, tx, ty);
    cairo_show_text(cr, txt);

    cairo_destroy(cr);
    GdkPixbuf *pb = gdk_pixbuf_get_from_surface(s, 0, 0, size, size);
    cairo_surface_destroy(s);
    return pb;
}

static void refresh_tray(void)
{
    if (!tray || cur_pct < 0) return;

    GdkPixbuf *pb = render_icon(icon_size, cur_pct, cur_plugged);
    gtk_status_icon_set_from_pixbuf(tray, pb);
    g_object_unref(pb);

    char tl[96], tip[256];
    time_text(tl, sizeof tl);
    snprintf(tip, sizeof tip, "Battery: %d%%\n%s%s%s%s", cur_pct, cur_status,
             cur_plugged ? " (AC connected)" : "",
             tl[0] ? "\n" : "", tl);
    gtk_status_icon_set_tooltip_text(tray, tip);
}

/* ---------- toast notifications (no daemon) ---------- */

static gboolean toast_close(gpointer w)
{
    if (GTK_IS_WIDGET(w)) gtk_widget_destroy(GTK_WIDGET(w));
    return G_SOURCE_REMOVE;
}

static gboolean toast_click(GtkWidget *w, GdkEventButton *ev, gpointer data)
{
    (void)ev; (void)data;
    gtk_widget_destroy(w);
    return TRUE;
}

static void toast_destroyed(GtkWidget *w, gpointer data)
{
    (void)w; (void)data;
    if (active_toasts > 0) active_toasts--;
}

static void install_css(void)
{
    static gboolean done = FALSE;
    if (done) return;
    done = TRUE;

    GtkCssProvider *css = gtk_css_provider_new();
    gtk_css_provider_load_from_data(css,
        "window.toast { background-color: rgba(18,32,64,0.96);"
        "  border-radius: 14px; border: 1px solid rgba(255,255,255,0.10); }"
        "window.toast box.card { padding: 12px 16px; }"
        "window.toast label.icon { font-size: 26px; color: #ffffff;"
        "  background-color: #1b4f9c; border-radius: 12px; padding: 6px 10px; }"
        "window.toast.medium label.icon { background-color: #2f6fd0; }"
        "window.toast.low label.icon { background-color: #cc6a1a; }"
        "window.toast.critical label.icon { background-color: #b82633; }"
        "window.toast label.title { color: #ffffff; font-weight: 700; font-size: 14px; }"
        "window.toast label.body { color: #b9c8e6; font-size: 12px; }",
        -1, NULL);
    gtk_style_context_add_provider_for_screen(gdk_screen_get_default(),
        GTK_STYLE_PROVIDER(css), GTK_STYLE_PROVIDER_PRIORITY_APPLICATION);
    g_object_unref(css);
}

static void show_toast(ToastKind kind, const char *title, const char *body)
{
    install_css();

    GtkWidget *win = gtk_window_new(GTK_WINDOW_TOPLEVEL);
    GtkStyleContext *sc = gtk_widget_get_style_context(win);
    gtk_style_context_add_class(sc, "toast");
    gtk_style_context_add_class(sc, kind == T_MEDIUM ? "medium" :
                                    kind == T_LOW ? "low" :
                                    kind == T_CRITICAL ? "critical" : "info");

    gtk_window_set_decorated(GTK_WINDOW(win), FALSE);
    gtk_window_set_skip_taskbar_hint(GTK_WINDOW(win), TRUE);
    gtk_window_set_skip_pager_hint(GTK_WINDOW(win), TRUE);
    gtk_window_set_keep_above(GTK_WINDOW(win), TRUE);
    gtk_window_set_accept_focus(GTK_WINDOW(win), FALSE);
    gtk_window_set_focus_on_map(GTK_WINDOW(win), FALSE);
    gtk_window_set_type_hint(GTK_WINDOW(win), GDK_WINDOW_TYPE_HINT_NOTIFICATION);
    gtk_window_set_resizable(GTK_WINDOW(win), FALSE);
    gtk_window_set_default_size(GTK_WINDOW(win), TOAST_W, TOAST_H);
    gtk_widget_set_app_paintable(win, TRUE);

    GdkScreen *scr = gtk_widget_get_screen(win);
    GdkVisual *vis = gdk_screen_get_rgba_visual(scr);
    if (vis) gtk_widget_set_visual(win, vis);

    GtkWidget *card = gtk_box_new(GTK_ORIENTATION_HORIZONTAL, 14);
    gtk_style_context_add_class(gtk_widget_get_style_context(card), "card");

    const char *glyph = kind == T_CRITICAL ? "!" : kind == T_LOW ? "!" : "\xE2\x9A\xA1";
    if (kind == T_MEDIUM) glyph = "\xE2\x97\x90";
    GtkWidget *icon = gtk_label_new(glyph);
    gtk_style_context_add_class(gtk_widget_get_style_context(icon), "icon");
    gtk_widget_set_valign(icon, GTK_ALIGN_CENTER);

    GtkWidget *vb = gtk_box_new(GTK_ORIENTATION_VERTICAL, 2);
    GtkWidget *lt = gtk_label_new(title);
    GtkWidget *lb = gtk_label_new(body);
    gtk_style_context_add_class(gtk_widget_get_style_context(lt), "title");
    gtk_style_context_add_class(gtk_widget_get_style_context(lb), "body");
    gtk_label_set_xalign(GTK_LABEL(lt), 0);
    gtk_label_set_xalign(GTK_LABEL(lb), 0);
    gtk_label_set_line_wrap(GTK_LABEL(lb), TRUE);
    gtk_label_set_max_width_chars(GTK_LABEL(lb), 40);
    gtk_box_pack_start(GTK_BOX(vb), lt, FALSE, FALSE, 0);
    gtk_box_pack_start(GTK_BOX(vb), lb, FALSE, FALSE, 0);
    gtk_widget_set_valign(vb, GTK_ALIGN_CENTER);

    gtk_box_pack_start(GTK_BOX(card), icon, FALSE, FALSE, 0);
    gtk_box_pack_start(GTK_BOX(card), vb, TRUE, TRUE, 0);
    gtk_container_add(GTK_CONTAINER(win), card);

    gtk_widget_add_events(win, GDK_BUTTON_PRESS_MASK);
    g_signal_connect(win, "button-press-event", G_CALLBACK(toast_click), NULL);
    g_signal_connect(win, "destroy", G_CALLBACK(toast_destroyed), NULL);

    /* Top-right of the primary monitor, stacked */
    GdkDisplay *dpy = gdk_display_get_default();
    GdkMonitor *mon = gdk_display_get_primary_monitor(dpy);
    if (!mon) mon = gdk_display_get_monitor(dpy, 0);
    GdkRectangle wa;
    gdk_monitor_get_workarea(mon, &wa);
    gtk_window_move(GTK_WINDOW(win),
                    wa.x + wa.width - TOAST_W - 16,
                    wa.y + 16 + active_toasts * (TOAST_H + TOAST_GAP));
    active_toasts++;

    gtk_widget_show_all(win);
    g_timeout_add(kind == T_CRITICAL ? TOAST_MS * 2 : TOAST_MS, toast_close, win);
}

/* ---------- main logic ---------- */

static gboolean update(gpointer data)
{
    (void)data;
    int pct; gboolean plugged; char status[32];
    char body[160];

    if (!read_battery(&pct, &plugged, status, sizeof status))
        return G_SOURCE_CONTINUE;

    cur_pct = pct;
    cur_plugged = plugged;
    snprintf(cur_status, sizeof cur_status, "%s", status);

    read_energy();
    update_estimate(status);

    /* Plug / unplug events */
    if (!first_run && plugged != last_plugged) {
        snprintf(body, sizeof body, "Battery at %d%%", pct);
        if (plugged) show_toast(T_INFO, "Charger connected", body);
        else         show_toast(T_INFO, "Charger disconnected", body);
    }

    /* Re-arm thresholds */
    if (pct > LEVEL_MEDIUM)   n50 = FALSE;
    if (pct > LEVEL_LOW)      n20 = FALSE;
    if (pct > LEVEL_CRITICAL) n8  = FALSE;
    if (plugged) {          /* don't alert for levels we're already below */
        n50 = pct <= LEVEL_MEDIUM;
        n20 = pct <= LEVEL_LOW;
        n8  = pct <= LEVEL_CRITICAL;
    }

    /* Level alerts (only while discharging) */
    if (!plugged) {
        if (pct <= LEVEL_CRITICAL && !n8) {
            n8 = n20 = n50 = TRUE;
            snprintf(body, sizeof body, "%d%% left - plug in the charger now!", pct);
            append_time_left(body, sizeof body);
            show_toast(T_CRITICAL, "Battery critical", body);
        } else if (pct <= LEVEL_LOW && !n20) {
            n20 = n50 = TRUE;
            snprintf(body, sizeof body, "%d%% remaining - please connect the charger", pct);
            append_time_left(body, sizeof body);
            show_toast(T_LOW, "Battery low", body);
        } else if (pct <= LEVEL_MEDIUM && !n50) {
            n50 = TRUE;
            snprintf(body, sizeof body, "%d%% remaining", pct);
            append_time_left(body, sizeof body);
            show_toast(T_MEDIUM, "Battery at half", body);
        }
    }

    last_plugged = plugged;
    first_run = FALSE;
    refresh_tray();
    return G_SOURCE_CONTINUE;
}

static gboolean on_size_changed(GtkStatusIcon *si, gint size, gpointer data)
{
    (void)si; (void)data;
    icon_size = size > 8 ? size : 24;
    refresh_tray();
    return TRUE;
}

static void on_popup_menu(GtkStatusIcon *si, guint button, guint time, gpointer data)
{
    (void)data;
    char line[128], tl[96];
    GtkWidget *menu = gtk_menu_new();

    snprintf(line, sizeof line, "Battery: %d%%  -  %s", cur_pct, cur_status);
    GtkWidget *info = gtk_menu_item_new_with_label(line);
    gtk_widget_set_sensitive(info, FALSE);
    gtk_menu_shell_append(GTK_MENU_SHELL(menu), info);

    time_text(tl, sizeof tl);
    if (tl[0]) {
        GtkWidget *tm = gtk_menu_item_new_with_label(tl);
        gtk_widget_set_sensitive(tm, FALSE);
        gtk_menu_shell_append(GTK_MENU_SHELL(menu), tm);
    }
    gtk_menu_shell_append(GTK_MENU_SHELL(menu), gtk_separator_menu_item_new());

    GtkWidget *quit = gtk_menu_item_new_with_label("Quit");
    g_signal_connect(quit, "activate", G_CALLBACK(gtk_main_quit), NULL);
    gtk_menu_shell_append(GTK_MENU_SHELL(menu), quit);

    gtk_widget_show_all(menu);
    gtk_menu_popup(GTK_MENU(menu), NULL, NULL, gtk_status_icon_position_menu,
                   si, button, time);
}

static void on_activate(GtkStatusIcon *si, gpointer data)
{
    (void)si; (void)data;
    char body[160], tl[96], title[64];
    time_text(tl, sizeof tl);
    snprintf(body, sizeof body, "%s%s%s%s", cur_status,
             cur_plugged ? " - AC connected" : "",
             tl[0] ? "\n" : "", tl);
    snprintf(title, sizeof title, "Battery %d%%", cur_pct);
    show_toast(T_INFO, title, body);
}

int main(int argc, char **argv)
{
    gtk_init(&argc, &argv);

    find_supplies();
    if (!bat_path[0]) {
        fprintf(stderr, "battery_tray: no battery found in /sys/class/power_supply\n");
        return 1;
    }

    tray = gtk_status_icon_new();
    g_signal_connect(tray, "size-changed", G_CALLBACK(on_size_changed), NULL);
    g_signal_connect(tray, "popup-menu", G_CALLBACK(on_popup_menu), NULL);
    g_signal_connect(tray, "activate", G_CALLBACK(on_activate), NULL);
    gtk_status_icon_set_title(tray, "Battery");
    gtk_status_icon_set_visible(tray, TRUE);

    update(NULL);
    g_timeout_add_seconds(POLL_SECONDS, update, NULL);

    gtk_main();
    return 0;
}
