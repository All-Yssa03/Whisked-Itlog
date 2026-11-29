import tkinter as tk
from tkinter import ttk, messagebox
from collections import deque

def merge_timeline(timeline):
    """Merge adjacent slices that belong to the same process (or idle)."""
    merged = []
    for pid, s, e in timeline:
        if merged and merged[-1][0] == pid and merged[-1][2] == s:
            merged[-1] = (pid, merged[-1][1], e)
        else:
            merged.append((pid, s, e))
    return merged


def build_metrics(procs, completion, first_start):
    """Return a list of per-process metric dicts (in input order)."""
    rows = []
    for p in procs:
        ct = completion[p["pid"]]
        tat = ct - p["at"]
        wt = tat - p["bt"]
        rt = first_start[p["pid"]] - p["at"]
        rows.append({"pid": p["pid"], "at": p["at"], "bt": p["bt"],
                     "ct": ct, "tat": tat, "wt": wt, "rt": rt})
    return rows

def averages(rows):
    n = len(rows)
    return {k: sum(r[k] for r in rows) / n for k in ("ct", "tat", "wt", "rt")}

def count_context_switches(timeline):
    seq = [pid for pid, _, _ in timeline if pid is not None]
    return sum(1 for i in range(1, len(seq)) if seq[i] != seq[i - 1])

def fcfs(procs):
    order = sorted(procs, key=lambda p: (p["at"], p["order"]))
    t, timeline, comp, first = 0, [], {}, {}
    for p in order:
        if t < p["at"]:
            timeline.append((None, t, p["at"]))
            t = p["at"]
        first[p["pid"]] = t
        timeline.append((p["pid"], t, t + p["bt"]))
        t += p["bt"]
        comp[p["pid"]] = t
    return {"timeline": merge_timeline(timeline),
            "metrics": build_metrics(procs, comp, first), "rr_log": []}

def sjf(procs):
    """Non-preemptive Shortest Job First (ties: earlier arrival, then input order)."""
    remaining = list(procs)
    t, timeline, comp, first = 0, [], {}, {}
    while remaining:
        ready = [p for p in remaining if p["at"] <= t]
        if not ready:
            nxt = min(p["at"] for p in remaining)
            timeline.append((None, t, nxt))
            t = nxt
            continue
        p = min(ready, key=lambda x: (x["bt"], x["at"], x["order"]))
        first[p["pid"]] = t
        timeline.append((p["pid"], t, t + p["bt"]))
        t += p["bt"]
        comp[p["pid"]] = t
        remaining.remove(p)
    return {"timeline": merge_timeline(timeline),
            "metrics": build_metrics(procs, comp, first), "rr_log": []}

def srtf(procs):
    """Preemptive SJF (Shortest Remaining Time First)."""
    rem = {p["pid"]: p["bt"] for p in procs}
    t, timeline, comp, first = 0, [], {}, {}
    done = 0
    while done < len(procs):
        ready = [p for p in procs if p["at"] <= t and rem[p["pid"]] > 0]
        if not ready:
            nxt = min(p["at"] for p in procs if rem[p["pid"]] > 0)
            timeline.append((None, t, nxt))
            t = nxt
            continue
        p = min(ready, key=lambda x: (rem[x["pid"]], x["at"], x["order"]))
        pid = p["pid"]
        first.setdefault(pid, t)
        future = [q["at"] for q in procs if q["at"] > t]
        end = t + rem[pid]
        if future:
            end = min(end, min(future))      # re-evaluate at next arrival
        timeline.append((pid, t, end))
        rem[pid] -= end - t
        t = end
        if rem[pid] == 0:
            comp[pid] = t
            done += 1
    return {"timeline": merge_timeline(timeline),
            "metrics": build_metrics(procs, comp, first), "rr_log": []}

def round_robin(procs, quantum):
    """Round Robin. New arrivals are queued before the preempted process."""
    order = sorted(procs, key=lambda p: (p["at"], p["order"]))
    rem = {p["pid"]: p["bt"] for p in procs}
    t, idx, n = 0, 0, len(order)
    queue = deque()
    timeline, log, comp, first = [], [], {}, {}

    def admit(time):
        nonlocal idx
        while idx < n and order[idx]["at"] <= time:
            queue.append(order[idx]["pid"])
            idx += 1

    admit(t)
    step = 0
    while len(comp) < n:
        if not queue:
            nxt = order[idx]["at"]
            timeline.append((None, t, nxt))
            t = nxt
            admit(t)
            continue
        pid = queue.popleft()
        first.setdefault(pid, t)
        before = rem[pid]
        run = min(quantum, before)
        start = t
        t += run
        rem[pid] -= run
        timeline.append((pid, start, t))
        admit(t)                         # arrivals during/at end of the slice
        if rem[pid] > 0:
            queue.append(pid)
            status = "Preempted"
        else:
            comp[pid] = t
            status = "Completed"
        step += 1
        log.append({"step": step, "start": start, "end": t, "pid": pid,
                    "before": before, "run": run, "after": rem[pid],
                    "queue": " -> ".join(queue) if queue else "(empty)",
                    "status": status})
    return {"timeline": timeline,   # keep every quantum slice separate
            "metrics": build_metrics(procs, comp, first), "rr_log": log}
    
# GUI

PALETTE = ["#A78BFA", "#F4A6C1", "#6DD3CE", "#FFC078", "#8EC5FC",
           "#F6C8A8", "#B8E0A5", "#F29BC2", "#9D9FEF", "#F5D76E",
           "#80C7E8", "#C7A4F7"]
IDLE_COLOR = "#E9E4F2"
ALGOS = ["FCFS", "SJF (Non-Preemptive)", "SRTF (Preemptive)", "Round Robin"]
UNIT_PX = 34      # pixels per time unit in the Gantt chart


class SchedulerApp(tk.Tk):
    def __init__(self):
        super().__init__()
        self.title("CPU Scheduling Studio")
        self.geometry("1380x820")
        self.minsize(1120, 700)
        self.configure(bg="#F5F1FB")

        self.rows = []
        self.colors = {}
        self.tabs = {}

        self._setup_styles()

        header = tk.Frame(self, bg="#6C4AB6", height=86)
        header.pack(fill="x")
        header.pack_propagate(False)
        tk.Label(header, text="CPU SCHEDULING STUDIO", bg="#6C4AB6",
                 fg="#FFFFFF", font=("Segoe UI", 19, "bold")).pack(
                     side="left", padx=(26, 12), pady=(15, 0))
        tk.Label(header, text="OS PROCESS MANAGEMENT", bg="#8063C8",
                 fg="#FFF3C4", font=("Segoe UI", 9, "bold"),
                 padx=13, pady=7).pack(side="right", padx=24, pady=23)

        # Scrollable workspace: keeps the header visible while allowing the
        # input panel and results area to be reached on smaller screens.
        workspace = ttk.Frame(self, style="App.TFrame")
        workspace.pack(fill="both", expand=True)

        self.workspace_canvas = tk.Canvas(
            workspace, background="#F5F1FB", highlightthickness=0,
            borderwidth=0)
        workspace_scrollbar = ttk.Scrollbar(
            workspace, orient="vertical",
            command=self.workspace_canvas.yview)
        self.workspace_canvas.configure(
            yscrollcommand=workspace_scrollbar.set)

        workspace_scrollbar.pack(side="right", fill="y")
        self.workspace_canvas.pack(side="left", fill="both", expand=True)

        self.main_area = ttk.Frame(self.workspace_canvas, style="App.TFrame")
        self.workspace_window = self.workspace_canvas.create_window(
            (18, 16), window=self.main_area, anchor="nw")

        def update_scroll_region(event=None):
            self.workspace_canvas.configure(
                scrollregion=self.workspace_canvas.bbox("all"))

        def fit_workspace_width(event):
            self.workspace_canvas.itemconfigure(
                self.workspace_window, width=max(1, event.width - 36))
            update_scroll_region()

        self.main_area.bind("<Configure>", update_scroll_region)
        self.workspace_canvas.bind("<Configure>", fit_workspace_width)

        # Mouse-wheel scrolling for Windows and Linux.
        self.bind_all(
            "<MouseWheel>",
            lambda event: self.workspace_canvas.yview_scroll(
                int(-event.delta / 120), "units"))
        self.bind_all(
            "<Button-4>",
            lambda event: self.workspace_canvas.yview_scroll(-1, "units"))
        self.bind_all(
            "<Button-5>",
            lambda event: self.workspace_canvas.yview_scroll(1, "units"))
        self.bind_all(
            "<Home>",
            lambda event: self.workspace_canvas.yview_moveto(0))
        self.bind_all(
            "<End>",
            lambda event: self.workspace_canvas.yview_moveto(1))

        self._build_input_panel()
        self._build_output_panel()
        self.set_rows(4)
        self.load_sample()
        self._on_tab_changed()

    def _setup_styles(self):
        style = ttk.Style(self)
        style.theme_use("clam")
        style.configure("App.TFrame", background="#F5F1FB")
        style.configure("Panel.TFrame", background="#FFFFFF")
        style.configure("Panel.TLabelframe", background="#FFFFFF",
                        bordercolor="#DED4F0", relief="solid")
        style.configure("Panel.TLabelframe.Label", background="#FFFFFF",
                        foreground="#493D63", font=("Segoe UI", 10, "bold"))
        style.configure("TLabel", background="#FFFFFF",
                        foreground="#51456B", font=("Segoe UI", 9))
        style.configure("Heading.TLabel", background="#FFFFFF",
                        foreground="#493D63", font=("Segoe UI", 12, "bold"))
        style.configure("Muted.TLabel", background="#FFFFFF",
                        foreground="#8B80A5", font=("Segoe UI", 8))
        style.configure("TEntry", padding=6, fieldbackground="#FBF9FF",
                        bordercolor="#cbd5e1")
        style.configure("TSpinbox", padding=5)
        style.configure("TButton", font=("Segoe UI", 9, "bold"),
                        padding=(10, 8), background="#E9E1F7",
                        foreground="#493D63", borderwidth=0)
        style.map("TButton", background=[("active", "#D8C9F2")])
        style.configure("Accent.TButton", background="#9B7AE0",
                        foreground="#FFFFFF")
        style.map("Accent.TButton", background=[("active", "#8060C8")],
                  foreground=[("active", "#ffffff")])
        style.configure("Secondary.TButton", background="#EDE5FA",
                        foreground="#7655B5")
        style.map("Secondary.TButton", background=[("active", "#DED1F5")])
        style.configure("TNotebook", background="#F7F4FA", borderwidth=0)
        style.configure("TNotebook.Tab", padding=(14, 9),
                        font=("Segoe UI", 9, "bold"),
                        background="#EAE2F5", foreground="#827696")
        style.map("TNotebook.Tab",
                  background=[("selected", "#FFFFFF")],
                  foreground=[("selected", "#7655B5")])
        style.configure("Treeview", background="#FFFFFF",
                        fieldbackground="#FFFFFF", foreground="#51456B",
                        rowheight=27, font=("Segoe UI", 9),
                        bordercolor="#E9E4EF")
        style.configure("Treeview.Heading", background="#EDE7F7",
                        foreground="#51456B",
                        font=("Segoe UI", 9, "bold"), padding=7)
        style.map("Treeview", background=[("selected", "#E9DFFF")],
                  foreground=[("selected", "#563A91")])

    # ------------------------------------------------------------ input side
    def _build_input_panel(self):
        left = ttk.LabelFrame(self.main_area, text="  PROCESS INPUT  ",
                              style="Panel.TLabelframe", padding=14)
        left.pack(side="left", fill="y", padx=(0, 14))
        left.configure(width=330)
        left.pack_propagate(False)

        ttk.Label(left, text="Configure your processes",
                  style="Heading.TLabel").pack(anchor="w")
        ttk.Label(left, text="Enter arrival and burst times to begin.",
                  style="Muted.TLabel").pack(anchor="w", pady=(2, 14))

        top = ttk.Frame(left, style="Panel.TFrame")
        top.pack(fill="x")
        ttk.Label(top, text="Number of processes:").grid(
            row=0, column=0, sticky="w")
        self.n_var = tk.IntVar(value=4)
        ttk.Spinbox(top, from_=1, to=12, width=5,
                    textvariable=self.n_var).grid(row=0, column=1, padx=6)
        ttk.Button(top, text="Apply", command=self._on_set_rows,
                   style="Secondary.TButton").grid(row=0, column=2)

        self.table = ttk.Frame(left, style="Panel.TFrame")
        self.table.pack(fill="x", pady=(15, 12))

        # This control is displayed only while the Round Robin tab is selected.
        self.quantum_box = ttk.Frame(left, style="Panel.TFrame")
        ttk.Separator(self.quantum_box).pack(fill="x", pady=(4, 10))
        qrow = ttk.Frame(self.quantum_box, style="Panel.TFrame")
        qrow.pack(fill="x")
        ttk.Label(qrow, text="RR TIME QUANTUM",
                  font=("Segoe UI", 9, "bold"),
                  foreground="#7655B5").pack(side="left")
        self.q_var = tk.StringVar(value="3")
        ttk.Entry(qrow, width=8, textvariable=self.q_var,
                  justify="center").pack(side="right")
        ttk.Label(self.quantum_box,
                  text="Set the maximum CPU time per Round Robin turn.",
                  style="Muted.TLabel", wraplength=280).pack(
                      anchor="w", pady=(5, 8))

        ttk.Separator(left).pack(fill="x", pady=12)
        ttk.Button(left, text="▶   RUN SIMULATION",
                   command=self.run, style="Accent.TButton").pack(
                       fill="x", pady=4)
        ttk.Button(left, text="↻   LOAD SAMPLE DATA",
                   command=self.load_sample,
                   style="Secondary.TButton").pack(fill="x", pady=4)
        ttk.Button(left, text="✕   CLEAR INPUTS",
                   command=self.clear_inputs).pack(fill="x", pady=4)

        ttk.Separator(left).pack(fill="x", pady=12)
        ttk.Label(left, text="QUICK GUIDE",
                  font=("Segoe UI", 9, "bold"),
                  foreground="#493D63").pack(anchor="w")
        note = ("• AT must be 0 or greater.\n"
                "• BT must be a positive integer.\n"
                "• Process IDs must be unique.\n"
                "• TAT = CT − AT\n"
                "• WT = TAT − BT\n"
                "• RT = First CPU time − AT")
        ttk.Label(left, text=note, justify="left",
                  style="Muted.TLabel").pack(anchor="w", pady=(6, 0))

    def _on_set_rows(self):
        try:
            n = int(self.n_var.get())
            if not 1 <= n <= 12:
                raise ValueError
        except (ValueError, tk.TclError):
            messagebox.showerror("Invalid input",
                                 "Number of processes must be from 1 to 12.")
            return
        self.set_rows(n)

    def set_rows(self, n):
        old = [(p.get(), a.get(), b.get()) for p, a, b in self.rows]
        for widget in self.table.winfo_children():
            widget.destroy()
        self.rows = []

        for c, heading in enumerate(("PROCESS", "ARRIVAL", "BURST")):
            ttk.Label(self.table, text=heading,
                      font=("Segoe UI", 8, "bold"),
                      foreground="#8B80A5").grid(
                          row=0, column=c, padx=3, pady=(2, 7))
        for i in range(n):
            pv, av, bv = tk.StringVar(), tk.StringVar(), tk.StringVar()
            if i < len(old):
                pv.set(old[i][0])
                av.set(old[i][1])
                bv.set(old[i][2])
            else:
                pv.set(f"P{i + 1}")
            for c, var in enumerate((pv, av, bv)):
                ttk.Entry(self.table, width=11 if c == 0 else 8,
                          textvariable=var, justify="center").grid(
                              row=i + 1, column=c, padx=3, pady=4)
            self.rows.append((pv, av, bv))
        self.n_var.set(n)

    def load_sample(self):
        sample = [("P1", 0, 5), ("P2", 1, 3),
                  ("P3", 2, 8), ("P4", 3, 6)]
        self.set_rows(len(sample))
        for (pv, av, bv), (p, a, b) in zip(self.rows, sample):
            pv.set(p)
            av.set(a)
            bv.set(b)
        self.q_var.set("3")

    def clear_inputs(self):
        for i, (pv, av, bv) in enumerate(self.rows):
            pv.set(f"P{i + 1}")
            av.set("")
            bv.set("")

    def read_input(self):
        procs, seen = [], set()
        for i, (pv, av, bv) in enumerate(self.rows):
            pid = pv.get().strip()
            if not pid:
                messagebox.showerror("Invalid input",
                                     f"Row {i + 1}: Process ID is empty.")
                return None
            if pid in seen:
                messagebox.showerror("Invalid input",
                                     f"Duplicate Process ID: {pid}")
                return None
            seen.add(pid)
            try:
                at, bt = int(av.get()), int(bv.get())
            except ValueError:
                messagebox.showerror(
                    "Invalid input",
                    f"{pid}: Arrival and Burst must be integers.")
                return None
            if at < 0 or bt <= 0:
                messagebox.showerror(
                    "Invalid input",
                    f"{pid}: Arrival must be >= 0 and Burst must be > 0.")
                return None
            procs.append({"pid": pid, "at": at, "bt": bt, "order": i})

        # A quantum is required only when the user opens/selects Round Robin.
        selected_method = self.nb.tab(self.nb.select(), "text")
        if selected_method == "Round Robin":
            try:
                q = int(self.q_var.get())
                if q <= 0:
                    raise ValueError
            except ValueError:
                messagebox.showerror(
                    "Invalid input",
                    "Round Robin time quantum must be a positive integer.")
                return None
        else:
            try:
                q = int(self.q_var.get())
                if q <= 0:
                    q = 3
            except ValueError:
                q = 3
        return procs, q

    # ------------------------------------------------------------ output side
    def _build_output_panel(self):
        right = ttk.Frame(self.main_area, style="App.TFrame")
        right.pack(side="left", fill="both", expand=True)

        top = ttk.Frame(right, style="App.TFrame")
        top.pack(fill="x", pady=(0, 9))
        ttk.Label(top, text="SIMULATION RESULTS",
                  font=("Segoe UI", 13, "bold"),
                  background="#F7F4FA",
                  foreground="#493D63").pack(anchor="w")
        ttk.Label(top, text="Select an algorithm tab to inspect its schedule and metrics.",
                  background="#F7F4FA",
                  foreground="#8B80A5",
                  font=("Segoe UI", 9)).pack(anchor="w", pady=(2, 0))

        self.nb = ttk.Notebook(right)
        self.nb.pack(fill="both", expand=True)
        self.nb.bind("<<NotebookTabChanged>>", self._on_tab_changed)

        for name in ALGOS:
            self.tabs[name] = self._build_algo_tab(name)

        cmp_tab = ttk.Frame(self.nb, padding=12, style="Panel.TFrame")
        self.nb.add(cmp_tab, text="Comparison")
        cols = ("Algorithm", "Avg CT", "Avg TAT", "Avg WT",
                "Avg RT", "Context Switches")
        self.cmp_tree = ttk.Treeview(cmp_tab, columns=cols,
                                     show="headings", height=6)
        for c in cols:
            self.cmp_tree.heading(c, text=c)
            self.cmp_tree.column(
                c, width=155 if c == "Algorithm" else 112,
                anchor="center")
        self.cmp_tree.pack(fill="x")
        self.cmp_tree.tag_configure("best", background="#d9f2e7")
        ttk.Label(cmp_tab, text="Highlighted row = lowest average waiting time.",
                  background="#FFFFFF", foreground="#8B80A5",
                  font=("Segoe UI", 8)).pack(anchor="w", pady=(5, 10))
        self.cmp_text = tk.Text(
            cmp_tab, wrap="word", height=16, font=("Segoe UI", 10),
            relief="flat", background="#f7f9fc",
            foreground="#51456B", padx=12, pady=10)
        self.cmp_text.pack(fill="both", expand=True)

    def _on_tab_changed(self, event=None):
        if not hasattr(self, "quantum_box") or not hasattr(self, "nb"):
            return
        selected = self.nb.tab(self.nb.select(), "text")
        if selected == "Round Robin":
            if not self.quantum_box.winfo_manager():
                self.quantum_box.pack(fill="x", pady=(2, 4))
        else:
            self.quantum_box.pack_forget()

    def _build_algo_tab(self, name):
        tab = ttk.Frame(self.nb, padding=12, style="Panel.TFrame")
        self.nb.add(tab, text=name)
        w = {}

        ttk.Label(tab, text="GANTT CHART",
                  font=("Segoe UI", 10, "bold"),
                  foreground="#493D63").pack(anchor="w", pady=(0, 6))
        cf = ttk.Frame(tab, style="Panel.TFrame")
        cf.pack(fill="x")
        w["canvas"] = tk.Canvas(
            cf, height=105, background="#f8fafc",
            highlightthickness=1, highlightbackground="#d9e1ec")
        xs = ttk.Scrollbar(cf, orient="horizontal",
                           command=w["canvas"].xview)
        w["canvas"].configure(xscrollcommand=xs.set)
        w["canvas"].pack(fill="x")
        xs.pack(fill="x")

        w["timeline_lbl"] = ttk.Label(
            tab, text="", foreground="#827696",
            background="#FFFFFF", wraplength=950, justify="left")
        w["timeline_lbl"].pack(anchor="w", pady=(7, 12))

        ttk.Label(tab, text="PROCESS PERFORMANCE METRICS",
                  font=("Segoe UI", 10, "bold"),
                  foreground="#493D63").pack(anchor="w", pady=(0, 6))
        cols = ("PID", "AT", "BT", "CT", "TAT", "WT", "RT")
        w["tree"] = ttk.Treeview(
            tab, columns=cols, show="headings", height=6)
        for c in cols:
            w["tree"].heading(c, text=c)
            w["tree"].column(c, width=90, anchor="center")
        w["tree"].pack(fill="x")
        w["avg_lbl"] = ttk.Label(
            tab, text="", font=("Segoe UI", 10, "bold"),
            foreground="#7655B5", background="#FFFFFF")
        w["avg_lbl"].pack(anchor="w", pady=10)

        if name == "Round Robin":
            ttk.Label(tab, text="ROUND ROBIN EXECUTION LOG",
                      font=("Segoe UI", 10, "bold"),
                      foreground="#493D63").pack(anchor="w", pady=(8, 6))
            lf = ttk.Frame(tab, style="Panel.TFrame")
            lf.pack(fill="both", expand=True)
            lc = ("Step", "Time", "Process", "Remaining Before",
                  "Executed", "Remaining After", "Status",
                  "Ready Queue (after)")
            w["log"] = ttk.Treeview(
                lf, columns=lc, show="headings", height=7)
            widths = (55, 95, 75, 125, 80, 125, 90, 230)
            for c, wd in zip(lc, widths):
                w["log"].heading(c, text=c)
                w["log"].column(c, width=wd, anchor="center")
            sb = ttk.Scrollbar(lf, orient="vertical",
                               command=w["log"].yview)
            w["log"].configure(yscrollcommand=sb.set)
            w["log"].pack(side="left", fill="both", expand=True)
            sb.pack(side="right", fill="y")
        return w

    # ------------------------------------------------------------ rendering
    def assign_colors(self, procs):
        self.colors = {
            p["pid"]: PALETTE[i % len(PALETTE)]
            for i, p in enumerate(procs)
        }

    def draw_gantt(self, canvas, timeline):
        canvas.delete("all")
        if not timeline:
            return
        x0, y0, h = 18, 18, 48
        for pid, s, e in timeline:
            x1, x2 = x0 + s * UNIT_PX, x0 + e * UNIT_PX
            color = IDLE_COLOR if pid is None else self.colors[pid]
            canvas.create_rectangle(
                x1, y0, x2, y0 + h, fill=color,
                outline="#ffffff", width=2)
            canvas.create_text(
                (x1 + x2) / 2, y0 + h / 2,
                text="IDLE" if pid is None else pid,
                fill="#52627a" if pid is None else "white",
                font=("Segoe UI", 9, "bold"))
            canvas.create_text(
                x1, y0 + h + 15, text=str(s),
                fill="#52627a", font=("Segoe UI", 8))
        last = timeline[-1][2]
        canvas.create_text(
            x0 + last * UNIT_PX, y0 + h + 15, text=str(last),
            fill="#52627a", font=("Segoe UI", 8))
        canvas.configure(
            scrollregion=(0, 0, x0 + last * UNIT_PX + 35, 100))

    @staticmethod
    def timeline_text(timeline):
        if not timeline:
            return "No timeline available."
        parts = [str(timeline[0][1])]
        for pid, _, e in timeline:
            parts.append(f"[{'IDLE' if pid is None else pid}]")
            parts.append(str(e))
        return "Timeline:  " + "  →  ".join(parts)

    def show_result(self, name, res):
        w = self.tabs[name]
        self.draw_gantt(w["canvas"], res["timeline"])
        w["timeline_lbl"].config(
            text=self.timeline_text(res["timeline"]))
        w["tree"].delete(*w["tree"].get_children())
        for r in res["metrics"]:
            w["tree"].insert(
                "", "end",
                values=(r["pid"], r["at"], r["bt"], r["ct"],
                        r["tat"], r["wt"], r["rt"]))
        a = averages(res["metrics"])
        w["avg_lbl"].config(
            text=(f"Average CT: {a['ct']:.2f}     "
                  f"Average TAT: {a['tat']:.2f}     "
                  f"Average WT: {a['wt']:.2f}     "
                  f"Average RT: {a['rt']:.2f}"))
        if "log" in w:
            w["log"].delete(*w["log"].get_children())
            for item in res["rr_log"]:
                w["log"].insert(
                    "", "end",
                    values=(item["step"],
                            f"{item['start']} - {item['end']}",
                            item["pid"], item["before"], item["run"],
                            item["after"], item["status"], item["queue"]))

    def show_comparison(self, results, quantum):
        self.cmp_tree.delete(*self.cmp_tree.get_children())
        stats = {}
        for name, res in results.items():
            stats[name] = (
                averages(res["metrics"]),
                count_context_switches(res["timeline"]))
        best_wt = min(s[0]["wt"] for s in stats.values())
        for name, (a, cs) in stats.items():
            tag = ("best",) if abs(a["wt"] - best_wt) < 1e-9 else ()
            self.cmp_tree.insert(
                "", "end", tags=tag,
                values=(name, f"{a['ct']:.2f}", f"{a['tat']:.2f}",
                        f"{a['wt']:.2f}", f"{a['rt']:.2f}", cs))

        def best_of(key):
            minimum = min(stats[n][0][key] for n in stats)
            names = ", ".join(
                n for n in stats
                if abs(stats[n][0][key] - minimum) < 1e-9)
            return names, minimum

        wt_n, wt_v = best_of("wt")
        tat_n, tat_v = best_of("tat")
        rt_n, rt_v = best_of("rt")
        fewest = min(stats[n][1] for n in stats)
        cs_n = ", ".join(n for n in stats if stats[n][1] == fewest)

        txt = (
            "SCHEDULING ALGORITHM COMPARISON\n"
            "────────────────────────────────────────────\n"
            f"• Lowest average waiting time    : {wt_n} ({wt_v:.2f})\n"
            f"• Lowest average turnaround time : {tat_n} ({tat_v:.2f})\n"
            f"• Lowest average response time   : {rt_n} ({rt_v:.2f})\n"
            f"• Fewest context switches        : {cs_n} ({fewest})\n\n"
            "GENERAL OBSERVATIONS\n"
            "• FCFS follows arrival order and is simple to implement.\n"
            "• SJF selects the shortest available burst time.\n"
            "• SRTF is preemptive and selects the shortest remaining time.\n"
            f"• Round Robin uses a time quantum of {quantum}; a small quantum "
            "can increase context switching, while a large quantum makes "
            "it behave more like FCFS."
        )
        self.cmp_text.config(state="normal")
        self.cmp_text.delete("1.0", "end")
        self.cmp_text.insert("1.0", txt)
        self.cmp_text.config(state="disabled")

    # ------------------------------------------------------------ run
    def run(self):
        data = self.read_input()
        if data is None:
            return
        procs, q = data
        self.assign_colors(procs)
        results = {
            "FCFS": fcfs(procs),
            "SJF (Non-Preemptive)": sjf(procs),
            "SRTF (Preemptive)": srtf(procs),
            "Round Robin": round_robin(procs, q),
        }
        for name, result in results.items():
            self.show_result(name, result)
        self.show_comparison(results, q)


if __name__ == "__main__":
    SchedulerApp().mainloop()
