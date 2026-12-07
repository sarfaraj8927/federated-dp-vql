"""Plain-text (ASCII) plotting.

There is no plotting library in this environment, so every figure the study would contain is
rendered as a character grid plus the numeric table that produced it.  The grids are meant to
be read, not to be published; the tables are the actual result.
"""

import math


def _ticks(lo, hi, n=5):
    return [lo + (hi - lo) * i / (n - 1) for i in range(n)]


def ascii_plot(series, width=64, height=20, xlabel="x", ylabel="y",
               logx=True, logy=True, title=None):
    """Render several series on one set of axes.

    ``series`` is a list of ``(label, marker, xs, ys)``.  Non-positive values are dropped on a
    log axis.  Returns the plot as a string.
    """
    pts = []
    for label, marker, xs, ys in series:
        cur = []
        for x, y in zip(xs, ys):
            if logx and x <= 0:
                continue
            if logy and y <= 0:
                continue
            cur.append((math.log10(x) if logx else x, math.log10(y) if logy else y))
        pts.append((label, marker, cur))
    allx = [p[0] for _, _, cur in pts for p in cur]
    ally = [p[1] for _, _, cur in pts for p in cur]
    if not allx:
        return "(no plottable data)"
    x0, x1 = min(allx), max(allx)
    y0, y1 = min(ally), max(ally)
    if x1 - x0 < 1e-12:
        x0, x1 = x0 - 0.5, x1 + 0.5
    if y1 - y0 < 1e-12:
        y0, y1 = y0 - 0.5, y1 + 0.5
    pad = 0.03 * (y1 - y0)
    y0, y1 = y0 - pad, y1 + pad

    grid = [[" "] * width for _ in range(height)]
    for label, marker, cur in pts:
        for gx, gy in cur:
            cx = int(round((gx - x0) / (x1 - x0) * (width - 1)))
            cy = int(round((y1 - gy) / (y1 - y0) * (height - 1)))
            cx = min(max(cx, 0), width - 1)
            cy = min(max(cy, 0), height - 1)
            grid[cy][cx] = marker

    lines = []
    if title:
        lines.append(title)
    for r, row in enumerate(grid):
        frac = r / (height - 1)
        val = y1 - frac * (y1 - y0)
        if r in (0, height - 1) or r == (height - 1) // 2:
            axis = "%10.3g |" % (10 ** val if logy else val)
        else:
            axis = " " * 10 + " |"
        lines.append(axis + "".join(row))
    lines.append(" " * 10 + " +" + "-" * width)
    lo = 10 ** x0 if logx else x0
    hi = 10 ** x1 if logx else x1
    lab = " " * 12 + "%-.3g" % lo
    lab = lab + " " * max(1, width - len(lab) + 12 - len("%.3g" % hi)) + "%.3g" % hi
    lines.append(lab)
    lines.append(" " * 12 + ("log10 " if logx else "") + xlabel +
                 "   (vertical: " + ("log10 " if logy else "") + ylabel + ")")
    legend = "   ".join("%s = %s" % (m, l) for l, m, _ in pts)
    lines.append(" " * 12 + "legend: " + legend)
    return "\n".join(lines)


def table(headers, rows, fmt=None):
    """A fixed-width markdown-ish table."""
    fmt = fmt or ["%s"] * len(headers)
    body = [[f % v if v is not None else "-" for f, v in zip(fmt, row)] for row in rows]
    widths = [max(len(h), *(len(r[i]) for r in body)) if body else len(h)
              for i, h in enumerate(headers)]
    out = ["| " + " | ".join(h.ljust(w) for h, w in zip(headers, widths)) + " |",
           "|" + "|".join("-" * (w + 2) for w in widths) + "|"]
    for r in body:
        out.append("| " + " | ".join(c.ljust(w) for c, w in zip(r, widths)) + " |")
    return "\n".join(out)
