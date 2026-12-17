//! Render an [`effects::Summary`] as a standalone SVG: `tern --graph`.
//!
//! Entry points sit on the left, one row per effect; storage, events and ETH sit
//! on the right. A line exists exactly when the analysis found a path that may
//! perform that effect, so a missing line is a guarantee.

use std::fmt::Write;

use crate::effects::{Entry, EntryKind, Summary};

const FONT: &str = "ui-monospace, SFMono-Regular, Menlo, Consolas, monospace";
/// Advance width of one character at 12px in a typical monospace font.
const CHAR_W: f64 = 7.3;
const MARGIN: f64 = 24.0;
const TOP: f64 = 64.0;
const HEADER_H: f64 = 26.0;
const ROW_H: f64 = 20.0;
const BOX_GAP: f64 = 16.0;
const SPAN: f64 = 190.0;
const NODE_H: f64 = 40.0;
const FOOTER: &str = "[caller]: only the sender's own entry · [*]: any entry · lines include internal calls; a require may still revert";

#[derive(Clone, Copy, PartialEq)]
enum Kind {
    Write,
    Send,
    Emit,
    Read,
}

impl Kind {
    fn color(self) -> &'static str {
        match self {
            Kind::Write => "#c2410c",
            Kind::Send => "#7c3aed",
            Kind::Emit => "#0e7490",
            Kind::Read => "#a1a1aa",
        }
    }
    fn id(self) -> &'static str {
        match self {
            Kind::Write => "w",
            Kind::Send => "s",
            Kind::Emit => "e",
            Kind::Read => "r",
        }
    }
}

/// One row inside an entry box and the right-hand node it points at.
struct Row {
    kind: Kind,
    text: String,
    target: usize,
}

fn rows(e: &Entry, s: &Summary) -> Vec<Row> {
    let slot = |name: &str| s.storage.iter().position(|(n, ..)| n == name).unwrap();
    let event = |name: &str| s.storage.len() + s.events.iter().position(|n| n == name).unwrap();
    let eth = s.storage.len() + s.events.len();
    let fx = &e.effects;
    let mut out = vec![];
    for (var, patterns) in &fx.writes {
        for p in patterns {
            let keys: String = p.iter().map(|k| format!("[{k}]")).collect();
            out.push(Row { kind: Kind::Write, text: format!("writes {var}{keys}"), target: slot(var) });
        }
    }
    for to in &fx.sends {
        out.push(Row { kind: Kind::Send, text: format!("sends ETH to {to}"), target: eth });
    }
    for ev in &fx.emits {
        out.push(Row { kind: Kind::Emit, text: format!("emits {ev}"), target: event(ev) });
    }
    for var in &fx.reads {
        out.push(Row { kind: Kind::Read, text: format!("reads {var}"), target: slot(var) });
    }
    out
}

fn header(e: &Entry) -> String {
    match e.kind {
        EntryKind::Init => format!("init({})", e.params.join(", ")),
        EntryKind::Public => format!("{}({})", e.name, e.params.join(", ")),
    }
}

fn badges(e: &Entry) -> String {
    let mut b = vec![];
    if e.kind == EntryKind::Init {
        b.push("deploy");
    }
    if e.view {
        b.push("view");
    }
    if e.payable {
        b.push("payable");
    }
    b.join(" ")
}

/// Extra lines under the header: the proven declaration, the caller gate and
/// internal functions reached.
fn notes(e: &Entry) -> Vec<(String, &'static str)> {
    let mut n = vec![];
    if let Some(d) = &e.declared {
        n.push((format!("✓ proven: {d}"), "#15803d"));
    }
    if let Some(v) = &e.gate {
        n.push((format!("only if caller == {v}"), "#15803d"));
    }
    if !e.effects.via.is_empty() {
        let via: Vec<_> = e.effects.via.iter().map(String::as_str).collect();
        n.push((format!("via {}", via.join(", ")), "#71717a"));
    }
    n
}

fn esc(s: &str) -> String {
    s.replace('&', "&amp;").replace('<', "&lt;").replace('>', "&gt;").replace('"', "&quot;")
}

fn text_w(s: &str) -> f64 {
    s.chars().count() as f64 * CHAR_W
}

pub fn render(s: &Summary) -> String {
    let all_rows: Vec<Vec<Row>> = s.entries.iter().map(|e| rows(e, s)).collect();

    // Left column: one box per entry point.
    let mut left_w: f64 = 240.0;
    for (e, rs) in s.entries.iter().zip(&all_rows) {
        let head = text_w(&header(e)) + text_w(&badges(e)) + 40.0;
        let body = rs.iter().map(|r| text_w(&r.text)).chain(notes(e).into_iter().map(|(t, _)| text_w(&t)));
        left_w = left_w.max(head).max(body.fold(0.0, f64::max) + 28.0);
    }
    let mut boxes = vec![]; // (y, height)
    let mut y = TOP;
    for (e, rs) in s.entries.iter().zip(&all_rows) {
        let h = HEADER_H + (notes(e).len() + rs.len().max(1)) as f64 * ROW_H + 8.0;
        boxes.push((y, h));
        y += h + BOX_GAP;
    }
    let left_h = (y - BOX_GAP - TOP).max(0.0);

    // Right column: storage by slot, then events, then ETH.
    let mut nodes: Vec<(String, String, &str)> = vec![];
    for (name, ty, slot) in &s.storage {
        nodes.push((name.clone(), format!("slot {slot} · {ty}"), "#fff7ed"));
    }
    for ev in &s.events {
        nodes.push((ev.clone(), "event".into(), "#ecfeff"));
    }
    nodes.push(("ETH".into(), "leaves the contract".into(), "#f5f3ff"));
    let right_x = MARGIN + left_w + SPAN;
    let right_w = nodes.iter().map(|(a, b, _)| text_w(a).max(text_w(b))).fold(150.0, f64::max) + 24.0;
    let n = nodes.len() as f64;
    let gap = if n > 1.0 { ((left_h - n * NODE_H) / (n - 1.0)).max(14.0) } else { 0.0 };
    let node_y: Vec<f64> = (0..nodes.len()).map(|i| TOP + i as f64 * (NODE_H + gap)).collect();
    let right_h = n * NODE_H + (n - 1.0).max(0.0) * gap;

    let legend_y = TOP + left_h.max(right_h) + 36.0;
    let width = (right_x + right_w).max(MARGIN + text_w(FOOTER)) + MARGIN;
    let height = legend_y + 70.0;

    // Edge endpoints on a target node are spread over its height, in source order.
    let mut incoming: Vec<Vec<(f64, usize, usize)>> = vec![vec![]; nodes.len()];
    for (i, rs) in all_rows.iter().enumerate() {
        let first = boxes[i].0 + HEADER_H + notes(&s.entries[i]).len() as f64 * ROW_H;
        for (j, r) in rs.iter().enumerate() {
            incoming[r.target].push((first + j as f64 * ROW_H + ROW_H / 2.0, i, j));
        }
    }

    let mut out = String::new();
    let w = &mut out;
    let _ = writeln!(
        w,
        r#"<svg xmlns="http://www.w3.org/2000/svg" width="{width:.0}" height="{height:.0}" viewBox="0 0 {width:.0} {height:.0}" font-family="{FONT}" font-size="12">"#
    );
    let _ = writeln!(w, "<title>{} state effects</title>", esc(&s.contract));
    let _ = writeln!(w, "<defs>");
    for k in [Kind::Write, Kind::Send, Kind::Emit] {
        let _ = writeln!(
            w,
            r#"<marker id="a{}" viewBox="0 0 8 8" refX="7" refY="4" markerWidth="7" markerHeight="7" orient="auto"><path d="M0,0 L8,4 L0,8 z" fill="{}"/></marker>"#,
            k.id(),
            k.color()
        );
    }
    let _ = writeln!(w, "</defs>");
    let _ = writeln!(w, r##"<rect width="100%" height="100%" fill="#ffffff"/>"##);
    let _ = writeln!(
        w,
        r##"<text x="{MARGIN}" y="34" font-size="16" font-weight="600" fill="#18181b">contract {}</text>"##,
        esc(&s.contract)
    );
    let _ = writeln!(
        w,
        r##"<text x="{MARGIN}" y="52" fill="#71717a">what each entry point may do; no line means it cannot</text>"##
    );

    // Edges, reads first so writes draw on top.
    let x1 = MARGIN + left_w;
    for pass in [true, false] {
        for (t, ins) in incoming.iter().enumerate() {
            for (k, &(y1, i, j)) in ins.iter().enumerate() {
                let r = &all_rows[i][j];
                if (r.kind == Kind::Read) != pass {
                    continue;
                }
                let y2 = node_y[t] + NODE_H * (k as f64 + 1.0) / (ins.len() as f64 + 1.0);
                let x2 = right_x - if r.kind == Kind::Read { 0.0 } else { 2.0 };
                let style = if r.kind == Kind::Read {
                    r#" stroke-width="1" stroke-dasharray="4 3""#.to_string()
                } else {
                    format!(r#" stroke-width="1.6" marker-end="url(#a{})""#, r.kind.id())
                };
                let _ = writeln!(
                    w,
                    r#"<path d="M{x1:.1},{y1:.1} C{:.1},{y1:.1} {:.1},{y2:.1} {x2:.1},{y2:.1}" fill="none" stroke="{}"{style}><title>{}: {}</title></path>"#,
                    x1 + SPAN * 0.45,
                    x2 - SPAN * 0.45,
                    r.kind.color(),
                    esc(&header(&s.entries[i])),
                    esc(&r.text)
                );
            }
        }
    }

    // Entry boxes.
    for ((e, rs), &(y, h)) in s.entries.iter().zip(&all_rows).zip(&boxes) {
        let _ = writeln!(w, "<g>");
        let _ = writeln!(
            w,
            r##"<rect x="{MARGIN}" y="{y:.1}" width="{left_w:.1}" height="{h:.1}" rx="6" fill="#ffffff" stroke="#d4d4d8"/>"##
        );
        let _ = writeln!(w, r##"<path d="M{MARGIN},{:.1} h{left_w:.1}" stroke="#e4e4e7"/>"##, y + HEADER_H);
        let _ = writeln!(
            w,
            r##"<text x="{:.1}" y="{:.1}" font-weight="600" fill="#18181b">{}</text>"##,
            MARGIN + 12.0,
            y + 17.0,
            esc(&header(e))
        );
        let _ = writeln!(
            w,
            r##"<text x="{:.1}" y="{:.1}" text-anchor="end" fill="#a1a1aa">{}</text>"##,
            MARGIN + left_w - 12.0,
            y + 17.0,
            esc(&badges(e))
        );
        let mut ry = y + HEADER_H;
        for (note, color) in notes(e) {
            let _ = writeln!(
                w,
                r#"<text x="{:.1}" y="{:.1}" fill="{color}">{}</text>"#,
                MARGIN + 12.0,
                ry + 14.0,
                esc(&note)
            );
            ry += ROW_H;
        }
        if rs.is_empty() {
            let _ = writeln!(
                w,
                r##"<text x="{:.1}" y="{:.1}" fill="#a1a1aa" font-style="italic">touches no storage</text>"##,
                MARGIN + 12.0,
                ry + 14.0
            );
        }
        for r in rs {
            let _ = writeln!(
                w,
                r#"<text x="{:.1}" y="{:.1}" fill="{}">{}</text>"#,
                MARGIN + 12.0,
                ry + 14.0,
                if r.kind == Kind::Read { "#71717a" } else { r.kind.color() },
                esc(&r.text)
            );
            let _ = writeln!(
                w,
                r#"<circle cx="{x1:.1}" cy="{:.1}" r="2.5" fill="{}"/>"#,
                ry + ROW_H / 2.0,
                r.kind.color()
            );
            ry += ROW_H;
        }
        let _ = writeln!(w, "</g>");
    }

    // Right-hand nodes.
    for ((name, sub, fill), &y) in nodes.iter().zip(&node_y) {
        let _ = writeln!(
            w,
            r##"<rect x="{right_x:.1}" y="{y:.1}" width="{right_w:.1}" height="{NODE_H}" rx="6" fill="{fill}" stroke="#d4d4d8"/>"##
        );
        let _ = writeln!(
            w,
            r##"<text x="{:.1}" y="{:.1}" font-weight="600" fill="#18181b">{}</text>"##,
            right_x + 12.0,
            y + 17.0,
            esc(name)
        );
        let _ = writeln!(
            w,
            r##"<text x="{:.1}" y="{:.1}" font-size="11" fill="#71717a">{}</text>"##,
            right_x + 12.0,
            y + 32.0,
            esc(sub)
        );
    }

    // Legend.
    let items = [
        (Kind::Write, "may write"),
        (Kind::Send, "may send ETH"),
        (Kind::Emit, "may emit"),
        (Kind::Read, "may read"),
    ];
    let mut lx = MARGIN;
    for (k, label) in items {
        let dash = if k == Kind::Read { r#" stroke-dasharray="4 3""# } else { "" };
        let _ = writeln!(
            w,
            r#"<path d="M{lx:.1},{:.1} h28" stroke="{}" stroke-width="1.6"{dash}/>"#,
            legend_y - 4.0,
            k.color()
        );
        let _ =
            writeln!(w, r##"<text x="{:.1}" y="{legend_y:.1}" fill="#3f3f46">{label}</text>"##, lx + 36.0);
        lx += 36.0 + text_w(label) + 28.0;
    }
    let _ = writeln!(
        w,
        r##"<text x="{MARGIN}" y="{:.1}" fill="#71717a">{}</text>"##,
        legend_y + 24.0,
        esc(FOOTER)
    );
    let _ = writeln!(w, "</svg>");
    out
}

#[cfg(test)]
mod tests {
    #[test]
    fn renders_every_example() {
        for src in [
            include_str!("../examples/bank.tern"),
            include_str!("../examples/counter.tern"),
            include_str!("../examples/math.tern"),
            include_str!("../examples/token.tern"),
            include_str!("../examples/vault.tern"),
        ] {
            let svg = crate::graph(src).unwrap();
            assert!(svg.starts_with("<svg") && svg.trim_end().ends_with("</svg>"));
        }
        let svg = crate::graph(include_str!("../examples/bank.tern")).unwrap();
        assert!(svg.contains("writes deposits[caller]"));
        assert!(svg.contains("sends ETH to caller"));
    }
}
