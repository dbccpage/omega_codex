//! Deterministic SVG views of the independently recomputed P2 data.
//! Layout is new. Original Matplotlib SVG, PNG/PDF and source remain archived.
use crate::lggr_synthetic_figures::Reproduction;
use serde_json::Value;
use std::collections::BTreeMap;
use std::fmt::Write;
fn esc(s: &str) -> String {
    s.replace('&', "&amp;")
        .replace('<', "&lt;")
        .replace('>', "&gt;")
        .replace('"', "&quot;")
}
fn nums(v: &Value) -> Vec<f64> {
    v.as_array()
        .unwrap()
        .iter()
        .map(|x| x.as_f64().unwrap())
        .collect()
}
fn val(r: &Reproduction, key: &str) -> f64 {
    r.values[key].as_f64().unwrap()
}
const COLORS: [&str; 5] = ["#d9534f", "#f0ad4e", "#0275d8", "#5cb85c", "#7653a6"];
struct Svg {
    body: String,
    w: f64,
    h: f64,
}
impl Svg {
    fn new(w: f64, h: f64, title: &str) -> Self {
        let mut s=Self{body:format!("<svg xmlns=\"http://www.w3.org/2000/svg\" width=\"{w}\" height=\"{h}\" viewBox=\"0 0 {w} {h}\" role=\"img\"><title>{}</title><rect width=\"100%\" height=\"100%\" fill=\"white\"/><g font-family=\"Arial, sans-serif\" font-size=\"13\" fill=\"#253246\">",esc(title)),w,h};
        s.text(w / 2., 27., title, 19., "middle", "#17263c");
        s
    }
    fn text(&mut self, x: f64, y: f64, t: &str, size: f64, anchor: &str, color: &str) {
        write!(self.body,"<text x=\"{x:.3}\" y=\"{y:.3}\" text-anchor=\"{anchor}\" font-size=\"{size}\" fill=\"{color}\">{}</text>",esc(t)).unwrap();
    }
    fn line(&mut self, x1: f64, y1: f64, x2: f64, y2: f64, color: &str, width: f64, dash: &str) {
        write!(self.body,"<line x1=\"{x1:.3}\" y1=\"{y1:.3}\" x2=\"{x2:.3}\" y2=\"{y2:.3}\" stroke=\"{color}\" stroke-width=\"{width}\" stroke-dasharray=\"{dash}\"/>").unwrap();
    }
    fn rect(&mut self, x: f64, y: f64, w: f64, h: f64, color: &str) {
        write!(
            self.body,
            "<rect x=\"{x:.3}\" y=\"{y:.3}\" width=\"{w:.3}\" height=\"{h:.3}\" fill=\"{color}\"/>"
        )
        .unwrap();
    }
    fn circle(&mut self, x: f64, y: f64, r: f64, color: &str) {
        write!(
            self.body,
            "<circle cx=\"{x:.3}\" cy=\"{y:.3}\" r=\"{r:.3}\" fill=\"{color}\"/>"
        )
        .unwrap();
    }
    fn finish(mut self) -> String {
        self.text(self.w/2.,self.h-13.,"Synthetic finite fixtures | Rust reproduction; original publication rendering retained separately",11.,"middle","#526176");
        self.body.push_str("</g></svg>\n");
        self.body
    }
}
#[derive(Clone, Copy)]
struct Ax {
    x: f64,
    y: f64,
    w: f64,
    h: f64,
    xmin: f64,
    xmax: f64,
    ymin: f64,
    ymax: f64,
}
impl Ax {
    fn xy(&self, x: f64, y: f64) -> (f64, f64) {
        (
            self.x + (x - self.xmin) / (self.xmax - self.xmin) * self.w,
            self.y + self.h - (y - self.ymin) / (self.ymax - self.ymin) * self.h,
        )
    }
    fn draw(&self, s: &mut Svg, title: &str, xlabel: &str, ylabel: &str) {
        s.text(
            self.x + self.w / 2.,
            self.y - 27.,
            title,
            15.,
            "middle",
            "#17263c",
        );
        for i in 0..=5 {
            let y = self.ymin + (self.ymax - self.ymin) * i as f64 / 5.;
            let (_, py) = self.xy(self.xmin, y);
            s.line(self.x, py, self.x + self.w, py, "#e4e9ef", 1., "");
            s.text(
                self.x - 8.,
                py + 4.,
                &format!("{y:.2}"),
                11.,
                "end",
                "#526176",
            );
            let x = self.xmin + (self.xmax - self.xmin) * i as f64 / 5.;
            let (px, _) = self.xy(x, self.ymin);
            s.text(
                px,
                self.y + self.h + 19.,
                &format!("{x:.2}"),
                11.,
                "middle",
                "#526176",
            );
        }
        s.line(
            self.x,
            self.y + self.h,
            self.x + self.w,
            self.y + self.h,
            "#526176",
            1.,
            "",
        );
        s.line(self.x, self.y, self.x, self.y + self.h, "#526176", 1., "");
        s.text(
            self.x + self.w / 2.,
            self.y + self.h + 40.,
            xlabel,
            12.,
            "middle",
            "#253246",
        );
        s.text(self.x, self.y - 9., ylabel, 11., "start", "#526176");
    }
    fn ticks(&self, s: &mut Svg, labels: &[(f64, String)]) {
        s.rect(
            self.x - 22.,
            self.y + self.h + 3.,
            self.w + 44.,
            21.,
            "white",
        );
        for (x, label) in labels {
            let (px, _) = self.xy(*x, self.ymin);
            s.text(px, self.y + self.h + 19., label, 11., "middle", "#526176");
        }
    }
    fn series(&self, s: &mut Svg, x: &[f64], y: &[f64], color: &str, dash: &str) {
        assert_eq!(x.len(), y.len());
        write!(s.body,"<polyline fill=\"none\" stroke=\"{color}\" stroke-width=\"2.3\" stroke-dasharray=\"{dash}\" points=\"").unwrap();
        for (&x, &y) in x.iter().zip(y) {
            let (x, y) = self.xy(x, y);
            write!(s.body, "{x:.3},{y:.3} ").unwrap();
        }
        s.body.push_str("\"/>");
    }
    fn bar(&self, s: &mut Svg, x: f64, width: f64, y: f64, color: &str) {
        let (px, py) = self.xy(x, y);
        let (_, base) = self.xy(x, 0.);
        s.rect(
            px - width / 2.,
            py.min(base),
            width,
            (base - py).abs(),
            color,
        );
        s.text(
            px,
            if y < 0. { py + 16. } else { py - 6. },
            &format!("{y:.2}"),
            11.,
            "middle",
            "#253246",
        );
    }
}
fn legend(s: &mut Svg, x: f64, y: f64, entries: &[(&str, &str)]) {
    for (i, (label, color)) in entries.iter().enumerate() {
        s.line(
            x,
            y + i as f64 * 19.,
            x + 22.,
            y + i as f64 * 19.,
            color,
            3.,
            "",
        );
        s.text(
            x + 28.,
            y + 4. + i as f64 * 19.,
            label,
            11.,
            "start",
            "#253246",
        );
    }
}
fn single_bar(title: &str, labels: &[&str], values: &[f64], min: f64, max: f64) -> String {
    let mut s = Svg::new(850., 420., title);
    let a = Ax {
        x: 80.,
        y: 75.,
        w: 700.,
        h: 240.,
        xmin: -0.6,
        xmax: labels.len() as f64 - 0.4,
        ymin: min,
        ymax: max,
    };
    a.draw(&mut s, "", "category index", "finite sample value");
    for (i, (&label, &value)) in labels.iter().zip(values).enumerate() {
        a.bar(&mut s, i as f64, 58., value, COLORS[i % 5]);
        let (x, _) = a.xy(i as f64, min);
        s.text(x, 376., label, 12., "middle", "#253246");
    }
    a.ticks(
        &mut s,
        &labels
            .iter()
            .enumerate()
            .map(|(i, l)| (i as f64, (*l).to_string()))
            .collect::<Vec<_>>(),
    );
    s.finish()
}
pub fn render_all(r: &Reproduction) -> BTreeMap<String, String> {
    let mut out = BTreeMap::new();
    let mut s = Svg::new(1260., 1020., "LGGR I — four publication panels");
    let a = Ax {
        x: 80.,
        y: 95.,
        w: 485.,
        h: 290.,
        xmin: 0.,
        xmax: 1.,
        ymin: 0.,
        ymax: 1.,
    };
    a.draw(
        &mut s,
        "(a) Signed-defect level sets",
        "Local pass rate",
        "Global pass rate",
    );
    let (zx, zy) = a.xy(0.7, 0.4);
    let (_, yb) = a.xy(0.7, 0.);
    s.rect(zx, zy, 0.3 * a.w, yb - zy, "#fbe5e4");
    s.text(
        zx + 10.,
        zy + 20.,
        "Illustrative LGGR zone",
        11.,
        "start",
        "#922c28",
    );
    for i in 0..5 {
        a.series(
            &mut s,
            &nums(&r.values[&format!("publication.level_{i}_x")]),
            &nums(&r.values[&format!("publication.level_{i}_y")]),
            COLORS[i],
            if i == 3 { "6 4" } else { "" },
        );
    }
    legend(
        &mut s,
        90.,
        455.,
        &[
            ("mean defect -0.6", COLORS[0]),
            ("mean defect -0.4", COLORS[1]),
            ("mean defect -0.2", COLORS[2]),
            ("zero signed mean", COLORS[3]),
            ("mean defect +0.2", COLORS[4]),
        ],
    );
    let b = Ax { x: 710., ..a };
    b.draw(
        &mut s,
        "(b) Activation-density model",
        "Active support density alpha",
        "Probability / rate",
    );
    let alpha = nums(&r.values["publication.alphas"]);
    for (key, color, dash) in [
        ("cap", COLORS[2], "6 4"),
        ("def_rate", COLORS[0], "2 4"),
        ("net_succ", COLORS[3], ""),
    ] {
        b.series(
            &mut s,
            &alpha,
            &nums(&r.values[&format!("publication.{key}")]),
            color,
            dash,
        );
    }
    let best = val(r, "publication.alpha_star");
    let (x, y) = b.xy(best, val(r, "publication.s_star"));
    s.line(x, b.y, x, b.y + b.h, "#444", 1., "4 4");
    s.circle(x, y, 4., COLORS[3]);
    s.text(
        x + 8.,
        y + 22.,
        &format!(
            "grid alpha*={best:.4}, S*={:.4}",
            val(r, "publication.s_star")
        ),
        11.,
        "start",
        "#253246",
    );
    legend(
        &mut s,
        715.,
        450.,
        &[
            ("Capability C = 0.5 + 0.5 sqrt(alpha)", COLORS[2]),
            ("Defect D = 0.85 alpha^1.6", COLORS[0]),
            ("S = C(1-D); 200-point grid", COLORS[3]),
        ],
    );
    let c = Ax {
        x: 80.,
        y: 610.,
        w: 485.,
        h: 265.,
        xmin: -0.6,
        xmax: 2.6,
        ymin: 0.,
        ymax: 1.05,
    };
    c.draw(
        &mut s,
        "(c) Evaluator defect trichotomy",
        "Regime: 0 Factorized | 1 Asymmetric LGGR | 2 Dynamic Rescue",
        "Rate",
    );
    for (j, key) in ["ngd_rates", "pgd_rates", "zdr_rates"].iter().enumerate() {
        for (i, v) in nums(&r.values[&format!("publication.{key}")])
            .into_iter()
            .enumerate()
        {
            c.bar(
                &mut s,
                i as f64 + (j as f64 - 1.) * 0.24,
                29.,
                v,
                [COLORS[0], COLORS[2], COLORS[3]][j],
            );
        }
    }
    legend(
        &mut s,
        90.,
        945.,
        &[
            ("Negative defect", COLORS[0]),
            ("Positive defect", COLORS[2]),
            ("Zero defect", COLORS[3]),
        ],
    );
    let d = Ax {
        x: 710.,
        xmin: 1.,
        xmax: 10.,
        ymax: 1.,
        ..c
    };
    d.draw(
        &mut s,
        "(d) Evaluator-composition scaling",
        "Number of evaluators K",
        "Probability / rate",
    );
    let ks = nums(&r.values["publication.k_stages"]);
    for (key, color, dash) in [
        ("gate_pass", COLORS[0], ""),
        ("gate_refusal", COLORS[1], "6 4"),
        ("voting_defect_model", COLORS[2], "6 3 2 3"),
    ] {
        d.series(
            &mut s,
            &ks,
            &nums(&r.values[&format!("publication.{key}")]),
            color,
            dash,
        );
    }
    legend(
        &mut s,
        715.,
        940.,
        &[
            ("Independent hard conjunction: 0.95^K", COLORS[0]),
            ("Refusal: 1 - 0.95^K", COLORS[1]),
            ("Imposed voting curve: 1 - 0.96^(0.6 K)", COLORS[2]),
        ],
    );
    c.ticks(
        &mut s,
        &[
            (0., "Factorized".into()),
            (1., "Asymmetric LGGR".into()),
            (2., "Dynamic Rescue".into()),
        ],
    );
    d.ticks(
        &mut s,
        &(1..=10)
            .map(|i| (i as f64, i.to_string()))
            .collect::<Vec<_>>(),
    );
    out.insert("publication.svg".into(), s.finish());
    let m = &r.values["nb00.report"];
    out.insert(
        "notebook_00.svg".into(),
        single_bar(
            "Five-trace diagnostic fixture",
            &["LPR", "GPR", "mean Delta_E", "NGD", "EGD"],
            &[
                m["lpr"].as_f64().unwrap(),
                m["gpr"].as_f64().unwrap(),
                m["mean_delta_e"].as_f64().unwrap(),
                m["ngd_all"].as_f64().unwrap(),
                m["egd"].as_f64().unwrap(),
            ],
            -0.5,
            0.7,
        ),
    );
    let mut s = Svg::new(
        1120.,
        500.,
        "Five-trace phone test — overestimation and defect partition",
    );
    let a = Ax {
        x: 80.,
        y: 85.,
        w: 400.,
        h: 270.,
        xmin: -0.6,
        xmax: 1.6,
        ymin: 0.,
        ymax: 1.,
    };
    a.draw(
        &mut s,
        "GPR - LPR = -0.40",
        "0 Local pass | 1 Global pass",
        "Rate",
    );
    for (i, v) in nums(&r.values["nb01.rates"]).into_iter().enumerate() {
        a.bar(&mut s, i as f64, 80., v, [COLORS[2], COLORS[0]][i]);
    }
    let counts = nums(&r.values["nb01.defect_counts"]);
    let mut start = 140_f64.to_radians();
    for (i, c) in counts.iter().enumerate() {
        let end = start + c / 5. * std::f64::consts::TAU;
        if *c > 0. {
            let (cx, cy, radius) = (790., 245., 125.);
            let (x1, y1) = (cx + radius * start.cos(), cy - radius * start.sin());
            let (x2, y2) = (cx + radius * end.cos(), cy - radius * end.sin());
            write!(s.body,"<path d=\"M {cx} {cy} L {x1:.3} {y1:.3} A {radius} {radius} 0 {} 0 {x2:.3} {y2:.3} Z\" fill=\"{}\" stroke=\"white\"/>",u8::from(*c>2.5),[COLORS[3],COLORS[0],COLORS[2]][i]).unwrap();
        }
        start = end;
    }
    s.text(
        790.,
        75.,
        "ZDR 60% | NGD 40% | PGD 0%",
        16.,
        "middle",
        "#253246",
    );
    legend(
        &mut s,
        630.,
        425.,
        &[
            ("Zero defect: 3", COLORS[3]),
            ("Negative defect: 2; positive defect: 0", COLORS[0]),
        ],
    );
    a.ticks(&mut s, &[(0., "LPR".into()), (1., "GPR".into())]);
    out.insert("notebook_01.svg".into(), s.finish());
    let mut s = Svg::new(
        1180.,
        570.,
        "Same dashboard, different defect distributions",
    );
    let a = Ax {
        x: 80.,
        y: 100.,
        w: 450.,
        h: 320.,
        xmin: 0.,
        xmax: 1.,
        ymin: 0.,
        ymax: 1.,
    };
    let grid = r.values["nb02.Delta_grid"].as_array().unwrap();
    for (i, row) in grid.iter().enumerate() {
        for (j, v) in row.as_array().unwrap().iter().enumerate() {
            let d = v.as_f64().unwrap();
            let fade = (235. * (1. - d.abs())) as u8;
            let color = if d < 0. {
                format!("#{:02x}{fade:02x}{fade:02x}", 235)
            } else {
                format!("#{fade:02x}{fade:02x}{:02x}", 235)
            };
            s.rect(
                a.x + j as f64 * a.w / 100.,
                a.y + (99 - i) as f64 * a.h / 100.,
                a.w / 100. + 0.02,
                a.h / 100. + 0.02,
                &color,
            );
        }
    }
    a.draw(
        &mut s,
        "Mean defect = GPR - LPR",
        "Local pass rate",
        "Global pass rate",
    );
    a.series(&mut s, &[0., 1.], &[0., 1.], "#222", "6 4");
    let (x, y) = a.xy(0.6, 0.2);
    s.circle(x, y, 5., "#111");
    s.text(
        x - 10.,
        y - 14.,
        "Both systems (0.60, 0.20)",
        12.,
        "end",
        "#111",
    );
    let b = Ax {
        x: 670.,
        w: 430.,
        xmin: -0.6,
        xmax: 2.6,
        ymax: 0.75,
        ..a
    };
    b.draw(&mut s, "Defect trichotomy", "0 NGD | 1 PGD | 2 ZDR", "Rate");
    for (j, k) in ["metrics_a", "metrics_b"].iter().enumerate() {
        for (i, key) in ["ngd_all", "pgd", "zdr"].iter().enumerate() {
            b.bar(
                &mut s,
                i as f64 + (j as f64 - 0.5) * 0.35,
                40.,
                r.values[&format!("nb02.{k}")][key].as_f64().unwrap(),
                [COLORS[0], COLORS[2]][j],
            );
        }
    }
    legend(
        &mut s,
        680.,
        490.,
        &[
            ("System A: EGD 0.40", COLORS[0]),
            ("System B: EGD 0.60", COLORS[2]),
        ],
    );
    s.text(
        80.,
        510.,
        "Heatmap uses all 10,000 computed grid values; original contour rendering is preserved.",
        11.,
        "start",
        "#526176",
    );
    b.ticks(
        &mut s,
        &[(0., "NGD".into()), (1., "PGD".into()), (2., "ZDR".into())],
    );
    out.insert("notebook_02.svg".into(), s.finish());
    let mut s = Svg::new(
        1200.,
        520.,
        "Boundary slice B — exact finite path identities, numerical action weights",
    );
    let positions = &r.values["nb03.pos"]["map"];
    let p: Vec<(f64, f64)> = positions
        .as_array()
        .unwrap()
        .iter()
        .map(|x| {
            (
                100. + x[1][0].as_f64().unwrap() * 1000.,
                440. - x[1][1].as_f64().unwrap() * 400.,
            )
        })
        .collect();
    for (from, to, color) in [
        (0, 1, "#222"),
        (1, 3, COLORS[0]),
        (0, 2, "#222"),
        (2, 3, COLORS[3]),
    ] {
        s.line(
            p[from].0,
            p[from].1,
            p[to].0,
            p[to].1,
            color,
            3.,
            if from == 1 { "6 4" } else { "" },
        );
        let (x, y) = ((p[from].0 + p[to].0) / 2., (p[from].1 + p[to].1) / 2.);
        s.rect(x - 115., y - 25., 230., 20., "white");
        s.text(
            x,
            y - 8.,
            if from == 0 {
                if to == 1 {
                    "A1=0.4; E1=1"
                } else {
                    "A1=0.6; E1=1"
                }
            } else if from == 1 {
                "A2=0.5; E2=1; Eg=0 (NGD)"
            } else {
                "A2=0.8; E2=1; Eg=1 (ZDR)"
            },
            12.,
            "middle",
            color,
        );
        let dx = p[to].0 - p[from].0;
        let dy = p[to].1 - p[from].1;
        let len = (dx * dx + dy * dy).sqrt();
        let ux = dx / len;
        let uy = dy / len;
        let tx = p[to].0 - 48. * ux;
        let ty = p[to].1 - 48. * uy;
        write!(
            s.body,
            "<polygon points=\"{tx:.3},{ty:.3} {:.3},{:.3} {:.3},{:.3}\" fill=\"{color}\"/>",
            tx - 12. * ux - 5. * uy,
            ty - 12. * uy + 5. * ux,
            tx - 12. * ux + 5. * uy,
            ty - 12. * uy - 5. * ux
        )
        .unwrap();
    }
    for (i, (x, y)) in p.iter().enumerate() {
        s.circle(
            *x,
            *y,
            43.,
            if i == 0 || i == 3 {
                COLORS[2]
            } else {
                COLORS[1]
            },
        );
        s.text(
            *x,
            *y + 4.,
            ["Sa_Init", "Sb1_CheckpointA", "Sb2_CheckpointB", "Sc_Goal"][i],
            11.,
            "middle",
            if i == 0 || i == 3 { "white" } else { "#111" },
        );
    }
    s.line(520., 60., 520., 425., COLORS[1], 1., "3 4");
    s.line(680., 60., 680., 425., COLORS[1], 1., "3 4");
    s.text(600., 57., "Boundary B", 14., "middle", COLORS[1]);
    s.text(
        600.,
        470.,
        &format!(
            "Direct {:.8} | composed {:.8} | broken-G3 residual {:.8}",
            val(r, "nb03.z_direct"),
            val(r, "nb03.z_composed_sum"),
            val(r, "nb03.r_eval")
        ),
        14.,
        "middle",
        "#253246",
    );
    out.insert("notebook_03.svg".into(), s.finish());
    let mut s = Svg::new(
        1250.,
        560.,
        "Detector guard — sample flags, not an adequacy certificate",
    );
    let labels = [
        "No listed",
        "Vacuous",
        "All reject",
        "Agreement",
        "Global accept",
        "Trivial cut",
    ];
    let cases = r.values["nb04.audit_cases"].as_array().unwrap();
    for (i, row) in r.values["nb04.status_matrix"]
        .as_array()
        .unwrap()
        .iter()
        .enumerate()
    {
        s.text(
            315.,
            145. + i as f64 * 55.,
            cases[i].as_str().unwrap(),
            12.,
            "end",
            "#253246",
        );
        for (j, v) in row.as_array().unwrap().iter().enumerate() {
            let on = v.as_u64() == Some(1);
            s.rect(
                330. + j as f64 * 145.,
                115. + i as f64 * 55.,
                142.,
                52.,
                if on { "#236da4" } else { "#edf4fa" },
            );
            if on {
                s.text(
                    401. + j as f64 * 145.,
                    145. + i as f64 * 55.,
                    if j == 0 { "CLEAR" } else { "FLAGGED" },
                    12.,
                    "middle",
                    "white",
                );
            }
        }
    }
    for (j, label) in labels.iter().enumerate() {
        s.text(401. + j as f64 * 145., 95., label, 12., "middle", "#253246");
    }
    s.text(625.,490.,"Unassessed singleton and confirmed terminal collapse remain distinct; all flags exported in numeric data.",13.,"middle","#526176");
    out.insert("notebook_04.svg".into(), s.finish());
    let mut s = Svg::new(
        1200.,
        580.,
        "Cancellation, product-of-experts, and illustrative density trade-offs",
    );
    let a = Ax {
        x: 80.,
        y: 100.,
        w: 460.,
        h: 300.,
        xmin: 0.,
        xmax: 1.,
        ymin: 0.,
        ymax: 1.,
    };
    a.draw(
        &mut s,
        "200-point density grid",
        "Active support density alpha",
        "Probability / rate",
    );
    let alpha = nums(&r.values["nb05.alpha"]);
    for (key, color, dash) in [
        ("C", COLORS[2], "6 4"),
        ("D", COLORS[0], "2 4"),
        ("S", COLORS[3], ""),
    ] {
        a.series(
            &mut s,
            &alpha,
            &nums(&r.values[&format!("nb05.{key}")]),
            color,
            dash,
        );
    }
    let best = val(r, "nb05.alpha_opt");
    let (x, y) = a.xy(best, val(r, "nb05.s_opt"));
    s.line(x, a.y, x, a.y + a.h, "#444", 1., "4 4");
    s.circle(x, y, 4., COLORS[3]);
    legend(
        &mut s,
        85.,
        470.,
        &[
            ("C=sqrt(alpha)", COLORS[2]),
            ("D=0.6 alpha^1.5; S=C(1-D)", COLORS[0]),
            (&format!("grid optimum alpha={best:.4}"), COLORS[3]),
        ],
    );
    let b = Ax {
        x: 675.,
        xmin: 1.,
        xmax: 14.,
        ..a
    };
    b.draw(
        &mut s,
        "Independent PoE refusal accumulation",
        "Number of experts K",
        "Probability",
    );
    let ks = nums(&r.values["nb05.K_vals"]);
    b.series(
        &mut s,
        &ks,
        &nums(&r.values["nb05.poe_pass"]),
        COLORS[2],
        "",
    );
    b.series(
        &mut s,
        &ks,
        &nums(&r.values["nb05.poe_refusal"]),
        COLORS[1],
        "6 4",
    );
    legend(
        &mut s,
        680.,
        470.,
        &[
            ("Acceptance = 0.95^K", COLORS[2]),
            ("Refusal = 1 - 0.95^K", COLORS[1]),
        ],
    );
    b.ticks(
        &mut s,
        &(1..=14)
            .map(|i| (i as f64, i.to_string()))
            .collect::<Vec<_>>(),
    );
    out.insert("notebook_05.svg".into(), s.finish());
    let m = &r.values["nb06.report"];
    out.insert(
        "notebook_06.svg".into(),
        single_bar(
            "Cancellation hides pointwise disagreement",
            &["Signed mean", "Absolute defect rate"],
            &[
                m["mean_delta_e"].as_f64().unwrap(),
                m["egd"].as_f64().unwrap(),
            ],
            -0.1,
            1.1,
        ),
    );
    let mut s = Svg::new(
        1100.,
        470.,
        "Five agent runs — local checks versus task outcome",
    );
    let a = Ax {
        x: 85.,
        y: 90.,
        w: 930.,
        h: 250.,
        xmin: -0.6,
        xmax: 4.6,
        ymin: -0.05,
        ymax: 1.35,
    };
    a.draw(&mut s, "", "Run index (0 through 4)", "Verdict (0 or 1)");
    for (j, key) in ["e1", "e2", "eg"].iter().enumerate() {
        for (i, v) in nums(&r.values[&format!("nb07.{key}")])
            .into_iter()
            .enumerate()
        {
            a.bar(
                &mut s,
                i as f64 + (j as f64 - 1.) * 0.2,
                28.,
                v,
                [COLORS[3], COLORS[2], COLORS[0]][j],
            );
        }
    }
    for (i, v) in nums(&r.values["nb07.delta"]).into_iter().enumerate() {
        if v < 0. {
            let (x, y) = a.xy(i as f64, 1.17);
            s.text(x, y, "NGD", 12., "middle", COLORS[0]);
        }
    }
    legend(
        &mut s,
        130.,
        408.,
        &[
            ("E1 local step 1", COLORS[3]),
            ("E2 local step 2", COLORS[2]),
            ("Eg global task", COLORS[0]),
        ],
    );
    a.ticks(
        &mut s,
        &(0..5)
            .map(|i| (i as f64, format!("run {}", i + 1)))
            .collect::<Vec<_>>(),
    );
    out.insert("notebook_07.svg".into(), s.finish());
    out
}
