//! E17: exact carrier kernels and quotient adapters on explicitly bounded finite tables.
use crate::spine::distinction::{unary_factor, FinKernel, Rel};
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    CarrierSize,
    CodomainSize,
    ImageValue,
    EvaluatorShape,
    EvaluatorValue,
    Point,
    Class,
    NotCollision,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Carrier {
    image: Vec<u8>,
    values: usize,
}
impl Carrier {
    pub fn new(image: &[u8], values: usize) -> Result<Self, Refusal> {
        if image.len() > 8 {
            return Err(Refusal::CarrierSize);
        }
        if values > 8 {
            return Err(Refusal::CodomainSize);
        }
        if image.iter().any(|v| usize::from(*v) >= values) {
            return Err(Refusal::ImageValue);
        }
        Ok(Self {
            image: image.to_vec(),
            values,
        })
    }
    pub fn source_kernel(&self) -> FinKernel {
        let n = self.image.len();
        FinKernel {
            n,
            delta: (0..n)
                .map(|i| {
                    (0..n)
                        .map(|j| u8::from(self.image[i] == self.image[j]))
                        .collect()
                })
                .collect(),
            zero: vec![false, true],
        }
    }
    pub fn target_relation(&self) -> Rel {
        let n = self.image.len();
        Rel::from_fn(n, |i, j| self.image[n - 1 - i] == self.image[n - 1 - j])
    }
    pub fn to_target_class(&self, label: usize) -> Result<usize, Refusal> {
        let n = self.image.len();
        let s = self.source_kernel();
        if label >= n || s.class_of(label) != label {
            return Err(Refusal::Class);
        }
        Ok(self.target_relation().class_label(n - 1 - label))
    }
    pub fn from_target_class(&self, label: usize) -> Result<usize, Refusal> {
        let n = self.image.len();
        let t = self.target_relation();
        if label >= n || t.class_label(label) != label {
            return Err(Refusal::Class);
        }
        Ok(self.source_kernel().class_of(n - 1 - label))
    }
    pub fn keys(&self) -> (Vec<Option<u8>>, Vec<Option<u8>>) {
        let reversed: Vec<_> = self.image.iter().rev().copied().collect();
        (
            unary_factor(self.source_kernel().zero_rel(), &self.image).unwrap(),
            unary_factor(self.target_relation(), &reversed).unwrap(),
        )
    }
    pub fn readouts(
        &self,
        evaluator: &[u8],
    ) -> Result<(Vec<Option<u8>>, Vec<Option<u8>>), Refusal> {
        if evaluator.len() != self.values {
            return Err(Refusal::EvaluatorShape);
        }
        if evaluator.iter().any(|v| *v > 1) {
            return Err(Refusal::EvaluatorValue);
        }
        let v: Vec<_> = self
            .image
            .iter()
            .map(|x| evaluator[usize::from(*x)])
            .collect();
        let reversed: Vec<_> = v.iter().rev().copied().collect();
        Ok((
            unary_factor(self.source_kernel().zero_rel(), &v).unwrap(),
            unary_factor(self.target_relation(), &reversed).unwrap(),
        ))
    }
    pub fn carrier_verdicts_agree(
        &self,
        evaluator: &[u8],
        i: usize,
        j: usize,
    ) -> Result<bool, Refusal> {
        let (sf, _) = self.readouts(evaluator)?;
        if i >= self.image.len() || j >= self.image.len() {
            return Err(Refusal::Point);
        }
        if self.image[i] != self.image[j] {
            return Err(Refusal::NotCollision);
        }
        let s = self.source_kernel();
        Ok(sf[s.class_of(i)] == sf[s.class_of(j)])
    }
}
fn digits(base: usize, mut code: usize, n: usize) -> Vec<u8> {
    (0..n)
        .map(|_| {
            let v = (code % base) as u8;
            code /= base;
            v
        })
        .collect()
}
fn csv<T: std::fmt::Display>(v: impl IntoIterator<Item = T>) -> String {
    let xs: Vec<_> = v.into_iter().map(|x| x.to_string()).collect();
    if xs.is_empty() {
        "-".into()
    } else {
        xs.join(",")
    }
}
fn opts<T: std::fmt::Display>(v: impl IntoIterator<Item = Option<T>>) -> String {
    csv(v
        .into_iter()
        .map(|x| x.map(|v| v.to_string()).unwrap_or("x".into())))
}
pub fn comparison_text() -> String {
    let mut out = String::new();
    for n in 0..=4 {
        for m in 0usize..=4 {
            for code in 0..m.pow(n as u32) {
                let image = digits(m, code, n);
                let c = Carrier::new(&image, m).unwrap();
                let s = c.source_kernel();
                let t = c.target_relation();
                let sc: Vec<_> = (0..n).map(|i| s.class_of(i)).collect();
                let tc: Vec<_> = (0..n).map(|i| t.class_label(i)).collect();
                let (sk, tk) = c.keys();
                let forward: Vec<_> = (0..n).map(|i| c.to_target_class(i).ok()).collect();
                let backward: Vec<_> = (0..n).map(|i| c.from_target_class(i).ok()).collect();
                let sr: Vec<_> = sc
                    .iter()
                    .map(|i| c.from_target_class(c.to_target_class(*i).unwrap()).unwrap())
                    .collect();
                let tr: Vec<_> = tc
                    .iter()
                    .map(|i| c.to_target_class(c.from_target_class(*i).unwrap()).unwrap())
                    .collect();
                out += &format!(
                    "M {n} {m} {code} {} {} {} {} {} {} {} {} {} {}\n",
                    csv(image.iter()),
                    s.class_count(),
                    csv(sc.iter()),
                    csv(tc.iter()),
                    opts(sk.iter().copied()),
                    opts(tk.iter().copied()),
                    opts(forward),
                    opts(backward),
                    csv(sr),
                    csv(tr)
                );
                for i in 0..n {
                    for j in 0..n {
                        out += &format!(
                            "P {n} {m} {code} {i} {j} {} {} {} {} {} {} {}\n",
                            u8::from(image[i] == image[j]),
                            u8::from(s.zero_rel().holds(i, j)),
                            u8::from(t.holds(n - 1 - i, n - 1 - j)),
                            u8::from(sc[i] == sc[j]),
                            u8::from(tc[n - 1 - i] == tc[n - 1 - j]),
                            u8::from(sk[sc[i]] == sk[sc[j]]),
                            u8::from(tk[tc[n - 1 - i]] == tk[tc[n - 1 - j]])
                        );
                    }
                }
                for ec in 0..(1usize << m) {
                    let e = digits(2, ec, m);
                    let (sf, tf) = c.readouts(&e).unwrap();
                    let sv: Vec<_> = image.iter().map(|i| e[usize::from(*i)]).collect();
                    let tv: Vec<_> = sv.iter().rev().copied().collect();
                    let agreement: Vec<_> = (0..n)
                        .flat_map(|i| (0..n).map(move |j| (i, j)))
                        .map(|(i, j)| c.carrier_verdicts_agree(&e, i, j).ok().map(u8::from))
                        .collect();
                    out += &format!(
                        "R {n} {m} {code} {ec} {} {} {} {} {} {}\n",
                        csv(e.iter()),
                        csv(sv),
                        csv(tv),
                        opts(sf),
                        opts(tf),
                        opts(agreement)
                    );
                }
            }
        }
    }
    out
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn e17_every_small_projection_and_evaluator() {
        let (mut maps, mut pairs, mut readouts, mut empty, mut singleton) = (0, 0, 0, 0, 0);
        for n in 0..=4 {
            for m in 0usize..=4 {
                for code in 0..m.pow(n as u32) {
                    let image = digits(m, code, n);
                    let c = Carrier::new(&image, m).unwrap();
                    let s = c.source_kernel();
                    let t = c.target_relation();
                    let (sk, tk) = c.keys();
                    maps += 1;
                    pairs += n * n;
                    assert!(s.laws_hold());
                    assert!(t.is_equivalence());
                    let distinct: std::collections::BTreeSet<_> = image.iter().collect();
                    assert_eq!(s.class_count(), distinct.len());
                    assert_eq!(t.class_count(), distinct.len());
                    if n == 0 {
                        empty += 1;
                        assert_eq!(s.class_count(), 0);
                        assert!(sk.is_empty() && tk.is_empty());
                        assert_eq!(c.to_target_class(0), Err(Refusal::Class));
                        assert_eq!(c.from_target_class(0), Err(Refusal::Class));
                    }
                    if n == 1 {
                        singleton += 1;
                        assert_eq!(s.class_count(), 1);
                    }
                    for i in 0..n {
                        let sc = s.class_of(i);
                        let tc = t.class_label(n - 1 - i);
                        assert_eq!(c.to_target_class(sc), Ok(tc));
                        assert_eq!(c.from_target_class(tc), Ok(sc));
                        assert_eq!(sk[sc], Some(image[i]));
                        assert_eq!(tk[tc], Some(image[i]));
                        for j in 0..n {
                            let collide = image[i] == image[j];
                            assert_eq!(s.zero_rel().holds(i, j), collide);
                            assert_eq!(t.holds(n - 1 - i, n - 1 - j), collide);
                            assert_eq!(sc == s.class_of(j), collide);
                            assert_eq!(tc == t.class_label(n - 1 - j), collide);
                        }
                    }
                    for ec in 0..1usize << m {
                        readouts += 1;
                        let e = digits(2, ec, m);
                        let (sf, tf) = c.readouts(&e).unwrap();
                        for i in 0..n {
                            assert_eq!(sf[s.class_of(i)], Some(e[usize::from(image[i])]));
                            assert_eq!(
                                tf[t.class_label(n - 1 - i)],
                                Some(e[usize::from(image[i])])
                            );
                            for j in 0..n {
                                assert_eq!(
                                    c.carrier_verdicts_agree(&e, i, j),
                                    if image[i] == image[j] {
                                        Ok(true)
                                    } else {
                                        Err(Refusal::NotCollision)
                                    }
                                );
                            }
                        }
                    }
                }
            }
        }
        assert_eq!(
            (maps, pairs, readouts, empty, singleton),
            (499, 6694, 6559, 5, 10)
        );
        // Exact historical E17 Python fixture, represented by total finite tables.
        assert_eq!(
            Carrier::new(&[0, 0], 1)
                .unwrap()
                .carrier_verdicts_agree(&[1], 1, 0),
            Ok(true)
        );
        // A constant evaluator does not turn distinct carrier classes into a collision.
        assert_eq!(
            Carrier::new(&[0, 1], 2)
                .unwrap()
                .carrier_verdicts_agree(&[1, 1], 0, 1),
            Err(Refusal::NotCollision)
        );
        // The API admits up to eight points: exercise the u64 top bit and unused codomain values.
        for image in [
            vec![0, 1, 2, 3, 4, 5, 6, 7],
            vec![7; 8],
            vec![7, 0, 7, 3, 0, 3, 7, 0],
        ] {
            let c = Carrier::new(&image, 8).unwrap();
            let s = c.source_kernel();
            let t = c.target_relation();
            let (sk, tk) = c.keys();
            assert!(s.laws_hold());
            assert!(t.is_equivalence());
            let distinct: std::collections::BTreeSet<_> = image.iter().collect();
            assert_eq!(s.class_count(), distinct.len());
            for i in 0..8 {
                let sc = s.class_of(i);
                let tc = t.class_label(7 - i);
                assert_eq!(c.to_target_class(sc), Ok(tc));
                assert_eq!(c.from_target_class(tc), Ok(sc));
                assert_eq!(sk[sc], Some(image[i]));
                assert_eq!(tk[tc], Some(image[i]));
                for j in 0..8 {
                    let eq = image[i] == image[j];
                    assert_eq!(s.zero_rel().holds(i, j), eq);
                    assert_eq!(t.holds(7 - i, 7 - j), eq);
                    assert_eq!(sc == s.class_of(j), eq);
                }
            }
            for ec in 0..256 {
                let e = digits(2, ec, 8);
                let (sf, tf) = c.readouts(&e).unwrap();
                for i in 0..8 {
                    let expected = Some(e[usize::from(image[i])]);
                    assert_eq!(sf[s.class_of(i)], expected);
                    assert_eq!(tf[t.class_label(7 - i)], expected);
                }
            }
        }
    }
    #[test]
    fn e17_refuses_invalid_maps_classes_and_readouts() {
        assert_eq!(Carrier::new(&[0; 9], 1), Err(Refusal::CarrierSize));
        for m in 9..=255 {
            assert_eq!(Carrier::new(&[], m), Err(Refusal::CodomainSize));
        }
        for m in 0..=8 {
            for v in m..=255 {
                assert_eq!(Carrier::new(&[v as u8], m), Err(Refusal::ImageValue));
            }
        }
        let c = Carrier::new(&[0, 0, 2, 2], 3).unwrap();
        for label in [1, 3, 4, 8, usize::MAX] {
            assert_eq!(c.to_target_class(label), Err(Refusal::Class));
            assert_eq!(c.from_target_class(label), Err(Refusal::Class));
        }
        for n in [0, 1, 2, 4, 9] {
            assert_eq!(c.readouts(&vec![0; n]), Err(Refusal::EvaluatorShape));
        }
        for i in 0..3 {
            for v in 2..=255 {
                let mut e = [0; 3];
                e[i] = v;
                assert_eq!(c.readouts(&e), Err(Refusal::EvaluatorValue));
            }
        }
        for i in [4, 8, usize::MAX] {
            assert_eq!(
                c.carrier_verdicts_agree(&[0, 0, 0], i, 0),
                Err(Refusal::Point)
            );
            assert_eq!(
                c.carrier_verdicts_agree(&[0, 0, 0], 0, i),
                Err(Refusal::Point)
            );
        }
        assert_eq!(
            Carrier::new(&[], 0).unwrap().readouts(&[]),
            Ok((vec![], vec![]))
        );
        assert_eq!(
            Carrier::new(&[], 0)
                .unwrap()
                .carrier_verdicts_agree(&[], 0, 0),
            Err(Refusal::Point)
        );
    }
    #[test]
    #[ignore = "requires pinned Lean; checks carrier kernels, actual quotient maps and every finite evaluator"]
    fn e17_actual_lean_comparison() {
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .ancestors()
            .find(|p| p.join("lakefile.toml").is_file())
            .expect("repository root containing lakefile.toml")
            .to_path_buf();
        let text = comparison_text();
        assert_eq!(text.lines().count(), 13752);
        assert_eq!(
            std::fs::read_to_string(
                root.join("dag/derivations/09_information/der_9121/evidence/comparison.tsv")
            )
            .unwrap()
            .replace("\r\n", "\n"),
            text
        );
        let fresh = root.join(".lake/e17-fresh.tsv");
        std::fs::write(&fresh, &text).unwrap();
        let build = std::process::Command::new("lake")
            .args(["build", "WitnessedDifference.LggrICarrierKernel"])
            .current_dir(&root)
            .output()
            .unwrap();
        assert!(
            build.status.success(),
            "{}{}",
            String::from_utf8_lossy(&build.stdout),
            String::from_utf8_lossy(&build.stderr)
        );
        let run = |p: &std::path::Path| {
            std::process::Command::new("lake")
                .args([
                    "env",
                    "lean",
                    "--run",
                    "fm/lean/ProofChecks/DerivationSources/N09Information/Der9121/Evidence/E17Oracle.lean",
                ])
                .arg(p)
                .current_dir(&root)
                .output()
                .unwrap()
        };
        let good = run(&fresh);
        assert!(
            good.status.success(),
            "{}{}",
            String::from_utf8_lossy(&good.stdout),
            String::from_utf8_lossy(&good.stderr)
        );
        assert_eq!(String::from_utf8(good.stdout).unwrap().trim(),"E17 VERIFIED: 499 projections; 6694 pairs; 6559 evaluators; actual quotient maps, equality, keys and readouts; empty and singleton carriers");
        let rows: Vec<_> = text.lines().map(str::to_owned).collect();
        let mut mutants = Vec::new();
        for (label, row, field, value, expected) in [
            ("map_identity", 3195, 2, "3", "projection identity"),
            ("image", 3195, 4, "1,0,1,1", "projection image"),
            ("classes", 3195, 5, "1", "class count"),
            ("source_labels", 3195, 6, "0,0,0,0", "source labels"),
            ("target_labels", 3195, 7, "0,0,0,0", "target labels"),
            ("source_key", 3195, 8, "1,x,1,x", "source quotient key"),
            ("target_key", 3195, 9, "0,x,0,x", "target quotient key"),
            ("forward", 3195, 10, "0,x,2,x", "forward quotient map"),
            ("backward", 3195, 11, "0,x,2,x", "backward quotient map"),
            ("left_inverse", 3195, 12, "0,0,0,0", "source inverse"),
            ("right_inverse", 3195, 13, "0,0,0,0", "target inverse"),
            ("empty_classes", 0, 5, "1", "class count"),
            ("empty_key", 0, 8, "0", "source quotient key"),
            ("empty_map", 0, 11, "0", "backward quotient map"),
            ("singleton_classes", 36, 5, "0", "class count"),
            ("pair_identity", 3198, 5, "0", "pair identity"),
            ("collision", 3198, 6, "1", "carrier collision"),
            ("source_zero", 3198, 7, "1", "source zero relation"),
            ("target_zero", 3198, 8, "1", "target zero relation"),
            ("source_equality", 3198, 9, "1", "source quotient equality"),
            ("target_equality", 3198, 10, "1", "target quotient equality"),
            ("source_key_equality", 3198, 11, "1", "source key equality"),
            ("target_key_equality", 3198, 12, "1", "target key equality"),
            ("readout_identity", 3213, 4, "0", "readout identity"),
            ("evaluator", 3213, 5, "0,1", "evaluator values"),
            ("source_verdicts", 3213, 6, "0,1,0,0", "source verdicts"),
            ("target_verdicts", 3213, 7, "1,0,1,1", "target verdicts"),
            (
                "source_readout",
                3213,
                8,
                "0,x,0,x",
                "source readout factor",
            ),
            (
                "target_readout",
                3213,
                9,
                "1,x,1,x",
                "target readout factor",
            ),
            (
                "guarded_agreement",
                3213,
                10,
                "1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1",
                "guarded verdict agreement",
            ),
            ("reflexivity", 3196, 9, "0", "source quotient equality"),
        ] {
            let mut m = rows.clone();
            let mut f: Vec<_> = m[row].split(' ').map(str::to_owned).collect();
            assert_ne!(f[field], value);
            f[field] = value.into();
            m[row] = f.join(" ");
            mutants.push((label, m.join("\n") + "\n", expected));
        }
        mutants.push((
            "coverage",
            rows[..rows.len() - 1].join("\n") + "\n",
            "row coverage",
        ));
        assert_eq!(mutants.len(), 32);
        for (label, body, expected) in mutants {
            let p = root.join(".lake/e17-corrupted.tsv");
            std::fs::write(&p, body).unwrap();
            let bad = run(&p);
            let log = format!(
                "{}{}",
                String::from_utf8_lossy(&bad.stdout),
                String::from_utf8_lossy(&bad.stderr)
            );
            assert!(!bad.status.success(), "survived {label}");
            assert!(log.contains(expected), "{label}: {log}");
        }
    }
}
