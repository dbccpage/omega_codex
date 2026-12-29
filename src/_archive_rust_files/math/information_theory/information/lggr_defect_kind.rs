//! E15: exact defect-kind normal form with source/Omega enum and quotient correspondence.
use super::lggr_cancellation::Triple;
use super::lggr_diagnostic_quotient::{packet, source_kernel, target_setoid, Packet};
use super::lggr_local_quotient::{source_point, target_point};
use super::lggr_one_bit_reconstruction::{self as one_bit, Dashboard, Refusal};
use super::lggr_packet_insufficiency::packet_index;
use crate::spine::distinction::unary_factor;
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DefectKind {
    Ngd,
    Pgd,
    Zdr,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OmegaKind {
    Negative,
    Zero,
    Positive,
}
pub const KINDS: [DefectKind; 3] = [DefectKind::Ngd, DefectKind::Pgd, DefectKind::Zdr];
pub fn defect_kind(t: Triple) -> DefectKind {
    match (t.left && t.right, t.global) {
        (true, false) => DefectKind::Ngd,
        (false, true) => DefectKind::Pgd,
        _ => DefectKind::Zdr,
    }
}
pub fn omega_kind(t: Triple) -> OmegaKind {
    match i16::from(t.global) - i16::from(t.left && t.right) {
        -1 => OmegaKind::Negative,
        0 => OmegaKind::Zero,
        _ => OmegaKind::Positive,
    }
}
pub fn to_omega(k: DefectKind) -> OmegaKind {
    match k {
        DefectKind::Ngd => OmegaKind::Negative,
        DefectKind::Pgd => OmegaKind::Positive,
        DefectKind::Zdr => OmegaKind::Zero,
    }
}
pub fn from_omega(k: OmegaKind) -> DefectKind {
    match k {
        OmegaKind::Negative => DefectKind::Ngd,
        OmegaKind::Positive => DefectKind::Pgd,
        OmegaKind::Zero => DefectKind::Zdr,
    }
}
pub fn canonical_packet(k: DefectKind) -> Packet {
    match k {
        DefectKind::Ngd => Packet {
            delta: -1,
            ngd: true,
            pgd: false,
            zdr: false,
            egd: true,
        },
        DefectKind::Pgd => Packet {
            delta: 1,
            ngd: false,
            pgd: true,
            zdr: false,
            egd: true,
        },
        DefectKind::Zdr => Packet {
            delta: 0,
            ngd: false,
            pgd: false,
            zdr: true,
            egd: false,
        },
    }
}
pub fn classify_packet(p: Packet) -> Option<DefectKind> {
    match packet_index(p)? {
        0 => Some(DefectKind::Ngd),
        1 => Some(DefectKind::Zdr),
        2 => Some(DefectKind::Pgd),
        _ => None,
    }
}
pub fn from_local(k: DefectKind, local: bool) -> Result<Dashboard, Refusal> {
    one_bit::from_local(canonical_packet(k), local)
}
pub fn from_global(k: DefectKind, global: bool) -> Result<Dashboard, Refusal> {
    one_bit::from_global(canonical_packet(k), global)
}
fn b(v: bool) -> u8 {
    u8::from(v)
}
fn sc(k: DefectKind) -> u8 {
    match k {
        DefectKind::Ngd => 0,
        DefectKind::Pgd => 1,
        DefectKind::Zdr => 2,
    }
}
fn tc(k: OmegaKind) -> u8 {
    match k {
        OmegaKind::Negative => 0,
        OmegaKind::Zero => 1,
        OmegaKind::Positive => 2,
    }
}
fn raw_packet(delta: i8, flags: u8) -> Packet {
    Packet {
        delta,
        ngd: flags & 1 != 0,
        pgd: flags & 2 != 0,
        zdr: flags & 4 != 0,
        egd: flags & 8 != 0,
    }
}
pub fn comparison_text() -> String {
    let s = source_kernel();
    let t = target_setoid();
    let sl: Vec<_> = (0..8)
        .map(|i| {
            let x = source_point(i);
            2 * sc(defect_kind(x)) + b(x.left && x.right)
        })
        .collect();
    let sg: Vec<_> = (0..8)
        .map(|i| {
            let x = source_point(i);
            2 * sc(defect_kind(x)) + b(x.global)
        })
        .collect();
    let tl: Vec<_> = (0..8)
        .map(|i| {
            let x = target_point(i);
            2 * tc(omega_kind(x)) + b(x.left && x.right)
        })
        .collect();
    let tg: Vec<_> = (0..8)
        .map(|i| {
            let x = target_point(i);
            2 * tc(omega_kind(x)) + b(x.global)
        })
        .collect();
    let slf = unary_factor(s.zero_rel(), &sl).unwrap();
    let sgf = unary_factor(s.zero_rel(), &sg).unwrap();
    let tlf = unary_factor(t, &tl).unwrap();
    let tgf = unary_factor(t, &tg).unwrap();
    let mut out = String::new();
    for i in 0..8 {
        let x = source_point(i);
        let ox = target_point(7 - i);
        let p = packet(x);
        let q = s.class_of(i);
        let oq = t.class_label(7 - i);
        out += &format!(
            "C {i} {} {} {} {} {} {} {} {} {} {} {} {} {} {}\n",
            7 - i,
            p.delta,
            b(p.ngd),
            b(p.pgd),
            b(p.zdr),
            b(p.egd),
            b(x.left && x.right),
            b(x.global),
            sc(defect_kind(x)),
            tc(omega_kind(ox)),
            slf[q].unwrap(),
            sgf[q].unwrap(),
            tlf[oq].unwrap(),
            tgf[oq].unwrap()
        );
    }
    for i in 0..8 {
        for j in 0..8 {
            let x = source_point(i);
            let y = source_point(j);
            out += &format!(
                "P {i} {j} {} {} {} {} {} {}\n",
                b(packet(x) == packet(y)),
                b(defect_kind(x) == defect_kind(y)),
                b(sl[i] == sl[j]),
                b(sg[i] == sg[j]),
                b(s.zero_rel().holds(i, j)),
                b(t.holds(7 - i, 7 - j))
            );
        }
    }
    for k in KINDS {
        let p = canonical_packet(k);
        out += &format!(
            "K {} {} {} {} {} {} {} {}\n",
            sc(k),
            tc(to_omega(k)),
            sc(from_omega(to_omega(k))),
            p.delta,
            b(p.ngd),
            b(p.pgd),
            b(p.zdr),
            b(p.egd)
        );
    }
    for k in KINDS {
        for bit in [false, true] {
            let code = |r: Result<Dashboard, Refusal>| match r {
                Ok(d) => 2 * i8::from(d.local) + i8::from(d.global),
                Err(_) => -1,
            };
            out += &format!(
                "R {} {} {} {}\n",
                sc(k),
                b(bit),
                code(from_local(k, bit)),
                code(from_global(k, bit))
            );
        }
    }
    for delta in i8::MIN..=i8::MAX {
        for flags in 0..16 {
            out += &format!(
                "A {delta} {flags} {}\n",
                classify_packet(raw_packet(delta, flags))
                    .map(|k| i8::try_from(sc(k)).unwrap())
                    .unwrap_or(-1)
            );
        }
    }
    out
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn e15_exact_normal_forms_and_relations() {
        let mut fibers = [0; 3];
        let mut pe = 0;
        let mut de = 0;
        for i in 0..8 {
            let x = source_point(i);
            let k = defect_kind(x);
            fibers[usize::from(sc(k))] += 1;
            assert_eq!(packet(x), canonical_packet(k));
            assert_eq!(classify_packet(packet(x)), Some(k));
            assert_eq!(to_omega(k), omega_kind(target_point(7 - i)));
            for j in 0..8 {
                let y = source_point(j);
                let eq = packet(x) == packet(y);
                assert_eq!(eq, k == defect_kind(y));
                if eq {
                    pe += 1;
                }
                let diag = (x.left && x.right, x.global) == (y.left && y.right, y.global);
                if diag {
                    de += 1;
                }
                assert_eq!(
                    diag,
                    (k, x.left && x.right) == (defect_kind(y), y.left && y.right)
                );
                assert_eq!(diag, (k, x.global) == (defect_kind(y), y.global));
            }
        }
        assert_eq!(fibers, [1, 3, 4]);
        assert_eq!((pe, de), (26, 20));
        for k in KINDS {
            assert_eq!(from_omega(to_omega(k)), k);
        }
        for k in [OmegaKind::Negative, OmegaKind::Zero, OmegaKind::Positive] {
            assert_eq!(to_omega(from_omega(k)), k);
        }
    }
    #[test]
    fn e15_admission_and_both_verdict_reconstructions() {
        let mut accepted = 0;
        for delta in i8::MIN..=i8::MAX {
            for flags in 0..16 {
                let p = raw_packet(delta, flags);
                let expected = (0..8)
                    .find(|&i| packet(source_point(i)) == p)
                    .map(|i| defect_kind(source_point(i)));
                assert_eq!(classify_packet(p), expected);
                if expected.is_some() {
                    accepted += 1;
                }
            }
        }
        assert_eq!(accepted, 3);
        let mut ok = 0;
        let mut rejected = 0;
        for k in KINDS {
            for bit in [false, true] {
                for local in [false, true] {
                    let ds: Vec<_> = (0..8)
                        .map(source_point)
                        .filter(|x| {
                            defect_kind(*x) == k
                                && if local {
                                    (x.left && x.right) == bit
                                } else {
                                    x.global == bit
                                }
                        })
                        .map(|x| Dashboard {
                            local: x.left && x.right,
                            global: x.global,
                        })
                        .collect();
                    let got = if local {
                        from_local(k, bit)
                    } else {
                        from_global(k, bit)
                    };
                    if let Some(d) = ds.first() {
                        assert!(ds.iter().all(|x| x == d));
                        assert_eq!(got, Ok(*d));
                        ok += 1;
                    } else {
                        assert_eq!(got, Err(Refusal::IncompatibleVerdict));
                        rejected += 1;
                    }
                }
            }
        }
        assert_eq!((ok, rejected), (8, 4));
    }

    #[test]
    #[ignore = "requires pinned Lean; checks exact kind normal forms, enum transport and actual quotient factors"]
    fn e15_actual_lean_comparison() {
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .ancestors()
            .find(|p| p.join("lakefile.toml").is_file())
            .expect("repository root containing lakefile.toml")
            .to_path_buf();
        let text = comparison_text();
        assert_eq!(text.lines().count(), 4177);
        assert_eq!(
            std::fs::read_to_string(
                root.join("dag/derivations/09_information/der_9119/evidence/comparison.tsv")
            )
            .unwrap()
            .replace("\r\n", "\n"),
            text
        );
        let fresh = root.join(".lake/e15-fresh.tsv");
        std::fs::write(&fresh, &text).unwrap();
        let build = std::process::Command::new("lake")
            .args(["build", "WitnessedDifference.LggrIDefectKindNormalForm"])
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
                    "fm/lean/ProofChecks/DerivationSources/N09Information/Der9119/Evidence/E15Oracle.lean",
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
        assert_eq!(String::from_utf8(good.stdout).unwrap().trim(),"E15 VERIFIED: exact three-kind normal form; source/Omega quotient factors; 64 pairs; 4096 packets; both verdict reconstructions");
        let rows: Vec<_> = text.lines().map(str::to_owned).collect();
        let mut mutants = Vec::new();
        for (label, row, field, value, expected) in [
            ("carrier", 0, 2, "0", "carrier identity"),
            ("delta", 6, 3, "1", "full packet"),
            ("ngd", 6, 4, "0", "full packet"),
            ("pgd", 1, 5, "0", "full packet"),
            ("zdr", 0, 6, "0", "full packet"),
            ("egd", 1, 7, "0", "full packet"),
            ("local", 0, 8, "1", "local verdict"),
            ("global", 0, 9, "1", "global verdict"),
            ("source_kind", 0, 10, "0", "source kind"),
            ("target_kind", 0, 11, "2", "target kind"),
            ("source_local", 0, 12, "0", "source local factor"),
            ("source_global", 0, 13, "0", "source global factor"),
            ("target_local", 0, 14, "0", "target local factor"),
            ("target_global", 0, 15, "0", "target global factor"),
            ("packet_pair", 8, 3, "0", "packet equality"),
            ("kind_pair", 8, 4, "0", "kind equivalence"),
            ("local_pair", 8, 5, "0", "local pair equivalence"),
            ("global_pair", 8, 6, "0", "global pair equivalence"),
            ("source_diag", 8, 7, "0", "source diagnostic relation"),
            ("target_diag", 8, 8, "0", "target diagnostic relation"),
            ("forward_map", 73, 2, "1", "forward enum map"),
            ("inverse_map", 73, 3, "0", "inverse enum map"),
            ("canonical", 72, 4, "1", "canonical packet"),
            ("local_reconstruction", 79, 3, "3", "local reconstruction"),
            ("global_reconstruction", 79, 4, "3", "global reconstruction"),
            ("incompatible", 75, 3, "0", "local reconstruction"),
            ("accepted_kind", 2133, 3, "0", "packet classification"),
            ("malformed", 81, 3, "0", "packet classification"),
            ("admission_identity", 81, 1, "128", "admission identity"),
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
        assert_eq!(mutants.len(), 30);
        for (label, body, expected) in mutants {
            let p = root.join(format!(".lake/e15-mutant-{label}.tsv"));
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
