//! E14: full packet plus either absolute verdict; reject malformed or impossible inputs.
use super::lggr_diagnostic_quotient::{
    factor_packet, packet, source_kernel, target_setoid, Packet,
};
use super::lggr_local_quotient::{source_point, target_point};
use super::lggr_packet_insufficiency::packet_index;
use crate::spine::distinction::unary_factor;
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Dashboard {
    pub local: bool,
    pub global: bool,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    MalformedPacket,
    IncompatibleVerdict,
}
pub fn from_local(p: Packet, local: bool) -> Result<Dashboard, Refusal> {
    packet_index(p).ok_or(Refusal::MalformedPacket)?;
    let global = i16::from(p.delta) + i16::from(local);
    match global {
        0 | 1 => Ok(Dashboard {
            local,
            global: global == 1,
        }),
        _ => Err(Refusal::IncompatibleVerdict),
    }
}
pub fn from_global(p: Packet, global: bool) -> Result<Dashboard, Refusal> {
    packet_index(p).ok_or(Refusal::MalformedPacket)?;
    let local = i16::from(global) - i16::from(p.delta);
    match local {
        0 | 1 => Ok(Dashboard {
            local: local == 1,
            global,
        }),
        _ => Err(Refusal::IncompatibleVerdict),
    }
}
fn b(v: bool) -> u8 {
    u8::from(v)
}
fn code(r: Result<Dashboard, Refusal>) -> i8 {
    match r {
        Ok(d) => 2 * i8::from(d.local) + i8::from(d.global),
        Err(Refusal::MalformedPacket) => -2,
        Err(Refusal::IncompatibleVerdict) => -1,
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
    let sv: Vec<_> = (0..8).map(|i| packet(source_point(i))).collect();
    let tv: Vec<_> = (0..8).map(|i| packet(target_point(i))).collect();
    let sf = factor_packet(s.zero_rel(), &sv).unwrap();
    let tf = factor_packet(t, &tv).unwrap();
    let lv: Vec<_> = (0..8)
        .map(|i| {
            let x = source_point(i);
            b(x.left && x.right)
        })
        .collect();
    let gv: Vec<_> = (0..8).map(|i| b(source_point(i).global)).collect();
    let tl: Vec<_> = lv.iter().rev().copied().collect();
    let tg: Vec<_> = gv.iter().rev().copied().collect();
    let slf = unary_factor(s.zero_rel(), &lv).unwrap();
    let sgf = unary_factor(s.zero_rel(), &gv).unwrap();
    let tlf = unary_factor(t, &tl).unwrap();
    let tgf = unary_factor(t, &tg).unwrap();
    let mut out = String::new();
    for i in 0..8 {
        let sc = s.class_of(i);
        let tc = t.class_label(7 - i);
        let p = sf[sc].unwrap();
        assert_eq!(tf[tc], Some(p));
        out += &format!(
            "C {i} {} {} {} {} {} {} {} {} {} {} {} {} {} {}\n",
            7 - i,
            lv[i],
            gv[i],
            p.delta,
            b(p.ngd),
            b(p.pgd),
            b(p.zdr),
            b(p.egd),
            code(from_local(p, lv[i] == 1)),
            code(from_global(p, gv[i] == 1)),
            slf[sc].unwrap(),
            sgf[sc].unwrap(),
            tlf[tc].unwrap(),
            tgf[tc].unwrap()
        );
    }
    for i in 0..8 {
        for j in 0..8 {
            out += &format!(
                "P {i} {j} {} {} {} {}\n",
                b((sv[i], lv[i]) == (sv[j], lv[j])),
                b((sv[i], gv[i]) == (sv[j], gv[j])),
                b(s.zero_rel().holds(i, j)),
                b(t.holds(7 - i, 7 - j))
            );
        }
    }
    for delta in i8::MIN..=i8::MAX {
        for flags in 0..16 {
            for bit in [false, true] {
                let p = raw_packet(delta, flags);
                out += &format!(
                    "A {delta} {flags} {} {} {}\n",
                    b(bit),
                    code(from_local(p, bit)),
                    code(from_global(p, bit))
                );
            }
        }
    }
    out
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn e14_both_reconstructions_and_all_relations() {
        let s = source_kernel().zero_rel();
        let mut equal_pairs = 0;
        for i in 0..8 {
            let x = source_point(i);
            let d = Dashboard {
                local: x.left && x.right,
                global: x.global,
            };
            let p = packet(x);
            assert_eq!(from_local(p, d.local), Ok(d));
            assert_eq!(from_global(p, d.global), Ok(d));
            for j in 0..8 {
                let y = source_point(j);
                let q = packet(y);
                let lp = (p, d.local) == (q, y.left && y.right);
                let gp = (p, d.global) == (q, y.global);
                assert_eq!(lp, s.holds(i, j));
                assert_eq!(gp, s.holds(i, j));
                if s.holds(i, j) {
                    equal_pairs += 1;
                }
            }
        }
        assert_eq!(equal_pairs, 20);
        // The zero packet needs the supplied bit: both absolute dashboards remain possible.
        let p = packet(source_point(0));
        assert_eq!(
            from_local(p, false),
            Ok(Dashboard {
                local: false,
                global: false
            })
        );
        assert_eq!(
            from_global(p, true),
            Ok(Dashboard {
                local: true,
                global: true
            })
        );
    }
    #[test]
    fn e14_exhaustive_admission_and_independent_trace_oracle() {
        let mut local_ok = 0;
        let mut global_ok = 0;
        let mut incompatible = 0;
        let mut malformed = 0;
        for delta in i8::MIN..=i8::MAX {
            for flags in 0..16 {
                for bit in [false, true] {
                    let p = raw_packet(delta, flags);
                    for use_local in [true, false] {
                        let expected = (0..8)
                            .filter_map(|i| {
                                let t = source_point(i);
                                let d = Dashboard {
                                    local: t.left && t.right,
                                    global: t.global,
                                };
                                (packet(t) == p
                                    && if use_local {
                                        d.local == bit
                                    } else {
                                        d.global == bit
                                    })
                                .then_some(d)
                            })
                            .collect::<Vec<_>>();
                        let actual = if use_local {
                            from_local(p, bit)
                        } else {
                            from_global(p, bit)
                        };
                        if let Some(d) = expected.first() {
                            assert!(expected.iter().all(|x| x == d));
                            assert_eq!(actual, Ok(*d));
                            if use_local {
                                local_ok += 1
                            } else {
                                global_ok += 1
                            }
                        } else if (0..8).any(|i| packet(source_point(i)) == p) {
                            assert_eq!(actual, Err(Refusal::IncompatibleVerdict));
                            incompatible += 1;
                        } else {
                            assert_eq!(actual, Err(Refusal::MalformedPacket));
                            malformed += 1;
                        }
                    }
                }
            }
        }
        assert_eq!(
            (local_ok, global_ok, incompatible, malformed),
            (4, 4, 4, 16372)
        );
    }
    #[test]
    #[ignore = "requires pinned Lean; checks both guarded reconstructions and actual full-packet quotient factors"]
    fn e14_actual_lean_comparison() {
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .ancestors()
            .find(|p| p.join("lakefile.toml").is_file())
            .expect("repository root containing lakefile.toml")
            .to_path_buf();
        let text = comparison_text();
        assert_eq!(text.lines().count(), 8264);
        assert_eq!(
            std::fs::read_to_string(
                root.join("dag/derivations/09_information/der_9118/evidence/comparison.tsv")
            )
            .unwrap()
            .replace("\r\n", "\n"),
            text
        );
        let fresh = root.join(".lake/e14-fresh.tsv");
        std::fs::write(&fresh, &text).unwrap();
        let build = std::process::Command::new("lake")
            .args(["build", "WitnessedDifference.LggrIOneBitReconstruction"])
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
                    "fm/lean/ProofChecks/DerivationSources/N09Information/Der9118/Evidence/E14Oracle.lean",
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
        assert_eq!(String::from_utf8(good.stdout).unwrap().trim(),"E14 VERIFIED: both one-bit reconstructions; actual source/Omega quotient factors; 64 pairs; 8192 packet/bit inputs");
        let rows: Vec<_> = text.lines().map(str::to_owned).collect();
        let mut mutants = Vec::new();
        for (label, row, field, value, expected) in [
            ("carrier", 0, 2, "0", "carrier identity"),
            ("local", 0, 3, "1", "local verdict"),
            ("global", 0, 4, "1", "global verdict"),
            ("delta", 6, 5, "1", "full packet"),
            ("ngd", 6, 6, "0", "full packet"),
            ("pgd", 1, 7, "0", "full packet"),
            ("zdr", 7, 8, "0", "full packet"),
            ("egd", 6, 9, "0", "full packet"),
            ("recover_local", 0, 10, "3", "local reconstruction"),
            ("recover_global", 0, 11, "3", "global reconstruction"),
            ("source_local", 0, 12, "1", "source local factor"),
            ("source_global", 0, 13, "1", "source global factor"),
            ("target_local", 0, 14, "1", "target local factor"),
            ("target_global", 0, 15, "1", "target global factor"),
            ("pair_local", 8, 3, "0", "local pair equivalence"),
            ("pair_global", 8, 4, "0", "global pair equivalence"),
            ("source_diag", 8, 5, "0", "source diagnostic relation"),
            ("target_diag", 8, 6, "0", "target diagnostic relation"),
            ("admit_local", 4176, 4, "3", "local admission"),
            ("admit_global", 4176, 5, "3", "global admission"),
            ("incompatible", 4154, 4, "0", "local admission"),
            ("malformed", 72, 4, "0", "local admission"),
            ("signed_identity", 72, 1, "128", "admission identity"),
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
        assert_eq!(mutants.len(), 24);
        for (label, body, expected) in mutants {
            let p = root.join(format!(".lake/e14-mutant-{label}.tsv"));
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
