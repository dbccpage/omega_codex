//! E13: the exact full-packet collision 111 versus 000 and absent verdict readouts.
use super::lggr_diagnostic_quotient::{
    packet, source_kernel as diagnostic_kernel, target_setoid, Packet,
};
use super::lggr_local_quotient::source_point;
#[cfg(test)]
use super::lggr_local_quotient::target_point;
use crate::spine::distinction::Rel;
#[cfg(test)]
use crate::spine::distinction::unary_factor;
/// Equality of all five fields. This relation has three classes, versus four diagnostics.
pub fn packet_relation() -> Rel {
    Rel::from_fn(8, |i, j| packet(source_point(i)) == packet(source_point(j)))
}
/// Only the three exact legal packets are admitted. A packet is not an absolute verdict.
pub fn packet_index(p: Packet) -> Option<usize> {
    match (p.delta, p.ngd, p.pgd, p.zdr, p.egd) {
        (-1, true, false, false, true) => Some(0),
        (0, false, false, true, false) => Some(1),
        (1, false, true, false, true) => Some(2),
        _ => None,
    }
}
fn b(v: bool) -> u8 {
    u8::from(v)
}
/// Exhaust all Boolean readouts on the three legal packet values.
pub fn recovery(code: u8) -> Option<(bool, bool)> {
    if code >= 8 {
        return None;
    }
    let value = |i| {
        let k = packet_index(packet(source_point(i))).unwrap();
        (code >> k) & 1 == 1
    };
    Some((
        (0..8).all(|i| {
            let t = source_point(i);
            value(i) == (t.left && t.right)
        }),
        (0..8).all(|i| value(i) == source_point(i).global),
    ))
}
pub fn comparison_text() -> String {
    let s = diagnostic_kernel();
    let t = target_setoid();
    let mut out = String::new();
    for i in 0..8 {
        let x = source_point(i);
        let p = packet(x);
        out += &format!(
            "C {i} {} {} {} {} {} {} {} {}\n",
            7 - i,
            b(x.left && x.right),
            b(x.global),
            p.delta,
            b(p.ngd),
            b(p.pgd),
            b(p.zdr),
            b(p.egd)
        );
    }
    for i in 0..8 {
        for j in 0..8 {
            let x = source_point(i);
            let y = source_point(j);
            out += &format!(
                "P {i} {j} {} {} {} {} {} {}\n",
                b(packet(x) == packet(y)),
                b(s.zero_rel().holds(i, j)),
                b(t.holds(7 - i, 7 - j)),
                b((x.left && x.right) != (y.left && y.right)),
                b(x.global != y.global),
                b(packet_index(packet(x)) == packet_index(packet(y)))
            );
        }
    }
    for code in 0..8 {
        let (l, g) = recovery(code).unwrap();
        out += &format!("F {code} {} {}\n", b(l), b(g));
    }
    let x = source_point(7);
    let y = source_point(0);
    out += &format!(
        "W 7 0 {} {} {} {}\n",
        b(packet(x) == packet(y)),
        b((x.left && x.right) != (y.left && y.right)),
        b(x.global != y.global),
        b(!s.zero_rel().holds(7, 0))
    );
    out
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn e13_exact_named_witness_and_all_fields() {
        let x = source_point(7);
        let y = source_point(0);
        assert_eq!((x.left, x.right, x.global), (true, true, true));
        assert_eq!((y.left, y.right, y.global), (false, false, false));
        let expected = Packet {
            delta: 0,
            ngd: false,
            pgd: false,
            zdr: true,
            egd: false,
        };
        assert_eq!(packet(x), expected);
        assert_eq!(packet(y), expected);
        assert_ne!(x.left && x.right, y.left && y.right);
        assert_ne!(x.global, y.global);
        assert!(!diagnostic_kernel().zero_rel().holds(7, 0));
        assert_eq!(target_point(0), x);
        assert_eq!(target_point(7), y);
    }
    #[test]
    fn e13_all_pairs_and_factor_obstruction() {
        let p = packet_relation();
        let d = diagnostic_kernel().zero_rel();
        assert!(p.is_equivalence());
        let local: Vec<_> = (0..8)
            .map(|i| {
                let t = source_point(i);
                b(t.left && t.right)
            })
            .collect();
        let global: Vec<_> = (0..8).map(|i| b(source_point(i).global)).collect();
        assert!(unary_factor(p, &local).is_none());
        assert!(unary_factor(p, &global).is_none());
        assert!(unary_factor(d, &local).is_some());
        assert!(unary_factor(d, &global).is_some());
        let mut collision = 0;
        let mut same_packet = 0;
        for i in 0..8 {
            for j in 0..8 {
                if d.holds(i, j) {
                    assert!(p.holds(i, j));
                }
                if p.holds(i, j) {
                    same_packet += 1;
                    if !d.holds(i, j) {
                        collision += 1;
                        assert_ne!(local[i], local[j]);
                        assert_ne!(global[i], global[j]);
                    }
                }
                assert_eq!(
                    p.holds(i, j),
                    packet(target_point(7 - i)) == packet(target_point(7 - j))
                );
            }
        }
        assert_eq!((same_packet, collision), (26, 6));
        assert_eq!((0..8).filter(|&i| p.class_label(i) == i).count(), 3);
        assert_eq!((0..8).filter(|&i| d.class_label(i) == i).count(), 4);
    }
    #[test]
    fn e13_all_readouts_fail_and_domain_is_exact() {
        for code in 0..8 {
            assert_eq!(recovery(code), Some((false, false)));
        }
        for code in 8..=255 {
            assert_eq!(recovery(code), None);
        }
        for delta in i8::MIN..=i8::MAX {
            for flags in 0..16 {
                let p = Packet {
                    delta,
                    ngd: flags & 1 != 0,
                    pgd: flags & 2 != 0,
                    zdr: flags & 4 != 0,
                    egd: flags & 8 != 0,
                };
                let independent = (0..8).any(|i| packet(source_point(i)) == p);
                assert_eq!(packet_index(p).is_some(), independent);
            }
        }
    }
    #[test]
    #[ignore = "requires pinned Lean; checks the exact witness, full packets and both verdict obstructions"]
    fn e13_actual_lean_comparison() {
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .ancestors()
            .find(|p| p.join("lakefile.toml").is_file())
            .expect("repository root containing lakefile.toml")
            .to_path_buf();
        let text = comparison_text();
        assert_eq!(text.lines().count(), 81);
        assert_eq!(
            std::fs::read_to_string(
                root.join("dag/derivations/09_information/der_9117/evidence/comparison.tsv")
            )
            .unwrap()
            .replace("\r\n", "\n"),
            text
        );
        let fresh = root.join(".lake/e13-fresh.tsv");
        std::fs::write(&fresh, &text).unwrap();
        let build = std::process::Command::new("lake")
            .args(["build", "WitnessedDifference.LggrIPacketInsufficiency"])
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
                    "fm/lean/ProofChecks/DerivationSources/N09Information/Der9117/Evidence/E13Oracle.lean",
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
        assert_eq!(String::from_utf8(good.stdout).unwrap().trim(),"E13 VERIFIED: exact 111/000 witness; all five packet fields; 64 pairs; 8 Boolean packet readouts; both verdicts unrecoverable");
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
            ("packet_equality", 15, 3, "0", "packet equality"),
            ("source_relation", 15, 4, "1", "diagnostic relation"),
            ("target_relation", 15, 5, "1", "diagnostic relation"),
            ("local_inequality", 15, 6, "0", "local inequality"),
            ("global_inequality", 15, 7, "0", "global inequality"),
            ("kind", 15, 8, "0", "kind bridge"),
            ("readout_local", 72, 2, "1", "readout obstruction"),
            ("readout_global", 72, 3, "1", "readout obstruction"),
            ("witness", 80, 1, "6", "named witness"),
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
        assert_eq!(mutants.len(), 18);
        for (label, body, expected) in mutants {
            let p = root.join(format!(".lake/e13-mutant-{label}.tsv"));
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
