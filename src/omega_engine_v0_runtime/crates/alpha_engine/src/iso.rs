//! The retain-all quotient of evaluated deltas. Isomorphism is the shared
//! kernel's (`omega_wdp::primitives::canonical`): presentation tokens are
//! forgotten, and the bounded search refuses rather than guessing past its
//! declared budget.

use crate::candidates::{apply_delta, Delta};
use omega_wdp::primitives::canonical::try_find_iso;
use omega_wdp::primitives::mark::Pair;
use omega_wdp::primitives::regime::Regime;

/// Structural isomorphism up to datum and form renaming. Refuses (Err) when
/// the kernel's permutation budget is exceeded rather than guessing.
pub fn isomorphic(a: &Regime, b: &Regime) -> Result<bool, String> {
    try_find_iso(a, b)
        .map(|w| w.is_some())
        .map_err(|e| format!("iso search bound exceeded; refuse rather than guess: {e}"))
}

/// Partition deltas by pairwise isomorphism of their applied regimes. Every
/// class is retained; no representative is chosen. Propagates the bound refusal.
pub fn quotient_classes(
    base: &Regime,
    req: Pair,
    deltas: &[Delta],
) -> Result<Vec<Vec<Delta>>, String> {
    let mut remaining: Vec<Delta> = deltas.to_vec();
    let mut classes: Vec<Vec<Delta>> = Vec::new();
    while !remaining.is_empty() {
        let seed = remaining.remove(0);
        let seed_r = apply_delta(base, &seed, Some(req))?;
        let mut group: Vec<Delta> = vec![seed];
        let mut kept: Vec<Delta> = Vec::new();
        for d in remaining.drain(..) {
            let dr = apply_delta(base, &d, Some(req))?;
            if isomorphic(&seed_r, &dr)? {
                group.push(d);
            } else {
                kept.push(d);
            }
        }
        remaining = kept;
        classes.push(group);
    }
    Ok(classes)
}
