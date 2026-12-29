//! Executable Rust check for Milestone 1: Pre-Genesis `<>` -> `OWE-05` <-> `Beginning.lean`.
//!
//! Mirrors `atlas/papers/000_anomalon_cosmos/ANA-000-PREGEN/lean4/PreGenesisOwe05Bridge.lean`
//! on finite carriers (`Unit`, `Bool`, `Fin n`) without claiming external semantic license
//! for `OWE-05` from raw bytes alone.

pub const MARK_BYTES: [u8; 2] = [0x3C, 0x3E];
pub const MALFORMED_BYTES: [u8; 2] = [0x3C, 0x3F];

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Receipt {
    Mark,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BridgeRefusal {
    InvalidFrame,
    ScopeMismatch,
    EmptyCarrier,
    SingletonCarrier,
    MissingFiber,
    DuplicateFiber,
    SelfLoopViolatesBeginningBill,
    MissingPointedEdge,
    NotIsomorphicToD2,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FinitePtdRel {
    pub size: usize,
    pub edges: Vec<Vec<bool>>,
    pub a: usize,
    pub b: usize,
}

impl FinitePtdRel {
    pub fn try_new(
        size: usize,
        edges: Vec<Vec<bool>>,
        a: usize,
        b: usize,
    ) -> Result<Self, BridgeRefusal> {
        if size == 0 {
            return Err(BridgeRefusal::EmptyCarrier);
        }
        if edges.len() != size || edges.iter().any(|row| row.len() != size) {
            return Err(BridgeRefusal::MissingPointedEdge);
        }
        if a >= size || b >= size {
            return Err(BridgeRefusal::MissingPointedEdge);
        }
        for i in 0..size {
            if edges[i][i] {
                return Err(BridgeRefusal::SelfLoopViolatesBeginningBill);
            }
        }
        if !edges[a][b] {
            return Err(BridgeRefusal::MissingPointedEdge);
        }
        Ok(Self { size, edges, a, b })
    }

    pub fn from_report_and_endpoints(
        bits: &[bool],
        a: usize,
        b: usize,
    ) -> Result<Self, BridgeRefusal> {
        let size = bits.len();
        let mut edges = vec![vec![false; size]; size];
        for i in 0..size {
            for j in 0..size {
                edges[i][j] = !bits[i] && bits[j];
            }
        }
        Self::try_new(size, edges, a, b)
    }

    pub fn d2() -> Self {
        Self {
            size: 2,
            edges: vec![vec![false, true], vec![false, false]],
            a: 0,
            b: 1,
        }
    }

    pub fn check_iso_to_d2_and_one_occ(&self) -> Result<(), BridgeRefusal> {
        if self.size != 2 || self.a == self.b {
            return Err(BridgeRefusal::NotIsomorphicToD2);
        }
        for x in 0..2 {
            for y in 0..2 {
                let expected = x == self.a && y == self.b;
                if self.edges[x][y] != expected {
                    return Err(BridgeRefusal::NotIsomorphicToD2);
                }
            }
        }
        let d2 = Self::d2();
        let hom_to_d2 = enumerate_homs(self, &d2);
        let hom_from_d2 = enumerate_homs(&d2, self);
        if hom_to_d2.len() != 1 || hom_from_d2.len() != 1 {
            return Err(BridgeRefusal::NotIsomorphicToD2);
        }
        let f = &hom_to_d2[0];
        let g = &hom_from_d2[0];
        let gf_id = (0..2).all(|x| g[f[x]] == x);
        let fg_id = (0..2).all(|y| f[g[y]] == y);
        if !(gf_id && fg_id) {
            return Err(BridgeRefusal::NotIsomorphicToD2);
        }
        Ok(())
    }
}

fn enumerate_homs(src: &FinitePtdRel, dst: &FinitePtdRel) -> Vec<Vec<usize>> {
    let mut homs = Vec::new();
    let total = dst.size.pow(src.size as u32);
    for code in 0..total {
        let mut f = vec![0usize; src.size];
        let mut rem = code;
        for slot in f.iter_mut() {
            *slot = rem % dst.size;
            rem /= dst.size;
        }
        if f[src.a] != dst.a || f[src.b] != dst.b {
            continue;
        }
        let preserves_edges = (0..src.size).all(|x| {
            (0..src.size).all(|y| !src.edges[x][y] || dst.edges[f[x]][f[y]])
        });
        if preserves_edges {
            homs.push(f);
        }
    }
    homs
}

pub fn receive(frame: &[u8]) -> Result<Receipt, BridgeRefusal> {
    if frame == MARK_BYTES {
        Ok(Receipt::Mark)
    } else {
        Err(BridgeRefusal::InvalidFrame)
    }
}

pub fn check_unique_fibers(bits: &[bool]) -> Result<(usize, usize), BridgeRefusal> {
    if bits.is_empty() {
        return Err(BridgeRefusal::EmptyCarrier);
    }
    if bits.len() == 1 {
        return Err(BridgeRefusal::SingletonCarrier);
    }
    let mut false_indices = Vec::new();
    let mut true_indices = Vec::new();
    for (idx, &bit) in bits.iter().enumerate() {
        if bit {
            true_indices.push(idx);
        } else {
            false_indices.push(idx);
        }
    }
    if false_indices.is_empty() || true_indices.is_empty() {
        return Err(BridgeRefusal::MissingFiber);
    }
    if false_indices.len() > 1 || true_indices.len() > 1 {
        return Err(BridgeRefusal::DuplicateFiber);
    }
    Ok((false_indices[0], true_indices[0]))
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PreGenesisOffer<'a> {
    pub frame: &'a [u8],
    pub receipt_scope: u64,
    pub report_scope: u64,
    pub bits: &'a [bool],
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OccurrenceWitness {
    pub receipt: Receipt,
    pub a: usize,
    pub b: usize,
    pub ptd_rel: FinitePtdRel,
    pub isomorphic_to_d2_and_one_occ: bool,
}

pub fn evaluate_pregenesis_offer(
    offer: &PreGenesisOffer<'_>,
) -> Result<OccurrenceWitness, BridgeRefusal> {
    let receipt = receive(offer.frame)?;
    if offer.receipt_scope != offer.report_scope {
        return Err(BridgeRefusal::ScopeMismatch);
    }
    let (a, b) = check_unique_fibers(offer.bits)?;
    let ptd_rel = FinitePtdRel::from_report_and_endpoints(offer.bits, a, b)?;
    ptd_rel.check_iso_to_d2_and_one_occ()?;
    Ok(OccurrenceWitness {
        receipt,
        a,
        b,
        ptd_rel,
        isomorphic_to_d2_and_one_occ: true,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn receive_accepts_mark_bytes_and_refuses_malformed_frames() {
        assert_eq!(receive(&MARK_BYTES), Ok(Receipt::Mark));
        assert_eq!(receive(b"<>"), Ok(Receipt::Mark));
        assert_eq!(receive(&MALFORMED_BYTES), Err(BridgeRefusal::InvalidFrame));
        assert_eq!(receive(b"<?"), Err(BridgeRefusal::InvalidFrame));
        assert_eq!(receive(&[]), Err(BridgeRefusal::InvalidFrame));
        assert_eq!(receive(&[0x3C]), Err(BridgeRefusal::InvalidFrame));
        assert_eq!(receive(&[0x3C, 0x3E, 0x00]), Err(BridgeRefusal::InvalidFrame));
    }

    #[test]
    fn licensed_bool_id_and_flipped_induce_beginning_model_iso_to_d2() {
        let offer_id = PreGenesisOffer {
            frame: &MARK_BYTES,
            receipt_scope: 0,
            report_scope: 0,
            bits: &[false, true],
        };
        let witness_id = evaluate_pregenesis_offer(&offer_id).expect("Bool id offer must pass");
        assert_eq!(witness_id.receipt, Receipt::Mark);
        assert_eq!((witness_id.a, witness_id.b), (0, 1));
        assert!(witness_id.isomorphic_to_d2_and_one_occ);
        assert_eq!(witness_id.ptd_rel, FinitePtdRel::d2());

        let offer_flip = PreGenesisOffer {
            frame: &MARK_BYTES,
            receipt_scope: 0,
            report_scope: 0,
            bits: &[true, false],
        };
        let witness_flip =
            evaluate_pregenesis_offer(&offer_flip).expect("flip_preserves_license");
        assert_eq!((witness_flip.a, witness_flip.b), (1, 0));
        assert!(witness_flip.isomorphic_to_d2_and_one_occ);
    }

    #[test]
    fn pregenesis_running_pair_x_vs_y_shares_report_but_splits_answer() {
        let x = PreGenesisOffer {
            frame: &MARK_BYTES,
            receipt_scope: 0,
            report_scope: 0,
            bits: &[false, true],
        };
        let y = PreGenesisOffer {
            frame: &MARK_BYTES,
            receipt_scope: 0,
            report_scope: 0,
            bits: &[false],
        };

        assert_eq!(receive(x.frame), receive(y.frame));
        assert_eq!(receive(x.frame), Ok(Receipt::Mark));

        let ans_x = evaluate_pregenesis_offer(&x);
        let ans_y = evaluate_pregenesis_offer(&y);
        assert!(ans_x.is_ok());
        assert_eq!(ans_y, Err(BridgeRefusal::SingletonCarrier));

        assert_eq!(
            FinitePtdRel::try_new(1, vec![vec![true]], 0, 0),
            Err(BridgeRefusal::SelfLoopViolatesBeginningBill)
        );
        assert_eq!(
            FinitePtdRel::try_new(1, vec![vec![false]], 0, 0),
            Err(BridgeRefusal::MissingPointedEdge)
        );
    }

    #[test]
    fn adversarial_refusals_catch_scope_empty_singleton_constant_duplicate_loop_and_s2() {
        let bad_frame = PreGenesisOffer {
            frame: &MALFORMED_BYTES,
            receipt_scope: 0,
            report_scope: 0,
            bits: &[false, true],
        };
        assert_eq!(
            evaluate_pregenesis_offer(&bad_frame),
            Err(BridgeRefusal::InvalidFrame)
        );

        let scope_mismatch = PreGenesisOffer {
            frame: &MARK_BYTES,
            receipt_scope: 0,
            report_scope: 1,
            bits: &[false, true],
        };
        assert_eq!(
            evaluate_pregenesis_offer(&scope_mismatch),
            Err(BridgeRefusal::ScopeMismatch)
        );

        let empty = PreGenesisOffer {
            frame: &MARK_BYTES,
            receipt_scope: 0,
            report_scope: 0,
            bits: &[],
        };
        assert_eq!(
            evaluate_pregenesis_offer(&empty),
            Err(BridgeRefusal::EmptyCarrier)
        );

        let singleton_true = PreGenesisOffer {
            frame: &MARK_BYTES,
            receipt_scope: 0,
            report_scope: 0,
            bits: &[true],
        };
        assert_eq!(
            evaluate_pregenesis_offer(&singleton_true),
            Err(BridgeRefusal::SingletonCarrier)
        );

        let const_false = PreGenesisOffer {
            frame: &MARK_BYTES,
            receipt_scope: 0,
            report_scope: 0,
            bits: &[false, false],
        };
        assert_eq!(
            evaluate_pregenesis_offer(&const_false),
            Err(BridgeRefusal::MissingFiber)
        );
        assert_eq!(
            FinitePtdRel::from_report_and_endpoints(&[false, false], 0, 1),
            Err(BridgeRefusal::MissingPointedEdge)
        );

        let const_true = PreGenesisOffer {
            frame: &MARK_BYTES,
            receipt_scope: 0,
            report_scope: 0,
            bits: &[true, true],
        };
        assert_eq!(
            evaluate_pregenesis_offer(&const_true),
            Err(BridgeRefusal::MissingFiber)
        );

        let third_occupant = PreGenesisOffer {
            frame: &MARK_BYTES,
            receipt_scope: 0,
            report_scope: 0,
            bits: &[false, true, false],
        };
        assert_eq!(
            evaluate_pregenesis_offer(&third_occupant),
            Err(BridgeRefusal::DuplicateFiber)
        );

        let self_loop = FinitePtdRel::try_new(2, vec![vec![true, true], vec![false, false]], 0, 1);
        assert_eq!(self_loop, Err(BridgeRefusal::SelfLoopViolatesBeginningBill));

        let s2 = FinitePtdRel::try_new(2, vec![vec![false, true], vec![true, false]], 0, 1)
            .expect("s2 is irreflexive");
        assert_eq!(
            s2.check_iso_to_d2_and_one_occ(),
            Err(BridgeRefusal::NotIsomorphicToD2)
        );
    }
}
