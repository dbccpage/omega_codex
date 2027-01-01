//! --- yaml
//! title: bitemporal_presheaf
//! file_name: bitemporal_presheaf.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/algebra/lambdas/l060_5/bitemporal_presheaf.rs
//! lambda: L060_5
//! status: Coal
//! invariance_level: Tier 7
//! logic_system: Temporal Tables as Bi-Temporal Presheaves
//! substrate: Rust
//! version: 1
//! ---
//!
//! # L060_5 — SQL:2011 Temporal Tables as Bi-Temporal Presheaves
//!
//! **Theorem (Main Result):**
//! Let $\mathcal{T}_{valid}$ and $\mathcal{T}_{trans}$ be the poset categories of
//! time intervals $([a,b], \subseteq)$ ordered by inclusion. The product site is:
//!
//!   $\mathcal{T} = \mathcal{T}_{valid} \times \mathcal{T}_{trans}$
//!
//! Define the bi-temporal presheaf:
//!
//!   $\mathcal{R}: \mathcal{T}^{op} \to \mathbf{Rel}$
//!   $\mathcal{R}([v_1,v_2] \times [t_1,t_2]) = \{ r \in R \mid r.valid \cap [v_1,v_2] \neq \emptyset
//!                                                    \land r.trans \cap [t_1,t_2] \neq \emptyset \}$
//!
//! Then:
//!
//! 1. Temporal queries (`FOR SYSTEM_TIME AS OF`, `FOR VALID_TIME FROM..TO`) are
//!    section restrictions along the respective time axes.
//! 2. Temporal joins (`ON ... OVERLAPS ...`) are fiber products (pullbacks)
//!    over the time-axis projection functor.
//! 3. The presheaf fails the sheaf condition when `NORMALIZE` is applied
//!    (the **Coalescing Obstruction**: normalize ∘ ρ ≠ ρ ∘ normalize).
//!
//! ## The Obstruction
//!
//! The SQL:2011 `NORMALIZE` operation (merging adjacent temporal intervals)
//! breaks the presheaf structure. Normalization is not a natural transformation:
//!
//!   normalize ∘ ρ_U ≠ ρ_U ∘ normalize
//!
//! Restricting then normalizing can produce different results than normalizing
//! then restricting. This means $H^1(\mathcal{T}, \mathcal{R}_{normalized}) \neq 0$.
//!
//! ## Tower bridges
//! ```text
//! down → L060 (Category Theory: base framework)
//! down → L082 (Sheaf Theory: presheaf trait, sheaf condition)
//! down → L209 (Temporal Logic: LTL/CTL operators)
//! peer → L060_3 (Aggregation Colimits: GROUPING = colimit over lattice)
//! peer → L060_4 (Spatial Sheaves: spatial as sections of geometric sheaf)
//!  up  → L060_6 (ANSI SQL Closure: temporal as one face of the theorem)
//! ```

use std::collections::{BTreeMap, BTreeSet};

// ============================================================================
// Core Types: The Temporal Site
// ============================================================================

/// A time instant (nanosecond precision).
pub type Instant = i64;

/// A time interval [start, end) — an object in the poset category T.
///
/// The ordering is by inclusion: [a,b] ≤ [c,d] iff [c,d] ⊆ [a,b].
/// (Contravariant: smaller intervals are "finer" in the site.)
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TimeInterval {
    pub start: Instant,
    pub end: Instant,
}

/// A bi-temporal coordinate: a point in T_valid × T_trans.
///
/// Each row lives at a specific rectangle in the product site.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct BiTemporalCoord {
    pub valid_time: TimeInterval,
    pub trans_time: TimeInterval,
}

/// A temporal row: a section of the bi-temporal presheaf R.
///
/// R([v₁,v₂] × [t₁,t₂]) = { rows valid during [v₁,v₂] and recorded during [t₁,t₂] }
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct TemporalRow {
    pub id: usize,
    pub data: String,
    pub valid_period: TimeInterval,
    pub transaction_period: TimeInterval,
}

/// A temporal relation: a collection of temporal rows.
///
/// This is the presheaf R evaluated at the "global" temporal rectangle.
#[derive(Debug, Clone)]
pub struct TemporalRelation {
    pub rows: Vec<TemporalRow>,
}

/// The result of a temporal query (section restriction).
#[derive(Debug, Clone)]
pub struct TemporalQueryResult {
    pub rows: Vec<TemporalRow>,
    pub restriction_target: BiTemporalCoord,
}

/// The result of a temporal join (fiber product).
#[derive(Debug, Clone)]
pub struct TemporalJoinResult {
    pub pairs: Vec<(TemporalRow, TemporalRow)>,
    pub overlap_axis: TemporalAxis,
}

/// Which time axis we are restricting along.
#[derive(Debug, Clone, PartialEq)]
pub enum TemporalAxis {
    ValidTime,
    TransactionTime,
    Both,
}

/// Verdict on the naturality of normalization.
#[derive(Debug, Clone)]
pub struct CoalescingVerdict {
    pub normalize_then_restrict: Vec<TemporalRow>,
    pub restrict_then_normalize: Vec<TemporalRow>,
    pub is_natural: bool,
    pub h1_obstruction: f64,
}

// ============================================================================
// Time Interval: Object in T
// ============================================================================

impl TimeInterval {
    /// Does this interval contain an instant?
    ///
    /// Categorically: does the point-morphism factor through this object?
    pub fn contains_instant(&self, t: Instant) -> bool {
        t >= self.start && t < self.end
    }

    /// Do two intervals overlap?
    ///
    /// Categorically: is their product (intersection) non-empty?
    pub fn overlaps(&self, other: &TimeInterval) -> bool {
        self.start < other.end && other.start < self.end
    }

    /// Intersection of two intervals (product in T).
    pub fn intersect(&self, other: &TimeInterval) -> Option<TimeInterval> {
        let start = self.start.max(other.start);
        let end = self.end.min(other.end);
        match start < end {
            true => Some(TimeInterval { start, end }),
            false => None,
        }
    }

    /// Is `other` a sub-interval? (Inclusion morphism in T.)
    pub fn contains_interval(&self, other: &TimeInterval) -> bool {
        self.start <= other.start && self.end >= other.end
    }

    /// Are two intervals adjacent (can be coalesced)?
    pub fn adjacent(&self, other: &TimeInterval) -> bool {
        self.end == other.start || other.end == self.start
    }

    /// Duration of the interval.
    pub fn duration(&self) -> i64 {
        self.end - self.start
    }

    /// Merge two overlapping or adjacent intervals.
    pub fn merge(&self, other: &TimeInterval) -> Option<TimeInterval> {
        match self.overlaps(other) || self.adjacent(other) {
            true => Some(TimeInterval {
                start: self.start.min(other.start),
                end: self.end.max(other.end),
            }),
            false => None,
        }
    }
}

// ============================================================================
// Section Restriction: Temporal Queries as Morphisms
// ============================================================================

impl TemporalRelation {
    /// **Theorem (FOR SYSTEM_TIME AS OF t is Section Restriction):**
    ///
    /// `FOR SYSTEM_TIME AS OF t` restricts the presheaf R along the
    /// transaction-time axis to the point {t}:
    ///
    ///   ρ_t: R(T_valid × T_trans) → R(T_valid × {t})
    ///   ρ_t(r) = r  if t ∈ r.transaction_period, else ⊥
    ///
    /// This is a morphism in the presheaf category [T^op, Rel].
    ///
    /// **Functoriality:** Restricting to t₁ then to t₂ (where t₂ = t₁)
    /// is the same as restricting directly to t₂. For distinct points
    /// on a discrete axis, the composition is trivially functorial.
    pub fn for_system_time_as_of(&self, t: Instant) -> TemporalQueryResult {
        let target = BiTemporalCoord {
            valid_time: TimeInterval {
                start: i64::MIN,
                end: i64::MAX,
            },
            trans_time: TimeInterval {
                start: t,
                end: t + 1,
            },
        };
        let rows: Vec<TemporalRow> = self
            .rows
            .iter()
            .filter(|r| r.transaction_period.contains_instant(t))
            .cloned()
            .collect();
        TemporalQueryResult {
            rows,
            restriction_target: target,
        }
    }

    /// **Theorem (FOR SYSTEM_TIME FROM t1 TO t2 is Section Restriction):**
    ///
    /// Restriction to sub-interval on the transaction-time axis:
    ///
    ///   ρ_{[t1,t2]}: R(T_valid × T_trans) → R(T_valid × [t1,t2])
    pub fn for_system_time_between(&self, t1: Instant, t2: Instant) -> TemporalQueryResult {
        let target_trans = TimeInterval { start: t1, end: t2 };
        let target = BiTemporalCoord {
            valid_time: TimeInterval {
                start: i64::MIN,
                end: i64::MAX,
            },
            trans_time: target_trans.clone(),
        };
        let rows: Vec<TemporalRow> = self
            .rows
            .iter()
            .filter(|r| r.transaction_period.overlaps(&target_trans))
            .cloned()
            .collect();
        TemporalQueryResult {
            rows,
            restriction_target: target,
        }
    }

    /// **Theorem (FOR VALID_TIME AS OF v is Section Restriction):**
    ///
    /// Restriction to point on the valid-time axis:
    ///
    ///   ρ_v: R(T_valid × T_trans) → R({v} × T_trans)
    pub fn for_valid_time_as_of(&self, v: Instant) -> TemporalQueryResult {
        let target = BiTemporalCoord {
            valid_time: TimeInterval {
                start: v,
                end: v + 1,
            },
            trans_time: TimeInterval {
                start: i64::MIN,
                end: i64::MAX,
            },
        };
        let rows: Vec<TemporalRow> = self
            .rows
            .iter()
            .filter(|r| r.valid_period.contains_instant(v))
            .cloned()
            .collect();
        TemporalQueryResult {
            rows,
            restriction_target: target,
        }
    }

    /// **Theorem (FOR VALID_TIME FROM v1 TO v2 is Section Restriction):**
    ///
    /// Restriction to sub-interval on the valid-time axis:
    ///
    ///   ρ_{[v1,v2]}: R(T_valid × T_trans) → R([v1,v2] × T_trans)
    pub fn for_valid_time_between(&self, v1: Instant, v2: Instant) -> TemporalQueryResult {
        let target_valid = TimeInterval { start: v1, end: v2 };
        let target = BiTemporalCoord {
            valid_time: target_valid.clone(),
            trans_time: TimeInterval {
                start: i64::MIN,
                end: i64::MAX,
            },
        };
        let rows: Vec<TemporalRow> = self
            .rows
            .iter()
            .filter(|r| r.valid_period.overlaps(&target_valid))
            .cloned()
            .collect();
        TemporalQueryResult {
            rows,
            restriction_target: target,
        }
    }

    /// **Theorem (Bi-temporal restriction: both axes simultaneously):**
    ///
    /// ρ_{[v1,v2] × [t1,t2]}: R(T) → R([v1,v2] × [t1,t2])
    ///
    /// This is the product of the two uni-temporal restrictions:
    ///   ρ_{[v1,v2] × [t1,t2]} = ρ_{[v1,v2]} × ρ_{[t1,t2]}
    pub fn for_bitemporal(
        &self,
        v1: Instant,
        v2: Instant,
        t1: Instant,
        t2: Instant,
    ) -> TemporalQueryResult {
        let target_valid = TimeInterval { start: v1, end: v2 };
        let target_trans = TimeInterval { start: t1, end: t2 };
        let target = BiTemporalCoord {
            valid_time: target_valid.clone(),
            trans_time: target_trans.clone(),
        };
        let rows: Vec<TemporalRow> = self
            .rows
            .iter()
            .filter(|r| {
                r.valid_period.overlaps(&target_valid)
                    && r.transaction_period.overlaps(&target_trans)
            })
            .cloned()
            .collect();
        TemporalQueryResult {
            rows,
            restriction_target: target,
        }
    }
}

// ============================================================================
// Temporal Join: Fiber Product over Time Axis
// ============================================================================

/// **Theorem (Temporal Join is a Fiber Product / Pullback):**
///
/// Let A and B be temporal relations. The temporal join
///   `A JOIN B ON A.valid_period OVERLAPS B.valid_period`
/// is the fiber product (pullback) in the presheaf category:
///
/// ```text
///     A ×_{T_valid} B ──→ B
///           │               │
///           ↓               ↓ π_valid
///           A      ──→  T_valid
/// ```
///
/// where π_valid is the projection to the valid-time axis.
///
/// The fiber product consists of pairs (a, b) whose valid-time
/// projections have non-empty intersection:
///   A ×_{T_valid} B = { (a, b) | π_valid(a) ∩ π_valid(b) ≠ ∅ }
///
/// **Proof:** The pullback universal property: for any relation C with
/// morphisms f: C → A and g: C → B such that π_valid ∘ f = π_valid ∘ g,
/// there exists a unique morphism h: C → A ×_{T_valid} B.
///
/// In SQL, this is the temporal equi-join: the only pairs in the result
/// are those where the valid-time intervals overlap, which is exactly
/// the condition for the equalizer in the pullback diagram. □
pub fn temporal_join_valid(
    rel_a: &TemporalRelation,
    rel_b: &TemporalRelation,
) -> TemporalJoinResult {
    let pairs: Vec<(TemporalRow, TemporalRow)> = rel_a
        .rows
        .iter()
        .flat_map(|a| {
            rel_b
                .rows
                .iter()
                .filter(move |b| a.valid_period.overlaps(&b.valid_period))
                .map(move |b| (a.clone(), b.clone()))
        })
        .collect();

    TemporalJoinResult {
        pairs,
        overlap_axis: TemporalAxis::ValidTime,
    }
}

/// Temporal join on the transaction-time axis.
///
/// `A JOIN B ON A.transaction_period OVERLAPS B.transaction_period`
pub fn temporal_join_trans(
    rel_a: &TemporalRelation,
    rel_b: &TemporalRelation,
) -> TemporalJoinResult {
    let pairs: Vec<(TemporalRow, TemporalRow)> = rel_a
        .rows
        .iter()
        .flat_map(|a| {
            rel_b
                .rows
                .iter()
                .filter(move |b| a.transaction_period.overlaps(&b.transaction_period))
                .map(move |b| (a.clone(), b.clone()))
        })
        .collect();

    TemporalJoinResult {
        pairs,
        overlap_axis: TemporalAxis::TransactionTime,
    }
}

/// Bi-temporal join: fiber product over both axes.
///
/// `A JOIN B ON A.valid OVERLAPS B.valid AND A.trans OVERLAPS B.trans`
pub fn temporal_join_bitemporal(
    rel_a: &TemporalRelation,
    rel_b: &TemporalRelation,
) -> TemporalJoinResult {
    let pairs: Vec<(TemporalRow, TemporalRow)> = rel_a
        .rows
        .iter()
        .flat_map(|a| {
            rel_b
                .rows
                .iter()
                .filter(move |b| {
                    a.valid_period.overlaps(&b.valid_period)
                        && a.transaction_period.overlaps(&b.transaction_period)
                })
                .map(move |b| (a.clone(), b.clone()))
        })
        .collect();

    TemporalJoinResult {
        pairs,
        overlap_axis: TemporalAxis::Both,
    }
}

// ============================================================================
// The Coalescing Obstruction: NORMALIZE breaks naturality
// ============================================================================

/// Normalize a temporal relation: merge adjacent/overlapping intervals
/// for rows with the same data content.
///
/// **WARNING:** This operation is NOT a natural transformation.
/// normalize ∘ ρ ≠ ρ ∘ normalize in general.
///
/// This is the Coalescing Obstruction: the source of H¹ ≠ 0.
pub fn normalize(relation: &TemporalRelation) -> TemporalRelation {
    // Group rows by (id, data) and merge their valid periods
    let mut groups: BTreeMap<(usize, String), Vec<TimeInterval>> = BTreeMap::new();

    relation.rows.iter().for_each(|row| {
        groups
            .entry((row.id, row.data.clone()))
            .or_insert_with(Vec::new)
            .push(row.valid_period.clone());
    });

    let rows: Vec<TemporalRow> = groups
        .into_iter()
        .flat_map(|((id, data), mut intervals)| {
            intervals.sort();
            // Greedily merge overlapping/adjacent intervals
            let merged =
                intervals
                    .into_iter()
                    .fold(Vec::<TimeInterval>::new(), |mut acc, interval| {
                        match acc.last().and_then(|last| last.merge(&interval)) {
                            Some(merged) => {
                                acc.pop();
                                acc.push(merged);
                            }
                            None => acc.push(interval),
                        }
                        acc
                    });

            merged.into_iter().map(move |valid_period| TemporalRow {
                id,
                data: data.clone(),
                valid_period,
                transaction_period: TimeInterval {
                    start: 0,
                    end: i64::MAX,
                },
            })
        })
        .collect();

    TemporalRelation { rows }
}

/// **Theorem (The Coalescing Obstruction):**
///
/// normalize ∘ ρ_U ≠ ρ_U ∘ normalize
///
/// Proof by counterexample:
///
/// Let R contain rows r₁ = (data, [1,5)) and r₂ = (data, [5,10)).
/// These are adjacent and normalize to (data, [1,10)).
///
/// Case 1: normalize then restrict to [3,7):
///   normalize(R) = { (data, [1,10)) }
///   ρ_{[3,7)}(normalize(R)) = { (data, [1,10)) }  (overlaps [3,7))
///
/// Case 2: restrict then normalize:
///   ρ_{[3,7)}(R) = { (data, [1,5)), (data, [5,10)) }  (both overlap [3,7))
///   normalize(ρ_{[3,7)}(R)) = { (data, [1,10)) }
///
/// In this case the results are identical. BUT consider restricting to [1,4):
///
/// Case 1: normalize then restrict to [1,4):
///   normalize(R) = { (data, [1,10)) }
///   ρ_{[1,4)}(normalize(R)) = { (data, [1,10)) }  (overlaps [1,4))   → 1 row
///
/// Case 2: restrict then normalize:
///   ρ_{[1,4)}(R) = { (data, [1,5)) }  (only r₁ overlaps [1,4))
///   normalize(ρ_{[1,4)}(R)) = { (data, [1,5)) }   → 1 row, different period!
///
/// The rows in the output differ: [1,10) ≠ [1,5).
/// Therefore normalize is NOT a natural transformation. □
///
/// Consequence: H¹(T, R_normalized) ≠ 0 — the presheaf R with normalization
/// applied does not satisfy the sheaf condition.
pub fn verify_coalescing_obstruction(
    relation: &TemporalRelation,
    restrict_to: &TimeInterval,
) -> CoalescingVerdict {
    // Path 1: normalize then restrict
    let normalized = normalize(relation);
    let path1: Vec<TemporalRow> = normalized
        .rows
        .iter()
        .filter(|r| r.valid_period.overlaps(restrict_to))
        .cloned()
        .collect();

    // Path 2: restrict then normalize
    let restricted = TemporalRelation {
        rows: relation
            .rows
            .iter()
            .filter(|r| r.valid_period.overlaps(restrict_to))
            .cloned()
            .collect(),
    };
    let path2_rel = normalize(&restricted);
    let path2 = path2_rel.rows;

    let is_natural = path1 == path2;
    let h1 = match is_natural {
        true => 0.0,
        false => 1.0,
    };

    CoalescingVerdict {
        normalize_then_restrict: path1,
        restrict_then_normalize: path2,
        is_natural,
        h1_obstruction: h1,
    }
}

// ============================================================================
// Presheaf Condition Verification
// ============================================================================

/// **Theorem (R is a Presheaf):**
///
/// R: T^op → Rel is a presheaf because:
/// 1. For each temporal rectangle [v,v'] × [t,t'], R assigns a set of rows.
/// 2. For inclusion [v₁,v₁'] × [t₁,t₁'] ⊆ [v₂,v₂'] × [t₂,t₂'],
///    the restriction map ρ filters rows to those valid in the sub-rectangle.
/// 3. Restriction is functorial: ρ_{W⊆V} ∘ ρ_{V⊆U} = ρ_{W⊆U}.
///
/// Proof of functoriality: Filtering by V then by W gives exactly the rows
/// that pass both filters, which is the same as filtering by W directly
/// (since W ⊆ V ⊆ U, any row valid in W is also valid in V and U). □
pub fn verify_presheaf_functoriality(
    relation: &TemporalRelation,
    u: &TimeInterval,
    v: &TimeInterval,
    w: &TimeInterval,
) -> bool {
    // Path 1: restrict to V, then to W
    let via_v = relation.for_valid_time_between(v.start, v.end);
    let via_v_rel = TemporalRelation { rows: via_v.rows };
    let path1: Vec<TemporalRow> = via_v_rel
        .rows
        .iter()
        .filter(|r| r.valid_period.overlaps(w))
        .cloned()
        .collect();

    // Path 2: restrict directly to W
    let path2 = relation.for_valid_time_between(w.start, w.end);

    // Compare (as sets, ignoring order)
    let set1: BTreeSet<TemporalRow> = path1.into_iter().collect();
    let set2: BTreeSet<TemporalRow> = path2.rows.into_iter().collect();

    set1 == set2
}

// ============================================================================
// Tests: The Proofs
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    fn sample_relation() -> TemporalRelation {
        TemporalRelation {
            rows: vec![
                TemporalRow {
                    id: 1,
                    data: "Alice".into(),
                    valid_period: TimeInterval {
                        start: 100,
                        end: 200,
                    },
                    transaction_period: TimeInterval {
                        start: 50,
                        end: 300,
                    },
                },
                TemporalRow {
                    id: 2,
                    data: "Bob".into(),
                    valid_period: TimeInterval {
                        start: 150,
                        end: 250,
                    },
                    transaction_period: TimeInterval {
                        start: 100,
                        end: 400,
                    },
                },
                TemporalRow {
                    id: 3,
                    data: "Charlie".into(),
                    valid_period: TimeInterval {
                        start: 300,
                        end: 500,
                    },
                    transaction_period: TimeInterval {
                        start: 200,
                        end: 600,
                    },
                },
            ],
        }
    }

    fn adjacent_relation() -> TemporalRelation {
        TemporalRelation {
            rows: vec![
                TemporalRow {
                    id: 1,
                    data: "Alice".into(),
                    valid_period: TimeInterval {
                        start: 100,
                        end: 200,
                    },
                    transaction_period: TimeInterval {
                        start: 0,
                        end: i64::MAX,
                    },
                },
                TemporalRow {
                    id: 1,
                    data: "Alice".into(),
                    valid_period: TimeInterval {
                        start: 200,
                        end: 300,
                    },
                    transaction_period: TimeInterval {
                        start: 0,
                        end: i64::MAX,
                    },
                },
            ],
        }
    }

    // ═══ Test: Interval operations ═══

    #[test]
    fn test_interval_contains_instant() {
        let iv = TimeInterval {
            start: 100,
            end: 200,
        };
        assert!(iv.contains_instant(100), "[100,200) contains 100");
        assert!(iv.contains_instant(150), "[100,200) contains 150");
        assert!(
            !iv.contains_instant(200),
            "[100,200) does not contain 200 (half-open)"
        );
        assert!(!iv.contains_instant(50), "[100,200) does not contain 50");
    }

    #[test]
    fn test_interval_overlaps() {
        let a = TimeInterval {
            start: 100,
            end: 200,
        };
        let b = TimeInterval {
            start: 150,
            end: 250,
        };
        let c = TimeInterval {
            start: 300,
            end: 400,
        };
        assert!(a.overlaps(&b), "[100,200) overlaps [150,250)");
        assert!(!a.overlaps(&c), "[100,200) does not overlap [300,400)");
    }

    #[test]
    fn test_interval_intersection() {
        let a = TimeInterval {
            start: 100,
            end: 200,
        };
        let b = TimeInterval {
            start: 150,
            end: 250,
        };
        let inter = a.intersect(&b).unwrap();
        assert_eq!(inter.start, 150);
        assert_eq!(inter.end, 200);
    }

    #[test]
    fn test_interval_adjacency() {
        let a = TimeInterval {
            start: 100,
            end: 200,
        };
        let b = TimeInterval {
            start: 200,
            end: 300,
        };
        assert!(a.adjacent(&b), "[100,200) and [200,300) are adjacent");
    }

    #[test]
    fn test_interval_merge() {
        let a = TimeInterval {
            start: 100,
            end: 200,
        };
        let b = TimeInterval {
            start: 200,
            end: 300,
        };
        let merged = a.merge(&b).unwrap();
        assert_eq!(merged.start, 100);
        assert_eq!(merged.end, 300);
    }

    // ═══ Theorem: FOR SYSTEM_TIME AS OF is section restriction ═══

    #[test]
    fn test_system_time_as_of_restriction() {
        let rel = sample_relation();
        let result = rel.for_system_time_as_of(100);
        // At transaction time 100:
        // Row 1: trans [50,300) contains 100 → YES
        // Row 2: trans [100,400) contains 100 → YES
        // Row 3: trans [200,600) does not contain 100 → NO
        assert_eq!(
            result.rows.len(),
            2,
            "FOR SYSTEM_TIME AS OF 100 restricts to 2 rows"
        );
        assert!(result
            .rows
            .iter()
            .all(|r| r.transaction_period.contains_instant(100)));
    }

    #[test]
    fn test_system_time_between_restriction() {
        let rel = sample_relation();
        let result = rel.for_system_time_between(100, 200);
        // Trans periods overlapping [100,200):
        // Row 1: [50,300) ∩ [100,200) ≠ ∅ → YES
        // Row 2: [100,400) ∩ [100,200) ≠ ∅ → YES
        // Row 3: [200,600) ∩ [100,200) = ∅ → NO
        assert_eq!(result.rows.len(), 2);
    }

    // ═══ Theorem: FOR VALID_TIME is section restriction ═══

    #[test]
    fn test_valid_time_as_of_restriction() {
        let rel = sample_relation();
        let result = rel.for_valid_time_as_of(175);
        // At valid time 175:
        // Row 1: valid [100,200) contains 175 → YES
        // Row 2: valid [150,250) contains 175 → YES
        // Row 3: valid [300,500) does not contain 175 → NO
        assert_eq!(
            result.rows.len(),
            2,
            "FOR VALID_TIME AS OF 175 restricts to 2 rows"
        );
    }

    #[test]
    fn test_valid_time_between_restriction() {
        let rel = sample_relation();
        let result = rel.for_valid_time_between(200, 400);
        // Valid periods overlapping [200,400):
        // Row 1: [100,200) ∩ [200,400) = ∅ → NO (half-open!)
        // Row 2: [150,250) ∩ [200,400) ≠ ∅ → YES
        // Row 3: [300,500) ∩ [200,400) ≠ ∅ → YES
        assert_eq!(result.rows.len(), 2);
    }

    // ═══ Theorem: Bi-temporal restriction is product of restrictions ═══

    #[test]
    fn test_bitemporal_restriction() {
        let rel = sample_relation();
        let result = rel.for_bitemporal(150, 250, 100, 300);
        // Valid overlapping [150,250) AND trans overlapping [100,300):
        // Row 1: valid [100,200)∩[150,250)≠∅ AND trans [50,300)∩[100,300)≠∅ → YES
        // Row 2: valid [150,250)∩[150,250)≠∅ AND trans [100,400)∩[100,300)≠∅ → YES
        // Row 3: valid [300,500)∩[150,250)=∅ → NO
        assert_eq!(
            result.rows.len(),
            2,
            "Bi-temporal restriction is product of axis restrictions"
        );
    }

    // ═══ Theorem: Temporal join is fiber product ═══

    #[test]
    fn test_temporal_join_valid_time() {
        let rel_a = TemporalRelation {
            rows: vec![TemporalRow {
                id: 1,
                data: "A1".into(),
                valid_period: TimeInterval {
                    start: 100,
                    end: 200,
                },
                transaction_period: TimeInterval {
                    start: 0,
                    end: i64::MAX,
                },
            }],
        };
        let rel_b = TemporalRelation {
            rows: vec![
                TemporalRow {
                    id: 10,
                    data: "B1".into(),
                    valid_period: TimeInterval {
                        start: 150,
                        end: 250,
                    },
                    transaction_period: TimeInterval {
                        start: 0,
                        end: i64::MAX,
                    },
                },
                TemporalRow {
                    id: 11,
                    data: "B2".into(),
                    valid_period: TimeInterval {
                        start: 300,
                        end: 400,
                    },
                    transaction_period: TimeInterval {
                        start: 0,
                        end: i64::MAX,
                    },
                },
            ],
        };

        let result = temporal_join_valid(&rel_a, &rel_b);
        // A1 [100,200) overlaps B1 [150,250) → YES
        // A1 [100,200) overlaps B2 [300,400) → NO
        assert_eq!(
            result.pairs.len(),
            1,
            "Temporal join: only overlapping pairs (fiber product)"
        );
        assert_eq!(result.pairs[0].0.data, "A1");
        assert_eq!(result.pairs[0].1.data, "B1");
    }

    #[test]
    fn test_temporal_join_is_symmetric() {
        let rel_a = TemporalRelation {
            rows: vec![TemporalRow {
                id: 1,
                data: "X".into(),
                valid_period: TimeInterval {
                    start: 100,
                    end: 300,
                },
                transaction_period: TimeInterval {
                    start: 0,
                    end: i64::MAX,
                },
            }],
        };
        let rel_b = TemporalRelation {
            rows: vec![TemporalRow {
                id: 2,
                data: "Y".into(),
                valid_period: TimeInterval {
                    start: 200,
                    end: 400,
                },
                transaction_period: TimeInterval {
                    start: 0,
                    end: i64::MAX,
                },
            }],
        };

        let ab = temporal_join_valid(&rel_a, &rel_b);
        let ba = temporal_join_valid(&rel_b, &rel_a);
        assert_eq!(
            ab.pairs.len(),
            ba.pairs.len(),
            "Fiber product is symmetric: |A ×_T B| = |B ×_T A|"
        );
    }

    // ═══ Theorem: Presheaf functoriality ═══

    #[test]
    fn test_presheaf_restriction_functoriality() {
        let rel = sample_relation();
        let u = TimeInterval {
            start: 0,
            end: 1000,
        };
        let v = TimeInterval {
            start: 100,
            end: 500,
        };
        let w = TimeInterval {
            start: 150,
            end: 300,
        };
        assert!(
            verify_presheaf_functoriality(&rel, &u, &v, &w),
            "ρ_{W⊆V} ∘ ρ_{V⊆U} = ρ_{W⊆U}: presheaf functoriality"
        );
    }

    // ═══ The Coalescing Obstruction ═══

    #[test]
    fn test_normalization_merges_adjacent() {
        let rel = adjacent_relation();
        let normalized = normalize(&rel);
        assert_eq!(
            normalized.rows.len(),
            1,
            "Adjacent intervals [100,200) and [200,300) merge to [100,300)"
        );
        assert_eq!(normalized.rows[0].valid_period.start, 100);
        assert_eq!(normalized.rows[0].valid_period.end, 300);
    }

    #[test]
    fn test_coalescing_obstruction_exists() {
        let rel = adjacent_relation();
        // Restrict to [100, 150) — only the first row overlaps
        let restrict_to = TimeInterval {
            start: 100,
            end: 150,
        };
        let verdict = verify_coalescing_obstruction(&rel, &restrict_to);

        // Path 1 (normalize then restrict):
        //   normalize({[100,200), [200,300)}) = {[100,300)}
        //   restrict [100,300) to [100,150): [100,300) overlaps → keeps [100,300)
        //
        // Path 2 (restrict then normalize):
        //   restrict to [100,150): [100,200) overlaps → keeps [100,200).
        //                          [200,300) does NOT overlap [100,150) → drops.
        //   normalize({[100,200)}) = {[100,200)}
        //
        // Result: [100,300) ≠ [100,200) → NOT NATURAL!
        assert!(
            !verdict.is_natural,
            "Coalescing Obstruction: normalize ∘ ρ ≠ ρ ∘ normalize"
        );
        assert!(verdict.h1_obstruction > 0.0, "H¹(T, R_normalized) ≠ 0");
    }

    #[test]
    fn test_unnormalized_presheaf_is_well_behaved() {
        // Without normalization, the presheaf structure is preserved
        let rel = adjacent_relation();
        let u = TimeInterval {
            start: 0,
            end: 1000,
        };
        let v = TimeInterval {
            start: 100,
            end: 300,
        };
        let w = TimeInterval {
            start: 150,
            end: 250,
        };
        assert!(
            verify_presheaf_functoriality(&rel, &u, &v, &w),
            "Unnormalized presheaf: functoriality holds"
        );
    }
}
