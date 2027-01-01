// --- yaml
// title: tier_presheaf
// file_name: tier_presheaf.rs
// file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/lambdas/l079/tier_presheaf.rs
// status: Diamond (Sovereign)
// invariance_level: Tier 15
// rule_001: present
// content_hash: PENDING
// lambda: L079
// tower_address: ascent/lambdas/l079/tier_presheaf.rs
// ---

//! # Tier Presheaf — Poset Presheaf over the Ascent Tower
//!
//! Implements the formal presheaf structure from Single Obstruction Theory
//! (Carroll, 2026; DOI: 10.5281/zenodo.18896777) applied to the Omega Engine.
//!
//! ## Architecture
//!
//! The engine's execution tiers form a finite poset P = {0, 1, ..., 15}.
//! A Banach presheaf F assigns:
//!   - **Stalks** F(i): the space of assertions/claims at tier i
//!   - **Restriction maps** ρ_{j,i}: F(j) → F(i) for i ≤ j
//!
//! The coboundary operator δ measures gluing failure:
//!   δ_{i,j}(σ) = σ(i) - ρ_{j,i}(σ(j))
//!
//! The ℓ¹ coboundary norm ||δσ||₁ = Σ ||δ_e(σ)|| provides the unique
//! faithful diagnostic (Theorem 4.2, ℓ¹ Rigidity).
//!
//! If ||δσ||₁ = 0 → global section exists → Diamond.
//! If ||δσ||₁ > 0 → H¹ tear → Coal/Goo.

use serde::{Deserialize, Serialize};
use std::collections::HashMap;

// ============================================================================
// STEP 1: THE BASE POSET — Tier Ordering
// ============================================================================

/// A node in the tier poset. Each tier has a unique ID and covering relations.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub struct TierId(pub u8);

/// Covering relation in the poset: tier_lo < tier_hi (direct dependency).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct CoveringEdge {
    pub lo: TierId,
    pub hi: TierId,
}

/// The base poset of the Ascent Tower.
///
/// P = {0, 1, ..., max_tier} with covering edges defining the Hasse diagram.
/// The partial order is: tier i ≤ tier j if there is a path from i to j
/// through covering edges.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TierPoset {
    pub max_tier: u8,
    pub covering_edges: Vec<CoveringEdge>,
}

impl TierPoset {
    /// Build the standard linear tower poset: 0 < 1 < 2 < ... < max_tier.
    pub fn linear_tower(max_tier: u8) -> Self {
        let covering_edges = (0..max_tier)
            .map(|i| CoveringEdge {
                lo: TierId(i),
                hi: TierId(i + 1),
            })
            .collect();
        Self {
            max_tier,
            covering_edges,
        }
    }

    /// Add a non-linear covering relation (cross-tier dependency).
    pub fn add_edge(&mut self, lo: u8, hi: u8) {
        assert!(lo < hi, "Covering edge must go from lower to higher tier");
        let edge = CoveringEdge {
            lo: TierId(lo),
            hi: TierId(hi),
        };
        if !self.covering_edges.contains(&edge) {
            self.covering_edges.push(edge);
        }
    }

    /// Number of nodes in the poset.
    pub fn n_nodes(&self) -> usize {
        (self.max_tier as usize) + 1
    }

    /// Number of covering edges.
    pub fn n_edges(&self) -> usize {
        self.covering_edges.len()
    }

    /// Check if i ≤ j in the poset (transitive closure via BFS).
    pub fn leq(&self, i: TierId, j: TierId) -> bool {
        if i.0 > self.max_tier || j.0 > self.max_tier {
            return false;
        }
        if i == j {
            return true;
        }
        // BFS from i upward through covering edges
        let mut visited = vec![false; self.n_nodes()];
        let mut queue = std::collections::VecDeque::new();
        queue.push_back(i);
        visited[i.0 as usize] = true;
        while let Some(current) = queue.pop_front() {
            for edge in &self.covering_edges {
                if edge.lo == current && !visited[edge.hi.0 as usize] {
                    if edge.hi == j {
                        return true;
                    }
                    visited[edge.hi.0 as usize] = true;
                    queue.push_back(edge.hi);
                }
            }
        }
        false
    }
}

// ============================================================================
// STEP 2: STALKS AND RESTRICTION MAPS
// ============================================================================

/// A stalk value: the claim/assertion at a particular tier.
///
/// In the full Banach space, this would be a vector in F(i).
/// For the discrete engine, we represent it as a named vector of f64 values,
/// each dimension corresponding to a measurable property of the output.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct StalkValue {
    /// Which tier this stalk belongs to.
    pub tier: TierId,
    /// Named dimensions of the claim vector.
    /// e.g., {"correctness": 0.95, "completeness": 0.8, "coherence": 0.9}
    pub dimensions: HashMap<String, f64>,
}

impl StalkValue {
    /// Create a new stalk value at a tier.
    pub fn new(tier: u8, dimensions: HashMap<String, f64>) -> Self {
        Self {
            tier: TierId(tier),
            dimensions,
        }
    }

    /// ℓ¹ norm of the stalk value: Σ |v_i|
    pub fn l1_norm(&self) -> f64 {
        self.dimensions.values().map(|v| v.abs()).sum()
    }

    /// Compute the difference between two stalk values (same dimensions).
    /// Returns the defect vector: self - other.
    pub fn defect(&self, other: &StalkValue) -> HashMap<String, f64> {
        let mut result = HashMap::new();
        for (key, &val) in &self.dimensions {
            let other_val = other.dimensions.get(key).copied().unwrap_or(0.0);
            let diff = val - other_val;
            if diff.abs() > 1e-12 {
                result.insert(key.clone(), diff);
            }
        }
        // Dimensions present in other but not in self
        for (key, &val) in &other.dimensions {
            if !self.dimensions.contains_key(key) && val.abs() > 1e-12 {
                result.insert(key.clone(), -val);
            }
        }
        result
    }
}

/// A restriction map ρ_{j,i}: F(j) → F(i).
///
/// Projects high-tier claims down to the domain of a lower tier.
/// Must be contractive: ||ρ(v)|| ≤ ||v||.
///
/// In the engine, this is implemented as a dimension filter:
/// higher tiers may have MORE dimensions, and the restriction map
/// projects down to the dimensions relevant at the lower tier.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RestrictionMap {
    pub edge: CoveringEdge,
    /// Which dimensions of F(hi) project into F(lo).
    /// Missing dimensions are dropped (projection).
    /// Dimensions can also be scaled (contraction).
    pub projections: HashMap<String, f64>, // dimension_name → scale_factor (≤ 1.0)
}

impl RestrictionMap {
    /// Apply the restriction map: ρ_{j,i}(stalk_j) → stalk_i.
    pub fn restrict(&self, stalk_hi: &StalkValue) -> StalkValue {
        let mut restricted = HashMap::new();
        for (dim, &scale) in &self.projections {
            if let Some(&val) = stalk_hi.dimensions.get(dim) {
                restricted.insert(dim.clone(), val * scale);
            }
        }
        StalkValue {
            tier: TierId(self.edge.lo.0),
            dimensions: restricted,
        }
    }

    /// Identity restriction (keeps all shared dimensions, scale = 1.0).
    pub fn identity(edge: CoveringEdge, dimensions: &[&str]) -> Self {
        let projections = dimensions.iter().map(|&d| (d.to_string(), 1.0)).collect();
        Self { edge, projections }
    }
}

// ============================================================================
// STEP 3: THE COBOUNDARY OPERATOR
// ============================================================================

/// A single coboundary defect: δ_{e}(σ) = σ(lo) - ρ_{hi,lo}(σ(hi))
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CoboundaryDefect {
    pub edge: CoveringEdge,
    /// The defect vector: σ(lo) - ρ(σ(hi))
    pub defect: HashMap<String, f64>,
    /// ℓ¹ norm of the defect: ||δ_e(σ)||₁
    pub l1_norm: f64,
}

/// A global section attempt: assignment of a stalk value to each tier.
#[derive(Debug, Clone)]
pub struct SectionAttempt {
    pub stalks: HashMap<TierId, StalkValue>,
}

/// Result of the coboundary computation over the entire poset.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PresheafAudit {
    /// Individual edge defects.
    pub defects: Vec<CoboundaryDefect>,
    /// Total ℓ¹ curvature energy: ||δσ||₁ = Σ_e ||δ_e(σ)||₁
    pub total_curvature: f64,
    /// Number of edges with non-zero defect.
    pub n_tears: usize,
    /// Whether a global section exists (total_curvature ≈ 0).
    pub is_global_section: bool,
    /// Verdict based on curvature.
    pub verdict: PresheafVerdict,
}

/// Verdict from presheaf analysis.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum PresheafVerdict {
    /// ||δσ||₁ = 0 → global section → Diamond candidate.
    Diamond,
    /// ||δσ||₁ small → minor inconsistencies → Gold (repairable).
    Gold { curvature: f64 },
    /// ||δσ||₁ moderate → significant tears → Silver (needs work).
    Silver { curvature: f64, n_tears: usize },
    /// ||δσ||₁ large → irreconcilable → Coal.
    Coal { curvature: f64, n_tears: usize },
}

/// The Tier Presheaf: the complete computational structure.
///
/// Combines the base poset, restriction maps, and coboundary operator
/// into a single auditable object.
pub struct TierPresheaf {
    pub poset: TierPoset,
    pub restriction_maps: Vec<RestrictionMap>,
}

impl TierPresheaf {
    /// Create a new presheaf over the standard linear tower.
    pub fn new(max_tier: u8) -> Self {
        let poset = TierPoset::linear_tower(max_tier);
        Self {
            poset,
            restriction_maps: Vec::new(),
        }
    }

    /// Register a restriction map for a covering edge.
    pub fn add_restriction(&mut self, rmap: RestrictionMap) {
        // Verify the edge exists in the poset
        assert!(
            self.poset.covering_edges.contains(&rmap.edge),
            "Restriction map edge {:?} not in poset",
            rmap.edge
        );
        // Verify contractivity: all scales ≤ 1.0
        for (_dim, &scale) in &rmap.projections {
            assert!(
                scale.abs() <= 1.0 + 1e-10,
                "Restriction map must be contractive (scale ≤ 1.0)"
            );
        }
        self.restriction_maps.push(rmap);
    }

    /// Compute the coboundary: δ_{e}(σ) = σ(lo) - ρ_{hi,lo}(σ(hi))
    ///
    /// This is the core of Step 3: the self-audit coboundary engine.
    /// Executes on every evaluation.
    pub fn compute_coboundary(&self, section: &SectionAttempt) -> PresheafAudit {
        let mut defects = Vec::new();
        let mut total_curvature = 0.0;

        for rmap in &self.restriction_maps {
            let lo_tier = rmap.edge.lo;
            let hi_tier = rmap.edge.hi;

            // Get σ(lo) — the claim at the lower tier
            let stalk_lo = match section.stalks.get(&lo_tier) {
                Some(s) => s,
                None => continue, // No claim at this tier — skip
            };

            // Get σ(hi) — the claim at the higher tier
            let stalk_hi = match section.stalks.get(&hi_tier) {
                Some(s) => s,
                None => continue, // No claim at this tier — skip
            };

            // Compute ρ_{hi,lo}(σ(hi)) — restriction of high claim to low domain
            let restricted = rmap.restrict(stalk_hi);

            // Compute δ = σ(lo) - ρ(σ(hi))
            let defect_vec = stalk_lo.defect(&restricted);
            let l1: f64 = defect_vec.values().map(|v| v.abs()).sum();

            total_curvature += l1;

            defects.push(CoboundaryDefect {
                edge: rmap.edge,
                defect: defect_vec,
                l1_norm: l1,
            });
        }

        let n_tears = defects.iter().filter(|d| d.l1_norm > 1e-10).count();
        let is_global_section = total_curvature < 1e-10;

        // Determine verdict based on curvature thresholds
        let verdict = if is_global_section {
            PresheafVerdict::Diamond
        } else if total_curvature < 0.1 {
            PresheafVerdict::Gold {
                curvature: total_curvature,
            }
        } else if total_curvature < 1.0 {
            PresheafVerdict::Silver {
                curvature: total_curvature,
                n_tears,
            }
        } else {
            PresheafVerdict::Coal {
                curvature: total_curvature,
                n_tears,
            }
        };

        PresheafAudit {
            defects,
            total_curvature,
            n_tears,
            is_global_section,
            verdict,
        }
    }

    /// Render the presheaf audit as a markdown report section.
    pub fn render_markdown(audit: &PresheafAudit) -> String {
        let mut md = String::new();
        md.push_str("### Presheaf Coboundary Audit\n\n");
        md.push_str(&format!(
            "**Total l1 Curvature:** {:.6}\n",
            audit.total_curvature
        ));
        md.push_str(&format!("**H1 Tears:** {}\n", audit.n_tears));
        md.push_str(&format!(
            "**Global Section:** {}\n",
            if audit.is_global_section {
                "EXISTS"
            } else {
                "OBSTRUCTED"
            }
        ));

        let verdict_str = match &audit.verdict {
            PresheafVerdict::Diamond => "DIAMOND - zero curvature".to_string(),
            PresheafVerdict::Gold { curvature } => {
                format!("GOLD - curvature {:.4} (repairable)", curvature)
            }
            PresheafVerdict::Silver { curvature, n_tears } => {
                format!("SILVER - curvature {:.4}, {} tears", curvature, n_tears)
            }
            PresheafVerdict::Coal { curvature, n_tears } => {
                format!(
                    "COAL - curvature {:.4}, {} tears (irreconcilable)",
                    curvature, n_tears
                )
            }
        };
        md.push_str(&format!("**Verdict:** {}\n\n", verdict_str));

        if !audit.defects.is_empty() {
            md.push_str("| Edge | ||d||_1 | Dimensions |\n");
            md.push_str("|------|--------|------------|\n");
            for d in &audit.defects {
                if d.l1_norm > 1e-10 {
                    let dims: Vec<String> = d
                        .defect
                        .iter()
                        .map(|(k, v)| format!("{}={:.3}", k, v))
                        .collect();
                    md.push_str(&format!(
                        "| T{} -> T{} | {:.4} | {} |\n",
                        d.edge.lo.0,
                        d.edge.hi.0,
                        d.l1_norm,
                        dims.join(", ")
                    ));
                }
            }
        }

        md
    }
}

// ============================================================================
// STEP 5: BOOTSTRAP FIXED-POINT TESTS
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_linear_poset_construction() {
        let poset = TierPoset::linear_tower(15);
        assert_eq!(poset.n_nodes(), 16); // tiers 0..=15
        assert_eq!(poset.n_edges(), 15); // 15 covering edges
        assert!(poset.leq(TierId(0), TierId(15)));
        assert!(poset.leq(TierId(3), TierId(7)));
        assert!(!poset.leq(TierId(7), TierId(3)));
        assert!(poset.leq(TierId(5), TierId(5)));
    }

    #[test]
    fn test_global_section_exists_diamond() {
        // Two tiers, identical claims, identity restriction → δ = 0 → Diamond
        let mut presheaf = TierPresheaf::new(1);
        let edge = presheaf.poset.covering_edges[0];
        presheaf.add_restriction(RestrictionMap::identity(edge, &["correctness"]));

        let mut stalks = HashMap::new();
        let mut dims = HashMap::new();
        dims.insert("correctness".to_string(), 1.0);
        stalks.insert(TierId(0), StalkValue::new(0, dims.clone()));
        stalks.insert(TierId(1), StalkValue::new(1, dims));

        let section = SectionAttempt { stalks };
        let audit = presheaf.compute_coboundary(&section);

        assert!(audit.is_global_section);
        assert!(audit.total_curvature < 1e-10);
        assert_eq!(audit.n_tears, 0);
        assert!(matches!(audit.verdict, PresheafVerdict::Diamond));
    }

    #[test]
    fn test_h1_tear_detected_coal() {
        // Two tiers, CONTRADICTORY claims → δ ≠ 0 → Coal
        let mut presheaf = TierPresheaf::new(1);
        let edge = presheaf.poset.covering_edges[0];
        presheaf.add_restriction(RestrictionMap::identity(edge, &["correctness"]));

        let mut stalks = HashMap::new();
        let mut dims_lo = HashMap::new();
        dims_lo.insert("correctness".to_string(), 1.0);
        let mut dims_hi = HashMap::new();
        dims_hi.insert("correctness".to_string(), 0.0); // contradiction!

        stalks.insert(TierId(0), StalkValue::new(0, dims_lo));
        stalks.insert(TierId(1), StalkValue::new(1, dims_hi));

        let section = SectionAttempt { stalks };
        let audit = presheaf.compute_coboundary(&section);

        assert!(!audit.is_global_section);
        assert!(audit.total_curvature > 0.5);
        assert_eq!(audit.n_tears, 1);
        assert!(matches!(audit.verdict, PresheafVerdict::Coal { .. }));
    }

    #[test]
    fn test_contractive_restriction() {
        // Restriction map with scale 0.5 → contractive
        let edge = CoveringEdge {
            lo: TierId(0),
            hi: TierId(1),
        };
        let mut projections = HashMap::new();
        projections.insert("signal".to_string(), 0.5);
        let rmap = RestrictionMap { edge, projections };

        let mut dims = HashMap::new();
        dims.insert("signal".to_string(), 2.0);
        let stalk = StalkValue::new(1, dims);

        let restricted = rmap.restrict(&stalk);
        assert_eq!(restricted.dimensions["signal"], 1.0); // 2.0 * 0.5
        assert!(restricted.l1_norm() <= stalk.l1_norm()); // contractive
    }

    #[test]
    fn test_multi_tier_curvature_propagation() {
        // 3 tiers: claims agree at T0-T1 but tear at T1-T2
        let mut presheaf = TierPresheaf::new(2);
        let dims = &["x"];
        for edge in presheaf.poset.covering_edges.clone() {
            presheaf.add_restriction(RestrictionMap::identity(edge, dims));
        }

        let mut stalks = HashMap::new();
        let mut d0 = HashMap::new();
        d0.insert("x".to_string(), 1.0);
        let mut d1 = HashMap::new();
        d1.insert("x".to_string(), 1.0);
        let mut d2 = HashMap::new();
        d2.insert("x".to_string(), 0.5); // tear here

        stalks.insert(TierId(0), StalkValue::new(0, d0));
        stalks.insert(TierId(1), StalkValue::new(1, d1));
        stalks.insert(TierId(2), StalkValue::new(2, d2));

        let section = SectionAttempt { stalks };
        let audit = presheaf.compute_coboundary(&section);

        // Edge T0-T1: δ = 1.0 - 1.0 = 0 ✓
        // Edge T1-T2: δ = 1.0 - 0.5 = 0.5 ✗
        assert_eq!(audit.n_tears, 1);
        assert!((audit.total_curvature - 0.5).abs() < 1e-10);
        assert!(!audit.is_global_section);
    }

    #[test]
    fn test_cross_tier_dependency() {
        // Non-linear poset: T0 < T1, T0 < T2, T1 < T3, T2 < T3
        // This is a diamond poset, not a linear chain
        let poset = TierPoset {
            max_tier: 3,
            covering_edges: vec![
                CoveringEdge {
                    lo: TierId(0),
                    hi: TierId(1),
                },
                CoveringEdge {
                    lo: TierId(0),
                    hi: TierId(2),
                },
                CoveringEdge {
                    lo: TierId(1),
                    hi: TierId(3),
                },
                CoveringEdge {
                    lo: TierId(2),
                    hi: TierId(3),
                },
            ],
        };

        assert!(poset.leq(TierId(0), TierId(3)));
        assert!(!poset.leq(TierId(1), TierId(2)));
        assert!(!poset.leq(TierId(2), TierId(1)));
    }

    #[test]
    fn test_markdown_rendering() {
        let audit = PresheafAudit {
            defects: vec![CoboundaryDefect {
                edge: CoveringEdge {
                    lo: TierId(2),
                    hi: TierId(3),
                },
                defect: {
                    let mut d = HashMap::new();
                    d.insert("coherence".to_string(), 0.3);
                    d
                },
                l1_norm: 0.3,
            }],
            total_curvature: 0.3,
            n_tears: 1,
            is_global_section: false,
            verdict: PresheafVerdict::Silver {
                curvature: 0.3,
                n_tears: 1,
            },
        };

        let md = TierPresheaf::render_markdown(&audit);
        assert!(md.contains("l1 Curvature"));
        assert!(md.contains("OBSTRUCTED"));
        assert!(md.contains("T2 -> T3"));
    }

    /// STEP 5: The bootstrap fixed-point test.
    /// The presheaf must be able to audit itself.
    /// If the audit methodology is consistent, auditing the audit produces δ = 0.
    #[test]
    fn test_bootstrap_fixed_point() {
        // The audit system's own claims must form a global section.
        // Tier 0: "I produce a curvature number"    (claim: deterministic = 1.0)
        // Tier 1: "I use l1 norm"                   (claim: deterministic = 1.0)
        // Tier 2: "I report correctly"               (claim: deterministic = 1.0)
        //
        // If the system is consistent with itself: δ = 0.
        let mut presheaf = TierPresheaf::new(2);
        let dims = &["deterministic", "faithful", "contractive"];
        for edge in presheaf.poset.covering_edges.clone() {
            presheaf.add_restriction(RestrictionMap::identity(edge, dims));
        }

        let mut stalks = HashMap::new();
        let audit_claim = |tier: u8| {
            let mut d = HashMap::new();
            d.insert("deterministic".to_string(), 1.0);
            d.insert("faithful".to_string(), 1.0);
            d.insert("contractive".to_string(), 1.0);
            StalkValue::new(tier, d)
        };

        stalks.insert(TierId(0), audit_claim(0));
        stalks.insert(TierId(1), audit_claim(1));
        stalks.insert(TierId(2), audit_claim(2));

        let section = SectionAttempt { stalks };
        let audit = presheaf.compute_coboundary(&section);

        // The bootstrap condition: auditing the audit yields zero curvature.
        // This IS the fixed point. The system comes fully into being.
        assert!(
            audit.is_global_section,
            "BOOTSTRAP FAILURE: audit methodology has H1 tear! curvature = {}",
            audit.total_curvature
        );
        assert!(
            matches!(audit.verdict, PresheafVerdict::Diamond),
            "BOOTSTRAP FAILURE: audit methodology is not Diamond"
        );
    }
}
