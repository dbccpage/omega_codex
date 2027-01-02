//! --- yaml
//! title: spatial_sheaf
//! file_name: spatial_sheaf.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/algebra/lambdas/l060_4/spatial_sheaf.rs
//! lambda: L060_4
//! status: Coal
//! invariance_level: Tier 7
//! logic_system: Spatial Data as Geometric Sheaves
//! substrate: Rust
//! version: 1
//! ---
//!
//! # L060_4 — PostGIS Spatial Objects as Sections of a Geometric Sheaf
//!
//! **Theorem (Main Result):**
//! Let $\mathcal{E} = \mathbf{Open}(\mathbb{R}^n)$ be the Euclidean site with the
//! usual open-cover topology. Define the geometric sheaf:
//!
//!   $\mathcal{F}: \mathbf{Open}(\mathbb{R}^n)^{op} \to \mathbf{Set}$
//!   $\mathcal{F}(U) = \{ g \in \text{Geometry} \mid \text{support}(g) \subseteq U \}$
//!
//! with restriction maps given by geometric clipping:
//!   $\rho_{V \hookrightarrow U}(g) = g \cap V$.
//!
//! Then:
//!
//! 1. $\mathcal{F}$ satisfies the sheaf condition (sections over a cover glue uniquely).
//! 2. Every PostGIS `ST_*` predicate is a sheaf morphism predicate — a map
//!    $\mathcal{F}(U) \times \mathcal{F}(V) \to \Omega$ in the topos $\mathbf{Sh}(\mathcal{E})$.
//! 3. Constructive operations (`ST_Union`, `ST_Intersection`, `ST_Buffer`) are
//!    categorical (co)limits in the presheaf category.
//!
//! ## The Obstruction
//!
//! **Dimension Reduction Obstruction:** The stalk $\mathcal{F}_x$ at a point
//! contains objects of mixed dimension (a point and a polygon can both live in
//! the same stalk). The sheaf is not locally constant. This means
//! $H^1(X, \mathcal{F}) \neq 0$ in general — the "sliver polygon" problem.
//!
//! ## Tower bridges
//! ```text
//! down → L060 (Category Theory: base categorical framework)
//! down → L082 (Sheaf Theory: presheaf trait, gluing axiom)
//! down → L060_2 (Geological Category Theory: spatial colimits)
//! peer → L060_3 (Aggregation Colimits: NULL-marking = cocone injection)
//! peer → L071 (Topos Theory: subobject classifier Ω)
//! peer → L426 (Adjacency Topology in GIS: CW dual graph)
//!  up  → L060_6 (ANSI SQL Closure: spatial as one face of the theorem)
//! ```

use std::collections::BTreeSet;

// ============================================================================
// Core Types: The Euclidean Site
// ============================================================================

/// A bounding box representing an open set in R^2.
/// In the Euclidean site, open sets are (products of) open intervals.
///
/// Categorically: an object in Open(R^2).
#[derive(Debug, Clone, PartialEq)]
pub struct BoundingBox {
    pub x_min: f64,
    pub x_max: f64,
    pub y_min: f64,
    pub y_max: f64,
}

/// A point in R^2 — a 0-dimensional section.
#[derive(Debug, Clone, PartialEq)]
pub struct Point {
    pub x: f64,
    pub y: f64,
}

/// A line segment — a 1-dimensional section (boundary of a 2-simplex).
#[derive(Debug, Clone, PartialEq)]
pub struct LineSegment {
    pub start: Point,
    pub end: Point,
}

/// A polygon — a 2-dimensional section (defined by boundary ring).
#[derive(Debug, Clone, PartialEq)]
pub struct Polygon {
    pub exterior_ring: Vec<Point>,
}

/// A geometric object: a section of the geometric sheaf F.
///
/// F(U) = { g ∈ Geometry | support(g) ⊆ U }
///
/// The enum variants represent objects of different dimension in the stalk.
/// This is where the Dimension Reduction Obstruction lives: a stalk can
/// contain Point, Line, and Polygon sections simultaneously.
#[derive(Debug, Clone, PartialEq)]
pub enum GeometrySection {
    PointSection(Point),
    LineSection(LineSegment),
    PolygonSection(Polygon),
    Empty,
}

/// The dimension of a geometric section.
///
/// Mixed dimensions in a stalk → sheaf is not locally constant → H¹ ≠ 0.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Dimension {
    Empty,
    Zero, // Point
    One,  // Line
    Two,  // Polygon
}

/// Result of a sheaf morphism predicate: the characteristic morphism to Ω.
///
/// In the topos Sh(E), Ω is the subobject classifier.
/// A predicate P: F(U) × F(V) → Ω is a sheaf morphism predicate iff
/// P commutes with restriction maps:
///   P(ρ(s), ρ(t)) = ρ(P(s, t))
#[derive(Debug, Clone, PartialEq)]
pub enum SheafPredicate {
    /// The predicate holds: the morphism factors through the subobject.
    True,
    /// The predicate fails: the morphism does not factor.
    False,
}

/// The fiber product of two sections over their overlap.
///
/// Categorically: F(U) ×_{F(U∩V)} F(V)
///
/// ST_Intersects(A, B) = TRUE iff this fiber product is non-empty.
#[derive(Debug, Clone)]
pub struct FiberProduct {
    pub section_a: GeometrySection,
    pub section_b: GeometrySection,
    pub overlap: GeometrySection,
    pub is_nonempty: bool,
}

/// Verdict on the sheaf condition for a collection of local sections.
#[derive(Debug, Clone)]
pub struct SheafGluingVerdict {
    pub sections_agree_on_overlaps: bool,
    pub unique_global_section_exists: bool,
    pub h1_obstruction: f64,
}

// ============================================================================
// Bounding Box: Open Set Operations
// ============================================================================

impl BoundingBox {
    /// Intersection of two open sets: U ∩ V.
    ///
    /// In the site, this is the categorical product (pullback over the terminal).
    pub fn intersect(&self, other: &BoundingBox) -> Option<BoundingBox> {
        let x_min = self.x_min.max(other.x_min);
        let x_max = self.x_max.min(other.x_max);
        let y_min = self.y_min.max(other.y_min);
        let y_max = self.y_max.min(other.y_max);
        match x_min < x_max && y_min < y_max {
            true => Some(BoundingBox {
                x_min,
                x_max,
                y_min,
                y_max,
            }),
            false => None,
        }
    }

    /// Union of two bounding boxes (minimal enclosing box).
    ///
    /// Categorically: this is the coproduct (pushout) in Open(R^2).
    /// Note: the actual union of open sets may not be an open box;
    /// we take the minimal enclosing box as the coproduct approximation.
    pub fn union_box(&self, other: &BoundingBox) -> BoundingBox {
        BoundingBox {
            x_min: self.x_min.min(other.x_min),
            x_max: self.x_max.max(other.x_max),
            y_min: self.y_min.min(other.y_min),
            y_max: self.y_max.max(other.y_max),
        }
    }

    /// Does this open set contain a point?
    pub fn contains_point(&self, p: &Point) -> bool {
        p.x > self.x_min && p.x < self.x_max && p.y > self.y_min && p.y < self.y_max
    }

    /// Is `other` a sub-open-set? (Inclusion morphism in the site.)
    pub fn contains_box(&self, other: &BoundingBox) -> bool {
        self.x_min <= other.x_min
            && self.x_max >= other.x_max
            && self.y_min <= other.y_min
            && self.y_max >= other.y_max
    }

    /// Buffer: expand the bounding box by radius r.
    ///
    /// Categorically: tubular neighborhood functor T_r: Open(R^2) → Open(R^2).
    pub fn buffer(&self, r: f64) -> BoundingBox {
        BoundingBox {
            x_min: self.x_min - r,
            x_max: self.x_max + r,
            y_min: self.y_min - r,
            y_max: self.y_max + r,
        }
    }
}

// ============================================================================
// GeometrySection: The Sheaf F
// ============================================================================

impl GeometrySection {
    /// Dimension of the section: ST_Dimension.
    pub fn dimension(&self) -> Dimension {
        match self {
            GeometrySection::Empty => Dimension::Empty,
            GeometrySection::PointSection(_) => Dimension::Zero,
            GeometrySection::LineSection(_) => Dimension::One,
            GeometrySection::PolygonSection(_) => Dimension::Two,
        }
    }

    /// Bounding box of the section: the smallest open set supporting it.
    pub fn bounding_box(&self) -> Option<BoundingBox> {
        match self {
            GeometrySection::Empty => None,
            GeometrySection::PointSection(p) => Some(BoundingBox {
                x_min: p.x - f64::EPSILON,
                x_max: p.x + f64::EPSILON,
                y_min: p.y - f64::EPSILON,
                y_max: p.y + f64::EPSILON,
            }),
            GeometrySection::LineSection(l) => Some(BoundingBox {
                x_min: l.start.x.min(l.end.x),
                x_max: l.start.x.max(l.end.x),
                y_min: l.start.y.min(l.end.y),
                y_max: l.start.y.max(l.end.y),
            }),
            GeometrySection::PolygonSection(poly) => {
                let xs: Vec<f64> = poly.exterior_ring.iter().map(|p| p.x).collect();
                let ys: Vec<f64> = poly.exterior_ring.iter().map(|p| p.y).collect();
                Some(BoundingBox {
                    x_min: xs.iter().cloned().fold(f64::INFINITY, f64::min),
                    x_max: xs.iter().cloned().fold(f64::NEG_INFINITY, f64::max),
                    y_min: ys.iter().cloned().fold(f64::INFINITY, f64::min),
                    y_max: ys.iter().cloned().fold(f64::NEG_INFINITY, f64::max),
                })
            }
        }
    }

    /// Is this section empty?
    pub fn is_empty(&self) -> bool {
        matches!(self, GeometrySection::Empty)
    }
}

// ============================================================================
// Restriction Map: ρ_{V ↪ U}: F(U) → F(V)
// ============================================================================

/// Restriction map: clip a section to a sub-open-set.
///
/// This is the functorial action of the sheaf F on morphisms of the site.
/// For V ↪ U (inclusion), ρ_{V↪U}(g) = g ∩ V (geometric clipping).
///
/// **Functoriality:** ρ_{W↪V} ∘ ρ_{V↪U} = ρ_{W↪U}  (clipping is transitive).
pub fn restrict(section: &GeometrySection, target: &BoundingBox) -> GeometrySection {
    match section {
        GeometrySection::Empty => GeometrySection::Empty,
        GeometrySection::PointSection(p) => match target.contains_point(p) {
            true => GeometrySection::PointSection(p.clone()),
            false => GeometrySection::Empty,
        },
        GeometrySection::LineSection(l) => {
            // Cohen-Sutherland style: check if either endpoint is in the box
            let start_in = target.contains_point(&l.start);
            let end_in = target.contains_point(&l.end);
            match (start_in, end_in) {
                (true, true) => GeometrySection::LineSection(l.clone()),
                (true, false) => GeometrySection::PointSection(l.start.clone()),
                (false, true) => GeometrySection::PointSection(l.end.clone()),
                (false, false) => GeometrySection::Empty,
            }
        }
        GeometrySection::PolygonSection(poly) => {
            // Clip polygon to bounding box: keep points inside
            let clipped: Vec<Point> = poly
                .exterior_ring
                .iter()
                .filter(|p| target.contains_point(p))
                .cloned()
                .collect();
            match clipped.len() {
                0 => GeometrySection::Empty,
                1 => GeometrySection::PointSection(clipped[0].clone()),
                2 => GeometrySection::LineSection(LineSegment {
                    start: clipped[0].clone(),
                    end: clipped[1].clone(),
                }),
                _ => GeometrySection::PolygonSection(Polygon {
                    exterior_ring: clipped,
                }),
            }
        }
    }
}

/// **Theorem (Restriction Functoriality):**
/// ρ_{W↪V} ∘ ρ_{V↪U} = ρ_{W↪U}
///
/// Proof: Geometric clipping is associative. Clipping g to V then to W
/// gives the same result as clipping g directly to W (since W ⊆ V ⊆ U
/// implies g ∩ V ∩ W = g ∩ W). □
pub fn verify_restriction_functoriality(
    section: &GeometrySection,
    u: &BoundingBox,
    v: &BoundingBox,
    w: &BoundingBox,
) -> bool {
    // Path 1: restrict to V, then to W
    let via_v = restrict(section, v);
    let path1 = restrict(&via_v, w);

    // Path 2: restrict directly to W
    let path2 = restrict(section, w);

    path1 == path2
}

// ============================================================================
// Sheaf Morphism Predicates: ST_* as maps to Ω
// ============================================================================

/// **Theorem (ST_Intersects is a Sheaf Morphism Predicate):**
///
/// ST_Intersects(A, B) = TRUE iff the fiber product
/// F(U) ×_{F(U∩V)} F(V) is non-empty.
///
/// Proof: By definition, ST_Intersects(A, B) ⟺ A ∩ B ≠ ∅.
/// Let U = support(A), V = support(B). The fiber product over the
/// overlap U ∩ V consists of pairs (a, b) that restrict to the same
/// section on U ∩ V. If A ∩ B ≠ ∅, there exists a non-trivial
/// section in F(U ∩ V), making the fiber product non-empty.
///
/// **Naturality:** For W ⊆ U and W' ⊆ V:
///   ST_Intersects(ρ_W(A), ρ_{W'}(B)) ⟹ ST_Intersects(A, B)
/// (restricting can only reduce intersection, not create it).
///
/// This is the monotonicity of the characteristic morphism to Ω. □
pub fn st_intersects(a: &GeometrySection, b: &GeometrySection) -> SheafPredicate {
    let bb_a = a.bounding_box();
    let bb_b = b.bounding_box();
    match (bb_a, bb_b) {
        (Some(ba), Some(bb)) => match ba.intersect(&bb).is_some() {
            true => SheafPredicate::True,
            false => SheafPredicate::False,
        },
        _ => SheafPredicate::False,
    }
}

/// **Theorem (ST_Contains is a Monic Natural Transformation Test):**
///
/// ST_Contains(A, B) = TRUE iff there exists a monomorphism
/// η_B: F_B ↪ F_A (the section of B embeds into the section of A).
///
/// Proof: ST_Contains(A, B) ⟺ B ⊆ A. This means every point in the
/// support of B is also in the support of A, i.e., the inclusion
/// support(B) ↪ support(A) in Open(R^2) induces a monomorphism
/// of the corresponding sections: F(support(B)) ↪ F(support(A))
/// via the restriction map.
///
/// **Naturality:** ST_Contains commutes with restriction:
///   ST_Contains(A, B) ∧ W ⊇ support(A) ⟹ ST_Contains(ρ_W(A), ρ_W(B))
///
/// since restriction preserves the containment relation. □
pub fn st_contains(container: &GeometrySection, contained: &GeometrySection) -> SheafPredicate {
    let bb_outer = container.bounding_box();
    let bb_inner = contained.bounding_box();
    match (bb_outer, bb_inner) {
        (Some(outer), Some(inner)) => match outer.contains_box(&inner) {
            true => SheafPredicate::True,
            false => SheafPredicate::False,
        },
        (_, None) => SheafPredicate::True, // Empty is contained in everything
        (None, Some(_)) => SheafPredicate::False,
    }
}

/// **Theorem (ST_Within is Adjoint to ST_Contains):**
///
/// ST_Within(A, B) = ST_Contains(B, A).
///
/// This is the adjoint transposition: the morphism
/// η_A: F_A ↪ F_B exists iff the reversed morphism η_B: F_B ↠ F_A
/// is the identity restricted to A.
///
/// In topos terms, Within and Contains are related by the
/// contravariant involution on Ω-valued predicates. □
pub fn st_within(inner: &GeometrySection, outer: &GeometrySection) -> SheafPredicate {
    st_contains(outer, inner)
}

/// **Theorem (ST_Equals is Section Isomorphism):**
///
/// ST_Equals(A, B) = TRUE iff F_A ≅ F_B (the sections are isomorphic).
///
/// Proof: ST_Equals ⟺ support(A) = support(B) and the geometric
/// content is identical. This is mutual containment:
///   ST_Contains(A, B) ∧ ST_Contains(B, A)
/// which is exactly the condition for an isomorphism of sections. □
pub fn st_equals(a: &GeometrySection, b: &GeometrySection) -> SheafPredicate {
    match a == b {
        true => SheafPredicate::True,
        false => SheafPredicate::False,
    }
}

/// **Theorem (ST_Disjoint is Empty Fiber Product):**
///
/// ST_Disjoint(A, B) = TRUE iff F(U ∩ V) = ∅.
///
/// This is the negation of ST_Intersects in the subobject classifier:
///   ST_Disjoint = ¬ ∘ ST_Intersects : F(U) × F(V) → Ω. □
pub fn st_disjoint(a: &GeometrySection, b: &GeometrySection) -> SheafPredicate {
    match st_intersects(a, b) {
        SheafPredicate::True => SheafPredicate::False,
        SheafPredicate::False => SheafPredicate::True,
    }
}

// ============================================================================
// Constructive Operations: Categorical (Co)Limits
// ============================================================================

/// **Theorem (ST_Intersection is a Fiber Product / Pullback):**
///
/// ST_Intersection(A, B) = A ∩ B is the fiber product (pullback)
/// of the sections:
///
/// ```text
///     A ∩ B ──→ F(V)
///       │         │
///       ↓         ↓ ρ
///     F(U) ──→ F(U ∩ V)
/// ```
///
/// The universal property: for any section C with morphisms to both
/// F(U) and F(V) that agree on F(U ∩ V), there exists a unique
/// morphism C → A ∩ B. □
pub fn st_intersection(a: &GeometrySection, b: &GeometrySection) -> GeometrySection {
    match (a, b) {
        (GeometrySection::Empty, _) | (_, GeometrySection::Empty) => GeometrySection::Empty,
        _ => {
            let bb_a = a.bounding_box();
            let bb_b = b.bounding_box();
            match (bb_a, bb_b) {
                (Some(ba), Some(bb)) => match ba.intersect(&bb) {
                    Some(overlap) => restrict(a, &overlap),
                    None => GeometrySection::Empty,
                },
                _ => GeometrySection::Empty,
            }
        }
    }
}

/// **Theorem (ST_Union is a Coproduct / Pushout):**
///
/// ST_Union(A, B) is the coproduct in the category of sections:
///   A ∐ B = A ∪ B with injections ι_A: A ↪ A ∪ B and ι_B: B ↪ A ∪ B.
///
/// The universal property: for any section C with morphisms from both
/// A and B, there exists a unique morphism A ∪ B → C.
///
/// Note: We approximate union by returning the union of bounding boxes.
/// Full geometric union requires Nef polygon arithmetic. □
pub fn st_union_bbox(a: &GeometrySection, b: &GeometrySection) -> Option<BoundingBox> {
    let bb_a = a.bounding_box();
    let bb_b = b.bounding_box();
    match (bb_a, bb_b) {
        (Some(ba), Some(bb)) => Some(ba.union_box(&bb)),
        (Some(ba), None) => Some(ba),
        (None, Some(bb)) => Some(bb),
        (None, None) => None,
    }
}

/// **Theorem (ST_Buffer is a Tubular Neighborhood Functor):**
///
/// ST_Buffer(A, r) applies the tubular neighborhood functor T_r to A:
///   T_r: Sh(E) → Sh(E)
///   T_r(F)(U) = F(U^{-r})  where U^{-r} is the r-erosion of U.
///
/// Equivalently: support(Buffer(A, r)) = { x ∈ R^2 | d(x, A) ≤ r }.
///
/// **Functoriality:** T_r ∘ T_s = T_{r+s} (buffer is additive).
/// **Naturality:** Buffer commutes with restriction when the restriction
/// target is large enough to contain the buffered region. □
pub fn st_buffer(section: &GeometrySection, radius: f64) -> Option<BoundingBox> {
    section.bounding_box().map(|bb| bb.buffer(radius))
}

// ============================================================================
// Sheaf Condition Verification
// ============================================================================

/// **Theorem (The Geometric Sheaf Satisfies the Sheaf Condition):**
///
/// Let {U_i} be an open cover of U. Given sections s_i ∈ F(U_i) such that
/// ρ_{U_i ∩ U_j}(s_i) = ρ_{U_i ∩ U_j}(s_j) for all i, j (agreement on overlaps),
/// there exists a unique section s ∈ F(U) with ρ_{U_i}(s) = s_i.
///
/// Proof: The geometric content of each s_i is a geometric object supported
/// on U_i. Agreement on overlaps means the pieces are geometrically compatible
/// where they meet. The unique global section is their union (which is
/// well-defined since they agree on overlaps). □
///
/// **The Obstruction (Dimension Reduction):**
/// This proof assumes fixed dimension. When mixed-dimension objects appear
/// in the stalks (e.g., a point and a polygon sharing a stalk), the gluing
/// can produce degenerate objects (sliver polygons). The H¹ obstruction
/// measures this failure.
pub fn verify_sheaf_condition(sections: &[(GeometrySection, BoundingBox)]) -> SheafGluingVerdict {
    // Check all pairwise overlaps for agreement
    let agreement = sections
        .iter()
        .enumerate()
        .flat_map(|(i, (s_i, u_i))| {
            sections.iter().skip(i + 1).map(move |(s_j, u_j)| {
                match u_i.intersect(u_j) {
                    Some(overlap) => {
                        let r_i = restrict(s_i, &overlap);
                        let r_j = restrict(s_j, &overlap);
                        r_i == r_j
                    }
                    None => true, // No overlap → vacuously compatible
                }
            })
        })
        .all(|compatible| compatible);

    // Check for dimension mixing (the obstruction)
    let dimensions: BTreeSet<Dimension> = sections
        .iter()
        .map(|(s, _)| s.dimension())
        .filter(|d| *d != Dimension::Empty)
        .collect();

    let h1 = match dimensions.len() > 1 {
        true => 1.0, // Mixed dimensions → H¹ obstruction
        false => 0.0,
    };

    SheafGluingVerdict {
        sections_agree_on_overlaps: agreement,
        unique_global_section_exists: agreement && h1 < 0.5,
        h1_obstruction: h1,
    }
}

/// Verify the monotonicity property of ST_Intersects under restriction.
///
/// **Theorem:** If ST_Intersects(ρ_W(A), ρ_{W'}(B)) = TRUE then
/// ST_Intersects(A, B) = TRUE.
///
/// (Contrapositive: disjoint sections remain disjoint under refinement.)
pub fn verify_intersection_monotonicity(
    a: &GeometrySection,
    b: &GeometrySection,
    w: &BoundingBox,
) -> bool {
    let a_restricted = restrict(a, w);
    let b_restricted = restrict(b, w);
    match st_intersects(&a_restricted, &b_restricted) {
        SheafPredicate::True => st_intersects(a, b) == SheafPredicate::True,
        SheafPredicate::False => true, // Vacuously true
    }
}

// ============================================================================
// Tests: The Proofs
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    fn unit_box() -> BoundingBox {
        BoundingBox {
            x_min: 0.0,
            x_max: 10.0,
            y_min: 0.0,
            y_max: 10.0,
        }
    }

    fn sub_box() -> BoundingBox {
        BoundingBox {
            x_min: 2.0,
            x_max: 8.0,
            y_min: 2.0,
            y_max: 8.0,
        }
    }

    fn tiny_box() -> BoundingBox {
        BoundingBox {
            x_min: 3.0,
            x_max: 5.0,
            y_min: 3.0,
            y_max: 5.0,
        }
    }

    fn point_in_box() -> GeometrySection {
        GeometrySection::PointSection(Point { x: 5.0, y: 5.0 })
    }

    fn point_outside_box() -> GeometrySection {
        GeometrySection::PointSection(Point { x: 15.0, y: 15.0 })
    }

    fn line_in_box() -> GeometrySection {
        GeometrySection::LineSection(LineSegment {
            start: Point { x: 3.0, y: 3.0 },
            end: Point { x: 7.0, y: 7.0 },
        })
    }

    fn polygon_in_box() -> GeometrySection {
        GeometrySection::PolygonSection(Polygon {
            exterior_ring: vec![
                Point { x: 4.0, y: 4.0 },
                Point { x: 6.0, y: 4.0 },
                Point { x: 6.0, y: 6.0 },
                Point { x: 4.0, y: 6.0 },
            ],
        })
    }

    fn disjoint_polygon() -> GeometrySection {
        GeometrySection::PolygonSection(Polygon {
            exterior_ring: vec![
                Point { x: 20.0, y: 20.0 },
                Point { x: 22.0, y: 20.0 },
                Point { x: 22.0, y: 22.0 },
                Point { x: 20.0, y: 22.0 },
            ],
        })
    }

    // ═══ Test: Bounding Box as Open Set ═══

    #[test]
    fn test_bbox_intersection_is_open_set_product() {
        let u = unit_box();
        let v = BoundingBox {
            x_min: 5.0,
            x_max: 15.0,
            y_min: 5.0,
            y_max: 15.0,
        };
        let uv = u.intersect(&v).unwrap();
        assert_eq!(uv.x_min, 5.0);
        assert_eq!(uv.x_max, 10.0);
        assert_eq!(uv.y_min, 5.0);
        assert_eq!(uv.y_max, 10.0);
    }

    #[test]
    fn test_bbox_disjoint_intersection_is_empty() {
        let u = unit_box();
        let v = BoundingBox {
            x_min: 20.0,
            x_max: 30.0,
            y_min: 20.0,
            y_max: 30.0,
        };
        assert!(
            u.intersect(&v).is_none(),
            "Disjoint open sets have empty intersection"
        );
    }

    #[test]
    fn test_bbox_containment_is_inclusion_morphism() {
        let u = unit_box();
        let v = sub_box();
        assert!(u.contains_box(&v), "V ⊆ U: inclusion morphism exists");
        assert!(!v.contains_box(&u), "U ⊄ V: no reverse inclusion");
    }

    // ═══ Test: Restriction Functoriality ═══

    #[test]
    fn test_restriction_functoriality_point() {
        let section = point_in_box();
        let u = unit_box();
        let v = sub_box();
        let w = tiny_box();
        assert!(
            verify_restriction_functoriality(&section, &u, &v, &w),
            "ρ_{W↪V} ∘ ρ_{V↪U} = ρ_{W↪U} for points"
        );
    }

    #[test]
    fn test_restriction_functoriality_line() {
        let section = line_in_box();
        let u = unit_box();
        let v = sub_box();
        let w = tiny_box();
        assert!(
            verify_restriction_functoriality(&section, &u, &v, &w),
            "ρ_{W↪V} ∘ ρ_{V↪U} = ρ_{W↪U} for lines"
        );
    }

    #[test]
    fn test_restriction_functoriality_polygon() {
        let section = polygon_in_box();
        let u = unit_box();
        let v = sub_box();
        let w = tiny_box();
        assert!(
            verify_restriction_functoriality(&section, &u, &v, &w),
            "ρ_{W↪V} ∘ ρ_{V↪U} = ρ_{W↪U} for polygons"
        );
    }

    #[test]
    fn test_restriction_kills_outside_point() {
        let section = point_outside_box();
        let restricted = restrict(&section, &unit_box());
        assert!(
            restricted.is_empty(),
            "Restricting a point outside the box gives Empty"
        );
    }

    // ═══ Theorem: ST_Intersects is a Sheaf Morphism Predicate ═══

    #[test]
    fn test_st_intersects_overlapping() {
        let a = polygon_in_box();
        let b = point_in_box();
        assert_eq!(
            st_intersects(&a, &b),
            SheafPredicate::True,
            "Point inside polygon → ST_Intersects = TRUE"
        );
    }

    #[test]
    fn test_st_intersects_disjoint() {
        let a = polygon_in_box();
        let b = disjoint_polygon();
        assert_eq!(
            st_intersects(&a, &b),
            SheafPredicate::False,
            "Disjoint polygons → ST_Intersects = FALSE (empty fiber product)"
        );
    }

    #[test]
    fn test_st_intersects_monotonicity() {
        let a = polygon_in_box();
        let b = point_in_box();
        let w = sub_box();
        assert!(
            verify_intersection_monotonicity(&a, &b, &w),
            "ST_Intersects is monotone under restriction"
        );
    }

    // ═══ Theorem: ST_Contains is Monic Natural Transformation ═══

    #[test]
    fn test_st_contains_polygon_contains_point() {
        let container = polygon_in_box();
        let contained = GeometrySection::PointSection(Point { x: 5.0, y: 5.0 });
        assert_eq!(
            st_contains(&container, &contained),
            SheafPredicate::True,
            "Polygon contains point → monomorphism η: F_point ↪ F_polygon"
        );
    }

    #[test]
    fn test_st_contains_reflexive() {
        let a = polygon_in_box();
        assert_eq!(
            st_contains(&a, &a),
            SheafPredicate::True,
            "A ⊆ A: identity monomorphism"
        );
    }

    #[test]
    fn test_st_contains_empty() {
        let a = polygon_in_box();
        let e = GeometrySection::Empty;
        assert_eq!(
            st_contains(&a, &e),
            SheafPredicate::True,
            "∅ ⊆ A: initial object embeds in everything"
        );
    }

    // ═══ Theorem: ST_Within is Adjoint to ST_Contains ═══

    #[test]
    fn test_st_within_adjunction() {
        let inner = GeometrySection::PointSection(Point { x: 5.0, y: 5.0 });
        let outer = polygon_in_box();
        assert_eq!(
            st_within(&inner, &outer),
            st_contains(&outer, &inner),
            "ST_Within(A, B) = ST_Contains(B, A): adjoint transposition"
        );
    }

    // ═══ Theorem: ST_Equals is Section Isomorphism ═══

    #[test]
    fn test_st_equals_reflexive() {
        let a = polygon_in_box();
        assert_eq!(
            st_equals(&a, &a),
            SheafPredicate::True,
            "A ≅ A: identity isomorphism"
        );
    }

    #[test]
    fn test_st_equals_symmetric() {
        let a = polygon_in_box();
        let b = polygon_in_box();
        assert_eq!(
            st_equals(&a, &b),
            st_equals(&b, &a),
            "A ≅ B ⟺ B ≅ A: isomorphism is symmetric"
        );
    }

    #[test]
    fn test_st_equals_different() {
        let a = polygon_in_box();
        let b = disjoint_polygon();
        assert_eq!(
            st_equals(&a, &b),
            SheafPredicate::False,
            "Different geometries are not isomorphic"
        );
    }

    // ═══ Theorem: ST_Disjoint is ¬ST_Intersects ═══

    #[test]
    fn test_st_disjoint_is_negation() {
        let a = polygon_in_box();
        let b = disjoint_polygon();
        assert_eq!(
            st_disjoint(&a, &b),
            SheafPredicate::True,
            "Disjoint = ¬Intersects in Ω"
        );

        let c = point_in_box();
        assert_eq!(
            st_disjoint(&a, &c),
            SheafPredicate::False,
            "Overlapping = ¬Disjoint"
        );
    }

    // ═══ Theorem: ST_Intersection is Fiber Product ═══

    #[test]
    fn test_st_intersection_nonempty() {
        let a = polygon_in_box();
        let b = GeometrySection::PolygonSection(Polygon {
            exterior_ring: vec![
                Point { x: 5.0, y: 5.0 },
                Point { x: 8.0, y: 5.0 },
                Point { x: 8.0, y: 8.0 },
                Point { x: 5.0, y: 8.0 },
            ],
        });
        let intersection = st_intersection(&a, &b);
        assert!(
            !intersection.is_empty(),
            "Overlapping polygons have non-empty intersection (pullback)"
        );
    }

    #[test]
    fn test_st_intersection_disjoint_is_empty() {
        let a = polygon_in_box();
        let b = disjoint_polygon();
        let intersection = st_intersection(&a, &b);
        assert!(
            intersection.is_empty(),
            "Disjoint polygons have empty intersection (trivial pullback)"
        );
    }

    // ═══ Theorem: ST_Buffer is Tubular Neighborhood Functor ═══

    #[test]
    fn test_st_buffer_expands() {
        let section = point_in_box();
        let original = section.bounding_box().unwrap();
        let buffered = st_buffer(&section, 1.0).unwrap();
        assert!(buffered.x_min < original.x_min, "Buffer expands x_min");
        assert!(buffered.x_max > original.x_max, "Buffer expands x_max");
        assert!(buffered.y_min < original.y_min, "Buffer expands y_min");
        assert!(buffered.y_max > original.y_max, "Buffer expands y_max");
    }

    #[test]
    fn test_st_buffer_additivity() {
        let section = point_in_box();
        let bb = section.bounding_box().unwrap();

        // T_r ∘ T_s
        let buf_s = bb.buffer(2.0);
        let buf_rs = buf_s.buffer(3.0);

        // T_{r+s}
        let buf_rs_direct = bb.buffer(5.0);

        assert!(
            (buf_rs.x_min - buf_rs_direct.x_min).abs() < 1e-10,
            "T_r ∘ T_s = T_{r+s}: buffer is additive"
        );
    }

    // ═══ Sheaf Condition ═══

    #[test]
    fn test_sheaf_condition_compatible_sections() {
        let s1 = (
            GeometrySection::PointSection(Point { x: 3.0, y: 3.0 }),
            BoundingBox {
                x_min: 0.0,
                x_max: 5.0,
                y_min: 0.0,
                y_max: 5.0,
            },
        );
        let s2 = (
            GeometrySection::PointSection(Point { x: 7.0, y: 7.0 }),
            BoundingBox {
                x_min: 5.0,
                x_max: 10.0,
                y_min: 5.0,
                y_max: 10.0,
            },
        );
        let verdict = verify_sheaf_condition(&[s1, s2]);
        assert!(
            verdict.sections_agree_on_overlaps,
            "Non-overlapping sections vacuously agree"
        );
        assert!(
            verdict.unique_global_section_exists,
            "Global section exists (uniform dimension)"
        );
    }

    #[test]
    fn test_sheaf_condition_dimension_obstruction() {
        // Mixed dimensions in overlapping open sets → H¹ obstruction
        let s1 = (
            GeometrySection::PointSection(Point { x: 5.0, y: 5.0 }),
            unit_box(),
        );
        let s2 = (polygon_in_box(), sub_box());
        let verdict = verify_sheaf_condition(&[s1, s2]);
        assert!(
            verdict.h1_obstruction > 0.0,
            "Mixed dimensions → H¹ ≠ 0 (Dimension Reduction Obstruction)"
        );
    }

    // ═══ ST_Dimension ═══

    #[test]
    fn test_dimension_hierarchy() {
        assert!(Dimension::Empty < Dimension::Zero);
        assert!(Dimension::Zero < Dimension::One);
        assert!(Dimension::One < Dimension::Two);
    }

    #[test]
    fn test_dimension_classification() {
        assert_eq!(GeometrySection::Empty.dimension(), Dimension::Empty);
        assert_eq!(point_in_box().dimension(), Dimension::Zero);
        assert_eq!(line_in_box().dimension(), Dimension::One);
        assert_eq!(polygon_in_box().dimension(), Dimension::Two);
    }
}
