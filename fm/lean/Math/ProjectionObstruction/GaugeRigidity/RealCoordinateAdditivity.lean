import Imported.CoordinateWiseAdditivity.Gs003CoordinateL1
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Algebra.Group.Subgroup.Defs

/-!
# Coordinate-wise additivity on real fibers

The incidence relation gives an automorphism group acting on edges. The fiber
transport preserves the coordinate ℓ¹ gauge and the global weighted tally
is invariant on transported single-edge probes. The resulting weights
descend to edge orbits.

AuthorityEffect: None.
-/

noncomputable section

namespace ProjectionObstruction.RealCoordinateAdditivity

open PaperGS003

theorem basis_eq_of_permutation_invariance {k : ℕ} (ν : (Fin k → ℝ) → ℝ)
    (invariant : ∀ (perm : Equiv.Perm (Fin k)) x, ν (x ∘ perm) = ν x)
    (i j : Fin k) : ν (realBasis i) = ν (realBasis j) := by
  have heq : realBasis i ∘ Equiv.swap i j = realBasis j := by
    funext a
    have h : Equiv.swap i j a = i ↔ a = j := by
      constructor
      · intro eq
        have := congrArg (Equiv.swap i j) eq
        simpa using this
      · rintro rfl
        simp
    simp [realBasis, h]
  rw [← heq, invariant]

/-- Apply Theorem 1 with coordinate symmetry stated using actual permutations. -/
def axiomsOfPermutations {k : ℕ} (ν : (Fin k → ℝ) → ℝ)
    (nonneg : ∀ x, 0 ≤ ν x) (zero : ν (fun _ => 0) = 0)
    (disjoint : ∀ x y, (∀ i, x i = 0 ∨ y i = 0) →
      ν (fun i => x i + y i) = ν x + ν y)
    (hom : ∀ (i : Fin k) (r : ℝ),
      ν (fun j => if j = i then r else 0) = |r| * ν (realBasis i))
    (invariant : ∀ (perm : Equiv.Perm (Fin k)) x, ν (x ∘ perm) = ν x) :
    CoordRealL1Axioms k where
  ν := ν
  nonneg := nonneg
  map_zero := zero
  disjoint_add := disjoint
  coord_hom := hom
  basis_equal := basis_eq_of_permutation_invariance ν invariant

/-- Derive the edge weights of H1 from the coordinate hypotheses of Theorem 1. -/
theorem edge_sum_is_weighted {E : Type*} [Fintype E] {k : ℕ}
    (A : E → CoordRealL1Axioms k) (i : Fin k) (x : E → Fin k → ℝ) :
    (∑ e : E, (A e).ν (x e)) =
      edgeWeightedL1Total (fun e => (A e).ν (realBasis i)) x := by
  apply Finset.sum_congr rfl
  intro e _
  rw [coord_real_l1_weighted_sum (A e)]
  simp_rw [(A e).basis_equal _ i, mul_comm _ ((A e).ν (realBasis i))]
  rw [← Finset.mul_sum]
  rfl

variable {G E : Type*} [Group G] [MulAction G E] [Fintype E]

theorem weight_invariant [DecidableEq E] {k : ℕ}
    (w : E → ℝ) (probe : Fin k → ℝ) (hne : edgeL1 probe ≠ 0)
    (transport : G → E → (Fin k → ℝ) → (Fin k → ℝ))
    (hiso : ∀ (g : G) (e : E), edgeL1 (transport g e probe) = edgeL1 probe)
    (hInv : ∀ (g : G) (e : E),
      edgeWeightedL1Total w (singleEdgeCochain e probe) =
        edgeWeightedL1Total w (singleEdgeCochain (g • e) (transport g e probe)))
    (g : G) (e : E) : w (g • e) = w e :=
  (orbit_weight_eq_of_isometric_single_edge_invariance w e (g • e)
    probe (transport g e probe) (hiso g e) hne (hInv g e)).symm

/-- The relation records precisely the supplied action's edge orbits. -/
abbrev EdgeOrbit (G : Type*) (E : Type*) [Group G] [MulAction G E] :=
  Quot (fun e e' : E => ∃ g : G, g • e = e')

def orbitOf (G : Type*) [Group G] [MulAction G E] (e : E) : EdgeOrbit G E :=
  Quot.mk _ e

def orbitWeight (w : E → ℝ) (h : ∀ (g : G) e, w (g • e) = w e) :
    EdgeOrbit G E → ℝ :=
  Quot.lift w (by rintro e _ ⟨g, rfl⟩; exact (h g e).symm)

theorem total_factors_through_orbits {k : ℕ} (w : E → ℝ)
    (h : ∀ (g : G) e, w (g • e) = w e) (x : E → Fin k → ℝ) :
    edgeWeightedL1Total w x = orbitWeightedL1Total (orbitOf G) (orbitWeight w h) x :=
  orbit_weighted_l1_aggregation w (orbitOf G) (orbitWeight w h) x (fun _ => rfl)

theorem transitive_action_forces_uniform_total {k : ℕ} (w : E → ℝ)
    (h : ∀ (g : G) e, w (g • e) = w e) (base : E)
    (transitive : ∀ e, ∃ g : G, g • base = e) (x : E → Fin k → ℝ) :
    edgeWeightedL1Total w x = w base * ∑ e : E, edgeL1 (x e) :=
  edge_uniform_l1_collapse w (w base) x (fun e => by
    obtain ⟨g, rfl⟩ := transitive e
    exact h g base)

/-- Theorem 2 in the finite real gauge, with a supplied graph edge action,
locality of the global tally, and invariance on transported single-edge probes. -/
theorem local_tally_factors_through_orbits [DecidableEq E] {k : ℕ}
    (A : E → CoordRealL1Axioms k) (i : Fin k)
    (globalGauge : (E → Fin k → ℝ) → ℝ)
    (locality : ∀ x, globalGauge x = ∑ e : E, (A e).ν (x e))
    (probe : Fin k → ℝ) (hne : edgeL1 probe ≠ 0)
    (transport : G → E → (Fin k → ℝ) → (Fin k → ℝ))
    (hiso : ∀ (g : G) (e : E), edgeL1 (transport g e probe) = edgeL1 probe)
    (hInv : ∀ (g : G) (e : E), globalGauge (singleEdgeCochain e probe) =
      globalGauge (singleEdgeCochain (g • e) (transport g e probe))) :
    ∃ w : EdgeOrbit G E → ℝ,
      ∀ x, globalGauge x = orbitWeightedL1Total (orbitOf G) w x := by
  let weight (e : E) := (A e).ν (realBasis i)
  have hsum x : globalGauge x = edgeWeightedL1Total weight x :=
    (locality x).trans (edge_sum_is_weighted A i x)
  have hweights (g : G) (e : E) : weight (g • e) = weight e :=
    weight_invariant weight probe hne transport hiso (fun g e => by
      rw [← hsum, ← hsum]
      exact hInv g e) g e
  exact ⟨orbitWeight weight hweights, fun x =>
    (hsum x).trans (total_factors_through_orbits weight hweights x)⟩

theorem fixed_profile_weighted_total_factors
    (w : E → ℝ) {k : ℕ} (x y : E → Fin k → ℝ)
    (h : ∀ e, edgeL1 (x e) = edgeL1 (y e)) :
    edgeWeightedL1Total w x = edgeWeightedL1Total w y := by
  unfold edgeWeightedL1Total
  simp_rw [h]

section Graph

variable {V : Type*}

/-- Automorphisms act on both vertices and edges and preserve undirected incidence.
The separate edge permutation also accommodates parallel edges. -/
def graphAutomorphisms (incident : E → V → Prop) :
    Subgroup (Equiv.Perm V × Equiv.Perm E) where
  carrier := {a | ∀ e v, incident (a.2 e) (a.1 v) ↔ incident e v}
  one_mem' := fun _ _ => Iff.rfl
  mul_mem' := by
    intro a b ha hb e v
    exact (ha (b.2 e) (b.1 v)).trans (hb e v)
  inv_mem' := by
    intro a ha e v
    have backwards := (ha (a.2.symm e) (a.1.symm v)).symm
    simpa only [Set.mem_ofPred_eq, Prod.fst_inv, Prod.snd_inv, Equiv.Perm.inv_def,
      Equiv.apply_symm_apply] using backwards

instance graphEdgeAction (incident : E → V → Prop) :
    MulAction (graphAutomorphisms incident) E where
  smul a e := a.val.2 e
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

omit [Fintype E] in
theorem incidence_invariant (incident : E → V → Prop)
    (a : graphAutomorphisms incident) (e : E) (v : V) :
    incident (a • e) (a.val.1 v) ↔ incident e v :=
  a.property e v

theorem graph_local_tally_factors_through_orbits [DecidableEq E] {k : ℕ}
    (incident : E → V → Prop) (A : E → CoordRealL1Axioms k) (i : Fin k)
    (globalGauge : (E → Fin k → ℝ) → ℝ)
    (locality : ∀ x, globalGauge x = ∑ e : E, (A e).ν (x e))
    (probe : Fin k → ℝ) (hne : edgeL1 probe ≠ 0)
    (transport : graphAutomorphisms incident → E → (Fin k → ℝ) → (Fin k → ℝ))
    (hiso : ∀ a e, edgeL1 (transport a e probe) = edgeL1 probe)
    (hInv : ∀ a e, globalGauge (singleEdgeCochain e probe) =
      globalGauge (singleEdgeCochain (a • e) (transport a e probe))) :
    ∃ w : EdgeOrbit (graphAutomorphisms incident) E → ℝ,
      ∀ x, globalGauge x = orbitWeightedL1Total (orbitOf (graphAutomorphisms incident)) w x :=
  local_tally_factors_through_orbits A i globalGauge locality probe hne transport hiso hInv

end Graph

end ProjectionObstruction.RealCoordinateAdditivity
