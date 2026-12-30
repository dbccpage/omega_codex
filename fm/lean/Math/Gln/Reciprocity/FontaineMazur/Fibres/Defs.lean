import Gln.Reciprocity.FontaineMazur.Ground.Pairing.Barycentre
import Gln.Reciprocity.FontaineMazur.Ground.Lattice.Depth

noncomputable section

open Finset Real
open scoped BigOperators

namespace FontaineMazurTheory.Fibres

variable {Λ : DepthSpace} {K : Type} [Fintype K] [Group K] {P : PrimeDepths Λ} {bad : Finset ℕ}
  {law : ℕ → K → ℝ} (V : PlaceDepths P bad law) {W : Bundle Λ}

variable (W K) in
abbrev Marking := ℝ → K → RealFiltration W.Sub

open Classical in
def marked (z : Marking K W) (x : ℝ) : Finset ℕ :=
  if h : {p : ℕ | p.Prime ∧ z (x - log p) ≠ 0}.Finite then h.toFinset else ∅

def eta (b : ℝ) (z : Marking K W) (x : ℝ) (κ : K) : RealFiltration W.Sub :=
  (b * exp x)⁻¹.toNNReal • barycentre (marked z x ×ˢ (univ : Finset K))
    (fun v => (b * exp x / v.1) • V v.1 v.2) fun v => z (x - log v.1) (v.2⁻¹ * κ)

theorem eta_eq {b : ℝ} (hb : 0 ≤ b) {z : Marking K W} {x : ℝ} {s : Finset ℕ}
    (hs : ∀ p : ℕ, p.Prime → z (x - log p) ≠ 0 → p ∈ s) (prime : ∀ p ∈ s, p.Prime) (κ : K) :
    eta V b z x κ = (b * exp x)⁻¹.toNNReal • barycentre (s ×ˢ (univ : Finset K))
      (fun v => (b * exp x / v.1) • V v.1 v.2) fun v => z (x - log v.1) (v.2⁻¹ * κ) := by
  have fin : {p : ℕ | p.Prime ∧ z (x - log p) ≠ 0}.Finite :=
    s.finite_toSet.subset fun p hp => hs p hp.1 hp.2
  rw [eta, marked, dif_pos fin]
  congr 1
  refine barycentre_subset (fun v _ => smul_nonneg (by positivity) (V.nonneg _ _)) _
    (product_subset_product_left fun p hp => ?_) fun v hv not => ?_
  · exact hs p (fin.mem_toFinset.1 hp).1 (fin.mem_toFinset.1 hp).2
  · have : z (x - log v.1) = 0 := by simpa [prime _ (mem_product.1 hv).1] using not
    rw [this]; rfl

omit [Fintype K] [Group K] in
theorem of_mem_marked {z : Marking K W} {x : ℝ} {p : ℕ} (h : p ∈ marked z x) :
    p.Prime ∧ z (x - log p) ≠ 0 := by
  unfold marked at h
  split_ifs at h with fin
  · exact fin.mem_toFinset.1 h
  · simp at h

def mismatch (p : ℕ) (δ : ℝ) (h : RealFiltration W.Sub) (y : K → RealFiltration W.Sub) : ℝ :=
  ∑ g, (defect (δ • V p g) h (y g) + defect (δ • V p g) (y g) h)

structure HasSize (b M : ℝ) (z : Marking K W) : Prop where
  eq_zero : ∀ u ∉ Set.Icc (-log M) 0, z u = 0
  isBounded : ∀ u κ, (z u κ).IsBounded M
  htLE : ∀ u κ, HtLE (z u κ) (b * M)
  jumps : ∃ J : Finset ℝ, (#J : ℝ) ≤ M ∧ ∀ u v, u ≤ v → (∀ t ∈ J, t ∉ Set.Icc u v) → z u = z v

variable (W) in
structure HasFibres (C : ℕ) (γ : ℝ) : Prop where
  far : ∀ {b M : ℝ} {z : Marking K W}, 0 < b → γ ≤ M → HasSize b M z → ∀ {x : ℝ}, M ^ C ≤ exp x →
    ∀ {p : ℕ}, p.Prime → p ∉ bad → ∀ {j : ℕ}, 1 ≤ j →
    ∀ {δ : ℝ}, 0 ≤ δ → δ * (C * (γ + log M)) ≤ b * exp x →
      𝔼 κ, mismatch V p δ (eta V b z x κ) (fun g => eta V b z (x + j * log p) (g ^ j * κ)) ≤
        δ * log p / M
  near : ∀ {b M : ℝ} {z : Marking K W}, 0 < b → γ ≤ M → HasSize b M z →
    (∀ u κ, (z u κ).mean = (z u 1).mean) → ∀ x : ℝ,
    ∃ (κ : K) (h : RealFiltration W.Sub) (exceptions : Finset ℕ), HtLE h (b * M ^ C * (1 + exp x)) ∧
      ∑ p ∈ exceptions, log p ≤ M ^ C * (1 + exp (-x)) ∧
      ∀ {p : ℕ}, p.Prime → p ∉ bad → p ∉ exceptions → ∀ {j : ℕ}, 1 ≤ j →
      ∀ {δ : ℝ}, 0 ≤ δ → δ * (C * (γ + log M)) ≤ b * exp x →
        mismatch V p δ h (fun g => eta V b z (x + j * log p) (g ^ j * κ)) ≤ δ * log p / M

end FontaineMazurTheory.Fibres
