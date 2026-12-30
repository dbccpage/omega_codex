import Gln.GaussianModel.RankTwo.Automorphic.Covers.Curve.InducedRepresentations

noncomputable section

namespace SteinbergRankThree.Full.Input

open Finset Matrix Module ComplexConjugate Automorphic Automorphic.Curve
open scoped Kronecker ComplexOrder

variable {G ι κ : Type} [Group G] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {f φ : G → ℂ} {m n : ℂ} {d N : ℕ}

def Mean (f : G → ℂ) (m : ℂ) : Prop :=
  ∃ (ι : Type) (s : Finset ι) (c : ι → ℂ) (g : ι → G), ∑ i ∈ s, c i = 1 ∧ ∀ x y, ∑ i ∈ s, c i * f (x * g i * y) = m

theorem mean_const (m : ℂ) : Mean (fun _ : G => m) m := ⟨Unit, univ, 1, 1, by simp, by simp⟩

theorem Mean.add : Mean f m → Mean φ n → Mean (f + φ) (m + n) := fun ⟨_, s, c, g, one, e⟩ ⟨_, t, b, k, one', e'⟩ => by
  refine ⟨_, s ×ˢ t, fun i => c i.1 * b i.2, fun i => g i.1 * k i.2, by simp [sum_product, ← Finset.mul_sum, one, one'], fun x y => ?_⟩
  simp only [Pi.add_apply, mul_add, sum_add_distrib]
  congr 1
  · have this j := e x (k j * y)
    simp only [mul_assoc] at this
    simp only [sum_product_right, mul_comm (c _) (b _), mul_assoc, ← Finset.mul_sum, this, ← Finset.sum_mul, one', one_mul]
  · have this i := e' (x * g i) y
    simp only [mul_assoc] at this
    simp only [sum_product, mul_assoc, ← Finset.mul_sum, this, ← Finset.sum_mul, one, one_mul]

theorem Mean.unique (h : Mean f m) : Mean f n → m = n := fun ⟨_, s, c, g, one, e⟩ => by
  obtain ⟨_, _, _, _, -, e⟩ := h.add (φ := -f) (n := -n) ⟨_, s, c, g, one, by simp [e]⟩
  exact add_neg_eq_zero.1 (by simpa using (e 1 1).symm)

theorem Mean.comp (σ : G ≃* G) : Mean f m → Mean (f ∘ σ) m := fun ⟨_, s, c, g, one, e⟩ => ⟨_, s, c, σ.symm ∘ g, one, by simp [e]⟩

def fixed (ρ : G →* Matrix ι ι ℂ) : Submodule ℂ (ι → ℂ) := ⨅ g, LinearMap.eqLocus (ρ g).mulVecLin .id

theorem mem_fixed {ρ : G →* Matrix ι ι ℂ} {v} : v ∈ fixed ρ ↔ ∀ g, ρ g *ᵥ v = v := by simp [fixed]

variable {ρ : G →* Matrix ι ι ℂ} {σ : G →* Matrix κ κ ℂ} (u : ∀ g, ρ g⁻¹ = (ρ g)ᴴ) (w : ∀ g, σ g⁻¹ = (σ g)ᴴ)
include u

theorem mean_trace : Mean (fun g => (ρ g).trace) (finrank ℂ (fixed ρ)) := by
  obtain ⟨A, mem, orth⟩ : ∃ A ∈ affineSpan ℂ (.range ρ), ∀ B ∈ affineSpan ℂ (.range ρ), (A * (B - A)ᴴ).trace = 0 := by
    let _ := toMatrixNormedAddCommGroup (1 : Matrix ι ι ℂ) .one
    let _ := toMatrixInnerProductSpace (1 : Matrix ι ι ℂ) .one
    obtain ⟨B, b, A, a, e⟩ := (affineSpan ℂ (.range ρ)).direction.exists_add_mem_mem_orthogonal (ρ 1)
    have m : A ∈ affineSpan ℂ (.range ρ) := by
      convert AffineSubspace.vadd_mem_of_mem_direction (neg_mem b) (mem_affineSpan ℂ ⟨1, rfl⟩)
      rw [e, vadd_eq_add, neg_add_cancel_left]
    exact ⟨A, m, fun C c => .trans (by rw [mul_one]; rfl) (show (A * 1 * _).trace = 0 from a _ (AffineSubspace.vsub_mem_direction c m))⟩
  obtain ⟨s, c, one, e⟩ := eq_affineCombination_of_mem_affineSpan mem
  rw [affineCombination_eq_linear_combination _ _ _ one] at e
  replace orth g := orth (ρ g * A) <| affineSpan_mono ℂ (Set.range_comp_subset_range (g * ·) ρ) <| by
    convert affineCombination_mem_affineSpan one (ρ ∘ (g * ·))
    simp [affineCombination_eq_linear_combination _ _ _ one, e, Finset.mul_sum]
  have inv g : ρ g * A = A := by
    have a := orth g
    have b := orth g⁻¹
    rw [← sub_eq_zero, ← trace_mul_conjTranspose_self_eq_zero_iff, sub_mul, trace_sub, a, mul_assoc, trace_mul_comm]
    simp only [conjTranspose_sub, conjTranspose_mul, ← u, inv_inv, mul_sub, sub_mul, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one,
      trace_sub] at b ⊢
    linear_combination -b
  have proj : LinearMap.IsProj (fixed ρ) A.toLin' := ⟨fun v => by simp [mem_fixed, inv], fun v m => by
    simp [e, mem_fixed.1 m, ← sum_smul, one]⟩
  refine ⟨G, s, c, id, one, fun x y => ?_⟩
  rw [← proj.trace, trace_toLin'_eq, ← inv (y * x), map_mul, ← trace_mul_cycle]
  simp [e, Finset.mul_sum, Finset.sum_mul]

include w

theorem mean_mul : ∃ V : Submodule ℂ (Matrix ι κ ℂ), (∀ M, M ∈ V ↔ ∀ g, ρ g * M * σ g⁻¹ = M) ∧
    Mean (fun g => (ρ g).trace * conj (σ g).trace) (finrank ℂ V) := by
  let π : G →* Matrix (ι × κ) (ι × κ) ℂ := ⟨⟨fun g => ρ g ⊗ₖ (σ g⁻¹)ᵀ, by simp⟩, fun g h => by simp [mul_kronecker_mul]⟩
  let e := (LinearEquiv.curry ℂ ℂ ι κ).trans (ofLinearEquiv ℂ)
  refine ⟨(fixed π).map e.1, fun M => ?_, ?_⟩
  · have this g : π g *ᵥ e.symm M = e.symm (ρ g * M * σ g⁻¹) :=
      (kronecker_mulVec_vec _ Mᵀ _).trans (by rw [← transpose_mul, ← transpose_mul, ← Matrix.mul_assoc]; rfl)
    simp only [Submodule.mem_map_equiv, mem_fixed, this, e.symm.injective.eq_iff]
  · rw [e.finrank_map_eq]
    convert mean_trace (ρ := π) fun g => by simp [π, conjTranspose_kronecker, u, w]; ext; simp using 2
    simp [π, trace_kronecker, w]

theorem exists_scalar (s : Schur ρ) {M : Matrix ι κ ℂ} (n : M ≠ 0) (h : ∀ g, ρ g * M * σ g⁻¹ = M) : ∃ c : ℂ, c • M * Mᴴ = 1 := by
  replace h g : ρ g * M = M * σ g := by simpa [Matrix.mul_assoc, ← map_mul] using congr($(h g) * σ g)
  obtain ⟨c, e⟩ := s (M * Mᴴ) fun g => by
    rw [commute_iff_eq, ← Matrix.mul_assoc, h, ← inv_inv g, u, Matrix.mul_assoc, ← conjTranspose_mul, h, w g⁻¹, conjTranspose_mul, Matrix.mul_assoc]
  exact ⟨c⁻¹, by rw [Matrix.smul_mul, e, inv_smul_smul₀ fun z => n (self_mul_conjTranspose_eq_zero.1 (by rw [e, z, zero_smul]))]⟩

omit u w
variable [TopologicalSpace G]

theorem exists_mean (h : IsChar d f) : ∃ m e : ℕ, Mean f m ∧ IsChar e fun g => f g - m := by
  refine char_induction (P := fun _ f => ∃ m e : ℕ, Mean f m ∧ IsChar e fun g => f g - m) h
    ⟨0, 0, by simpa using! mean_const 0, by simpa using isChar_const 0⟩
    (fun _ _ ⟨m, _, a, b⟩ ⟨n, _, a', b'⟩ => ⟨m + n, _, mod_cast a.add a', (b.add b').of_eq rfl fun g => by simp; ring⟩) fun {d} ρ c u s => ?_
  by_cases z : fixed ρ = ⊥
  · exact ⟨_, _, mean_trace u, (isChar_trace ρ c fun g => mem_unitaryGroup_iff.2 (by simp [← u, ← map_mul])).of_eq rfl (by simp [eq_sub_iff_add_eq, z])⟩
  obtain ⟨v, m, n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot z
  have fix g : ρ g * replicateCol Unit v = replicateCol Unit v := by rw [← replicateCol_mulVec, mem_fixed.1 m]
  obtain ⟨a, e⟩ := exists_scalar (σ := (1 : G →* Matrix Unit Unit ℂ)) u (by simp) s (M := replicateCol Unit v) (by simpa) (by simpa)
  have one g : ρ g = 1 := by rw [← mul_one (ρ g), ← e, ← Matrix.mul_assoc, Matrix.mul_smul, fix]
  exact ⟨d + 1, 0, by simpa [one] using mean_const _, by simpa [one] using isChar_const 0⟩

theorem exists_rep (h : IsChar d f) : ∃ ρ : G →* Matrix (Fin d) (Fin d) ℂ, (∀ g, ρ g⁻¹ = (ρ g)ᴴ) ∧ ∀ g, (ρ g).trace = f g :=
  h.imp fun ρ ⟨_, u, e⟩ => ⟨fun g => left_inv_eq_right_inv (by simp [← map_mul]) (u g).2, e⟩

theorem reducible (h : IsChar N φ) (k : IsChar d f) (lt : d < N) (n : ¬Mean (φ * f) 0) : ∃ e, IsChar e (φ * star φ - 2) := by
  obtain ⟨ρ, u, e⟩ := exists_rep h
  obtain ⟨σ, w, e'⟩ := exists_rep k.star
  obtain ⟨V, mem, a⟩ := mean_mul u w
  obtain ⟨U, mem', b⟩ := mean_mul u u
  simp only [e, e', Pi.star_apply, starRingEnd_apply, star_star] at a b
  obtain ⟨M, m, z⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := V) (by rintro rfl; exact n (by simpa using! a))
  obtain ⟨r, _, b', c⟩ := exists_mean (h.mul h.star)
  obtain rfl : finrank ℂ U = r := mod_cast b.unique b'
  suffices 2 ≤ finrank ℂ U from ⟨_, (c.add (isChar_const (finrank ℂ U - 2))).of_eq rfl fun g => by simp [this]⟩
  by_contra! le
  have : NeZero N := ⟨by omega⟩
  have one : ℂ ∙ 1 = U := Submodule.eq_of_le_of_finrank_le (by simp [mem', ← map_mul]) (by rw [finrank_span_singleton one_ne_zero]; omega)
  obtain ⟨c, e⟩ := exists_scalar u w (fun A c => (Submodule.mem_span_singleton.1 <| one.ge <| (mem' A).2 fun g => by
    simp [← (c g).eq, mul_assoc, ← map_mul]).imp fun _ => .symm) z ((mem M).1 m)
  exact lt.not_ge (by simpa only [e, rank_one, Fintype.card_fin] using (rank_mul_le_left (c • M) Mᴴ).trans (rank_le_width _))

end SteinbergRankThree.Full.Input
