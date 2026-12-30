import Mathlib
section

open Matrix IsLocalRing
open scoped Classical

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.TraceFormGramBasis

lemma eq_zero_of_trace_mul_eq_zero_of_span_top {K n Γ : Type} [Field K] [Fintype n] [DecidableEq n] {f : Γ → Matrix n n K}
    (h : Submodule.span K (Set.range f) = ⊤) {Z : Matrix n n K} (hZ : ∀ g, (f g * Z).trace = 0) : Z = 0 := by
  have : traceLinearMap n K K ∘ₗ LinearMap.mulRight K Z = 0 := LinearMap.ext_on_range h hZ
  exact ext_iff_trace_mul_left.2 fun x => by simpa using LinearMap.congr_fun this x
lemma ex_gram {K n Γ : Type} [Field K] [Fintype n] [DecidableEq n] {f : Γ → Matrix n n K}
    (h : Submodule.span K (Set.range f) = ⊤) :
    ∃ g : n × n → Γ, (of fun a b => (f (g a) * f (g b)).trace).det ≠ 0 := by
  obtain ⟨s, g, -, h1, h2⟩ := exists_linearIndependent' K f
  have : Finite s := h2.finite
  have := Fintype.ofFinite s
  have c : Fintype.card (n × n) = Fintype.card s := by
    rw [← Module.finrank_eq_card_basis (Module.Basis.mk h2 (h1.trans h).ge)]; simp [Module.finrank_matrix]
  let ε := Fintype.equivOfCardEq c
  refine ⟨g ∘ ε, fun e => ?_⟩
  obtain ⟨x, x0, hx⟩ := exists_mulVec_eq_zero_iff.2 e
  refine x0 (funext (Fintype.linearIndependent_iff.1 (h2.comp ε ε.injective) x (eq_zero_of_trace_mul_eq_zero_of_span_top (h1.trans h) fun a => ?_)))
  obtain ⟨a, rfl⟩ := ε.surjective a
  have := congrFun hx a
  simpa [mulVec, dotProduct, Finset.mul_sum, trace_sum, mul_comm] using this
lemma eq_zero_of_trace_mul_eq_zero_of_gram_isUnit {C n : Type} [CommRing C] [Fintype n] [DecidableEq n] {f : n × n → Matrix n n C}
    (h : IsUnit (of fun a b => (f a * f b).trace).det) {Z : Matrix n n C} (hZ : ∀ g, (f g * Z).trace = 0) :
    Z = 0 := by
  let P : Matrix (n × n) (n × n) C := of fun a p => f a p.1 p.2
  have : (of fun a b => (f a * f b).trace) = P * of fun p b => f b p.2 p.1 := by
    ext a b; simp [P, mul_apply, trace, Fintype.sum_prod_type]
  rw [this, det_mul] at h
  have := mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det P).2 (isUnit_of_mul_isUnit_left h))
    (a₁ := fun p => Z p.2 p.1) (a₂ := 0) (by
      ext a
      simpa [P, mul_apply, trace, Fintype.sum_prod_type, mulVec, dotProduct] using hZ a)
  ext i j; exact congrFun this (j, i)

section
variable {C : Type} [CommRing C] [IsLocalRing C] {Γ : Type} [Group Γ] {n : ℕ}

def lf (ρ : Γ →* GL (Fin n) C) : MonoidAlgebra C Γ →ₐ[C] Matrix (Fin n) (Fin n) C :=
  MonoidAlgebra.lift C (Matrix (Fin n) (Fin n) C) Γ ((Units.coeHom _).comp ρ)

lemma monoidAlgebraLift_single (ρ : Γ →* GL (Fin n) C) (g : Γ) : lf ρ (MonoidAlgebra.single g 1) = (ρ g).val := by
  simp [lf, MonoidAlgebra.lift_single]

lemma trace_monoidAlgebraLift_eq (ρ₁ ρ₂ : Γ →* GL (Fin n) C) (htr : ∀ g, (ρ₁ g).val.trace = (ρ₂ g).val.trace)
    (x : MonoidAlgebra C Γ) : (lf ρ₁ x).trace = (lf ρ₂ x).trace := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, trace_add, trace_add, hx, hy]
  | single g r =>
    have e : MonoidAlgebra.single g r = r • MonoidAlgebra.single g (1 : C) := by simp
    rw [e, map_smul, map_smul, trace_smul, trace_smul, monoidAlgebraLift_single, monoidAlgebraLift_single, htr]

lemma gram (ρ₁ ρ₂ : Γ →* GL (Fin n) C) (htr : ∀ g, (ρ₁ g).val.trace = (ρ₂ g).val.trace)
    (hsp : Submodule.span (ResidueField C) (Set.range fun g => (ρ₂ g).val.map (residue C)) = ⊤) :
    ∃ g : Fin n × Fin n → Γ, IsUnit (of fun a b => ((ρ₁ (g a)).val * (ρ₁ (g b)).val).trace).det ∧
      IsUnit (of fun a b => ((ρ₂ (g a)).val * (ρ₂ (g b)).val).trace).det := by
  obtain ⟨g, hg⟩ := ex_gram hsp
  have e : (of fun a b => ((ρ₁ (g a)).val * (ρ₁ (g b)).val).trace) =
      of fun a b => ((ρ₂ (g a)).val * (ρ₂ (g b)).val).trace := by
    ext a b
    simp only [of_apply, ← Units.val_mul, ← map_mul, htr]
  have u : IsUnit (of fun a b => ((ρ₂ (g a)).val * (ρ₂ (g b)).val).trace).det := by
    rw [← residue_ne_zero_iff_isUnit, RingHom.map_det]
    have hm : (residue C).mapMatrix (of fun a b => ((ρ₂ (g a)).val * (ρ₂ (g b)).val).trace) =
        of fun a b => ((ρ₂ (g a)).val.map (residue C) * (ρ₂ (g b)).val.map (residue C)).trace := by
      ext a b
      simp only [RingHom.mapMatrix_apply, map_apply, of_apply]
      simp [trace, Matrix.mul_apply, map_sum]
    rw [hm]
    exact hg
  exact ⟨g, e ▸ u, u⟩

lemma ker (ρ₁ ρ₂ : Γ →* GL (Fin n) C) (htr : ∀ g, (ρ₁ g).val.trace = (ρ₂ g).val.trace)
    {g : Fin n × Fin n → Γ} (hu : IsUnit (of fun a b => ((ρ₁ (g a)).val * (ρ₁ (g b)).val).trace).det)
    (x : MonoidAlgebra C Γ) (hx : lf ρ₂ x = 0) : lf ρ₁ x = 0 := by
  refine eq_zero_of_trace_mul_eq_zero_of_gram_isUnit (f := fun a => (ρ₁ (g a)).val) hu fun a => ?_
  rw [← monoidAlgebraLift_single, ← map_mul, trace_monoidAlgebraLift_eq ρ₁ ρ₂ htr, map_mul, hx, mul_zero, trace_zero]

lemma surj (ρ : Γ →* GL (Fin n) C) {g : Fin n × Fin n → Γ}
    (hu : IsUnit (of fun a b => ((ρ (g a)).val * (ρ (g b)).val).trace).det) (Q : Matrix (Fin n) (Fin n) C) :
    ∃ x, lf ρ x = Q := by
  set Gm : Matrix (Fin n × Fin n) (Fin n × Fin n) C := of fun a b => ((ρ (g a)).val * (ρ (g b)).val).trace
    with hGm
  have hGH : Gm * Gm⁻¹ = 1 := mul_nonsing_inv _ hu
  let t : Fin n × Fin n → C := fun e => ((ρ (g e)).val * Q).trace
  refine ⟨∑ b, (∑ e, Gm⁻¹ b e * t e) • MonoidAlgebra.single (g b) (1 : C), ?_⟩
  simp only [map_sum, map_smul, monoidAlgebraLift_single]
  refine (sub_eq_zero.1 (eq_zero_of_trace_mul_eq_zero_of_gram_isUnit (f := fun a => (ρ (g a)).val) hu fun a => ?_)).symm
  rw [mul_sub, trace_sub, Finset.mul_sum, trace_sum]
  simp only [mul_smul_comm, trace_smul, smul_eq_mul]
  have e1 : ∀ b, ((ρ (g a)).val * (ρ (g b)).val).trace = Gm a b := fun b => rfl
  simp only [e1]
  have e2 : ∑ b, (∑ e, Gm⁻¹ b e * t e) * Gm a b = ∑ e, (Gm * Gm⁻¹) a e * t e := by
    simp only [mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun e _ => by ring
  rw [e2, hGH]
  simp [one_apply, t]

end
end DeRhamReciprocity.MonodromyResidualImage.TraceFormGramBasis
end
end
section

open Matrix IsLocalRing
open scoped Classical

noncomputable section
namespace DeRhamReciprocity.MonodromyResidualImage.ConjugateOfEqualTraces
open DeRhamReciprocity.MonodromyResidualImage.TraceFormGramBasis

variable {C : Type} [CommRing C] [IsLocalRing C] {Γ : Type} [Group Γ] {n : ℕ}

lemma ss (k0 i k l : Fin n) : (single k0 i (1 : C)) * single k l 1 = if i = k then single k0 l 1 else 0 := by
  split_ifs with h
  · subst h; rw [single_mul_single_same, mul_one]
  · exact single_mul_single_of_ne (c := (1 : C)) k0 i k h 1

theorem conj_of (ρ₁ ρ₂ : Γ →* GL (Fin n) C) (htr : ∀ g, (ρ₁ g).val.trace = (ρ₂ g).val.trace)
    (hsp : Submodule.span (ResidueField C) (Set.range fun g => (ρ₂ g).val.map (residue C)) = ⊤) :
    ∃ X : GL (Fin n) C, ∀ g, ρ₁ g = X * ρ₂ g * X⁻¹ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, fun g => by ext i; exact i.elim0⟩
  obtain ⟨g, hu1, hu2⟩ := gram ρ₁ ρ₂ htr hsp
  choose u hu using fun ij : Fin n × Fin n => surj ρ₂ hu2 (single ij.1 ij.2 1)
  let P : Fin n → Fin n → Matrix (Fin n) (Fin n) C := fun i j => lf ρ₁ (u (i, j))
  have K := ker ρ₁ ρ₂ htr hu1
  have rel : ∀ i j k l, P i j * P k l = if j = k then P i l else 0 := by
    intro i j k l
    by_cases h : j = k
    · subst h
      have := K (u (i, j) * u (j, l) - u (i, l)) (by
        rw [map_sub, map_mul, hu, hu, hu, single_mul_single_same, mul_one, sub_self])
      rw [map_sub, map_mul, sub_eq_zero] at this
      rw [if_pos rfl]; exact this
    · have := K (u (i, j) * u (k, l)) (by rw [map_mul, hu, hu]; exact single_mul_single_of_ne (c := (1 : C)) i j k h 1)
      rw [map_mul] at this
      rw [if_neg h]; exact this
  have ex : ∀ x, (ρ₁ x).val = ∑ k, ∑ l, (ρ₂ x).val k l • P k l := by
    intro x
    have := K (MonoidAlgebra.single x 1 - ∑ k, ∑ l, (ρ₂ x).val k l • u (k, l)) (by
      rw [map_sub, monoidAlgebraLift_single, sub_eq_zero]
      simp only [map_sum, map_smul, hu, smul_single, smul_eq_mul, mul_one]
      exact matrix_eq_sum_single _)
    rw [map_sub, monoidAlgebraLift_single, sub_eq_zero] at this
    rw [this]
    simp only [map_sum, map_smul, P]
  let o : Fin n := ⟨0, hn⟩
  have tr0 : (P o o).trace = 1 := by
    show (lf ρ₁ (u (o, o))).trace = 1
    rw [trace_monoidAlgebraLift_eq ρ₁ ρ₂ htr, hu, trace_single_eq_same]
  obtain ⟨k0, -, hk0⟩ := exists_of_isUnit_sum (s := Finset.univ) (f := fun i => P o o i i) (by
    rw [show (∑ i, P o o i i) = (P o o).trace from rfl, tr0]; exact isUnit_one)
  let X := ∑ i, P i o * single k0 i 1
  let X' := ∑ j, single j k0 1 * P o j
  have hXX : X' * X = P o o k0 k0 • (1 : Matrix (Fin n) (Fin n) C) := by
    simp only [X, X', Finset.sum_mul_sum]
    have e : ∀ j i, single j k0 (1 : C) * P o j * (P i o * single k0 i 1) =
        if j = i then single j i (P o o k0 k0) else 0 := by
      intro j i
      rw [show single j k0 (1 : C) * P o j * (P i o * single k0 i 1) =
        single j k0 1 * (P o j * P i o) * single k0 i 1 by simp only [mul_assoc], rel]
      split_ifs with h
      · rw [single_mul_mul_single, one_mul, mul_one]
      · simp
    simp only [e, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ext a b
    simp only [Matrix.sum_apply, single_apply, Matrix.smul_apply, one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    by_cases h : a = b
    · subst h; simp
    · rw [if_neg h]; exact Finset.sum_eq_zero fun x _ => if_neg fun hx => h (hx.1.symm.trans hx.2)
  have hdet : IsUnit X.det := by
    have := congrArg det hXX
    rw [det_mul, det_smul, det_one, mul_one, Fintype.card_fin] at this
    exact isUnit_of_mul_isUnit_right (this ▸ hk0.pow n)
  have int : ∀ k l, P k l * X = X * single k l 1 := by
    intro k l
    simp only [X, Finset.mul_sum, Finset.sum_mul, ← mul_assoc, rel]
    simp only [mul_assoc, ss, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  have intg : ∀ x, (ρ₁ x).val * X = X * (ρ₂ x).val := by
    intro x
    rw [ex x, Finset.sum_mul]
    simp only [Finset.sum_mul, smul_mul_assoc, int, ← mul_smul_comm, ← Finset.mul_sum]
    congr 1
    conv_rhs => rw [matrix_eq_sum_single (ρ₂ x).val]
    simp only [smul_single, smul_eq_mul, mul_one]
  refine ⟨nonsingInvUnit X hdet, fun x => Units.ext ?_⟩
  show (ρ₁ x).val = X * (ρ₂ x).val * X⁻¹
  rw [← intg, mul_assoc, mul_nonsing_inv _ hdet, mul_one]
end DeRhamReciprocity.MonodromyResidualImage.ConjugateOfEqualTraces
end
end
