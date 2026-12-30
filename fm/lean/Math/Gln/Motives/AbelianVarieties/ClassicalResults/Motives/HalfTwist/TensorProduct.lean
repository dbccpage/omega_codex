import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.HalfTwist.DirectSum
import Gln.Results.Clauses.AbelianVarieties.Representations.Eigenspaces

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.HalfTwist₂
open Matrix NumberField Module SumWithHalfTwist
open MainClauses.AbelianCuspForms (part)
open MainClauses.AbelianCuspForms.TraceFormEigenspaces

namespace SumWithHalfTwist

lemma finrank_eq_of_inverse {k m n : Type} [Field k] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (T : Matrix n m k)
    (S : Matrix m n k) (U : Submodule k (m → k)) (V : Submodule k (n → k)) (hT : ∀ x ∈ U, T *ᵥ x ∈ V) (hS : ∀ x ∈ V, S *ᵥ x ∈ U)
    (l : ∀ x ∈ U, S *ᵥ T *ᵥ x = x) (r : ∀ x ∈ V, T *ᵥ S *ᵥ x = x) : finrank k V = finrank k U :=
  LinearEquiv.finrank_eq (LinearEquiv.ofLinear (S.mulVecLin.restrict hS) (T.mulVecLin.restrict hT)
    (LinearMap.ext fun x => Subtype.ext (l x.1 x.2)) (LinearMap.ext fun x => Subtype.ext (r x.1 x.2)))

lemma complexify {m n : Type} [Fintype m] [Fintype n] {x : Matrix n m ℚ} {j₀ : Matrix m m ℝ} {j : Matrix n n ℝ}
    (h : rat ℝ x * j₀ = j * rat ℝ x) : rat ℂ x * j₀.map ((↑) : ℝ → ℂ) = j.map ((↑) : ℝ → ℂ) * rat ℂ x := by
  ext a b
  have := congrArg ((↑) : ℝ → ℂ) (congrFun (congrFun h a) b)
  simpa [Matrix.mul_apply] using this

lemma mem_eigenspace {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] {x : Matrix n m ℂ} {j₀ : Matrix m m ℂ}
    {j : Matrix n n ℂ} (h : x * j₀ = j * x) {c : ℂ} {v : m → ℂ} (hv : v ∈ End.eigenspace (toLin' j₀) c) :
    x *ᵥ v ∈ End.eigenspace (toLin' j) c := by
  rw [End.mem_eigenspace_iff, toLin'_apply] at hv ⊢
  rw [mulVec_mulVec, ← h, ← mulVec_mulVec, hv, mulVec_smul]

variable {E F A : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F] [Fintype A] [DecidableEq A]
  (β : Basis A E F) {M N : ℕ} (y : E →ₐ[ℚ] SquareMatrix₁₄ M ℚ) {I : A → Matrix (Fin N) (Fin M) ℚ} {P : A → Matrix (Fin M) (Fin N) ℚ}

lemma exists_induced (h : IsSum I P) :
    ∃ z : F →ₐ[ℚ] SquareMatrix₁₄ N ℚ, ∀ f a, P a * z f = ∑ b, y (Algebra.leftMulMatrix β f a b) * P b := by
  let z : F → SquareMatrix₁₄ N ℚ := fun f => ∑ a, I a * ∑ b, y (Algebra.leftMulMatrix β f a b) * P b
  have hz (f a) : P a * z f = ∑ b, y (Algebra.leftMulMatrix β f a b) * P b := h.left _ a
  refine ⟨RingHom.toRatAlgHom
    { toFun := z
      map_one' := h.ext_left fun a => ?_
      map_mul' := fun f g => h.ext_left fun a => ?_
      map_zero' := h.ext_left fun a => ?_
      map_add' := fun f g => h.ext_left fun a => ?_ }, hz⟩
  · rw [hz, map_one, Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      simp [Matrix.one_apply_ne hb.symm]
    · simp
  · rw [← Matrix.mul_assoc, hz, hz, map_mul]
    simp only [Matrix.sum_mul, Matrix.mul_assoc, hz, Matrix.mul_sum, Matrix.mul_apply (M := Algebra.leftMulMatrix β f), map_sum, map_mul]
    exact Finset.sum_comm
  · simp [hz]
  · simp only [hz, Matrix.mul_add, map_add, Matrix.add_apply, Matrix.add_mul, Finset.sum_add_distrib]

lemma parts (h : IsSum I P) (z : F →ₐ[ℚ] SquareMatrix₁₄ N ℚ) (ι : Matrix (Fin N) (Fin M) ℚ)
    (hz : ∀ f a, P a * z f = ∑ b, y (Algebra.leftMulMatrix β f a b) * P b) (hι : ∀ a, P a * ι = y (β.repr 1 a))
    {k : Type} [Field k] [CharZero k] [IsAlgClosed k] (l : F →+* k) :
    (∀ x, (proj (finBasis ℚ F) z l * rat k ι) *ᵥ x ∈ part z l) ∧
    (∀ x ∈ part z l, (∑ b, l (β b) • rat k (P b)) *ᵥ x ∈ part y (l.comp (algebraMap E F))) ∧
    (∀ x ∈ part y (l.comp (algebraMap E F)), (∑ b, l (β b) • rat k (P b)) *ᵥ (proj (finBasis ℚ F) z l * rat k ι) *ᵥ x = x) ∧
    ∀ x ∈ part z l, (proj (finBasis ℚ F) z l * rat k ι) *ᵥ (∑ b, l (β b) • rat k (P b)) *ᵥ x = x := by
  have h1 (f a) : P a * (z f * ι) = y (β.repr f a) := by
    have := congrFun (Algebra.leftMulMatrix_mulVec_repr β f 1) a
    rw [mul_one] at this
    rw [← Matrix.mul_assoc, hz, ← this]
    simp only [Matrix.sum_mul, Matrix.mul_assoc, hι, mulVec, dotProduct, map_sum, map_mul]
  have h2 (b) : z (β b) * ι = I b := h.ext_left fun a => by
    rw [h1, h.pi, β.repr_self, Finsupp.single_apply]
    by_cases e : a = b
    · simp [e]
    · simp [e, Ne.symm e]
  have h3 (e a) : P a * z (algebraMap E F e) = y e * P a := by
    rw [hz, AlgHom.commutes, Finset.sum_eq_single a]
    · simp [Matrix.algebraMap_matrix_apply]
    · intro b _ hb
      simp [Matrix.algebraMap_matrix_apply, hb.symm]
    · simp
  have k1 (f a) : rat k (P a) * (Z k z f * rat k ι) = Z k y (β.repr f a) := by
    have := congrArg (rat k) (h1 f a)
    rwa [rat_mul, rat_mul] at this
  have k2 (b) : Z k z (β b) * rat k ι = rat k (I b) := by
    have := congrArg (rat k) (h2 b)
    rwa [rat_mul] at this
  have k3 (e a) : Z k y e * rat k (P a) = rat k (P a) * Z k z (algebraMap E F e) := by
    have := congrArg (rat k) (h3 e a)
    rw [rat_mul, rat_mul] at this
    exact this.symm
  have k4 (f) : proj (finBasis ℚ F) z l * Z k z f = l f • proj (finBasis ℚ F) z l := by
    rw [← Z_mul_proj]
    simp only [proj, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, ← map_mul, mul_comm f]
  refine ⟨fun x => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [mem_part_iff (finBasis ℚ F), mulVec_mulVec, ← Matrix.mul_assoc, proj_mul, ite_eq_left rfl]
  · rw [mem_part] at hx ⊢
    intro e
    rw [mulVec_mulVec, RingHom.comp_apply, ← mulVec_smul, ← hx, mulVec_mulVec]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, k3]
  · rw [mem_part] at hx
    have e (f) : (∑ b, l (β b) • rat k (P b)) *ᵥ (Z k z f * rat k ι) *ᵥ x = l f • x := by
      rw [mulVec_mulVec]
      simp only [Matrix.sum_mul, Matrix.smul_mul, k1, Matrix.sum_mulVec, Matrix.smul_mulVec, hx, smul_smul, ← Finset.sum_smul,
        RingHom.comp_apply, ← map_mul, ← map_sum, mul_comm (β _), ← Algebra.smul_def, β.sum_repr]
    generalize (∑ b, l (β b) • rat k (P b)) = S at e
    simp only [proj, Matrix.sum_mul, Matrix.smul_mul, Matrix.sum_mulVec, Matrix.smul_mulVec, mulVec_sum, mulVec_smul, e, smul_smul,
      ← Finset.sum_smul, orth, ite_true, one_smul]
  · rw [mem_part_iff (finBasis ℚ F)] at hx
    have e : proj (finBasis ℚ F) z l * rat k ι * ∑ b, l (β b) • rat k (P b) = proj (finBasis ℚ F) z l := by
      conv_rhs => rw [← Matrix.mul_one (proj (finBasis ℚ F) z l), ← (h.map k).ip]
      simp only [Matrix.mul_sum, ← k2, ← Matrix.mul_assoc, k4, Matrix.mul_smul, Matrix.smul_mul]
    rw [mulVec_mulVec, e, hx]

end SumWithHalfTwist

theorem stInduce : StInduce := by
  intro E F _ _ _ _ i M y ψ₀ j₀ H
  letI := i.toAlgebra
  haveI : IsScalarTower ℚ E F := .of_algebraMap_eq' (Subsingleton.elim _ _)
  haveI : Module.Finite E F := .of_restrictScalars_finite ℚ E F
  let β := finBasis E F
  obtain ⟨I, P, h⟩ := exists_isSum (R := ℚ) (finProdFinEquiv (m := finrank E F) (n := M))
  obtain ⟨z, hz⟩ := exists_induced β y h
  obtain ⟨ι, hι⟩ : ∃ ι : Matrix (Fin (finrank E F * M)) (Fin M) ℚ, ∀ a, P a * ι = y (β.repr 1 a) := ⟨_, h.left _⟩
  have hr := h.map ℝ
  have hp := hr.pol fun _ => H.pol
  simp only [← rat_transpose, ← rat_mul, ← rat_sum] at hp
  have pj := hr.mul_diag fun _ => j₀
  generalize ∑ b, rat ℝ (I b) * j₀ * rat ℝ (P b) = j at hp pj
  have cz (f) : rat ℝ (z f) * j = j * rat ℝ (z f) := hr.ext_left fun a => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, pj, Matrix.mul_assoc j₀, ← rat_mul, hz, rat_sum, Matrix.sum_mul, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [rat_mul, Matrix.mul_assoc, pj, ← Matrix.mul_assoc, ← Matrix.mul_assoc, (H.comm _).eq]
  have cι : rat ℝ ι * j₀ = j * rat ℝ ι := hr.ext_left fun a => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, pj, Matrix.mul_assoc j₀, ← rat_mul, hι, (H.comm _).eq]
  refine ⟨_, z, _, j, ι, ⟨hp, fun f => (cz f).symm⟩, cι, ?_, fun φ => ?_, fun k _ _ _ l => ?_⟩
  · rw [← finrank_mul_finrank ℚ E F]; ring
  · obtain ⟨a, b, c, d⟩ := parts β y h z ι hz hι φ
    refine finrank_eq_of_inverse _ _ _ _ (fun x hx => ⟨a x, mem_eigenspace ?_ hx.2⟩) (fun x hx => ⟨b x hx.1, mem_eigenspace ?_ hx.2⟩)
      (fun x hx => c x hx.1) fun x hx => d x hx.1
    · have e (f) : Z ℂ z f * j.map ((↑) : ℝ → ℂ) = j.map ((↑) : ℝ → ℂ) * Z ℂ z f := complexify (cz f)
      rw [Matrix.mul_assoc, complexify cι, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      simp only [proj, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, e]
    · simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, fun a => complexify (pj a)]
  · obtain ⟨a, b, c, d⟩ := parts β y h z ι hz hι l
    exact ⟨_, Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩),
      Set.InvOn.bijOn ⟨c, d⟩ (fun x _ => a x) b⟩

end AbelianMotives.ClassicalResults₂.HalfTwist₂
