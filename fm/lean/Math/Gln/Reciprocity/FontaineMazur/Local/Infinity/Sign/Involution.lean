import Mathlib

noncomputable section

open Matrix
open scoped ComplexOrder

namespace FontaineMazurTheory.Local.Infinity.Sign

theorem exists_projection {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (L : Submodule ℂ V) :
    ∃ P : V →ₗ[ℂ] V, ∀ x y, P x = y ↔ y ∈ L ∧ ∀ w ∈ L, inner ℂ w (x - y) = 0 :=
  ⟨L.starProjection, fun x _ => ⟨fun e => e ▸ ⟨L.starProjection_apply_mem x, L.sub_starProjection_mem_orthogonal x⟩,
    fun ⟨m, h⟩ => L.eq_starProjection_of_mem_orthogonal m h⟩⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι] {O : Set (Matrix ι ι ℂ)} {E X Y : Matrix ι ι ℂ}

theorem exists_matrixProjection (L : Submodule ℂ (Matrix ι ι ℂ)) :
    ∃ P : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ, ∀ x y, P x = y ↔ y ∈ L ∧ ∀ w ∈ L, (wᴴ * (x - y)).trace = 0 := by
  obtain ⟨P, h⟩ : ∃ P : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ, ∀ x y, P x = y ↔ y ∈ L ∧ ∀ w ∈ L, ((x - y) * 1 * wᴴ).trace = 0 :=
    @exists_projection _ (toMatrixNormedAddCommGroup 1 PosDef.one) (toMatrixInnerProductSpace 1 PosDef.one.posSemidef)
      (inferInstanceAs (FiniteDimensional ℂ (Matrix ι ι ℂ))) L
  exact ⟨P, fun x y => by simpa only [mul_one, trace_mul_comm (x - y)] using h x y⟩

def Anti (O : Set (Matrix ι ι ℂ)) (X : Matrix ι ι ℂ) : Prop := ∀ a ∈ O, X * a = -(a * X)

theorem Anti.add (h : Anti O X) (k : Anti O Y) : Anti O (X + Y) := fun a m => by rw [add_mul, h a m, k a m, mul_add, neg_add]

theorem Anti.smul (h : Anti O X) (c : ℂ) : Anti O (c • X) := fun a m => by simp [h a m]

theorem Anti.commute (h : Anti O X) {a} (m : a ∈ O) : Commute (X * X) a := by
  change X * X * a = _
  rw [mul_assoc, h a m, mul_neg, ← mul_assoc, h a m, neg_mul, neg_neg, mul_assoc]

theorem Anti.mul_right (h : Anti O X) (k : ∀ a ∈ O, Commute Y a) : Anti O (X * Y) := fun a m => by
  rw [mul_assoc, k a m, ← mul_assoc, h a m, neg_mul, mul_assoc]

theorem Anti.mul_left (h : Anti O X) (k : ∀ a ∈ O, Commute Y a) : Anti O (Y * X) := fun a m => by
  rw [mul_assoc, h a m, mul_neg, (k a m).left_comm]

theorem Anti.exists_sign (h : Anti O X) (hX : IsSelfAdjoint X) :
    ∃ S, Anti O S ∧ IsSelfAdjoint S ∧ X * (S * S) = X ∧ S * (S * S) = S := by
  have cont (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ X) := X.finite_real_spectrum.continuousOn f
  have mul (f g : ℝ → ℝ) : cfc f X * cfc g X = cfc (fun t => f t * g t) X := (cfc_mul f g X (cont f) (cont g)).symm
  have one : cfc (fun t : ℝ => t) X = X := cfc_id' ℝ X
  have comp := cfc_comp' (fun t : ℝ => (√t)⁻¹) (fun t => t * t) X ((X.finite_real_spectrum.image _).continuousOn _)
  rw [← mul, one] at comp
  let s (t : ℝ) := t * (√(t * t))⁻¹
  have key (f : ℝ → ℝ) (zero : f 0 = 0) : cfc f X * (cfc s X * cfc s X) = cfc f X := by
    rw [mul, mul]
    refine cfc_congr fun t _ => ?_
    rcases eq_or_ne t 0 with rfl | ne
    · simp [zero]
    simp only [s]
    rw [mul_mul_mul_comm, ← mul_inv, Real.mul_self_sqrt (mul_self_nonneg t), mul_inv_cancel₀ (mul_ne_zero ne ne), mul_one]
  refine ⟨cfc s X, ?_, cfc_predicate .., by simpa only [one] using key (fun t => t) rfl, key s (zero_mul _)⟩
  rw [← mul, one, comp]
  exact h.mul_right fun a m => (h.commute m).cfc_real _

variable (star_mem : ∀ a ∈ O, aᴴ ∈ O) (mul_mem : ∀ a ∈ O, ∀ b ∈ O, ∀ c ∈ O, a * b * c ∈ O)

include star_mem in
theorem Anti.star (h : Anti O X) : Anti O Xᴴ := fun a m =>
  (neg_eq_iff_eq_neg.2 (by simpa using congrArg conjTranspose (h _ (star_mem a m)))).symm

include star_mem mul_mem

theorem eq_zero_of_forall_anti (hE : Eᴴ = E) (idem : E * E = E) (tr : ∀ a ∈ O, (a * E).trace = 0)
    (none : ∀ X, Anti O X → E * X * E = 0) : E = 0 := by
  choose P hP using exists_matrixProjection (ι := ι)
  have move {L L' : Submodule ℂ (Matrix ι ι ℂ)} (h : ∀ a ∈ O, ∀ x ∈ L, a * x ∈ L') (k : ∀ a ∈ O, ∀ x ∈ L', a * x ∈ L) {a} (m : a ∈ O) x :
      P L' (a * x) = a * P L x :=
    have ⟨mem, orth⟩ := (hP L x _).1 rfl
    (hP ..).2 ⟨h a m _ mem, fun w hw => by simpa [mul_assoc, mul_sub] using orth _ (k _ (star_mem a m) w hw)⟩
  let L := Submodule.span ℂ ((· * E) '' O)
  let L' := ⨅ a ∈ O, L.comap (LinearMap.mulLeft ℂ a)
  have mem x : x ∈ L' ↔ ∀ a ∈ O, a * x ∈ L := by simp [L']
  have down : ∀ a ∈ O, ∀ x ∈ L', a * x ∈ L := fun a m x h => (mem x).1 h a m
  have up : ∀ b ∈ O, ∀ x ∈ L, b * x ∈ L' := fun b hb => show L ≤ L'.comap (LinearMap.mulLeft ℂ b) from
    Submodule.span_le.2 <| Set.image_subset_iff.2 fun c hc => (mem _).2 fun a ha =>
      Submodule.subset_span ⟨_, mul_mem a ha b hb c hc, by simp [mul_assoc]⟩
  obtain ⟨D, anti, fixed⟩ : ∃ D : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ, (∀ a ∈ O, ∀ x, D (a * x) = -(a * D x)) ∧ D E = E := by
    refine ⟨P L' - P L, fun a m x => by simp [move up down m, move down up m, mul_sub], ?_⟩
    rw [LinearMap.sub_apply, (hP L' E E).2 ⟨(mem E).2 fun a m => Submodule.subset_span ⟨a, m, rfl⟩, by simp⟩, sub_eq_self, hP, sub_zero]
    refine ⟨zero_mem _, fun w m => ?_⟩
    induction m using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨a, m, rfl⟩ := h
      rw [conjTranspose_mul, hE, trace_mul_cycle, idem, trace_mul_comm, tr _ (star_mem a m)]
    | zero => simp
    | add _ _ _ _ h k => simp [add_mul, h, k]
    | smul _ _ _ h => simp [h]
  have each (v u : ι → ℂ) : E * D (E * vecMulVec v u) = 0 := ext_iff_mulVec.2 fun w => by
    obtain ⟨X, hX⟩ : ∃ X : Matrix ι ι ℂ, ∀ v, X *ᵥ v = D (vecMulVec v u) *ᵥ w :=
      ⟨LinearMap.toMatrix' ⟨⟨fun v => D (vecMulVec v u) *ᵥ w, by simp [add_vecMulVec, add_mulVec]⟩, by simp [smul_mulVec]⟩,
        fun v => LinearMap.toMatrix'_mulVec ..⟩
    have := none X fun a m => ext_iff_mulVec.2 fun v => by
      simp only [neg_mulVec, ← mulVec_mulVec, hX, ← mul_vecMulVec, anti a m]
    rw [← mulVec_mulVec, mul_vecMulVec, ← hX, mulVec_mulVec, mulVec_mulVec, this, zero_mulVec, zero_mulVec]
  have : E * D (E * ∑ j, single j j 1) = 0 := by simp only [Finset.mul_sum, map_sum, single_eq_single_vecMulVec_single, each, Finset.sum_const_zero]
  rwa [sum_single_one, mul_one, fixed, idem] at this

theorem exists_involution (tr : ∀ a ∈ O, a.trace = 0) : ∃ S, Anti O S ∧ S * S = 1 := by
  obtain ⟨X, ⟨anti, hX⟩, least⟩ := exists_minimalFor_of_wellFoundedLT (fun X => Anti O X ∧ IsSelfAdjoint X)
    (fun X => LinearMap.ker (LinearMap.mulLeft ℂ X)) ⟨0, by simp [Anti]⟩
  obtain ⟨S, h, hS, keeps, cube⟩ := anti.exists_sign hX
  obtain ⟨E, e⟩ : ∃ E, E = 1 - S * S := ⟨_, rfl⟩
  have hE : Eᴴ = E := by simp [e, show Sᴴ = S from hS]
  have idem : E * E = E := by simp [e, sub_mul, mul_sub, mul_assoc, cube]
  have XE : X * E = 0 := by simp [e, mul_sub, keeps]
  have EX : E * X = 0 := by simpa [hE, show Xᴴ = X from hX] using congrArg conjTranspose XE
  have comm a (m : a ∈ O) : Commute E a := e ▸ (Commute.one_left a).sub_left (h.commute m)
  have real Y (k : Anti O Y) : E * (Y + Yᴴ) * E = 0 := by
    have := @least (X + E * (Y + Yᴴ) * E) ⟨anti.add (((k.add (k.star star_mem)).mul_left comm).mul_right comm),
      hX.add ((IsSelfAdjoint.add_star_self Y).conjugate_self hE)⟩ (fun Z (z : (X + E * (Y + Yᴴ) * E) * Z = 0) => by
        have := congrArg (E * ·) z
        rw [add_mul X] at z
        simp only [← mul_assoc, mul_add E X, EX, idem, zero_add, mul_zero] at this
        rwa [this, add_zero] at z) E XE
    rwa [LinearMap.mem_ker, LinearMap.mulLeft_apply, add_mul X, XE, zero_add, mul_assoc _ E E, idem] at this
  refine ⟨S, h, (sub_eq_zero.1 <| e.symm.trans <| eq_zero_of_forall_anti star_mem mul_mem hE idem (fun a m => ?_) fun Y k => ?_).symm⟩
  · have := trace_mul_cycle a S S
    rw [h a m, neg_mul, trace_neg, CharZero.eq_neg_self_iff] at this
    simp [e, mul_sub, tr a m, ← mul_assoc, this]
  have a := real Y k
  have b := real _ (k.smul .I)
  simp only [mul_add, add_mul, conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, Complex.star_def, Complex.conj_I] at a b
  have : (2 * Complex.I) • (E * Y * E) = 0 := by linear_combination (norm := module) Complex.I • a + b
  simpa using this

omit star_mem mul_mem in
theorem exists_factors {R : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] {X : Matrix ι ι R} (h : X * X = X + X) :
    ∃ (n : ℕ) (P : Matrix ι (Fin n) R) (Q : Matrix (Fin n) ι R), X = P * Q ∧ X.trace = n + n := by
  obtain ⟨n, b⟩ := (LinearMap.range X.mulVecLin).basisOfPid (Pi.basisFun R ι)
  obtain ⟨P, Q, rfl, inj, onto⟩ : ∃ (P : Matrix ι (Fin n) R) (Q : Matrix (Fin n) ι R), X = P * Q ∧
      Function.Injective P.mulVec ∧ Function.Surjective Q.mulVec := by
    refine ⟨LinearMap.toMatrix' (Submodule.subtype _ ∘ₗ b.equivFun.symm.toLinearMap),
      LinearMap.toMatrix' (b.equivFun.toLinearMap ∘ₗ X.mulVecLin.rangeRestrict), ext_iff_mulVec.2 fun v => ?_, ?_, ?_⟩
    · rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
      exact (congrArg Subtype.val (b.equivFun.symm_apply_apply (X.mulVecLin.rangeRestrict v))).symm
    · simp only [Function.Injective, LinearMap.toMatrix'_mulVec]; exact Subtype.val_injective.comp b.equivFun.symm.injective
    · simp only [Function.Surjective, LinearMap.toMatrix'_mulVec]; exact b.equivFun.surjective.comp X.mulVecLin.surjective_rangeRestrict
  have : Q * P = 1 + 1 := ext_iff_mulVec.2 <| onto.forall.2 fun v => inj <| by
    simpa [Matrix.mul_assoc, Matrix.add_mul, Matrix.mul_add] using congrArg (· *ᵥ v) h
  exact ⟨n, P, Q, rfl, by rw [trace_mul_comm, this]; simp⟩

end FontaineMazurTheory.Local.Infinity.Sign
