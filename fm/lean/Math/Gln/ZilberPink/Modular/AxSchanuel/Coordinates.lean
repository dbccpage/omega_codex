import Mathlib
import Gln.ZilberPink.Modular.AxSchanuel.Statement

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModular.S.DerivationCoordinates₂

open ZilberPinkModular.S

noncomputable section

theorem D_ofNat {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (D : Derivation R A A)
    (n : ℕ) [n.AtLeastTwo] : D (no_index (OfNat.ofNat n : A)) = 0 := by
  rw [← Nat.cast_ofNat (R := A) (n := n)]
  exact D.map_natCast _

theorem da {C K : Type} [Field C] [Field K] [CharZero K] [Algebra C K] (d : Derivation C K K)
    (l : K) (h0 : l ≠ 0) (h1 : l ≠ 1) :
    d (IsogenyEstimate.a l) = -(2 * l - 1) / (2 * l ^ 2 * (l - 1) ^ 2) * d l := by
  have h1' : l - 1 ≠ 0 := sub_ne_zero.2 h1
  simp only [IsogenyEstimate.a, Derivation.leibniz_div, Derivation.map_one_eq_zero, Derivation.leibniz,
    map_sub, D_ofNat, smul_eq_mul]
  field_simp
  ring

theorem dhalf {C K : Type} [Field C] [Field K] [Algebra C K] (d : Derivation C K K) :
    d (1 / 2 : K) = 0 := by
  rw [Derivation.leibniz_div, Derivation.map_one_eq_zero, D_ofNat]
  simp

theorem S2a_holds : ZilberPinkModular.S.S2a := by
  intro C F _ _ _ _ D t P Q R e hQR hP hQ hR he
  have hd := congrArg D he
  simp only [map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow, D_ofNat, map_zero,
    smul_eq_mul, nsmul_eq_mul, hQ, hR] at hd
  have hne : e ^ 2 - Q ≠ 0 := by
    intro h0
    apply hQR
    linear_combination (-(Q ^ 2 + Q * e ^ 2 + e ^ 4)) * h0 - (R + e ^ 3) * (he - 3 * e * h0) / 2
  have key : (e ^ 2 - Q) * (D e - D t * (2 * P * e + 2 * e ^ 2 - 4 * Q)) = 0 := by
    linear_combination hd / 3 - D t * (2 * P + 2 * e) * he
  rcases mul_eq_zero.1 key with h | h
  · exact absurd h hne
  · exact sub_eq_zero.1 h

theorem S3a_holds : ZilberPinkModular.S.S3a := by
  intro C K _ _ _ _ t l s r δ hs ht hss hr
  ext j
  fin_cases j <;> simp only [omega, ht, hss, hr, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Pi.zero_apply] <;> field_simp <;> ring

theorem S3c_holds : ZilberPinkModular.S.S3c := by
  intro K _ _ t s r hs
  simp [SchwarzianVectorFieldMatrix, Matrix.det_fin_three]
  field_simp
  ring

theorem S3d_holds : ZilberPinkModular.S.S3d := by
  intro K _ _ t s r hs
  ext j
  fin_cases j <;> simp [schwarzianMulVec, SchwarzianVectorFieldMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    field_simp <;> ring

theorem S3f_holds : ZilberPinkModular.S.S3f := by
  intro C K _ _ _ _ t l s r f δ δ'
  ext j
  fin_cases j <;> simp [omega] <;> ring

theorem functionalCompRestrictedDerivation_apply {C F : Type} [Field C] [Field F] [Algebra C F] (D : Derivation C F F)
    (L : IntermediateField C F) (lam : F →ₗ[L] L) (f : L) : FunctionalCompRestrictedDerivation D L lam f = lam (D (f : F)) :=
  rfl

theorem S2d_holds : ZilberPinkModular.S.S2d := by
  intro C F _ _ _ D hker L ⟨f, hfL, hf⟩
  constructor
  · obtain ⟨lam, hlam⟩ : ∃ lam : Module.Dual L F, lam (D f) ≠ 0 := by
      by_contra h
      push_neg at h
      exact hf ((Module.forall_dual_apply_eq_zero_iff L (D f)).1 h)
    refine ⟨lam, fun h0 => hlam ?_⟩
    have h1 := congrArg (fun d : Derivation C L L => d ⟨f, hfL⟩) h0
    simpa [functionalCompRestrictedDerivation_apply] using h1
  · intro g hg
    have hDg : D (g : F) = 0 := by
      apply (Module.forall_dual_apply_eq_zero_iff L (D (g : F))).1
      intro lam
      have h1 := hg lam
      rwa [functionalCompRestrictedDerivation_apply] at h1
    obtain ⟨c, hc⟩ := hker g hDg
    exact ⟨c, Subtype.ext hc⟩

theorem adMat_eq {R : Type} [CommRing R] (p : Fin 3 → R) :
    adMat p = !![-p 1, p 0, 0; -2 * p 2, 0, 2 * p 0; 0, -p 2, p 1] := by
  ext j m
  fin_cases j <;> fin_cases m <;> simp [adMat, br, Pi.single_apply]

theorem S3b_holds : ZilberPinkModular.S.S3b := by
  intro C K _ _ _ _ t l s r δ δ' hs hl0 hl1
  have hl1' : l - 1 ≠ 0 := sub_ne_zero.2 hl1
  have ha := da δ l hl0 hl1
  have ha' := da δ' l hl0 hl1
  ext j
  fin_cases j <;> simp [omega, br, Derivation.commutator_apply] <;>
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_div,
      Derivation.leibniz_inv, Derivation.leibniz_pow, Derivation.map_one_eq_zero, D_ofNat, dhalf,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, ha, ha'] <;>
    simp only [IsogenyEstimate.a] <;> field_simp <;> ring

theorem S3e_holds : ZilberPinkModular.S.S3e := by
  intro C K _ _ _ _ t l s r δ hs hl0 hl1
  have hl1' : l - 1 ≠ 0 := sub_ne_zero.2 hl1
  rw [adMat_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [SchwarzianVectorFieldMatrix, IsogenyEstimate.M.BracketMatrixAtPoint, IsogenyEstimate.M.BracketMatrix, omega, Matrix.mul_apply, Fin.sum_univ_three] <;>
    (try simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_div,
      Derivation.leibniz_inv, Derivation.leibniz_pow, Derivation.map_one_eq_zero, D_ofNat, dhalf,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one]) <;>
    (try simp only [IsogenyEstimate.a]) <;> (try field_simp) <;> ring

theorem S2b_holds : ZilberPinkModular.S.S2b := by
  intro C F _ _ _ _ D t P Q R e0 e1 e2 hQR hP hQ hR h0 h1 h2 h01 h02 h12
  have hDe0 := S2a_holds C F D t P Q R e0 hQR hP hQ hR h0
  have hDe1 := S2a_holds C F D t P Q R e1 hQR hP hQ hR h1
  have hDe2 := S2a_holds C F D t P Q R e2 hQR hP hQ hR h2
  have u0 : e1 - e0 ≠ 0 := sub_ne_zero.2 (Ne.symm h01)
  have v0 : e2 - e0 ≠ 0 := sub_ne_zero.2 (Ne.symm h02)
  have w0 : e2 - e1 ≠ 0 := sub_ne_zero.2 (Ne.symm h12)
  have overlap_one_tmul_smul : e0 ^ 2 + e0 * e1 + e1 ^ 2 = 3 * Q := by
    have h3 : (e0 - e1) * (e0 ^ 2 + e0 * e1 + e1 ^ 2 - 3 * Q) = 0 := by
      linear_combination h0 - h1
    have h4 := (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 h01)
    linear_combination h4
  have hs02 : e0 ^ 2 + e0 * e2 + e2 ^ 2 = 3 * Q := by
    have h3 : (e0 - e2) * (e0 ^ 2 + e0 * e2 + e2 ^ 2 - 3 * Q) = 0 := by
      linear_combination h0 - h2
    have h4 := (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 h02)
    linear_combination h4
  have hsum : e2 = -e0 - e1 := by
    have h3 : (e1 - e2) * (e0 + e1 + e2) = 0 := by linear_combination overlap_one_tmul_smul - hs02
    have h4 := (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 h12)
    linear_combination h4
  have hQe : Q = (e0 ^ 2 + e0 * e1 + e1 ^ 2) / 3 := by linear_combination -overlap_one_tmul_smul / 3
  have hRe : R = (3 * Q * e0 - e0 ^ 3) / 2 := by linear_combination h0 / 2
  have hl : lOf e0 e1 e2 = (e2 - e0) / (e1 - e0) := by unfold lOf sOf; ring
  have hl1 : lOf e0 e1 e2 - 1 = (e2 - e1) / (e1 - e0) := by
    rw [hl]; field_simp; ring
  have ha : IsogenyEstimate.a (lOf e0 e1 e2) = (e1 - e0) ^ 2 / (2 * (e2 - e0) * (e2 - e1)) := by
    unfold IsogenyEstimate.a; rw [hl1, hl]; field_simp
  have hr : rOf P e0 e1 e2 = P / (e1 - e0) - (2 * ((e2 - e0) / (e1 - e0)) - 1) / 3 := by
    unfold rOf sOf; rw [hl]; ring
  have hs : sOf e0 e1 = 1 / (e1 - e0) := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs]; exact one_div_ne_zero u0
  · rw [hl]; exact div_ne_zero v0 u0
  · intro h
    have h3 := hl1
    rw [h, sub_self] at h3
    exact div_ne_zero w0 u0 h3.symm
  · rw [ha, hl, hs]
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_div,
      Derivation.leibniz_inv, Derivation.leibniz_pow, Derivation.map_one_eq_zero, D_ofNat, dhalf,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, hDe0, hDe1, hDe2, hP]
    field_simp
    subst hsum
    subst hRe
    subst hQe
    ring
  · rw [ha, hr, hl, hs]
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_div,
      Derivation.leibniz_inv, Derivation.leibniz_pow, Derivation.map_one_eq_zero, D_ofNat, dhalf,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, hDe0, hDe1, hDe2, hP]
    field_simp
    subst hsum
    subst hRe
    subst hQe
    ring
  · rw [ha, hr, hl]
    simp only [map_add, map_sub, map_neg, Derivation.leibniz, Derivation.leibniz_div,
      Derivation.leibniz_inv, Derivation.leibniz_pow, Derivation.map_one_eq_zero, D_ofNat, dhalf,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, hDe0, hDe1, hDe2, hP]
    field_simp
    subst hsum
    subst hRe
    subst hQe
    ring
  · have hd : Q ^ 3 - R ^ 2 ≠ 0 := sub_ne_zero.2 hQR
    unfold jl
    rw [hl1, hl]
    field_simp
    subst hsum
    subst hRe
    subst hQe
    ring

theorem rk_le_of_alg {C E : Type} [Field C] [Field E] [Algebra C E] (A B : Set E)
    (h : ∀ a ∈ A, IsAlgebraic (Algebra.adjoin C B) a) : rk C A ≤ rk C B := by
  unfold rk
  calc (AlgebraicIndependent.matroid C E).eRk A
      ≤ (AlgebraicIndependent.matroid C E).eRk ((AlgebraicIndependent.matroid C E).closure B) := by
        apply Matroid.eRk_mono
        intro a ha
        rw [AlgebraicIndependent.matroid_closure_eq]
        exact h a ha
    _ = (AlgebraicIndependent.matroid C E).eRk B := Matroid.eRk_closure_eq _ _

theorem isAlgebraic_of_jLambda_mem {C E : Type} [Field C] [Field E] [CharZero E] [Algebra C E] {l : E}
    (hl0 : l ≠ 0) (hl1 : l ≠ 1) (S : Subalgebra C E) (hx : jl l ∈ S) : IsAlgebraic S l := by
  have hl1' : l - 1 ≠ 0 := sub_ne_zero.2 hl1
  let xS : S := ⟨jl l, hx⟩
  refine ⟨256 * (Polynomial.X ^ 2 - Polynomial.X + 1) ^ 3 -
    Polynomial.C xS * Polynomial.X ^ 2 * (Polynomial.X - 1) ^ 2, ?_, ?_⟩
  · intro h
    have h1 := congrArg (Polynomial.eval 0) h
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_zero,
      Polynomial.eval_ofNat] at h1
    have h2 := congrArg (fun z : S => (z : E)) h1
    norm_num at h2
  · simp only [map_sub, map_mul, map_pow, map_add, Polynomial.aeval_X, Polynomial.aeval_C,
      map_one, map_ofNat]
    show 256 * (l ^ 2 - l + 1) ^ 3 - jl l * l ^ 2 * (l - 1) ^ 2 = 0
    unfold jl
    field_simp
    ring

theorem encard_range_le_card {ι F : Type} [Fintype ι] (s : ι → F) :
    (Set.range s).encard ≤ (Fintype.card ι : ℕ∞) := by
  rw [← Set.image_univ]
  refine (Set.encard_image_le _ _).trans ?_
  rw [Set.encard_univ, ENat.card_eq_coe_fintype_card]

theorem S2c_holds : ZilberPinkModular.S.S2c := by
  intro C F _ _ _ _ ι _ t l s r x hl0 hl1 hx
  have hlx : rk C (Set.range l) ≤ rk C (Set.range x) := by
    apply rk_le_of_alg
    rintro _ ⟨i, rfl⟩
    exact isAlgebraic_of_jLambda_mem (hl0 i) (hl1 i) _ (by rw [← hx i]; exact Algebra.subset_adjoin ⟨i, rfl⟩)
  have hs : rk C (Set.range s) ≤ Fintype.card ι :=
    (Matroid.eRk_le_encard _ _).trans (encard_range_le_card s)
  have hr : rk C (Set.range r) ≤ Fintype.card ι :=
    (Matroid.eRk_le_encard _ _).trans (encard_range_le_card r)
  unfold rk at *
  set M := AlgebraicIndependent.matroid C F
  calc M.eRk (Set.range t ∪ Set.range l ∪ Set.range s ∪ Set.range r)
      ≤ M.eRk (Set.range t ∪ Set.range l ∪ Set.range s) + M.eRk (Set.range r) :=
        Matroid.eRk_union_le_eRk_add_eRk _ _ _
    _ ≤ M.eRk (Set.range t ∪ Set.range l) + M.eRk (Set.range s) + M.eRk (Set.range r) := by
        gcongr; exact Matroid.eRk_union_le_eRk_add_eRk _ _ _
    _ ≤ M.eRk (Set.range t) + M.eRk (Set.range l) + M.eRk (Set.range s) + M.eRk (Set.range r) := by
        gcongr; exact Matroid.eRk_union_le_eRk_add_eRk _ _ _
    _ ≤ M.eRk (Set.range t) + M.eRk (Set.range x) + Fintype.card ι + Fintype.card ι := by
        gcongr
    _ = M.eRk (Set.range t) + M.eRk (Set.range x) + 2 * (Fintype.card ι : ℕ∞) := by ring

theorem cubic_roots {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (Q R : Ω)
    (hQR : Q ^ 3 ≠ R ^ 2) :
    ∃ e0 e1 : Ω, e0 ^ 3 - 3 * Q * e0 + 2 * R = 0 ∧ e1 ^ 3 - 3 * Q * e1 + 2 * R = 0 ∧
      (-e0 - e1) ^ 3 - 3 * Q * (-e0 - e1) + 2 * R = 0 ∧ e0 ≠ e1 ∧ e0 ≠ -e0 - e1 ∧
      e1 ≠ -e0 - e1 := by
  have hd3 : (Polynomial.X ^ 3 - Polynomial.C (3 * Q) * Polynomial.X + Polynomial.C (2 * R) :
      Polynomial Ω).degree = 3 := by compute_degree!
  obtain ⟨e0, he0⟩ := IsAlgClosed.exists_root
    (Polynomial.X ^ 3 - Polynomial.C (3 * Q) * Polynomial.X + Polynomial.C (2 * R))
    (by rw [hd3]; exact ne_of_beq_false rfl)
  have h0 : e0 ^ 3 - 3 * Q * e0 + 2 * R = 0 := by
    have h := he0
    simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at h
    linear_combination h
  have hd2 : (Polynomial.X ^ 2 + Polynomial.C e0 * Polynomial.X + Polynomial.C (e0 ^ 2 - 3 * Q) :
      Polynomial Ω).degree = 2 := by compute_degree!
  obtain ⟨e1, he1⟩ := IsAlgClosed.exists_root
    (Polynomial.X ^ 2 + Polynomial.C e0 * Polynomial.X + Polynomial.C (e0 ^ 2 - 3 * Q))
    (by rw [hd2]; exact ne_of_beq_false rfl)
  have hq : e1 ^ 2 + e0 * e1 + (e0 ^ 2 - 3 * Q) = 0 := by
    have h := he1
    simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at h
    linear_combination h
  have key : Q ^ 3 - R ^ 2 = (e0 - e1) ^ 2 * (e0 + 2 * e1) ^ 2 * (2 * e0 + e1) ^ 2 / 108 := by
    have hQ : Q = (e0 ^ 2 + e0 * e1 + e1 ^ 2) / 3 := by linear_combination -hq / 3
    have hR : R = (3 * Q * e0 - e0 ^ 3) / 2 := by linear_combination h0 / 2
    rw [hR, hQ]
    ring
  refine ⟨e0, e1, h0, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (e1 - e0) * hq + h0
  · linear_combination (-e0 - e1 - e0) * hq + h0
  · intro h
    apply hQR
    rw [h] at key
    linear_combination key
  · intro h
    have h' : e1 = -2 * e0 := by linear_combination h
    subst h'
    apply hQR
    linear_combination key
  · intro h
    have h' : e0 = -2 * e1 := by linear_combination h
    subst h'
    apply hQR
    linear_combination key

theorem alg_mem_range {C E : Type} [Field C] [IsAlgClosed C] [Field E] [Algebra C E] (x : E)
    (h : IsAlgebraic C x) : ∃ c : C, algebraMap C E c = x :=
  RingHom.mem_range.1 (minpoly.mem_range_of_degree_eq_one C x
    (IsAlgClosed.degree_eq_one_of_irreducible C (minpoly.irreducible h.isIntegral)))

theorem rk_map (h1e : ZilberPinkModular.S.R1e) {C A B : Type} [Field C] [Field A] [Field B] [Algebra C A]
    [Algebra C B] (φ : A →ₐ[C] B) (S : Set A) : rk C (φ '' S) = rk C S := by
  have h := h1e C A B A id (fun a => φ a) (fun p => by
    have e : φ (MvPolynomial.aeval id p) = MvPolynomial.aeval (fun i => φ (id i)) p := by
      rw [← MvPolynomial.comp_aeval]; rfl
    rw [show MvPolynomial.aeval (fun a => φ a) p = MvPolynomial.aeval (fun i => φ (id i)) p from rfl,
      ← e, map_eq_zero_iff φ φ.toRingHom.injective]) S
  simpa [Set.image_id] using h.symm

theorem alg_of_mem_adjoin {C E : Type} [Field C] [Field E] [Algebra C E] (G : Set E) (y : E)
    (hy : y ∈ IntermediateField.adjoin C G) : IsAlgebraic (Algebra.adjoin C G) y := by
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hy
  by_cases h0 : s = 0
  · rw [h0, div_zero]; exact isAlgebraic_zero
  · let sS : Algebra.adjoin C G := ⟨s, hs⟩
    let rS : Algebra.adjoin C G := ⟨r, hr⟩
    refine ⟨Polynomial.C sS * Polynomial.X - Polynomial.C rS, ?_, ?_⟩
    · intro h
      have hc : (Polynomial.C sS * Polynomial.X - Polynomial.C rS).coeff 1 = sS := by simp
      rw [h, Polynomial.coeff_zero] at hc
      have h2 := congrArg (fun z : Algebra.adjoin C G => (z : E)) hc
      exact h0 (by simpa [sS] using h2.symm)
    · simp only [map_sub, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
      show s * (r / s) - r = 0
      field_simp
      ring

theorem lam_mul {C E : Type} [Field C] [Field E] [Algebra C E] (K : IntermediateField C E)
    (lam : E →ₗ[K] K) (k : K) (y : E) : lam ((k : E) * y) = k * lam y := by
  rw [← smul_eq_mul k (lam y), ← map_smul]
  rfl

theorem intermediateField_coe_a {C E : Type} [Field C] [Field E] [CharZero E] [Algebra C E]
    (K : IntermediateField C E) [CharZero K] (x : K) : ((IsogenyEstimate.a x : K) : E) = IsogenyEstimate.a (x : E) := by
  show K.val (IsogenyEstimate.a x) = IsogenyEstimate.a (K.val x)
  simp only [IsogenyEstimate.a, map_div₀, map_mul, map_sub, map_one, map_ofNat]

theorem jLambda_mem_intermediateField {C E : Type} [Field C] [Field E] [Algebra C E] (K : IntermediateField C E)
    (y : E) (hy : y ∈ K) : jl y ∈ K := by
  have h256 : (256 : E) ∈ K := by
    have h := IntermediateField.natCast_mem K 256
    simpa using h
  unfold jl
  exact div_mem (mul_mem h256 (pow_mem (add_mem (sub_mem (pow_mem hy 2) hy) (one_mem _)) 3))
    (mul_mem (pow_mem hy 2) (pow_mem (sub_mem hy (one_mem _)) 2))

theorem fg_top_adjoin {C E : Type} [Field C] [Field E] [Algebra C E] (G : Set E)
    (hG : G.Finite) : (⊤ : IntermediateField C (IntermediateField.adjoin C G)).FG := by
  have hT : IntermediateField.adjoin C
      ((IntermediateField.adjoin C G).val ⁻¹' G) = ⊤ := by
    apply le_antisymm le_top
    intro y _
    have h1 : (y : E) ∈ (IntermediateField.adjoin C
        ((IntermediateField.adjoin C G).val ⁻¹' G)).map (IntermediateField.adjoin C G).val := by
      rw [IntermediateField.adjoin_map]
      have h2 : (IntermediateField.adjoin C G).val '' ((IntermediateField.adjoin C G).val ⁻¹' G)
          = G := Set.image_preimage_eq_of_subset (by
            intro g hg; exact ⟨⟨g, IntermediateField.subset_adjoin C G hg⟩, rfl⟩)
      rw [h2]
      exact y.2
    obtain ⟨z, hz, hzy⟩ := h1
    have h3 : z = y := Subtype.ext hzy
    rw [← h3]
    exact hz
  rw [← hT]
  exact IntermediateField.fg_adjoin_of_finite (hG.preimage (fun a _ b _ h => Subtype.ext h))

theorem S2e_of (h1d : ZilberPinkModular.S.S1d) (h1e : ZilberPinkModular.S.R1e) : ZilberPinkModular.S.S2e := by
  intro C F _ _ _ _ _ D hker ι _ _ t P Q R hDt hQR hram
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap C F).injective
  have hroots : ∀ i, ∃ e0 e1 : AlgebraicClosure F,
      e0 ^ 3 - 3 * algebraMap F (AlgebraicClosure F) (Q i) * e0 +
        2 * algebraMap F (AlgebraicClosure F) (R i) = 0 ∧
      e1 ^ 3 - 3 * algebraMap F (AlgebraicClosure F) (Q i) * e1 +
        2 * algebraMap F (AlgebraicClosure F) (R i) = 0 ∧
      (-e0 - e1) ^ 3 - 3 * algebraMap F (AlgebraicClosure F) (Q i) * (-e0 - e1) +
        2 * algebraMap F (AlgebraicClosure F) (R i) = 0 ∧
      e0 ≠ e1 ∧ e0 ≠ -e0 - e1 ∧ e1 ≠ -e0 - e1 := fun i =>
    cubic_roots _ _ (fun h => hQR i ((algebraMap F (AlgebraicClosure F)).injective
      (by simpa only [map_pow] using h)))
  choose e0 e1 he using hroots
  let E : IntermediateField F (AlgebraicClosure F) :=
    IntermediateField.adjoin F (Set.range e0 ∪ Set.range e1)
  haveI : FiniteDimensional F E :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap C E).injective
  obtain ⟨D', hD'ext, hD'ker⟩ := h1d C F E D hker
  let φ : F →ₐ[C] E := IsScalarTower.toAlgHom C F E
  have hφ : ∀ f : F, φ f = algebraMap F E f := fun f => rfl
  let tE : ι → E := fun i => algebraMap F E (t i)
  let PE : ι → E := fun i => algebraMap F E (P i)
  let QE : ι → E := fun i => algebraMap F E (Q i)
  let RE : ι → E := fun i => algebraMap F E (R i)
  let f0 : ι → E := fun i => ⟨e0 i, IntermediateField.subset_adjoin F _ (Or.inl ⟨i, rfl⟩)⟩
  let f1 : ι → E := fun i => ⟨e1 i, IntermediateField.subset_adjoin F _ (Or.inr ⟨i, rfl⟩)⟩
  let f2 : ι → E := fun i => -f0 i - f1 i
  have hA : ∀ f : F, algebraMap E (AlgebraicClosure F) (algebraMap F E f) =
      algebraMap F (AlgebraicClosure F) f := fun f => (IsScalarTower.algebraMap_apply F E _ f).symm
  have hf0 : ∀ i, algebraMap E (AlgebraicClosure F) (f0 i) = e0 i := fun i => rfl
  have hf1 : ∀ i, algebraMap E (AlgebraicClosure F) (f1 i) = e1 i := fun i => rfl
  have hc0 : ∀ i, f0 i ^ 3 - 3 * QE i * f0 i + 2 * RE i = 0 := fun i => by
    apply (algebraMap E (AlgebraicClosure F)).injective
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero, QE, RE, hA, hf0]
    exact (he i).1
  have hc1 : ∀ i, f1 i ^ 3 - 3 * QE i * f1 i + 2 * RE i = 0 := fun i => by
    apply (algebraMap E (AlgebraicClosure F)).injective
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero, QE, RE, hA, hf1]
    exact (he i).2.1
  have hc2 : ∀ i, f2 i ^ 3 - 3 * QE i * f2 i + 2 * RE i = 0 := fun i => by
    apply (algebraMap E (AlgebraicClosure F)).injective
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero, map_neg, QE, RE, hA,
      hf0, hf1, f2]
    exact (he i).2.2.1
  have hd01 : ∀ i, f0 i ≠ f1 i := fun i h => (he i).2.2.2.1 (by
    have h2 := congrArg (algebraMap E (AlgebraicClosure F)) h
    rwa [hf0, hf1] at h2)
  have hd02 : ∀ i, f0 i ≠ f2 i := fun i h => (he i).2.2.2.2.1 (by
    have h2 := congrArg (algebraMap E (AlgebraicClosure F)) h
    simp only [f2, map_sub, map_neg, hf0, hf1] at h2
    exact h2)
  have hd12 : ∀ i, f1 i ≠ f2 i := fun i h => (he i).2.2.2.2.2 (by
    have h2 := congrArg (algebraMap E (AlgebraicClosure F)) h
    simp only [f2, map_sub, map_neg, hf0, hf1] at h2
    exact h2)
  have hQRE : ∀ i, QE i ^ 3 ≠ RE i ^ 2 := fun i h =>
    hQR i ((algebraMap F E).injective (by simpa only [map_pow] using h))
  have hramE : ∀ i, D' (PE i) = D' (tE i) * (PE i ^ 2 - QE i) ∧
      D' (QE i) = D' (tE i) * (4 * (PE i * QE i - RE i)) ∧
      D' (RE i) = D' (tE i) * (6 * (PE i * RE i - QE i ^ 2)) := by
    intro i
    simp only [PE, QE, RE, tE, hD'ext, (hram i).1, (hram i).2.1, (hram i).2.2, map_mul, map_sub,
      map_pow, map_ofNat]
    exact ⟨trivial, trivial, trivial⟩
  have hDtE : ∀ i, D' (tE i) ≠ 0 := fun i h => hDt i ((algebraMap F E).injective (by
    rw [map_zero, ← hD'ext]; exact h))
  let s : ι → E := fun i => sOf (f0 i) (f1 i)
  let l : ι → E := fun i => lOf (f0 i) (f1 i) (f2 i)
  let r : ι → E := fun i => rOf (PE i) (f0 i) (f1 i) (f2 i)
  have hb := fun i => S2b_holds C E D' (tE i) (PE i) (QE i) (RE i) (f0 i) (f1 i) (f2 i) (hQRE i)
    (hramE i).1 (hramE i).2.1 (hramE i).2.2 (hc0 i) (hc1 i) (hc2 i) (hd01 i) (hd02 i) (hd12 i)

  let G : Set E := Set.range tE ∪ Set.range l ∪ Set.range s ∪ Set.range r
  let K : IntermediateField C E := IntermediateField.adjoin C G
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap C K).injective
  have memt : ∀ i, tE i ∈ K := fun i =>
    IntermediateField.subset_adjoin C G (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)))
  have meml : ∀ i, l i ∈ K := fun i =>
    IntermediateField.subset_adjoin C G (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))
  have mems : ∀ i, s i ∈ K := fun i =>
    IntermediateField.subset_adjoin C G (Or.inl (Or.inr ⟨i, rfl⟩))
  have memr : ∀ i, r i ∈ K := fun i => IntermediateField.subset_adjoin C G (Or.inr ⟨i, rfl⟩)
  let tK : ι → K := fun i => ⟨tE i, memt i⟩
  let lK : ι → K := fun i => ⟨l i, meml i⟩
  let sK : ι → K := fun i => ⟨s i, mems i⟩
  let rK : ι → K := fun i => ⟨r i, memr i⟩
  obtain ⟨i0⟩ := ‹Nonempty ι›
  have h2d := S2d_holds C E D' hD'ker K ⟨tE i0, memt i0, hDtE i0⟩
  have notalg : ∀ y : E, D' y ≠ 0 → ¬ IsAlgebraic C y := fun y hy halg => by
    obtain ⟨c, rfl⟩ := alg_mem_range y halg
    exact hy (D'.map_algebraMap c)
  have hDl : ∀ i, D' (l i) ≠ 0 := fun i h => hDtE i (by rw [(hb i).2.2.2.1, h, mul_zero])
  have hcoeK : ∀ i, ((IsogenyEstimate.a (lK i) : K) : E) = IsogenyEstimate.a (l i) := fun i => intermediateField_coe_a K (lK i)
  have hxE : ∀ i, φ (jInvariantOfEisenstein Q R i) = jl (l i) := fun i => by
    rw [hφ]
    simp only [jInvariantOfEisenstein, map_div₀, map_mul, map_sub, map_pow, map_ofNat]
    exact (hb i).2.2.2.2.2.2
  refine ⟨K, inferInstance, inferInstance, inferInstance, tK, lK, sK, rK,
    Set.range (fun lam : E →ₗ[K] K => FunctionalCompRestrictedDerivation D' K lam), ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i h
      exact (hb i).1 (congrArg Subtype.val h)
    · intro i h
      exact (hb i).2.1 (congrArg Subtype.val h)
    · intro i h
      exact (hb i).2.2.1 (congrArg Subtype.val h)
    · intro i halg
      exact notalg (tE i) (hDtE i) (halg.algHom K.val)
    · intro i halg
      exact notalg (l i) (hDl i) (halg.algHom K.val)
    · exact fg_top_adjoin G ((((Set.finite_range tE).union (Set.finite_range l)).union
        (Set.finite_range s)).union (Set.finite_range r))
    · rintro _ ⟨lam, rfl⟩ i
      refine ⟨?_, ?_, ?_⟩
      · have e1 : D' (tE i) = ((IsogenyEstimate.a (lK i) * sK i : K) : E) * D' (l i) := by
          push_cast [hcoeK]
          exact (hb i).2.2.2.1
        calc FunctionalCompRestrictedDerivation D' K lam (tK i) = lam (D' (tE i)) := rfl
          _ = lam (((IsogenyEstimate.a (lK i) * sK i : K) : E) * D' (l i)) := by rw [e1]
          _ = IsogenyEstimate.a (lK i) * sK i * FunctionalCompRestrictedDerivation D' K lam (lK i) := lam_mul K lam _ _
      · have e1 : D' (s i) = ((-2 * IsogenyEstimate.a (lK i) * rK i * sK i : K) : E) * D' (l i) := by
          push_cast [hcoeK]
          exact (hb i).2.2.2.2.1
        calc FunctionalCompRestrictedDerivation D' K lam (sK i) = lam (D' (s i)) := rfl
          _ = lam (((-2 * IsogenyEstimate.a (lK i) * rK i * sK i : K) : E) * D' (l i)) := by rw [e1]
          _ = -2 * IsogenyEstimate.a (lK i) * rK i * sK i * FunctionalCompRestrictedDerivation D' K lam (lK i) := lam_mul K lam _ _
      · have e1 : D' (r i) = ((-(1 / 2 + IsogenyEstimate.a (lK i) * rK i ^ 2) : K) : E) * D' (l i) := by
          push_cast [hcoeK]
          exact (hb i).2.2.2.2.2.1
        calc FunctionalCompRestrictedDerivation D' K lam (rK i) = lam (D' (r i)) := rfl
          _ = lam (((-(1 / 2 + IsogenyEstimate.a (lK i) * rK i ^ 2) : K) : E) * D' (l i)) := by rw [e1]
          _ = -(1 / 2 + IsogenyEstimate.a (lK i) * rK i ^ 2) * FunctionalCompRestrictedDerivation D' K lam (lK i) := lam_mul K lam _ _
    · obtain ⟨lam, hlam⟩ := h2d.1
      exact ⟨_, ⟨lam, rfl⟩, hlam⟩
    · intro f hf
      exact h2d.2 f (fun lam => hf _ ⟨lam, rfl⟩)
  · have hS2c := S2c_holds C E ι tE l s r (fun i => φ (jInvariantOfEisenstein Q R i)) (fun i => (hb i).2.1)
      (fun i => (hb i).2.2.1) hxE
    have h1 : rk C (Set.univ : Set K) = rk C (K : Set E) := by
      rw [← rk_map h1e K.val Set.univ, Set.image_univ]
      congr 1
      ext y
      simp
    have h2 : rk C (K : Set E) ≤ rk C G :=
      rk_le_of_alg _ _ (fun y hy => alg_of_mem_adjoin G y hy)
    have h3 : Set.range tE = φ '' Set.range t := by rw [← Set.range_comp]; rfl
    have h4 : Set.range (fun i => φ (jInvariantOfEisenstein Q R i)) = φ '' Set.range (jInvariantOfEisenstein Q R) := by
      rw [← Set.range_comp]; rfl
    rw [h1]
    calc rk C (K : Set E) ≤ rk C G := h2
      _ ≤ rk C (Set.range tE) + rk C (Set.range (fun i => φ (jInvariantOfEisenstein Q R i))) +
          2 * (Fintype.card ι : ℕ∞) := hS2c
      _ = _ := by rw [h3, h4, rk_map h1e, rk_map h1e]
  · intro i k
    calc rk C ({tK i, tK k} : Set K) = rk C (K.val '' {tK i, tK k}) := (rk_map h1e K.val _).symm
      _ = rk C (φ '' {t i, t k}) := by rw [Set.image_pair, Set.image_pair]; rfl
      _ = rk C ({t i, t k} : Set F) := rk_map h1e φ _
  · intro i k
    calc rk C ({jInvariantOfEisenstein Q R i, jInvariantOfEisenstein Q R k} : Set F)
        = rk C (φ '' {jInvariantOfEisenstein Q R i, jInvariantOfEisenstein Q R k}) := (rk_map h1e φ _).symm
      _ = rk C ({jl (l i), jl (l k)} : Set E) := by rw [Set.image_pair, hxE, hxE]
      _ ≤ rk C ({l i, l k} : Set E) := by
          apply rk_le_of_alg
          intro a ha
          apply alg_of_mem_adjoin
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
          rcases ha with rfl | rfl
          · exact jLambda_mem_intermediateField _ _ (IntermediateField.subset_adjoin C _ (Set.mem_insert _ _))
          · exact jLambda_mem_intermediateField _ _ (IntermediateField.subset_adjoin C _
              (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      _ = rk C (K.val '' {lK i, lK k}) := by rw [Set.image_pair]; rfl
      _ = rk C ({lK i, lK k} : Set K) := rk_map h1e K.val _

end

end ZilberPinkModular.S.DerivationCoordinates₂
