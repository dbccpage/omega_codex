import Mathlib
import Gln.ZilberPink.ModularCurves.JInvariant.ModularPolynomial
import Gln.ZilberPink.Modular.ModularTorusHeights.Statement

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModular.MixedModularTorusHeights.ModularPolynomialHeights

open UpperHalfPlane ModularForm ZilberPinkModularCurves.J.ModularPolynomial
open scoped MatrixGroups Pointwise

noncomputable section

def col (N : ℕ) (γ : SL(2, ℤ)) : ZMod N × ZMod N :=
  (((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ZMod N), ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ZMod N))

theorem mapGL_val (g : SL(2, ℤ)) :
    ((Matrix.SpecialLinearGroup.mapGL ℝ g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of fun i j => (((g : Matrix (Fin 2) (Fin 2) ℤ) i j : ℤ) : ℝ) := by
  ext i j
  rfl

theorem mapGL_mem_Gn_of_dvd (n : ℕ) (δ : SL(2, ℤ))
    (h : ((n + 1 : ℕ) : ℤ) ∣ (δ : Matrix (Fin 2) (Fin 2) ℤ) 1 0) :
    Matrix.SpecialLinearGroup.mapGL ℝ δ ∈ ConjugatedModularGroup n := by
  obtain ⟨c, hc⟩ := h
  have hdet : (δ : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := δ.2
  rw [Matrix.det_fin_two, hc] at hdet
  let δ' : SL(2, ℤ) := ⟨!![(δ : Matrix (Fin 2) (Fin 2) ℤ) 0 0,
      ((n + 1 : ℕ) : ℤ) * (δ : Matrix (Fin 2) (Fin 2) ℤ) 0 1; c, (δ : Matrix (Fin 2) (Fin 2) ℤ) 1 1],
    by rw [Matrix.det_fin_two_of]; linear_combination hdet⟩
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, inv_inv, ConjAct.toConjAct_smul]
  refine ⟨δ', ?_⟩
  rw [eq_mul_inv_iff_mul_eq]
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, mapGL_val, mapGL_val, realLevelMatrix_val]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [δ', Matrix.mul_apply, Fin.sum_univ_two, hc] <;> ring

theorem coset_eq (n : ℕ) (γ γ' : SL(2, ℤ)) (h : col (n + 1) γ = col (n + 1) γ') :
    cosetOf n γ = cosetOf n γ' := by
  unfold cosetOf
  refine QuotientGroup.eq.mpr ?_
  rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv, ← map_inv, ← map_mul]
  apply mapGL_mem_Gn_of_dvd
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [col, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  push_cast
  rw [← h1, ← h2]
  ring

theorem card_Qn_le_sq (n : ℕ) : Nat.card (LevelCosets n) ≤ (n + 1) ^ 2 := by
  have hinj : Function.Injective
      (fun q : LevelCosets n => col (n + 1) (Classical.choose (rep n q))) := by
    intro q q' hq
    calc q = cosetOf n (Classical.choose (rep n q)) := Classical.choose_spec (rep n q)
      _ = cosetOf n (Classical.choose (rep n q')) := coset_eq n _ _ hq
      _ = q' := (Classical.choose_spec (rep n q')).symm
  have h := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_prod, Nat.card_zmod] at h
  rw [sq]
  exact h

theorem lin_deg (a b : ℂ) (hb : b ≠ 0) :
    (Polynomial.C a - Polynomial.C b * Polynomial.X).natDegree = 1 ∧
      (Polynomial.C a - Polynomial.C b * Polynomial.X).leadingCoeff = -b := by
  have e : Polynomial.C a - Polynomial.C b * Polynomial.X =
      Polynomial.C (-b) * Polynomial.X + Polynomial.C a := by
    rw [Polynomial.C_neg]; ring
  rw [e]
  exact ⟨Polynomial.natDegree_linear (neg_ne_zero.mpr hb),
    Polynomial.leadingCoeff_linear (neg_ne_zero.mpr hb)⟩

theorem qf_D12_ne_zero (n : ℕ) (q : LevelCosets n) (τ : ℍ) : qf DiscriminantWeightTwelve n q τ ≠ 0 := by
  obtain ⟨γ, rfl⟩ := rep n q
  rw [qf_cosetOf_eq_Kf_mul, discriminantWeightTwelve_apply]
  exact mul_ne_zero (Kf_ne n γ τ) (discriminant_ne_zero _)

theorem cosetProductPolynomial_top (n : ℕ) (τ : ℍ) : (CosetProductPolynomial n τ).coeff (Nat.card (LevelCosets n)) ≠ 0 := by
  let _ := Fintype.ofFinite (LevelCosets n)
  have hd : ∀ q : LevelCosets n, (Polynomial.C (qf E3 n q τ) - Polynomial.C (qf DiscriminantWeightTwelve n q τ) *
      Polynomial.X).natDegree = 1 ∧ (Polynomial.C (qf E3 n q τ) - Polynomial.C (qf DiscriminantWeightTwelve n q τ) *
      Polynomial.X).leadingCoeff = -qf DiscriminantWeightTwelve n q τ := fun q => lin_deg _ _ (qf_D12_ne_zero n q τ)
  have hne : ∀ q ∈ (Finset.univ : Finset (LevelCosets n)), (Polynomial.C (qf E3 n q τ) -
      Polynomial.C (qf DiscriminantWeightTwelve n q τ) * Polynomial.X) ≠ 0 := by
    intro q _ h0
    have := (hd q).1
    rw [h0, Polynomial.natDegree_zero] at this
    exact zero_ne_one this
  have hdeg : (CosetProductPolynomial n τ).natDegree = Nat.card (LevelCosets n) := by
    rw [CosetProductPolynomial, Polynomial.natDegree_prod _ _ hne, Nat.card_eq_fintype_card]
    simp [fun q => (hd q).1]
  rw [← hdeg, Polynomial.coeff_natDegree, CosetProductPolynomial, Polynomial.leadingCoeff_prod,
    Finset.prod_ne_zero_iff]
  intro q _
  rw [(hd q).2]
  exact neg_ne_zero.mpr (qf_D12_ne_zero n q τ)

theorem coeff_eval (n : ℕ) (τ : ℍ) (i : ℕ) :
    ((Phi n).coeff i).eval (ZilberPinkModularCurves.modularJ τ) =
      (CosetProductPolynomial n τ).coeff i * (discriminant τ ^ Nat.card (LevelCosets n))⁻¹ := by
  have e : (Phi n).map (Polynomial.evalRingHom (ZilberPinkModularCurves.modularJ τ)) =
      CosetProductPolynomial n τ * Polynomial.C (discriminant τ ^ Nat.card (LevelCosets n))⁻¹ := by
    apply Polynomial.funext
    intro y
    rw [Polynomial.map_evalRingHom_eval, evalEval_Phi, Polynomial.eval_mul, Polynomial.eval_C,
      div_eq_mul_inv]
  have := congrArg (fun p => Polynomial.coeff p i) e
  simp only [Polynomial.coeff_map, Polynomial.coe_evalRingHom, Polynomial.coeff_mul_C] at this
  exact this

theorem jInvariant_surjective₂ (x : ℂ) : ∃ τ : ℍ, ZilberPinkModularCurves.modularJ τ = x := ZilberPinkModularCurves.J.J2_holds x

theorem top_const (n : ℕ) : ∃ c : ℂ, c ≠ 0 ∧ (Phi n).coeff (Nat.card (LevelCosets n)) = Polynomial.C c := by
  set p := (Phi n).coeff (Nat.card (LevelCosets n))
  have hroot : ∀ x : ℂ, p.eval x ≠ 0 := by
    intro x
    obtain ⟨τ, rfl⟩ := jInvariant_surjective₂ x
    rw [coeff_eval]
    exact mul_ne_zero (cosetProductPolynomial_top n τ) (inv_ne_zero (pow_ne_zero _ (discriminant_ne_zero τ)))
  have h0 : p.natDegree = 0 := by
    by_contra h
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root p (by
      rw [Polynomial.degree_eq_natDegree (fun h' => by rw [h'] at h; exact h rfl)]
      exact_mod_cast h)
    exact hroot z (by rw [Polynomial.IsRoot.def] at hz; exact hz)
  refine ⟨p.coeff 0, ?_, Polynomial.eq_C_of_natDegree_eq_zero h0⟩
  intro hc
  apply hroot 0
  rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, Polynomial.eval_C]

theorem natDegree_Phi (n : ℕ) : (Phi n).natDegree ≤ Nat.card (LevelCosets n) := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro i hi
  apply Polynomial.funext
  intro x
  obtain ⟨τ, rfl⟩ := jInvariant_surjective₂ x
  rw [coeff_eval, Polynomial.eval_zero,
    Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (cosetProductPolynomial_deg n τ) (by exact_mod_cast hi)),
    zero_mul]

theorem coeff_Phi_deg (n i : ℕ) : ((Phi n).coeff i).natDegree ≤ Nat.card (LevelCosets n) := by
  rw [Phi, Polynomial.finsetSum_coeff]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_map]
  refine (Polynomial.natDegree_mul_C_le _ _).trans ?_
  exact (Classical.choose_spec (exists_eq_discriminant_pow_mul_eval_modularJ _ (TranslateNormForm n k))).1

theorem phi_iff (n : ℕ) (x y : ℂ) :
    Polynomial.evalEval x y (Phi n) = 0 ↔ ZilberPinkModularCurves.ModRel (n + 1) x y := by
  have hΔ : ∀ τ : ℍ, discriminant τ ^ Nat.card (LevelCosets n) ≠ 0 :=
    fun τ => pow_ne_zero _ (discriminant_ne_zero τ)
  constructor
  · intro h
    obtain ⟨τ, rfl⟩ := ZilberPinkModularCurves.J.J2_holds x
    rw [evalEval_Phi, div_eq_zero_iff, or_iff_left (hΔ τ), cosetProductPolynomial_eval_zero] at h
    obtain ⟨γ, hγ⟩ := h
    refine ⟨γ⁻¹ • τ, gR n • (γ⁻¹ • τ), ?_, ?_, hγ.symm⟩
    · exact coe_realLevelMatrix_smul n _
    · exact ((ZilberPinkModularCurves.J.JInvariantExpansion.transf γ⁻¹ τ).1).symm
  · rintro ⟨σ, σ', hσ', rfl, rfl⟩
    rw [evalEval_Phi, div_eq_zero_iff, or_iff_left (hΔ σ), cosetProductPolynomial_eval_zero]
    refine ⟨1, ?_⟩
    have h1 : gR n • ((1 : SL(2, ℤ))⁻¹ • σ) = σ' := by
      apply UpperHalfPlane.ext
      rw [inv_one, one_smul, coe_realLevelMatrix_smul, hσ']
    rw [h1]

theorem H1_holds : ZilberPinkModular.MixedModularTorusHeights.H1 := by
  intro N hN
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  obtain ⟨c, hc0, hc⟩ := top_const n
  have hdeg : (Phi n).natDegree = Nat.card (LevelCosets n) := by
    refine le_antisymm (natDegree_Phi n) (Polynomial.le_natDegree_of_ne_zero ?_)
    rw [hc]
    exact Polynomial.C_ne_zero.mpr hc0
  refine ⟨Nat.card (LevelCosets n), Phi n * Polynomial.C (Polynomial.C c⁻¹), ?_, ?_, ?_, ?_, ?_⟩
  · calc Nat.card (LevelCosets n) ≤ (n + 1) ^ 2 := card_Qn_le_sq n
      _ ≤ (n + 1) ^ 4 := Nat.pow_le_pow_right (Nat.succ_pos n) (by norm_num)
  · rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      Polynomial.leadingCoeff, hdeg, hc, ← Polynomial.C_mul, mul_inv_cancel₀ hc0, Polynomial.C_1]
  · exact (Polynomial.natDegree_mul_C_le _ _).trans (natDegree_Phi n)
  · intro i
    rw [Polynomial.coeff_mul_C]
    exact (Polynomial.natDegree_mul_C_le _ _).trans (coeff_Phi_deg n i)
  · intro x y
    rw [Polynomial.evalEval_mul, Polynomial.evalEval_C, Polynomial.eval_C,
      mul_eq_zero, or_iff_left (inv_ne_zero hc0)]
    exact phi_iff n x y

end

end ZilberPinkModular.MixedModularTorusHeights.ModularPolynomialHeights
