import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed

set_option autoImplicit false

open Matrix

namespace SectionsAndComplements.Close.Gu.Schur
variable {G : Type} [Group G] {m : ℕ}

theorem eigenvector {T : Matrix (Fin m) (Fin m) ℂ} {a : ℂ} (h : T.charpoly.IsRoot a) : ∃ v ≠ 0, T *ᵥ v = a • v := by
  obtain ⟨v, n, e⟩ := exists_mulVec_eq_zero_iff.2 ((eval_charpoly T a).symm.trans h)
  refine ⟨v, n, ?_⟩
  rw [sub_mulVec, sub_eq_zero] at e
  rw [← e]
  ext i
  simp [mulVec_diagonal]

omit [Group G] in
theorem scalar (pos : 0 < m) {P : G → GL (Fin m) ℂ} (irr : ∀ W : Submodule ℂ (Fin m → ℂ), (∀ u ∈ Subgroup.closure (Set.range P), ∀ v ∈ W, u.val *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)
    (T : Matrix (Fin m) (Fin m) ℂ) (h : ∀ g, Commute (P g).val T) : ∃ a : ℂ, T = a • 1 := by
  obtain ⟨a, r⟩ := Complex.exists_root (f := T.charpoly) (by rw [charpoly_degree_eq_dim, Fintype.card_fin]; exact_mod_cast pos)
  obtain ⟨v, n, e⟩ := eigenvector r
  have mem (w) : w ∈ LinearMap.ker (T - a • 1).mulVecLin ↔ T *ᵥ w = a • w := by simp [sub_eq_zero]
  refine (irr (LinearMap.ker (T - a • 1).mulVecLin) fun u i w j => (mem _).2 ?_).elim (fun o => (n ((Submodule.eq_bot_iff _).1 o v ((mem v).2 e))).elim)
    fun o => ⟨a, ext_iff_mulVec.2 fun w => by rw [(mem w).1 (o ▸ Submodule.mem_top), smul_mulVec, one_mulVec]⟩
  have k : Commute u.val T := by
    induction i using Subgroup.closure_induction with
    | mem x i => exact i.elim fun g e => e ▸ h g
    | one => exact .one_left T
    | mul x y _ _ p q => exact p.mul_left q
    | inv x _ p => exact p.units_inv_left
  rw [mulVec_mulVec, ← k.eq, ← mulVec_mulVec, (mem w).1 j, mulVec_smul]

theorem core [Fintype G] (pos : 0 < m) (Q : G → GL (Fin m) ℂ) (c : G → G → ℂˣ) (mul : ∀ g h, (Q g).val * (Q h).val = (c g h : ℂ) • (Q (g * h)).val) (root : ∀ g h, c g h ^ m = 1)
    (schur : ∀ T, (∀ g, Commute (Q g).val T) → ∃ a : ℂ, T = a • 1) : m ∣ Fintype.card G := by
  have m0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 pos.ne'
  have div (g h) : (Q (h * g)).val * (Q g)⁻¹.val = ((c h g)⁻¹).val • (Q h).val := by
    rw [Units.mul_inv_eq_iff_eq_mul, smul_mul_assoc, mul, smul_smul, Units.inv_mul, one_smul]
  have div' (g h) : (Q g)⁻¹.val = (c h g)⁻¹.val • ((Q (h * g))⁻¹.val * (Q h).val) := by rw [← mul_smul_comm, ← div, Units.inv_mul_cancel_left]
  have mean (X) : ∑ g, (Q g).val * X * (Q g)⁻¹.val = (Fintype.card G / m * X.trace : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
    obtain ⟨a, e⟩ := schur (∑ g, (Q g).val * X * (Q g)⁻¹.val) fun h => by
      rw [Commute, SemiconjBy, Finset.mul_sum, Finset.sum_mul]
      refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => ?_
      rw [← mul_assoc, ← mul_assoc, mul, div' g h, smul_mul_assoc, smul_mul_smul_comm, Units.mul_inv, one_smul, ← mul_assoc, Equiv.coe_mulLeft]
    have t := congrArg Matrix.trace e
    simp only [trace_sum, trace_units_conj, trace_smul, trace_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul] at t
    rw [e, div_mul_eq_mul_div, t, mul_div_cancel_right₀ _ m0]
  have sum : ∑ g, (Q g)⁻¹.val.trace • (Q g).val = (Fintype.card G / m : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
    ext i j
    have e (k) : ∑ g, (Q g)⁻¹.val k k * (Q g).val i j = Fintype.card G / m * (if j = k then 1 else 0) * if i = k then 1 else 0 := by
      have := congrFun₂ (mean (single j k 1)) i k
      simpa [Matrix.sum_apply, mul_apply, single_apply, ite_and, one_apply, Matrix.trace, mul_comm, eq_comm] using this
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.trace, diag_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun k _ => e k]
    simp [one_apply, eq_comm]
  let O := integralClosure ℤ ℂ
  have unit (u : ℂˣ) (h : u ^ m = 1) : u.val ∈ O := IsIntegral.of_pow pos (by rw [← Units.val_pow_eq_pow_val, h]; exact isIntegral_one)
  have int (Y : Matrix (Fin m) (Fin m) ℂ) (a : ℂ) (v) (n : v ≠ 0) (e : Y *ᵥ v = a • v)
      (s : ∀ h, ((Q h).val * Y) *ᵥ v ∈ Submodule.span O (Set.range fun g => (Q g).val *ᵥ v)) : a ∈ O := by
    refine isIntegral_trans (A := O) a (isIntegral_of_smul_mem_submodule (Submodule.span O (Set.range fun g => (Q g).val *ᵥ v)) (fun o => n ?_)
      (Submodule.fg_span (Set.finite_range _)) a fun w i => ?_)
    · rw [← one_mulVec v, ← (Q 1).inv_mul, ← mulVec_mulVec, Submodule.span_eq_bot.1 o (_ *ᵥ v) ⟨1, rfl⟩, mulVec_zero]
    induction i using Submodule.span_induction with
    | mem x i => exact i.elim fun g j => by simpa only [← j, ← mulVec_mulVec, e, mulVec_smul] using s g
    | zero => simp
    | add x y _ _ p q => exact smul_add a x y ▸ add_mem p q
    | smul b x _ p => exact smul_comm b a x ▸ Submodule.smul_mem _ b p
  have gen (v) (b : ℂ) (i : b ∈ O) (g) : (b • (Q g).val) *ᵥ v ∈ Submodule.span O (Set.range fun g => (Q g).val *ᵥ v) := by
    rw [smul_mulVec]
    exact Submodule.smul_mem _ (⟨b, i⟩ : O) (Submodule.subset_span ⟨g, rfl⟩)
  have tr (g) : (Q g)⁻¹.val.trace ∈ O := by
    rw [trace_eq_sum_roots_charpoly]
    refine multiset_sum_mem _ fun a r => ?_
    obtain ⟨v, n, e⟩ := eigenvector (Polynomial.isRoot_of_mem_roots r)
    refine int _ a v n e fun h => ?_
    rw [← inv_mul_cancel_right h g, div]
    exact gen v _ (unit _ (by rw [inv_pow, root, inv_one])) _
  have : Nonempty (Fin m) := ⟨⟨0, pos⟩⟩
  have i : IsIntegral ℤ _ := int ((Fintype.card G / m : ℂ) • 1) (Fintype.card G / m) 1 one_ne_zero (by rw [smul_mulVec, one_mulVec]) fun h => by
    rw [← sum, Finset.mul_sum, sum_mulVec]
    refine sum_mem fun g _ => ?_
    rw [mul_smul_comm, mul, smul_smul]
    exact gen _ _ (mul_mem (tr g) (unit _ (root h g))) _
  obtain ⟨z, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((isIntegral_algebraMap_iff (R := ℤ) (B := ℂ) (x := (Fintype.card G / m : ℚ))).1 (by simpa using i))
  rw [eq_div_iff (Nat.cast_ne_zero.2 pos.ne'), eq_intCast] at e
  exact Int.natCast_dvd_natCast.1 (Dvd.intro_left z (by exact_mod_cast e))

theorem degree [Finite G] (pos : 0 < m) (P : G → GL (Fin m) ℂ) (c : G → G → ℂˣ) (mul : ∀ g h, (P g * P h).val = (c g h : ℂ) • (P (g * h)).val)
    (irr : ∀ W : Submodule ℂ (Fin m → ℂ), (∀ u ∈ Subgroup.closure (Set.range P), ∀ v ∈ W, u.val *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) : m ∣ Nat.card G := by
  have := Fintype.ofFinite G
  have ex (g) : ∃ b : ℂˣ, (b.val • (P g).val).det = 1 := by
    obtain ⟨b, e⟩ := IsAlgClosed.exists_pow_nat_eq (GeneralLinearGroup.det (P g))⁻¹.val pos
    refine ⟨Units.mk0 b fun o => Units.ne_zero _ (e.symm.trans (by rw [o, zero_pow pos.ne'])), ?_⟩
    rw [det_smul, Fintype.card_fin, Units.val_mk0, e]
    exact (GeneralLinearGroup.det (P g)).inv_mul
  choose b one using ex
  have e (g h) : (b g).val • (P g).val * (b h).val • (P h).val = (b g * b h * c g h * (b (g * h))⁻¹).val • (b (g * h)).val • (P (g * h)).val := by
    rw [smul_mul_smul_comm, ← Units.val_mul (P g), mul, smul_smul, smul_smul, Units.val_mul, Units.inv_mul_cancel_right, Units.val_mul, Units.val_mul]
  rw [Nat.card_eq_fintype_card]
  refine core pos (fun g => b g • P g) _ e (fun g h => Units.ext ?_) fun T h => scalar pos irr T fun g => ?_
  · have := congrArg det (e g h)
    rwa [det_mul, one, one, det_smul, one, Fintype.card_fin, mul_one, mul_one, eq_comm, ← Units.val_pow_eq_pow_val] at this
  · simpa using (h g).smul_left (b g)⁻¹

end SectionsAndComplements.Close.Gu.Schur
