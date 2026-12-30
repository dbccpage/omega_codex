import Gln.GaussianModel.SteinbergForms.AbelianVarieties.InertPrimes.Isogeny
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.FormalGroups.Main

noncomputable section
namespace SteinbergForms.Abelian
open Module Function NumberField
open scoped NNReal
set_option linter.unusedSectionVars false

variable [Datum] {P : QPlace} {fr : Qbar →+* Qbar} {c : Col}

theorem frob_conj (x : M) : frob (IsCMField.complexConj M x) = IsCMField.complexConj M (frob x) :=
  let τ := type ∅ (Classical.arbitrary _); τ.injective (toC.injective ((toComplex_complexConj (τ.comp (frob : M →+* M)) x).trans (toComplex_complexConj τ _).symm))

theorem frob_pow_n : frob ^ n = 1 := orderOf_frob ▸ pow_orderOf_eq_one frob

theorem type_frob (s : Set Col) (c : Col) : (type s c).comp (frob : M →+* M) = type {c | (c.1, c.2 - 1) ∈ s} (c.1, c.2 + 1) := by
  have : frob ^ (c.2 + 1).1 = frob ^ c.2.1 * frob := by rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, ← pow_eq_pow_mod _ frob_pow_n, pow_succ]
  ext; by_cases m : c ∈ s <;> simp [-AlgEquiv.coe_pow, type, this, m, frob_conj]

theorem exists_of_frob_eq {x : M} (h : frob x = x) : ∃ a, algebraMap F M a = x := (IsGalois.mem_range_algebraMap_iff_fixed x).2 fun g =>
  Subgroup.zpowers_le (H := MulAction.stabilizer _ x) |>.2 h <| (Subgroup.eq_top_of_card_eq (.zpowers frob)
    (by rw [Nat.card_zpowers, orderOf_frob, IsGalois.card_aut_eq_finrank, finrank_M])).ge trivial

theorem exists_comp_aut {K : Type} [Field K] [CharZero K] (a b : F →+* K) : ∃ g : Gal(F/ℚ), ∀ x, b x = a (g x) := by
  let := a.toAlgebra
  exact ⟨b.toRatAlgHom.restrictNormal' F, fun x => (b.toRatAlgHom.restrictNormal_commutes F x).symm⟩

namespace QPlace
variable (h : P.p = ℓ)
include h

theorem separates_ell : P.Separates M := P.separates_of_frobenius frob.toRingEquiv (h ▸ frob_spec)

theorem v_ell : P.v ℓ < 1 := h ▸ P.v_lt

theorem comp_eq_frob (f : P.Frobenius 1 fr) (τ : M →+* Qbar) : fr.comp τ = τ.comp (frob : M →+* M) := separates_ell h _ _ fun x i => by
  have a := f _ (P.v_le_of_isIntegral (map_isIntegral_int τ i))
  have b := P.v_le_of_isIntegral (map_isIntegral_int τ (frob_spec x i))
  rw [map_div₀, map_natCast, map_div₀, div_le_one (by simp [pos_iff_ne_zero, NeZero.ne])] at b
  simpa [h] using P.v.map_sub_lt a (b.trans_lt (v_ell h))

theorem v_frob (τ : M →+* Qbar) (x) : P.v (τ (frob x)) = P.v (τ x) :=
  let ⟨_, f⟩ := P.exists_frobenius; congr(P.v ($(comp_eq_frob h f τ) x)).symm.trans (f.v_eq _)

theorem turn_eq (f : P.Frobenius 1 fr) (τ : M →+* Qbar) (j x) : turn fr j τ x = τ ((frob ^ j) x) := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih => rw [turn, iterate_succ_apply', comp_eq_frob h f, pow_succ]; exact ih _

theorem exists_v_zpow (τ : M →+* Qbar) {x} (z : x ≠ 0) : ∃ k : ℤ, P.v (τ x) = P.v ℓ ^ k := by
  have pos : 0 < P.v ℓ := by simp [pos_iff_ne_zero, NeZero.ne]
  have int (x : M) (i : IsIntegral ℤ x) (z : x ≠ 0) : ∃ k : ℤ, P.v (τ x) = P.v ℓ ^ k := by
    obtain ⟨j, l⟩ := exists_pow_lt_of_lt_one (x := P.v (τ x)) (by simpa [pos_iff_ne_zero]) (v_ell h)
    clear z
    induction j generalizing x with
    | zero => exact ((P.v_le_of_isIntegral (map_isIntegral_int τ i)).not_gt (by simpa using l)).elim
    | succ j ih =>
      obtain e | s := (P.v_le_of_isIntegral (map_isIntegral_int τ i)).eq_or_lt
      · exact ⟨0, by simpa⟩
      have e : P.v (τ ((frob x - x ^ ℓ) / ℓ)) = P.v (τ x) / P.v ℓ := by
        rw [map_div₀, map_div₀, map_natCast, map_sub, P.v.map_sub_eq_of_lt_left, v_frob h]
        simpa [v_frob h] using pow_lt_self_of_lt_one₀ l.pos s (Fact.out : ℓ.Prime).one_lt
      obtain ⟨k, f⟩ := ih _ (frob_spec x i) (by rwa [e, lt_div_iff₀ pos, ← pow_succ])
      exact ⟨k + 1, by rw [zpow_add_one₀ pos.ne', ← f, e, div_mul_cancel₀ _ pos.ne']⟩
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (𝓞 M) x
  obtain ⟨i, u⟩ := int (algebraMap _ _ a) a.2 (div_ne_zero_iff.1 z).1
  obtain ⟨j, v⟩ := int (algebraMap _ _ b) b.2 (div_ne_zero_iff.1 z).2
  exact ⟨i - j, by rw [map_div₀, map_div₀, u, v, zpow_sub₀ pos.ne']⟩

theorem v_term_le {b : F} (Q : Hasse.Pres frob⁻¹ n b D') (bij : Bijective Q.lin) (τ : M →+* Qbar) {e : ℤˣ} (hb : P.v (τ (algebraMap F M b)) = P.v ℓ ^ e.1) (x i) :
    P.v (τ (x i)) ^ n * P.v (τ (algebraMap F M b)) ^ i.1 ≤ P.v (τ (algebraMap F M (baseReducedNorm (Q.lin x)))) := by
  have pos : 0 < P.v ℓ := by simp [pos_iff_ne_zero, NeZero.ne]
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq (τ (algebraMap F M b)) (NeZero.pos n)
  let := (τ.comp (algebraMap F M)).toAlgebra
  let S := (Hasse.Pres.matrix (σ := frob⁻¹) (n := n) (by rw [inv_pow, frob_pow_n, inv_one]) 1).map (AlgHom.mapMatrix (⟨τ, fun _ => rfl⟩ : M →ₐ[F] Qbar))
  obtain ⟨f, fι, fj⟩ := Q.exists_lift ⟨S.ι, β • S.j, by simp [S.j_mul], by rw [smul_pow, S.j_pow, hβ, map_one, Algebra.algebraMap_eq_smul_one (A := Mat Qbar)]; rfl⟩ (NeZero.pos n) bij
  have pw (k i j : Fin n) : (S.j ^ k.1) i j = if k = j - i then 1 else 0 := by
    induction k using Fin.induction generalizing i with
    | zero => simp [Matrix.one_apply, eq_sub_iff_add_eq]
    | succ k ih =>
      have s (j) : S.j i j = if j = i + 1 then 1 else 0 := by simp [S, Hasse.Pres.matrix, apply_ite]
      simpa [pow_succ', Matrix.mul_apply, s, ← sub_sub, eq_sub_iff_add_eq (c := (1 : Fin n))] using ih (i + 1)
  let a (k : Fin n) := P.v (τ (x k)) * P.v β ^ k.1
  have an (k) : a k ^ n = P.v (τ (x k)) ^ n * P.v (τ (algebraMap F M b)) ^ k.1 := by simp only [a, ← hβ, map_pow]; ring
  have entry (i j) : P.v (f (Q.lin x) i j) = a (j - i) := by
    have v (k : ℕ) (y) : P.v (τ ((frob⁻¹ ^ k) y)) = P.v (τ y) := by
      induction k with
      | zero => rfl
      | succ k ih => rw [← v_frob h, ← ih, ← AlgEquiv.mul_apply, pow_succ', mul_inv_cancel_left]
    have d (y) : S.ι y = .diagonal fun i => τ ((frob⁻¹ ^ i.1) y) := Matrix.diagonal_map (map_zero τ)
    simp [-inv_pow, -AlgEquiv.coe_pow, Q.lin_apply, fι, fj, smul_pow, Matrix.sum_apply, d, pw, v, a, mul_comm]
  obtain ⟨k, top⟩ := Finite.exists_max a
  rw [← an]; refine (pow_le_pow_left' (top i) n).trans ?_
  obtain z | z := eq_zero_or_pos (a k)
  · simp [z]
  have lt (j) (ne : j ≠ k) : a j < a k := (top j).lt_of_ne fun q => ne <| by
    obtain ⟨u, s⟩ := exists_v_zpow h τ (x := x j) fun e => by rw [← q] at z; simp [a, e] at z
    obtain ⟨w, t⟩ := exists_v_zpow h τ (x := x k) fun e => by simp [a, e] at z
    have := congr($q ^ n)
    rw [an, an, s, t, hb] at this
    simp only [← zpow_natCast, ← zpow_mul, ← zpow_add₀ pos.ne', zpow_right_inj₀ pos (v_ell h).ne] at this
    exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt (Nat.modEq_iff_dvd.2 (e.dvd_mul_left.1 ⟨u - w, by linarith⟩)) j.2 k.2)
  have main : P.v (∏ i, f (Q.lin x) (Equiv.subRight k i) i) = a k ^ n := by simp [entry]
  have sign (u : ℤˣ) (y : Qbar) : P.v (u • y) = P.v y := by obtain rfl | rfl := Int.units_eq_one_or u <;> simp
  rw [← RingHom.comp_apply, ← det_eq_map_reducedNorm f.toRingHom _ f.commutes, Matrix.det_apply, P.v.map_sum_eq_of_lt (j := Equiv.subRight k) (Finset.mem_univ _), sign]
  · exact main.ge
  intro σ m
  obtain ⟨i, ne⟩ := DFunLike.ne_iff.1 (show σ ≠ .subRight k by simpa using m)
  rw [sign, sign]; refine lt_of_lt_of_eq ?_ main.symm
  rw [map_prod, Fin.prod_univ_succAbove _ i, pow_succ']
  exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos ((entry ..).trans_lt (lt _ fun e => ne (by simp [← e])))
    ((Finset.prod_le_pow_card _ _ _ fun _ _ => (entry ..).trans_le (top _)).trans_eq (by simp)) zero_le (pow_pos z _)

omit h

theorem Over.v_ell (o : P.Over c) : (P.v ℓ : ℝ) = (ℓ : ℝ)⁻¹ := by simpa using congr(($(o.v_eq ℓ) : ℝ))

theorem Over.norms (o : P.Over c) (f : P.Frobenius 1 fr) {π : F} (v : ∀ τ : M →+* Qbar, P.v (τ (algebraMap F M π)) = P.v ℓ ^ (power {c}).steps fr τ n) :
    ‖embL 0 π‖ = (ℓ : ℝ) ^ (1 - n : ℤ) ∧ ‖embL 1 π‖ = (ℓ : ℝ)⁻¹ ∧ ∀ j : F →+* ℚ_[ℓ], j ≠ embL 0 → j ≠ embL 1 → ‖j π‖ = 1 ∨ ‖j π‖ = (ℓ : ℝ) ^ (-n : ℤ) := by
  classical
  have st (w) : (power {c}).steps fr (embeddingQbar w) n = if w = c.1 then m else n := by
    have e (j : Fin n) : turn fr j (embeddingQbar w) ∈ Set.range (power {c}).type ↔ (w, j) ≠ c := by
      rw [show turn fr j (embeddingQbar w) = type ∅ (w, j) from RingHom.ext fun x => by rw [turn_eq o.p_eq f, type_empty]]
      refine ⟨fun m e => ((power {c}).conj_mem _).1 ⟨(c, 0), RingHom.ext fun x => ?_⟩ m, fun z => ⟨((w, j), 0), type_of_notMem z⟩⟩
      rw [e]; exact type_of_mem rfl x
    rw [Torus.Power.steps, Nat.count_eq_card_filter_range, Finset.card_filter, Finset.sum_range]
    simp only [e, Finset.sum_boole]; split <;> simp [Prod.ext_iff, Finset.filter_ne', *]
  have cj (w a) : embeddingQbar w (IsCMField.complexConj M (algebraMap F M a)) = embeddingQbar w (algebraMap F M (IsCMField.complexConj F a)) :=
    toC.injective ((toComplex_complexConj ..).trans (IsCMField.complexEmbedding_complexConj F (toC.comp ((embeddingQbar w).comp (algebraMap F M))) a).symm)
  have x (w) : (P.v (embeddingQbar w (algebraMap F M π)) : ℝ) = (ℓ : ℝ)⁻¹ ^ if w = c.1 then m else n := by rw [v, st, NNReal.coe_pow, o.v_ell]
  have y (w) : (P.v (embeddingQbar w (algebraMap F M (IsCMField.complexConj F π))) : ℝ) = (ℓ : ℝ)⁻¹ ^ if w = c.1 then 1 else 0 := by
    have := (power {c}).steps_conj (φ := fr) (embeddingQbar w) n
    rw [← cj, ← o.v_ell]
    refine congr(($(v ((embeddingQbar w).comp (IsCMField.complexConj M : M →+* M))) : ℝ)).trans (congrArg (HPow.hPow (P.v ℓ : ℝ)) ?_)
    rw [st] at this; have := n_eq; split_ifs at * <;> omega
  have e (a) : ‖embL 0 a‖ = P.v (embeddingQbar c.1 (algebraMap F M a)) := by rw [o.v_eq]; rfl
  refine ⟨by simp [e, x], by simp [← embL_conj, e, y], fun j a b => ?_⟩
  obtain ⟨g, k⟩ := exists_comp_aut (embL 0) j
  obtain ⟨d | d, t⟩ := (type_bijective ∅).2 ((embeddingQbar c.1).comp (g.liftNormal M : M →+* M)) <;> have t (a) := congr($t (algebraMap F M a)).symm
  · simp only [Sum.elim_inl, type_empty, AlgEquiv.commutes, RingHom.comp_apply, RingHom.coe_coe, g.liftNormal_commutes] at t
    refine .inr ?_
    rw [k, e, t, x, ite_eq_right fun q => a (RingHom.ext fun z => (k z).trans (congrArg _ (by simpa [q, (embeddingQbar c.1).injective.eq_iff] using t z))), zpow_neg, zpow_natCast, inv_pow]
  · simp only [Sum.elim_inr, RingHom.comp_apply, RingHom.coe_coe, g.liftNormal_commutes, (embeddingQbar c.1).injective (cj _ _), type_empty, AlgEquiv.commutes] at t
    refine .inl ?_
    rw [k, e, t, y, ite_eq_right fun q => b (RingHom.ext fun z => by rw [k, ← embL_conj]; exact congrArg _ (by simpa [q, (embeddingQbar c.1).injective.eq_iff] using t z)), pow_zero]

end QPlace

theorem exists_over (c : Col) : ∃ (e : Qbar →+* PadicAlgCl ℓ) (h : _), (∀ a, e (embeddingQbar c.1 (algebraMap F M a)) = algebraMap ℚ_[ℓ] _ (embL 0 a)) ∧
    ∀ K, (QPlace.ofEmb e ℓ h K).Over c := by
  obtain ⟨e, h⟩ : ∃ e : Qbar →+* PadicAlgCl ℓ, ∀ a, e (embeddingQbar c.1 (algebraMap F M a)) = algebraMap ℚ_[ℓ] _ (embL 0 a) := by
    have : Algebra.IsAlgebraic ℚ Qbar := AlgebraicClosure.isAlgebraic ℚ
    let := ((embeddingQbar c.1).comp (algebraMap F M)).toAlgebra
    let := ((algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).comp (embL 0)).toAlgebra
    have : Algebra.IsAlgebraic F Qbar := .tower_top (K := ℚ) F
    exact ⟨_, (IsAlgClosed.lift : Qbar →ₐ[F] PadicAlgCl ℓ).commutes⟩
  exact ⟨e, by rw [← map_natCast (algebraMap ℚ_[ℓ] _), norm_algebraMap']; exact Padic.norm_p_lt_one, h,
    fun _ => ⟨rfl, fun a => (congrArg nnnorm (h a)).trans (nnnorm_algebraMap' ..)⟩⟩

end SteinbergForms.Abelian
