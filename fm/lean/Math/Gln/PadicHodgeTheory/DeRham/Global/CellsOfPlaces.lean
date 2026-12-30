import Mathlib

noncomputable section

open MeasureTheory Filter Set
open Real (exp log)
open scoped ENNReal

namespace GlobalDeRham.Move

theorem finiteIndex_level {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] (N : OpenNormalSubgroup Gal(Ω/ℚ)) :
    N.toSubgroup.FiniteIndex :=
  have : Finite (Gal(Ω/ℚ) ⧸ N.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ N.isOpen
  Subgroup.finiteIndex_of_finite_quotient

theorem exists_representatives {K Γ : Type} [Group K] [Group Γ] (gal : K →* Γ) (surj : Function.Surjective gal)
    (A B J : Subgroup Γ) [J.FiniteIndex] (le : J ≤ B) : ∃ t : Finset K, t.card ≤ J.relIndex A ∧
      (∀ x ∈ t, gal x ∈ A ∧ gal x ∉ B) ∧ ∀ g, gal g ∈ A → gal g ∉ B → ∃ x ∈ t, x⁻¹ * g ∈ J.comap gal := by
  classical
  have : Fintype (A ⧸ J.subgroupOf A) := Fintype.ofFinite _
  choose σ hσ using surj
  refine ⟨(Finset.univ.image fun c : A ⧸ J.subgroupOf A => σ (c.out : A)).filter fun x => gal x ∉ B, ?_, ?_, ?_⟩
  · refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans ?_)
    rw [Subgroup.relIndex, Subgroup.index_eq_card, Nat.card_eq_fintype_card, Finset.card_univ]
  · intro x hx
    obtain ⟨hx, nB⟩ := Finset.mem_filter.1 hx
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨by rw [hσ]; exact c.out.2, nB⟩
  · intro g hA nB
    let c : A ⧸ J.subgroupOf A := QuotientGroup.mk ⟨gal g, hA⟩
    have h : (c.out : Γ)⁻¹ * gal g ∈ J := by
      have := QuotientGroup.eq.1 (QuotientGroup.out_eq' c)
      simpa [Subgroup.mem_subgroupOf] using this
    refine ⟨σ c.out, Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨c, Finset.mem_univ _, rfl⟩, fun hB => nB ?_⟩, ?_⟩
    · rw [hσ] at hB
      simpa using B.mul_mem hB (le h)
    · simpa [Subgroup.mem_comap, hσ] using h

theorem exists_large {X ι : Type} [MeasurableSpace X] (μ : Measure X) {S : Set X} (t : Finset ι) (F : ι → Set X)
    (cover : ∀ φ ∈ S, ∃ x ∈ t, φ ∈ F x) {a L : ℝ} (ha : 0 ≤ a) (pos : 0 < L) (card : (t.card : ℝ) ≤ L)
    (big : ENNReal.ofReal a < μ S) : ∃ x ∈ t, ENNReal.ofReal (a / L) ≤ μ (F x) := by
  by_contra! h
  refine big.not_ge ?_
  calc μ S ≤ μ (⋃ x ∈ t, F x) := measure_mono fun φ hφ => by simpa using cover φ hφ
    _ ≤ ∑ x ∈ t, μ (F x) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _x ∈ t, ENNReal.ofReal (a / L) := Finset.sum_le_sum fun x hx => (h x hx).le
    _ = ENNReal.ofReal (t.card * (a / L)) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal a := ENNReal.ofReal_le_ofReal <|
        (mul_le_mul_of_nonneg_right card (div_nonneg ha pos.le)).trans_eq (by field_simp)

theorem markov {X : Type} [MeasurableSpace X] (μ : Measure X) {P : Set X} (hP : MeasurableSet P) {f : X → ℝ≥0∞}
    (hf : Measurable f) {b r : ℝ} (hb : 0 < b) (hr : 0 < r) (int : ∫⁻ v in P, f v ∂μ ≤ ENNReal.ofReal b) :
    μ ({v | ENNReal.ofReal (r * b) ≤ f v} ∩ P) ≤ ENNReal.ofReal r⁻¹ := by
  have pos : 0 < r * b := mul_pos hr hb
  rw [← Measure.restrict_apply' hP]
  refine (meas_ge_le_lintegral_div hf.aemeasurable (by simpa using pos) ENNReal.ofReal_ne_top).trans ?_
  refine (ENNReal.div_le_div_right int _).trans ?_
  rw [← ENNReal.ofReal_div_of_pos pos]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by field_simp))

theorem exists_cells {Pl X K Γ : Type} [MeasurableSpace Pl] (μ : Measure Pl) [MeasurableSpace X] [Group K] [Group Γ]
    (gal : K →* Γ) (surj : Function.Surjective gal) (κ : Pl → Measure X) (hκ : Measurable κ) (z : X → Prop)
    (sh : X → K) (A B J : Subgroup Γ) [J.FiniteIndex] (le : J ≤ B) {L : ℝ} (pos : 0 < L)
    (idx : (J.relIndex A : ℝ) ≤ L) (hm : ∀ x : K, MeasurableSet {φ | z φ ∧ x⁻¹ * sh φ ∈ J.comap gal})
    (P : Pl → Prop) (hP : MeasurableSet {v | P v}) (p : Pl → Prop) {a : ℝ} (ha : 0 ≤ a)
    (good : ∀ᵐ v ∂μ, P v → p v ∧ ENNReal.ofReal a < κ v {φ | z φ ∧ gal (sh φ) ∈ A ∧ gal (sh φ) ∉ B})
    (f : Pl → ℝ≥0∞) (hf : Measurable f) {b r : ℝ} (hb : 0 < b) (hr : 0 < r)
    (int : ∫⁻ v in {v | P v}, f v ∂μ ≤ ENNReal.ofReal b) :
    ∃ (t : Finset K) (C : K → Set Pl), (∀ x, MeasurableSet (C x)) ∧
      μ {v | P v ∧ ∀ x : t, v ∉ C x} ≤ ENNReal.ofReal r⁻¹ ∧ (∀ x ∈ t, gal x ∈ A ∧ gal x ∉ B) ∧
      ∀ x, ∀ v ∈ C x, p v ∧ ENNReal.ofReal (a / L) ≤ κ v {φ | z φ ∧ x⁻¹ * sh φ ∈ J.comap gal} ∧
        f v ≤ ENNReal.ofReal (r * b) := by
  obtain ⟨t, card, mem, cover⟩ := exists_representatives gal surj A B J le
  obtain ⟨Z, sub, mZ, null⟩ := exists_measurable_superset_of_null (ae_iff.1 good)
  have out : ∀ v, v ∉ Z → P v → p v ∧ ENNReal.ofReal a < κ v {φ | z φ ∧ gal (sh φ) ∈ A ∧ gal (sh φ) ∉ B} :=
    fun v hv => by_contra fun h => hv (sub h)
  refine ⟨t, fun x => ({v | P v} \ Z) ∩ ({v | ENNReal.ofReal (a / L) ≤ κ v {φ | z φ ∧ x⁻¹ * sh φ ∈ J.comap gal}} ∩
    {v | f v ≤ ENNReal.ofReal (r * b)}), fun x => ?_, ?_, mem, fun x v hv => ⟨(out v hv.1.2 hv.1.1).1, hv.2.1, hv.2.2⟩⟩
  · exact (hP.diff mZ).inter ((measurableSet_le measurable_const ((Measure.measurable_coe (hm x)).comp hκ)).inter
      (measurableSet_le hf measurable_const))
  · refine le_trans (measure_mono (t := ({v | ENNReal.ofReal (r * b) ≤ f v} ∩ {v | P v}) ∪ Z) ?_) ?_
    · rintro v ⟨hv, none⟩
      by_cases hZ : v ∈ Z
      · exact .inr hZ
      refine .inl ⟨?_, hv⟩
      obtain ⟨x, hx, big⟩ := exists_large (κ v) t (fun x => {φ | z φ ∧ x⁻¹ * sh φ ∈ J.comap gal})
        (fun φ hφ => (cover _ hφ.2.1 hφ.2.2).imp fun x h => ⟨h.1, hφ.1, h.2⟩) ha pos
        ((Nat.cast_le.2 card).trans idx) (out v hZ hv).2
      exact le_of_not_ge fun h : f v ≤ ENNReal.ofReal (r * b) => none ⟨x, hx⟩ ⟨⟨hv, hZ⟩, big, h⟩
    · refine (measure_union_le _ _).trans ?_
      rw [null, add_zero]
      exact markov μ hP hf hb hr int

theorem exists_ratio {D : ℕ} (pos : 1 ≤ D) : ∃ θ : ℕ → ℝ, (∀ k : ℕ, exp (-1 - √k) ≤ θ k ∧ θ k ≤ exp (-1)) ∧
    ∀ᶠ k : ℕ in atTop, θ k = ((k : ℝ) ^ D)⁻¹ := by
  classical
  refine ⟨fun k => if exp (-1 - √k) ≤ ((k : ℝ) ^ D)⁻¹ ∧ ((k : ℝ) ^ D)⁻¹ ≤ exp (-1) then ((k : ℝ) ^ D)⁻¹ else exp (-1),
    fun k => ?_, ?_⟩
  · dsimp only
    split_ifs with h
    · exact h
    · exact ⟨Real.exp_le_exp.2 (by linarith [Real.sqrt_nonneg (k : ℝ)]), le_rfl⟩
  · have top : Tendsto (fun k : ℕ => √(k : ℝ)) atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have lim := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (2 * D)).comp top
    filter_upwards [lim.eventually (ge_mem_nhds one_pos), tendsto_natCast_atTop_atTop.eventually_ge_atTop (exp 1)]
      with k h₁ h₂
    have one : (1 : ℝ) ≤ k := (Real.one_le_exp zero_le_one).trans h₂
    have kpos : (0 : ℝ) < (k : ℝ) ^ D := by positivity
    refine if_pos ⟨?_, ?_⟩
    · have h₃ : (k : ℝ) ^ D * exp (-√k) ≤ 1 := by
        simpa only [Function.comp, pow_mul, Real.sq_sqrt (Nat.cast_nonneg k)] using h₁
      have h₄ : exp (-1 - √k) ≤ exp (-√k) := Real.exp_le_exp.2 (by linarith)
      rw [inv_eq_one_div, le_div_iff₀' kpos]
      exact (mul_le_mul_of_nonneg_left h₄ kpos.le).trans h₃
    · rw [Real.exp_neg]
      exact inv_anti₀ (Real.exp_pos 1) (h₂.trans (le_self_pow₀ one (by omega)))

theorem depth_le {k q : ℝ} (hq : 0 < q) (m i C C' : ℕ) (hk : q ^ m ≤ k) :
    (k ^ (C' + C + 2))⁻¹ / q ^ i ≤ q⁻¹ ^ m / q ^ i / (k * k ^ C' * k ^ C) := by
  have pos : 0 < k := (pow_pos hq m).trans_le hk
  have e : (k ^ (C' + C + 2))⁻¹ / q ^ i = k⁻¹ / q ^ i / (k * k ^ C' * k ^ C) := by field_simp; ring
  rw [e, inv_pow]
  gcongr

theorem exp_shift {q : ℝ} (hq : 0 < q) (u θ : ℝ) (i : ℕ) : exp (u + i * log q) * (θ / q ^ i) = exp u * θ := by
  rw [Real.exp_add, ← Real.log_pow, Real.exp_log (pow_pos hq i)]
  field_simp

theorem inv_le_half {q : ℕ} (hq : q.Prime) : ∀ᶠ k : ℕ in atTop, ENNReal.ofReal (k : ℝ)⁻¹ ≤ ENNReal.ofReal (log q) / 2 := by
  have pos : 0 < log q / 2 := half_pos (Real.log_pos (Nat.one_lt_cast.2 hq.one_lt))
  filter_upwards [(tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).eventually (ge_mem_nhds pos)] with k h
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_div_of_pos two_pos]
  exact ENNReal.ofReal_le_ofReal h

end GlobalDeRham.Move
