import Gln.Results.Clauses.IntegralRepresentations.IntermediateStatements

set_option autoImplicit false

noncomputable section
namespace MainClauses.IntegralRep
open Filter Topology

namespace EulerProductModification

structure ZerosOnLine (W : ℕ) (F : ℂ → ℂ) : Prop where
  holomorphic : DifferentiableOn ℂ F {s | (W : ℝ) / 2 < s.re}
  riemann (s : ℂ) : (W : ℝ) / 2 < s.re → F s = 0 → s.re = ((W : ℝ) + 1) / 2
  count : ∃ C : ℝ, ∀ (t : ℝ) (T : Finset ℝ), (∀ γ ∈ T, |γ - t| ≤ 1) →
    ∑ γ ∈ T, (analyticOrderNatAt F (((W : ℂ) + 1) / 2 + γ * .I) : ℝ) ≤ C * Real.log (2 + |t|)

variable {P : Type} {f g : P → ℂ → ℂ} {S S' : Set P} {w W m n : ℕ} {F G : ℂ → ℂ}

theorem zerosOnLine (h : IsPartialLForFactors f S W m F) : ZerosOnLine W F := ⟨h.holomorphic, h.riemann, h.count⟩

theorem ZerosOnLine.isL (h : ZerosOnLine W F)
    (hp : ∀ s : ℂ, (W : ℝ) / 2 + 1 < s.re → HasProd (fun v : (Sᶜ : Set P) => f v s) (F s / (s - (W / 2 : ℕ) - 1) ^ m)) :
    IsPartialLForFactors f S W m F := ⟨hp, h.holomorphic, h.riemann, h.count⟩

theorem ZerosOnLine.analyticAt (h : ZerosOnLine W F) {s : ℂ} (hs : (W : ℝ) / 2 < s.re) : AnalyticAt ℂ F s :=
  h.holomorphic.analyticAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs)

theorem line_mem (W : ℕ) (γ : ℝ) : (W : ℝ) / 2 < (((W : ℂ) + 1) / 2 + γ * .I).re := by
  have : (((W : ℂ) + 1) / 2 + γ * .I).re = ((W : ℝ) + 1) / 2 := by simp
  linarith

theorem ZerosOnLine.of_ne_zero (hd : DifferentiableOn ℂ F {s | (W : ℝ) / 2 < s.re}) (h : ∀ s : ℂ, (W : ℝ) / 2 < s.re → F s ≠ 0) :
    ZerosOnLine W F := by
  refine ⟨hd, fun s hs h0 => (h s hs h0).elim, 0, fun t T _ => ?_⟩
  have (γ : ℝ) : analyticOrderAt F (((W : ℂ) + 1) / 2 + γ * .I) = 0 := analyticOrderAt_eq_zero.2 (.inr (h _ (line_mem W γ)))
  simp [analyticOrderNatAt, this]

theorem order_mul_le {s : ℂ} (hF : AnalyticAt ℂ F s) (hG : AnalyticAt ℂ G s) :
    analyticOrderNatAt (F * G) s ≤ analyticOrderNatAt F s + analyticOrderNatAt G s := by
  unfold analyticOrderNatAt
  rw [analyticOrderAt_mul hF hG]
  by_cases h : analyticOrderAt F s = ⊤
  · simp [h]
  by_cases h' : analyticOrderAt G s = ⊤
  · simp [h']
  exact (ENat.toNat_add h h').le

theorem ZerosOnLine.mul (hF : ZerosOnLine W F) (hG : ZerosOnLine W G) : ZerosOnLine W (F * G) := by
  obtain ⟨C, hC⟩ := hF.count
  obtain ⟨D, hD⟩ := hG.count
  refine ⟨hF.holomorphic.mul hG.holomorphic, fun s hs h => (mul_eq_zero.1 h).elim (hF.riemann s hs) (hG.riemann s hs), C + D,
    fun t T hT => ?_⟩
  rw [add_mul]
  refine le_trans ?_ (add_le_add (hC t T hT) (hD t T hT))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun γ _ => ?_
  rw [← Nat.cast_add, Nat.cast_le]
  exact order_mul_le (hF.analyticAt (line_mem W γ)) (hG.analyticAt (line_mem W γ))

theorem ZerosOnLine.mono (h : ZerosOnLine w F) (hw : w ≤ W) : ZerosOnLine W F := by
  rcases hw.eq_or_lt with rfl | hw
  · exact h
  have hw' : (w : ℝ) + 1 ≤ W := by exact_mod_cast hw
  have sub (s : ℂ) (hs : (W : ℝ) / 2 < s.re) : (w : ℝ) / 2 < s.re := by linarith
  refine .of_ne_zero (h.holomorphic.mono sub) fun s hs h0 => ?_
  linarith [h.riemann s (sub s hs) h0]

theorem isPartialLWithoutPole_one : IsPartialLForFactors (fun _ _ => 1) S W 0 fun _ => 1 :=
  (ZerosOnLine.of_ne_zero (differentiableOn_const 1) fun _ _ => one_ne_zero).isL fun s _ => by simp

theorem isPartialLWithoutPole_mul (hF : IsPartialLForFactors f S W m F) (hG : IsPartialLForFactors g S W n G) : IsPartialLForFactors (fun v s => f v s * g v s) S W (m + n) (F * G) := by
  refine ((zerosOnLine hF).mul (zerosOnLine hG)).isL fun s hs => ?_
  rw [Pi.mul_apply, pow_add, ← div_mul_div_comm]
  exact (hF.hasProd s hs).mul (hG.hasProd s hs)

theorem sub_ne_zero_of_lt_re {k : ℕ} {s : ℂ} (h : (k : ℝ) + 1 < s.re) : s - k - 1 ≠ 0 := by
  apply Complex.ne_zero_of_re_pos
  simp only [Complex.sub_re, Complex.natCast_re, Complex.one_re]
  linarith

theorem exists_isPartialLWithoutPole_of_weight_le (h : IsPartialLForFactors f S w m F) (hw : w ≤ W) (hm : Odd w → m = 0) :
    ∃ F', IsPartialLForFactors f S W (if w = 2 * (W / 2) then m else 0) F' := by
  have hw' : (w : ℝ) ≤ W := by exact_mod_cast hw
  have hF := (zerosOnLine h).mono hw
  by_cases hk : w / 2 = W / 2
  · have : (if w = 2 * (W / 2) then m else 0) = m := by
      split_ifs with h'
      · rfl
      · exact (hm ⟨w / 2, by omega⟩).symm
    refine ⟨F, hF.isL fun s hs => ?_⟩
    rw [this, ← hk]
    exact h.hasProd s (by linarith)
  · have hk' : 2 * (((w / 2 : ℕ) : ℝ) + 1) ≤ W := by exact_mod_cast (by omega : 2 * (w / 2 + 1) ≤ W)
    have ne (s : ℂ) (hs : (W : ℝ) / 2 < s.re) : (s - (w / 2 : ℕ) - 1) ^ m ≠ 0 := pow_ne_zero _ (sub_ne_zero_of_lt_re (by linarith))
    have hG : ZerosOnLine W fun s => ((s - (w / 2 : ℕ) - 1) ^ m)⁻¹ :=
      .of_ne_zero (DifferentiableOn.inv (by fun_prop) ne) fun s hs => inv_ne_zero (ne s hs)
    refine ⟨_, (hF.mul hG).isL fun s hs => ?_⟩
    have hne : w ≠ 2 * (W / 2) := by omega
    simpa [hne, div_eq_mul_inv] using h.hasProd s (by linarith)

theorem differentiable_inv_factorOf (α : Multiset ℂ) {q : ℕ} (hq : 2 ≤ q) : Differentiable ℂ fun s => (factorOf α q s)⁻¹ := by
  simp only [factorOf, inv_inv]
  induction α using Multiset.induction with
  | empty => simp
  | cons z α ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact (((differentiable_neg.const_cpow (.inl (Nat.cast_ne_zero.2 (by omega)))).const_mul z).const_sub 1).mul ih

theorem factorOf_ne_zero {α : Multiset ℂ} {q : ℕ} {s : ℂ} (hq : 2 ≤ q) (h : ∀ z ∈ α, ‖z‖ < (q : ℝ) ^ s.re) : factorOf α q s ≠ 0 := by
  refine inv_ne_zero (Multiset.prod_ne_zero fun h0 => ?_)
  obtain ⟨z, hz, h0⟩ := Multiset.mem_map.1 h0
  rw [sub_eq_zero, Complex.cpow_neg, ← div_eq_mul_inv] at h0
  refine (h z hz).ne ?_
  rw [eq_of_div_eq_one h0.symm, Complex.norm_natCast_cpow_of_pos (by omega)]

theorem eventually_factorOf_ne_zero (α : Multiset ℂ) {q : ℕ} (hq : 2 ≤ q) : ∀ᶠ x : ℝ in atTop, factorOf α q x ≠ 0 := by
  have : ∀ᶠ x : ℝ in atTop, ∀ z ∈ α, ‖z‖ < (q : ℝ) ^ x := (eventually_all_finite α.finite_toSet).2 fun z _ =>
    (tendsto_rpow_atTop_of_base_gt_one _ (Nat.one_lt_cast.2 hq)).eventually_gt_atTop _
  exact this.mono fun x hx => factorOf_ne_zero hq hx

theorem hasProd_mulIndicator (a : P → ℂ) (hS : S.Finite) : HasProd (S.mulIndicator a) (∏ v ∈ hS.toFinset, a v) := by
  simpa using hasProd_subtype_iff_mulIndicator.1 (hS.toFinset.hasProd a)

theorem hasProd_add {a : P → ℂ} {L : ℂ} (hS : S ⊆ S') (hT : (S' \ S).Finite) (h : HasProd (fun v : (S'ᶜ : Set P) => a v) L) :
    HasProd (fun v : (Sᶜ : Set P) => a v) (L * ∏ v ∈ hT.toFinset, a v) := by
  refine (hasProd_subtype_iff_mulIndicator (f := a)).2 ?_
  refine (((hasProd_subtype_iff_mulIndicator (f := a)).1 h).mul (hasProd_mulIndicator a hT)).congr_fun fun v => ?_
  by_cases hv : v ∈ S
  · simp [hv, hS hv]
  · by_cases hv' : v ∈ S' <;> simp [hv, hv']

theorem hasProd_remove {a : P → ℂ} {L : ℂ} (hS : S ⊆ S') (hT : (S' \ S).Finite) (ha : ∀ v ∈ S' \ S, a v ≠ 0)
    (h : HasProd (fun v : (Sᶜ : Set P) => a v) L) : HasProd (fun v : (S'ᶜ : Set P) => a v) (L * ∏ v ∈ hT.toFinset, (a v)⁻¹) := by
  refine (hasProd_subtype_iff_mulIndicator (f := a)).2 ?_
  refine (((hasProd_subtype_iff_mulIndicator (f := a)).1 h).mul (hasProd_mulIndicator (fun v => (a v)⁻¹) hT)).congr_fun fun v => ?_
  by_cases hv : v ∈ S
  · simp [hv, hS hv]
  by_cases hv' : v ∈ S'
  · simp [hv, hv', ha v ⟨hv', hv⟩]
  · simp [hv, hv']

theorem eq_zero_of_order_div_pos {s x : ℂ} (hF : AnalyticAt ℂ F s) (hG : Differentiable ℂ G) (hx : G x ≠ 0)
    (h : 0 < meromorphicOrderAt (F / G) s) : F s = 0 := by
  have ne : ∀ᶠ z in 𝓝[≠] s, G z ≠ 0 := (hG.analyticAt s).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun h0 =>
    hx (AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (fun z _ => hG.analyticAt z) isPreconnected_univ
      (Set.mem_univ s) h0 (Set.mem_univ x))
  have lim := (tendsto_zero_of_meromorphicOrderAt_pos h).mul ((hG.continuous.tendsto s).mono_left nhdsWithin_le_nhds)
  rw [zero_mul] at lim
  exact tendsto_nhds_unique (hF.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (lim.congr' (ne.mono fun z hz => div_mul_cancel₀ _ hz))

theorem order_shift (F : ℂ → ℂ) (c s : ℂ) : analyticOrderNatAt (fun z => F (z - c)) s = analyticOrderNatAt F (s - c) :=
  congrArg ENat.toNat (analyticOrderAt_comp_of_deriv_ne_zero (f := F) (g := fun z => z - c) (by fun_prop) (by simp))

end EulerProductModification

open EulerProductModification

theorem finite_change : St_finite_change := by
  intro P q α S S' W m F hS hT hα h
  have ne (s : ℂ) (hs : (W : ℝ) / 2 < s.re) (v) (hv : v ∈ S' \ S) : factorOf (α v) (q v) s ≠ 0 :=
    factorOf_ne_zero (hα v hv).1 fun z hz =>
      ((hα v hv).2 z hz).trans_lt (Real.rpow_lt_rpow_of_exponent_lt (Nat.one_lt_cast.2 (hα v hv).1) hs)
  have hG : ZerosOnLine W fun s => ∏ v ∈ hT.toFinset, (factorOf (α v) (q v) s)⁻¹ :=
    .of_ne_zero (Differentiable.fun_finsetProd fun v hv => differentiable_inv_factorOf _ (hα v (hT.mem_toFinset.1 hv)).1).differentiableOn
      fun s hs => Finset.prod_ne_zero_iff.2 fun v hv => inv_ne_zero (ne s hs v (hT.mem_toFinset.1 hv))
  refine ⟨_, ((zerosOnLine h).mul hG).isL fun s hs => ?_⟩
  rw [Pi.mul_apply, mul_div_right_comm]
  exact hasProd_remove hS hT (ne s (by linarith)) (h.hasProd s hs)

theorem shift : St_shift := by
  intro P f S w m F hm h
  have re (s : ℂ) : (s - w / 2).re = s.re - w / 2 := by simp
  have mem (s : ℂ) (hs : (w : ℝ) / 2 < s.re) : ((0 : ℕ) : ℝ) / 2 < (s - w / 2).re := by simpa using hs
  refine ⟨fun s hs => ?_, h.holomorphic.comp (by fun_prop) mem, fun s hs h0 => ?_, ?_⟩
  · have hp := h.hasProd (s - w / 2) (by rw [re, Nat.cast_zero]; linarith)
    rcases Nat.even_or_odd w with hw | hw
    · simpa [Nat.cast_div_charZero hw.two_dvd] using hp
    · simpa [hm hw] using hp
  · have := h.riemann _ (mem s hs) h0
    rw [re, Nat.cast_zero] at this
    linarith
  · have (γ : ℝ) : ((w : ℂ) + 1) / 2 + γ * .I - w / 2 = (((0 : ℕ) : ℂ) + 1) / 2 + γ * .I := by push_cast; ring
    simpa only [order_shift, this] using h.count

theorem product : St_product := by
  classical
  intro P I _ f S w m F W h
  rw [Finset.sum_filter]
  induction (Finset.univ : Finset I) using Finset.induction with
  | empty => exact ⟨_, isPartialLWithoutPole_one⟩
  | insert i T hi ih =>
    obtain ⟨G, hG⟩ := ih
    obtain ⟨F', hF'⟩ := exists_isPartialLWithoutPole_of_weight_le (h i).2.2 (h i).1 (h i).2.1
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    exact ⟨_, isPartialLWithoutPole_mul hF' hG⟩

theorem any_set : St_any_set := by
  intro P q α S S' W m F hS hT hq h
  replace hq (v) (hv : v ∈ hT.toFinset) : 2 ≤ q v := hq v (hT.mem_toFinset.1 hv)
  let G (s : ℂ) : ℂ := (s - (W / 2 : ℕ) - 1) ^ m * ∏ v ∈ hT.toFinset, (factorOf (α v) (q v) s)⁻¹
  have hG : Differentiable ℂ G :=
    Differentiable.fun_mul (by fun_prop) (Differentiable.fun_finsetProd fun v hv => differentiable_inv_factorOf _ (hq v hv))
  obtain ⟨x, hx, hx'⟩ := ((eventually_gt_atTop (((W / 2 : ℕ) : ℝ) + 1)).and
    ((eventually_all_finset hT.toFinset).2 fun v hv => eventually_factorOf_ne_zero (α v) (hq v hv))).exists
  have ne : G x ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (sub_ne_zero_of_lt_re hx)) (Finset.prod_ne_zero_iff.2 fun v hv => inv_ne_zero (hx' v hv))
  refine ⟨F / G, fun s hs => ((zerosOnLine h).analyticAt hs).meromorphicAt.div (hG.analyticAt s).meromorphicAt,
    ⟨(W : ℝ) / 2 + 1, fun s hs => ?_⟩,
    fun s hs h0 => h.riemann s hs (eq_zero_of_order_div_pos ((zerosOnLine h).analyticAt hs) hG ne h0)⟩
  simp only [Pi.div_apply, G, Finset.prod_inv_distrib, ← div_div, div_inv_eq_mul]
  exact hasProd_add (a := fun v => factorOf (α v) (q v) s) hS hT (h.hasProd s hs)

end MainClauses.IntegralRep
