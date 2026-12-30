import Gln.Motives.AbelianVarieties.Weights.LFunction.EulerProduct

noncomputable section
namespace Weights.LFunction
open Weights.Statement Filter Topology Complex

variable {K : Type} [Field K] [NumberField K] {r r₁ r₂ : Place K → Multiset ℂ} {S S' : Finset (Place K)}
  {a b c x : ℝ} {m : ℕ}

theorem differentiable_factor (r : Place K → Multiset ℂ) (v : Place K) : Differentiable ℂ (factor r v) := by
  classical
  unfold factor
  simp only [Finset.prod_multiset_map_count]
  have := differentiable_placeNorm_cpow_neg v
  exact .fun_finsetProd fun α _ => ((this.const_mul α).const_sub 1).pow _

theorem eventually_factor_ne (r : Place K → Multiset ℂ) (v : Place K) : ∀ᶠ z in comap re atTop, factor r v z ≠ 0 := by
  have h : Tendsto (fun z : ℂ => (ResidueFieldSize v : ℂ) ^ (-z)) (comap re atTop) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_placeNorm_cpow_neg]
    exact (tendsto_rpow_atBot_of_base_gt_one _ (one_lt_placeNorm₅ v)).comp (tendsto_neg_atTop_atBot.comp tendsto_comap)
  exact (tendsto_multiset_prod (r v) fun α _ => (h.const_mul α).const_sub 1).eventually_ne (by simp)

open Classical in
theorem euler_unique {z L L' : ℂ} (h : HasEuler r S z L) (h' : HasEuler r S' z L') (sub : S ⊆ S')
    (ne : ∀ v ∈ S', factor r v z ≠ 0) : L * ∏ v ∈ S' \ S, factor r v z = L' := by
  have fin : HasProd (fun v => if v ∈ S' \ S then factor r v z else 1) (∏ v ∈ S' \ S, factor r v z) := by
    rw [← Finset.prod_extend_by_one]
    exact hasProd_prod_of_ne_finset_one fun v hv => by simp only [hv, ite_false]
  refine ((hasEuler_iff.1 h).mul fin).unique ((hasEuler_iff.1 h').congr_fun fun v => ?_)
  by_cases h1 : v ∈ S
  · simp [h1, sub h1]
  by_cases h2 : v ∈ S'
  · simp [h1, h2, ne v h2]
  · simp [h1, h2]

theorem Continues.compare (h : Continues r S' a c m) (sub : S ⊆ S') {Λ : ℂ → ℂ} (hΛ : MeromorphicOn Λ (half b))
    (eu : ∀ z : ℂ, x < z.re → HasEuler r S z (Λ z)) :
    ∃ F P : ℂ → ℂ, Continuous P ∧ ∀ z, c < z.re → ContinuousAt F z ∧ F z ≠ 0 ∧
      (b < z.re → (fun z => Λ z * P z * (z - (1 + a)) ^ m) =ᶠ[𝓝[≠] z] F) := by
  classical
  obtain ⟨F, dF, hF⟩ := h
  have dP : Differentiable ℂ fun z => ∏ v ∈ S' \ S, factor r v z :=
    .fun_finsetProd fun v _ => differentiable_factor r v
  refine ⟨F, _, dP.continuous, fun z hz => ⟨(dF z hz).1.continuousAt, (dF z hz).2, fun hb => ?_⟩⟩
  let D (z : ℂ) := Λ z * (∏ v ∈ S' \ S, factor r v z) * (z - (1 + a)) ^ m - F z
  have mer : MeromorphicOn D (half (max b c)) := fun z hz =>
    (((hΛ z (mem_half.2 (max_lt_iff.1 (mem_half.1 hz)).1)).mul (dP.analyticAt z).meromorphicAt).mul
      (((analyticAt_id.sub analyticAt_const).pow m).meromorphicAt)).sub
      (DifferentiableOn.analyticAt (s := half c) (fun z hz => (dF z hz).1.differentiableWithinAt)
        ((isOpen_half c).mem_nhds (mem_half.2 (max_lt_iff.1 (mem_half.1 hz)).2))).meromorphicAt
  have gt (y : ℝ) : ∀ᶠ z in comap re atTop, y < z.re := tendsto_comap.eventually_gt_atTop y
  have far : ∀ᶠ z in comap re atTop, max b c < z.re ∧ D z = 0 := by
    filter_upwards [gt (max b c), gt x, gt (1 + a), S'.eventually_all.2 fun v _ => eventually_factor_ne r v]
      with z h0 h1 h2 h3
    refine ⟨h0, sub_eq_zero.2 ?_⟩
    rw [euler_unique (eu z h1) (hF z h2) sub h3, div_mul_cancel₀]
    exact pow_ne_zero _ (sub_ne_zero.2 (by rintro rfl; simp at h2))
  obtain ⟨y, -, hy⟩ := (atTop_basis_Ioi.comap re).eventually_iff.1 far
  have mem : (y + 1 : ℂ) ∈ half y := by simp
  have top : meromorphicOrderAt D z = ⊤ := not_not.1 fun ne =>
    mer.meromorphicOrderAt_ne_top_of_isPreconnected (isPreconnected_half _) (max_lt hb hz) (hy mem).1 ne
      (meromorphicOrderAt_eq_top_iff.2 (nhdsWithin_le_nhds
        (eventually_of_mem ((isOpen_half y).mem_nhds mem) fun z hz => (hy hz).2)))
  exact (meromorphicOrderAt_eq_top_iff.1 top).mono fun z => sub_eq_zero.1

theorem not_zero {Λ : ℂ → ℂ} (h : ∀ᶠ S in atTop, Continues r S a c m) (hΛ : IsCompleted r Λ) {z : ℂ}
    (h0 : Tendsto Λ (𝓝[≠] z) (𝓝 0)) : z.re ≤ c := by
  obtain ⟨mer, S, g, x, dg, eu⟩ := hΛ
  obtain ⟨S', h, sub⟩ := (h.and (eventually_ge_atTop S)).exists
  obtain ⟨F, P, cP, H⟩ := h.compare (b := c) (Λ := fun z => g z * Λ z) sub
    (fun z _ => (dg.analyticAt z).meromorphicAt.mul (mer z)) eu
  by_contra! hz
  obtain ⟨cF, ne, eq⟩ := H z hz
  have lim {f : ℂ → ℂ} (hf : ContinuousAt f z) : Tendsto f (𝓝[≠] z) (𝓝 (f z)) := hf.mono_left nhdsWithin_le_nhds
  have := tendsto_nhds_unique_of_eventuallyEq ((((lim dg.continuous.continuousAt).mul h0).mul (lim cP.continuousAt)).mul
    (lim (f := fun z => (z - (1 + a)) ^ m) (by fun_prop))) (lim cF) (eq hz)
  exact ne (by simpa using this.symm)

theorem Continues.pole (h : Continues r S' a (a + 1 / 2) m) (sub : S ⊆ S') (hm : 1 ≤ m) {R : ℂ → ℂ} {w : ℝ} {u : ℂ}
    (dR : DifferentiableOn ℂ R (half (1 + w))) (eu : ∀ z : ℂ, x < z.re → HasEuler r S z (R z))
    (res : Tendsto (fun t : ℝ => t * R (1 + w + t)) (𝓝[>] 0) (𝓝 u)) : a ≤ w ∧ (a = w → m = 1) := by
  have an := dR.analyticOnNhd (isOpen_half _)
  obtain ⟨F, P, cP, H⟩ := h.compare sub an.meromorphicOn eu
  have eq (z : ℂ) (h1 : a + 1 / 2 < z.re) (h2 : 1 + w < z.re) : R z * P z * (z - (1 + a)) ^ m = F z := by
    have := (an z h2).continuousAt
    exact tendsto_nhds_unique_of_eventuallyEq (f := fun z => R z * P z * (z - (1 + a)) ^ m)
      (ContinuousAt.tendsto (by fun_prop) |>.mono_left nhdsWithin_le_nhds)
      ((H z h1).1.mono_left nhdsWithin_le_nhds) ((H z h1).2.2 h2)
  have right : a + 1 / 2 < (1 + a : ℂ).re := by simp only [add_re, one_re, ofReal_re]; linarith
  obtain ⟨cF, ne, -⟩ := H (1 + a) right
  refine ⟨not_lt.1 fun lt => ne ?_, ?_⟩
  · rw [← eq _ right (by simpa), sub_self, zero_pow (by omega), mul_zero]
  rintro rfl
  by_contra m1
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have t0 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝 0) :=
    (continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  have t1 : Tendsto (fun t : ℝ => (1 + a + t : ℂ)) (𝓝[>] 0) (𝓝 (1 + a)) := by simpa using t0.const_add (1 + a : ℂ)
  refine ne ((tendsto_nhds_unique_of_eventuallyEq (cF.tendsto.comp t1)
    ((res.mul ((cP.tendsto _).comp t1)).mul (t0.pow (k + 1))) ?_).trans (by simp))
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp only [Function.comp_apply]
  rw [← eq _ (by simp only [add_re, one_re, ofReal_re]; linarith) (by simpa)]
  ring

theorem Continues.star (h : Continues r S a c m) : Continues (fun v => (r v).map star) S a c m := by
  obtain ⟨F, dF, hF⟩ := h
  refine ⟨starRingEnd ℂ ∘ F ∘ starRingEnd ℂ, fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨h1, h2⟩ := dF (starRingEnd ℂ z) (by simpa)
    exact ⟨by simpa using h1.conj_conj, by simpa⟩
  have := (hF (starRingEnd ℂ z) (by simpa)).map (starRingEnd ℂ) continuous_conj
  have e (v : Place K) : starRingEnd ℂ ((ResidueFieldSize v : ℂ) ^ (-starRingEnd ℂ z)) = (ResidueFieldSize v : ℂ) ^ (-z) := by
    simpa using (conj_cpow (ResidueFieldSize v) (-z) (by simp [Real.pi_ne_zero.symm])).symm
  simpa [HasEuler, Function.comp_def, map_multiset_prod, e] using this

theorem Continues.add (h : Continues r₁ S a (a + 1 / 2) m) (h₂ : Bounded r₂ S b) (le : b + 1 / 2 ≤ a)
    (eq : ∀ v ∉ S, r v = r₁ v + r₂ v) : Continues r S a (a + 1 / 2) m := by
  obtain ⟨F, dF, hF⟩ := h
  obtain ⟨G, dG, hG⟩ := h₂.converges
  refine ⟨F * G, fun z hz => ?_, fun z hz => ?_⟩
  · have := dG z (by linarith)
    exact ⟨(dF z hz).1.mul this.1, mul_ne_zero (dF z hz).2 this.2⟩
  have := HasProd.mul (hF z hz) (hG z (by linarith))
  rw [pow_zero, div_one, div_mul_eq_mul_div] at this
  exact this.congr_fun fun v => by rw [eq v v.2, Multiset.map_add, Multiset.prod_add, mul_inv]

def rankin (r₁ r₂ : Place K → Multiset ℂ) (v : Place K) : Multiset ℂ := (r₁ v ×ˢ r₂ v).map fun a => a.1 * star a.2

omit [NumberField K] in
theorem sum_rankin (r₁ r₂ : Place K → Multiset ℂ) (v : Place K) :
    (rankin r₁ r₂ v).sum = (r₁ v).sum * starRingEnd ℂ (r₂ v).sum := by
  unfold rankin
  induction r₁ v using Multiset.induction_on with
  | empty => simp
  | cons α s ih =>
    rw [Multiset.cons_product, Multiset.map_add, Multiset.sum_add, ih]
    simp [add_mul, Multiset.sum_map_mul_left, map_multiset_sum]

theorem Bounded.rankin (h₁ : Bounded r₁ S a) (h₂ : Bounded r₂ S b) : Bounded (rankin r₁ r₂) S (a + b) := by
  obtain ⟨d₁, c₁⟩ := h₁.card_le
  obtain ⟨d₂, c₂⟩ := h₂.card_le
  refine ⟨⟨d₁ * d₂, .of_forall fun v => ?_⟩, fun v hv α hα => ?_⟩
  · simpa [LFunction.rankin] using Nat.mul_le_mul (c₁ v) (c₂ v)
  obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hα
  rw [Multiset.mem_product] at hp
  rw [norm_mul, norm_star, Real.rpow_add (placeNorm_pos₅ v)]
  exact mul_le_mul (h₁.size v hv _ hp.1) (h₂.size v hv _ hp.2) (norm_nonneg _) (by positivity)

theorem norm_prod_le_pow {s : Multiset ℂ} {B : ℝ} (h : ∀ α ∈ s, ‖α‖ ≤ B) : ‖s.prod‖ ≤ B ^ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons α s ih =>
    rw [Multiset.forall_mem_cons] at h
    rw [Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ']
    exact mul_le_mul h.1 (ih h.2) (norm_nonneg _) ((norm_nonneg _).trans h.1)

theorem norm_eq_of_prod {s : Multiset ℂ} {B : ℝ} (h : ∀ α ∈ s, ‖α‖ ≤ B) (eq : ‖s.prod‖ = B ^ s.card) :
    ∀ α ∈ s, ‖α‖ = B := by
  intro α hα
  obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem hα
  rw [Multiset.forall_mem_cons] at h
  rw [Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ'] at eq
  refine h.1.eq_of_not_lt fun lt => ?_
  nlinarith [norm_prod_le_pow h.2, pow_pos ((norm_nonneg _).trans_lt lt) s.card, norm_nonneg α]

end Weights.LFunction
