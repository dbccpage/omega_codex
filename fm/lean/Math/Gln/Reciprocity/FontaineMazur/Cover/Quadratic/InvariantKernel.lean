import Gln.Reciprocity.FontaineMazur.Cover.Defs
import Gln.Reciprocity.FontaineMazur.Cover.Divisor
import Gln.Reciprocity.FontaineMazur.WeilPairing.ExplicitFormula

noncomputable section

open MeasureTheory Real Set Filter Topology

namespace FontaineMazurTheory.Cover

variable {K : Type} [Group K] [SheetGroup K] {B : (Pt K → ℝ) → (Pt K → ℝ) → ℝ} {D D' Ψ Ψ' : Pt K → ℝ} {t : ℝ}

structure IsPolar (B : (Pt K → ℝ) → (Pt K → ℝ) → ℝ) : Prop where
  comm : ∀ Ψ D, B Ψ D = B D Ψ
  add_left : ∀ {Ψ Ψ' D}, IsTestDivisor Ψ → IsTestDivisor Ψ' → IsTestDivisor D → B (Ψ + Ψ') D = B Ψ D + B Ψ' D
  smul_left : ∀ {Ψ D} {t : ℝ}, IsTestDivisor Ψ → IsTestDivisor D → 0 ≤ t → B (t • Ψ) D = t * B Ψ D
  bound : ∀ u R, ∃ C > 0, ∀ {τ Ψ D}, 0 < τ → IsTestDivisor Ψ → LivesNear u R Ψ → IsSmall u R τ D → |B Ψ D| ≤ C * τ * deg Ψ
  map_base : ∀ {Ψ c}, IsTestDivisor Ψ → IsTestDivisor (base c : Pt K → ℝ) → B Ψ (base c) = ∫ x, Weil.pairing c x.u * Ψ x
  map_right : ∀ {Ψ D}, IsTestDivisor Ψ → IsTestDivisor D → ∀ k, B (right k Ψ) (right k D) = k.freq * B Ψ D

theorem IsTestDivisor.eventually_isSmall_atTop (h : IsTestDivisor D) : ∀ᶠ R in atTop, IsSmall 0 R R D := by
  obtain ⟨R, -, τ, -, h⟩ := h.exists_isSmall
  filter_upwards [eventually_ge_atTop R, eventually_ge_atTop τ] with _ a b using h.mono a b

theorem Quadratic.uniform_of_tendsto_prod {α X : Type*} [TopologicalSpace X] {l : Filter α} [l.NeBot] {F : α → X → ℝ}
    {f : X → ℝ} (h : ∀ x, Tendsto (fun p => F p.1 p.2) (l ×ˢ 𝓝 x) (𝓝 (f x))) :
    Continuous f ∧ ∀ {C}, IsCompact C → ∀ ε > 0, ∀ᶠ a in l, ∀ x ∈ C, |F a x - f x| ≤ ε := by
  have cont : Continuous f := continuous_iff_continuousAt.2 fun x => (closed_nhds_basis _).tendsto_right_iff.2 fun s hs =>
    (eventually_swap_iff.1 ((h x).eventually_mem hs.1)).curry.mono fun y hy =>
      hs.2.mem_of_tendsto ((h y).comp (tendsto_id.prodMk tendsto_const_nhds)) hy
  refine ⟨cont, fun {C} hC ε hε => ?_⟩
  have : ∀ᶠ p in l ×ˢ 𝓝ˢ C, |F p.1 p.2 - f p.2| ≤ ε := hC.mem_prod_nhdsSet_of_forall fun x _ =>
    ((h x).sub ((cont.tendsto x).comp tendsto_snd)).abs.eventually_le_const (by simpa)
  exact this.curry.mono fun _ h => h.self_of_nhdsSet

theorem Quadratic.eq_of_integral_eq {f g : Pt K → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ Ψ, IsTestDivisor Ψ → ∫ x, f x * Ψ x = ∫ x, g x * Ψ x) (x : Pt K) : f x = g x := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨ψ, test, pos, le⟩ := (frequently_thin_isTestDivisor.and_eventually
    (thin_deg_pos.and (thin_abs_integral_sub_le (hf.sub hg) (isCompact_singleton (x := x)) hε))).exists
  have := le x rfl
  simp only [Pi.sub_apply, sub_mul _ _ (left _ _ _)] at this
  rw [integral_sub ((test.left x).integrable_mul hf) ((test.left x).integrable_mul hg), h _ (test.left x), sub_self,
    zero_sub, abs_neg, abs_mul, abs_of_pos pos] at this
  exact le_of_mul_le_mul_right this pos

theorem IsTestDivisor.eq_zero_of_thin (h : IsTestDivisor Ψ) {φ : (Pt K → ℝ) → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (add : ∀ {A A'}, IsTestDivisor A → IsTestDivisor A' → φ (A + A') = φ A + φ A')
    (bound : ∀ A, IsTestDivisor A → A ≤ Ψ → |φ A| ≤ M * deg A)
    (small : ∀ ε > 0, ∃ᶠ ψ in thin K, IsTestDivisor ψ ∧ ∀ x, 0 < Ψ x → |φ (left x ψ)| ≤ ε * deg ψ) : φ Ψ = 0 := by
  by_contra ne
  obtain ⟨ε, hε, lt⟩ := exists_pos_mul_lt (abs_pos.2 ne) (deg Ψ + M)
  obtain ⟨ψ, ⟨test, small⟩, n, x, le, h₁, h₂, pos⟩ := ((small ε hε).and_eventually (h.isBump.thin_stack hε)).exists
  have sum : ∀ k, IsTestDivisor (∑ i ∈ .range k, left (x i) ψ) := fun k => .sum fun i _ => test.left _
  have key : ∀ k ≤ n, |φ (∑ i ∈ .range k, left (x i) ψ)| ≤ ε * (k * deg ψ) := fun k hk => by
    induction k with
    | zero => simpa using bound 0 .zero h.nonneg
    | succ k ih =>
      grw [Finset.sum_range_succ, add (sum k) (test.left _), abs_add_le, ih (by omega), small _ (pos k hk)]
      push_cast; linarith
  have rest := h.sub (sum n) le
  have h₃ := bound _ rest (sub_le_self _ (sum n).nonneg)
  rw [deg_sub h.integrable (sum n).integrable, deg_sum fun i _ => (test.left _).integrable] at h₃
  simp only [deg_left, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h₃
  have h₄ := (congrArg abs (add rest (sum n))).trans_le (abs_add_le _ _)
  rw [sub_add_cancel] at h₄
  exact lt.not_ge (by linear_combination h₄ + h₃ + key n le_rfl + ε * h₁ + M * h₂)

namespace IsPolar

variable (h : IsPolar B)
include h

theorem add_right (hΨ : IsTestDivisor Ψ) (hD : IsTestDivisor D) (hD' : IsTestDivisor D') :
    B Ψ (D + D') = B Ψ D + B Ψ D' := by simp only [h.comm Ψ, h.add_left hD hD' hΨ]

theorem smul_right (hΨ : IsTestDivisor Ψ) (hD : IsTestDivisor D) (ht : 0 ≤ t) : B Ψ (t • D) = t * B Ψ D := by
  simp only [h.comm Ψ, h.smul_left hD hΨ ht]

theorem add_self (hΨ : IsTestDivisor Ψ) (hD : IsTestDivisor D) : B (Ψ + D) (Ψ + D) = B Ψ Ψ + 2 * B Ψ D + B D D := by
  rw [h.add_left hΨ hD (hΨ.add hD), h.add_right hΨ hΨ hD, h.add_right hD hΨ hD, h.comm D Ψ]; ring

theorem map_central (hD : IsTestDivisor D) (u : ℝ) : B (left (.central u) D) (left (.central u) D) = exp u * B D D := by
  have := h.map_right (hD.left (.central u)) (hD.left (.central u)) (.central u)
  rw [right_central, left_left, Pt.central_neg, inv_mul_cancel, left_one,
    h.smul_left hD (hD.smul (exp_pos u).le) (exp_pos u).le, h.smul_right hD hD (exp_pos u).le] at this
  exact (mul_left_cancel₀ (exp_ne_zero u) this).symm

theorem abs_sub_le (R : ℝ) : ∃ C > 0, ∀ {τ Ψ D D'}, 0 < τ → IsTestDivisor Ψ → LivesNear 0 R Ψ → IsTestDivisor D →
    IsTestDivisor D' → LivesNear 0 R (D - D') → NormLE τ (D - D') → |B Ψ D - B Ψ D'| ≤ C * τ * deg Ψ := by
  obtain ⟨b, -, -, -, -, A, hA, plateau⟩ := exists_base_plateau (K := K) R
  obtain ⟨C, hC, bound⟩ := h.bound 0 (R + 1)
  refine ⟨C * (2 * A + 1), by positivity, fun {τ Ψ D D'} hτ hΨ near hD hD' lives norm => ?_⟩
  have hc := (plateau 0).1.smul hτ.le
  have le := (plateau 0).2 lives norm
  generalize (τ • base (translate 0 b) : Pt K → ℝ) = c at hc le
  have hN : IsSmall 0 (R + 1) (τ * A + τ) (c - (D - D')) := ⟨⟨hc.toIsTest.sub (hD.toIsTest.sub hD'.toIsTest),
    sub_nonneg.2 le⟩, hc.livesNear.sub (lives.mono (by linarith)), hc.normLE.sub norm⟩
  have e := h.add_right hΨ hD hN.toIsTestDivisor
  rw [show D + (c - (D - D')) = D' + c by abel, h.add_right hΨ hD' hc.toIsTestDivisor] at e
  have h₁ := abs_le.1 (bound (by positivity) hΨ (near.mono (by linarith)) hc)
  have h₂ := abs_le.1 (bound (by positivity) hΨ (near.mono (by linarith)) hN)
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem exists_tendsto (hD : IsTestDivisor D) (U : Ultrafilter (Pt K → ℝ))
    (hU : ∀ᶠ ψ : Pt K → ℝ in U, IsTestDivisor ψ ∧ LivesNear 0 1 ψ ∧ 0 < deg ψ) (x₀ : Pt K) :
    ∃ a, Tendsto (fun p => B p.1 (left p.2 D) / deg p.1) (↑U ×ˢ 𝓝 x₀) (𝓝 a) := by
  obtain ⟨R, hR, small⟩ := ((eventually_ge_atTop 1).and (hD.left x₀).eventually_isSmall_atTop).exists
  obtain ⟨C, -, bound⟩ := h.bound 0 R
  obtain ⟨a, -, lim⟩ := (isCompact_closedBall (0 : ℝ) (C * R)).ultrafilter_le_nhds' (U.map fun ψ => B ψ (left x₀ D) / deg ψ)
    (hU.mono fun ψ ⟨test, near, pos⟩ => show _ ∈ Metric.closedBall _ _ by
      rw [mem_closedBall_zero_iff, norm_div, norm_of_nonneg pos.le, div_le_iff₀ pos]
      exact bound (by linarith) test (near.mono hR) small)
  refine ⟨a, (Tendsto.comp (g := fun ψ => B ψ (left x₀ D) / deg ψ) lim tendsto_fst).congr_dist
    (Metric.tendsto_nhds.2 fun ε hε => ?_)⟩
  obtain ⟨C', -, diff⟩ := h.abs_sub_le (R + 1)
  obtain ⟨τ, hτ, lt⟩ := exists_pos_mul_lt hε C'
  filter_upwards [hU.prod_mk ((hD.eventually_normLE_left hτ x₀).and (Metric.closedBall_mem_nhds x₀ one_pos))]
    with ⟨ψ, x⟩ ⟨⟨test, near, pos⟩, size, close⟩
  have lives := (small.livesNear.left (x * x₀⁻¹)).recentre 0
  simp only [left_left, inv_mul_cancel_right, Pt.mul_u, Pt.inv_u, add_zero, sub_zero, ← sub_eq_add_neg] at lives
  have := diff hτ test (near.mono (by linarith)) (hD.left x) (hD.left x₀)
    ((lives.mono (by linarith [(x.abs_u_sub_le x₀).trans close])).sub (small.livesNear.mono (by linarith))) size
  refine lt.trans_le' ?_
  simp only [Function.comp_apply, Real.dist_eq, sub_zero, abs_abs]
  rwa [abs_sub_comm, ← sub_div, abs_div, abs_of_pos pos, div_le_iff₀ pos]

variable (map_left : ∀ {Ψ D}, IsTestDivisor Ψ → IsTestDivisor D → ∀ k, B (left k Ψ) (left k D) = k.freq * B Ψ D)
include map_left

theorem exists_kernel (hD : IsTestDivisor D) :
    ∃ f : Pt K → ℝ, Continuous f ∧ ∀ Ψ, IsTestDivisor Ψ → ∫ x, f x * Ψ x = B Ψ D := by
  obtain ⟨U, le⟩ := exists_ultrafilter_iff.2 (frequently_iff_neBot.1 (frequently_thin_isTestDivisor (K := K)))
  obtain ⟨le, test⟩ := le_inf_iff.1 le
  replace test : ∀ᶠ ψ : Pt K → ℝ in U, IsTestDivisor ψ := le_principal_iff.1 test
  choose g lim using h.exists_tendsto hD U (test.and (le ((thin_livesNear one_pos).and thin_deg_pos)))
  obtain ⟨f, lim⟩ : ∃ f : Pt K → ℝ, ∀ x,
      Tendsto (fun p => B (left p.2 p.1) D / deg p.1) (U.toFilter ×ˢ 𝓝 x) (𝓝 (f x)) :=
    ⟨fun x => x.freq * g x⁻¹, fun x => (((Pt.continuous_frequency.tendsto x).comp tendsto_snd).mul ((lim x⁻¹).comp
      (tendsto_id.prodMap (tendsto_inv x)))).congr' ((test.prod_inl _).mono fun p hp => by
        simp [← mul_div_assoc, ← map_left hp (hD.left p.2⁻¹)])⟩
  obtain ⟨cont, unif⟩ := Quadratic.uniform_of_tendsto_prod (F := fun ψ x => B (left x ψ) D / deg ψ) lim
  refine ⟨f, cont, fun Ψ hΨ => sub_eq_zero.1 ?_⟩
  obtain ⟨R, hR, sD, sΨ⟩ := ((eventually_gt_atTop 0).and (hD.eventually_isSmall_atTop.and hΨ.eventually_isSmall_atTop)).exists
  obtain ⟨C, hC, bound⟩ := h.bound 0 R
  obtain ⟨M, hM⟩ := hΨ.hasCompactSupport.isCompact.exists_bound_of_continuousOn cont.continuousOn
  refine hΨ.eq_zero_of_thin (φ := fun Ψ => (∫ x, f x * Ψ x) - B Ψ D) (M := |M| + C * R) (by positivity)
    (fun hA hA' => ?_) (fun A hA le => ?_) fun ε hε => Frequently.filter_mono (Eventually.frequently ?_) le
  · simp only [Pi.add_apply, mul_add, integral_add (hA.integrable_mul cont) (hA'.integrable_mul cont), h.add_left hA hA' hD]
    ring
  · have b := fun x (hx : 0 < A x) => abs_le.1 ((hM x (subset_tsupport _ (hx.trans_le (le x)).ne')).trans (le_abs_self M))
    have h₁ := hA.isDivisor.integral_mul_le (hA.integrable_mul cont) fun x hx => (b x hx).2
    have h₂ := hA.isDivisor.le_integral_mul (hA.integrable_mul cont) fun x hx => (b x hx).1
    have h₃ := abs_le.1 (bound hR hA (sΨ.livesNear.of_le hA.nonneg le) sD)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · filter_upwards [test, le thin_deg_pos, unif hΨ.hasCompactSupport _ (half_pos hε),
      le (thin_abs_integral_sub_le cont hΨ.hasCompactSupport (half_pos hε))] with ψ test pos h₁ h₂
    refine ⟨test, fun x hx => ?_⟩
    replace h₁ := h₁ x (subset_tsupport _ hx.ne')
    replace h₂ := abs_le.1 (h₂ x (subset_tsupport _ hx.ne'))
    rw [div_sub' pos.ne', abs_div, abs_of_pos pos, div_le_iff₀ pos, abs_le] at h₁
    exact abs_le.2 ⟨by linarith, by linarith⟩

theorem exists_form : ∃ Q : Form K, ∀ Ψ D, IsTestDivisor Ψ → IsTestDivisor D → Q.prod D Ψ = B Ψ D := by
  have split : ∀ {D : Pt K → ℝ}, IsTest D → ∃ A A', IsTestDivisor A ∧ IsTestDivisor A' ∧ D = A - A' := fun {D} hD => by
    obtain ⟨c, hc, h0, le⟩ := hD.exists_abs_le_base
    exact ⟨base c, base c - D, isTestDivisor_base hc h0,
      ⟨(isTest_base hc).sub hD, sub_nonneg.2 fun x => (le_abs_self _).trans (le x)⟩, by abel⟩
  have : ∀ D : Pt K → ℝ, ∃ f : Pt K → ℝ, Continuous f ∧ ∀ {A A' Ψ}, IsTestDivisor A → IsTestDivisor A' → IsTestDivisor Ψ →
      D = A - A' → ∫ x, f x * Ψ x = B Ψ A - B Ψ A' := fun D => by
    by_cases hD : IsTest D
    · obtain ⟨F, F', hF, hF', rfl⟩ := split hD
      obtain ⟨f, hf, ef⟩ := h.exists_kernel map_left hF
      obtain ⟨g, hg, eg⟩ := h.exists_kernel map_left hF'
      refine ⟨f - g, hf.sub hg, fun hA hA' hΨ e => ?_⟩
      simp only [Pi.sub_apply, sub_mul]
      rw [integral_sub (hΨ.integrable_mul hf) (hΨ.integrable_mul hg), ef _ hΨ, eg _ hΨ, sub_eq_sub_iff_add_eq_add,
        ← h.add_right hΨ hF hA', ← h.add_right hΨ hA hF', sub_eq_sub_iff_add_eq_add.1 e]
    · exact ⟨0, continuous_zero, fun hA hA' _ e => (hD (e ▸ hA.toIsTest.sub hA'.toIsTest)).elim⟩
  choose Q cont eq using this
  refine ⟨⟨Q, fun hD hD' => ?_, fun hD a => ?_, fun _ => cont _, fun hD k => ?_, fun hD k => ?_, fun hD hD' => ?_,
    fun {c} hc => ?_⟩, fun Ψ D hΨ hD => (eq D (hD.add hD) hD hΨ (by abel)).trans (by rw [h.add_right hΨ hD hD]; ring)⟩
  · obtain ⟨A, A', hA, hA', rfl⟩ := split hD
    obtain ⟨F, F', hF, hF', rfl⟩ := split hD'
    refine Quadratic.eq_of_integral_eq (cont _) (by fun_prop) fun Ψ hΨ => ?_
    simp only [add_mul]
    rw [integral_add (hΨ.integrable_mul (cont _)) (hΨ.integrable_mul (cont _)), eq _ hA hA' hΨ rfl, eq _ hF hF' hΨ rfl,
      eq _ (hA.add hF) (hA'.add hF') hΨ (by abel), h.add_right hΨ hA hF, h.add_right hΨ hA' hF']
    ring
  · obtain ⟨A, A', hA, hA', rfl⟩ := split hD
    refine Quadratic.eq_of_integral_eq (cont _) (by fun_prop) fun Ψ hΨ => ?_
    simp only [mul_assoc, integral_const_mul, eq _ hA hA' hΨ rfl]
    rcases le_total 0 a with ha | ha
    · rw [eq _ (hA.smul ha) (hA'.smul ha) hΨ (by module), h.smul_right hΨ hA ha, h.smul_right hΨ hA' ha]; ring
    · rw [← neg_nonneg] at ha
      rw [eq _ (hA'.smul ha) (hA.smul ha) hΨ (by module), h.smul_right hΨ hA ha, h.smul_right hΨ hA' ha]; ring
  · obtain ⟨A, A', hA, hA', rfl⟩ := split hD
    refine Quadratic.eq_of_integral_eq (by fun_prop) (by fun_prop) fun Ψ hΨ => ?_
    have := eq _ (hA.left k) (hA'.left k) (hΨ.left k) (left_sub ..)
    rw [← integral_mul_left_eq_self _ k, map_left hΨ hA, map_left hΨ hA'] at this
    simpa only [mul_assoc, integral_const_mul, eq _ hA hA' hΨ rfl, mul_sub, left_apply, inv_mul_cancel_left] using this
  · obtain ⟨A, A', hA, hA', rfl⟩ := split hD
    suffices ∀ x, Q (right k (A - A')) (x * k⁻¹) = Q (A - A') x from fun x => by simpa using this (x * k)
    refine Quadratic.eq_of_integral_eq (by fun_prop) (by fun_prop) fun Ψ hΨ => mul_left_cancel₀ k.frequency_pos₂.ne' ?_
    have := eq _ (hA.right k) (hA'.right k) (hΨ.right k) (right_sub ..)
    rw [← integral_mul_right_eq_self _ k⁻¹, h.map_right hΨ hA, h.map_right hΨ hA'] at this
    simpa only [mul_left_comm _ k.freq, integral_const_mul, eq _ hA hA' hΨ rfl, mul_sub, right_apply,
      inv_mul_cancel_right] using this
  · obtain ⟨A, A', hA, hA', rfl⟩ := split hD
    obtain ⟨F, F', hF, hF', rfl⟩ := split hD'
    simp only [Pi.sub_apply, mul_sub]
    rw [integral_sub (hF.integrable_mul (cont _)) (hF'.integrable_mul (cont _)),
      integral_sub (hA.integrable_mul (cont _)) (hA'.integrable_mul (cont _)), eq _ hA hA' hF rfl, eq _ hA hA' hF' rfl,
      eq _ hF hF' hA rfl, eq _ hF hF' hA' rfl, h.comm F, h.comm F, h.comm F', h.comm F']
    ring
  · obtain ⟨b, hb, h0, le⟩ := (isTest_base (K := K) hc).exists_abs_le_base
    have hA := isTestDivisor_base (K := K) hb h0
    have hA' := isTestDivisor_base (K := K) (hb.sub hc) (sub_nonneg.2 fun u => (le_abs_self _).trans (le ⟨u, 1⟩))
    have c₁ := hb.isSmooth.continuous_pairing
    have c₂ := hc.isSmooth.continuous_pairing
    refine Quadratic.eq_of_integral_eq (cont _) (by fun_prop) fun Ψ hΨ => ?_
    rw [eq _ hA hA' hΨ (by rw [base_sub]; abel), h.map_base hΨ hA, h.map_base hΨ hA']
    simp only [Weil.pairing_sub hb.isSmooth hc.isSmooth, sub_mul]
    rw [integral_sub (hΨ.integrable_mul (by fun_prop)) (hΨ.integrable_mul (by fun_prop)), sub_sub_cancel]

end IsPolar

end FontaineMazurTheory.Cover
