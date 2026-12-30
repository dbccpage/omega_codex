import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.FrobeniusIdentity.LocalRecurrences
import Gln.GaussianModel.Foundations.SlidingFunctions.Purity.Exponential

noncomputable section
namespace AutomorphicGLn.Converse.Frobenius
open Finset Filter Topology Polynomial MeasureTheory

variable {K : ℕ} {g f h : ℝ → ℂ} {ρ : ℝ} {α : ℂ}

theorem tendsto_Fr {ι A T : Type*} [LinearOrder ι] [AddCommMonoid A] {L : Filter T} {z : T → A → ℂ} {w : A → ℂ}
    {s : Finset ι} {x : ι → A} (H : ∀ c : Finset ι, c.Nonempty → Tendsto (z · (∑ i ∈ c, x i)) L (𝓝 (w (∑ i ∈ c, x i)))) :
    Tendsto (fun t => Fr (z t) s x) L (𝓝 (Fr w s x)) := by
  simp only [Fr_eq_sum]
  exact tendsto_finsetSum _ fun P hP => (tendsto_list_prod _ fun c hc => H c ((isPartition hP).nonempty c hc)).const_mul _

theorem Fr_pow_mul (t : ℂ) (z : ℕ → ℂ) :
    (Fr (fun m => t ^ m * z m) univ fun _ : Fin K => 1) = t ^ K * Fr z univ fun _ : Fin K => 1 := by
  simpa using Fr_scale z univ (fun _ : Fin K => 1) (pow_zero t) (pow_add t)

theorem Fr_indicator {ι : Type*} [LinearOrder ι] (s : Finset ι) {x : ι → ℕ} (hx : ∀ i, 0 < x i) :
    Fr (fun m => if m = 1 then (1 : ℂ) else 0) s x = ∏ i ∈ s, if x i = 1 then 1 else 0 := by
  induction s using Finset.induction_on_max generalizing x with
  | empty => simp
  | insert a s h ih =>
    rw [Fr_insert _ _ h, ih hx, prod_insert (notMem_of_lt h), sum_eq_zero fun i hi => ?_, sub_zero]
    exact (ih fun j => by simp [hx j]).trans (prod_eq_zero hi (by have := hx i; have := hx a; simp; omega))

theorem norm_first_le (hK : 0 < K) {z : ℕ → ℂ} {B r : ℝ} (hB : 1 ≤ B) (hr : 1 ≤ r)
    (H : ∀ m ≤ K, 2 ≤ m → ‖z m‖ ≤ B * r ^ m) (small : ‖Fr z univ fun _ : Fin K => 1‖ ≤ B) :
    ‖z 1‖ ≤ (K * K.factorial + 1) * (B * r) := by
  obtain le | lt := le_or_gt ‖z 1‖ (B * r)
  · exact le.trans (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_left (by positivity)))
  have pos : 0 < ‖z 1‖ := lt_trans (by positivity) lt
  have one : B * r / ‖z 1‖ ≤ 1 := (div_le_one pos).2 lt.le
  have key {m : ℕ} {w : ℂ} (hm : m ≠ 0) (hw : ‖w‖ ≤ B * r ^ m) : ‖(z 1)⁻¹ ^ m * w‖ ≤ B * r / ‖z 1‖ := calc
    _ ≤ B * (r / ‖z 1‖) ^ m := by grw [norm_mul, hw, norm_pow, norm_inv]; exact le_of_eq (by ring)
    _ ≤ _ := by grw [pow_le_of_le_one (by positivity) ((div_le_one pos).2 (by nlinarith)) hm, mul_div_assoc]
  have := norm_Fr_sub_le (s := univ) (x := fun _ : Fin K => 1) (g := fun m => if m = 1 then 1 else 0)
    (g' := fun m => (z 1)⁻¹ ^ m * z m) (δ := B * r / ‖z 1‖) le_rfl (by positivity) fun c _ ne => by
      rw [← card_eq_sum_ones]
      split_ifs with e
      · simpa [e, norm_pos_iff.1 pos] using by positivity
      · have := key ne.card_pos.ne' (H #c (by simpa using c.card_le_univ) (by have := ne.card_pos; omega))
        exact ⟨by simp, this.trans one, by rwa [zero_sub, norm_neg]⟩
  rw [Fr_pow_mul, Fr_indicator _ fun _ => one_pos] at this
  have := norm_add_le_of_le this (key hK.ne' (small.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hr))))
  rw [← one_le_div pos, mul_div_assoc, add_one_mul]; simpa using this

theorem mem_slow_of_eventually (pos : 0 < ρ) (H : ∀ l, trunc l f ∈ slow ρ) {c : ℝ} (H' : ∀ᶠ x in atTop, ‖f x‖ ≤ c * ρ ^ x) :
    f ∈ slow ρ := by
  obtain ⟨l, H'⟩ := eventually_atTop.1 H'
  obtain ⟨c', H⟩ := H l
  refine ⟨max c c', fun x => ?_⟩
  obtain lt | ge := lt_or_ge x l
  · grw [← le_max_right]; simpa only [trunc_apply, lt, ↓reduceIte] using H x
  · grw [← le_max_left, H' x ge]

def kills (pos : 0 < ρ) (g : ℝ → ℂ) : Ideal TranslationCombination where
  carrier := {a | act a g ∈ slow ρ}
  zero_mem' := by simp
  add_mem' a b := by simpa using (slow ρ).add_mem a b
  smul_mem' a _ b := by simpa using act_mem pos b a

theorem mem_kills {pos : 0 < ρ} {a : TranslationCombination} : a ∈ kills pos g ↔ act a g ∈ slow ρ := .rfl

theorem IsStable.isRadical (H : IsStable K g) (hK : 0 < K) (hρ : 1 < ρ) (hg : g ∈ early ρ) :
    (kills (one_pos.trans hρ) g).IsRadical := by
  have pos := one_pos.trans hρ
  refine (Ideal.isRadical_iff_pow_one_lt 2 one_lt_two).2 fun a ha => ?_
  obtain ⟨B₀, H⟩ := H.diagonal a
  have : ∀ᶠ B in atTop, ∀ m ∈ Icc 2 K, Bd ρ B (act (a ^ m) g) := (eventually_all_finset _).2 fun m hm =>
    let ⟨c, h⟩ := mem_kills.1 (Ideal.pow_mem_of_pow_mem _ ha (mem_Icc.1 hm).1)
    (eventually_ge_atTop c).mono fun _ => h.mono pos
  obtain ⟨B, bd, one, big⟩ := (this.and ((eventually_ge_atTop 1).and (eventually_ge_atTop B₀))).exists
  refine mem_slow_of_eventually pos (trunc_act_mem pos hg a) (c := (K * K.factorial + 1) * B) ?_
  filter_upwards [H, eventually_ge_atTop 0] with x H hx
  simpa [mul_assoc] using norm_first_le hK one (Real.one_le_rpow hρ.le hx) (fun m h h' =>
    (bd m (mem_Icc.2 ⟨h', h⟩) (m * x)).trans_eq (by rw [mul_comm _ x, Real.rpow_mul_natCast pos.le])) (H.trans big)

theorem exists_eq_exp (meas : Measurable h) (hρ : 0 < ρ) (loc : ∀ l, trunc l h ∈ slow ρ) (ne : h 0 ≠ 0)
    (mul : ∀ x y, h (x + y) * h 0 = h y * h x) : ∃ s : ℂ, ∀ x : ℝ, h x = h 0 * Complex.exp (-s * x) := by
  have li : LocallyIntegrable h := fun x => by
    obtain ⟨c, b⟩ := loc (x + 1)
    refine ⟨Set.Ioo (x - 1) (x + 1), Ioo_mem_nhds (by simp) (by simp), Integrable.mono' (g := fun x => c * ρ ^ x)
      (((Real.continuous_const_rpow hρ.ne').const_mul c).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
      meas.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioo fun y hy => ?_)⟩
    simpa only [trunc_apply, hy.2, ↓reduceIte] using b y
  have ii (a b : ℝ) : IntervalIntegrable h volume a b := (li.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  let G (t : ℝ) := ∫ y in (0 : ℝ)..t, h y
  have cG : Continuous G := intervalIntegral.continuous_primitive ii 0
  obtain ⟨e, he⟩ : ∃ e, G e ≠ 0 := by
    by_contra! zero
    obtain ⟨x, hx⟩ := (_root_.LocallyIntegrable.ae_hasDerivAt_integral li).exists
    have := (hx 0).unique ((hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq (.of_forall zero))
    simpa [this, ne] using mul x (-x)
  have eq (t) : h t / h 0 = (G (e + t) - G t) / G e := by
    have := congrArg (· * h 0) (intervalIntegral.integral_comp_add_right (a := 0) (b := e) h t)
    beta_reduce at this
    rw [← intervalIntegral.integral_mul_const] at this
    rw [div_eq_div_iff ne he, intervalIntegral.integral_interval_sub_left (ii ..) (ii ..)]
    simpa only [mul, intervalIntegral.integral_const_mul, zero_add] using this
  obtain ⟨s, hs⟩ := GaussianFoundations.SlidingFunctions.Rankin.exists_eq_exp (f := fun t => h t / h 0) (by simp only [eq]; fun_prop) (div_self ne)
    fun x y => by field_simp; linear_combination mul x y
  exact ⟨-s, fun x => by rw [neg_neg, ← hs]; exact (mul_div_cancel₀ _ ne).symm⟩

theorem add_natCast_eq (H : ∀ x, h (x + 1) = α * h x) (x : ℝ) (l : ℕ) : h (x + l) = α ^ l * h x := by
  induction l with
  | zero => simp
  | succ l ih => rw [Nat.cast_succ, ← add_assoc, H, ih]; ring

theorem eq_zero_of_decay (lt : ‖α‖ < ρ) (H : ∀ x, h (x + 1) = α * h x) (loc : trunc 1 h ∈ slow ρ) : h 0 = 0 := by
  have pos := (norm_nonneg _).trans_lt lt
  obtain ⟨c, b⟩ := loc
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one pos).2 lt)).const_mul c
  refine norm_le_zero_iff.1 ((ge_of_tendsto' this fun l => ?_).trans_eq (mul_zero c))
  have b := b (-l)
  simp only [trunc_apply, show -(l : ℝ) < 1 from lt_of_le_of_lt (by simp) one_pos, ↓reduceIte] at b
  grw [← neg_add_cancel (l : ℝ), add_natCast_eq H, norm_mul, b, Real.rpow_neg pos.le, Real.rpow_natCast, norm_pow]
  exact le_of_eq (by rw [div_pow]; ring)

theorem tendsto_leading (pos : 0 < ρ) (lt : ρ < ‖α‖) (H : ∀ x, h (x + 1) = α * h x) (near : f - h ∈ slow ρ) (x : ℝ) :
    Tendsto (fun l : ℕ => α⁻¹ ^ l * f (x + l)) atTop (𝓝 (h x)) := by
  obtain ⟨c, b⟩ := near
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one (pos.trans lt)).2 lt)).const_mul (c * ρ ^ x)
  rw [mul_zero] at this
  refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun l => ?_) this)
  have e : α⁻¹ ^ l * f (x + l) - h x = α⁻¹ ^ l * (f - h) (x + l) := by
    simp [mul_sub, add_natCast_eq H, norm_pos_iff.1 (pos.trans lt)]
  grw [e, norm_mul, b _, Real.rpow_add_natCast pos.ne', norm_pow, norm_inv]
  exact le_of_eq (by ring)

theorem IsStable.piece (H : IsStable K g) (hK : 0 < K) (hρ : 1 < ρ) (hg : g ∈ early ρ) (meas : Measurable g) {P : ℂ[X]}
    (hP : op P g ∈ slow ρ) (avoid : ∀ α, P.eval α = 0 → ‖α‖ ≠ ρ) {e : TranslationCombination}
    (idem : ∀ m ≠ 0, act (e ^ m) g - act e g ∈ slow ρ) (eigen : ∀ b, ∃ c : ℂ, act b (act e g) - c • act e g ∈ slow ρ) :
    ∃ (m : ℕ) (s : ℂ), act e g - (fun x : ℝ => m * Complex.exp (-s * x)) ∈ slow ρ := by
  have pos := one_pos.trans hρ
  by_cases small : act e g ∈ slow ρ
  · exact ⟨0, 0, by simpa [← Pi.zero_def] using small⟩
  obtain ⟨α, hα⟩ : ∃ α, op (X - C α) (act e g) ∈ slow ρ := by simpa using eigen (δ 1)
  have ne : ‖α‖ ≠ ρ := avoid α <| not_not.1 fun ne => small <| by
    obtain ⟨Q, hQ⟩ := X_sub_C_dvd_sub_C_eval (a := α) (p := P)
    rw [← Submodule.smul_mem_iff _ ne, ← op_C, ← sub_sub_cancel P (C _), hQ, map_sub, mul_comm, LinearMap.sub_apply, op_mul]
    refine sub_mem ?_ (act_mem pos hα _)
    simpa only [op, AlgHom.comp_apply, ← act_mul, mul_comm] using act_mem pos hP e
  have I := inverts_linear pos ne
  obtain ⟨h, near, exact⟩ : ∃ h, act e g - h ∈ slow ρ ∧ ∀ x, h (x + 1) = α * h x :=
    let ⟨n, m, eq⟩ := I.onto _ hα
    ⟨act e g - n, by simpa, fun x => by rw [← sub_eq_zero, ← op_linear, LinearMap.map_sub, eq, sub_self]; rfl⟩
  have loc (l) : trunc l h ∈ slow ρ := by
    rw [← sub_sub_cancel (act e g) h, map_sub]
    refine sub_mem (trunc_act_mem pos hg e l) (Exists.imp (fun c b x => le_trans ?_ (b x)) near)
    rw [trunc_apply]; split_ifs <;> simp
  have mul (x y) : h (x + y) * h 0 = h y * h x := by
    obtain ⟨c, hc⟩ := eigen (δ y)
    have m : act (δ y) h - c • h ∈ slow ρ := by
      convert sub_mem hc (sub_mem (act_mem pos near (δ y)) (Submodule.smul_mem _ c near)) using 1
      rw [map_sub, smul_sub]; abel
    have := I.bound (c := 0) m fun x => by rw [op_linear]; simp [add_right_comm x 1, exact]; ring
    have e (x) : h (x + y) = c * h x := by simpa [sub_eq_zero] using this x
    rw [e, ← zero_add y, e]; ring
  have nz : h 0 ≠ 0 := fun zero => small <| by
    simpa [show h = 0 from funext fun x => by simpa [zero] using mul x x] using near
  have lt : ρ < ‖α‖ := ne.lt_or_gt.resolve_left fun lt => nz (eq_zero_of_decay lt exact (loc 1))
  obtain ⟨s, hs⟩ := exists_eq_exp (measurable_of_tendsto_metrizable (fun l => by have := measurable_act meas e; fun_prop)
    (tendsto_pi_nhds.2 (tendsto_leading pos lt exact near))) pos loc nz mul
  obtain ⟨B, H⟩ := H.diagonal e
  have lim := tendsto_Fr (L := atTop) (z := fun l m : ℕ => (α⁻¹ ^ l) ^ m * act (e ^ m) g (m * l)) (w := fun _ => h 0)
    (s := univ) (x := fun _ : Fin K => 1) fun c ne => by
      rw [← card_eq_sum_ones]
      have m := add_mem (idem _ ne.card_pos.ne') near
      rw [sub_add_sub_cancel] at m
      exact ((tendsto_leading pos lt exact m 0).comp (tendsto_id.const_mul_atTop' ne.card_pos)).congr fun l => by
        simp only [Function.comp, id, zero_add, Nat.cast_mul, pow_mul']
  simp only [Fr_pow_mul, Fr_const] at lim
  have zero := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := α⁻¹)
    (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ (hρ.trans lt))).pow K
  rw [zero_pow hK.ne'] at zero
  obtain ⟨m, -, hm⟩ := prod_eq_zero_iff.1 (tendsto_nhds_unique lim
    (zero.zero_mul_isBoundedUnder_le ⟨B, eventually_map.2 (tendsto_natCast_atTop_atTop.eventually H)⟩))
  exact ⟨m, s, by simpa only [← sub_eq_zero.1 hm, ← hs] using near⟩

theorem exists_idempotents (Q : Type) [CommRing Q] [Algebra ℂ Q] [Module.Finite ℂ Q] [IsReduced Q] :
    ∃ (T : Type) (_ : Fintype T) (e : T → Q), ∑ i, e i = 1 ∧ ∀ i, IsIdempotentElem (e i) ∧ ∀ b, ∃ c : ℂ, b * e i = c • e i := by
  classical
  have : IsArtinianRing Q := .of_finite ℂ Q
  have := Fintype.ofFinite (MaximalSpectrum Q)
  let φ := (IsArtinianRing.equivPi Q).restrictScalars ℂ
  refine ⟨_, this, fun i => φ.symm (Pi.single i 1), ?_, fun i => ⟨.map (by simp [IsIdempotentElem, ← Pi.single_mul]) _, fun b => ?_⟩⟩
  · rw [← map_sum, univ_sum_single]; exact map_one _
  obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ)).2 (φ b i)
  refine ⟨c, φ.injective ?_⟩
  rw [map_mul, map_smul, φ.apply_symm_apply, ← Pi.single_mul_right, ← Pi.single_smul, ← hc, Algebra.smul_def]

theorem IsStable.exponentials (H : IsStable K g) (hK : 0 < K) (hg : ∀ ρ > 1, g ∈ early ρ) (meas : Measurable g)
    {ρ' : ℝ} (hρ' : 1 < ρ') :
    ∃ ρ ∈ Set.Ioo 1 ρ', ∃ l : Multiset ℂ, (fun x : ℝ => g x - (l.map fun s => Complex.exp (-s * x)).sum) ∈ slow ρ := by
  obtain ⟨ρ, hρ, ⟨P, hP, avoid⟩, dep⟩ := (H.thin hK).dependent hg hρ'
  let I := kills (one_pos.trans hρ.1) g
  let π := Ideal.Quotient.mkₐ ℂ I
  have ker {a b} (h : π a = π b) : act a g - act b g ∈ slow ρ := by simpa using mem_kills.1 (Ideal.Quotient.eq.1 h)
  choose lift hl using show Function.Surjective π from Ideal.Quotient.mkₐ_surjective ℂ I
  have : IsReduced (TranslationCombination ⧸ I) := (Ideal.isRadical_iff_quotient_reduced I).1 (H.isRadical hK hρ.1 (hg ρ hρ.1))
  have : Module.Finite ℂ (TranslationCombination ⧸ I) := Module.rank_lt_aleph0_iff.1 <| not_le.1 fun le => by
    obtain ⟨v, ind⟩ := exists_linearIndependent_of_le_rank ((Cardinal.natCast_le_aleph0 (n := K)).trans le)
    obtain ⟨p, hp, m⟩ := dep fun j => lift (v j)
    have zero : π (∑ j, p j • lift (v j)) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 m
    simp only [map_sum, map_smul, hl] at zero
    simp [show p = 0 from funext (Fintype.linearIndependent_iff.1 ind p zero)] at hp
  obtain ⟨T, _, e, total, he⟩ := exists_idempotents (TranslationCombination ⧸ I)
  choose m s near using fun i => H.piece hK hρ.1 (hg ρ hρ.1) meas hP avoid (e := lift (e i))
    (fun m hm => ker (by rw [map_pow, hl, (he i).1.pow_eq hm])) fun b => ((he i).2 (π b)).imp fun c hc => by
      simpa using ker (a := b * lift (e i)) (b := c • lift (e i)) (by rw [map_mul, map_smul, hl, hc])
  refine ⟨ρ, hρ, univ.val.bind fun i => .replicate (m i) (s i), ?_⟩
  convert add_mem (ker (a := 1) (b := ∑ i, lift (e i)) (by simp only [map_sum, hl, total, map_one]))
    (sum_mem fun i (_ : i ∈ univ) => near i) using 1
  ext x; simp [Multiset.map_bind]

end AutomorphicGLn.Converse.Frobenius
