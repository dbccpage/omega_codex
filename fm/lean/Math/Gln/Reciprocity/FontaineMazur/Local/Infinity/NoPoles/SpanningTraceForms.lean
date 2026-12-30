import Gln.Reciprocity.FontaineMazur.Local.Infinity.NoPoles.Defs
import Gln.Reciprocity.FontaineMazur.Local.Lattice.RepresentationBoxes
import Gln.Reciprocity.FontaineMazur.Local.Lattice.Generation

noncomputable section

open Real NumberField Filter MeasureTheory CatZeroCone EuclideanCone FontaineMazurTheory.Fine FontaineMazurTheory.Boxes FontaineMazurTheory.Traces FontaineMazurTheory.Local.Lattice
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Local.Infinity.NoPoles.BarycentreOrbits

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {Λ : DepthSpace}
  {G : Ground Λ} [Registers G] {T : Tower K Ω G} {B : Base} {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {V : Rep T B ι} {σ : InfinitePlace B.E} {bad : Finset ℕ}

open Scale

theorem bary_datum {W A α : Type} [Fintype W] [Finite A] [Nonempty A] {d : W → Λ} (h : Depth.Apart Finset.univ d)
    (pos : 0 < totalSize d) (s : ℕ) (κ : W → A → α) :
    (bary h fun w => datum G.points s false (G.points.noise (κ w))) = upper G h s κ ∔ G.points.neg A := by
  obtain ⟨m, -, e⟩ := Grading.exists_barycentreData G A h pos 1
  have key {P : Points} (m : Grading.BarycentreData P W A 1) :
      (m.bar fun w => datum P s false (P.noise (κ w))) = (m.bar fun w => (s : ℝ≥0) • P.info (κ w)) ∔ P.neg A := by
    simpa only [one_smul, datum, Points.noise_infoSubWhole_coneAdd_whole] using m.bar_coneAdd (z := fun w => (s : ℝ≥0) • P.info (κ w)) Grading.const_neg
      (by simp only [Points.neg_inner, m.mass_bar, mul_neg, Finset.sum_neg_distrib, le_rfl]) (fun _ => 1) (t := 1) (by simpa using m.total)
  simpa only [e, one_smul, upper] using key m

def constants : Scale ℕ where
  size _ := 0
  size_nonneg _ := le_rfl
  Small f := ∃ c, ∀ i, f i ≤ c
  small_one := ⟨1, fun _ => le_rfl⟩
  add' := fun ⟨a, h⟩ ⟨b, k⟩ => ⟨a + b, fun i => add_le_add (h i) (k i)⟩
  mono' := fun ⟨a, h⟩ k => ⟨a, fun i => (k i).trans (h i)⟩
  max_zero' := fun ⟨a, h⟩ => ⟨max a 0, fun i => max_le_max_right _ (h i)⟩
  sqrt' _ _ := ⟨0, by simp⟩

theorem isDigitSet_zero {I : Type} (S : Scale I) (R : I → Type) [∀ i, CommRing (R i)] :
    IsDigitSet S (M := fun _ => 1) (fun i => ({0} : Set (Digit (R i) 1))) fun _ _ => ⊤ :=
  ⟨⟨fun _ => ⟨0, rfl⟩, _, .rfl, fun _ x => by simp [Subsingleton.elim x.1 x.2]⟩, fun _ =>
    ⟨fun _ _ => 0, fun _ z => ⟨trivial, (Subsingleton.elim 0 (z - 0).2 ▸ zero_mem _ : (z - 0).2 ∈ (_ : AddSubgroup _))⟩,
      fun _ _ _ _ => rfl, ⟨_, .rfl, fun _ _ => rfl⟩, close_of_eq fun _ z => z.2.symm⟩⟩

variable (G B ι) in
theorem exists_spans (e : ℕ) : ∃ c : ℕ, ∀ (n : ℕ) (W : Type) (_ : Fintype W) (d : W → Λ) (h : Depth.Apart Finset.univ d)
    (b : ι × ι → Matrix ι ι (Res B n)) (a : W → Matrix ι ι (Res B n)) (cls : W → ι × ι),
    (∀ m : Matrix ι ι (Res B n), (Ideal.Quotient.mk _ (B.gen ^ e) : Res B n) • m ∈ Submodule.span (Res B n) (Set.range b)) →
    (∀ w, ∃ m : Matrix ι ι (Res B n), a w = b (cls w) + (Ideal.Quotient.mk _ B.gen * Ideal.Quotient.mk _ (B.gen ^ e) : Res B n) • m) →
    IsBalanced d cls (1 + log (Nat.card (Reg ι (Res B n) 1)))⁻¹ →
    dist (upper G h (Fintype.card (ι × ι)) fun w (m : Matrix ι ι (Res B n)) => (a w * m).trace) (G.points.whole _) ^ 2 ≤ c := by
  by_contra! no
  choose n W _ d h b a cls spans near balanced far using no
  obtain ⟨κ, gr⟩ := (isDigitSet_zero constants fun i => Res B (n i)).exists_isGraded G false (ϖ := fun _ => Ideal.Quotient.mk _ B.gen)
    (d := fun _ => Ideal.Quotient.mk _ (B.gen ^ e)) (a := fun i w => (a i w).map fun x => (x, 0)) (cls := cls)
    (fun i => ⟨n i, by rw [← map_pow, Ideal.Quotient.mk_singleton_self]⟩)
    ⟨log (Nat.card (Res B e)), fun i => by
      dsimp only
      rw [← power_eq]
      exact log_natCast_mono (Nat.card_le_card_of_surjective _
        (Ideal.quotientMap_surjective (H := Ideal.le_comap_map) Ideal.Quotient.mk_surjective))⟩
    spans (fun _ _ => (mild_const 0).mono (by simp)) near
  let f i w : Reg ι (Res B (n i)) 1 →+ Res B (n i) := .mk' (fun m => (a i w * m.1).trace) (by simp [mul_add])
  have eq i w : figure false ((a i w).map fun x => (x, 0)) {0} = ((f i w).ker : Set (Reg ι (Res B (n i)) 1)) := by
    have same x y : form ((a i w).map fun x => (x, 0)) x = form ((a i w).map fun x => (x, 0)) y ↔ f i w x = f i w y := by
      simp only [form, dig, Prod.mk.injEq, eq_iff_true_of_subsingleton, and_true, Grading.trace_fst, map_fst_mul]; rfl
    ext z
    simp only [figure, almostPreimage, Set.singleton_sub_singleton, sub_self, Set.mem_singleton_iff, sub_eq_zero, same]
    exact ⟨fun ⟨x, y, e, k⟩ => by simp [← k, e], fun m => ⟨z, 0, by simpa using m, sub_zero z⟩⟩
  have gauge := gr.isGauge
  simp only [eq] at gauge
  obtain ⟨_, ⟨c₁, le₁⟩, close⟩ := (represents_subgroupPointNoise (P := fun _ => G.points) fun j : Σ i, W i => (f j.1 j.2).ker).short
    (gauge.represents (P := fun _ => G.points))
  obtain ⟨_, ⟨c₂, le₂⟩, graded⟩ := gr.graded
  obtain ⟨i, hi⟩ := exists_nat_ge ((Fintype.card (ι × ι) * √c₁ + √c₂) ^ 2)
  refine (far i).not_ge (le_trans (pow_le_pow_left₀ dist_nonneg ?_ 2) hi)
  let r : Matrix ι ι (Res B (n i)) ≃ Reg ι (Res B (n i)) 1 := ⟨(·, 0), (·.1), fun _ => rfl, fun _ => Prod.ext rfl (Subsingleton.elim ..)⟩
  have moved : G.points.relabel r (upper G (h i) (Fintype.card (ι × ι)) fun w m => (a i w * m).trace) =
      upper G (h i) (Fintype.card (ι × ι)) fun w => ⇑(f i w) := by
    rw [upper, upper, relabel_bary]
    refine congrArg (bary (h i)) (funext fun w => ?_)
    rw [(G.points.isConeEmbedding_relabel r).map_smul, Points.relabel_info]; rfl
  rw [← G.points.dist_relabel r, moved, Points.relabel_whole, ← Points.dist_coneAdd_neg, Points.whole_coneAdd_neg, ← bary_datum _ (balanced i).1]
  refine (dist_triangle _ (bary (h i) fun w => datum G.points (Fintype.card (ι × ι)) false (G.points.noise (κ i w))) _).trans
    (add_le_add (dist_bary_le _ (by positivity) fun w => ?_) (le_sqrt_of_sq_le ?_))
  · rw [dist_datum, ← Points.subgroupPointNoise_ker]
    exact mul_le_mul_of_nonneg_left (le_sqrt_of_sq_le ((close ⟨i, w⟩).trans (le₁ i))) (by positivity)
  · rw [← EuclideanCone.norm_def]
    exact (le_add_of_nonneg_right (by positivity)).trans ((graded i _ (h i) (balanced i) _ rfl).trans (by simpa using le₂ i))

variable (V) in
theorem exists_marked : ∃ (Q : Classes K ι) (e : ℕ) (c : ℝ), Q.sub = V.sub.comap T.gal ∧ (∀ k, k ∈ Q.coarse ↔ T.gal k ∈ V.level e) ∧
    (∀ j l, (Q.base j)⁻¹ * Q.base l ∈ Q.coarse → j = l) ∧ ∀ (n : ℕ) {W : Type} [Fintype W] {d : W → Λ} (h : Depth.Apart Finset.univ d)
      {x : K} {k : W → K} {cls : W → ι × ι}, T.gal x ∈ V.sub → (∀ w, (Q.base (cls w))⁻¹ * (x⁻¹ * k w) ∈ Q.coarse) →
      IsBalanced d cls (1 + log (Nat.card (Reg ι (Res B n) 1)))⁻¹ →
      dist (upper G h (Fintype.card (ι × ι)) fun w => ⇑(traceForm V n (k w))) (G.points.whole _) ^ 2 ≤ c := by
  obtain ⟨_, span⟩ := V.span
  obtain ⟨b, e, spans, distinct⟩ := exists_classes span
  choose base hb using fun j => T.surjective_gal (b j)
  obtain ⟨c, hc⟩ := exists_spans G B ι e
  refine ⟨⟨V.sub.comap T.gal, (V.level (e + 1)).toSubgroup.comap T.gal, fun _ h => (V.of_mem h).1,
    fun k h g _ => Subgroup.Normal.conj_mem' inferInstance k h g, base, fun j => by simp [hb], 0⟩, e + 1, c, rfl, fun _ => Iff.rfl,
    fun j l h => distinct j l ?_, fun n W _ d h x k cls hx mem => ?_⟩
  · have h : (b j : Gal(Ω/ℚ))⁻¹ * b l ∈ V.level (e + 1) := by rw [← hb, ← hb, ← map_inv, ← map_mul]; exact h
    rw [← mul_inv_cancel_left (b j : Gal(Ω/ℚ)) (b l), V.adic_mul (b j).2 (V.of_mem h).1, Matrix.map_mul, V.map_eq_one h, mul_one]
  let q : B.Adic →+* Res B n := Ideal.Quotient.mk _
  have smul (a : B.Adic) (m : Matrix ι ι B.Adic) : q.mapMatrix (a • m) = q a • q.mapMatrix m := by ext; simp
  refine hc n W _ d h (fun j => q.mapMatrix (V.adic (T.gal x) * V.adic (b j))) (fun w => q.mapMatrix (V.adic (T.gal (k w)))) cls
    (fun m => ?_) fun w => ?_
  · obtain ⟨Y, rfl⟩ : ∃ Y, q.mapMatrix Y = m := by
      choose Y hY using fun j l => Ideal.Quotient.mk_surjective (m j l)
      exact ⟨.of Y, Matrix.ext hY⟩
    obtain ⟨c, hc⟩ := spans (V.adic (T.gal x)⁻¹ * Y)
    have := congrArg (fun m => q.mapMatrix (V.adic (T.gal x) * m)) hc
    simp only [Finset.mul_sum, mul_smul_comm, map_sum, smul, ← mul_assoc, ← V.adic_mul hx (inv_mem hx), mul_inv_cancel, V.adic_one, one_mul] at this
    exact (Submodule.mem_span_range_iff_exists_fun _).2 ⟨_, this⟩
  · obtain ⟨γ, hγ, eq⟩ : ∃ γ ∈ V.level (e + 1), T.gal (k w) = T.gal x * b (cls w) * γ := ⟨_, mem w, by simp [hb, mul_assoc]⟩
    obtain ⟨Y, hY⟩ : ∃ Y, V.adic γ = 1 + B.gen ^ (e + 1) • Y := by
      choose Y hY using (V.of_mem hγ).2
      exact ⟨.of Y, eq_add_of_sub_eq' (Matrix.ext hY)⟩
    rw [eq, V.adic_mul (mul_mem hx (b _).2) (V.of_mem hγ).1, V.adic_mul hx (b _).2, hY, mul_add, mul_one, mul_smul_comm, map_add, smul, pow_succ', map_mul q]
    exact ⟨_, rfl⟩

omit [Registers G] [Nonempty ι] in
theorem exists_curves (hV : IsWeightZero V σ bad) (c : ℕ) : ∃ a : ℝ, ∀ (h : ℕ) (Y : ℝ), a * (h + 1) ≤ Y → (∀ p ∈ bad, (p : ℝ) ≤ Y) →
    ∃ 𝒞 : T.Curves G (fineGauge V c h), Principle.HasMeasures T.toSites (fineGauge V c h) 𝒞.curve ∧ 𝒞.BoundedBy Y := by
  obtain ⟨a, two, curves⟩ := T.exists_curves
  obtain ⟨d, discr⟩ := hV.discr
  refine ⟨a * (2 + |d| * (c + 1)), fun h Y le small => ?_⟩
  obtain ⟨𝒞, measures, -, bounded⟩ := curves (V.level (c * (h + 1))) (2 ^ h) (.inr hV.conductor)
  refine ⟨𝒞, measures, bounded Y (le_trans ?_ le) fun p m => small p (hV.ramified _ m)⟩
  have h0 := h.cast_nonneg (α := ℝ)
  have l : log (1 + 2 ^ h) ≤ h + 1 := (log_le_log (y := 2 ^ (h + 1)) (by positivity)
    (by rw [pow_succ]; linarith [one_le_pow₀ (n := h) (one_le_two (α := ℝ))])).trans (by rw [log_pow]; push_cast; nlinarith [log_two_lt_d9])
  have k := (discr (c * (h + 1))).trans (mul_le_mul_of_nonneg_right (le_abs_self d) (by positivity))
  rw [mul_assoc]; gcongr
  push_cast at k ⊢
  nlinarith [abs_nonneg d]

theorem exists_tilings (hV : IsWeightZero V σ bad) : ∃ Q : Classes K ι, ∃ t ≥ (0 : ℝ), ∀ᶠ c in atTop, ∀ᶠ a : ℝ in atTop, ∀ (h : ℕ) (Y : ℝ),
    a * (h + 1) ≤ Y → ∃ (𝒞 : T.Curves G (fineGauge V c h)) (τ : Scheme.Tiling Q (fineGauge V c h) (64 * Y ^ 2 + 4)),
      Principle.HasMeasures T.toSites (fineGauge V c h) 𝒞.curve ∧ 𝒞.BoundedBy Y ∧ 1 ≤ log Y ∧ t ≤ log Y ∧
      ∀ n ≤ h, ∀ (x : Pt K) (u l e : ℝ), T.gal x.sheet ∈ V.sub → u + 30 * log Y ≤ x.u → |x.u - l| ≤ e - 2 * log Y →
        IsSpanningTraceSystem V bad n (fineGauge V c h) u l e (τ.probe T.toSites (log Y) x (.central u)) ∧
          |exp t * totalSize (τ.probe T.toSites (log Y) x (.central u)).depth / x.freq - 1| ≤ Y⁻¹ := by
  obtain ⟨Q, e₀, c₀, sub, coarse, distinct, spans⟩ := exists_marked V
  obtain ⟨t, ht, a₀, balanced⟩ := Scheme.exists_balanced T Q coarse distinct
  refine ⟨Q, t, ht, (eventually_ge_atTop e₀).mono fun c hc => ?_⟩
  obtain ⟨a₁, curves⟩ := exists_curves hV c
  filter_upwards [eventually_ge_atTop a₁, eventually_ge_atTop 4, eventually_ge_atTop (4 * (Nat.card ι ^ 2 * B.unit)),
    tendsto_log_atTop.eventually_ge_atTop (1 ⊔ t ⊔ a₀ ⊔ c₀), bad.eventually_all.2 fun p _ => eventually_ge_atTop (p : ℝ)]
    with a ha four card logs small h Y le
  have h0 := h.cast_nonneg (α := ℝ)
  have aY : a ≤ Y := by nlinarith
  have Y0 : 0 < Y := by linarith
  replace logs := logs.trans (log_le_log (by linarith) aY)
  simp only [max_le_iff] at logs
  obtain ⟨⟨⟨l₁, l₂⟩, l₃⟩, l₄⟩ := logs
  replace small p m := (small p m).trans aY
  obtain ⟨𝒞, measures, bounded⟩ := curves h Y (le_trans (by gcongr) le) small
  obtain ⟨τ⟩ := Scheme.nonempty_tiling bounded.doubling
    (fun x lt => (coarse _).2 (V.antitone (hc.trans (Nat.le_mul_of_pos_right _ h.succ_pos)) (of_len_lt lt).1)) distinct
  refine ⟨𝒞, τ, measures, bounded, l₁, l₂, fun n hn x u l e mem far near => ?_⟩
  have half : Y⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ two_pos (by linarith)
  obtain ⟨total, pos, even⟩ := balanced τ (b := log Y) (x := x) (y := .central u) (show u + _ < _ by linarith) (inv_pos.2 Y0) half
    (show u + _ - _ ≤ _ by rw [log_inv]; linarith)
  obtain ⟨lo, hi⟩ := abs_le.1 (total.trans half)
  have k₁ := log_le_log (x := 2⁻¹) (by norm_num) (le_trans (by norm_num) (le_sub_iff_add_le.1 lo))
  have k₂ := log_le_log (y := 2) (by positivity) ((sub_le_iff_le_add.1 hi).trans (by norm_num))
  rw [log_div (by positivity) (by positivity), log_mul (by positivity) pos.ne', Pt.freq, log_exp, log_exp] at k₁ k₂
  rw [log_inv] at k₁
  obtain ⟨n₁, n₂⟩ := abs_le.1 near
  have two := log_two_lt_d9
  have ru w : ((τ.probe T.toSites (log Y) x (.central u)).rep w).u = x.u + (τ.pt w).u + -u := rfl
  refine ⟨⟨fun w => ?_, fun w => by linarith [ru w, (abs_le.1 (τ.abs_u_le w)).1], fun w => ?_, τ.fits _ x _ (by rwa [exp_log Y0]),
    (le_log_iff_exp_le pos).1 (by linarith), abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩, total⟩
  · have : T.gal (τ.pt w).sheet ∈ V.sub := sub.le (by simpa using mul_mem (Q.base_mem (τ.cls w)) (Q.le (τ.cls_mem w)))
    simpa using mul_mem mem this
  · obtain ⟨_, _⟩ := abs_le.1 (τ.abs_u_le w)
    exact abs_le.2 ⟨by linarith [ru w], by linarith [ru w]⟩
  refine (spans n _ mem (cls := τ.cls) (by simpa using τ.cls_mem) ⟨pos, fun j => (even j).trans ?_⟩).trans (by linarith)
  have := B.unit_pos
  rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ Y0 (by positivity), log_card_reg, Nat.cast_one, log_one]
  grw [hn]
  linarith [mul_le_mul_of_nonneg_right card h0]

theorem exists_pow_ge (a : ℝ) : ∃ k : ℕ, ∀ h : ℕ, a * (h + 1) ≤ ((h : ℝ) + 2) ^ k := by
  obtain ⟨k, lt⟩ := pow_unbounded_of_one_lt a one_lt_two
  exact ⟨k + 1, fun h => by grw [lt.le, pow_succ]; gcongr <;> simp⟩

end FontaineMazurTheory.Local.Infinity.NoPoles.BarycentreOrbits
