import Gln.GaussianModel.RankTwo.TameSystems.GaussianFlags.ClassIntegral
import Gln.GaussianModel.RankTwo.TameSystems.GaussianFlags.IteratedSumFiltration

namespace Maass.Gauss
open GaussianFoundations GaussianFoundations.Galois Lin.Sub MeasureTheory Set Filter Topology Varieties

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω (Fin 2)} {X : Ω.Sub Unit} {x y : GaussianFoundations.Flag (Ω.Sub Unit)} {a b Λ : ℝ} {α ξ : V.family.Cl} {d m : ℕ}

theorem integral_ceil (f : ℕ → ℝ) (N : ℕ) : N * ∫ t in (0 : ℝ)..1, f ⌈N * t⌉₊ = ∑ r ∈ .range N, f (r + 1) := by
  have e (r : ℕ) : EqOn (fun _ => f (r + 1)) (fun t : ℝ => f ⌈t⌉₊) (uIoc r (r + 1 : ℕ)) := fun t m =>
    congrArg f ((Nat.ceil_eq_iff r.succ_ne_zero).2 (by simpa using m)).symm
  have := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := Nat.cast) (n := N) fun r _ => intervalIntegrable_const.congr (e r)
  simp only [← intervalIntegral.integral_congr_ae (.of_forall (e _))] at this
  rw [← smul_eq_mul, intervalIntegral.smul_integral_comp_mul_left fun t => f ⌈t⌉₊]
  simpa using this.symm

theorem window_le {f : ℝ → ℝ} {v : ℝ} (h : Flag.Integrates f v) (p : ∀ᵐ t, 0 ≤ f t) (l : a ≤ b) : ∫ t in a..b, f t ≤ v := by
  grw [intervalIntegral.integral_of_le l, setIntegral_le_integral h.integrable p, h.eq]

theorem HasClass.tilt_le (h : HasClass V x ξ) (i) (l : 0 ≤ Λ) : ∀ᵐ t, tiltHt Λ ((V.height i).emb (x t)) ≤ height (V.family.ruling (i - 1)) (x t) :=
  h.subsheaf.mono fun _ s => (tiltHt_le_ht l (s.2 i)).trans (height_ruling s i).ge

theorem HasClass.integrable_tilt (h : HasClass V x ξ) (i) (l : 0 ≤ Λ) : Integrable fun t => tiltHt Λ ((V.height i).emb (x t)) :=
  (h.integrates _).integrable.mono' ((continuous_tilt l).comp_stronglyMeasurable (image _ x h.field).antitone.stronglyMeasurable).aestronglyMeasurable
    ((h.tilt_le i l).mono fun _ h => (Real.norm_of_nonneg (tiltHt_nonneg l _)).trans_le h)

theorem HasClass.exists_rounding (h : HasClass V x ξ) (b : x.LawSupportedIn (Icc 0 1)) (p : 0 < m) : ∃ B : ℕ → Ω.Sub Unit, Antitone B ∧ (∀ k, V.Subsheaf (B k)) ∧
    (∀ k : ℕ, ∃ t ≥ (k / m : ℝ), x t = B k) ∧ m * x.mean - 1 ≤ ∑ k ∈ .range m, rk (B k) ∧
      ∑ k ∈ .range m, height V.family.rulings (B k) ≤ m * V.family.dot V.family.rulings ξ := by
  have w (k : ℕ) : ((k + 1 : ℕ) / m - k / m : ℝ) = (m : ℝ)⁻¹ := by push_cast; ring
  have l (k : ℕ) : (k / m : ℝ) ≤ (k + 1 : ℕ) / m := by gcongr; simp
  have i := h.integrates V.family.rulings
  choose t u v using fun k : ℕ => exists_notMem_null_le_average (μ := volume.restrict (Ioc (k / m : ℝ) ((k + 1 : ℕ) / m)))
    (by rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioc, w]; simp [p.ne']) i.integrable.integrableOn
    (ae_iff.1 ((ae_restrict_mem measurableSet_Ioc).and (ae_restrict_of_ae h.subsheaf)))
  replace u k := not_not.1 (u k)
  refine ⟨fun k => x (t k), antitone_nat_of_succ_le fun k => x.antitone ((u k).1.2.trans (u _).1.1.le), fun k => (u k).2, fun k => ⟨_, (u k).1.1.le, rfl⟩, ?_, ?_⟩
  · have a : Antitone fun t => rk (x (t / m)) := fun _ _ _ => rk_mono (x.antitone (by gcongr))
    have e := (a.antitoneOn _).integral_le_sum (x₀ := 0) (a := m)
    have s := (Finset.sum_range_succ (fun k => rk (x (k / m))) m).symm.trans (Finset.sum_range_succ' ..)
    have r := Finset.sum_le_sum (s := .range m) fun k _ => rk_mono (x.antitone (u k).1.2)
    have n := meanOn_eq b zero_le_one ⊤
    rw [intervalIntegral.integral_comp_div (fun t => rk (x t)) (by positivity)] at e
    simp [p.ne'] at e n
    rw [n]
    linarith [rk_le_one (x ((0 : ℕ) / m)), rk_nonneg (x (m / m))]
  · simp only [setAverage_eq, Real.volume_real_Ioc_of_le (l _), w, inv_inv, smul_eq_mul, ← intervalIntegral.integral_of_le (l _)] at v
    grw [v, ← Finset.mul_sum, intervalIntegral.sum_integral_adjacent_intervals (a := fun k => k / m) fun _ _ => i.integrable.intervalIntegrable,
      window_le i (.of_forall fun _ => height_nonneg (by simp) _) (by gcongr)]

theorem exists_hasClass {Z : ℕ → ℕ → Ω.Sub Unit} {H : ℝ} (b : y.LawSupportedIn (Icc 0 d)) (p : 0 < d) (a : ∀ n, Antitone (Z n)) (s : ∀ n r, V.Subsheaf (Z n r))
    (l : ∀ n r : ℕ, Z n r ≤ y ((r - d) / (n + 1 : ℕ))) (rank : ∀ n : ℕ, (n + 1 : ℕ) * y.mean - d ≤ ∑ r ∈ .range (d * (n + 1)), rk (Z n (r + 1)))
    (deg : ∀ n : ℕ, ∑ r ∈ .range (d * (n + 1)), height V.family.rulings (Z n (r + 1)) ≤ (d * (n + 1) : ℕ) * H) :
    ∃ ξ, HasClass V y ξ ∧ (d * H ≤ V.family.dot V.family.rulings ξ →
      ∀ α, Tendsto (fun n => (∑ r ∈ .range (d * (n + 1)), height α (Z n (r + 1))) / (n + 1)) atTop (𝓝 (V.family.dot α ξ))) := by
  have q : (0 : ℝ) < d := by positivity
  obtain ⟨S, c, o⟩ := exists_sites y
  choose R c' o' using fun p : ℕ × ℕ => Site.exists_large (eventually_on (Z p.1 p.2))
  obtain ⟨u, T, w, m, -, n, t⟩ := V.packings.exists_isUniform (c.union (countable_iUnion c'))
  obtain ⟨G, h⟩ : ∃ G, u.HasIntegral _ G := ⟨_, Label.hasIntegral_of_antitone (antitone_window y q.le) fun _ => t.off_of_disjoint n (On.inl (o _))⟩
  choose F k using show ∀ j, ∃ G, u.HasIntegral (fun t => Z j ⌈(d * (j + 1) : ℕ) * t⌉₊) G from fun j =>
    ⟨_, Label.hasIntegral_of_antitone (fun _ _ _ => a j (by gcongr)) fun _ => t.off_of_disjoint n (On.inr (On.mono (o' (j, _)) (subset_iUnion R _)))⟩
  have g : IsStack V.const y 0 d G := ⟨u, w, m, h⟩
  have f j : V.Subsheaf (F j) := subsheaf_integral (k j) m (fun _ => (s ..).1) (.of_forall fun _ => s ..) fun α =>
    .of_bound (measurable_height (k j).measurable (fun _ => s ..) α).aestronglyMeasurable (∑ r ∈ .Iic (d * (j + 1)), ‖height α (Z j r)‖)
      (w.ae_mem.mono fun t m => Finset.single_le_sum (f := fun r => ‖height α (Z j r)‖) (by simp)
        (Finset.mem_Iic.2 (Nat.ceil_le.2 (mul_le_of_le_one_right (by positivity) m.2.le))))
  have e j (α : V.family.Cl) : ∑ r ∈ .range (d * (j + 1)), height α (Z j (r + 1)) = (d * (j + 1) : ℕ) * height α (F j) := by
    rw [(height_integral (k j) m (fun _ => (s ..).1) (f j) (fun _ _ => (le_total ..).imp (a j ·) (a j ·)) α).2, w.integral_eq, integral_ceil fun r => height α (Z j r)]
  replace deg j : height V.family.rulings (F j) ≤ H := le_of_mul_le_mul_left (e j _ ▸ deg j) (by positivity)
  have lim : Tendsto F atTop (𝓝 G) := tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ => dist_nonneg) (g := fun j : ℕ => 3 * (1 / (j + 1 : ℝ))) (fun j => by
    have x := w.excess_le_of_shift_of_antitone (ε := 1 / (j + 1)) (k j) h (antitone_window y q.le) (by positivity) le_rfl fun t _ _ =>
      (excess_eq_zero₂.2 ((l ..).trans (y.antitone (by grw [← Nat.le_ceil]; push_cast; field_simp; simp [mul_comm, mul_left_comm, mul_assoc])))).le
    have r := rank j
    have z := meanOn_eq b q.le ⊤
    simp only [inf_top_eq, ← g.rk_eq, Flag.meanOn_top] at z
    rw [← integral_ceil fun r => rk (Z j r), ← w.rk_eq (k j), z] at r
    replace r : rk G - rk (F j) ≤ 1 / (j + 1) := (le_div_iff₀ (by positivity)).2 (le_of_mul_le_mul_left (by push_cast at r; linarith) q)
    simp only [dist_eq_excess_add_excess, exc, sup_comm G, Nat.card_unique, Nat.cast_one] at x ⊢
    linarith) (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 3)
  have field : V.field G := (V.field.closed _).mem_of_tendsto lim (.of_forall fun j => (f j).1)
  have sub : V.Subsheaf G := ⟨field, fun i => (bdl_and_height_le_of_approximation (a := H) fun ε e => by
    obtain ⟨j, l⟩ := (Metric.tendsto_nhds.1 lim ε e).exists
    refine ⟨_, (f j).2 i, ((V.height i).emb.toPPoint.dist_le (f j).1 field).trans l.le, ?_⟩
    have := (nef_chern (𝓕 := V.family) fun _ => F j).degree_le_total i |>.trans (deg j)
    rw [(family (f j)).degree_family] at this; linarith).1⟩
  refine ⟨_, g.hasClass q b sub, fun l α => ?_⟩
  rw [map_smul] at l ⊢
  refine ((tendsto_height sub f lim (fun j => (deg j).trans (le_of_mul_le_mul_left l q)) tendsto_const_nhds α).const_mul (d : ℝ)).congr fun j => ?_
  rw [e]; push_cast; field_simp

theorem _root_.Maass.IsStack.hasClass_one (s : IsStack V.const x 0 1 X) (b : x.LawSupportedIn (Icc 0 1)) (f : V.Subsheaf X) : HasClass V x (V.family.chern fun _ => X) := by
  simpa using s.hasClass one_pos b f

theorem window_nonneg (M : ℝ) {ρ : ℝ} (r : 0 ≤ ρ) (d : ℕ) : M - ρ * √d ≤ M + ρ * √d := by linarith [show 0 ≤ ρ * √d by positivity]

theorem _root_.Maass.IsStack.hasClass_copySum (s : IsStack V.const x 0 1 X) (b : x.LawSupportedIn (Icc 0 1)) (f : V.Subsheaf X) (c : IsCopySum x d y) (p : 0 < d) :
    HasClass V y ((d : ℝ) • V.family.chern fun _ => X) := by
  have h := s.hasClass_one b f
  choose B a sub step rank deg using fun n : ℕ => h.exists_rounding b (m := n + 1) n.succ_pos
  have add {α : V.family.Cl} (a : Nef α) : Additive V.Subsheaf (height α) := ⟨by simp, by simp, height_submodular a, fun x y i => (height_modular x y i).le⟩
  have key {d y} (c : IsCopySum x d y) (p : 0 < d) : ∃ ξ, HasClass V y ξ ∧
      ∀ α, Nef α → Tendsto (fun n => d * ((∑ k ∈ .range (n + 1), height α (B n k)) / (n + 1))) atTop (𝓝 (V.family.dot α ξ)) := by
    choose Z u v l e using fun n => c.exists_steps (Flag.lawSupportedIn_Icc_iff.1 b).1 (a n) (sub n) (fun _ => subsheaf_perm) (step n)
    obtain ⟨ξ, k, t⟩ := exists_hasClass (H := height V.family.rulings X) (c.lawSupportedIn_of_isCopySum b) p u v l
      (fun n => by rw [e n rk ⟨rk_bot, by simp, fun _ _ => (rk_sup_add_inf ..).le, fun _ _ _ => (rk_sup_add_inf ..).ge⟩, c.mean]; linarith [mul_le_mul_of_nonneg_left (rank n) d.cast_nonneg])
      fun n => by grw [e n _ (add (by simp)), deg n, Nat.cast_mul, mul_assoc, height]
    refine ⟨ξ, k, fun α a => (t ?_ α).congr fun n => by rw [e _ _ (add a), mul_div_assoc]⟩
    suffices ∀ i, d * ht ((V.height i).emb X) ≤ V.family.degree i ξ by rw [height_rulings f, Fin.sum_univ_two, dot_rulings]; linarith [this 0, this 1]
    refine fun i => Degree.le_of_small (fun ε => V.family.degree i ξ + d * ε) fun ε e => ?_
    obtain ⟨ρ, r, w⟩ := ((eventually_ge_atTop 0).and (s.eventually_window (V.height i) b h.field (f.2 i) e)).exists
    obtain ⟨Λ, l, w⟩ := ((eventually_ge_atTop 0).and w).exists
    have l : 0 ≤ Λ * √d := by positivity
    have := (w d p y c).trans (window_le ⟨k.integrable_tilt i l, rfl⟩ (.of_forall fun _ => tiltHt_nonneg l _) (window_nonneg _ r d))
    grw [integral_mono_ae (k.integrable_tilt i l) (k.integrates _).integrable (k.tilt_le i l), (k.integrates _).eq, dot_ruling, sub_add_cancel] at this
    linarith
  obtain ⟨ξ, k, t⟩ := key c p
  obtain ⟨η, k', t'⟩ := key (d := 1) (y := x) (by simpa using IsCopySum.zero.succ (x := x) 1 ∅ (Flag.isLat_class _).zero (by simp)) one_pos
  have e {α} (a : Nef α) : V.family.dot α ξ = d * V.family.dot α (V.family.chern fun _ => X) := by
    rw [(h.integrates α).unique (k'.integrates α) fun _ => rfl]
    exact tendsto_nhds_unique (t α a) (by simpa using (t' α a).const_mul (d : ℝ))
  refine ⟨k.subsheaf, fun α => (k.integrates α).congr (fun _ => rfl) ?_⟩
  obtain ⟨β, γ, u, v, rfl⟩ := α.exists_sub
  simp [e u, e v, mul_sub]

end Maass.Gauss
