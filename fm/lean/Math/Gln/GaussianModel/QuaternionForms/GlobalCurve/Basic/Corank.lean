import Gln.GaussianModel.QuaternionForms.GlobalCurve.SmallRank
import Gln.GaussianModel.QuaternionForms.Disc.Defs

noncomputable section
namespace QuaternionForms.Global
open GaussianFoundations.Laurent Set Function Filter Topology MulOpposite
open scoped ENNReal PowerSeries Pointwise
open PowerSeries (X C coeff constantCoeff)
variable {E M : Type} [OpField E] [AddCommGroup M] [Module Eᵐᵒᵖ M]

theorem exists_mem_all {e : ℕ → E} (i : ∀ n, e n * e n = e n) (h : Antitone fun n => img (e n)) {r} (l : ∀ n, r ≤ ‖e n‖) :
    ∃ a, r ≤ ‖a‖ ∧ ∀ n, a ∈ img (e n) := by
  have m {n k} (x : n ≤ k) : e n * e k = e k := (mem_img_idem (i n)).1 (img_le.1 (h x))
  let a : ℕ → E := Nat.rec (e 0) fun n a => e (n + 1) * a
  have s n : a (n + 1) = e (n + 1) * a n := rfl
  have p n : e n * a n = a n := by cases n; exacts [i 0, by rw [s, ← mul_assoc, i]]
  have q n : a n * e n = e n := by
    induction n with
    | zero => exact i 0
    | succ n k => rw [s, mul_assoc]; nth_rw 2 [← m n.le_succ]; rw [← mul_assoc (a n), k, m n.le_succ, i]
  have d n : dist (a n) (a (n + 1)) ≤ ‖e n‖ - ‖e (n + 1)‖ := by
    rw [← rank_one_sub_mul (i _) (m n.le_succ), dist_eq_norm, s, ← one_sub_mul, ← p, ← mul_assoc]; exact rank_mul_le_left ..
  obtain ⟨b, t⟩ := cauchySeq_tendsto_of_complete <| cauchySeq_of_summable_dist (f := a) <| summable_of_sum_range_le (c := ‖e 0‖) (by simp) fun n =>
    (Finset.sum_le_sum fun n _ => d n).trans (by rw [Finset.sum_range_sub']; simp)
  refine ⟨b, ge_of_tendsto' t.norm fun n => (l n).trans (q n ▸ rank_mul_le_left ..), fun n => (mem_img_idem (i n)).2 ?_⟩
  exact tendsto_nhds_unique_of_eventuallyEq (t.const_mul _) t <| (eventually_ge_atTop n).mono fun k x => by dsimp only; rw [← p, ← mul_assoc, m x]

theorem rk_span_iInf {Y : ℕ → Submodule Eᵐᵒᵖ M} (s : ∀ n, Saturated (Y n)) (h : Antitone Y) (x : M) :
    Rk (Eᵐᵒᵖ ∙ x) (⨅ n, Y n) ≤ ⨆ n, Rk (Eᵐᵒᵖ ∙ x) (Y n) := by
  let f : E →ₗ[Eᵐᵒᵖ] M := ⟨⟨fun a => op a • x, by simp [add_smul]⟩, by simp [mul_smul]⟩
  have : Eᵐᵒᵖ ∙ x = (img 1).map f := by simp [img, Submodule.map_span, f]
  choose e i k using fun n => saturated_iff_img.1 ((s n).comap f)
  simp only [this, Rk.map_left, img_one, Submodule.comap_iInf, k, Rk_top_img]
  generalize g : ⨆ n, ENNReal.ofReal (1 - rkOf (e n)) = r
  obtain rfl | fin := eq_or_ne r ∞
  · simp
  obtain ⟨a, l, m⟩ := exists_mem_all i (fun _ _ l => by simpa only [k] using Submodule.comap_mono (f := f) (h l)) (r := 1 - r.toReal) fun n =>
    sub_le_comm.1 ((ENNReal.ofReal_le_iff_le_toReal fin).1 (iSup_le_iff.1 g.le n))
  refine (Rk.anti_right (le_iInf fun n => img_le.2 (m n))).trans ?_
  rw [Rk_top_img]; exact ENNReal.ofReal_le_of_le_toReal (sub_le_comm.1 l)

theorem rk_iInf {Y : ℕ → Submodule Eᵐᵒᵖ M} (s : ∀ n, Saturated (Y n)) (h : Antitone Y) (Z) : Rk Z (⨅ n, Y n) ≤ ⨆ n, Rk Z (Y n) := by
  have key {m} {Y : ℕ → Submodule Eᵐᵒᵖ (Fin m → E)} (s : ∀ n, Saturated (Y n)) (h : Antitone Y) : Rk ⊤ (⨅ n, Y n) ≤ ⨆ n, Rk ⊤ (Y n) := by
    have t := tendsto_atTop_iSup (f := fun n => Rk ⊤ (Y n)) fun _ _ l => Rk.anti_right (h l)
    have fin : ⨆ n, Rk ⊤ (Y n) ≠ ∞ := ne_top_of_le_ne_top (Rk.ne_top ⊤ ⊥) (iSup_le fun _ => Rk.anti_right bot_le)
    have := t.add (ENNReal.Tendsto.const_mul (a := m) (ENNReal.Tendsto.sub tendsto_const_nhds t (.inl fin)) (by simp))
    rw [tsub_self, mul_zero, add_zero] at this
    refine ge_of_tendsto' this fun n => (Rk.triangle _ (Y n) _).trans (add_le_add le_rfl ?_)
    obtain ⟨p, -, e⟩ := Mx.saturated_iff_img.1 (s n)
    have : Y n = ⨆ j, Eᵐᵒᵖ ∙ fun i => p i j := by
      rw [e, ← Submodule.span_range_eq_iSup]; ext y
      simp [Mx.mem_img, Submodule.mem_span_range_iff_exists_fun, op_surjective.comp_left.exists, funext_iff, Matrix.mulVec, dotProduct]
    nth_rw 1 [this]
    refine (Rk.iSup_le_sum ..).trans ((Finset.sum_le_card_nsmul _ _ ((⨆ n, Rk ⊤ (Y n)) - Rk ⊤ (Y n)) fun j _ => ?_).trans (by simp))
    refine (rk_span_iInf s h _).trans (iSup_le fun k => (Rk.mono (iSup_le_iff.1 this.ge j) (h (le_max_right n k))).trans ?_)
    exact ENNReal.le_sub_of_add_le_left (by simp) ((Rk.add_of_le le_top (h (le_max_left ..))).trans_le (le_iSup (fun n => Rk ⊤ (Y n)) _))
  refine Rk.le_of_fg fun U l g => ?_
  obtain ⟨m, x, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 g
  let f := Fintype.linearCombination Eᵐᵒᵖ x ∘ₗ (LinearEquiv.piCongrRight fun _ => opLinearEquiv Eᵐᵒᵖ (M := E)).toLinearMap
  have : Submodule.span Eᵐᵒᵖ (range x) = f.range := by simp [f]
  rw [this] at l ⊢
  rw [Rk.range_left, Submodule.comap_iInf]
  exact (key (fun n => (s n).comap f) fun _ _ l => Submodule.comap_mono (h l)).trans (iSup_mono fun n => (Rk.range_left ..).ge.trans (Rk.mono_left l))

variable {I J : RIdeal E⟦X⟧} {f h φ : E⟦X⟧} {N : ℕ}

theorem seriesRank_C_X (q : E) : SRk (img (C q)) (img (X : E⟦X⟧)) = .ofReal ‖q‖ := by
  have d (f : E⟦X⟧) : f - C (constantCoeff f) ∈ img X := by simp [mem_img, PowerSeries.X_dvd_iff]
  rw [← Gauge.sup_self]
  refine (Rk.along_eq_pull (φ := C (R := E)) le_sup_right fun f _ => ⟨_, d f⟩).trans ?_
  have a : (img (C q) ⊔ img X).pull (C (R := E)) = img q := by
    ext a; rw [RIdeal.mem_pull, mem_img_sup]
    simp only [mem_img, PowerSeries.X_dvd_iff, map_sub, map_mul, PowerSeries.constantCoeff_C, sub_eq_zero]
    exact ⟨fun ⟨_, e⟩ => ⟨_, e⟩, fun ⟨x, e⟩ => ⟨C x, by simpa⟩⟩
  have b : (img X).pull (C (R := E)) = ⊥ := by ext a; rw [RIdeal.mem_pull, mem_img, PowerSeries.X_dvd_iff]; simp
  rw [a, b]; exact Rk_img q

theorem seriesRank_X (f : E⟦X⟧) : SRk (img f) (img X) = .ofReal ‖constantCoeff f‖ := by
  rw [← seriesRank_C_X, ← SRk.sup_self, ← Gauge.sup_self _ (img (C (constantCoeff f)))]; congr 1
  apply le_antisymm <;> refine sup_le (img_le.2 (mem_img_sup.2 ⟨1, ?_⟩)) le_sup_right <;> simp [mem_img, PowerSeries.X_dvd_iff]

theorem SRk_X_pow_succ : SRk I (img (X ^ (N + 1))) = SRk I (img X) + SRk (I.colon X) (img (X ^ N)) := by
  rw [← inf_eq_right.2 (img_le_img.2 (dvd_pow_self (X : E⟦X⟧) N.succ_ne_zero)), SRk.inf_right,
    ← SRk.map_eq (f := DistribSMul.toLinearMap E⟦X⟧ᵐᵒᵖ E⟦X⟧ (X : E⟦X⟧)) PowerSeries.X_mul_injective (I.colon X)]
  congr 2
  · exact le_antisymm (fun _ ⟨m, d⟩ => let ⟨g, e⟩ := mem_img.1 d; ⟨g, (e ▸ m : X * g ∈ I), e.symm⟩) fun _ ⟨g, m, e⟩ => e ▸ ⟨m, mul_mem_img X g⟩
  · rw [pow_succ']; exact (smul_img ..).symm

theorem seriesRank_C_X_pow (q : E) : SRk (img (C q)) (img (X ^ N : E⟦X⟧)) = N * .ofReal ‖q‖ := by
  have : (img (C q)).colon X = img (C q) := le_antisymm (fun f m => let ⟨g, e⟩ := mem_img.1 m;
    mem_img.2 ⟨.mk fun n => coeff (n + 1) g, PowerSeries.ext fun n => by simpa using congrArg (coeff (n + 1)) e⟩) (PowerSeries.commute_X _).symm.mem_stab
  induction N with
  | zero => simp
  | succ N i => rw [SRk_X_pow_succ, this, i, seriesRank_C_X]; push_cast; ring

theorem le_seriesRank (m : h ∈ I) : N * .ofReal ‖constantCoeff h‖ ≤ SRk I (img (X ^ N)) := by
  induction N generalizing I with
  | zero => simp
  | succ N i =>
    rw [SRk_X_pow_succ, Nat.cast_succ, add_one_mul, add_comm]
    exact add_le_add ((seriesRank_X h).ge.trans (SRk.mono_left (img_le.2 m))) (i (RIdeal.mem_colon.2 (PowerSeries.commute_X h ▸ I.mul_mem m _)))

theorem rank_coeff_le {r : ℝ} (l : ∀ N, SRk ⊤ (img f ⊔ img (X ^ N)) ≤ .ofReal r) (p : 0 ≤ r) {m} (d : X ^ (N + m) ∣ f * h) :
    N * ‖coeff m h‖ ≤ (m + 1) * r := by
  have zero {h} (d : X ^ N ∣ f * h) : N * ‖constantCoeff h‖ ≤ r := by
    have a := SRk.add_of_le le_top (le_sup_right (a := img f) (b := img (X ^ N)))
    have b := SRk.add_of_le le_top (RIdeal.mem_stab_iff_le.1 (PowerSeries.commute_X_pow f N).mem_stab)
    have fin : SRk ⊤ (img (X ^ N : E⟦X⟧)) ≠ ∞ := by have := seriesRank_C_X_pow (N := N) (1 : E); simp at this; simp [this]
    rw [SRk.sup_self, SRk.img_left, ← b, add_comm, ENNReal.add_right_inj (ne_top_of_le_ne_top fin (le_self_add.trans b.le))] at a
    rw [← ENNReal.ofReal_le_ofReal_iff p, ENNReal.ofReal_mul (by simp), ENNReal.ofReal_natCast]
    exact (le_seriesRank (RIdeal.mem_colon.2 (mem_img.2 d))).trans (a ▸ l N)
  induction m generalizing h with
  | zero => simpa using zero d
  | succ m i =>
    obtain ⟨y, e⟩ := OpField.regular (constantCoeff h)
    obtain ⟨g, k⟩ : X ∣ h * C (1 - y * constantCoeff h) := by simp [PowerSeries.X_dvd_iff, mul_sub, ← mul_assoc, e]
    have a := i (h := g) <| (d.mul_right (C (1 - y * constantCoeff h))).imp fun w x => PowerSeries.X_mul_cancel <| by
      rwa [mul_assoc, k, ← mul_assoc, PowerSeries.commute_X f, mul_assoc, ← add_assoc, pow_succ', mul_assoc] at x
    have b := zero ((pow_dvd_pow _ (Nat.le_add_right ..)).trans d)
    have c := congrArg (coeff (m + 1)) k
    rw [PowerSeries.coeff_mul_C, PowerSeries.coeff_succ_X_mul, mul_one_sub, sub_eq_iff_eq_add, ← mul_assoc] at c
    grw [c, norm_add_le, rank_mul_le_right]; push_cast; linarith

theorem mem_of_levels {r : ℝ} (l : ∀ N, SRk ⊤ (img f ⊔ img (X ^ N)) ≤ .ofReal r) (p : 0 ≤ r) (k : ∀ N, φ ∈ img f ⊔ img (X ^ N)) : φ ∈ img f := by
  simp only [mem_img_sup, mem_img] at k ⊢
  choose h k using k
  have d {N n} (x : N ≤ n) := (pow_dvd_pow X x).trans (k n)
  have c m : CauchySeq fun n => coeff m (h n) := Metric.cauchySeq_iff.2 fun ε o => by
    obtain ⟨N, b⟩ := exists_lt_nsmul o ((m + 1) * r)
    refine ⟨N + m, fun i x j y => ?_⟩
    have := rank_coeff_le l p (h := h i - h j) (by simpa [mul_sub] using (d y).sub (d x))
    rw [dist_eq_norm, ← map_sub]
    exact lt_of_mul_lt_mul_left (this.trans_lt (by simpa using b)) N.cast_nonneg
  choose g t using fun m => cauchySeq_tendsto_of_complete (c m)
  refine ⟨.mk g, PowerSeries.ext fun m => tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds (g := fun n => coeff m (f * h n)) ?_ <|
    (eventually_gt_atTop m).mono fun n x => sub_eq_zero.1 (PowerSeries.X_pow_dvd_iff.1 (k n) m x)⟩
  simp only [PowerSeries.coeff_mul, PowerSeries.coeff_mk]
  exact tendsto_finsetSum _ fun _ _ => (t _).const_mul _

theorem levels_anti (J : RIdeal E⟦X⟧) : Antitone fun N => J ⊔ img (X ^ N) := fun _ _ l => sup_le_sup_left (img_le_img.2 (pow_dvd_pow _ l)) _

theorem corank_eq_iSup (f : E⟦X⟧) : SRk ⊤ (img f) = ⨆ N, SRk ⊤ (img f ⊔ img (X ^ N)) := by
  refine le_antisymm ?_ (iSup_le fun _ => SRk.anti_right le_sup_left)
  obtain e | fin := eq_or_ne (⨆ N, SRk ⊤ (img f ⊔ img (X ^ N))) ∞
  · simp [e]
  let j : (ℕ → E) →ₛₗ[(C (R := E)).op] E⟦X⟧ := ⟨⟨.mk, fun _ _ => by ext; simp⟩, fun _ _ => by ext; simp⟩
  have e (J : RIdeal E⟦X⟧) : SRk ⊤ J = Rk ⊤ (J.comap j) := Rk.comap_apply j (by simp) fun y _ =>
    ⟨(coeff · y), trivial, by convert J.zero_mem; ext; simp [j]⟩
  have s N : Saturated ((img f ⊔ img (X ^ N)).comap j) := by
    convert (saturated_iff_fg.2 (Submodule.fg_range (Mx.lin (.of fun i n : Fin N => coeff i (f * X ^ n.1))))).comap
      (LinearMap.funLeft Eᵐᵒᵖ E Fin.val) using 1
    ext x
    simp only [Submodule.mem_comap, mem_img_sup, mem_img, PowerSeries.X_pow_dvd_iff, LinearMap.mem_range, map_sub, sub_eq_zero, funext_iff]
    have c (r : Fin N → E) (i : Fin N) : Mx.lin (.of fun i n : Fin N => coeff i (f * X ^ n.1)) r i = coeff i (f * ∑ n : Fin N, X ^ n.1 * C (r n)) := by
      simp only [Finset.mul_sum, map_sum, ← mul_assoc, PowerSeries.coeff_mul_C]; rfl
    simp only [c, LinearMap.funLeft_apply, show ∀ m, coeff m (j x) = x m from fun _ => PowerSeries.coeff_mk ..]
    refine ⟨fun ⟨h, k⟩ => ⟨(coeff · h), fun i => ?_⟩, fun ⟨r, k⟩ => ⟨_, fun m l => (k ⟨m, l⟩).symm⟩⟩
    rw [k i i.2, ← sub_eq_zero, ← map_sub, ← mul_sub]
    refine PowerSeries.X_pow_dvd_iff.1 (mem_img.1 ((PowerSeries.commute_X_pow f N).mem_stab _ (mem_img.2 (PowerSeries.X_pow_dvd_iff.2 fun m l => ?_)))) i i.2
    lift m to Fin N using l
    simp [PowerSeries.X_pow_mul, PowerSeries.coeff_X_pow, Fin.val_inj]
  have c {φ} := mem_of_levels (φ := φ) (iSup_le_iff.1 (ENNReal.ofReal_toReal fin).ge) ENNReal.toReal_nonneg
  simp only [e]
  refine le_trans (Rk.anti_right fun x m => ?_) (rk_iInf s (fun _ _ l => Submodule.comap_mono (levels_anti _ l)) ⊤)
  exact c (φ := j x) (by simpa using m)

theorem tendsto_SRk_X_pow_zero (fin : SRk ⊤ (img f) ≠ ∞) : Tendsto (fun N => SRk (img (X ^ N)) (img f)) atTop (𝓝 0) := by
  have t := tendsto_atTop_iSup (f := fun N => SRk ⊤ (img f ⊔ img (X ^ N))) fun _ _ l => SRk.anti_right (levels_anti _ l)
  have := ENNReal.Tendsto.sub tendsto_const_nhds t (.inl fin)
  rw [← corank_eq_iSup, tsub_self] at this
  refine this.congr fun N => ENNReal.sub_eq_of_eq_add_rev' fin ?_
  rw [← Gauge.self_sup _ (img (X ^ N)) (img f), SRk.add_of_le le_top le_sup_left]

theorem exists_small (fin : SRk ⊤ (img f) ≠ ∞) {δ : ℝ≥0∞} (p : 0 < δ) :
    ∃ ε > 0, ∀ (q : E) (u : E⟦X⟧), ‖q‖ ≤ ε → SRk (img (u * C q)) (img f) ≤ δ := by
  have half := ENNReal.half_pos p.ne'
  obtain ⟨N, l⟩ := ((tendsto_SRk_X_pow_zero fin).eventually (ge_mem_nhds half)).exists
  obtain ⟨ε, o, k⟩ := ENNReal.exists_nnreal_pos_mul_lt (ENNReal.natCast_ne_top N) half.ne'
  refine ⟨ε, o, fun q u m => ?_⟩
  grw [SRk.triangle _ (img (X ^ N)), l, SRk.anti_right (RIdeal.smul_le.2 (PowerSeries.commute_X_pow u N).mem_stab), ← smul_img, SRk.smul_le, seriesRank_C_X_pow, m,
    ENNReal.ofReal_coe_nnreal, mul_comm, k, ENNReal.add_halves]

end QuaternionForms.Global
