import Gln.GaussianModel.Foundations.Motives.PolynomialValues.Response
import Gln.GaussianModel.Foundations.Motives.PolynomialValues.ExactBound

noncomputable section
namespace GaussianFoundations.Motives.Background.IsLow
open Filter Topology MeasureTheory Places Set Values
open Integers (placesOver PrimePlace)
open Rules (mass comass)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {C : Curve D Z} {w : ℕ} {S : Background C w}
  {ι : Type} [Fintype ι] {β : ι → Z → ℝ} {δ H B : ℝ} (h : S.IsLow H δ β)

private theorem final {w M B a R E e x N u c δ : ℝ} (hw : 0 < w) (hM : 0 < M) (q : 0 < B)
    (k : |a / w - M * R| ≤ M * E + 2 * B * M * e - B * M * x + 2 * B * (N * M) * (M / w - u / w) + B * c * (M / w)) (n : E ≤ 2 * (B * δ))
    (l : 2 * (w * e) - w * x + 2 * (N * (M - u)) + c ≤ 28 * δ * w) : |a / M - w * R| ≤ 30 * δ * w * B := by
  grw [show a / M - w * R = w / M * (a / w - M * R) by field_simp, abs_mul, abs_of_pos (div_pos hw hM), k, n]
  field_simp; linarith

include h

theorem slope_pos : 0 < H := by
  obtain ⟨g, m, p⟩ := (Finset.sum_pos_iff_of_nonneg fun g _ => h.mass_nonneg g).1 h.mass_pos
  have o := (h.isOpen g).profile
  have : 0 < comass (β g) := (integral_pos_iff_support_of_nonneg (fun z => mul_nonneg (Z.exp_pos z).le (o.1 z)) (o.integrable_mul Z.continuous_exp)).2 (by
    simpa [Function.support, (Z.exp_pos _).ne'] using (integral_pos_iff_support_of_nonneg o.1 o.2).1 p)
  have := S.width_pos
  exact pos_of_mul_pos_left (lt_of_lt_of_le (Finset.sum_pos' (fun g _ => by have := Rules.comass_nonneg (h.isOpen g).profile; positivity)
    ⟨g, m, by positivity⟩) h.slope_le) h.mass_pos.le

variable [PrimeWeights]

theorem exists_grid (c : ℝ) : ∃ (N : ℕ) (X : ℕ → L.Sub Unit), N * ∑ g, mass (β g) < w ∧ w ≤ (N + 1) * ∑ g, mass (β g) ∧
    w - S.top - ∑ g, mass (β g) - 2 * δ ^ 2 * w ≤ w * ∑ j ∈ .range N, ∑ g, exc (X j) (C.K w (β g)) ∧
    ∀ j ∈ Finset.range N, Trimmed H (X j) ∧ X j ≤ S.sections ∧ ∀ (α : ι → Z → ℝ) (ξ g), C.IsLocalizedTestProfile ξ (δ ^ 2) α → -c ≤ ξ →
      Vanishes D {p | ξ + c < Real.log p} ((j * ∑ g, mass (β g) - 3 * δ ^ 2 * w) * Real.exp ξ) (X j) (C.K w (α g)) := by
  have ⟨hw, hH, μ, p⟩ := And.intro S.width_pos (And.intro h.slope_pos (And.intro h.mass_pos h.pos))
  have oβ := h.isOpen_sum .univ
  have ⟨mβ, cost⟩ := And.intro (h.mass_sum .univ) h.cost_le
  have Kβ := h.K_sum (w := w) (s := .univ)
  generalize ∑ g, mass (β g) = M at *
  obtain ⟨N, N1, N2⟩ : ∃ N : ℕ, N * M < w ∧ w ≤ (N + 1) * M := by
    obtain ⟨N, e⟩ := Nat.exists_eq_add_one.2 (Nat.ceil_pos.2 (div_pos hw μ))
    exact ⟨N, by simpa [lt_div_iff₀ μ, div_le_iff₀ μ] using (Nat.ceil_eq_iff N.succ_ne_zero).1 e⟩
  have low {φ : Z → ℝ} (o : Rules.IsOpenProfile φ) : ∀ᶠ b in atTop, ∀ z, 0 < φ z → -b ≤ Z.pos z :=
    have ⟨b, k⟩ := o.4.exists_bound_of_continuousOn Z.continuous_pos.continuousOn
    (eventually_ge_atTop b).mono fun _ l z p => neg_le_of_abs_le ((k z (subset_tsupport _ p.ne')).trans l)
  obtain ⟨b, b0, b1, b2⟩ := ((eventually_ge_atTop c).and ((low oβ).and (eventually_all.2 fun i => low (S.profiles.1 i)))).exists
  obtain ⟨η, η0, η1⟩ := exists_between (by positivity : 0 < min (δ ^ 2 * w) (δ ^ 2 * H * M / w))
  rw [lt_min_iff, lt_div_iff₀ hw] at η1
  obtain ⟨ϑ, o, m, lo, k⟩ := C.exists_band_profile_vanishes (w := w) b (mod_cast hw) η0
  have mem {j} (l : j ≤ N) : j * M ∈ Ico (0 : ℝ) w := ⟨by positivity, by grw [l]; exact N1⟩
  have lo' {a : ℝ} (n : 0 ≤ a) z (p : 0 < (a • ϑ) z) := lo z (pos_of_mul_pos_right p n)
  have free {a : ℝ} (n : 0 ≤ a) : S.Free (a • ϑ) := fun i z z' p q => ((lo' n z' q).trans_le (b2 i z p)).ne'
  have bS := S.isSections.bdl
  have bQ {j} (l : j ≤ N) := Bdl.inf bS (k _ (mem l)).1
  have rQ {j} (l : j ≤ N) : w * rk (C.K w ((j * M) • ϑ)) = w - j * M := by
    rw [C.rk_K (o.smul (mem l).1) (by simpa [m] using (mem l).2), Rules.mass_smul, m]; field_simp
  refine ⟨N, fun j => trim H (S.sections ⊓ C.K w ((j * M) • ϑ)), N1, N2, ?_, fun j l => ?_⟩
  · let x (j : ℕ) := w * rk (S.sections ⊓ C.K w ((j * M) • ϑ))
    have : ∑ j ∈ .range N, (x j - x (j + 1) - 2 * δ ^ 2 * M) ≤ w * ∑ j ∈ .range N, ∑ g, exc (trim H (S.sections ⊓ C.K w ((j * M) • ϑ))) (C.K w (β g)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j l => ?_
      rw [Finset.mem_range] at l
      have oj := o.smul (mem l.le).1
      have e : mass ((j * M) • ϑ) + mass (∑ g, β g) = (j + 1 : ℕ) * M := by rw [Rules.mass_smul, m, mβ]; push_cast; ring
      have e' := (Rules.mass_add oj.profile oβ.profile).trans e
      have h1 := rk_free (S := S) (o.smul (mem l).1) (oj.add oβ) (free (mem l).1) (fun i z z' p q => (lt_or_lt_of_add_lt_add ((zero_add _).trans_lt q)).elim
        (free (mem l.le).1 i z z' p) fun q => (h.sum_apply q).elim fun g k => h.free g i z z' p k.2.1) (by simp [e', m]) (e'.trans_lt (mem l).2)
      rw [(C.K_add oj oβ (fun z p q => (lo' (mem l.le).1 z p).not_ge (b1 z q)) (e.trans_lt (mem l).2)).1, ← inf_assoc,
        Kβ (by linarith [(mem l).2, Rules.mass_nonneg oj.profile])] at h1
      replace h1 := (rk_mono (inf_le_inf_right _ (trim_le (bQ l.le) H))).trans h1
      have h2 := (rk_sub_trim_le (bQ l.le) H).trans ((ht_inf_le bS (k _ (mem l.le)).1).trans (add_le_add S.isSections.ht_le (k _ (mem l.le)).2.1))
      grw [← exc_finsetInf_le_sum₃, excess_eq_rank_sub_rank_inf₂, h1]
      refine le_of_mul_le_mul_left ?_ hH
      dsimp only [x]; linarith [mul_le_mul_of_nonneg_left h2 hw.le]
    rw [Finset.sum_sub_distrib, Finset.sum_range_sub', Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    have x0 : w - S.top ≤ x 0 := by simpa [x, C.K_zero (w := w) (mod_cast hw)] using S.isSections.le_rk
    have x1 : x N ≤ w - N * M := (mul_le_mul_of_nonneg_left (rk_mono inf_le_right) hw.le).trans_eq (rQ le_rfl)
    linarith [mul_le_mul_of_nonneg_left N1.le (sq_nonneg δ)]
  replace l := (Finset.mem_range.1 l).le
  have ⟨t, s⟩ := And.intro (trimmed_trim (bQ l) H) (le_inf_iff.1 (trim_le (bQ l) H))
  refine ⟨t, s.1, fun α ξ g P n => (((k _ (mem l)).2.2 ι α ξ _ g P (by linarith)).of_le t.1 s.2).mono (ofPred_subset_ofPred.2 fun p q => by linarith) ?_⟩
  have : (1 : ℝ) ≤ w := mod_cast (mod_cast hw : 0 < w)
  gcongr ?_ * _; nlinarith [(mem l).2, sq_nonneg δ]

variable [Averages L] [Averages.Quotients L]

theorem response_approx_of_crosses {z : ι → L.SubspaceFlag} {Δ : Nat.Primes → ℝ} (c : ℝ) (q : 0 < B) (hz : ∀ g, C.IsMark B (z g) ∧ (z g).In (Neutral ·)) (d : ∀ p, 0 < Δ p) :
    ∃ (R : ℝ) (A : Nat.Primes → Set L.Place), (∀ p, MeasurableSet (A p)) ∧
      (∀ P : Finset Nat.Primes, ∑ p ∈ P, Δ p * (placesOver D p).real (A p) ≤ H / (B * δ)) ∧
      ∀ p, ∀ᵐ v ∂placesOver D p, v ∉ A p → ∀ ξ α l m, S.Sees ξ δ α l m → -c ≤ ξ → (∀ q ∈ l.support, Real.log q ≤ ξ + c) →
        H ≤ δ ^ 2 * (∑ g, mass (α g)) * Real.exp ξ → (1 - δ) * ∑ g, mass (β g) ≤ ∑ g, mass (α g) →
        (∀ g, ReductionLE v (2 * B * Δ p * D.ord p v) (C.K w (β g)) (C.K w (α g))) →
          |(∑ g, mass (β g) * response v (Δ p * D.ord p v) (z g) (average D l (Real.exp ξ) (m g))) / (∑ g, mass (β g)) - R| ≤ 30 * δ * w * B := by
  have ⟨hw, hH, μ, δ0⟩ := And.intro S.width_pos (And.intro h.slope_pos (And.intro h.mass_pos h.pos))
  rcases lt_or_ge (1 / 2) δ with δ1 | δ1
  · exact ⟨0, fun _ => ∅, by simp, fun _ => by simpa using by positivity, fun _ => .of_forall fun _ _ _ _ _ _ s => (s.small.not_gt δ1).elim⟩
  have pw := mul_pos δ0 hw
  have sm := mul_le_mul_of_nonneg_left δ1 pw.le
  have lt : ∑ g, mass (β g) < w := by nlinarith [h.mass_le]
  obtain ⟨N, X, N1, N2, low, x⟩ := h.exists_grid c
  let E p v := ∑ g, ∑ j ∈ .range N, defect B (z g) (X j) (C.K w (β g)) v (Δ p * D.ord p v)
  have iE p : Integrable (E p) (placesOver D p) := integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ => integrable_defect ..
  refine ⟨w * ∑ g, ∑ j ∈ .range N, (z g).meanOn (X j ⊔ C.K w (β g)), fun p => toMeasurable (placesOver D p) {v | 2 * (B * δ) ≤ E p v}, by simp, fun P => ?_,
    fun p => (ae_liesOver D p).mono fun v o n ξ α l m s c1 c2 far big cr => ?_⟩
  · rw [le_div_iff₀ (by positivity), ← mul_le_mul_iff_right₀ two_pos, mul_left_comm, Finset.sum_mul]
    calc _ ≤ ∑ p ∈ P, Δ p * ∫ v, E p v ∂placesOver D p := Finset.sum_le_sum fun p _ => by
            rw [mul_assoc, Measure.real, measure_toMeasurable, mul_comm (ENNReal.toReal _)]
            exact mul_le_mul_of_nonneg_left (mul_meas_ge_le_integral_of_nonneg (.of_forall fun v => Finset.sum_nonneg fun g _ => Finset.sum_nonneg fun j k =>
              defect_nonneg q (mul_nonneg (d p).le (order_nonneg ..)) (x j k).1.1 (h.bundle_kernel_jets lt g)) (iE p) _) (d p).le
      _ = ∑ g, ∑ j ∈ .range N, ∑ p ∈ P, Δ p * ∫ v, defect B (z g) (X j) (C.K w (β g)) v (Δ p * D.ord p v) ∂placesOver D p := by
            simp only [E, integral_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ => integrable_defect .., integral_finsetSum _ fun _ _ => integrable_defect ..,
              Finset.mul_sum]
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ ≤ ∑ g, ∑ _j ∈ .range N, (ht (C.K w (β g)) + H * (mass (β g) / w)) := Finset.sum_le_sum fun g _ => Finset.sum_le_sum fun j k =>
            h.one_sub_rank_eq_mass_div lt g ▸ sum_defect_le q (hz g).2 (x j k).1 hH.le (h.bundle_kernel_jets lt g) d P
      _ ≤ _ := by
            have sl := h.slope_le
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div] at sl ⊢
            grw [h.sum_ht_le lt]; field_simp
            linarith [mul_le_mul_of_nonneg_left sl N.cast_nonneg, mul_lt_mul_of_pos_left N1 hH]
  replace n : E p v ≤ 2 * (B * δ) := le_of_not_ge fun k => n (subset_toMeasurable _ _ k)
  have le : ∑ g, mass (α g) ≤ ∑ g, mass (β g) := Finset.sum_le_sum fun g _ => (div_le_div_iff_of_pos_right hw).1 (by
    have := rk_mono ((cr g).le o.regular (by have := d p; have := o.1; positivity))
    rw [Spec.rk_eq, Spec.rk_eq] at this; linarith [h.one_sub_rank_eq_mass_div lt g, s.probe.one_sub_rank_eq_mass_div s.mass_lt g])
  have ml := h.mass_le
  set M := ∑ g, mass (β g) with hM
  set t := S.top - w - 3 * δ * w with ht
  have ex : w * ∑ j ∈ .range N, ∑ g, exc (X j) (C.K w (α g) ⊔ average D l (Real.exp ξ) (m g) (t + j * M)) ≤ N * (6 * δ * M) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_card_nsmul _ _ (6 * δ * M) fun j k => le_of_mul_le_mul_left ?_ δ0).trans (by simp)
    have := s.mul_sum_excess_average_le (x j k).2.1 (fun g => ((x j k).2.2 α ξ g s.probe c1).mono
      (fun p (a : _ < _) => by_contra fun n => a.not_ge (c2 p (Finsupp.mem_support_iff.2 n))) le_rfl) ((x j k).1.mono far) (t + j * M)
    have n : 0 ≤ ∑ g, exc (X j) (C.K w (α g) ⊔ average D l (Real.exp ξ) (m g) (t + j * M)) := Finset.sum_nonneg (by simp)
    nth_rw 1 [ht] at this
    linarith [mul_le_mul_of_nonneg_left sm n, mul_le_mul_of_nonneg_left le (sq_nonneg δ)]
  have ab g : 2 * M + surplus (average D l (Real.exp ξ) (m g)) (t + N * M) - t ≤ w - S.top + 10 * δ * w := by
    linarith [surplus_le_add (average D l (Real.exp ξ) (m g)) (by linarith : t + N * M ≤ S.top + δ * w), s.surplus_high (τ := S.top + δ * w) g (by linarith)]
  have k := (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum (s := .univ) fun g _ =>
    ((hz g).1.response_grid_bound (t := t) (mul_pos (d p) o.1) q o.regular (C.on_K w (α g)) (h.bundle_kernel_jets lt g) (by simpa only [mul_assoc] using cr g) (s.on g)
      (Flag.lawSupportedIn_Ici_iff.1 ((s.average_exp_lawSupportedIn g).mono fun y k => show _ ≤ y by linarith [k.1, S.two_top_lt])) (s.mean_eq g) μ.le fun j k => (x j k).1.1).trans
      (add_le_add_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ab g) q.le) (sub_nonneg.2 (rk_le_one _))) _)
  simp only [h.one_sub_rank_eq_mass_div lt, s.probe.one_sub_rank_eq_mass_div s.mass_lt, div_mul_eq_mul_div, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div, ← hM] at k
  rw [Finset.sum_comm] at ex low
  refine final hw μ q k n ?_
  have : N * (M - ∑ g, mass (α g)) ≤ N * (δ * M) := by gcongr; linarith
  linarith [mul_lt_mul_of_pos_left N1 δ0]

end GaussianFoundations.Motives.Background.IsLow
