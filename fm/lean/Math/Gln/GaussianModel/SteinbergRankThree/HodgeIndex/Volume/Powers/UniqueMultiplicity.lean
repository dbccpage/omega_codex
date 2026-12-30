import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Volume.Powers.Concavity

noncomputable section

namespace SteinbergRankThree.Hodge.Power
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Family

variable {Ω : Lin} [Tensor Ω] {V : Variety Ω} {𝓢} {𝓕 : Family V 𝓢} {X : ℕ → Sys Ω} {Λ η c : ℝ} {j : ℕ}

theorem tendsto_padHull_pow (x : 𝓕.Over X) (w : 0 < η) (l : 0 ≤ Λ) (p : 0 < j) :
    Tendsto (fun n => padHull V (X n ^ j) (𝓕.unit n * j) η Λ) 𝓕.𝒰 (𝓝 (𝓕.hullAt (X ^ j) (η * j) (Λ * j ^ 2) / j ^ 2)) :=
  ((tendsto_padHull (x.pow j) (by positivity) (by positivity)).div_const _).congr' <|
    Eventually.mono x fun n x => (padHull_mul (x.pow j) (𝓕.unit_pos n) w l (by positivity)).symm

theorem eventually_le_hullAt_pow (x : 𝓕.Over X) (w : 0 < η) (l : 0 ≤ Λ) (lt : c < min (low 𝓕 X) Λ) :
    ∀ᶠ j : ℕ in atTop, c ≤ 𝓕.hullAt (X ^ j) (η * j) (Λ * j ^ 2) / j ^ 2 := by
  rw [lt_min_iff] at lt
  filter_upwards [full_of_lt x one_pos l (sub_pos.2 lt.2) w (by simpa using lt.1), eventually_gt_atTop 0] with j h p
  refine ge_of_tendsto (tendsto_padHull_pow x w l p) ((h.and x).mono fun n ⟨h, x⟩ => ?_)
  rw [mul_one] at h
  simpa using h.le (x.pow j) (unit_mul_pos 𝓕 n p) w l

variable [Complete Ω]

theorem hull_le_low (x : 𝓕.Rational X) (h : low 𝓕 X ≤ 𝓕.hull X (low 𝓕 X)) (l : 0 ≤ Λ) : 𝓕.hull X Λ ≤ low 𝓕 X := by
  obtain ⟨a, a0, e⟩ : ∃ a ≥ 0, low 𝓕 X = a ^ 2 := ⟨_, Real.sqrt_nonneg _, (Real.sq_sqrt (low_nonneg ..)).symm⟩
  obtain ⟨b, b0, rfl⟩ : ∃ b ≥ 0, Λ = b ^ 2 := ⟨_, Real.sqrt_nonneg _, (Real.sq_sqrt l).symm⟩
  obtain o | o := le_or_gt b a
  · grw [price_hull_le_parameter₄ x.over l, e, o]
  have b0 := o.trans_le' a0
  have f : b / a * a ^ 2 = b * a := by obtain rfl | z := eq_or_ne a 0 <;> [simp; field]
  have := sum_hull_le_low (s := .univ) (c := fun i => ![b / a, 1] i / (a + b)) (Λ := ![a ^ 2, b ^ 2]) x
    (fun i _ => by fin_cases i <;> dsimp <;> positivity) (by simp [sq_nonneg]) fun u u0 => by
    obtain ⟨r, r0, rfl⟩ : ∃ r ≥ 0, u = r ^ 2 := ⟨_, Real.sqrt_nonneg _, (Real.sq_sqrt u0).symm⟩
    simp only [div_mul_eq_mul_div _ (a + b), ← Finset.sum_div, Real.sqrt_sq r0]
    rw [div_le_iff₀ (by positivity)]
    simp only [Fin.sum_univ_two, Matrix.cons_val]
    obtain i | i := lt_or_ge r a
    · have := i.trans_le' r0
      grw [min_le_left, min_le_left]
      linear_combination (norm := (apply le_of_eq; field)) (b / a + 1) * r * i.le
    grw [min_le_right _ (a ^ 2), f]
    obtain k | k := le_total r b
    · grw [min_le_left]; nlinarith
    · grw [min_le_right]; nlinarith
  simp only [div_mul_eq_mul_div _ (a + b), ← Finset.sum_div, e, Real.sqrt_sq a0] at this h ⊢
  rw [div_le_iff₀ (by positivity)] at this
  simp only [Fin.sum_univ_two, Matrix.cons_val] at this
  linear_combination this + b / a * h - f

theorem slow_hull_le (x : 𝓕.Rational X) : ∀ᶠ k in 𝓕.slow, ∀ Λ ≥ 0, (𝓕.scale k).hull (fun n => X n ^ k n) Λ ≤ low 𝓕 X := by
  filter_upwards [x.up, slow_low x, slow_low_le_hull x.over] with k r e h Λ l
  rw [← e] at h ⊢
  exact hull_le_low r h l

theorem eventually_hullAt_pow_le (x : 𝓕.Rational X) (l : 0 ≤ Λ) (lt : low 𝓕 X < c) :
    ∀ᶠ η in 𝓝[>] 0, ∀ᶠ j : ℕ in atTop, 𝓕.hullAt (X ^ j) (η * j) (Λ * j ^ 2) / j ^ 2 ≤ c := by
  by_contra! h
  have := 𝓕.scales
  obtain ⟨φ, mono, pos, h⟩ := exists_subseq (f := fun η j => 𝓕.hullAt (X ^ j) (η * j) (Λ * j ^ 2) / j ^ 2) (fun η w => by
    filter_upwards [padHull_compare V w w l 𝓢, eventually_mem_nhdsWithin] with δ h d
    filter_upwards [eventually_gt_atTop 0] with j p
    refine le_of_tendsto_of_tendsto (tendsto_padHull_pow x.over d l p) ((tendsto_padHull_pow x.over w l p).add_const η) ?_
    filter_upwards [𝓕.large.eventually (V.scale_mul (Nat.cast_pos.2 p) h), x.over] with n h x using h _ (x.pow j)) h
  obtain ⟨k, a, b⟩ := (((tendsto_comp_slow (fun m _ => pos m) mono.tendsto_atTop).eventually (slow_hull_le x)).and
    (eventually_countable_forall.2 fun m => slow_of_eventually ((h m).mono fun i h =>
      (tendsto_padHull_pow x.over (by positivity) l (pos i)).eventually_const_le h))).exists
  refine lt.not_ge ((a Λ l).trans' (le_hull (𝓕 := 𝓕.scale _) (x.over.pows _) l fun i => (b i).mono fun n h => ?_))
  rwa [unit_scale _ fun n => pos (k n)]

theorem vol_eq_low (x : 𝓕.Rational X) : 𝓕.vol X = low 𝓕 X := by
  have mem {η Λ : ℝ} (w : 0 < η) (l : 0 ≤ Λ) : ∀ᶠ j : ℕ in atTop, 𝓕.hullAt (X ^ j) (η * j) (Λ * j ^ 2) / j ^ 2 ∈ Set.Icc 0 Λ :=
    (eventually_gt_atTop 0).mono fun j p => isClosed_Icc.mem_of_tendsto (tendsto_padHull_pow x.over w l p)
      (Eventually.mono x.over fun n x => padHull_mem (x.pow j) (unit_mul_pos 𝓕 n p) w l)
  have key {Λ : ℝ} (l : 0 ≤ Λ) : ⨅ η : Set.Ioi (0 : ℝ), limsup (fun j : ℕ => 𝓕.hullAt (X ^ j) (η * j) (Λ * j ^ 2) / j ^ 2) atTop = min (low 𝓕 X) Λ := by
    refine ciInf_eq_of_forall_ge_of_forall_gt_exists_lt (fun η => le_of_forall_lt_imp_le_of_dense fun c lt => le_limsup_of_frequently_le
      (eventually_le_hullAt_pow x.over η.2 l lt).frequently (isBoundedUnder_of_eventually_le ((mem η.2 l).mono fun _ h => h.2))) fun b lt => ?_
    obtain ⟨c, lt, o⟩ := exists_between lt
    obtain ⟨η, w, h⟩ : ∃ η > 0, ∀ᶠ j : ℕ in atTop, 𝓕.hullAt (X ^ j) (η * j) (Λ * j ^ 2) / j ^ 2 ≤ c := (min_lt_iff.1 lt).elim
      (fun lt => (eventually_mem_nhdsWithin.and (eventually_hullAt_pow_le x l lt)).exists)
      fun lt => ⟨1, one_pos, (mem one_pos l).mono fun _ h => h.2.trans lt.le⟩
    exact ⟨⟨η, w⟩, (limsup_le_of_le (isCoboundedUnder_le_of_eventually_le _ ((mem w l).mono fun _ h => h.1)) h).trans_lt o⟩
  simp only [Family.vol, key (Nat.cast_nonneg _)]
  exact ciSup_eq_of_forall_le_of_forall_lt_exists_gt (fun _ => min_le_left ..) fun c lt => (exists_nat_gt c).imp fun _ => lt_min lt

end SteinbergRankThree.Hodge.Power
