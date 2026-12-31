import Gln.GaussianModel.RankTwo.SignComparison.Cuts.Defs

namespace RankTwoForms.Same.Cuts
open GaussianFoundations GaussianFoundations.Galois Maass Varieties Surf Filter Topology

variable {k : Lin} [Tensor k] [Complete k] {T : Surf k} {α : T.SystemClass₂} {ε : ℝ}

theorem le_tilt_of_rational {X} (x : T.V.family.Rational X) (e : 0 < ε) :
    ∀ᶠ Λ in atTop, ∀ᶠ n in hyperfilter ℕ, ∀ i, T.V.family.deg X i - ε ≤ (T.V.height i).tilt (X n) Λ := by
  simp only [eventually_all]
  intro i
  obtain ⟨L, l⟩ := exists_lt_of_lt_ciSup (sub_lt_self (T.V.family.deg X i) e)
  filter_upwards [eventually_ge_atTop (L : ℝ)] with Λ le
  filter_upwards [(x.over.tendsto_tilt i (L.cast_nonneg.trans le)).eventually_const_le (l.trans_le (x.over.tilt_mono i L.cast_nonneg le))] with n h
  simpa [Variety.family] using h

variable (T) in
def HasEven (α : T.SystemClass₂) : Prop := ∀ ε > 0, ∃ X, T.Fixed X ∧ ‖T.cls X - α‖ ≤ ε ∧ ∀ i, (T.V.height i).Even X (α.1 i) ε ε

theorem hasLines_of_even (h : ∀ t > (0 : ℝ), HasEven T (t • α)) : HasLines T α := by
  choose W fixed near even using fun m n : ℕ => h (m.factorial : ℝ)⁻¹ (by positivity) ((m.factorial : ℝ)⁻¹ * (1 / (n + 1))) (by positivity)
  have lim := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left Nat.hyperfilter_le_atTop
  have w (m) : T.V.family.Even (W m) ((m.factorial : ℝ)⁻¹ • α.1) := ⟨.of_forall fun n => (fixed m n).isOver, fun i ε e => (lim.eventually_le_const e).mono fun n l => by
    replace l := (mul_le_of_le_one_left (by positivity) (Nat.cast_inv_le_one m.factorial)).trans l
    simpa [Variety.family] using (even m n i).mono l l⟩
  have (l : ℕ+) := Growth.even_slow_diagonal (𝓕 := T.V.family) (X := fun m => W m ^ (m.factorial / l)) (a := (l : ℝ)⁻¹ • α.1) <|
    (eventually_ge_atTop (l : ℕ)).mono fun m h => by
      convert (w m).pow _ using 1
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.cast_div_charZero (Nat.dvd_factorial l.pos h)]
      congr 1; field_simp
  obtain ⟨j, h, t⟩ := ((eventually_countable_forall.2 this).and slow_tendsto).exists
  have roots : Growth.HasRoots T.V.family (fun n => W (j n) n ^ (j n).factorial) α.1 := fun l l0 => by
    refine ⟨_, fun n => W (j n) n ^ ((j n).factorial % l), h ⟨l, l0⟩, Box.one.even.congr ?_, funext fun n => by simp [← pow_mul, ← pow_add, Nat.div_add_mod']⟩
    filter_upwards [t.eventually_ge_atTop l] with n h
    simp [Nat.mod_eq_zero_of_dvd (Nat.dvd_factorial l0 h)]
  have cl : Tendsto (fun n => T.cls (W (j n) n ^ (j n).factorial)) (hyperfilter ℕ) (𝓝 α) :=
    tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero (fun _ => norm_nonneg _) (fun n => by
      have p : (0 : ℝ) < (j n).factorial := by positivity
      rw [Surf.cls_pow (fixed ..), ← smul_inv_smul₀ p.ne' α, ← smul_sub, norm_smul, Real.norm_of_nonneg p.le]
      exact (le_inv_mul_iff₀ p).1 (near ..)) lim
  refine ⟨_, roots, fun _ => (fixed ..).pow _, cl, fun ε e => ?_⟩
  obtain ⟨Λ, p, l⟩ := ((eventually_ge_atTop 0).and (le_tilt_of_rational roots.even.rational (half_pos e))).exists
  refine ⟨Λ, p, eventually_all.2 fun i => ?_⟩
  filter_upwards [l, (tendsto_pi_nhds.1 cl.fst_nhds i).eventually_le_const (lt_add_of_pos_right _ (half_pos e))] with n l u
  linarith [roots.even.deg_eq ▸ l i]

variable {Φ : Sys (Fun k) → Sys (Fun k)} {g : T.Prim →ₗᵢ[ℝ] T.Prim}
  (acts : ∀ ⦃X⦄, T.Fixed X → T.Fixed (Φ X) ∧ T.cls (Φ X) = (1 / 2 : ℝ) • ((T.cls X).1, g (T.cls X).2))
  (tilt : ∀ ⦃X⦄, T.Fixed X → ∀ i, ∀ Λ > 0, (T.V.height i).tilt (Φ X) (1 / 2 * Λ) = 1 / 2 * (T.V.height i).tilt X Λ)
include acts tilt

theorem exists_root {P} (p : T.Fixed P) (e : g α.2 = α.2) (j : ℕ) : ∃ X, T.Fixed X ∧ ‖(2 ^ j : ℝ) • T.cls X - α‖ = ‖T.cls P - α‖ ∧
    ∀ i, ∀ Λ > 0, (T.V.height i).tilt X Λ = (T.V.height i).tilt P (2 ^ j * Λ) / 2 ^ j := by
  induction j with
  | zero => exact ⟨P, p, by simp⟩
  | succ j h =>
    obtain ⟨X, x, n, t⟩ := h
    refine ⟨Φ X, (acts x).1, ?_, fun i Λ l => ?_⟩
    · rw [← n, (acts x).2, smul_smul, show (2 ^ (j + 1) * (1 / 2) : ℝ) = 2 ^ j by ring, Prod.norm_def, Prod.norm_def, ← g.norm_map (_ • T.cls X - α).2]
      simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, map_sub, map_smul, e]
    · have := tilt x i (2 * Λ) (by positivity)
      rw [t i _ (by positivity), show 1 / 2 * (2 * Λ) = Λ by ring] at this
      rw [this, pow_succ, mul_assoc]; ring

theorem hasEven_of_half (n : Surf.Nef α) (fix : g α.2 = α.2) : HasEven T α := fun ε e => by
  obtain ⟨η, η0, η1, ηe⟩ : ∃ η > 0, η ≤ 1 ∧ η ≤ ε := ⟨min 1 ε, by positivity, by simp⟩
  obtain ⟨θ, θ0, h⟩ := Degree.exists_small (b := 0) (fun θ => max (θ - ε / 5) (θ * (‖α.1‖ + 9 * (θ * η / 8)) - (ε / 5) ^ 2)) (by simp [e])
  simp only [max_lt_iff, sub_neg] at h
  have d : 0 < θ * η / 16 := by positivity
  obtain ⟨P, p, near⟩ := n.exists_near d
  obtain ⟨j, lo⟩ := (((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const (half_pos θ0)).eventually (le_tilt_of_rational p d)).exists
  obtain ⟨_, lo⟩ := lo.exists
  obtain ⟨X, x, cl, t⟩ := exists_root acts tilt p fix j
  refine ⟨X ^ 2 ^ j, x.pow _, by rw [Surf.cls_pow x]; push_cast; rw [cl]; nlinarith [h.1], fun i => ?_⟩
  have deg := abs_le.1 (show |(T.cls P).1 i - α.1 i| ≤ _ from ((norm_le_pi_norm _ i).trans (norm_fst_le _)).trans near.le)
  have two : (0 : ℝ) < 2 ^ j := by positivity
  have := Height.even_pow (h := T.V.height i) (D := α.1 i / 2 ^ j) (δ := θ * η / 8 / 2 ^ j) (m := 2 ^ j) x.isOver θ0
    (by rw [t i _ θ0, ← add_div]; gcongr; linarith [p.tilt_le_fst i (mul_pos two θ0).le])
    (by rw [t i _ (half_pos θ0), ← sub_div]; gcongr; linarith [lo i, p.cls_fst i]) η1 (le_of_eq (by push_cast; field_simp)) h.1.le
    (by grw [← h.2, ← norm_le_pi_norm α.1 i, ← Real.le_norm_self]; exact le_of_eq (by push_cast; field_simp))
  rw [Nat.cast_pow, Nat.cast_two, mul_div_cancel₀ _ two.ne'] at this
  exact this.mono (by linarith) ηe

theorem hasLines_of_half (n : Surf.Nef α) (fix : g α.2 = α.2) : HasLines T α :=
  hasLines_of_even fun _ p => hasEven_of_half acts tilt (n.smul p.le) (by simp [fix])

end RankTwoForms.Same.Cuts
