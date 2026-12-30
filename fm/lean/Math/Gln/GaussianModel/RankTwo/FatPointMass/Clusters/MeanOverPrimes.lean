import Gln.GaussianModel.RankTwo.FatPointMass.Clusters.Construction
import Gln.GaussianModel.RankTwo.FatPointMass.Clusters.NearlyConstant

noncomputable section
namespace RankTwoForms.Mass.Discs
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Points Blocks Filter Topology Finset Lin.Sub Real
open ValuedField (redMod)
variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {ν : Weight (Far W)} {Y : Coordinate W}

theorem mean_le (n : IsFarLaw ν) {φ c} (h : MeanLE φ c) (b : Bdd φ := by fun_prop) : ν φ ≤ c := le_of_forall_pos_le_add fun ε e => by
  obtain ⟨g, m, k, o, l, le⟩ := h ε e
  have a : Bdd fun F : Far W => ultrafilterLimitMean F.𝒰 fun i => g (F.p i, F.v i) := k.imp fun _ k _ => Weight.abs_le_const _ fun _ => k _
  exact (ν.mono le b a).trans (n.apply_le (f := fun p v => g (p, v)) ⟨fun _ _ => o _, k, by fun_prop⟩ a (.of_forall fun _ => tendsto_ultrafilterLimitMean _ _ (k.comp _)) l)

theorem exists_near (n : IsFarLaw ν) (h : HasRate Y.toRules) : ∃ N D, ∀ C ≥ N, ∀ {δ θ η : ℝ} {ρ : ℕ} (c : Cells δ) (m : Member), 0 < ρ → 0 < θ → θ ≤ η * m.scale 0 →
    θ ≤ η * m.scale 1 * ρ → m.scale 1 ≤ η * m.scale 0 → size m.g ^ 2 * δ ≤ η →
    (ν fun F => F.w fun y => cluster F c ρ y fun z => dist (redMod θ (F.value Y.toRules z m)) (redMod θ (F.value Y.toRules y m))) ^ C ≤ D * η := by
  obtain ⟨E, e, pos, rate⟩ := h
  obtain ⟨N, two, big⟩ := ((eventually_ge_atTop 2).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 / e))).exists
  refine ⟨N, (4 + 4 * |E| + 10 * Y.C) ^ N, fun C le δ θ η ρ c m r o a b k s => ?_⟩
  have := n.isMean; have := Y.C_pos; have p := m.pos 0; have q := m.pos 1
  obtain ⟨ξ, x, rfl⟩ : ∃ ξ > 0, ξ ^ N = η :=
    have := pos_of_mul_pos_left (o.trans_le a) p.le
    ⟨_, by positivity, rpow_inv_natCast_pow this.le (by omega)⟩
  have each (F : Far W) := F.w.mem_Icc fun y => (cluster F c ρ y).mem_Icc (b := 1)
    (f := fun z => dist (redMod θ (F.value Y.toRules z m)) (redMod θ (F.value Y.toRules y m))) fun _ => ⟨dist_nonneg, dist_le_one ..⟩
  have mem := ν.mem_Icc each
  rw [← mul_pow]; refine (pow_le_pow_of_le_one mem.1 mem.2 le).trans (pow_le_pow_left₀ mem.1 ?_ _)
  obtain one | one := le_total 1 ξ
  · exact mem.2.trans (one_le_mul_of_one_le_of_one_le (by linarith [abs_nonneg E]) one)
  have := Weight.IsIntegral.map bases (measurable_const_mul m.g)
  have l := k.trans (mul_le_of_le_one_left p.le (pow_le_one₀ x.le one))
  refine mean_le n ((((meanLE_discGap Y.toRules (l := (m.leg 0, m.leg 1)) (bases.map (m.g * ·)) r l (by positivity) o a b x).add (.const (c := ξ + Y.C * ξ) (by positivity))).mul
    zero_le_two).mono (fun F => (dist_cluster_le _ F c ρ m o x).trans ?_) ?_) (.of_mem each)
  · gcongr 3; rw [div_mul_eq_mul_div, mul_assoc]; grw [s, pow_le_pow_of_le_one x.le one two]; field_simp; rfl
  have : (m.scale 0 / m.scale 1) ^ (-e) ≤ ξ ^ 2 := by
    grw [rpow_neg_eq_inv_rpow, inv_div, (div_le_iff₀ p).2 k, ← rpow_natCast_mul x.le, ← rpow_two]
    exact rpow_le_rpow_of_exponent_ge x one ((div_le_iff₀ pos).1 big)
  have : ∫ Λ, lineEx Y.toRules (m.leg 0, m.leg 1) (basis Λ) ≤ |E| * ξ ^ 2 := by
    rw [lineEx_eq Y (l := (m.leg 0, m.leg 1)) l]; exact (rate _ (by simpa using (one_le_div q).2 l)).trans (mul_le_mul (le_abs_self E) (by simpa using this) (by positivity) (abs_nonneg E))
  grw [mean_lineEx _ (l := (m.leg 0, m.leg 1)) l, this, pow_le_pow_of_le_one x.le one two]; field_simp; linarith

structure HasMeanLossBound (Y : Rules W) (ν : Weight (Far W)) (u : Weight Member) (C : ℝ) : Prop where
  isMean : u.IsMean
  legs : ∀ᶠ μ in u.ae, μ.g = 1 ∧ ∀ i, 1 ≤ C * μ.scale i ∧ μ.scale i ≤ C
  le {α ι κ : Type} [Fintype α] [Finite ι] [Finite κ] {n : ℕ} (i : α → Fin n) (m : α → Member) (f : Mat ι κ) {X} {ω : α → ℝ} {θ : ℝ} :
    IsTerm X → 0 ≤ ω → 0 < θ → (∀ Z : α → L.Sub Unit, (∀ a, Bdl (Z a) ∧ On Y.sites (Z a) ∧ rk (Z a) = 1 / 2) →
      ht (X L Z) - ht (X L Z ⊓ ker f) - ht ((X L Z).map f) ≤ ∑ a, ω a * ht (Z a)) →
    (u fun μ => ν fun F => F.w.pow n fun z =>
      letI V := X F.K fun a => F.value Y (z (i a)) (m a * μ)
      rk (V.map f) - rk ((redMod θ V).map f)) ≤ C / θ * ∑ a, ω a * ((m a).scale 1 * (1 + (m a).skew) * size (m a).g)

theorem size_narrow (m : Member) {ρ : ℝ} (r : 2 ≤ ρ) : (m * .of 1 ρ⁻¹).scale 1 * (1 + (m * .of 1 ρ⁻¹).skew) ≤ 3 * log ρ / ρ * m.size := by
  have p := m.pos 0; have q := m.pos 1; have := m.skew_nonneg
  have o : 0 < ρ⁻¹ := by positivity
  have l : 1 / 2 ≤ log ρ := by linarith [log_le_log two_pos r, log_two_gt_d9]
  have : 1 + (m * .of 1 ρ⁻¹).skew ≤ 3 * log ρ * (1 + m.skew) := by
    rw [Member.skew]; simp only [Member.mul_scale, Member.of_zero one_pos, Member.of_one o, mul_one, ← div_div, div_inv_eq_mul]
    grw [log_mul (by positivity) (by positivity), abs_add_le, abs_of_nonneg (a := log ρ) (by linarith), ← Member.skew]; nlinarith
  rw [Member.mul_scale, Member.of_one o, Member.size]; grw [this]; field_simp; linarith

variable [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} (R : S.Realises Y)

theorem hasClusters_of (n : IsFarLaw ν) (good : ∀ᶠ F in typicalFar W, HasRows F Y.toRules ∧ ∃ f, (F.sample R f).IsGeneric F.w) (rate : HasRate Y.toRules)
    {u B} (loss : HasMeanLossBound Y.toRules ν u B) : HasClusters S := by
  obtain ⟨⟨e, E, cells⟩, N, D, near⟩ := And.intro exists_cells (exists_near n rate)
  have := n.isMean; have := loss.isMean
  have one : 1 ≤ B := let ⟨μ, _, h⟩ := loss.legs.exists; by nlinarith [h 0, μ.pos 0]
  obtain ⟨C, a, b⟩ := ((eventually_ge_atTop (N ⊔ (e + 3))).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (256 * B * E ⊔ (3 * B ⊔ D * B ^ 2)))).exists
  simp only [sup_le_iff] at a b
  refine ⟨C, fun ρ two δ d => ?_⟩
  obtain ⟨c, card⟩ := cells δ d
  have r : 0 < ρ := by omega
  have := d.1
  let G (x : Member × Far W) := (x.1.g = 1 ∧ ∀ i, 1 ≤ B * x.1.scale i ∧ x.1.scale i ≤ B) ∧ HasRows x.2 Y.toRules ∧ ∃ f, (x.2.sample R f).IsGeneric x.2.w
  have ae : ∀ᶠ x in (u.prod ν).ae, G x := u.ae_bind (loss.legs.mono fun _ h => by
    rw [Weight.ae_map, eventually_map]; exact (good.filter_mono n.ae_le).mono fun _ => .intro h)
  choose e g eq using fun x => show ∃ y, G y ∧ (G x → y = x) from (em (G x)).elim (⟨x, ·, fun _ => rfl⟩) fun n => ae.exists.imp fun _ h => ⟨h, (absurd · n)⟩
  have mean (Φ : Member → Far W → ℝ) {C} (b : ∀ μ F, |Φ μ F| ≤ C) : (u.prod ν fun x => Φ (e x).1 (e x).2) = u fun μ => ν (Φ μ) :=
    (u.prod ν).congr_ae (g := fun x => Φ x.1 x.2) (ae.mono fun x h => by rw [eq x h]) ⟨C, fun _ => b ..⟩ ⟨C, fun _ => b ..⟩
  refine ⟨(u.prod ν).map fun x => make c R (g x).2.2.choose_spec (g x).2.1 r d (.of 1 ρ⁻¹ * (e x).1) ?_, inferInstance, ?_, ?_⟩
  · rw [Member.mul_scale, Member.of_zero one_pos, one_mul]
    grw [max_le one ((g x).1.2 0).2, pow_le_pow_of_le_one d.1.le d.2 a.2, ← b.1, ← card, pow_add]; linarith
  · intro α ι κ _ _ _ k i m f X ω θ t w o h
    have l := loss.le i (m · * .of 1 ρ⁻¹) f t w o (R.sites_eq ▸ h L)
    simp only [mul_assoc (m _), Member.mul_g, Member.of_g, mul_one] at l
    refine ((mean _ (C := Nat.card κ) fun _ _ => Weight.abs_le_const _ fun _ =>
      abs_sub_le_of_nonneg_of_le (rk_nonneg _) (rk_le_card _) (rk_nonneg _) (rk_le_card _)).trans_le l).trans ?_
    rw [mul_sum, mul_sum]; refine sum_le_sum fun a _ => ?_
    have : 0 ≤ ω a := w a; have := size_pos (m a).g; have := (m a).size_pos
    grw [size_narrow _ (mod_cast two), ← b.2.1]; exact le_of_eq (by ring)
  · intro m θ η o h k s
    have p := m.pos 0; have q := m.pos 1
    have := pos_of_mul_pos_left (o.trans_le (h 0)) p.le
    let Φ μ (F : Far W) := F.w fun y => cluster F c ρ y fun z =>
      dist (redMod θ (F.value Y.toRules z (m * (.of 1 ρ⁻¹ * μ)))) (redMod θ (F.value Y.toRules y (m * (.of 1 ρ⁻¹ * μ))))
    have mem μ F : Φ μ F ∈ Set.Icc 0 _ := F.w.mem_Icc fun y => Weight.mem_Icc _ fun _ => ⟨dist_nonneg, dist_le_one ..⟩
    refine (congrArg (· ^ C) (mean Φ fun μ F => (abs_of_nonneg (mem μ F).1).trans_le (mem μ F).2)).trans_le ?_
    obtain ⟨ξ, x, e⟩ : ∃ ξ ≥ 0, ξ ^ C = C * η := ⟨_, by positivity, rpow_inv_natCast_pow (by positivity) (by omega)⟩
    refine e ▸ pow_le_pow_left₀ (u.mem_Icc fun μ => ν.mem_Icc (mem μ)).1 ((u.mono_ae (g := fun _ => ξ) ?_ (.of_mem fun μ => ν.mem_Icc (mem μ))).trans (by simp)) _
    filter_upwards [loss.legs] with μ ⟨g, l⟩
    have := μ.pos 0; have := μ.pos 1
    have z i : θ ≤ B ^ 2 * η * (m.scale i * μ.scale i) := by
      linarith [h i, mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le one (l i).1) (o.le.trans (h i))]
    refine le_of_pow_le_pow_left₀ (by omega : C ≠ 0) x ((near C a.1 (η := B ^ 2 * η) c _ r o (by simpa using z 0) ?_ ?_ ?_).trans (by grw [e, ← mul_assoc, b.2.2]))
    · simp [r]; field_simp; linarith [z 1]
    · simp [r]; grw [k, (l 1).2]; field_simp; exact (l 0).1
    · simpa [g] using s.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ one))

end RankTwoForms.Mass.Discs
