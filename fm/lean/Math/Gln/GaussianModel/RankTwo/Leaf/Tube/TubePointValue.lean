import Gln.GaussianModel.RankTwo.Leaf.Tube.LengthComparison

noncomputable section
namespace RankTwoForms.Leaf.Tube
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub Filter Topology Lattices ValuedField MeasureTheory Congruence.Rows

section
variable {τ : Scale} {F K : Lin} [Tensor F] [Tensor K] [ValuedField K] {𝒜 : Line τ F} {𝓛 : Leaf 𝒜} {V : Place 𝓛.toFunctions K} {P : Ultrafilter Pt}
  {X : Marked 𝓛} {m : ℕ} {ρ : ℚ} {g : G} {θ b : ℝ}

theorem len_lat_swap (p : 0 ≤ θ) (A B : K.Sub Unit) : len (lat A) (sub B ⊔ ball θ) = len (lat B) (sub A ⊔ ball θ) + θ * (rk A - rk B) := by
  have e (A B : K.Sub Unit) : len (lat A ⊔ lat B) (ball θ) = len (lat A) (sub B ⊔ ball θ) + θ * rk B := by
    rw [len_sup_eq (lat A) (lat B) (ball θ), len_lat_ball B p, ← len_inf_of_le (Z := sub B ⊔ _) (lat_le_ball A), sup_comm (sub B),
      sup_inf_assoc_of_le _ (ball_le_ball p), sup_comm]; rfl
  have := e A B
  rw [sup_comm, e] at this; linarith

theorem Compares.distMod_le (c : Compares V P X m ρ (ball 0) θ g b) (p : (P : Filter Pt) ≤ generic) (n : 1 ≤ m) (z : 0 < θ) {Y} (o : On 𝒜.sitesᶜ Y) :
    (ultrafilterLimitMean P fun q => distMod θ Y (V.tube X (g, q))) ≤ dist (Y.pow (Fin m)) (V.emb (X.jet g m)) / m + 2 * b := by
  have t : twist θ (lat Y ⊔ ball θ) ≤ ball θ := by simpa using twist_le_twist (le_refl θ) (sup_le (lat_le_ball Y) (ball_le_ball z.le))
  have h := neg_le_of_abs_le (c (lies_univ _) (Class.bot _) ⟨z.le, le_sup_right, t, by sites, by simp⟩ (by simp) (t.trans (ball_le_ball z.le)))
  have j : len ((lat Y ⊔ ball θ) • V.polyLat m ρ) (twist θ (V.polyLat m ρ) ⊔ sub (V.emb (X.jet g m))) ≤ θ * exc (Y.pow (Fin m)) (V.emb (X.jet g m)) := by
    have := V.lies_polyLat m ρ
    rw [sup_smul_eq, ball_smul, len_sup_of_le le_sup_left, lat_smul]
    refine (len_le_mul_excess z.le (le_sup_of_le_left (by simp)) (le_sup_of_le_right inf_le_right) (inf_le_left.trans_within (V.polyLat_within m ρ).1)).trans ?_
    gcongr; simp
  grw [gap_bot, ball_smul, j] at h
  have k (A) : len (lat Y ⊔ ball θ) (ball θ ⊔ A) = len (lat Y) (A ⊔ ball θ) := by rw [len_sup_of_le le_sup_left, sup_comm]
  simp only [tubeLen, k, rk_bot] at h
  have r : (ultrafilterLimitMean P fun q => rk (V.tube X (g, q))) = 1 - X.r g := ultrafilterLimitMean_eq (by simpa [Place.tube] using (X.tendsto_rk g).mono_left p)
  simp only [distMod, excMod, len_lat_swap z.le (V.tube X _), Weight.map_add, Weight.div_const, Weight.const_mul, Weight.map_sub, r,
    ultrafilterLimitMean_eq tendsto_const_nhds]
  grw [le_sub_comm.1 h, dist_eq_two_mul_excess]
  apply le_of_eq; simp [rk_jet]; field_simp; ring

end

theorem tube_value_dist_le (d : ℝ) {θ κ η : ℝ} (z : 0 < θ) (c : 0 < κ) (e : 0 < η) : ∀ᶠ m : ℕ in atTop, ∀ {τ : Scale} {F K : Lin} [Tensor F] [Tensor K] [ValuedField K]
    {𝒜 : Line τ F} {𝓛 : Leaf 𝒜} {V : Place 𝓛.toFunctions K} {H : Heights 𝓛.toFunctions} {O : Origin V} (S : Sheets H O) (X : Marked 𝓛) (ρ : ℚ),
    O.Linked → X.Sharp H (fun _ => d) → S.critical + κ ≤ ρ → ∃ β : G → ℝ, (∀ g (a : FldInt), β (g * slide (a : Adele)) = β g) ∧ (∀ᶠ R in atTop, Small R η β) ∧
      ∀ g Y, On 𝒜.sitesᶜ Y → (ultrafilterLimitMean (S.point ρ) fun q => distMod θ Y (V.tube X (g, q))) ≤ dist (Y.pow (Fin m)) (V.emb (X.jet g m)) / m + β g := by
  have t (c : ℝ) : ∀ᶠ k : ℕ in atTop, c / k ≤ η / 8 := (tendsto_const_div_atTop_nhds_zero_nat c).eventually_le_const (by positivity)
  obtain ⟨k, a, b⟩ := ((t (2 * (d + 2))).and ((tendsto_natCast_atTop_atTop.atTop_mul_const c).eventually_gt_atTop (4 * θ))).exists
  filter_upwards [t k, eventually_ge_atTop 1] with m c n τ F K _ _ _ 𝒜 𝓛 V H O S X ρ link x l
  have p := (S.over ρ).generic
  have w : (ball 0 : K.Mod Unit) ≲ ball 0 ∧ (ball 0 : K.Mod Unit) ≲ ball 0 := by simp
  refine ⟨fun g => 2 * error V (S.point ρ) X m ρ (ball 0) θ g, by simp, ?_, fun g _ => (compares_error p n w).distMod_le p n z⟩
  have := long_error_le (ρ := ρ) (k := k) S link x n w (by simp) z.le (b.trans_le (by gcongr; linarith)) (η / 8) (by positivity)
  filter_upwards [eventually_integral_le (a := 3 * η / 8) (b := η / 2) (this.mono fun g h => h.trans (by nlinarith [(X.r_mem g).1, (X.r_mem g).2]))
    (by linarith) (measurable_error p n w) (bdd_error p n w)] with R h
  exact (Small.const_mul ⟨measurable_error p n w, bdd_error p n w, fun g => (error_mem p n w g).1, h⟩ zero_le_two).mono (by linarith)

end RankTwoForms.Leaf.Tube
