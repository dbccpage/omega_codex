import Gln.GaussianModel.RationalPoints.Construction.Configurations.DivisorApproximation
import Gln.GaussianModel.RationalPoints.Construction.Configurations.Basic
import Gln.GaussianModel.RationalPoints.Construction.Configurations.IntersectionNumbers
import Gln.GaussianModel.RationalPoints.Construction.Configurations.ConfigurationPoints

noncomputable section
namespace GaussianFoundations.Points.Construction.WeightedConfiguration
open Finset Zeros.Spectrum Filter Topology
open Rules (mass comass)
variable {Z : Flow} {L : Lin} [World L] [Sheaves L] [Places L] {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {I : Type*} {s : Finset I}
  {F : I → Axis c} {x : I → Z → ℝ} {δ b : I → ℝ} {g : WeightedConfiguration c.spectrum I}

theorem tendsto_Γ_K {F G : Axis c} {Ψ : ℕ → Z → ℝ} {ψ a a'} (d : Disjoint F.sites G.sites) (h : Smooth ψ) (p : ∀ n, 0 ≤ Ψ n) (t : Converges atTop Ψ ψ)
    (m : c.spectrum.Margin ψ a a') (l : mass ψ + a < F.width) (l' : comass ψ + a' < G.width) :
    Tendsto (fun n => G.Γ (F.K (Ψ n))) atTop (𝓝 (G.Γ (F.K ψ))) := by
  have off (φ) : G.Off (F.K φ) := by in_class
  have sm (n) : Smooth (Ψ n) := ⟨t.1 n, p n⟩
  have rank {ψ a a'} (h : Smooth ψ) (m : c.spectrum.Margin ψ a a') (l : mass ψ + a < F.width) (l' : comass ψ + a' < G.width) :
      rk (G.Γ (F.K ψ)) = ((F.width - mass ψ) * (G.width - comass ψ) - c.spectrum.energy ψ) / (F.width * G.width) := by
    rw [← F.h0_K h m l l'.le le_rfl, F.T_width, inf_top_eq, ← G.rk_Γ (off _), ← mul_assoc, mul_div_cancel_left₀ _ (mul_pos F.width_pos G.width_pos).ne']
  obtain ⟨ε, ⟨k, k'⟩, pos⟩ := (((Zeros.ThetaDivisorTraces.eventually_add_mul_lt l 1).and (Zeros.ThetaDivisorTraces.eventually_add_mul_lt l' 1)).and eventually_mem_nhdsWithin).exists
  rw [mul_one, add_assoc] at k k'
  have r : Tendsto (fun n => rk (G.Γ (F.K (Ψ n)))) atTop (𝓝 (rk (G.Γ (F.K ψ)))) := by
    rw [rank h m l l']
    refine ((((t.tendsto_mass.const_sub _).mul (t.tendsto_comass.const_sub _)).sub (tendsto_energy t)).div_const _).congr' ?_
    filter_upwards [m.eventually t pos, (t.tendsto_mass.add_const _).eventually_lt_const k, (t.tendsto_comass.add_const _).eventually_lt_const k']
      with n m l l' using (rank (sm n) m l l').symm
  refine Metric.tendsto_nhds.2 fun ε pos => ?_
  obtain ⟨δ, q, e⟩ := G.exc_sections_upper_semicontinuous (off ψ) (div_pos pos three_pos)
  filter_upwards [Metric.tendsto_nhds.1 (F.tendsto_K (fun n => (sm n).profile) h.profile t.tendsto_dist₁) δ q,
    r.eventually_const_lt (sub_lt_self _ (div_pos pos three_pos))] with n a b
  rw [dist_eq_two_mul_excess]; linarith [e _ (off _) ((excess_le_dist₂ ..).trans a.le)]

section
variable [DecidableEq I]

theorem rk_along (r : g.Room s) (f : Fits F s g.w x) : (∏ i ∈ s, (F i).width) * rk (g.along F s x) = g.rank s := by
  have lie := Growth.lie c.spectrum
  obtain ⟨β, sβ, kβ, -, -, -, one⟩ := exists_smooth_diagonal lie univ_mem
  let y (i) := ((F i).width - g.w i) • β
  have sy (i) (m : i ∈ s) : Smooth (y i) := sβ.smul (by linarith [f.3 i m, (f.2 i m).profile.mass_nonneg])
  have my (i) : mass (y i) = (F i).width - g.w i := by simp [y, one]
  rw [rk_along_zero r f.1 (fun i m => (f.2 i m).smooth) f.3, ← rk_along_zero r f.1 sy (by simp [my])]
  simp only [along, ambient, my, add_sub_cancel, Axis.T_width, inf_top_eq]
  obtain ⟨Ψ, nonneg, adj, self, t⟩ : ∃ Ψ : ℕ → I → I → Zeros.ThetaDivisorTraces.Test Z, (∀ n i j, 0 ≤ Ψ n i j) ∧ (∀ n i j, star (Ψ n i j) = Ψ n j i) ∧ (∀ n i, Ψ n i i = 0) ∧
      ∀ i ∈ s, ∀ j ∈ s, Converges atTop (fun n => Ψ n i j) (g.ψ i j) := by
    have each (i j) : ∃ A : ℕ → Zeros.ThetaDivisorTraces.Test Z, (∀ n, 0 ≤ A n) ∧ (i = j → A = 0) ∧ (i ∈ s → j ∈ s → Converges atTop (fun n => A n) (g.ψ i j)) := by
      by_cases h : i ∈ s ∧ j ∈ s ∧ i ≠ j
      · exact (exists_nonneg_tests_converges lie (r.1 i h.1 j h.2.1).smooth).imp (by tauto)
      · exact ⟨0, by simp, by simp, fun _ _ => by simpa [show i = j by tauto, g.self] using Converges.const .zero⟩
    choose A p z t using each
    refine ⟨fun n i j => (2⁻¹ : ℝ) • (A i j n + star (A j i n)), fun n i j => Zeros.ThetaDivisorTraces.Test.smul_nonneg (by simp)
      (add_nonneg (p i j n) (Zeros.ThetaDivisorTraces.Test.star_nonneg (p j i n))), by simp [add_comm], by simp [z], fun i a j b => ?_⟩
    simpa only [g.adj, ← two_smul ℝ, inv_smul_smul₀ (two_ne_zero' ℝ)] using! ((t i j a b).add (t j i b a).adj).smul (tendsto_const_nhds (x := 2⁻¹))
  obtain ⟨d, m, margin, room⟩ := r
  obtain ⟨ε, room, pos : 0 < ε⟩ := ((s.eventually_all.2 fun i a => Zeros.ThetaDivisorTraces.eventually_add_mul_lt (room i a) (3 * #s)).and eventually_mem_nhdsWithin).exists
  have transpose (i j) : comass (g.ψ i j) = mass (g.ψ j i) := by rw [← g.adj i j, Rules.mass_adj]
  have fits : ∀ᶠ n in atTop, ∀ i ∈ s, ∀ j ∈ s, (testTrace c.spectrum).Fits (Ψ n i j) (mass (g.ψ i j) + m i j + 3 * ε) (mass (g.ψ j i) + m j i + 3 * ε) := by
    simp only [s.eventually_all]; intro i a j b
    filter_upwards [(margin i a j b).eventually (t i a j b) pos, (t i a j b).tendsto_mass.eventually_lt_const (lt_add_of_pos_right _ pos),
      (t i a j b).tendsto_comass.eventually_lt_const (lt_add_of_pos_right _ pos)] with n m _ _
    exact (fits_of_margin m pos).mono (by linarith) (by linarith [transpose i j])
  have lt (i) (a : i ∈ s) (j) (b : j ∈ s) : mass (g.ψ i j) + m i j < (F i).width := by
    have := single_le_sum (fun j b => add_nonneg (d i a j b).profile.mass_nonneg (margin i a j b).nonneg.1) b
    linarith [room i a, (sy i a).profile.mass_nonneg, my i, show 0 ≤ (0 : I → ℝ) i + ε * (3 * #s) by simp; positivity]
  have states : Tendsto (fun n => states F s fun i j => Ψ n i j) atTop (𝓝 (states F s g.ψ)) :=
    .finset_inf_nhds_apply fun j b => .finset_inf_nhds_apply fun i a => by
      rcases eq_or_ne i j with rfl | n
      · simp [self, g.self]
      exact tendsto_Γ_K (f.1 i a j b n) (d i a j b).smooth (nonneg · i j) (t i a j b) (margin i a j b) (lt i a j b) (transpose i j ▸ lt j b i a)
  refine tendsto_nhds_unique_of_eventuallyEq (((continuous_rk.tendsto _).comp (states.inf_nhds tendsto_const_nhds)).const_mul _) (tendsto_det ?_ ?_)
    (fits.mono fun n k => rk_eq_det_of_tests (c := c) (testTrace c.spectrum) (fun A => c.solved.gives.of_test A.mem) f.1 (nonneg n) (adj n) (self n)
      (fun i a => ⟨.of_continuous (sy i a).continuous kβ.mul_left, (sy i a).2⟩) k fun i a => ?_)
  · intro i a
    simpa [mat, my, Zeros.ThetaDivisorTraces.Trace.one] using (tendsto_finsetSum s fun j b => (t i a j b).tendsto_mass).const_sub (g.w i)
  · exact fun i a j b n => ⟨_, _, approaches (d i a j b).1 (t i a j b), by simp [mat, n]⟩
  · rw [sum_add_distrib, my, sub_sub_cancel]; convert room i a using 1; simp; ring

theorem h0_along {a} (r : (g.extend s x a).Room s.insertNone) (f : Fits F s g.w x) :
    (∏ i ∈ s, (F i).width) * h0 ⊥ (g.along F s x) (a + ∑ i ∈ s, comass (x i)) = a * g.rank s + g.degree s (c.spectrum.classOf ∘ x) := by
  obtain ⟨G, l, d⟩ := exists_new F s (a + ∑ i ∈ s, comass (x i))
  have := rk_along r (Fits.extend (v := 0) ⟨f.1, by simp, by simpa using f.3⟩ d .zero (by simpa))
  rw [show Option.elim' (0 : Z → ℝ) (0 : I → Z → ℝ) = 0 by ext (_ | _) <;> rfl, along_extend d f.2, rank_extend, prod_insertNone] at this
  rw [← this, ← G.rk_Γ_T (g.off_along d) l]; simp; ring

theorem ht_along (r : g.Room s) (f : Fits F s g.w x) :
    (∏ i ∈ s, (F i).width) * ht (g.along F s x) = g.rank s * ∑ i ∈ s, comass (x i) - g.degree s (c.spectrum.classOf ∘ x) := by
  rw [← neg_sub]
  refine (Zeros.ThetaDivisorTraces.of_eventually_h0 (r := g.rank s) (subquotient_along_ambient f).1 ?_).2
  rw [← map_add_atTop_eq (∑ i ∈ s, comass (x i)), eventually_map]
  exact (eventually_room r f.2).mono fun a r => by rw [h0_along r f]; ring

end

theorem slopesGe_along (r : g.Spare s δ) (f : Fits F s g.w x) (m : ∀ i ∈ s, c.spectrum.Margin (x i) (δ i) (b i)) :
    SlopesGe 0 ⊥ (g.along F s x) (-∑ i ∈ s, comass (x i) - ∑ i ∈ s, b i) := by
  classical
  have q := isSubbundlePair_bot (subquotient_along_ambient f).1
  have room : g.Room s := r.mono fun i a => (m i a).nonneg.1
  rw [slopesGe_iff q, neg_sub, sub_neg_eq_add]
  refine le_of_tendsto (((continuous_h1 q).comp (continuous_add_const _)).continuousWithinAt (s := .Ioi (∑ i ∈ s, b i)))
    (eventually_nhdsWithin_of_forall fun a l => nonpos_of_mul_nonpos_right (le_of_eq ?_) (prod_pos (s := s) fun i _ => (F i).width_pos))
  have e := h0_sub_h1 ⊥ (g.along F s x) (a + ∑ i ∈ s, comass (x i))
  rw [ht_bot, rk_bot] at e
  rw [Function.comp]
  linear_combination h0_along (r.extend f.2 m l) f - (∏ i ∈ s, (F i).width) * e + ht_along room f - (a + ∑ i ∈ s, comass (x i)) * rk_along room f

theorem exists_slopesGe (r : g.Room s) (V : Submodule ℝ c.spectrum.N) [FiniteDimensional ℝ V] : ∃ C ≥ 0, ∀ (F : I → Axis c) x, Fits F s g.w x →
    (∀ i ∈ s, c.spectrum.classOf (x i) ∈ V) →
    SlopesGe 0 ⊥ (g.along F s x) (-∑ i ∈ s, comass (x i) - C * ∑ i ∈ s, ‖c.spectrum.classOf (x i)‖ ^ 2) ∧
    SlopesGe 0 ⊥ (ambient F s g.w x) (-∑ i ∈ s, comass (x i) - C * ∑ i ∈ s, ‖c.spectrum.classOf (x i)‖ ^ 2) := by
  obtain ⟨ε, p, r⟩ := exists_spare r
  refine ⟨spread V / ε, div_nonneg (spread_nonneg V) p.le, fun F x f v => ?_⟩
  have m (i a) := margin_spread (f.2 i a).1 (v i a) p
  simp only [mul_sum, div_mul_eq_mul_div]
  exact ⟨slopesGe_along r f m, slopesGe_ambient (fun _ => r.lt) f m⟩

end GaussianFoundations.Points.Construction.WeightedConfiguration
