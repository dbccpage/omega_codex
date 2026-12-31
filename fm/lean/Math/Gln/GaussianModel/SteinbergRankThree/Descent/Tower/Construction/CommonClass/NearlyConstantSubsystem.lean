import Gln.GaussianModel.RankTwo.Multipliers.SharedClass.BigLineBundle
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Balls.GaussianFlags.Main

namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties Filter Topology Roofs

theorem Origin₃.eventually_seed {K : Ground} (O : Origin₃ K) {X Ξ : Sys (Fun K.k)} {q : ℕ} {v c : ℝ} (x : K.S.Fixed X) (ξ : K.S.Fixed Ξ) (big : Surf.Ahead (K.S.cls X))
    (lt : v < Surf.dot ((q : ℝ) • K.S.cls X + K.S.cls Ξ) ((q : ℝ) • K.S.cls X + K.S.cls Ξ) / 2) (C : ℝ) (c0 : 0 < c) (c1 : c ≤ 1) :
    ∀ᶠ B in atTop, ∀ᶠ s : ℕ in atTop, ∃ᶠ u in often (hyperfilter ℕ : Filter ℕ), letI 𝓖 := K.S.V.family.scale u
      ∃ δ ∈ Set.Ioc (0 : ℝ) 1, ∃ P, 𝓖.Rational P ∧ O.variation B u P ≤ c * δ ∧
        𝓖.Seed (bundle u (fun _ => X) ^ s) (bundle u (fun _ => Ξ) ^ s) P (q + 1) (C * s) (v * s ^ 2) δ (c * δ) := by
  replace big : 0 < K.S.V.family.vol (K.S.V.family.cls fun _ => X) := by simpa [vol_eq_dot, dot_apply, Surf.dot_cls] using big.2
  obtain ⟨Y, Λ, ρ, G, y, l1, r1, g, h⟩ := exists_gauss_precedes (q := q) (v := v) x ξ big (by simpa only [one_smul] using (Surf.vol_smul_add q 1 X Ξ).ge.trans_lt' (by rwa [one_smul]))
  obtain ⟨M, seed⟩ := exists_seed x ξ big C c0 c1 h
  filter_upwards [eventually_variation_gauss O y (ε := c * (1 / (M + 1)) / (M + 1)) (by positivity)] with B small
  filter_upwards [eventually_gt_atTop M] with s lt
  refine frequently_often fun u u0 => (seed u u0 s lt.pos).mp ?_
  filter_upwards [slow_pos, slow_tendsto] with k k0 top ⟨m, m1, J, J1, t, e, seed⟩
  have pos (n) : 0 < (u * k) n := mul_pos (u0 n) (k0 n)
  replace top : Tendsto (u * k) (hyperfilter ℕ) atTop := tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left _ (u0 n)) top
  generalize u * k = u at e pos top seed
  have low (n) : u n ≤ t n := Nat.le_of_mul_le_mul_right ((e n).ge.trans (by gcongr; omega)) lt.pos
  have high (n) : (t n : ℝ) ≤ u n * s := mod_cast Nat.le_of_dvd (mul_pos (pos n) lt.pos) (Dvd.intro _ (e n))
  have t0 (n) := (pos n).trans_le (low n)
  have p := (h t t0 (tendsto_atTop_mono low top)).1
  have o : (K.S.V.family.scale u).Over _ := p.over
  refine ⟨1 / (J + 1), ⟨by positivity, div_le_one_of_le₀ (by simp) (by positivity)⟩, _, .pow (o.rational
    (a := fun i => ((K.S.V.family.scale t).deg ((fun t => sys ⊤ (G t)) ∘ t) i + 1) * s) fun i Λ => o.tilt_le Λ.cast_nonneg ?_).1 m, (O.variation_pow_le B u o m).trans ?_, by rwa [mul_one_div]⟩
  · refine (p.over.eventually_tilt_le Λ.cast_nonneg ((p.tilt_le i Λ).trans_lt (lt_add_one _))).mono fun n h => ?_
    simp only [unit_scale _ pos, unit_scale _ t0, Variety.family_unit, one_mul] at h ⊢
    have := deg_nonneg (𝓕 := K.S.V.family.scale t) ((fun t => sys ⊤ (G t)) ∘ t) i
    exact (Height.tilt_mono _ _ (by positivity) (by gcongr; exact low n)).trans (h.trans (by grw [high n]; linarith))
  · have := small u _ (G ∘ t) ρ r1 top (.of_forall fun n => ⟨by gcongr; exact (low n).trans (Nat.le_mul_of_pos_left _ l1), g (t n)⟩)
    refine (mul_le_mul_of_nonneg_left this m.cast_nonneg).trans (le_trans ?_ ((mul_div_cancel₀ (b := (M + 1 : ℝ)) _ (by positivity)).le))
    gcongr; exact_mod_cast m1.trans M.le_succ

end RankTwoForms
