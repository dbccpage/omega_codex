import Gln.GaussianModel.RankTwo.SecondReduction.PascalLine.TangentLine.RankConvergence
import Gln.GaussianModel.Foundations.Moduli.Tripod.Main
import Gln.GaussianModel.Foundations.Lines.Main

noncomputable section
namespace RankTwoForms.Integers.Pascal.Tangent
open GaussianFoundations GaussianFoundations.Moduli GaussianFoundations.Moduli.Tripod Lin.Sub Set Filter Topology
variable {L Ω : Lin} [World L] [Sheaves L] [Places L] [Tensor Ω] {c : SmoothCurve L} {ι : Type} [Finite ι] {V : Rough L ι} {ε : ℝ} (x : c.Valued Ω)

theorem valid_value (v : V.Valid) (a : V.In c.Alg) : (V.map (x ·)).Valid where
  unit_pos := v.unit_pos
  mono _ _ l := x.mono (a.2 _).1 (a.2 _).1 (v.mono l)
  anti_x _ _ l := x.mono (a.2 _).2.1 (a.2 _).2.1 (v.anti_x l)
  anti_m _ _ l := x.mono (a.2 _).2.2 (a.2 _).2.2 (v.anti_m l)
  zero_le t := le_inf (le_inf (x.mono a.1 (a.2 _).1 (v.le_A t)) (x.mono a.1 (a.2 _).2.1 (v.zero_x t))) (x.mono a.1 (a.2 _).2.2 (v.zero_m t))
  le _ := le_inf (x.mono (a.2 _).1 (a.2 _).2.1 (v.le_x le_rfl)) (x.mono (a.2 _).1 (a.2 _).2.2 (v.le_m le_rfl))

theorem near_value (v : V.Near ε) (alg : V.In c.Alg) (h : ∀ t ∈ Icc 0 ε⁻¹, ∀ a ∈ Icc 0 ε⁻¹, ∀ b ∈ Icc 0 ε⁻¹,
    exc ((V.map (x ·)).step (t, a, b)) (x V.zero) / V.unit ≤ max (t - a - b) 0 + ε) : (V.map (x ·)).Near ε := by
  refine ⟨valid_value x v.1 alg, fun t p a q b r => abs_le.2 ⟨(abs_le.1 (v.2 t p a q b r)).1.trans ?_, sub_le_iff_le_add'.2 (h t p a q b r)⟩⟩
  have k := c.Alg.inf (alg.2 t).1 (alg.2 a).2.1
  have l := rk_mono ((x.inf_le k (alg.2 b).2.2).trans (inf_le_inf_right _ (x.inf_le (alg.2 t).1 (alg.2 a).2.1)))
  refine sub_le_sub_right (div_le_div_of_nonneg_right ?_ v.unit_pos.le) _
  grw [excess_of_ge₂ (le_inf (le_inf (v.le_A t) (v.zero_x a)) (v.zero_m b)), ← x.rk_eq (c.Alg.inf k (alg.2 b).2.2), l, ← x.rk_eq alg.1]
  exact sub_le_iff_le_add'.2 (rk_le_rk_add_excess ..)

theorem excess_value_sup {Y Z : L.Sub ι} (y : c.Alg Y) (z : c.Alg Z) : exc (x (Y ⊔ Z)) (x Y ⊔ x Z) = exc Y Z - exc (x Y) (x Z) := by
  rw [excess_of_ge₂ (x.sup_le y z), exc, exc, x.rk_eq (c.Alg.sup y z), x.rk_eq z]; ring

private def induce (s : Stage) (j : Fin 3) (f : ℝ → ℝ) : Ω.Sub (Fin s.n × Fin s.k × Fin s.k) := .pi fun i =>
  (x (flag c s j (f (s.w + i * s.δ))) ⊔ x (c.order s (s.w + i * s.δ + s.δ))) ⊓ x (c.order s (s.w + i * s.δ))

variable (c)

private theorem eventually_induce (p : 0 < ε) (j f) : ∀ᶠ s in c.stages, ∀ (Ω : Lin) [Tensor Ω] (x : c.Valued Ω), Moved c x →
    exc (x (induce c.self s j f)) (induce x s j f) ≤ ε * (c.tripod s x).unit := by
  have l := Real.log_pos one_lt_two
  refine c.eventually_stages (r := Real.log 2 / 2 / 3) (by positivity) 0 fun χ tame one supp w δ n w₀ d _ _ => ?_
  rw [Nat.cast_zero] at w₀
  filter_upwards [eventually_curry_iff.1 (eventually_all.2 fun i : Fin n => eventually_area c (w := w + i * δ + δ) (half_pos l) tame one supp
    (by positivity) j (f (w + i * δ)) (half_pos (mul_pos p d))), eventually_mem_nhdsWithin] with h H (h₀ : 0 < h)
  filter_upwards [H] with k H Ω _ x m
  have ρ : 0 < (1 - Real.exp (-h)) ^ 2 := pow_pos (by simpa) _
  have y := alg_flag c ⟨χ, w, δ, n, h, k⟩ j; have z t := (c.onLegs_order ⟨χ, w, δ, n, h, k⟩ t).1
  simp only [induce, c.self_apply]
  rw [x.map_pi fun _ => c.Alg.inf (c.Alg.sup (y _) (z _)) (z _), excess_pi₂]
  refine (Finset.sum_le_card_nsmul _ _ (ε * δ * (1 - Real.exp (-h)) ^ 2) fun i _ => ?_).trans_eq (by simp [SmoothCurve.tripod]; ring)
  grw [x.inf_le (c.Alg.sup (y _) (z _)) (z _), excess_inf_right_le, excess_value_sup x (y _) (z _), ← div_le_iff₀ ρ, sub_div, ← add_halves (ε * δ)]
  exact (Real.sub_le_dist ..).trans ((dist_triangle_right ..).trans
    (add_le_add (H i L c.self c.isRegular_self (c.free_self _)).le (H i Ω x m.1 (m.free (half_lt_self l))).le))

private theorem zero_le {s} (v : c.ValidStage s) : (c.tripod s x).zero ≤ x (c.tripod s c.self).zero := by
  have l : c.lower s ≤ c.upper s := pi_mono fun _ => c.order_anti s (by have := v.w; have := v.δ; positivity) (by simp [v.δ.le])
  simp [c.tripod_eq, Rough.map, SmoothCurve.raw, l]

theorem moved_self : Moved c c.self := .embed _

theorem eventually_near_value (p : 0 < ε) : ∀ᶠ s in c.stages, ∀ (Ω : Lin) [Tensor Ω] (x : c.Valued Ω), Moved c x →
    ((c.tripod s c.self).map (x ·)).Near ε := by
  have l := Real.log_pos one_lt_two
  have d : 0 < ε / 7 := by positivity
  obtain ⟨F, mem, mesh⟩ := Germ.exists_mesh (inv_pos.2 p).le d
  replace mem a m : a ∈ Icc 0 (ε / 7)⁻¹ := Icc_subset_Icc_right (inv_anti₀ d (by linarith)) (mem a m)
  filter_upwards [(Converges.out c 0 (half_pos l) d).diag_of_prod, F.eventually_all.2 fun t _ => eventually_induce c d 0 (· - t),
    F.eventually_all.2 fun t _ => eventually_all.2 fun j => eventually_induce c d j fun _ => t, c.eventually_validStage] with s near hA hX valid Ω _ x m
  have v := (near L c.self c.isRegular_self (c.free_self _)).left; have v' := valid_value x v.1 (c.alg_tripod s)
  refine near_value x (v.of_le d (by linarith)) (c.alg_tripod s) fun t₀ ht a₀ ha b₀ hb => ?_
  obtain ⟨_, -, t, mt, _, lt, _⟩ := mesh _ ht; obtain ⟨a, ma, _, -, la, _, _⟩ := mesh _ ha; obtain ⟨b, mb, _, -, lb, _, _⟩ := mesh _ hb
  obtain ⟨_, _, _, ⟨j⟩⟩ := Tripod.exists_complete Ω
  have r := ((Rough.near_map j.toEmb).1 (c.tripod_extend s x j ▸ (near _ _ (m.extend j).1 ((m.extend j).free (half_lt_self l))).left)).2
    t (mem _ mt) a (mem _ ma) b (mem _ mb)
  replace r := (div_le_iff₀ v.unit_pos).1 (sub_le_iff_le_add.1 (abs_le.1 r).2)
  have e := (excess_inf_inf ..).trans (add_le_add ((excess_inf_inf ..).trans (add_le_add (hA t mt Ω x m) (hX a ma 1 Ω x m))) (hX b mb 2 Ω x m))
  refine (div_le_iff₀ v.unit_pos).2 ((excess_mono₃ (inf_le_inf (inf_le_inf (v'.mono lt) (v'.anti_x la)) (v'.anti_m lb)) (zero_le c x valid)).trans
    (((excess_triangle₄ ..).trans (add_le_add e r)).trans ?_))
  have : max (t - a - b) 0 ≤ max (t₀ - a₀ - b₀) 0 + 3 * (ε / 7) := max_le (by linarith [le_max_left (t₀ - a₀ - b₀) 0]) (by positivity)
  rw [show (c.tripod s x).unit = (c.tripod s c.self).unit from rfl]
  linarith [mul_le_mul_of_nonneg_right this v.unit_pos.le]

end RankTwoForms.Integers.Pascal.Tangent
