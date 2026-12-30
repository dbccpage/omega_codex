import Gln.GaussianModel.RankTwo.SecondReduction.Series.Layers.GluingGerms
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Layers.ShrinkingTiles
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Units.Defs

noncomputable section
namespace RankTwoForms.Integers
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology ValuedField Square Planes Set
open RankTwoForms.Integers.Cells (cell cells Local eventually_cells eventually_stages)
open Maass.Reduction.ValuationRanks.Valuations (ord)
open Real (exp)

variable {τ : Scale} {L : Lin} [World L] {ι κ : Type} [Finite ι] [Finite κ]

theorem rk_map_inf_pow {Ω : Lin} [Ranked Ω] (x : Spec L Ω) {K T : L.Sub Unit} {Z : L.Sub (ι ⊕ κ)} (l : K.pow _ ≤ Z) (c : exc (x K) (x T) = 1 - rk T) :
    rk ((x Z).map .fst) ≤ rk ((x (Z ⊓ T.pow _)).map .fst) + Nat.card ι * (1 - rk T) := by
  have a : exc (Lin.Sub.ker .fst ⊓ (x K).pow (ι ⊕ κ)) ((x T).pow _) ≤ exc (x Z ⊓ Lin.Sub.ker .fst) ((x T).pow _) := by grw [← l, Lax.map_pow, inf_comm]
  grw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_assoc, ← Lin.Sub.pow_inf, HugePrime.rk_pow_inf_ker, HugePrime.rk_pow_inf_ker, ← mul_sub, ← excess_eq_rank_sub_rank_inf₂, c, inf_right_comm,
    ← Lax.map_pow, ← Lax.inf_le] at a
  have b := excess_mono₃ (le_top (a := Z)) (le_refl (T.pow _))
  rw [excess_eq_rank_sub_rank_inf₂, excess_of_ge₂ le_top, rk_top, rk_pow, Nat.card_sum, Nat.cast_add, ← x.rk_eq Z, ← x.rk_eq (_ ⊓ _)] at b
  linarith [rk_exact .fst (x Z), rk_exact .fst (x (Z ⊓ T.pow _))]

variable [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} {W : AllFields τ L} {Φ : HugePrime Q W} {S : Set Site} {ε θ : ℝ} {u : Posn} {p : RayPrime}

theorem Room.test_mem (r : Room Q) (F l T pos) (x : Local Φ p) (t : 0 < θ) {θ'} (o : θ * (Q.unit (p, x.v) / Φ.unit / ord (power W p 1) x.v) ≤ θ')
    {Z : L.Sub (ι ⊕ κ)} (k : (F.K tileProfile).pow _ ≤ Z) : |(r.layer F l T pos).test (power W p 1) x.v θ' .fst Z - Nat.card ι| * T.area ≤
      F.width * (Nat.card ι - rk ((x.red θ Z).map .fst)) + (F.width * exc Z ((F.K T.lo).pow _) - Nat.card ι * mass T.lo) := by
  have m : mass T.lo = F.width * (rk (F.T r.w) - rk (r.layer F l T pos).M) := by
    rw [mul_sub, F.rk_T r.pos.le l, layer, F.rk_K_T T.lo_mem.1.profile (r.margin T.lo_mem).mass_le l]; ring
  have b : exc (Z ⊓ (F.T r.w).pow _) ((r.layer F l T pos).cut Z) ≤ exc Z ((F.K T.lo).pow _) := by
    grw [Layer.cut, ← le_sup_left, layer, Lin.Sub.pow_inf, ← inf_assoc, excess_inf_right_le]; simp [excess_eq_rank_sub_rank_inf₂]
  rw [← r.size_layer F l T pos, m]
  generalize r.layer F l T pos = Λ at *
  have q : 0 < θ / Φ.unit * Q.unit (p, x.v) := mul_pos (div_pos t Φ.unit_pos) x.unit_pos
  have a := rk_map_inf_pow (x.red θ).toSpec (T := F.T r.w) k (by
    rw [x.excess_red_eq_reductionRankModulo t, reductionRankModulo, (F.clean_K_T gentle_tileProfile.profile r.mass_lt.le l _).excessUpToDepth_eq_of_clean q.le, mul_div_cancel_left₀ _ q.ne', exc, sup_comm,
      F.T_sup_K gentle_tileProfile.profile r.mass_lt.le]; simp)
  grw [rk_le_rk_add_excess ((x.red θ (Z ⊓ _)).map .fst) ((x.red θ (Λ.cut Z)).map .fst), excess_map_le₃, (x.red θ).excess_spec_le, b] at a
  have lo := monotone_testAt (power W p 1) x.v (Mat.fst.comp .fst + .snd) ((Λ.cut Z).prod (Λ.N.pow ι)) o
  have hi := testAt_le_rk_map (power W p 1) x.v θ' (Mat.fst.comp .fst + .snd) ((Λ.cut Z).prod (Λ.N.pow ι))
  dsimp only at lo
  grw [← x.rk_map_red t, Lax.map_prod, ← rk_mono (a := (x.red θ (Λ.cut Z)).map .fst) (b := Lin.Sub.map _ _)
    (map_le_iff.2 fun y m => ⟨Sum.elim y 0, by simpa, by simp [Pi.add_def]⟩)] at lo
  grw [map_fibre, sup_le (map_le_iff.2 ((Λ.cut_le Z).trans (pow_le_comap _ .fst))) Λ.pow_le, rk_pow] at hi
  rw [Layer.test, div_sub' Λ.size_pos.ne', abs_div, abs_of_pos Λ.size_pos, mul_left_comm, div_mul_cancel₀ _ Λ.size_pos.ne', Layer.size, rk_pow,
    abs_of_nonpos (by linarith)]
  nlinarith [F.width_pos]

namespace HugePrime

theorem depth_bump_le (Φ : HugePrime Q W) (u) : Φ.depth tileProfile u ≤ 2 * Φ.unit := by
  have := Φ.unit_pos
  rcases le_total |u.1| 4⁻¹ with l | l
  · grw [depth, bump_le_one, exp_le_two ((abs_le.1 l).2.trans (by norm_num))]; linarith
  · simp [depth, bump_eq_zero₂ l, this.le]

theorem Near.into {R : Φ.K.Mod ι} {Z} (z : Φ.Near S u (2 * Φ.unit) R Z) (e : 0 < ε) : ∀ᶠ s in cells Q S,
    ∃ Y, Y ⊔ (s.2.K (cell u s.1 2)).pow ι = Z s ∧ ∀ᶠ α in shortThinStrips, ∀ t ∈ boxAt u s.1, Φ.outside s.2 tileProfile α Y R t ≤ ε := by
  obtain ⟨A, ψ, C, a, rfl, p, c, d, h⟩ := z
  have k : Continuous fun t => len (A t) (A u ⊔ ball (Φ.depth tileProfile t)) / (Φ.unit * exp t.1) := by
    have c := Φ.continuous_depth gentle_tileProfile.continuous
    refine .div ?_ (by fun_prop) fun t => (Φ.scale_pos t).ne'
    simpa only [Taylor.len_sup_sup_right] using! continuous_len (a.continuous_sup continuous_id c) (a.continuous_sup (continuous_const (y := u)) c)
      fun t => by have := a.le (id t); within
  replace k := eventually_cell (((k.tendsto u).eventually_le_const (u := ε / 2) (by simpa [len_of_le])).and
    (((Φ.continuous_depth c).tendsto u).eventually_const_le d))
  have m : ∀ᶠ ℓ in 𝓝[>] 0, C * (ℓ * mass (cell u ℓ 1)) ≤ ε / 2 := by
    filter_upwards [Taylor.eventually_small (f := fun ℓ => |C| * (ℓ * (ℓ * (exp (-u.1) * 1)))) (c := ε / 2) (by simpa), self_mem_nhdsWithin] with ℓ h (p : 0 < ℓ)
    have q := Cells.profile_cell (u := u) (ℓ := ℓ) zero_le_one
    have := q.mass_nonneg
    grw [← h, ← mass_strip (ξ := u) (h := exp _ * 1) p.le, ← mass_mono q (profile_strip (by positivity)) (Cells.cell_le_strip zero_le_one), ← le_abs_self]
  filter_upwards [h, Cells.tendsto_factor.eventually (eventually_off S), Cells.tendsto_length.eventually (m.and k)] with s ⟨Y, y, z⟩ f ⟨m, k⟩
  refine ⟨Y, by simpa [deep, Φ.unit_pos.ne'] using z, ?_⟩
  filter_upwards [y.into, eventually_isProfileOfMassLeWidth s.2] with α y r t i
  have ⟨k, k'⟩ := k t i
  grw [Φ.outside_le_add r ((a.mono f).lies t) ((a.mono f).lies u) (a.le t), k,
    Φ.outside_mono r le_rfl (sup_le_sup_left (ball_le_ball ((Φ.depth_bump_le t).trans k')) _), y t]
  linarith

theorem eventually_total_le {a : Φ.Star.Map ι κ} {Y} (f : ∀ n, Φ.Family S fun _ => Y n)
    (y : Φ.pow.limMod Y ⊔ ball (2 * Φ.unit) = lat a.graph ⊔ ball (2 * Φ.unit)) (e : 0 < ε) :
    ∀ᶠ n in hyperfilter ℕ, ∀ χ ∈ gentleProfilesBelowTileProfile, Φ.total χ (fun _ => Y n) ≤ (Nat.card ι + ε) * mass χ := by
  have d := mul_pos two_pos Φ.unit_pos
  have r := Φ.pow.tendsto_rkMod (by simp) Y d
  rw [rkMod_of_le (Φ.pow.limMod_le_ball _), ← len_sup, y, len_sup, len_lat_ball _ d.le, mul_div_cancel_left₀ _ d.ne', a.rk_graph] at r
  filter_upwards [r.eventually_le_const (lt_add_of_pos_right _ e)] with n r χ ⟨g, l⟩
  rw [mass, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_mono ((f n).integrable g.profile) (g.profile.integrable.const_mul _) fun u => ?_
  rcases (g.nonneg u).eq_or_lt with p | p
  · simp [depth, ← p, len_of_le ((f n).le u)]
  rw [mul_one, rkMod_of_le ((f n).le u)] at r
  exact (div_le_iff₀ p).1 ((div_div ..).trans_le ((len_div_mono ((f n).le u) (mul_pos (Φ.scale_pos u) p) ((Φ.depth_mono (l u)).trans (Φ.depth_bump_le u))).trans r))

variable {a : Φ.Star.Map ι κ} (h : Φ.IntegralOn S p a)
include h

theorem IntegralOn.exists_taylor : ∃ Y, (∀ n, Φ.Family S fun _ => Y n) ∧ Φ.pow.limMod Y ⊔ ball (2 * Φ.unit) = lat a.graph ⊔ ball (2 * Φ.unit) ∧
    ∀ (J : Finset (RayPrime × ℕ)), ∀ ε > 0, ∀ᶠ n in hyperfilter ℕ, ∀ᶠ F in wide Q S, ∃ Z, Φ.IsTaylor F tileProfile ε (fun _ => Y n) Z ∧
      ∀ j ∈ J, Φ.IntegralOn S j.1 a → ∀ x : Local Φ j.1, F.width * (Nat.card ι - rk ((x.red (1 / (j.2 + 1)) Z).map .fst)) ≤ ε := by
  have o := Φ.unit_pos
  have d : 0 < 2 * Φ.unit := by positivity
  obtain ⟨Z, z⟩ := h.germs d
  have ⟨Y, y, near⟩ := z
  have f (n) : Φ.Family S fun _ => Y n := have ⟨_, _, _, a, e, _⟩ := near n 0; e ▸ .const (a.lies 0) (a.le 0)
  replace y := congrArg raiseMod y
  rw [limRed, raiseMod_fibMod _ d, raiseMod_redMod _ d, inf_eq_left.2 (Φ.pow.limMod_le_ball _)] at y
  refine ⟨Y, f, y, fun J η e => ?_⟩
  obtain ⟨ε, e, small⟩ := exists_pos_mul_lt e (16 + mass tileProfile)
  have onto : (redMod (2 * Φ.unit) a.graph).map .fst = ⊤ := eq_of_le_of_rk_le le_top (by
    have := (pol_le_iff (a := a)).2 h.act
    rw [Reduction.ValuationRanks.Valuations.pol_eq] at this
    grw [← test_eq_rk _ _ d, ← rk_map_red_le_test _ _ d, rk_top]; linarith)
  have q := mul_pos d e
  have all := (eventually_all_finset J).2 fun j _ => eventually_imp_distrib_left.2 fun k : Φ.IntegralOn S j.1 a =>
    eventually_gauge.1 (Tendsto.eventually_le_const q ((k.keeps d).le (θ := 1 / (j.2 + 1)) d z germ_top onto.ge (by positivity)))
  filter_upwards [all, eventually_total_le f y e, eventually_stages.1 ((Metric.tendsto_nhds.1 ((germ_top (ι := ι ⊕ κ)).tendsto_excess₂ d z 1) _ q).and
    (((germ_top (ι := ι)).tendsto_excess₂ d (z.map .fst) 1).eventually_le_const (u := 2 * Φ.unit * ε) (by simpa [onto] using q)))] with n all r k
  have := Φ.glue (P := insert (.generic Q) {y | ∃ j ∈ J, Φ.IntegralOn S j.1 a ∧ ∃ x : Local Φ j.1, y = .place x (θ := 1 / (j.2 + 1)) (by positivity)})
    (Y := Y n) (tendsto_atTop.2 (eventually_wide S)) e fun u => ?_
  · filter_upwards [this, eventually_wide S (mass tileProfile)] with F ⟨Z, i, k⟩ w
    have m := mul_nonneg gentle_tileProfile.profile.mass_nonneg e.le
    refine ⟨Z, ⟨i.mono (by linarith), ?_⟩, fun j i h x => (k _ (.inr ⟨j, i, h, x, rfl⟩)).trans (by linarith)⟩
    have t := r _ bump_mem_profilesBelowBump
    have x := excess_triangle₄ ⊤ (Z.map .fst) ((F.K tileProfile).pow ι)
    grw [Taylor.excess_map_eq_excess_comap₃, ← pow_le_comap, excess_of_ge₂ le_top, excess_of_ge₂ le_top, rk_top, rk_pow] at x
    have : F.width * (Nat.card ι - rk (Z.map .fst)) ≤ _ := k _ (.inl rfl)
    nlinarith [F.rk_K gentle_tileProfile.profile w, F.width_pos]
  refine ((eventually_cells.1 ((k u).and (((near n u).into e).and ((eventually_all_finset J).2 fun j m =>
    eventually_imp_distrib_left.2 fun i => all j m i u)))).and self_mem_nhdsWithin).mono fun ℓ ⟨h, pos⟩ => h.mono fun F ⟨⟨c, g⟩, ⟨X, x, i⟩, l⟩ => ⟨X, i, ?_⟩
  have m := Cells.mass_cell_pos (u := u) pos
  have m' := (Cells.profile_cell (u := u) (ℓ := ℓ) zero_le_two).mass_nonneg
  have w (t) : F.width * t = Φ.weight u (ℓ, F) * t / (2 * Φ.unit) * mass (cell u ℓ 2) := by rw [Cells.mass_cell, weight]; field_simp
  have v {t} (l : Φ.weight u (ℓ, F) * t ≤ 2 * Φ.unit * ε) : F.width * t ≤ ε * mass (cell u ℓ 2) :=
    (w t).trans_le (mul_le_mul_of_nonneg_right ((div_le_iff₀' d).2 l) m')
  have k : (Φ.deep u (2 * Φ.unit) (ℓ, F)).pow ι ≤ (Z (n, u, ℓ, F)).map .fst := by
    grw [← x, ← le_sup_right, pow_sum]; simp [deep, o.ne']
  rw [show X ⊔ (F.K (cell u ℓ 2)).pow _ = _ from x]
  refine ⟨?_, forall_mem_insert.2 ⟨v (by simpa [exc, k] using! g), ?_⟩⟩
  · rw [w, ← sub_mul, abs_mul, abs_of_nonneg m', div_sub' d.ne', abs_div, abs_of_pos d]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀' d).2 (by simpa [exc, Real.dist_eq] using c.le)) m'
  · rintro _ ⟨j, m, i, x, rfl⟩; exact v (by simpa [Cells.reduced, gauge, exc] using! l j m i x)

theorem IntegralOn.exists_series (s : Stage Q) (off : S ⊆ s.sitesᶜ) : ∃ Y Z, s.Series (fun n _ => Y n) Z ∧
    Φ.pow.limMod Y ⊔ ball (2 * Φ.unit) = lat a.graph ⊔ ball (2 * Φ.unit) ∧ ∀ p (m : ℕ), ∀ ε > 0, ∀ᶠ i : ℕ × ℕ in twice, Φ.IntegralOn S p a →
      ∀ x : Local Φ p, (s.F i.2).width * (Nat.card ι - rk ((x.red (1 / (m + 1)) (Z i)).map .fst)) ≤ ε := by
  obtain ⟨Y, f, y, h⟩ := h.exists_taylor
  obtain ⟨Z, h⟩ := exists_diagonal (l := twice) (p := fun (j : (RayPrime × ℕ) × ℕ) (i : ℕ × ℕ) Z => Φ.IsTaylor (s.F i.2) tileProfile (1 / (j.2 + 1)) (fun _ => Y i.1) Z ∧
    (Φ.IntegralOn S j.1.1 a → ∀ x : Local Φ j.1.1, (s.F i.2).width * (Nat.card ι - rk ((x.red (1 / (j.1.2 + 1)) Z).map .fst)) ≤ 1 / (j.2 + 1))) fun J => by
    classical
    refine eventually_twice.2 ((h (J.image Prod.fst) (1 / (J.sup Prod.snd + 1)) (by positivity)).mono fun n h =>
      ((s.tendsto off).eventually h).mono fun m ⟨Z, t, k⟩ => ⟨Z, fun j m => ?_⟩)
    have := Nat.one_div_le_one_div (α := ℝ) (J.le_sup (f := Prod.snd) m)
    exact ⟨t.mono this, fun i x => (k _ (Finset.mem_image_of_mem _ m) i x).trans this⟩
  refine ⟨Y, _, .of_sup (Z := Z) (fun n => (f n).mono off) fun ε e => ?_, y, fun p m ε e => ?_⟩ <;> obtain ⟨n, l⟩ := exists_nat_one_div_lt e
  · exact (h ((p, 0), n)).mono fun _ h => h.1.mono l.le
  · refine (h ((p, m), n)).mono fun i h k x => ((h.2 k x).trans l.le).trans' ?_
    have := (s.F i.2).width_pos
    gcongr; exact le_sup_left

theorem IntegralOn.integral [HasCopies L] {s : Stage Q} (off : S ⊆ s.sitesᶜ) {z} (o : s.Zoom z) (pos : 0 < z.2) (lt : z.2 < tileProfile z.1) (g : On s.sitesᶜ (red a.graph))
    {P : Set RayPrime} (all : ∀ p ∈ P, Φ.IntegralOn S p a) :
    (o.leadingTermTests Φ pos).reading.Integral W {x | x.1 ∈ P ∧ 0 < Q.unit x ∧ 0 < ord (power W x.1 1) x.2} (red a.graph) := by
  obtain ⟨Y, Z, r, y, h⟩ := h.exists_series s off
  have q : 0 < (Φ.spot z).2 := mul_pos (Φ.scale_pos _) pos
  have d : 0 < 2 * Φ.unit := mul_pos two_pos Φ.unit_pos
  have e : ∀ᶠ t in 𝓝 (Φ.spot z).2, lead t (Φ.pow.limMod Y) = red a.graph := by
    filter_upwards [Ico_mem_nhds q ((mul_lt_mul_of_pos_left lt (Φ.scale_pos _)).trans_le (Φ.depth_bump_le z.1))] with t m
    simpa [m.2, lead_lat _ m.1] using congrArg (lead t) y
  have k := Leads.of_equicontinuous (V := Φ.pow) (A := fun n _ => Y n) q (fun n => (r.family n).le)
    (continuousAt_const.congr (e.mono fun _ e => congrArg rk e.symm)) fun θ ε e => ⟨_, univ_mem, by simp [len_of_le, e.le]⟩
  have total (T : Tile) {ε} (e : 0 < ε) : ∀ᶠ i : ℕ × ℕ in twice, (s.F i.2).width * exc (Z i) (((s.F i.2).K T.lo).pow _) - Nat.card ι * mass T.lo ≤ ε := by
    obtain ⟨δ, e, l⟩ := exists_pos_mul_lt e (extent T.lo + mass T.lo)
    filter_upwards [r.taylor δ e, tendsto_twice.eventually (eventually_total_le r.family y e)] with i t b
    linarith [(t.toInto.smaller T.lo_mem.2).width_mul_excess_le_total_add (r.off ..) T.lo_mem.1.profile, b _ T.lo_mem]
  refine ⟨g, by simp, _, Layers.Tests.rel _ ⟨_, _, r, e.self_of_nhds ▸ k, rfl⟩,
    ⨅ j : (RayPrime × ℕ) × ℕ, 𝓟 {i | Φ.IntegralOn S j.1.1 a → ∀ (x : Local Φ j.1.1) θ, 1 / (j.1.2 + 1) * (Q.unit (j.1.1, x.v) / Φ.unit / ord (power W j.1.1 1) x.v) ≤ θ →
      |(o.layers.layer i).test (power W j.1.1 1) x.v θ .fst (Z i.2) - Nat.card ι| ≤ 1 / (j.2 + 1)},
    le_iInf fun j => le_principal_iff.2 (eventually_curry_iff.2 (.of_forall fun k => ?_)), inferInstance, .of_forall fun v p ⟨i, u, w⟩ θ t => ?_⟩
  · have p := o.pos k
    have e : 0 < 1 / (j.2 + 1) * (o.T k).area / 2 := by positivity
    filter_upwards [h j.1.1 j.1.2 _ e, total (o.T k) e] with i h t k x θ l
    exact le_of_mul_le_mul_right ((s.test_mem _ _ _ _ x (by positivity) l (r.le i)).trans (by linarith [h k x])) p
  obtain ⟨x, rfl⟩ := Cells.exists_local Φ u w
  obtain ⟨m, l⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (Q.unit (p, x.v) / Φ.unit / ord (power W p 1) x.v)).eventually_le_const (u := θ) (by simpa)).exists
  refine Metric.tendsto_nhds.2 fun ε e => (exists_nat_one_div_lt e).elim fun n e => mem_iInf_of_mem ((p, m), n) fun j h => ?_
  simpa [Layer.test, Layers.Tests.reading] using! (h (all _ i) x θ l).trans_lt e

end HugePrime
end RankTwoForms.Integers
