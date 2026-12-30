import Gln.GaussianModel.RankTwo.Multipliers.Jets.Inclusion
import Gln.GaussianModel.RankTwo.Multipliers.Jets.ConstantSystems
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Jets.JetInclusion
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Jets.ConstantRelations

namespace RankTwoForms.MovingFatPoint
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology

variable {K : Ground} {O : Origin₃ K} {B : Ball} {u : ℕ → ℕ} {T : MovingFatPoint O B u} {X Y G P U : ℕ → Sys (Fun K.k)} {δ : ℝ}

variable (T X G) in
structure Trim : Prop where
  «over» : (K.scaled u).Over G
  incl : (K.scaled u).Incl G (T.jets X)
  covers : (K.scaled u).Covers G (T.jets X)
  skew (i) {a b : ℝ} : 0 ≤ a → 0 ≤ b → (K.scaled u).skew G i a b = (K.scaled u).skew (T.jets X) i a b
  variation (B' v) : O.variation B' v G ≤ O.variation B' v (T.jets X)
  size : Tendsto (fun n => (G n).size / (G n).rank) (hyperfilter ℕ) (𝓝 (T.vol X / O.weight B))

namespace Trim
variable (g : T.Trim X G)
include g

theorem tilt (i) {a : ℝ} (p : 0 ≤ a) : (K.scaled u).tilt G i a = (K.scaled u).tilt (T.jets X) i a := by
  simpa only [Varieties.skew, Norms.skewHt_self] using! g.skew i p p

theorem deg : (K.scaled u).deg G = (K.scaled u).deg (T.jets X) := by ext; simp [Varieties.deg, g.tilt]

theorem rational (j : (K.scaled u).Rational (T.jets X)) : (K.scaled u).Rational G := ⟨g.over, fun i => by simpa [g.tilt] using j.bdd i⟩

theorem cls (j : (K.scaled u).Rational (T.jets X)) : (K.scaled u).cls G = (K.scaled u).cls (T.jets X) :=
  (g.incl.cls_le g.over j).antisymm (g.covers.cls_le (g.rational j) j)

theorem tail {a : ℝ} (p : 0 ≤ a) : (K.scaled u).tail G a = (K.scaled u).tail (T.jets X) a := by simp only [Varieties.tail, g.deg, g.tilt _ p]

theorem upper (i) {a : ℝ} (p : 0 ≤ a) : (K.scaled u).upper G i a = (K.scaled u).upper (T.jets X) i a := by simp [Varieties.upper, g.deg, g.skew, p]

theorem lower (i) {a : ℝ} (p : 0 ≤ a) : (K.scaled u).lower G i a = (K.scaled u).lower (T.jets X) i a := by simp [Varieties.lower, g.deg, g.skew, p]

end Trim

theorem Serves.trim (x : T.Serves X) (h : ∀ᶠ n in hyperfilter ℕ, Jets.Trims K.S.V.const (G n) (T.jets X n))
    (t : Tendsto (fun n => (G n).size / (T.frame.κ n * exc (T.probe n).part (T.probe n).kernel * (X n).rank)) (hyperfilter ℕ) (𝓝 (T.vol X))) : T.Trim X G where
  «over» := x.over_jets.mp (h.mono fun _ h => h.over)
  incl := Varieties.incl_of_zero (h.mono fun _ h => h.incl)
  covers := Varieties.covers_of_zero (h.mono fun _ h => h.covers)
  skew i a b p q := (K.scaled u).lim_congr <| by
    filter_upwards [h, x.over_jets] with n h o
    have z := ((K.scaled u).unit_pos n).le
    exact congrArg (· / _) (h.skew_eq K.S.V.rich o (K.S.V.height i) (mul_nonneg p z) (mul_nonneg q z))
  variation B' v := O.variation_le_of_trims B' v x.over_jets h
  size := by
    refine (div_one (T.vol X) ▸ (t.div x.rank one_ne_zero).div_const (O.weight B)).congr' ?_
    filter_upwards [h, x.rational.over] with n h o
    have := o.pos; have := T.small.weight_pos; have := T.frame.isPad.unit_pos n; have := (T.probe n).pos
    rw [Pi.div_apply, h.rank_eq, mass]; field_simp

theorem Serves.incl (x : T.Serves X) (y : T.Serves Y) (h : (K.scaled u).Incl X Y) : (K.scaled u).Incl (T.jets X) (T.jets Y) := fun δ d => by
  obtain ⟨ε, e, small, le⟩ : ∃ ε > (0 : ℝ), ε ≤ 1 / 2 ∧ ε ≤ δ / 48 := ⟨_, by positivity, min_le_left .., min_le_right ..⟩
  filter_upwards [h ε e, x.rational.over, y.rational.over, x.dist_value_sub y e small] with n h x y value
  unfold jets
  generalize T.probe n = p at *
  obtain ⟨U, N, A, Q, N', A', ⟨-, dis, q, n₁, a₁⟩, off, kq, z, eX, eY, l, near, gen⟩ := Jets.exists_incl_off h p.countable
  rw [← eY, Sys.rank_sys] at near gen
  rw [Hulls.dist_inf_eq] at near
  have q' : On Uᶜᶜ Q := by simpa
  have ρ := (Hulls.excess_le_add_inf₂ (N ⊓ Q) A A').trans (add_le_add le_rfl ((le_add_of_nonneg_left (exc_nonneg ..)).trans near))
  rw [excess_inf_eq_mul_rk₂ n₁ a₁ q'] at ρ
  obtain ⟨dist, share⟩ := value U N A Q N' A' ⟨dis, q, n₁, a₁⟩ off kq eX eY l ((le_add_of_nonneg_right (exc_nonneg ..)).trans near) gen ρ
    (by nlinarith only [ρ, excess_mono₃ l (le_refl A'), small, exc_nonneg N' A'])
  rw [← eX, ← eY, p.jets_sys (Sys.over_sys.1 (eX ▸ x)).1 off.1 off.2.1, p.jets_sys (Sys.over_sys.1 (eY ▸ y)).1 off.2.2.1 off.2.2.2]
  refine .of_mul_const (.mono (ε := 48 * ε) ?_ (by linarith)) kq z
  rw [sys_mul (Class.inf _ (On.compl p.on_part dis.symm) n₁) (On.mono (p.on_value n₁ a₁) (Set.union_subset dis.subset_compl_right subset_rfl)) q' (Class.bot _), sup_bot_eq]
  exact Sys.incl_sys (inf_assoc _ N Q ▸ inf_le_inf_left _ l) dist (share.trans (mul_le_mul_of_nonneg_right (by linarith) (exc_nonneg ..)))

theorem Line.exists_trims (x : T.Line X) (y : T.Line Y) (h : (K.scaled u).Incl X Y) : ∃ G H, T.Trim X G ∧ T.Trim Y H ∧ (K.scaled u).Incl G H := by
  obtain ⟨ε, pos, lim, e⟩ := exists_slow_pos fun ε e => eventually_imp_distrib_left.2 (x.eventually_trims y h e)
  obtain ⟨G, e⟩ := skolem.1 ((lim.eventually_le_const one_half_pos).mp e)
  obtain ⟨H, e⟩ := skolem.1 e
  simp only [eventually_and] at e
  have t (c : ℝ) : Tendsto (c * ε ·) (hyperfilter ℕ) (𝓝 0) := by simpa using lim.const_mul c
  refine ⟨G, H, x.trim e.1 (tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' e.2.2.2.1 (t _))),
    y.trim e.2.1 (tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' e.2.2.2.2 (t _))), fun δ d => ?_⟩
  filter_upwards [e.2.2.1, (t 54).eventually_le_const d] with n i using i.mono

end RankTwoForms.MovingFatPoint
