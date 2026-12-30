import Gln.GaussianModel.RankTwo.Multipliers.Jets.IdealSections
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Jets.Defs
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Nagata.HammingIdeal

namespace RankTwoForms.Origin₃
open GaussianFoundations GaussianFoundations.Galois Maass Varieties Lin.Sub Filter Topology SubsystemClass Nagata

variable {K L : Ground} (O : Origin₃ K) (z : Centre K L) (B : Ball) (u : ℕ → ℕ) {X : ℕ → Sys (Fun K.k)} {Y : ℕ → Sys (Fun L.k)} {Λ : ℝ}

noncomputable abbrev hammingBallSystem (n : ℕ) : Sys (Fun L.k) := (O.ham z B (u n)).sub

noncomputable def drop : (L.scaled u).Cl := (L.scaled u).cls (up z.toHom (O.power B.members u)) - (L.scaled u).cls (O.hammingBallSystem z B u)

variable {u} (t : Tendsto u (hyperfilter ℕ) atTop)
include t

theorem line_power (s) : (K.scaled u).Line (O.power s u) := Rational.fixed_line (O.fixed_prod s) t (tendsto_self t)

variable {O B} (h : O.Small B)
include h

namespace Small

theorem incl_hammingBallSystem : (L.scaled u).Incl (O.hammingBallSystem z B u) (up z.toHom (O.power B.members u)) := by
  have e : up z.toHom (O.power B.members u) = fun n => (O.ham z B (u n)).whole := funext fun n => by rw [whole_hamming₄, up_apply, _root_.map_pow]
  rw [e]
  exact Jets.incl_whole (.of_forall fun n => (O.fixed_hamming z B (u n)).isOver) ((h.proper.tendsto_share z).comp t)

theorem rational_hammingBallSystem : (L.scaled u).Rational (O.hammingBallSystem z B u) :=
  (h.incl_hammingBallSystem z t).rational (h.proper.over_sub z t) (rational_up _ (O.line_power t _).rational)

theorem hasTerms_drop : HasTerms (O.drop z B u) fun _ => O.divisor z B := by
  have e : up z.toHom (O.power B.members u) = fun n => (Fun.map z.emb).sysMap (O.prod B.members) ^ u n := funext fun n => _root_.map_pow (Fun.map z.emb).sysMap ..
  rw [drop, e]
  exact ((hasTerms_pow t (fixed_map z.toHom (O.fixed_prod _))).sub (h.proper.hasTerms_sub z t)).congr <| .of_forall fun _ => by
    rw [rest, Nagata.cls_map _ (O.fixed_prod _), sub_sub_cancel]

theorem dot_drop_self : (L.scaled u).dot (O.drop z B u) (O.drop z B u) = -(2 * O.weight B) :=
  ((h.hasTerms_drop z t).dot_eq t (h.hasTerms_drop z t)).trans (h.dot_divisor z)

theorem dot_drop (x : (K.scaled u).Rational X) : (L.scaled u).dot ((L.scaled u).cls (up z.toHom X)) (O.drop z B u) = 0 := by
  obtain ⟨Y, y, a, b⟩ := exists_converges x
  have x' := rational_up z.toHom x
  have y' := rational_up z.toHom y.rational
  rw [((incl_up _ a).cls_le x'.over y').antisymm ((incl_up _ b).cls_le y'.over x')]
  exact tendsto_nhds_unique ((HasTerms.up z.toHom y).dot t (h.hasTerms_drop z t)) (by simp only [(h.isGeneric z).orthogonal, tendsto_const_nhds])

theorem min_le_hull (y : (L.scaled u).Line Y) (l : 0 ≤ Λ) :
    min ((L.scaled u).vol ((L.scaled u).cls (Y * O.hammingBallSystem z B u))) Λ ≤ (L.scaled u).hull (Y * O.hammingBallSystem z B u) Λ := by
  have r := h.rational_hammingBallSystem z t
  let s := {ξ | min ((L.scaled u).vol ((L.scaled u).cls Y + ξ)) Λ ≤ (L.scaled u).hull (Y * O.hammingBallSystem z B u) Λ}
  have closed : IsClosed s := by
    refine isClosed_le (.min ?_ continuous_const) continuous_const
    simp only [vol_eq_dot]
    exact (continuous_dot.comp₂ (continuous_const.add continuous_id) (continuous_const.add continuous_id)).div_const _
  rw [cls_mul y.rational r]
  choose W k w k0 near cov using fun j : ℕ => h.proper.exists_covers z (Nat.one_div_pos_of_nat (n := j))
  have q (j) := tendsto_quot t (tendsto_self t) (k j)
  have line (j) := Rational.fixed_line (w j) t (q j)
  refine show _ ∈ s from closed.mem_of_tendsto (b := atTop) (f := fun j => (L.scaled u).cls fun n => W j ^ (u n / k j)) ?_ (.of_forall fun j => ?_)
  · have d (j) := (HasTerms.pow t (w j) (q j)).sub (h.proper.hasTerms_sub z t)
    have c : Continuous fun α : L.S.SystemClass₂ => √(Surf.dot (1, 0) α ^ 2 - Surf.dot α α) := by unfold Surf.dot; fun_prop
    refine tendsto_iff_norm_sub_tendsto_zero.2 (((c.tendsto' 0 0 (by simp [Surf.dot])).comp (squeeze_zero_norm near tendsto_one_div_add_atTop_nhds_zero_nat)).congr fun j => ?_)
    rw [← Real.sqrt_sq (norm_nonneg (_ - _)), length_sq, HasTerms.rulings.dot_eq t (d j), (d j).dot_eq t (d j), one_div]; rfl
  · change min _ Λ ≤ _
    rw [← cls_mul y.rational (line j).rational, ← (y.mul (line j)).hull_eq l]
    exact (Covers.mul_left (𝓕 := L.scaled u) (cov j u t) y.over).hull_le (y.over.mul r.over) (y.mul (line j)).over l

theorem vol_hammingBallSystem (x : (K.scaled u).Rational X) :
    (L.scaled u).vol ((L.scaled u).cls (up z.toHom X * O.hammingBallSystem z B u)) = (L.scaled u).vol ((L.scaled u).cls (up z.toHom (X * O.power B.members u))) - O.weight B := by
  have v := (O.line_power t B.members).rational
  have e : (L.scaled u).cls (up z.toHom X * O.hammingBallSystem z B u) = (L.scaled u).cls (up z.toHom (X * O.power B.members u)) - O.drop z B u := by
    rw [map_mul, cls_mul (rational_up _ x) (rational_up _ v), cls_mul (rational_up _ x) (h.rational_hammingBallSystem z t), drop]; abel
  simp only [e, vol_eq_dot, map_sub, LinearMap.sub_apply, Varieties.dot_comm (O.drop z B u) ((L.scaled u).cls _), h.dot_drop z t (x.mul v), h.dot_drop_self z t]
  ring

theorem weight_le_vol (x : (K.scaled u).Rational X) : 2 * O.weight B ≤ (L.scaled u).vol ((L.scaled u).cls (up z.toHom (X * O.power B.members u))) := by
  have r := h.rational_hammingBallSystem z t
  have a := h.vol_hammingBallSystem z t x
  have b := volume_mono (Varieties.Nef.cls (𝓕 := L.scaled u) (O.hammingBallSystem z B u)) (.cls (up z.toHom X * O.hammingBallSystem z B u))
    (by rw [cls_mul (rational_up _ x) r]; exact le_add_of_nonneg_left (Varieties.Nef.cls _).nonneg)
  rw [volume_eq_vol (.cls _), volume_eq_vol (.cls _), (h.proper.hasTerms_sub z t).vol_eq t] at b
  have c := (h.proper.divisor_le z).dot (h.proper.nef_rest z)
  rw [← sub_add_cancel (z.cl _) (O.divisor z B), ← rest] at c
  have d := h.dot_rest z
  generalize O.rest z B = α, O.divisor z B = β at b c d
  simp only [Surf.dot, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, inner_add_right, inner_smul_right, smul_eq_mul] at b c d
  linarith

end Small
end RankTwoForms.Origin₃
