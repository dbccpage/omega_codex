import Gln.GaussianModel.RankTwo.Multipliers.Jets.MovingSubspacesLeak
import Gln.GaussianModel.RankTwo.Multipliers.Nagata.HammingIdeal
import Gln.GaussianModel.RankTwo.TameSystems.Basic

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)} {X Y Z : ∀ n, Sys (Ω n)} {c v w Λ : ℝ}

theorem Rational.hull_sub_le_root (x : 𝓕.Rational X) (p : 0 < w) (l : w ≤ v) (l' : v ≤ 4 * w) (full : w ≤ 𝓕.hull X w) :
    𝓕.hull X v - w ≤ 3 / 2 * (𝓕.vol (𝓕.cls X) - w) := by
  have lo := full.trans (hull_mono x.over p.le l)
  replace full := (price_hull_le_parameter₂ x.over p.le).antisymm full
  obtain ⟨b, b0, rfl⟩ : ∃ b > 0, b ^ 2 = v := ⟨_, Real.sqrt_pos.2 (p.trans_le l), Real.sq_sqrt (p.le.trans l)⟩
  obtain ⟨a, a0, rfl⟩ : ∃ a > 0, a ^ 2 = w := ⟨_, Real.sqrt_pos.2 p, Real.sq_sqrt p.le⟩
  have ab : a ≤ b := by nlinarith
  have ba : b ≤ 2 * a := by nlinarith
  have key (x y : ℝ) : b / (a * (a + b)) * x + 1 / (a + b) * y = (b * x + a * y) / (a * (a + b)) := by field_simp
  have := bogomolov (s := .univ) (c := ![b / (a * (a + b)), 1 / (a + b)]) (Λ := ![a ^ 2, b ^ 2]) x
    (fun j _ => by fin_cases j <;> constructor <;> simp <;> positivity) fun r r0 => by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fintype.card_fin]
    rw [key, div_le_iff₀ (by positivity)]
    obtain h | h := le_total r a
    · grw [min_le_left, min_le_left]; nlinarith [mul_nonneg (mul_nonneg r0 (sub_nonneg.2 h)) (add_pos a0 b0).le]
    obtain k | k := le_total r b
    · grw [min_le_right _ (a ^ 2), min_le_left]; nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 k) (sub_nonneg.2 h)) a0.le]
    · grw [min_le_right, min_le_right]; nlinarith [mul_nonneg (sub_nonneg.2 k) (mul_pos a0 (add_pos a0 b0)).le]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fintype.card_fin, volume_eq_vol (Nef.cls X), full, key] at this
  obtain ⟨s, s0, e⟩ : ∃ s ≥ 0, 𝓕.hull X (b ^ 2) = a ^ 2 + s * (a + b) :=
    ⟨(𝓕.hull X (b ^ 2) - a ^ 2) / (a + b), div_nonneg (sub_nonneg.2 lo) (by positivity), by field_simp; ring⟩
  rw [e, show (b * a ^ 2 + a * (a ^ 2 + s * (a + b))) / (a * (a + b)) = a + s by field_simp; ring] at this
  rw [e]; nlinarith [mul_le_mul_of_nonneg_left ba s0, sq_nonneg s]

namespace Frame
variable (T : 𝓕.Frame)

theorem min_le (x : 𝓕.Rational X) (h : ∀ P F a b, 𝓕.IsPad P T.κ a → 𝓕.Box F b → (∀ᶠ n in 𝓕.𝒰, P n * F n = T.sys n) → min (𝓕.vol (𝓕.cls (F * X))) Λ ≤ c) :
    min (𝓕.vol (𝓕.cls (T.sys * X))) Λ ≤ c := by
  have e {F} {t : ℝ} (f : 𝓕.Box F fun _ => t) : 𝓕.cls (F * X) = t • 𝓕.rulings + 𝓕.cls X := by rw [cls_mul f.even.rational x, f.cls_eq, rulings, Finset.smul_sum]
  have closed : IsClosed {t : ℝ | min (𝓕.vol (t • 𝓕.rulings + 𝓕.cls X)) Λ ≤ c} := by
    refine isClosed_le ?_ continuous_const
    simp only [vol_eq_dot, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]; fun_prop
  rw [e (t := 1) T.isPad.box]
  refine closed.closure_subset (Metric.mem_closure_iff.2 fun δ d => ?_)
  obtain ⟨P, F, t, l, p, f, k⟩ := T.split _ (half_pos d)
  exact ⟨1 - t, (e f ▸ h P F _ _ p f k :), by rw [Real.dist_eq, sub_sub_cancel, abs_of_pos (p.pos 0)]; linarith⟩

theorem min_le_hull_add (x : 𝓕.Line X) (y : 𝓕.Over Y) (l : 0 ≤ Λ)
    (k : ∀ᶠ n in 𝓕.𝒰, (Z n).IsSub (𝓕.const n) (T.sys n * X n * Y n) ∧ (T.sys n * X n * Y n).size - (Z n).size ≤ c * T.κ n * (T.sys n * X n * Y n).rank)
    (s : Tendsto (fun n => (Z n).rank / (T.sys n * X n * Y n).rank) 𝓕.𝒰 (𝓝 1)) : min (𝓕.vol (𝓕.cls (T.sys * X))) Λ ≤ 𝓕.hull Z Λ + c := by
  refine T.min_le x.rational fun P F a b p f e => ?_
  have o := (f.line.mul x).over
  have e : ∀ᶠ n in 𝓕.𝒰, P n * (F * X * Y) n = T.sys n * X n * Y n := e.mono fun n e => by simp only [← e, Pi.mul_apply, mul_assoc]
  have := p.hull_le_sub (K := Z) (c := c) (o.mul y) l (by filter_upwards [e, k] with n e k; rwa [e]) (s.congr' (e.mono fun n e => by simp only [e]))
  rw [← (f.line.mul x).hull_eq l]
  linarith [(covers_mul o y).hull_le (o.mul y) o l]

theorem min_le_hullIn (x : 𝓕.Rational X) (l : 0 ≤ Λ) (h : ∀ F, 𝓕.Line F → min (𝓕.vol (𝓕.cls (F * X))) Λ ≤ 𝓕.hull (F * X) Λ) :
    min (𝓕.vol (𝓕.cls (T.sys * X))) Λ ≤ 𝓕.hullIn (T.sys * X) T.κ Λ :=
  T.min_le x fun P F a b p f e => (h F f.line).trans <| (p.hull_le (f.line.over.mul x.over) l).trans_eq <|
    hullIn_congr (e.mono fun n e => by simp only [← e, Pi.mul_apply, mul_assoc]) (.of_forall fun _ => rfl)

end Frame
end Maass.Varieties

namespace RankTwoForms.Origin
open GaussianFoundations GaussianFoundations.Galois Maass Varieties Lin.Sub Filter Topology SubsystemClass Nagata

variable {K L : Ground} (O : Origin K) (z : Centre K L) (B : Ball) (u : ℕ → ℕ) {X : ℕ → Sys (Fun K.k)} {Y : ℕ → Sys (Fun L.k)} {Λ : ℝ}

theorem _root_.RankTwoForms.Jets.incl_whole {u} {Z : ℕ → SubsystemClass (Fun K.k)} (o : K.OverSub Z) (s : Tendsto (fun n => (Z n).share) (hyperfilter ℕ) (𝓝 1)) :
    (K.scaled u).Incl (fun n => (Z n).sub) fun n => (Z n).whole :=
  incl_sys (o.mono fun _ h => h.le) (o.mono fun _ h => h.whole) (by simpa only [dist_self, zero_div] using tendsto_const_nhds)
    (s.congr fun n => by rw [share, sub, whole, Sys.rank_sys, Sys.rank_sys])

noncomputable abbrev hammingBallSystem (n : ℕ) : Sys (Fun L.k) := (O.ham z B (u n)).sub

noncomputable def drop : (L.scaled u).Cl := (L.scaled u).cls (up z.toHom (O.power B.members u)) - (L.scaled u).cls (O.hammingBallSystem z B u)

variable {u} (t : Tendsto u (hyperfilter ℕ) atTop)
include t

theorem line_power (s) : (K.scaled u).Line (O.power s u) := Rational.fixed_line (O.fixed_prod s) t (tendsto_self t)

variable {O B} (h : O.Small B)
include h

namespace Small

theorem incl_hammingBallSystem : (L.scaled u).Incl (O.hammingBallSystem z B u) (up z.toHom (O.power B.members u)) := by
  have e : up z.toHom (O.power B.members u) = fun n => (O.ham z B (u n)).whole := funext fun n => by rw [whole_hamming₃, up_apply, _root_.map_pow]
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
end RankTwoForms.Origin
