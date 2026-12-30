import Gln.GaussianModel.RankTwo.Multipliers.Tails.Block.JetPower
import Gln.GaussianModel.RankTwo.Multipliers.Tails.Block.Restriction
import Gln.GaussianModel.RankTwo.Multipliers.Tails.Block.FrobeniusTwist
import Gln.GaussianModel.RankTwo.Multipliers.Jets.Taylor.Slopes
import Gln.GaussianModel.RankTwo.Multipliers.Jets.Taylor.ConstantQuotient

namespace RankTwoForms.Tails.Block
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties Lin.Sub Filter Topology

variable {K : Ground} {O : Origin K} {s : Multiset Member} {u : ℕ → ℕ} {X : ℕ → Sys (Fun K.k)} {J : Taylor (O.prod s) u X} {F : Sys (Fun K.k)}
  {W M D R : ℕ → (Fun K.k).Sub Unit} {β γ δ θ ρ z C : ℝ} {a : Fin 2}

variable (J) in
theorem chain : ∀ᶠ n in hyperfilter ℕ, exc (J.source n) (J.rel n) ≤ J.unit n ∧ Antitone (J.ker · n) ∧
    ∀ β, K.S.V.field (J.ker β n) ∧ J.rel n ≤ J.ker β n ∧ J.ker β n ≤ J.source n := by
  filter_upwards [J.isTaylor, J.isMinimiser] with n t m
  exact ⟨m.corank_le.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (exc_nonneg ..)) m.nonneg), fun _ _ l => sup_le_sup_right (t.anti (by gcongr)) _,
    fun _ => ⟨Class.sup _ (t.mem (prod_over O s).kernel (K.S.V.le m.source) _) (K.S.V.le m.mem), le_sup_right, sup_le (t.le _) m.le⟩⟩

namespace HasLipschitzQuotientRank
variable (h : HasLipschitzQuotientRank J β C) (c : 0 < C) (w : ∀ᶠ n in hyperfilter ℕ, Splits K.S.V.const (J.source n) (J.rel n) (W n))
include h c

theorem unit_le (l : β ≤ γ) : ∀ᶠ n in hyperfilter ℕ, 0 < exc (J.source n) (J.ker γ n) ∧ J.unit n ≤ C * exc (J.source n) (J.ker γ n) := by
  filter_upwards [h.unit, chain J] with n ⟨p, le⟩ ⟨_, anti, _⟩
  have : J.unit n ≤ C * exc (J.source n) (J.ker γ n) := le.trans (by gcongr; exact anti l)
  exact ⟨pos_of_mul_pos_right (p.trans_le this) c.le, this⟩

include w

theorem «over» (l : β ≤ γ) : (K.scaled u).Over fun n => sys (W n) (J.ker γ n) := by
  filter_upwards [h.unit_le c l, chain J, w] with n ⟨p, _⟩ ⟨_, _, k⟩ w using Sys.over_sys.2 ⟨w.const, (k γ).1, by rwa [w.exc_complement_eq_of_le (k γ).2.1]⟩

theorem presents (f : F.Over K.S.V.const K.S.V.field) (sec : J.Sections F (β + δ) δ M D R) (d0 : 0 < δ) (d : 3 * δ ≤ β) (small : 3 * C ^ 2 * δ ≤ θ) :
    Presents (K.scaled u) (C ^ 2 ⊔ C) θ (F ^ u ·) fun n => sys (W n) (J.ker (β + 2 * δ) n) := by
  intro Y κ Λ y p l
  have le : β ≤ β + 2 * δ := by linarith
  have z : (K.scaled u).Over (F ^ u ·) := .of_forall fun _ => f.pow _
  have t := tendsto_hullIn y p l
  refine Degree.le_of_small (fun ε => (1 + θ) * (K.scaled u).hullIn Y κ Λ + (C ^ 2 ⊔ C) * ((K.scaled u).hullIn (Y * (F ^ u ·)) κ Λ - (K.scaled u).hullIn Y κ Λ) +
    2 * ε * C * Λ) fun ε e => le_of_tendsto_of_tendsto (tendsto_hullIn (y.mul (h.over c w le)) p l)
      (((t.const_mul _).add (((tendsto_hullIn (y.mul z) p l).sub t).const_mul _)).add_const _) ?_
  filter_upwards [sec.term, sec.le ε e, sec.ge ε e, w, chain J, h.unit_le c le, h.near (3 * δ) ⟨by positivity, d⟩, y] with
    n ⟨eq, kr, sub, S, _, ⟨os, _, or, oh⟩, om, od⟩ lo hi w ⟨size, anti, k⟩ ⟨pos, unit⟩ near y
  have rank : F.rank ^ u n = exc (M n) (D n) := by rw [← Sys.rank_pow, ← eq, Sys.rank_sys]
  have k0 := p n
  have price : 0 ≤ Λ * κ n := by positivity
  rw [rank, show β + δ + δ = β + 2 * δ by ring] at lo
  rw [rank, show β + δ + 2 * δ = β + 3 * δ by ring] at hi
  have key := w.hull_le (e := ε * J.unit n) K.S.V.rich y (eq ▸ f.pow _) kr sub (k (β + 2 * δ)).2.1 (k (β + 3 * δ)).2.1 (k _).2.2
    ⟨os, or, Class.sup _ (oh _) or, Class.sup _ (oh _) or, om, od⟩ price (by linarith) (by linarith)
  have h0 := Sys.hull_nonneg (X := Y n) (k := K.S.V.const) price
  have more := sub_nonneg.2 (Sys.hull_le_mul K.S.V.rich y.source (f.pow (u n)) price)
  replace near : exc (J.source n) (J.ker (β + 3 * δ) n) ≤ (1 + θ) * exc (J.source n) (J.ker (β + 2 * δ) n) := by
    have : exc (J.source n) (J.ker β n) ≤ exc (J.source n) (J.ker (β + 2 * δ) n) := by gcongr; exact anti le
    linear_combination near + this + C * (3 * δ) * unit + exc (J.source n) (J.ker (β + 2 * δ) n) * small
  replace size := (size.trans unit).trans (mul_le_mul_of_nonneg_right (le_max_right (C ^ 2) C) pos.le)
  rw [eq] at key
  refine le_of_mul_le_mul_left ?_ pos
  simp only [Pi.mul_apply, show (K.scaled u).const n = K.S.V.const from rfl]
  rw [← mul_div_cancel_right₀ (2 * ε * C * Λ) k0.ne']
  linear_combination (key + mul_le_mul_of_nonneg_right near h0 + mul_le_mul_of_nonneg_right size more + 2 * ε * (Λ * κ n) * unit) / κ n

theorem rigidAt (f : F.Over K.S.V.const K.S.V.field) (sec : J.Sections F β δ M D R) (d0 : 0 < δ) {B : Ball} {T : MovingFatPoint₂ O B u} (m : s ≤ B.members) (r : B.radius ≤ δ)
    (line : T.Line (F ^ u ·)) {η : ℝ} (e : 0 < η) :
    ∀ᶠ n in hyperfilter ℕ, RigidAt (T.probe n) (T.mass n) η (F ^ u n) (sys (W n) (J.ker (β + 2 * δ) n)) (sys (W n) (J.ker β n)) := by
  filter_upwards [sec.term, sec.ge _ (div_pos e c), sec.eventually_exc_value_at_fatPoint line m r (div_pos e c), w, chain J, h.unit] with
    n ⟨eq, kr, sub, S, _, ⟨os, _, or, oh⟩, om, od⟩ spans dies w ⟨_, anti, k⟩ ⟨_, unit⟩
  have size : η / C * (F.rank ^ u n * J.unit n) ≤ η * (exc (M n) (D n) * rk (W n)) := by
    have := exc_nonneg (M n) (D n)
    grw [← Sys.rank_pow, ← eq, Sys.rank_sys, unit, ← w.exc_complement_eq_of_le (k β).2.1, excess_le_rk₂ (W n)]; field_simp; rfl
  have mass := T.mass_pos n
  exact eq ▸ w.rigidAt (Sys.over_sys.1 (eq ▸ f.pow _)).1 kr sub (k β).2.1 (anti (by linarith)) ⟨os, or, Class.sup _ (oh _) or, Class.sup _ (oh _) or, om, od⟩
    (spans.trans size) fun g a b c d e => (dies g a b c d e).trans (by linear_combination T.mass n * size)

theorem le_tilt {Λ : ℝ} (l : C ≤ Λ) (tilt : ∀ᶠ n in hyperfilter ℕ, u n * J.unit n ≤ C * tiltHt (C * u n) ((K.S.V.height a).emb (J.ker β n))) :
    Λ⁻¹ ≤ (K.scaled u).tilt (fun n => sys (W n) (J.ker β n)) a Λ := by
  have l0 := c.trans_le l
  refine (h.over c w le_rfl).le_tilt l0.le ?_
  filter_upwards [tilt, chain J, w, h.unit_le c le_rfl, J.top.eventually_gt_atTop 0] with n t ⟨size, _, k⟩ w ⟨pos, _⟩ p
  rw [show (K.scaled u).unit n = u n by simpa using Nat.succ_le_of_lt p]
  change _ ≤ (K.S.V.height a).tilt (sys (W n) (J.ker β n)) (Λ * u n)
  have ⟨fk, lo, hi⟩ := k β
  rw [← Norms.skew_self, w.skew_eq _ fk lo hi (by positivity) (by positivity), Norms.skew_self, Height.tilt_sys _ (K.S.V.le w.source) fk,
    ← (K.S.V.height a).emb.map_inf (K.S.V.le w.source) fk, inf_eq_right.2 hi, le_div_iff₀ pos]
  grw [← tiltHt_mono (Λ := C * u n) (by positivity) (by gcongr), show exc (J.source n) (J.ker β n) ≤ exc (J.source n) (J.rel n) by gcongr, size, mul_assoc, t, ← mul_assoc]
  exact mul_le_of_le_one_left (tiltHt_nonneg (by positivity) _) (inv_mul_le_one_of_le₀ l l0.le)

theorem slopes : letI H (n) := sys (W n) (J.ker β n)
    (K.scaled u).Rational H ∧ (∀ i, (K.scaled u).deg H i ≤ C * (K.S.cls (O.prod s)).1 i) ∧ ∀ i v, 0 ≤ v → (K.S.cls (O.prod s)).1 i < v → (K.scaled u).lower H i v ≤ 0 := by
  obtain ⟨rat, top, low⟩ := J.slopes (A := J.ker β) (β := β) (C := C) (O.fixed_prod s)
    (by filter_upwards [h.unit_le c le_rfl, chain J, w] with n p k w using Sys.over_sys.2 ⟨w.source, (k.2.2 β).1, p.1⟩) (h.unit.mono fun _ h => h.2) fun ε e => by
      filter_upwards [h.unit, chain J] with n p k; rw [inf_eq_right.2 (k.2.2 β).2.2, dist_self]; exact (mul_pos e p.1).le
  obtain ⟨rat, same, tails⟩ := rat.of_skew_eq (h.over c w le_rfl) <| by
    filter_upwards [chain J, w] with n ⟨_, _, k⟩ w i _ _ p q using w.skew_eq (K.S.V.height i) (k β).1 (k β).2.1 (k β).2.2 p q
  replace tails := tails false
  rw [sideTail_false] at tails
  exact ⟨rat, fun i => (congrFun same i).trans_le (top i), fun i v p l => (tails i v p).trans_le (low i v l)⟩

omit h c in
theorem seed {C : ℕ} (h : HasLipschitzQuotientRank J β C) (c : 0 < C) (f : K.S.Fixed F) (o : F.Over K.S.V.const K.S.V.field) (sec : J.Sections F (β + δ) δ M D R) (d0 : 0 < δ)
    (d : 3 * δ ≤ β) (small : 3 * C ^ 2 * δ ≤ θ)
    (tilt : ∀ᶠ n in hyperfilter ℕ, u n * J.unit n ≤ C * tiltHt (C * u n) ((K.S.V.height a).emb (J.ker β n))) (deg : ∀ i, (K.S.cls (O.prod s)).1 i < C)
    (skew : ∀ i ≠ a, C * (K.S.cls (O.prod s)).1 i ≤ θ ∧ K.S.V.family.deg (fun _ => F) i ≤ ρ) (long : K.S.V.family.deg (fun _ => F) a ≤ z) :
    Seed (K.scaled u) a (C ^ 2) θ ρ z (F ^ u ·) (fun n => sys (W n) (J.ker (β + 2 * δ) n)) fun n => sys (W n) (J.ker β n) := by
  have c0 : (0 : ℝ) < C := by positivity
  have sq : (C : ℝ) ≤ C ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero C
  obtain ⟨rat, top, low⟩ := h.slopes c0 w
  refine ⟨h.over c0 w (by linarith), rat, ⟨K.S.V.family.deg fun _ => F, ?_, long, fun i n => (skew i n).2⟩, fun i => by grw [top, deg]; simp [pow_two],
    fun i n => (top i).trans (skew i n).1, fun i => low i _ (Nat.cast_nonneg _) (by simpa using (deg i).trans_le sq), h.le_tilt c0 w (by simpa) tilt, ?_, ?_,
    by simpa only [max_eq_left sq, Nat.cast_pow] using h.presents c0 w o sec d0 d small⟩
  · simpa using Rational.fixed_ray (k := u) (t := 1) f J.top (tendsto_const_nhds.congr' ((J.top.eventually_gt_atTop 0).mono fun n p => by simp [p.ne']))
  · filter_upwards [chain J, w, h.unit_le c0 le_rfl] with n ⟨size, _, k⟩ w ⟨_, unit⟩
    grw [Sys.size_sys, Sys.rank_sys, w.rk_eq, w.exc_complement_eq_of_le (k β).2.1, size, unit, Nat.cast_pow, ← sq]
  · filter_upwards [chain J, w, h.unit_le c0 le_rfl, h.near (2 * δ) ⟨by positivity, by linarith⟩] with n ⟨_, anti, k⟩ w ⟨pos, unit⟩ near
    refine ⟨isQuot_sys.2 ⟨_, inf_le_of_right_le (anti (by linarith)), rfl⟩, ?_⟩
    simp only [Sys.rank_sys, w.exc_complement_eq_of_le (k _).2.1]
    linear_combination near + C * (2 * δ) * unit + exc (J.source n) (J.ker β n) * (small + (C : ℝ) ^ 2 * d0.le)

end HasLipschitzQuotientRank
end RankTwoForms.Tails.Block
