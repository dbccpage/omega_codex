import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Galois.Place.Defs
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Galois.Place.AbsoluteValue
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.ReducedTests
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.Operators

namespace RankTwoForms.Integers.Orbits.Galois
open GaussianFoundations GaussianFoundations.Motives Maass Planes Filter Topology Lin.Sub
open Maass.Reduction.ValuationRanks.Valuations (ord)
open Maass.Remote (rkAt rkAt_eq)

variable {τ : Scale} {L K : Lin} [World L] [Sheaves L] {ι κ : Type} [Finite ι] [Finite κ] {r s t : ℝ}

section
open GaussianFoundations.Sheaf GaussianFoundations.Places

private theorem ideal_le {f : L.Map Unit Unit} (b : Bdl f.graph) {P Q : L.Div} (p : 0 ≤ P) (q : 0 ≤ Q)
    (d : deg (Sum.elim (fun _ => 0) fun _ => P - Q) f.graph = 0) : ideal P ≤ (sheaf f.graph).map .fst ∧ ideal P • (sheaf f.graph).map .snd ≤ ideal Q := by
  have i : sheaf f.graph ⊓ .ker .fst ≤ ⊥ := le_bot_iff.2 <| sat_eq_bot.1 <| by
    simpa [sat_sheaf b] using rk_exact .fst f.graph
  have e : (sheaf f.graph ⊓ ideals (Sum.elim (fun _ => P) fun _ => Q)).map .fst = ideal P := by
    refine Sheaf.eq_of_le (by rw [map_le_iff]; intro x h; simpa using mem_ideals.1 h.2 (.inl ())) (by simp [sat_sheaf b]) ?_
    rw [height_map_eq (F := sheaf f.graph ⊓ _) fun x h z => i ⟨h.1, z⟩, height_inf_ideals (by simp [p, q]) b, height_ideal p]
    have := Degrees.vol_add (Sum.elim (fun _ => 0) fun _ => P - Q) (-P) f.graph
    rw [show (fun i : Unit ⊕ Unit => Sum.elim (fun _ => 0) (fun _ => P - Q) i + -P) = fun i => -Sum.elim (fun _ => P) (fun _ => Q) i by
      funext i; cases i <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> abel] at this
    simp [deg, ddeg, this] at d ⊢; linarith
  refine ⟨e.ge.trans (map_mono _ inf_le_left), ?_⟩
  rw [smul_map _ (by simp), map_le_iff]
  intro x h
  obtain ⟨y, m, s⟩ := mem_map.1 (e.ge (mem_pow.1 (smul_le_pow _ _ h) (.inl ())))
  obtain rfl : y = x := sub_eq_zero.1 (i (mem_inf.2 ⟨sub_mem m.1 (smul_le_self _ _ h), by rw [Lin.Sub.mem_comap, _root_.map_sub, s]; simp⟩))
  simpa using mem_ideals.1 m.2 (.inr ())

theorem rkAt_graph [Places L] {v : L.Place} {F : Type} [Field F] [NumberField F] {𝓦 : Wide τ F L} {w D} {f : L.Map Unit Unit} (k : 0 < ord (𝓦.div w) v)
    (b : Bdl f.graph) (d : deg (Sum.elim (fun _ => 0) fun _ => 𝓦.divisor D) f.graph = 0) (z : 0 ≤ s) :
    (D w * ord (𝓦.div w) v ≤ s → 1 ≤ rkAt v s .fst f.graph) ∧ (s < -(D w * ord (𝓦.div w) v) → rkAt v s .snd f.graph ≤ 0) := by
  have P := hasOrder_divisor k (posPart_nonneg D)
  have Q := hasOrder_divisor k (negPart_nonneg D)
  obtain ⟨x, y⟩ := ideal_le b P.effective Q.effective (by rwa [← _root_.map_sub, posPart_sub_negPart])
  rw [rkAt_eq _ _ _ b, rkAt_eq _ _ _ b]
  refine ⟨fun l => ?_, fun l => ?_⟩
  · grw [tail_anti x, P.tail_ideal z]
    simp [posPart_def, max_mul_of_nonneg, l.not_gt, z.not_gt]
  · have := tail_anti y v s
    rw [Q.tail_ideal z, P.tail_smul _ z] at this
    simpa [posPart_def, negPart_def, l, show D w ≤ 0 by nlinarith, z.not_gt] using this

end

open ValuedField

variable [Places L] {W : AllFields τ L} {p : RayPrime} {v : L.Place} (o : 0 < ord (power W p 1) v) {Q : Width τ} (Φ : Frame W Q)
  {a : ∀ i, Matrix (Fin (Q i)) (Fin (Q i)) Qbar}

theorem exists_placeAbs_le (h : Entries Adm a) : ∃ t : ℝ, ∀ᶠ i in τ.𝒰, ∀ u u', placeAbs o (a i u u') ≤ ((p : ℕ) : ℝ) ^ (-(t * τ.N i)) := by
  obtain ⟨_, _, _, e, b, ⟨D, m⟩, r⟩ := h.exists_admissible
  obtain ⟨𝔭, k⟩ := exists_spot e o
  refine ⟨-D (some 𝔭) * ord ((W.wide e).div (some 𝔭)) v / ord (power W p 1) v, (m.and r).mono fun i ⟨m, r⟩ u u' => ?_⟩
  rw [r, Matrix.map_apply, placeAbs_le_iff o k]
  convert m (some 𝔭) u u' using 3; field_simp

theorem rkAt_act (h : Entries Adm a) (l : ∀ᶠ i in τ.𝒰, ∀ u u', placeAbs o (a i u u') ≤ ((p : ℕ) : ℝ) ^ (-(t * τ.N i))) (z : 0 ≤ s) :
    (-t ≤ s → 1 ≤ rkAt v (s * ord (power W p 1) v) .fst (Φ.act a).graph) ∧ (s < t → rkAt v (s * ord (power W p 1) v) .snd (Φ.act a).graph ≤ 0) := by
  classical
  obtain ⟨_, _, _, e, b, ⟨D, m⟩, r⟩ := h.exists_admissible
  obtain ⟨𝔭, k⟩ := exists_spot e o
  have c : Adic.Below b (D.update (some 𝔭) (-t * ord (power W p 1) v / ord ((W.wide e).div (some 𝔭)) v)) := by
    filter_upwards [m, r, l] with i m r l w u u'
    rw [Finsupp.update_apply]; split_ifs with n
    · rw [n, ← placeAbs_le_iff o k]; simpa [r] using l u u'
    · exact m ..
  have := rkAt_graph k (Wide.bdl_graph _ Φ.chart c.admissible) (Wide.deg_graph _ _ c.admissible c.sizeLe) (mul_nonneg z o.le)
  rwa [← Φ.act_eq e c.admissible, ← Φ.act_congr h r, Finsupp.update_apply, ite_eq_left rfl, div_mul_cancel₀ _ k.ne', mul_le_mul_iff_left₀ o, neg_mul, neg_neg,
    mul_lt_mul_iff_left₀ o] at this

namespace IsPlace
variable [Tensor K] [ValuedField K] {x : GaussianFoundations.Galois.Point L K} (h : IsPlace W p v x) {f : Mat ι κ} {X : L.Sub ι}
include h

theorem ball_le (z : 0 ≤ r) (l : ∀ s > r, Nat.card κ ≤ rkAt v (s * ord (power W p 1) v) f X) : ball r ≤ (lat (x X)).map f := by
  refine lead_eq_top.1 (eq_of_le_of_rk_le le_top (ge_of_tendsto (tendsto_rk_lead _ r) (eventually_nhdsWithin_of_forall fun t m => ?_)))
  obtain ⟨s, a, b⟩ := exists_between (α := ℝ) m
  have q := z.trans_lt a
  refine le_of_mul_le_mul_left ?_ (sub_pos.2 b)
  grw [← le_mul_rk_lead _ b.le, ← mul_rkMod_sub _ b.le q, ← test_eq_rkMod, ← test_eq_rkMod, h f X q, h f X (q.trans b),
    ← (mul_testAt_sub_mem _ v f X b.le).1, mul_comm _ s, ← l s a]
  · simp
  · exact sub_nonneg.2 b.le

theorem le_ball (l : ∀ s ∈ Set.Ioo 0 r, rkAt v (s * ord (power W p 1) v) f X ≤ 0) : (lat (x X)).map f ≤ ball (max r 0) := by
  have b := map_le_ball f (lat_le_ball (x X))
  obtain z | z := le_or_gt r 0
  · rwa [max_eq_right z]
  refine le_of_len ((Within.of_le b).trans (by within)) ?_
  rw [max_eq_left z.le, ← mul_test f _ z, h f X z, mul_testAt]
  exact (intervalIntegral.integral_mono_on_of_le_Ioo z.le (intervalIntegrable_rkAt ..) intervalIntegrable_const l).trans_eq (by simp)

variable (k : Entries Adm a)
include k

theorem lat_graph (l : ∀ᶠ i in τ.𝒰, ∀ u u', placeAbs o (a i u u') ≤ ((p : ℕ) : ℝ) ^ (-(t * τ.N i))) :
    ball (max (-t) 0) ≤ (lat (x (Φ.act a).graph)).map .fst ∧ (lat (x (Φ.act a).graph)).map .snd ≤ ball (max t 0) :=
  ⟨h.ball_le le_sup_right fun _ m => by simpa using (rkAt_act o Φ k l (le_sup_right.trans m.le)).1 (le_sup_left.trans m.le),
    h.le_ball fun _ m => (rkAt_act o Φ k l m.1.le).2 m.2⟩

include o in
theorem map_fst_graph : (x (Φ.act a).graph).map .fst = ⊤ :=
  (exists_placeAbs_le o k).elim fun _ l => by simpa using span.mono (h.lat_graph o Φ k l).1

theorem act_ball (l : ∀ᶠ i in τ.𝒰, ∀ u u', placeAbs o (a i u u') ≤ ((p : ℕ) : ℝ) ^ (-(t * τ.N i))) {g : K.Map Unit Unit}
    (e : x (Φ.act a).graph = g.graph) : g.act (ball 0) ≤ ball t := by
  obtain ⟨b, c⟩ := e ▸ h.lat_graph o Φ k l
  rw [← twist_le_twist_iff (t := max (-t) 0), ← ValuedField.act_ball, twist_ball, show max (-t) 0 + t = max t 0 by grind]
  intro _ n
  obtain ⟨y, m, rfl⟩ := (mem_act _).1 n
  obtain ⟨z, m⟩ := mem_map_fst.1 (b m)
  have r : (sub g.graph).Rel y z := m.1
  rw [Hom.map_graph, Lin.Map.rel_graph] at r
  exact r ▸ c (mem_map_snd.2 ⟨y, m⟩)

end IsPlace
end RankTwoForms.Integers.Orbits.Galois
