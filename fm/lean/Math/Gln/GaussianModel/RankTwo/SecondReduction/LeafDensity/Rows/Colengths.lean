import Gln.GaussianModel.RankTwo.MainComponent.ConservationLaw.RandomGrid
import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.Rows.BezoutForPolynomials
import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.Rows.MultiplesOfUniformiser
import Gln.GaussianModel.RankTwo.SecondReduction.Frames.FiniteSample
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Cover.Arcs

noncomputable section
namespace RankTwoForms.Integers.Dense.Rows
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points Filter Topology Finset ValuedField Lin.Sub Polynomial
open Lattices hiding move
open Component.JetRanks (plane Disc Avoids along powerSeqs_of_mem)
variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {F : Far W} [F.Principal] {Λ : Levels W} {A : F.Pt → F.K.Sub Unit} {σ d ε : ℝ} {m n : ℕ}
  {κ : Type} [Finite κ] {S : Set Site} {k k' : Fin m → Int F} {B B' : Fin m → F.K.Sub Unit}

theorem Int.val_mem (k : Int F) : k.val ∈ F.integralSequences := by
  choose m u n e using fun i => (k i).exists_fraction
  convert mul_mem (F.intEmb_mem m) (F.mem_integers_iff_eventually_powers_integral.2 (.of_forall fun i => Far.powers_inv_intEmb (mt (F.p i).mem_iff_dvd.2 (n i)))) using 1
  exact funext fun i => eq_div_of_mul_eq (intEmb_ne fun z : u i = 0 => n i (z ▸ zero_mem _)) (by simpa using congrArg (Grid.LocalRingAtPrime.toQbar _) (e i))

theorem Int.dir_mem (k : Int F) : (fun i => -(intEmb (F.p i).gen * k.val i)) ∈ F.integralSequences := neg_mem (mul_mem F.gen_mem k.val_mem)

def Apart (k : Fin m → Int F) : Prop := Pairwise fun a b => ∀ᶠ i in F.𝒰, IsUnit (k a i - k b i)

theorem apart_nat : Apart fun a : Fin m => (a.1 : Int F) := fun a b h =>
  (eventually_cast_ne F (n := a.1 - b.1) (by omega)).mono fun _ h => by simpa using Grid.LocalRingAtPrime.isUnit_int h

variable (F S d) in
structure Pair where
  (M Y : F.K.Mod Unit)
  θ : ℝ
  pos : 0 < θ
  short : θ ≤ d
  lies : Lies Sᶜ M ∧ Lies Sᶜ Y
  deep : ball d ≤ Y
  le : Y ≤ M
  int : M ≤ ball 0
  kill : twist θ M ≤ Y

def Pair.colen (x : Pair F d S) (J : F.K.Sub κ) : ℝ := len (x.M.pow κ) (x.Y.pow κ ⊔ sub J) / x.θ

namespace Pair
variable (x : Pair F d S) (J J' : F.K.Sub κ)

theorem kill_pow : twist x.θ (x.M.pow κ) ≤ x.Y.pow κ := by grw [Lax.map_pow, x.kill]

theorem len_add : len (x.M.pow κ) (x.Y.pow κ ⊔ sub J) + len (x.Y.pow κ) ((twist x.θ x.M).pow κ ⊔ sub J) = x.θ * exc ⊤ J := by
  have := len_eq_of_le_left (show x.Y.pow κ ≤ x.M.pow κ by grw [x.le]) (twist x.θ (x.M.pow κ) ⊔ sub J)
  rw [← sup_assoc, sup_of_le_left (a := x.Y.pow κ) x.kill_pow, len_target _ _ x.pos.le ⟨0, by grw [x.int]; simp⟩, Lax.map_pow, Lax.map_pow,
    top_unique (by simpa using span.mono (x.deep.trans x.le) : ⊤ ≤ span x.M)] at this
  simpa using this.symm

theorem colen_mem : x.colen J ∈ Set.Icc 0 (exc ⊤ J) :=
  ⟨div_nonneg (len_nonneg ..) x.pos.le, (div_le_iff₀' x.pos).2 (x.len_add J ▸ le_add_of_nonneg_right (len_nonneg ..))⟩

theorem colen_le : x.colen J' ≤ x.colen J + exc J J' := by
  have := x.pos
  grw [colen, Frames.length_le_add_mul_excess x.pos.le x.kill_pow (by grw [x.le]) ⟨0, by grw [x.int]; simp⟩ J' J, add_div, mul_div_cancel_left₀ _ x.pos.ne', colen]

end Pair

variable [Countable F.I] (P : F.Polys)

variable (ε) in
abbrev root (k : Int F) (j : F.scale) : GaussianFoundations.Motives.Qbar[X] := (X - C (-(intEmb (F.p j.1).gen * k.val j.1))) ^ F.low.len ε j

theorem isMonic_root (p : 0 ≤ ε) (k : Int F) : IsMonic F.Integral F.low (root ε k) ε := Orbits.isMonic_pow (powerSeqs_of_mem k.dir_mem) (F.low.ratio_len p)

variable (κ ε k B) in
def relations : F.K.Sub κ := univ.inf fun a => P.low.cond κ (root ε (k a)) (B a)

theorem excess_relations_le_sum_dist : exc (relations ε κ k B P) (relations ε κ k B' P) ≤ ∑ a, Nat.card κ * dist (B a) (B' a) :=
  (excess_le_dist₂ ..).trans ((dist_finsetInf ..).trans (sum_le_sum fun _ _ => (Lin.Map.dist_preimage_le ..).trans (dist_pow ..).le))

variable {P} (dis : Disjoint P.low.sites Λ.sites)

variable (ε k B) in
abbrev disc (M : ℕ) [NeZero M] : Disc (plane M P dis) (Fin m) ε := ⟨fun j => -.gen (F.p j.1), (k · ·.1), B⟩

theorem cond_disc (M) [NeZero M] (p : 0 ≤ ε) (a) : (disc ε k B dis M).cond κ a = P.low.cond κ (root ε (k a)) (B a) :=
  Disc.cond_eq_cond _ p (powerSeqs_of_mem (k a).dir_mem) (.of_forall fun _ => by simp)

theorem rel_disc (M) [NeZero M] (p : 0 ≤ ε) : (disc ε k B dis M).rel κ = relations ε κ k B P := inf_congr rfl fun _ _ => cond_disc dis M p _

theorem corank_relations (h : Apart k) (p : 0 < ε) (fit : m * ε ≤ Nat.card κ) (o : ∀ a, On P.low.sitesᶜ (B a)) (r : ∀ a, rk (B a) = 1 - σ) :
    exc ⊤ (relations ε κ k B P) = m * ε * σ := by
  obtain ⟨x, e⟩ := P.exists_rowOf (fun a => -(k a).val) (fun a => neg_mem (k a).val_mem) fun a b n => ⟨((h n.symm).and (Int.val_mem fun i => Ring.inverse (k b i - k a i))).mono fun i h => by
      simpa [Int.val, Component.JetRanks.toQbar_inverse h.1, neg_add_eq_sub] using h.2,
    (h n).mono fun i h => by simpa [sub_eq_zero] using (h.map (Grid.LocalRingAtPrime.toQbar _)).ne_zero⟩
  have := x.rk_relations (κ := κ) (D := ⟨univ, fun _ => ε, by simp [p.ne']⟩) o (fun _ => p.le) (by simpa [Orbits.mass])
  unfold Orbits.Row.relations Orbits.Row.root at this
  simp only [Finsupp.coe_mk, e, Pi.neg_apply, mul_neg] at this
  rw [excess_of_ge₂ le_top, relations, this]; simp [r, mul_assoc]

include dis

theorem collision_le (h : Apart k) (p : 0 < ε) (fit : m * ε ≤ Nat.card κ) (o : ∀ z, On (P.low.sites ∪ Λ.sites)ᶜ (A z)) (b t) [DecidableEq (Int F)] :
    collision P.frame κ ε A (t + m * ε) b (univ.image k) ≤ ball t ⊔ sub (relations ε κ k (fun a => A (onRow b (k a))) P) := by
  have : (disc ε k (fun a => A (onRow b (k a))) dis 1).Good := ⟨p, .of_forall fun _ => (Grid.LocalRingAtPrime.associated_gen _).neg_left, fun _ _ n => along (h n), fun _ => o _⟩
  rw [← rel_disc dis 1 p.le, collision, inf_image]
  refine le_trans (inf_mono_fun fun a _ => sup_le_sup_left (sub.mono ?_) _) (Disc.inf_cond_le _ (by simpa) (by simp))
  rw [cond_disc dis 1 p.le]
  exact sup_le ((Component.JetRanks.explicit_le P (k a).dir_mem p.le).trans (Lin.Map.preimage_mono _ bot_le)) fun _ h => Lin.Map.mem_preimage.2 <|
    P.low.oper_mem (isMonic_root p.le _).rem (P.low.stable (On.mono (o _) (by simp))) h

theorem Pair.colen_affine (x : Pair F d (P.low.sites ∪ Λ.sites)) (p : 0 ≤ ε) (o : ∀ a, On P.low.sitesᶜ (B a)) (u t : Int F) (unit : ∀ᶠ i in F.𝒰, IsUnit (u i))
    (h : ∀ a, ∀ᶠ i in F.𝒰, k' a i = u i * k a i + t i) : x.colen (relations ε κ k B P) = x.colen (relations ε κ k' B P) := by
  have op (u t : Int F) := Far.isOper_subst u.val_mem t.dir_mem
  let f (u t : Int F) := P.low.oper κ κ (F.subst u.val fun i => -(intEmb (F.p i).gen * t.val i))
  have keep (u t) {Y : F.K.Mod Unit} (y : Lies (P.low.sites ∪ Λ.sites)ᶜ Y) : (f u t).act (Y.pow κ) ≤ Y.pow κ := by
    have : Avoids (plane 1 P dis).all Y := ⟨y⟩
    rw [show f u t = _ from (plane 1 P dis).oper_eq (op u t) (fun j g => g.comp (C (u j.1) * X + C (-(.gen (F.p j.1) * t j.1)))) (.of_forall fun _ _ => by simp [Far.subst])]
    exact (plane 1 P dis).act_le _ _
  have key {k k' : Fin m → Int F} (u v t : Int F) (e : ∀ᶠ i in F.𝒰, u i * v i = 1) (h : ∀ a, ∀ᶠ i in F.𝒰, k' a i = u i * k a i + t i) :
      x.colen (relations ε κ k B P) ≤ x.colen (relations ε κ k' B P) := by
    have w (J : F.K.Sub κ) : x.M.pow κ ≲ x.Y.pow κ ⊔ sub J := ⟨_, le_sup_of_le_left x.kill_pow⟩
    refine div_le_div_of_nonneg_right ((len_mono ?_ ?_ ((w _).act (f u t))).trans (len_relImage_le _ _ _ (w _))) x.pos.le
    · have : (f u t).comp (f v (-v * t)) = 1 := by
        ext1 y; rw [Lin.Map.comp_apply, P.low.oper_oper (op ..) (op ..) Far.degree_subst, ← P.low.oper_congr .id ((along e).mono fun j e g => ?_), Acts.oper_id]
        have e := congrArg (fun z => C (Grid.LocalRingAtPrime.toQbar _ z)) e
        conv_lhs => rw [← g.comp_X]
        rw [Far.subst, Far.subst, comp_assoc]; congr 1; simp [Int.val] at e ⊢; linear_combination -X * e
      nth_grw 2 [← keep v (-v * t) x.lies.1]; rw [← act_comp, this, act_one]
    rw [act_sup, act_sub]
    refine sup_le_sup (keep u t x.lies.2) (sub.mono (Finset.le_inf fun a m => Lin.Map.image_le_iff.2 ((inf_le m).trans fun y z => ?_)))
    have := P.low.oper_mem (κ' := κ) (isMonic_root p (k a)).rem (P.low.stable (o a)) (P.low.oper_mem (κ' := κ) (op u t) (P.low.stable (o a)) (Lin.Map.mem_preimage.1 z))
    simp only [Acts.cond, Lin.Map.mem_preimage, Acts.rem, f, P.low.oper_oper (isMonic_root p (k a)).rem (op u t) Far.degree_subst] at this ⊢
    rwa [P.low.oper_oper ((isMonic_root p (k a)).rem.comp (op u t)) (isMonic_root p _).rem fun _ _ => degree_modByMonic_le_left,
      ← P.low.oper_congr ((isMonic_root p (k a)).rem.comp (op u t)) ((along (h a)).mono fun j e g => ?_)] at this
    refine modByMonic_eq_of_dvd_sub ((isMonic_root p _).monic j) ?_
    rw [Far.subst, Far.subst, ← sub_comp, modByMonic_eq_sub_mul_div, sub_sub_cancel, mul_comp, pow_comp]
    exact (pow_dvd_pow_of_dvd ⟨C (u.val j.1), by simp [Int.val, e]; ring⟩ _).mul_right _
  obtain ⟨v, e⟩ := skolem.1 (unit.mono fun _ => IsUnit.exists_right_inv)
  exact (key u v t e h).antisymm (key v u (-v * t) (e.mono fun _ => (mul_comm ..).trans) fun a => ((h a).and e).mono fun _ h => by simp; grind)

namespace Pair
variable (x : Pair F d (P.low.sites ∪ Λ.sites))

variable (κ A n k) in
def share (b : F.I → G) : ℝ := x.colen (relations (n / m) κ k (fun a => A (onRow b (k a))) P) / n

variable (h : IsPlain (P.low.sites ∪ Λ.sites) A σ) [NeZero m] [NeZero n]

omit dis in
theorem follows : Follows A (m * Nat.card κ / n) (x.share A n κ k) := fun b b' η _ h => by
  grw [share, x.colen_le (relations (n / m) κ k (fun a => A (onRow b (k a))) P), excess_relations_le_sum_dist,
    sum_le_card_nsmul _ _ (Nat.card κ * η) fun a _ => by grw [dist_comm, h], share]
  exact le_of_eq (by simp; ring)

include h

omit dis in
theorem share_mem (a : Apart k) (fit : n ≤ Nat.card κ) (b) : x.share A n κ k b ∈ Set.Icc 0 1 := by
  have c : m * (n / m : ℝ) = n := mul_div_cancel₀ _ (NeZero.ne _)
  refine ⟨div_nonneg (x.colen_mem _).1 n.cast_nonneg, div_le_one_of_le₀ ((x.colen_mem _).2.trans ?_) n.cast_nonneg⟩
  grw [corank_relations a (by simp [NeZero.pos]) (by simpa [c]) (fun _ => On.mono (h.off _) (by simp)) fun _ => h.rk_eq _, c, h.mem.2, mul_one]

end Pair

theorem eventually_share (h : IsPlain (P.low.sites ∪ Λ.sites) A σ) (hd : 0 < d) (e : 0 < ε) : ∀ᶠ n in atTop, ∀ᶠ K in atTop, ∀ᶠ m in atTop,
    ∀ (x : Pair F d (P.low.sites ∪ Λ.sites)) w, IsLaw w → ∀ k : _ → Fin m → Int F, (∀ b, Apart (k b)) →
      (w fun b => |x.share A n (Fin K) (k b) b - gaussLen A x.M x.Y b / x.θ|) ≤ ε := by
  classical
  obtain ⟨D, -, main⟩ := (h.mono Set.subset_union_left).bezout
  filter_upwards [eventually_gt_atTop 0, (tendsto_const_div_atTop_nhds_zero_nat (2 * D + 2 * d + 1)).eventually_le_const e] with n hn small
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (d + d + n + 1)] with K fit
  filter_upwards [eventually_gt_atTop 0, (tendsto_order hn).eventually (main (d + d + n) (by positivity) n)] with m hm main x w l k a
  have := l.1; have p := x.pos; have := NeZero.of_pos hn; have := NeZero.of_pos hm
  have c : m * (n / m : ℝ) = n := mul_div_cancel₀ _ (NeZero.ne _)
  have fit' : (n : ℝ) ≤ Nat.card (Fin K) := by simp only [Nat.card_fin]; linarith
  let J (b) := relations (n / m) (Fin K) (k b) (fun a => A (onRow b (k b a))) P
  have key (Y Z) (y : Y ≤ ball 0) (le : Z ≤ Y) (kill : twist x.θ Y ≤ Z) (deep : ball (d + d) ≤ Z) (u : Lies (P.low.sites ∪ Λ.sites)ᶜ Y) (v : Lies (P.low.sites ∪ Λ.sites)ᶜ Z) :
      ∃ f, Bdd f ∧ w f ≤ x.θ * D ∧ ∀ b, 0 ≤ f b ∧ len (Y.pow _) (Z.pow _ ⊔ sub (J b)) ≤ n * gaussLen A Y Z b + f b + (2 * d + 1) * x.θ := by
    refine ⟨_, ?_, main P.frame P.sites_frame (Fin K) (by simpa) (n / m) (by simp) m c.le _ p Y y Z (le.trans y) kill (Lies.mono u (by simp [P.sites_frame]))
      (Lies.mono v (by simp [P.sites_frame])) w l (univ.image <| k ·) fun _ => card_image_le.trans (by simp), fun b => ⟨posPart_nonneg _, ?_⟩⟩
    · exact (((Bdd.const _).mul (.of_mem fun _ => len_collision_mem (by grw [y, ball_pow]) (by positivity))).sub
        ((Bdd.const _).mul (.of_mem (gaussLen_mem p.le kill)))).posPart
    have := len_mono_right (Y.pow _) (sup_le le_sup_left ((collision_le dis (a b) (by positivity) (c.trans_le fit') h.off b (d + d)).trans
      (sup_le_sup_right (show _ ≤ Z.pow _ by grw [← deep, ball_pow]) _))) ⟨x.θ, le_sup_of_le_left (by grw [Lax.map_pow, kill])⟩
    grw [← le_posPart, this, c, Width.scale_N]; nlinarith [(gaussLen_mem (A := A) p.le kill b).2]
  obtain ⟨f, bf, mf, hf⟩ := key _ _ x.int x.le x.kill ((ball_le_ball (by linarith)).trans x.deep) x.lies.1 x.lies.2
  obtain ⟨g, bg, mg, hg⟩ := key _ _ (x.le.trans x.int) x.kill ((twist _).mono x.le) (by grw [← x.le, ← x.deep, x.short, twist_ball]) x.lies.2 (lies_twist.2 x.lies.1)
  refine (w.mono (g := fun b => (f b + g b + (2 * d + 1) * x.θ) / x.θ / n) (fun b => ?_)
    ((Bdd.of_mem fun b => x.share_mem h (a b) (mod_cast fit') b).sub ((Bdd.of_mem (gaussLen_mem p.le x.kill)).div_const _)).abs).trans (le_trans ?_ small)
  · have u := x.len_add (J b)
    rw [corank_relations (a b) (by positivity) (c.trans_le fit') (fun _ => On.mono (h.off _) (by simp)) fun _ => h.rk_eq _, c] at u
    have v : gaussLen A x.M x.Y b + gaussLen A x.Y (twist x.θ x.M) b = x.θ * σ := by
      simpa [gaussLen, excess_of_ge₂, h.rk_eq] using F.index.congr fun j => x.len_add (A (F.gaussPt b j))
    rw [abs_sub_le_iff, Pair.share, Pair.colen]; field_simp
    constructor <;> linarith [(hf b).1, (hf b).2, (hg b).1, (hg b).2, congrArg ((n : ℝ) * ·) v]
  simp only [Weight.div_const, Weight.map_add, Weight.const, Weight.IsMean.mass_eq]
  grw [mf, mg]; exact le_of_eq (by field_simp; ring)

end RankTwoForms.Integers.Dense.Rows
