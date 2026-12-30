import Gln.GaussianModel.RankTwo.Points.Values.CountableTests
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Main
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Ultrapower

noncomputable section
namespace RankTwoForms.Points
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Lin.Sub Filter Topology Equiv ValuedField Stable

variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {P ι κ : Type} [Finite ι] [Finite κ] {n : ℕ}

namespace Stable

abbrev seqs (w : Weight P) [w.IsMean] : Weight (ℕ → P) := .ulim (hyperfilter ℕ) fun _ => w

theorem pow_seqs (w : Weight P) [w.IsMean] (F : ℕ → (Fin n → P) → ℝ) (b : Bdd fun a : _ × _ => F a.1 a.2 := by fun_prop) :
    ((seqs w).pow n fun z => ultrafilterLimitMean (hyperfilter ℕ) fun j => F j (z · j)) = ultrafilterLimitMean (hyperfilter ℕ) fun j => w.pow n (F j) := by
  induction n with
  | zero => exact (ultrafilterLimitMean _).congr fun j => congrArg (F j) (Subsingleton.elim ..)
  | succ n ih =>
    have ⟨C, c⟩ := b
    simp only [Weight.pow_succ_apply]
    refine (Weight.congr _ fun x => ?_).trans (Weight.ulim_ultrafilterLimitMean_comm _ (.of_forall fun j _ => Weight.abs_le_const _ fun _ => c (j, _)))
    rw [← ih (fun j z => F j (Fin.cons (x j) z)) ⟨C, fun _ => c (_, _)⟩]
    congr! 5 with z j; exact Fin.comp_cons (· j) x z

theorem bdd_test {θ : ℝ} (p : 0 < θ) (φ : Mat ι κ) (A : P → K.Sub ι) : Bdd fun z => test θ φ (A z) := by simp only [test_eq_rk _ _ p]; fun_prop

variable (K) in
@[irreducible] def power : ValuedPow (hyperfilter ℕ) 1 K :=
  have := Unbounded.of_le_atTop Nat.hyperfilter_le_atTop; (exists_valuedPow _ K one_pos).choose

end Stable

namespace Sample
variable (Q : Sample S f) {w : Weight Q.P} {t : Test}

abbrev star : Sample S (((power K).diag one_pos).comp f) where
  P := ℕ → Q.P
  value z m := (power K).lim fun j => Q.value (z j) m
  on_value _ _ := (power K).on_lim (.of_forall fun _ => Q.on_value ..)
  rk_value _ _ := (power K).rk_lim_eq (by simp only [Q.rk_value, tendsto_const_nhds])

theorem block_star (t : Test) (z : Fin t.n → ℕ → Q.P) : Q.star.block t z = (power K).lim fun j => Q.block t (z · j) := by
  refine (congrArg Lin.Sub.sigma (funext fun a => ?_)).trans ((power K).lim_sigma _).symm
  rw [ValuedLimit.lim_perm]
  rcases t.x a with ⟨_ | _, _⟩ <;> rfl

variable {Q}

section
variable [w.IsMean]

theorem IsContinuous.star (c : Q.IsContinuous w) : Q.star.IsContinuous (seqs w) := fun m ε e => (c m ε e).mono fun u h =>
  ((Weight.ae_ulim_iff_tendsto_prob_zero (fun _ => w) (p := fun _ z => dist (Q.value z u) (Q.value z m) ≤ ε)).2 (by simp only [w.ae_iff.1 h, tendsto_const_nhds])).mono
    fun _ => (power K).dist_lim_le

theorem Passes.mean_le (p : Q.Passes w t) (o : t.n = 1) : (w.pow t.n fun z => rk ((Q.block t z).map t.mat)) ≤ t.generic S := by
  simpa using (w.pow t.n).le_of_forall_pos fun _ => p.le o

theorem Passes.star (p : Q.Passes w t) : Q.star.Passes (seqs w) t where
  le o e := by
    have a := ((w.pow t.n).eq_zero_iff (f := fun z => (rk ((Q.block t z).map t.mat) - t.generic S)⁺) fun _ => posPart_nonneg _).2 fun ε e =>
      (p.le o e).mono fun z h => max_le (by linarith) e.le
    have b := pow_seqs w fun _ z => (rk ((Q.block t z).map t.mat) - t.generic S)⁺
    rw [a, Weight.const, mul_zero, Weight.eq_zero_iff _ fun _ => Weight.nonneg _ fun _ => posPart_nonneg _] at b
    filter_upwards [b _ (half_pos e)] with z b
    rw [block_star]
    exact (power K).rk_map_lim_le (((tendsto_ultrafilterLimitMean _ _).eventually_le_const (b.trans_lt (half_lt_self e))).mono fun j h => sub_le_iff_le_add'.1 (le_of_max_le_left h))
  ge r e := (p.ge r e).imp fun θ ⟨pos, h⟩ => ⟨pos, h.trans_eq <| congrArg (· + _) <| by
    have := pow_seqs w (fun _ z => test θ t.mat (Q.block t z)) (bdd_test pos ..)
    rw [Weight.const, Weight.IsMean.mass_eq, one_mul] at this
    exact this.symm.trans (Weight.congr _ fun z => ultrafilterLimitMean_eq (by simpa only [block_star, mul_one] using (power K).tendsto_test_lim t.mat (fun j => Q.block t (z · j)) pos))⟩

theorem generic_of_passes (c : Q.IsContinuous w) (h : ∀ t ∈ countableTests S, Q.Passes w t) : Generic f (w.map Q.pt) :=
  Q.generic_map_of_tests c (fun t m => (h t m).mean_le) fun t m r => le_of_forall_pos_le_add fun _ e =>
    let ⟨_, p, h⟩ := (h t m).ge r e; h.trans (add_le_add_left (Weight.mono _ (fun _ => test_le_rk_map _ _ p) (bdd_test p ..)) _)

theorem isGeneric_of_star (h : Generic f (w.map Q.pt)) (s : Generic (((power K).diag one_pos).comp f) ((seqs w).map Q.star.pt)) : Q.IsGeneric w := by
  refine ⟨‹_›, Q.generic_iff.1 h, fun {α _ n} p x => lossless_iff.1 fun C ε e => ?_⟩
  have j {L : Lin} [Tensor L] (C) := isJoint_block (L := L) (S := S) p (β := Empty) nofun (fun a => (.inr (x a).1, (x a).2)) C
  have a : (w.pow n fun z => exc (blockOf (Q.joint z) p x) C) = (seqs w).pow n fun z => exc (blockOf (Q.star.joint z) p x) ((power K).diag one_pos C) := by
    refine ((pow_map w Q.pt _).symm.trans (h.pow_eq (j C))).trans (.trans ?_ ((s.pow_eq (j _)).symm.trans (pow_map (seqs w) Q.star.pt _)))
    rw [late, late, pow_map, pow_map]
    exact Weight.congr _ fun z => (((power K).diag one_pos).excess_hom_eq ..).symm.trans (by simp [blockOf, -Emb.excess_hom_eq])
  let F (j : ℕ) (z : Fin n → Q.P) := exc (redMod j (blockOf (Q.joint z) p x)) (redMod j C)
  have bdd : Bdd fun a : _ × _ => F a.1 a.2 := .of_mem fun _ => ⟨exc_nonneg .., (excess_le_rk₂ ..).trans (rk_le_card _)⟩
  have lim (z : ℕ → Fin n → Q.P) := tendsto_ultrafilterLimitMean (hyperfilter ℕ) _ (bdd.comp fun j => (j, z j))
  have b : (w.pow n fun z => exc (blockOf (Q.joint z) p x) C) ≤ ultrafilterLimitMean (hyperfilter ℕ) fun j => w.pow n (F j) := by
    rw [a, ← pow_seqs w F bdd]
    refine Weight.mono _ (fun z => le_of_tendsto (tendsto_excMod_atTop _ _) ((eventually_gt_atTop 0).mono fun θ pos => ?_))
      (b' := Weight.bdd_apply _ (bdd.comp fun a : (Fin n → ℕ → Q.P) × ℕ => (a.2, (a.1 · a.2))))
    have t := ValuedProd.tendsto_excMod_lim (power K) (.of_forall fun _ => one_pos) (fun j => blockOf (Q.joint (z · j)) p x) (fun _ => C) pos
    simp only [ValuedLimit.lim_sigma, ValuedLimit.lim_perm, mul_one] at t
    refine le_of_tendsto_of_tendsto t (lim fun j => (z · j)) (Nat.hyperfilter_le_atTop ((tendsto_natCast_atTop_atTop.eventually_ge_atTop θ).mono fun j l => ?_))
    exact (excMod_mono _ _ l).trans_eq (excMod_eq_excess _ _ (pos.trans_le l))
  obtain ⟨j, l, pos⟩ := (((tendsto_ultrafilterLimitMean _ _ (Weight.bdd_apply _ bdd)).eventually_const_le ((sub_lt_self _ e).trans_le b)).and
    (Nat.hyperfilter_le_atTop (eventually_gt_atTop 0))).exists
  have pos : (0 : ℝ) < j := Nat.cast_pos.2 pos
  filter_upwards [eventually_ge_atTop (j : ℝ)] with θ g
  refine sub_le_iff_le_add.1 (l.trans (Weight.mono _ fun z => ?_))
  simpa only [excMod_eq_excess _ _ pos, excMod_eq_excess _ _ (pos.trans_le g)] using excMod_mono (blockOf (Q.joint z) p x) C g

theorem isGeneric_of_passes (c : Q.IsContinuous w) (h : ∀ t ∈ countableTests S, Q.Passes w t) : Q.IsGeneric w :=
  isGeneric_of_star (generic_of_passes c h) (generic_of_passes c.star fun t m => (h t m).star)

end

namespace IsGeneric
variable (h : Q.IsGeneric w)
include h

theorem generic : Generic f (w.map Q.pt) := have := h.isMean; Q.generic_iff.2 h.type

theorem isContinuous : Q.IsContinuous w := fun m ε e => (Metric.tendsto_nhds.1 (S.continuous_member.tendsto m) ε e).mono fun u =>
  (Filter.Tendsto.eventually_le_const · (h.type_const.tendsto_dist (.gen u) (.gen m)))

theorem passes (t : Test) : Q.Passes w t := by
  have := h.isMean
  refine ⟨fun _ e => ?_, fun _ e => ?_⟩
  · obtain ⟨G, g, l⟩ := ((h.generic.below _ _).exists_le (isJoint_testRank f t) e).exists_mem_of_smallSets
    rw [limitMean_pow_testRank] at l
    exact (w.ae_pow (p := (Q.pt · ∈ G)) g).mono fun z => l fun i => Q.pt (z i)
  have a := h.generic.pow_eq (isJoint_testRank f t)
  rw [limitMean_pow_testRank, pow_map] at a
  have (a : t.α) : Q.Joint w fun z => Sum.elim (fun g m => f (S.const.toLin (S.value g m))) (fun i => Q.value (z i)) (t.x a).1 (t.x a).2 := by
    rcases t.x a with ⟨g | i, m⟩
    · exact ⟨_, by simpa only [SitedFieldEmbedding.invOn_apply, Sum.elim_inl] using Tracks.const (j := fun _ => (Fun.const K).invOn) ⟨f (S.const.toLin (S.value g m)), trivial, rfl⟩⟩
    · exact ⟨_, tracks_joint (Q.values_member w m) i⟩
  choose X x using this
  obtain ⟨θ, p, l⟩ := ((eventually_gt_atTop 0).and (((h.lossless_joint ⟨_, .sigma fun a => (x a).copy (t.p a)⟩).test t.mat).eventually_le_const e)).exists
  rw [Weight.map_sub] at l
  exact ⟨θ, p, a ▸ sub_le_iff_le_add'.1 l⟩

theorem star : haveI := h.isMean; Q.star.IsGeneric (seqs w) := have := h.isMean; isGeneric_of_passes h.isContinuous.star fun t _ => (h.passes t).star

end IsGeneric
end Sample

theorem _root_.RankTwoForms.GenericSurface.hasCriterion (S : GenericSurface Ω) : S.HasCriterion :=
  ⟨countableTests S, Set.countable_range _, fun _ _ _ => Sample.isGeneric_of_passes⟩

end RankTwoForms.Points
