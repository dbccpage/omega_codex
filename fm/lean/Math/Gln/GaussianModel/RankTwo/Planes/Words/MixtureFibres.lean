import Gln.GaussianModel.RankTwo.Planes.Words.Defs
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Constants
import Gln.GaussianModel.RankTwo.Algebraicity.Gauss.GaussianFlags.StacksAndSums

noncomputable section
namespace RankTwoForms.Planes.Letters
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter
variable {L : Lin} [World L] {I : Type} {𝒰 : Ultrafilter I} {v : I → Tests L} (ℒ : ValuedLimit 𝒰 (fun _ => L) v) {S R : Set Site}
  {β : I → GaussianFoundations.Flag (L.Sub Unit)}

theorem corr_perm_of_fixed (c : S.Countable) (b : ∀ i r, On S (β i r)) {g : Equiv.Perm Site} (e : ∀ s ∈ S, g s = s) (E) :
    corr ℒ β (perm g E) = corr ℒ β E := by
  refine intervalIntegral.integral_congr fun r _ => ?_
  have := HasLim.of_on c (b · r)
  have k : perm g (special ℒ (β · r)) = special ℒ (β · r) := On.fixed (ValuedField.red.on (ℒ.on_lim (.of_forall (b · r)))) e
  dsimp only
  rw [← (perm g).rk_eq (_ ⊓ special ℒ fun _ => E), Hom.map_inf, k]; simp [special]

variable (h : ∀ᶠ i in 𝒰, (v i).TrivialOn Neutral)

def constPoint : GaussianFoundations.PPoint (Neutral : Class L) ⊤ ℒ.K.Res where
  toFun X := ValuedField.red (ℒ.lim fun _ => X)
  le := le_top
  rk_eq _ := (ValuedField.red.rk_eq _).trans (ℒ.rk_lim_eq tendsto_const_nhds)
  le_comap _ _ l := ValuedField.red.le_comap (ℒ.lim_le_comap (.of_forall fun _ => l))
  map_perm := by simp
  map_map f X n := by
    refine (eq_of_le_of_rk_le ((ValuedField.red.map_le ..).trans (ValuedField.red.mono (ℒ.map_lim_le _ f))) ?_).symm
    rw [ℒ.rk_map_red_const h (.of_forall fun _ => n), ValuedField.red.rk_eq, ℒ.rk_lim, ultralimit_map₂]

theorem special_mix {α : Type} [Fintype α] {Q : Partition L α} (n : Q.In Neutral) (o : Q.In (On R)) {X : I → α → L.Sub Unit}
    (l : ∀ a, HasLim (X · a)) (x : ∀ i a, On Rᶜ (X i a)) :
    special ℒ (fun i => Q.mix (X i)) = (Q.value (constPoint ℒ h) n).mix fun a => special ℒ (X · a) := by
  refine Eq.trans (congrArg (ℒ.redPoint ·) ?_) (ℒ.redPoint.map_mix (Q := Q.image (udiag 𝒰 L).toEmb) (X := fun a => ulim 𝒰 (X · a)) (fun _ => rfl)
    fun a => (o.emb _).off (on_ultralimit (.of_forall (x · a))))
  simp only [Partition.mix, ultralimit_finsetSup, ultralimit_inf, ultralimit_pow, ulim_const_eq_ultrapowerDiagonal]; rfl

include h

theorem rk_special_mix {α : Type} [Fintype α] {Q : Partition L α} (n : Q.In Neutral) (o : Q.In (On R)) {X Y : I → α → L.Sub Unit}
    (l : ∀ a, HasLim (X · a)) (l' : ∀ a, HasLim (Y · a)) (x : ∀ i a, On Rᶜ (X i a)) (y : ∀ i a, On Rᶜ (Y i a)) :
    rk (special ℒ (fun i => Q.mix (X i)) ⊓ special ℒ fun i => Q.mix (Y i)) = ∑ a, rk (Q a) * rk (special ℒ (X · a) ⊓ special ℒ (Y · a)) := by
  have on {R} {X : I → L.Sub Unit} [HasLim X] (x : ∀ i, On R (X i)) : On R (special ℒ X) := ValuedField.red.on (ℒ.on_lim (.of_forall x))
  have q : (Q.value (constPoint ℒ h) n).In (On R) := fun a => on fun _ => o a
  rw [special_mix ℒ h n o l x, special_mix ℒ h n o l' y, Partition.rk_mix_inf_mix _ (fun a => q.off (on (x · a))) fun a => q.off (on (y · a))]
  simp only [Partition.value_apply, (constPoint ℒ h).rk_const (n _)]

theorem rk_special_stack {u : Label L ℝ} (w : u.IsUniform) (n : u.In Neutral) (o : u.In (On R)) (c : S.Countable) (c' : R.Countable)
    (d : Disjoint S R) (b : ∀ i r, On S (β i r)) {E} (e : On Rᶜ E) :
    rk (special ℒ (fun i => u.integral (β i)) ⊓ special ℒ fun _ => E) = corr ℒ β E := by
  have on {R} {X : I → L.Sub Unit} [HasLim X] (x : ∀ i, On R (X i)) : On R (special ℒ X) := ValuedField.red.on (ℒ.on_lim (.of_forall x))
  have l (r) := HasLim.of_on c (b · r)
  have b' (i r) : On Rᶜ (β i r) := On.compl (b i r) d.symm
  have k (i) := Label.hasIntegral_flag (o.off <| b' i ·)
  have := HasLim.of_on (c.union c') fun i => (k i).mem (On.closed (S ∪ R)) (On.inr <| o ·) (On.inl <| b i ·)
  have q : (u.value (constPoint ℒ h) n).In (On R) := fun a => on fun _ => o a
  have anti : Antitone fun r => special ℒ (β · r) := fun _ _ k => ValuedField.red.mono (ℒ.lim_le_lim fun i => (β i).antitone k)
  have g := Label.hasIntegral_of_antitone anti fun r => q.off (on (b' · r))
  rw [corr, weight, ← (w.value (constPoint ℒ h) n).integral_eq, ← g.rk_inf (q.off (on fun _ => e))]
  congr 2
  refine dist_le_zero.1 (ge_of_tendsto (tendsto_const_div_atTop_nhds_zero_nat (4 : ℝ)) ((eventually_gt_atTop 0).mono fun m p => ?_))
  have a := Algebraicity₂.Gauss.dist_digits (w.value _ n) g anti p
  set Q := u.partition _ (Legs.ReciprocityClassField.Degrees.measurableSet_digit m)
  have : HasLim fun i => Q.mix fun a => β i (a / m) := by unfold Partition.mix; infer_instance
  have z := (ValuedField.red.dist_le _ _).trans (ℒ.dist_lim_le (.of_forall fun i => Algebraicity₂.Gauss.dist_digits w (k i) (β i).antitone p))
  refine (dist_triangle_right _ _ _).trans ((add_le_add z (le_of_eq_of_le (congrArg _ ?_) a)).trans (le_of_eq (by ring)))
  exact special_mix ℒ h n.partition o.partition (fun _ => l _) fun _ _ => b' ..

end RankTwoForms.Planes.Letters
