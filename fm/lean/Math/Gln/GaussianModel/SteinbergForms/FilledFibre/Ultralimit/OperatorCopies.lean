import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.ProjectorEmbedding
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.SubmoduleLimits

noncomputable section
namespace SteinbergForms.Filling.Limit
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Lin.Sub
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (Deep IsProj)
open Maass.Reduction.ValuationRanks.Valuations (diag diag_apply hasMap_diag)
variable [SteinbergRankThree.Datum] {I ι : Type} [Finite ι] {𝒰 : Ultrafilter I} {K : Lin} [Tensor K] [ValuedField K] (V : ValuedPow 𝒰 1 K) [v : IsScaled V]
  {k : I → ℕ} {S T : Set Site} {d d' d'' : ℕ} {e e' e'' x y c : I → Bop K}

theorem tends_rep (h : Limited 𝒰 c) : Tends V (fun i => rep ι (c i)) (rep ι (limitBoundedOperator V c)) := by
  classical
  have := Fintype.ofFinite ι
  have e {L : Lin} [Tensor L] [ValuedField L] (c : Bop L) :
      rep ι c = ∑ j, (Lin.Map.ofMat (.extend fun _ => j)).comp ((Bop.val c).comp (.ofMat (.pull fun _ => j))) := by
    ext; simp [diag_apply, Function.extend]
  simpa only [e] using Tends.sum .univ fun j _ => (Tends.ofMat (.extend fun _ => j)).comp ((h.tends V).comp (.ofMat (.pull fun _ => j)))

variable (𝒰 k S d e) in
structure Blow where
  up (i) : K.Map (Fin (k i)) (Fin d)
  down (i) : K.Map (Fin d) (Fin (k i))
  countable : S.Countable
  isProj (i) : IsProj (e i)
  on_proj (i) : (e i).On S
  on_up (i) : On S (up i).graph
  on_down (i) : On S (down i).graph
  retract : ∀ᶠ i in 𝒰, Retract (rep _ (e i)) 1 (up i) (down i)

namespace Blow
variable (α : Blow 𝒰 k S d e) (β : Blow 𝒰 k S d' e') (γ : Blow 𝒰 k S d'' e'')

include α in
theorem limited : Limited 𝒰 e := ⟨⟨S, α.countable, α.on_proj⟩, _, .of_forall fun i => (α.isProj i).deep⟩

def magnusAuxiliaryRingMap (x : I → Bop K) : V.K.Map (Fin d) (Fin d') := Classical.epsilon (Tends V fun i => (β.up i).comp ((rep _ (x i)).comp (α.down i)))

theorem magnus_tends_limitOperator (h : Limited 𝒰 x) : Tends V (fun i => (β.up i).comp ((rep _ (x i)).comp (α.down i))) (α.magnusAuxiliaryRingMap V β x) := by
  obtain ⟨⟨T, c, o⟩, t, l⟩ := And.intro h.sites h.exists_le
  refine Classical.epsilon_spec (Tame.exists_tends v.1 (.of_on (t := t) (α.countable.union c) (fun i =>
    Class.HasMap.comp (On.inl (β.on_up i)) (.comp (hasMap_diag (On.inr (o i))) (On.inl (α.on_down i)))) ?_))
  filter_upwards [l, α.retract, β.retract] with i l a b
  simpa using act_le_ball_add b.up_le (act_le_ball_add (diag_act_le l) a.down_le)

theorem magnus_limitOperator_eq_of_tends {b a} (h : Limited 𝒰 x) (t : Tends V a b) (r : ∀ᶠ i in 𝒰, ∀ u, β.up i (rep _ (x i) (α.down i u)) = a i u) : α.magnusAuxiliaryRingMap V β x = b :=
  (α.magnus_tends_limitOperator V β h).unique t (r.mono fun _ r => Lin.Map.ext r)

theorem magnus_limitOperator_add (h : Limited 𝒰 x) (j : Limited 𝒰 y) : α.magnusAuxiliaryRingMap V β (x + y) = α.magnusAuxiliaryRingMap V β x + α.magnusAuxiliaryRingMap V β y :=
  α.magnus_limitOperator_eq_of_tends V β (h.add j) ((α.magnus_tends_limitOperator V β h).add (α.magnus_tends_limitOperator V β j)) (by simp)

theorem magnus_limitOperator_sub (h : Limited 𝒰 x) (j : Limited 𝒰 y) : α.magnusAuxiliaryRingMap V β (x - y) = α.magnusAuxiliaryRingMap V β x - α.magnusAuxiliaryRingMap V β y :=
  α.magnus_limitOperator_eq_of_tends V β (h.sub j) ((α.magnus_tends_limitOperator V β h).sub (α.magnus_tends_limitOperator V β j)) (by simp)

theorem magnus_limitOperator_comp (h : Limited 𝒰 x) (j : Limited 𝒰 y) : (β.magnusAuxiliaryRingMap V γ y).comp (α.magnusAuxiliaryRingMap V β x) = α.magnusAuxiliaryRingMap V γ (y * e' * x) :=
  (α.magnus_limitOperator_eq_of_tends V γ ((j.mul β.limited).mul h) ((β.magnus_tends_limitOperator V γ j).comp (α.magnus_tends_limitOperator V β h)) (β.retract.mono fun i r u => by
    simp [-RingHom.coe_comp, ← r.down_up])).symm

theorem mag_mul_left (h : Limited 𝒰 x) : α.magnusAuxiliaryRingMap V β (e' * x) = α.magnusAuxiliaryRingMap V β x :=
  α.magnus_limitOperator_eq_of_tends V β (β.limited.mul h) (α.magnus_tends_limitOperator V β h) (β.retract.mono fun i r u => by simpa using congr($r.up_right (rep _ (x i) (α.down i u))))

theorem mag_mul_right (h : Limited 𝒰 x) : α.magnusAuxiliaryRingMap V β (x * e) = α.magnusAuxiliaryRingMap V β x :=
  α.magnus_limitOperator_eq_of_tends V β (h.mul α.limited) (α.magnus_tends_limitOperator V β h) (α.retract.mono fun i r u => by simpa using congr(β.up i (rep _ (x i) ($r.left_down u))))

theorem magnus_limitOperator_mul (h : Limited 𝒰 x) (j : Limited 𝒰 y) (l : Limited 𝒰 c) (r : ∀ᶠ i in 𝒰, (β.up i).comp (rep _ (y i)) = (rep _ (c i)).comp (β.up i)) :
    α.magnusAuxiliaryRingMap V β (y * x) = (rep _ (limitBoundedOperator V c)).comp (α.magnusAuxiliaryRingMap V β x) :=
  α.magnus_limitOperator_eq_of_tends V β (j.mul h) ((tends_rep V l).comp (α.magnus_tends_limitOperator V β h)) (r.mono fun i r u => by simpa using congr($r (rep _ (x i) (α.down i u))))

theorem magnus_on_limitOperator_graph (h : Limited 𝒰 x) (o : ∀ i, (x i).On S) : On S (α.magnusAuxiliaryRingMap V β x).graph :=
  (α.magnus_tends_limitOperator V β h).on (.of_forall fun i => Class.HasMap.comp (β.on_up i) (.comp (hasMap_diag (o i)) (α.on_down i)))

theorem magnus_limitOperator_act_ball_bounded (h : Limited 𝒰 x) : (α.magnusAuxiliaryRingMap V β x).act (ball 0) ≲ ball 0 :=
  let ⟨_, l⟩ := (α.magnus_tends_limitOperator V β h).exists_le v.1; (Within.of_le l).trans (by within)

theorem magnus_limitOperator_act_le_of_deep {t : ℝ} (h : Limited 𝒰 x) (l : ∀ s < t, ∀ᶠ i in 𝒰, Deep s (x i)) : (α.magnusAuxiliaryRingMap V β x).act (ball 0) ≤ ball t := by
  refine le_ball_iff_lead.2 fun r p => ?_
  obtain ⟨s, p, q⟩ := exists_between p
  refine le_ball_iff_lead.1 ((α.magnus_tends_limitOperator V β h).act_le v.1 ?_) r p
  filter_upwards [l s q, α.retract, β.retract] with i l a b
  simpa using act_le_ball_add b.up_le (act_le_ball_add (diag_act_le l) a.down_le)

theorem tendsto_len_up {M : ∀ i, K.Mod (Fin (k i))} {N} (h : Spans V (fun i => (α.up i).act (M i)) N) (w : ∀ᶠ i in 𝒰, M i ≲ ball 0) (t) :
    Tendsto (fun i => len ((rep _ (e i)).act (M i)) (ball t)) 𝒰 (𝓝 (len N (ball t))) := by
  refine (h.tendsto_len t).congr' ?_
  filter_upwards [α.retract, w] with i r w
  rw [← r.up_right, act_comp]
  exact len_act_ball r.up_le r.down_le (by rw [← act_comp, r.down_up, ← act_comp, rep_comp, (α.isProj i).idem])
    ((w.act (rep _ (e i))).trans (.of_le (diag_act_le (α.isProj i).deep))) t

theorem tendsto_len_sup {A : Type} (s : Finset A) {d : A → ℕ} {e x : A → I → Bop K} (α : ∀ j, Blow 𝒰 k S (d j) (e j)) (h : ∀ j, Limited 𝒰 (x j)) (t) :
    Tendsto (fun i => k i * len (s.sup fun j => (e' i * x j i * e j i).lattice) (ball t)) 𝒰
      (𝓝 (len (s.sup fun j => ((α j).magnusAuxiliaryRingMap V β (x j)).act (ball 0)) (ball t))) := by
  have W (x : A → Bop K) : (s.sup fun j => (x j).lattice) ≲ ball 0 := finsetSup_within_iff.2 fun j _ => (x j).lattice_within
  refine (β.tendsto_len_up V (M := fun i => (s.sup fun j => (x j i * e j i).lattice).pow _)
    ((Spans.finsetSup s fun j => ((α j).magnus_tends_limitOperator V β (h j)).spans).congr ?_) (.of_forall fun i => ?_) t).congr fun i => ?_
  · filter_upwards [s.eventually_all.2 fun j _ => (α j).retract] with i r
    rw [Finset.apply_sup_eq_sup_comp (Lin.Sub.pow (Fin (k i))) (by simp [pow_sup]) (by simp), act_finsetSup]
    refine Finset.sup_congr rfl fun j m => ?_
    have : ((α j).down i).act (ball 0) = (rep _ (e j i)).act (ball 0) :=
      le_antisymm (by grw [← (r j m).left_down, act_comp, (r j m).down_le]) (by grw [← (r j m).down_up, act_comp, (r j m).up_le])
    rw [act_comp, act_comp, this, ← act_mul, ← map_mul, rep_ball]; rfl
  · have := W fun j => x j i * e j i
    rw [← ball_pow]; within
  · have := W fun j => e' i * x j i * e j i
    rw [rep_act, act_finsetSup, ← ball_pow]; simp only [← Bop.lattice_mul, ← mul_assoc]; rw [len_pow _ _]; simp

theorem tendsto_len (h : Limited 𝒰 x) (t) :
    Tendsto (fun i => k i * (e' i * x i * e i).len t) 𝒰 (𝓝 (len ((α.magnusAuxiliaryRingMap V β x).act (ball 0)) (ball t))) := by
  simpa only [Finset.sup_singleton, Bop.len] using β.tendsto_len_sup V {()} (fun _ => α) (fun _ => h) t

theorem magnus_limitOperator_eq_zero_of_tendsto (h : Limited 𝒰 x) (z : ∀ t, Tendsto (fun i => k i * (x i).len t) 𝒰 (𝓝 0)) : α.magnusAuxiliaryRingMap V β x = 0 := by
  refine ((α.magnus_tends_limitOperator V β h).eq_zero_iff v.1).2 fun t => ?_
  convert (α.magnus_tends_limitOperator V β h).tendsto_len v.1 t
  refine tendsto_nhds_unique (squeeze_zero (fun _ => mul_nonneg (by simp) (Bop.len_nonneg ..)) (fun i => ?_) (z t)) (α.tendsto_len V β h t)
  grw [(α.isProj i).deep.len_mul_right (t := t) _, (β.isProj i).deep.len_mul_left (t := t) _]

end Blow
end SteinbergForms.Filling.Limit
