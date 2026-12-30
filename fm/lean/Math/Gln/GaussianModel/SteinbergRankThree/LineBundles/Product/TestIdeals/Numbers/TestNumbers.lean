import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.TestIdeals.Numbers.WideSheafNumbers
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.TestIdeals.Subspaces.Defs
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.TestIdeals.TwistedModule

noncomputable section
namespace SteinbergRankThree.Bundles.Grove
open GaussianFoundations Maass RankTwoForms Half Lam Equiv Function Finset
open scoped Pointwise FinsetFamily Classical

variable [Datum] [TatePeriod] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {T₀ : Framing K} {I J : Finset (Curve T₀.source.sites)}
  (D : Grove T₀ I) (E : Grove T₀ J) (f : RealForm) (τ : Twist K) [τ.Sound]

private theorem number_eq_rank {I V : Type} [Fintype I] [AddCommGroup V] [Module (Bop K)ᵐᵒᵖ V] {φ : (weights I).S →+* Module.End (UnitBallSubring₆ K) V}
    {A B : Pieces φ} (ε) (e : B = A) : f.number ε A.mod = B.rank (f.state K ε univ.toList) := e ▸ rfl

@[irreducible] def number (𝔉 : Finset (Finset D.κ)) : ℝ :=
  f.number (fun c : I => c.1.sign) ((D.row (τ.exists_stage I D.T.source.countable).choose_spec).sum D.wide 𝔉).mod

@[simp] theorem number_empty : D.number f τ ∅ = 0 := by unfold number; exact Twist.Stage.Row.rank_empty ..

theorem number_add (𝔉 𝔊) : D.number f τ (𝔉 ∪ 𝔊) + D.number f τ (𝔉 ⊻ 𝔊) = D.number f τ 𝔉 + D.number f τ 𝔊 := by
  unfold number; exact Twist.Stage.Row.rank_union ..

section

variable {τ} {Z : τ.Stage I} (d : Disjoint Z.sites D.sites)

theorem number_singleton (F) : D.number f τ {F} = (D.row d).number f (·.1.sign) (D.wide F) := by
  rw [number, Twist.Stage.Row.sum_singleton]
  exact (D.row d).number_copy f (D.row (τ.exists_stage I D.T.source.countable).choose_spec) _ (.refl _) (fun _ => .refl _) (fun _ => rfl) _ (D.wide F) rfl

theorem number_eq (𝔉) : D.number f τ 𝔉 = ((D.row d).sum D.wide 𝔉).rank (f.state K (·.1.sign) univ.toList) := by
  induction 𝔉 using sums_induction with
  | empty => rw [number_empty, Twist.Stage.Row.rank_empty]
  | single F => exact (D.number_singleton f d F).trans (number_eq_rank f _ ((D.row d).sum_singleton D.wide F))
  | union 𝔉 𝔊 => linarith [D.number_add f τ 𝔉 𝔊, (D.row d).rank_union D.wide 𝔉 𝔊 (f.state K (·.1.sign) univ.toList)]

end

theorem number_copy (g : Perm Site) (h : g • I = J) (𝔉) : (D.copy g h).number f τ 𝔉 = D.number f τ 𝔉 := by
  induction 𝔉 using sums_induction with
  | empty => rw [number_empty, number_empty]
  | union 𝔉 𝔊 => linarith [D.number_add f τ 𝔉 𝔊, (D.copy g h).number_add f τ 𝔉 𝔊]
  | single F =>
    obtain ⟨_, a⟩ := τ.exists_stage I D.T.source.countable
    obtain ⟨_, b⟩ := τ.exists_stage J (D.copy g h).T.source.countable
    rw [D.number_singleton f a, number_singleton _ f b]
    exact (D.row a).number_copy f _ _ (copyEquiv g h) (fun a => (D.isCopy g a).label) (D.active_copy g h) _ _ (funext fun a => (D.isCopy g a).w)

theorem number_union (d : Disjoint D.sites E.sites) (𝔉 𝔊) : (D.union E d).number f τ (image₂ disjSum 𝔉 𝔊) = D.number f τ 𝔉 * E.number f τ 𝔊 := by
  have add (𝔉 𝔉' 𝔊 𝔊') := (D.union E d).number_add f τ (image₂ disjSum 𝔉 𝔊) (image₂ disjSum 𝔉' 𝔊')
  have e (𝔉 𝔉' : Finset (Finset D.κ)) (𝔊 𝔊' : Finset (Finset E.κ)) : image₂ disjSum 𝔉 𝔊 ⊻ image₂ disjSum 𝔉' 𝔊' = image₂ disjSum (𝔉 ⊻ 𝔉') (𝔊 ⊻ 𝔊') :=
    image₂_image₂_image₂_comm fun _ _ _ _ => by ext (_ | _) <;> simp
  induction 𝔉 using sums_induction generalizing 𝔊 with
  | empty => rw [image₂_empty_left, number_empty, number_empty, zero_mul]
  | union 𝔉 𝔉' a b c =>
    have := add 𝔉 𝔉' 𝔊 𝔊
    have i := E.number_add f τ 𝔊 𝔊
    rw [union_self, add_right_inj] at i
    rw [e, a, b, c, i, ← image₂_union_left] at this
    linear_combination this - E.number f τ 𝔊 * D.number_add f τ 𝔉 𝔉'
  | single F => ?_
  induction 𝔊 using sums_induction with
  | empty => rw [image₂_empty_right, number_empty, number_empty, mul_zero]
  | union 𝔊 𝔊' a b c =>
    have := add {F} {F} 𝔊 𝔊'
    rw [e, singleton_sups_singleton, sup_idem, a, b, c, ← image₂_union_right] at this
    linear_combination this - D.number f τ {F} * E.number_add f τ 𝔊 𝔊'
  | single G =>
    obtain ⟨_, a⟩ := τ.exists_stage I D.T.source.countable
    obtain ⟨_, b⟩ := τ.exists_stage J E.T.source.countable
    obtain ⟨_, c⟩ := τ.exists_stage ↥(I ∪ J) (D.union E d).T.source.countable
    rw [image₂_singleton, D.number_singleton f a, E.number_singleton f b, number_singleton _ f c]
    exact ((D.union E d).row c).number_mul f _ (D.row a) (E.row b) (D.unionEquiv E d) (.refl _) (by rintro (_ | _) <;> rfl) (D.active_union E d) _
      (D.wide F) (E.wide G) (D.woods.mono_sum E.woods F G)

end SteinbergRankThree.Bundles.Grove
