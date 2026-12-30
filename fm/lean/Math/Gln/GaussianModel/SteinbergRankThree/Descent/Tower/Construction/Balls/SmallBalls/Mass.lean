import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.BallMass.Main
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Balls.SmallBalls.Basic

namespace RankTwoForms.Origin₃
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Surf SubsystemClass
open scoped RealInnerProductSpace

variable {K K' L : Ground} {O : Origin₃ K} {B B' : Ball}

theorem exists_dot_le (O : Origin₃ K) (s) : ∃ (C : ℕ) (α : K.S.SystemClass₂), ∀ B, O.Proper B → B.members = s →
    dot (K.centre.cl α - O.divisor K.centre B) (K.centre.cl α - O.divisor K.centre B) + B.radius ^ C ≤ dot α α := by
  obtain ⟨C, α, h⟩ := O.axioms.holder.exists_dot_le (s.map Member.index)
  have e : O.prod s = (Fun.map O.hom.emb).sysMap (O.axioms.prod (s.map Member.index)) := by
    simp [prod, member, SteinbergRankThree.Descent.Tower.Members.prod, map_multiset_prod]
  refine ⟨C, O.hom.cl α, ?_⟩
  rintro B p rfl
  have := h (K.centre.restrict O.hom) B.pos
  rw [Centre.vanishing_restrict _ _ (O.axioms.fixed_prod _).isOver, ← e] at this
  rw [O.hom.change.dot_cl, ← Ground.Hom.cl_comp]
  exact this p

theorem exists_le_weight (O : Origin₃ K) (s) : ∃ C : ℕ, ∀ B, O.Small B → B.members = s → B.radius ^ C ≤ O.weight B := by
  obtain ⟨C, α, h⟩ := O.exists_dot_le s
  refine ⟨C + 1, fun B b m => ?_⟩
  have l := b.dot_sub_sq K.centre α ▸ h B b.proper m
  have := (b.proper.lt K.centre).trans_le (K.centre.over_vanishing (O.fixed_prod _).isOver).share_le_one
  rw [pow_succ]; nlinarith [pow_pos B.pos C]

theorem Small.weight_pos (h : O.Small B) : 0 < O.weight B := let ⟨C, l⟩ := O.exists_le_weight B.members; (pow_pos B.pos C).trans_le (l B h rfl)

end RankTwoForms.Origin₃
