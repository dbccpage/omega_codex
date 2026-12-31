import Gln.GaussianModel.RankTwo.Multipliers.Balls.Divisor.Main

namespace RankTwoForms.Origin
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Surf SubsystemClass
open scoped RealInnerProductSpace

variable {K K' L : Ground} {O : Origin K} {B B' : Ball}

namespace Small
variable (h : O.Small B) (z : Centre K L)
include h

theorem mono (l : B ≤ B') : O.Small B' := ⟨h.proper.mono l, fun f z k => h.generic f z (l.trans k)⟩

theorem map (f : K.Hom K') : (O.map f).Small B := ⟨(proper_map f).2 h.proper, fun g => h.generic (g.comp f)⟩

theorem isGeneric : O.IsGeneric z B := h.generic K.id z le_rfl

theorem divisor_fst : (O.divisor z B).1 = 0 := by
  have o (a) := (h.isGeneric z).orthogonal (a, 0)
  exact funext (Fin.forall_fin_two.2 ⟨by simpa [dot] using o (Pi.single 1 1), by simpa [dot] using o (Pi.single 0 1)⟩)

theorem dot_divisor : dot (O.divisor z B) (O.divisor z B) = -(2 * O.weight B) := by simp [dot_self, h.divisor_fst, h.proper.weight_eq z]

theorem dot_rest : dot (O.rest z B) (O.divisor z B) = 2 * O.weight B := by simp [rest, h.dot_divisor, (h.isGeneric z).orthogonal]

theorem dot_sub_sq (α) : dot (z.cl α - O.divisor z B) (z.cl α - O.divisor z B) = dot α α - 2 * O.weight B := by
  simp [h.dot_divisor, dot_comm _ (z.cl α), (h.isGeneric z).orthogonal]

theorem weight_sub_mem (m : B'.members = B.members) (l : B'.radius ≤ B.radius) : O.weight B - O.weight B' ∈
    Set.Icc (‖O.divisor z B - O.divisor z B'‖ ^ 2) ((1 - B'.radius / B.radius) * dot (K.S.cls (O.prod B.members)) (K.S.cls (O.prod B.members))) := by
  have h' := h.mono ⟨m.ge, l⟩
  have a := ((h.proper.divisor_le_smul z m l).add ((h.proper.divisor_nonneg z).smul (sub_nonneg.2 ((div_le_one B.pos).2 l)))).dot (h'.proper.nef_rest z)
  have b := (h.proper.divisor_le_add z m l).dot ((h.proper.nef_rest z).add (h'.proper.nef_rest z))
  have c : dot (O.divisor z B - O.divisor z B') (O.divisor z B - O.divisor z B') = -(2 * ‖O.divisor z B - O.divisor z B'‖ ^ 2) := by
    rw [dot_self]; simp [Prod.norm_def, h.divisor_fst, h'.divisor_fst]
  simp only [rest, m, dot_add_left, dot_add_right, dot_sub_left, dot_sub_right, dot_smul_right, dot_zero_right, IsChange.dot_cl, h.dot_divisor, h'.dot_divisor,
    dot_comm (O.divisor z _) (z.cl _), (h.isGeneric z).orthogonal, (h'.isGeneric z).orthogonal, dot_comm (O.divisor z B') (O.divisor z B)] at a b c
  constructor <;> linarith

end Small

theorem exists_le_weight (O : Origin K) (s) : ∃ C : ℕ, ∀ B, O.Small B → B.members = s → B.radius ^ C ≤ O.weight B := by
  obtain ⟨C, α, h⟩ := O.exists_dot_le s
  refine ⟨C + 1, fun B b m => ?_⟩
  have l := b.dot_sub_sq K.centre α ▸ h B b.proper m
  have := (b.proper.lt K.centre).trans_le (K.centre.over_vanishing (O.fixed_prod _).isOver).share_le_one
  rw [pow_succ]; nlinarith [pow_pos B.pos C]

theorem Small.weight_pos (h : O.Small B) : 0 < O.weight B := let ⟨C, l⟩ := O.exists_le_weight B.members; (pow_pos B.pos C).trans_le (l B h rfl)

end RankTwoForms.Origin
