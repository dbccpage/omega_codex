import Gln.GaussianModel.RankTwo.Points.Skew.Defs

noncomputable section
namespace RankTwoForms.Points
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology ValuedField

def nearTurn (t : LegTurn) : Member := .ofLegs 1 (.exp (0, t))

variable (t : LegTurn)

@[simp] theorem nearTurn_g : (nearTurn t).g = 1 := rfl
@[simp] theorem nearTurn_scale (i) : (nearTurn t).scale i = 1 := by fin_cases i <;> simp [nearTurn]

theorem _root_.RankTwoForms.Member.comm_of_g {u : Member} (h : u.g = 1) (m) : m * u = u * m := by ext : 1 <;> simp [h, funext_iff, mul_comm]

variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] (S : GenericSurface Ω) (f : SitedFieldEmbedding S.const.lin K)

abbrev turnEmb : SitedFieldEmbedding S.const.lin K := f.comp (Symmetry.act S (nearTurn t)).const

variable {S f}

theorem act_const_comm {u : Member} (h : u.g = 1) (m) {ι : Type} [Finite ι] (X : S.const.lin.Sub ι) :
    (Symmetry.act S u).const ((Symmetry.act S m).const X) = (Symmetry.act S m).const ((Symmetry.act S u).const X) :=
  S.const.incl.eq_iff.1 (by simp only [Symmetry.incl_const, Symmetry.act_emb, ← S.act.mul_apply, Member.comm_of_g h])

namespace Sample
variable (Q : Sample S f) {γ : Weight Q.P}

abbrev turn (t) : Sample S (turnEmb t S f) := Q.twist (.act S (nearTurn t))

variable {Q}

theorem KeepsRanks.twist (h : Q.KeepsRanks γ) (u) : (Q.twist (.act S u)).KeepsRanks γ := fun α ι κ _ _ _ n p x C φ => by
  refine (h p (fun a => ((x a).1, (x a).2 * u)) ((Symmetry.act S u).const C) φ).congr fun r => ?_
  simp only [SitedFieldEmbedding.comp_apply, act_const_comm (u := .of 1 r) rfl, blockOf, joint, Symmetry.act_member, mul_assoc, Member.comm_of_g (u := .of 1 r) rfl]

theorem KeepsShares.twist (h : Q.KeepsShares γ) (g : Q.IsGeneric γ) (u) : (Q.twist (.act S u)).KeepsShares γ := fun C c X ε e => by
  refine (h (S.const_act u c) (S.act u X) ε e).mono fun r h B v => ?_
  have := h B ((g.values_twist _).2 (by
    simpa only [Symmetry.act_emb, ← S.act.mul_apply, Member.comm_of_g (u := .of 1 r) rfl] using (g.values_twist _).1 (((g.twist _).values_twist _).1 v)))
  have e : S.const.toLin (S.act u C) = (Symmetry.act S u).const (S.const.toLin C) :=
    S.const.incl.eq_iff.1 (by simp [SubField.incl_toLin c, SubField.incl_toLin (S.const_act u c)])
  simpa only [Emb.excess_hom_eq, SitedFieldEmbedding.comp_apply, e, act_const_comm (u := .of 1 r) rfl] using this

theorem KeepsHulls.twist (h : Q.KeepsHulls γ) (g : Q.IsGeneric γ) (u) : (Q.twist (.act S u)).KeepsHulls γ := fun Z z Λ l ε e => by
  refine (h ((S.over_act (m := u)).2 z) Λ l ε e).mono fun r h Y v => ?_
  have a := ((g.twist (.act S u)).evaluates_twist (.act S (.of 1 r)) z).1 v
  rw [Symmetry.act_emb, g.evaluates_twist (.act S u) (S.over_act.2 z), Symmetry.act_emb, S.act_act_sys] at a
  have := h Y ((g.evaluates_twist (.act S (.of 1 r)) (S.over_act.2 z)).2 (by rw [Symmetry.act_emb, S.act_act_sys]; rwa [Member.comm_of_g (u := .of 1 r) rfl] at *))
  rwa [SitedFieldEmbedding.rank_sysMap, S.hull_act] at this

end Sample
end RankTwoForms.Points
