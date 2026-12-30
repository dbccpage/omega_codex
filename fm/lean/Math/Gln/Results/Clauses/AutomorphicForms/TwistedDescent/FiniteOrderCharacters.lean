import Gln.Results.Clauses.AutomorphicForms.TwistedDescent.IntermediateStatements
import Gln.Results.Clauses.AutomorphicForms.Transfer.GlobalParameter
import Gln.Results.Clauses.AutomorphicForms.LanglandsParameters.HeckeCentralCharacters
import Gln.Results.Clauses.AutomorphicForms.Functoriality.Statement

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Matrix

noncomputable section
namespace MainClauses.ArithmeticGeometry.Twist
open AutomorphicRepresentationsGL WeilDeligneTheory LocalLanglandsTheory Transfer Param.Chars
open AutomorphicTensorProduct (Isob twI)
open Lift (U)

theorem s_character (_pr : FunctorialOperations.Products) : St_character := fun D hD K _ ν c o => by
  have b := Pairs.base hD
  have L := b.lawsA K
  let r : Grp D K →* U 1 := MonoidHom.mk' (fun z => ⟨(ν z : ℂ) • 1, mem_unitaryGroup_iff.2 (by
    rw [star_smul, star_one, smul_mul_smul_comm, mul_one, Complex.star_def, Complex.mul_conj', Circle.norm_coe]
    simp)⟩) fun x y => Subtype.ext (by
      show (ν (x * y) : ℂ) • (1 : LocalLanglandsTheory.Mat 1) = ((ν x : ℂ) • 1) * ((ν y : ℂ) • 1)
      rw [smul_mul_smul_comm, mul_one, map_mul, Circle.coe_mul])
  obtain ⟨t, i, e⟩ := FunctorialityConsequences.isRep b K r (((continuous_subtype_val.comp c).smul continuous_const).subtype_mk _)
  have tr : ∀ z : Grp D K, (t z).trace = ν z := fun z => by
    rw [e]
    show ((ν z : ℂ) • (1 : LocalLanglandsTheory.Mat 1)).trace = _
    simp
  obtain ⟨A, a⟩ := L.aut _ _ i
  obtain ⟨χ, u, rfl⟩ := exists_hecke a.1 (L.dim _ _ _ a)
  have pw (j : ℕ) : ∃ (η : Hecke K) (s : D.Z → LocalLanglandsTheory.Mat 1), η.χ = χ.χ ^ (j + 1) ∧ IsAttachedParameter (isobaricOfHecke η) D s ∧
      ∀ z : Grp D K, (s z).trace = (ν z : ℂ) ^ (j + 1) := by
    induction j with
    | zero => exact ⟨χ, t, (pow_one _).symm, a, fun z => (tr z).trans (pow_one _).symm⟩
    | succ j ih =>
      obtain ⟨η, s, p, q, w⟩ := ih
      have y := attached_twist b u q a
      rw [((b.chars b.prerequisites₃).1 K χ _ u a.1).2.2.2.2.1] at y
      refine ⟨η.mul χ, _, by rw [pow_succ, ← p]; rfl, y, fun z => ?_⟩
      rw [trace_smul, w, ((det_fin_one (t z)).trans (trace_fin_one (t z)).symm).trans (tr z)]
      exact (pow_succ' _ _).symm
  refine ⟨χ, t, ?_, a, tr, fun B n ρ ρ' h i' e' => ?_⟩
  · obtain ⟨m, m0, hm⟩ := isOfFinOrder_iff_pow_eq_one.1 o
    obtain ⟨η, s, p, q, w⟩ := pw m
    obtain rfl : η = χ := one1_injective ((L.inj _ _ _ _ _ _ q a).2 fun g hg => by
      have z := DFunLike.congr_fun hm ⟨g, (Global.mem b g).1 hg⟩
      rw [MonoidHom.pow_apply, MonoidHom.one_apply] at z
      refine (w ⟨g, (Global.mem b g).1 hg⟩).trans (.trans ?_ (tr ⟨g, (Global.mem b g).1 hg⟩).symm)
      rw [pow_succ, ← Circle.coe_pow, z, Circle.coe_one, one_mul])
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨m, m0, mul_eq_right.1 ((pow_succ _ _).symm.trans p.symm)⟩
  · obtain ⟨-, v, -, w, -⟩ := (b.chars b.prerequisites₃).1 K χ B u h.1
    refine (L.ten _ _ _ ρ t ρ' _ _ _ h a i' (fun g hg => ?_) v).2 w
    rw [e' ⟨g, (Global.mem b g).1 hg⟩, tr ⟨g, (Global.mem b g).1 hg⟩, trace_smul, smul_eq_mul, mul_comm]

end MainClauses.ArithmeticGeometry.Twist
