import Gln.Results.AllFields.Rationality.UniqueModelsStatement
import Gln.Functoriality.SmallRank.PadicGroups.SmoothRepresentations.SchurLemmaHeisenberg
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.AdelicGroup

set_option autoImplicit false

namespace SectionsAndComplements.Close.RationalityOfParameters
open AutomorphicComparison (Rp)

namespace Unique
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [SecondCountableTopology H] {ρ : Rp H} (good : ρ.Good)
include good

theorem half {E : IntermediateField ℚ ℂ} {I I' : Type} {b : Module.Basis I ℂ ρ.Y} {b' : Module.Basis I' ℂ ρ.Y}
    (h : ∀ g i j, b.repr (ρ.π g (b i)) j ∈ E) (h' : ∀ g i j, b'.repr (ρ.π g (b' i)) j ∈ E) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ y, (∀ j, b'.repr y j ∈ E) → ∀ j, b.repr (c • y) j ∈ E := by
  classical
  have := good.2.1
  obtain ⟨i₀⟩ := b'.index_nonempty
  obtain ⟨j₀, t⟩ : ∃ j, b.repr (b' i₀) j ≠ 0 := not_forall.1 fun z => b'.ne_zero i₀ (b.repr.map_eq_zero_iff.1 (Finsupp.ext z))
  obtain ⟨f, hf⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff E _).1 t)
  obtain ⟨p, pE, pm, p0⟩ : ∃ p : ℂ →+ ℂ, (∀ z, p z ∈ E) ∧ (∀ a ∈ E, ∀ z, p (a * z) = a * p z) ∧ p (b.repr (b' i₀) j₀) ≠ 0 :=
    ⟨(algebraMap E ℂ).toAddMonoidHom.comp f.toAddMonoidHom, fun z => (f z).2, fun a m z => congrArg Subtype.val (f.map_smul ⟨a, m⟩ z),
      fun z => hf (Subtype.ext z)⟩
  obtain ⟨P, hP⟩ : ∃ P : ρ.Y →+ ρ.Y, ∀ y j, b.repr (P y) j = p (b.repr y j) :=
    ⟨b.repr.symm.toAddMonoidHom.comp ((Finsupp.mapRange.addMonoidHom p).comp b.repr.toAddMonoidHom), fun y j => by simp⟩
  have comm (g y) : P (ρ.π g y) = ρ.π g (P y) := by
    obtain ⟨c, rfl⟩ := b.repr.symm.surjective y
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add c d hc hd => simp only [map_add, hc, hd]
    | single i c =>
      have e : P (c • b i) = p c • b i := b.ext_elem fun j => by by_cases q : i = j <;> simp [hP, q]
      refine b.ext_elem fun j => ?_
      rw [b.repr_symm_single, e, hP, map_smul, map_smul, map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul,
        mul_comm c, pm _ (h g i j), mul_comm]
  have eq (y) (r : ∀ j, b'.repr y j ∈ E) : b'.constr ℂ (fun i => P (b' i)) y = P y := by
    conv_rhs => rw [← b'.linearCombination_repr y, Finsupp.linearCombination_apply, map_finsuppSum]
    rw [b'.constr_apply]
    refine Finsupp.sum_congr fun i _ => b.ext_elem fun j => ?_
    rw [hP, map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, pm _ (r i), hP]
  obtain ⟨c, e⟩ := WhittakerFunctionals.schur_gen ρ.π good.1 good.2 (b'.constr ℂ fun i => P (b' i)) fun g => b'.ext fun i => by
    rw [Module.End.mul_apply, Module.End.mul_apply, eq _ (h' g i), comm, b'.constr_basis]
  have val (y) : b'.constr ℂ (fun i => P (b' i)) y = c • y := by rw [e]; rfl
  refine ⟨c, fun z => p0 ?_, fun y r j => ?_⟩
  · rw [← hP, ← b'.constr_basis ℂ (fun i => P (b' i)) i₀, val, z, zero_smul, map_zero, Finsupp.zero_apply]
  · rw [← val, eq y r, hP]
    exact pE _

theorem models : HasUniqueModels ρ := fun E I I' b b' h h' => by
  classical
  have := good.2.1
  obtain ⟨i⟩ := b'.index_nonempty
  obtain ⟨c, c0, k⟩ := half good h h'
  obtain ⟨d, d0, l⟩ := half good h' h
  have m : d * c ∈ E := by simpa using l _ (k (b' i) (by simpa using h' 1 i)) i
  refine ⟨c, c0, fun y => ⟨k y, fun r j => ?_⟩⟩
  have := mul_mem (inv_mem m) (l _ r j)
  rwa [smul_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ (mul_ne_zero d0 c0)] at this
end Unique

theorem uniqueModels : UniqueModels := fun F _ n =>
  have : SecondCountableTopology (GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) := @SymplecticTransfer.glSecondCountable _ _ _ _ _ _ AutomorphicRepresentationsGL.finiteAdelesSecondCountable
  have : SecondCountableTopology (AutomorphicRepresentationsGL.FiniteAdelicGLAwayFrom (K := F) ∅ n) := SymplecticTransfer.secondCountable_subgroup _
  ⟨fun v _ => have := (LocalHarmonicAnalysis.Jac.glD v (Fin n)).sc; Unique.models, fun _ => Unique.models⟩

end SectionsAndComplements.Close.RationalityOfParameters
