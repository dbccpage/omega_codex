import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Operators
import Gln.GaussianModel.Foundations.Ultralimits.SubquotientRank
import Gln.GaussianModel.Foundations.Ultralimits.Completeness
noncomputable section
namespace SteinbergRankThree.Isogeny
open GaussianFoundations GaussianFoundations.Laurent

class Scalars (L : Lin) where
  scalar : ℂ →+* Op L
  scalar_mem {ι : Type} [Finite ι] (X : L.Sub ι) (c : ℂ) {x} : x ∈ X → (fun i => scalar c (x i)) ∈ X
export Scalars (scalar)

variable {L : Lin} [Scalars L]

instance instModuleComplexM : Module ℂ L.M := .compHom _ ((operators L).subtype.comp (scalar : ℂ →+* Op L))

@[simp] theorem scalar_apply (c : ℂ) (v : L.M) : (scalar c : Op L) v = c • v := rfl

instance instSMulMemClassSubComplexForallMOfFinite {ι : Type} [Finite ι] : SMulMemClass (L.Sub ι) ℂ (ι → L.M) := ⟨fun {X} c _ => Scalars.scalar_mem X c⟩

inductive Derived (K : Lin) [Ranked K] : ∀ (L : Lin) [Ranked L], Prop
  | refl : Derived K K
  | emb {L L' : Lin} [Ranked L] [Ranked L'] : Derived K L → Emb L' L → Derived K L'
  | subquot {L : Lin} [Ranked L] {α : Type} [Finite α] (S : Subquot L α) : Derived K L → Derived K S.lin
  | ultra {I : Type} {𝒰 : Ultrafilter I} {L : I → Lin} [∀ i, Ranked (L i)] {L' : Lin} [Ranked L'] :
    (∀ i, Derived K (L i)) → Ultra 𝒰 L L' → Derived K L'

theorem Derived.trans {K L M : Lin} [Ranked K] [Ranked L] [Ranked M] (h : Derived K L) (k : Derived L M) : Derived K M := by
  induction k with
  | refl => exact h
  | emb _ e i => exact i.emb e
  | subquot S _ i => exact i.subquot S
  | ultra _ Λ i => exact .ultra i Λ
