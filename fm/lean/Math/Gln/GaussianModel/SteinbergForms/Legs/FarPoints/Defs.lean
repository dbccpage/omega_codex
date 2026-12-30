import Gln.GaussianModel.SteinbergForms.Legs.Points.Defs
import Gln.GaussianModel.SteinbergForms.Legs.Germs
import Gln.GaussianModel.SteinbergForms.Legs.WeilGroups
import Gln.GaussianModel.SteinbergForms.Theta.Limit

noncomputable section
namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Motives Maass Filter Topology CM
open SteinbergRankThree (Origin)
open SteinbergForms.Theta (Test Family Pattern)

section
variable {L : Lin} [World L] [HasCopies L] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} {ι A : Type}

def Theta.Test.countAt (T : Test (LegField N) ι A) (x : ι → Family L A) (z : Z) : ℝ := (T.config x).count fun a => Legs.germ (T.mark a) z

variable (N) in
def Legs.const : SitedFieldEmbedding (constants L).lin (LegField N) := (legs N).fst.after (constants L).incl fun _ _ X => N.act.constants_le ((constants L).incl_mem X)
end

variable [Datum] {O : Origin}

variable (O) in
abbrev CM.NeutralPattern := Pattern (constants O.L).lin D

abbrev CM.NeutralPattern.val (p : NeutralPattern O) (x : Family O.L D) : O.L.Sub Unit := (p.map (constants O.L).incl).value x

variable [Sheaves O.L] [Places O.L] (C : TrueCover O)

namespace TrueCover

def pairs : Subgroup (C.Z × (Full D)ˣ) := (C.W.artin baseFieldEmbedding₂).rel.comap (.prodMap (.id _) det)

theorem mem_pairs {z h} : (z, h) ∈ C.pairs ↔ (z, det h) ∈ (C.W.artin baseFieldEmbedding₂).rel := .rfl

structure FarPoint where
  g : (Full D)ˣ
  frame : GL (Fin n) Qbar
  z : C.Z
  mem : (z, g⁻¹) ∈ C.pairs

protected abbrev Test := Test (LegField C.N) CM.Label D

variable {C} in
def FarPoint.count (y : C.FarPoint) (T : C.Test) : ℝ := T.countAt (far O.W y.g y.frame) y.z

def distant : Filter C.FarPoint := comap (·.z) (remote C.Z)

def genericCount (T : C.Test) : ℝ := liminf (·.count T) C.distant

def generic : Filter C.FarPoint := C.distant ⊓ ⨅ T, comap (·.count T) (𝓝 (C.genericCount T))

variable {K : Type} [Field K] [NumberField K]

def along (i : K →+* Qbar) : Filter (C.Z × Ideles.Idele K) := comap Prod.fst (remote C.Z) ⊓ 𝓟 {y | (y.1, (y.2 : Ideles.Class K)⁻¹) ∈ (C.W.artin i).rel}

def cmCount (x : CM.Special) (g : (Full D)ˣ) (T : C.Test) : ℝ := liminf (fun y => T.countAt (far O.W (x.idele y.2 * g) x.frame) y.1) (C.along x.emb)

def cmValue (x : CM.Special) (p : NeutralPattern O) (l : CM.Label) : (LegField C.N).Sub Unit :=
  Classical.epsilon (Tends (C.along x.emb) Prod.fst fun y => p.val (far O.W (x.idele y.2) x.frame l))

def genericAt (x : CM.Special) : Filter (Full D)ˣ := ⨅ T, comap (C.cmCount x · T) (𝓝 (C.genericCount T))

variable [C.generic.NeBot]

abbrev FarSpace : Lin := FieldUltrapower (.of C.generic) O.L

def farLegs : Legs C.N C.FarSpace := .ultra C.N _ (·.z) (tendsto_comap.mono_left ((Ultrafilter.of_le _).trans inf_le_left))

def farFamily (l : CM.Label) : Family C.FarSpace D := .ulim _ fun y : C.FarPoint => far O.W y.g y.frame l

def farValue (p : NeutralPattern O) (l : CM.Label) : C.FarSpace.Sub Unit := ulim _ fun y : C.FarPoint => p.val (far O.W y.g y.frame l)

end TrueCover
end SteinbergForms
