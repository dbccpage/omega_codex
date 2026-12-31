import Gln.GaussianModel.SteinbergForms.Canonical.LimitComparison.CommonFunctions
import Gln.GaussianModel.SteinbergForms.Canonical.Descent.Main
import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Main
import Gln.GaussianModel.SteinbergForms.Canonical.Purity.RationalGenerators.Forms.Main

noncomputable section
namespace SteinbergForms.Canonical.TransportedApproach.Ground
open GaussianFoundations GaussianFoundations.Galois Maass
variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] {C : TrueCover O} [C.Large] {E E' Fn : Lin} [Tensor E] [Complete E] [IsRich E] [Tensor E'] [Complete E']
  [Tensor Fn] [Complete Fn] {𝔰 : Scope C E} {Φ : Type} [Group Φ] [TopologicalSpace Φ] {𝓕 : Functions 𝔾c Φ E' Fn} {𝓜₀ : Model 𝔰} {𝓜 : 𝓕.Framed} {T : Legs.Tower C.N}
  {X : Base 𝓜₀ 𝓜 T} {𝒱 : Ultrafilter ℕ} [IsRich E'] [IsRich Fn] [𝓜.S.Generating] {R : Bool → TransportedApproach X 𝒱} {L : ∀ p, (R p).Limit} (G : Ground L) (h : Linked R)

theorem pure : (Twigs.of (G.carries h)).Pure := have := X.smooth
  Twigs.of_pure _ (Folding.Flats.flats G h) (fun p => letI := (R p).datum; Approach.Limit.broad (L p) (R p).s)
    fun p _ _ _ m => letI := (R p).datum; FunctionFieldWithConstants.Mem.tells (m.2 p) FunctionFieldWithConstants.Mem.isFun

theorem spans : (G.common h).rational.Spans :=
  Twigs.spans (Twigs.of_slow _ (G.pure h) fun p _ _ _ m => letI := (R p).datum; FunctionFieldWithConstants.Mem.tells (m.2 p) FunctionFieldWithConstants.Mem.isFun) (G.pure h)

end SteinbergForms.Canonical.TransportedApproach.Ground
