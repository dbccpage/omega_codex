import Gln.GaussianModel.SteinbergForms.Canonical.LimitComparison.LimitSymmetry
import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Translates.Main
import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Cores.Main
import Gln.GaussianModel.SteinbergForms.Canonical.Purity.FlatLines.Main
import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Generation.Main
import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Lech.Kernels

namespace SteinbergForms.Canonical.Approach.Limit
open GaussianFoundations GaussianFoundations.Galois Maass Filter Folding
variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] {C : TrueCover O} [C.Large] {E E' Fn : Lin} [Tensor E] [Complete E] [IsRich E] [Tensor E'] [Complete E']
  [Tensor Fn] [Complete Fn] {𝔰 : Scope C E} {Φ : Type} [Group Φ] [TopologicalSpace Φ] {𝓕 : Functions 𝔾c Φ E' Fn} {𝓜₀ : Model 𝔰} {𝓜 : 𝓕.Framed} {T : Legs.Tower C.N}
  {X : Canonical.Base 𝓜₀ 𝓜 T} {𝒱 : Ultrafilter ℕ} [IsRich E'] [IsRich Fn] [𝓜.S.Generating] [𝓜.S.Smooth] [SteinbergRankThree.Datum] {A : Approach X 𝒱} (L : A.Limit) (s : Φ)

theorem values : Values (L.target s) (Flats.leg L s).s := (Flats.deep L s).values (L.twinned s).packs

theorem hasCores : HasCores (L.target s) := by
  obtain ⟨𝒦⟩ : Nonempty (Kernels (L.target s) (Flats.leg L s).s) := (L.coverings s).maps.nonempty_kernels L.fibre (L.div_eq s)
  exact (Flats.cores L s).hasCores 𝒦 (Flats.deep L s).far

theorem broad : Broad (L.target s) (Flats.leg L s).s := Folding.broad (L.twinned s).packs (L.values s) (Flats.deep L s)
  ((L.hasCores s).arrays (L.steady s) ((A.big.comp L.tendsto).const_mul_atTop L.c_pos) _) (powers _ _)

end SteinbergForms.Canonical.Approach.Limit
