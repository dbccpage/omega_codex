import Gln.Reciprocity.RegularWeight.Statements.EndStatements.LocalGlobalCompatibility
open scoped NumberField
open DworkFamily.St
namespace RegularReciprocity.St
def CrystallineFrobeniusUnramifiedOverP : Prop := ForAllRegularAlgebraic fun p _ F _ ι f e => (∀ v : RamanujanSelberg.Pl F, (p : 𝓞 F) ∈ v.asIdeal → ∃ a, RamanujanSelberg.Sat v f.φ a) →
  ∀ ρ : Rep p f.n, IsRep F ρ → IsSemisimpleOver F ρ → AttachedAlmostEverywhere ι f.φ e ρ →
  ∀ (P : Ideal Zb) (v : RamanujanSelberg.Pl F) (a : Multiset ℂ) (j : Qb →+* Ql p) (m : ℕ), Ind j P → v.asIdeal = P.under (𝓞 F) → qN F P = p ^ m →
    RamanujanSelberg.Sat v f.φ a → IsCrystallineRep (localGaloisSubgroup j F P) (pullbackToLocalGalois j ρ) ∧
      ∃ r, PadicHodge.IsWeilDeligneRepOf (localGaloisSubgroup j F P) (pullbackToLocalGalois j ρ) r 0 ∧ ∀ γ ∈ localGaloisSubgroup j F P, PadicHodge.Deg γ 0 m →
        (r γ).charpoly = (heckePoly ((f.n : ℤ) - 1 - e) v a).map ι.symm.toRingHom
end RegularReciprocity.St
