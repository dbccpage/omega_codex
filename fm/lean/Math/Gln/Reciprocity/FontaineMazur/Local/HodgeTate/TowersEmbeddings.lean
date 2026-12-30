import Gln.Reciprocity.FontaineMazur.Local.HodgeTate.FrobeniusDivisibility
import Gln.Reciprocity.FontaineMazur.Local.Infinity.Irreducible.Main
import Gln.Reciprocity.FontaineMazur.Local.Infinity.NoPoles.Effective

open MeasureTheory FontaineMazurTheory.Local.Infinity

namespace FontaineMazurTheory.Local.Hodge

variable {K₀ : Type} [Group K₀] [TowerGroup K₀] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {Λ : DepthSpace}
  {G : Ground Λ} {ℓ : ℕ} [Fact ℓ.Prime]

structure Charted (T₀ : Tower K₀ Ω G) (σ : PadicAlgCl ℓ →+* ℂ) (H₀ : Subgroup Gal(Ω/ℚ)) (Ψ : Gal(Ω/ℚ) → PadicAlgCl ℓ) where
  K : Type
  [group : Group K]
  [towerGroup : TowerGroup K]
  T : Tower K Ω G
  same : NoPoles.SamePlaces T₀.toSites T.toSites
  places_eq : T.places = T₀.places
  emb_eq : T.emb = T₀.emb
  carries : T.CarriesInfinity
  conductor : T.LogConductor
  ψ : K → ℂ
  line : IsLine T σ H₀ 1 Ψ ψ

attribute [instance] Charted.group Charted.towerGroup

end FontaineMazurTheory.Local.Hodge
