import Gln.Reciprocity.FontaineMazur.Local.Infinity.NoPoles.Defs
import Gln.Reciprocity.FontaineMazur.Local.Infinity.Poles.Defs
import Gln.Reciprocity.FontaineMazur.Local.Towers.Measures

noncomputable section

open NumberField MeasureTheory FontaineMazurTheory.Boxes FontaineMazurTheory.Local.Lattice
open scoped Matrix

namespace FontaineMazurTheory.Local.Infinity.NoPoles

variable {K K' : Type} [Group K] [TowerGroup K] [Group K'] [TowerGroup K'] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω]
  {Λ : DepthSpace} {G : Ground Λ} {T : Tower K Ω G} {B : Base} {ι : Type} [Fintype ι] [DecidableEq ι]

structure SamePlaces (T : Sites K Λ) (T' : Sites K' Λ) where
  equiv : T.Place ≃ᵐ T'.Place
  measurePreserving : MeasurePreserving equiv
  chart_eq : ∀ f, T'.chart f = T.chart (f ∘ equiv)
  prime_eq : ∀ v, T'.prime (equiv v) = T.prime v

theorem nonempty_samePlaces {P : PrimeDepths Λ} {L : Lifting P} {T : Sites K Λ} {T' : Sites K' Λ}
    (h : ∃ (s : _) (hs : Measurable s) (M : _), T = L.sites hs M) (h' : ∃ (s : _) (hs : Measurable s) (M : _), T' = L.sites hs M) :
    Nonempty (SamePlaces T T') := by
  obtain ⟨_, _, _, rfl⟩ := h
  obtain ⟨_, _, _, rfl⟩ := h'
  exact ⟨.refl _, .id _, fun _ => rfl, fun _ => rfl⟩

structure Effective (V : Rep T B ι) (bad : Finset ℕ) (σ : InfinitePlace B.E) where
  Sheets : Type
  [group : Group Sheets]
  [towerGroup : TowerGroup Sheets]
  tower : Tower Sheets Ω G
  same : SamePlaces T.toSites tower.toSites
  places_eq : tower.places = T.places
  emb_eq : tower.emb = T.emb
  carries : tower.CarriesInfinity
  Index : Type
  [fintype : Fintype Index]
  twist : Index → Rep tower B ι
  sub_eq : ∀ j, (twist j).sub = V.sub
  weightZero : ∀ j, IsWeightZero (twist j) σ bad
  factor : ∃ C : ℕ, ∀ v, (tower.prime v).Prime → tower.prime v ∉ bad → tower.gal (tower.sheet v) ∈ V.sub →
    ∃ U : Matrix ι ι ℂ, ∀ j, ∃ c : 𝓞 B.E, ‖B.emb c‖ ≤ tower.prime v ^ C ∧ B.emb c σ • (twist j).real (tower.sheet v) = U ∧
      algebraMap _ B.Adic c • (twist j).adic (tower.gal (tower.sheet v)) = V.adic (tower.gal (tower.sheet v))

attribute [instance] Effective.group Effective.towerGroup Effective.fintype

def Effective.Spans {V : Rep T B ι} {bad σ} (F : Effective V bad σ) (v : F.tower.Place) : Prop :=
  Submodule.span ℂ {l : ι → ℂ | ∃ j, ∀ φ ∈ localSet (F.tower.kernel v), F.tower.gal φ.sheet = 1 → l ᵥ* (F.twist j).real φ.sheet = l} = ⊤

end FontaineMazurTheory.Local.Infinity.NoPoles
