import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Base.Defs

noncomputable section
namespace FormsAsCovers.Summit.Cover
open GaussianFoundations Grand FormsAsCovers.Graph FormsAsCovers.Period FormsAsCovers.Cover FormsAsCovers.Cover.GraphMeasures FormsAsCovers.Close Filter Topology NumberField Real
open Grand.Limit (Divisors units)
open GaussianFoundations.Ideles (Place pnorm DegOne)

variable {Y : GaussianFoundations.Flow} {P : Type} [Divisors P] {n : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))]

def fewer {ι : Type} {B : Boxes (Fld n) Y ι} {s t : Set ι} {𝒯} (D : Period.Base (B.only s) (total P) 𝒯) (le : t ⊆ s) : Period.Base (B.only t) (total P) 𝒯 :=
  { D with
    fibre J := D.fibre (Set.inclusion le J)
    fibre_nonneg _ := D.fibre_nonneg _
    fibre_class _ := D.fibre_class _
    fibre_le J := D.fibre_le (Set.inclusion le J)
    flat_fibre 𝔭 _ := D.flat_fibre 𝔭 _
    leBandFunction J := D.leBandFunction (Set.inclusion le J)
    divides {J} := D.divides (J := Set.inclusion le J) }

variable {L L' : Lin} [World L] [Arith L] [World L'] [GaussianFoundations.Sheaves L'] [GaussianFoundations.Places L'] {Z : GaussianFoundations.Flow} {N : Integers.Cover (thetaCode L) Z}
  {R : Integers.Realisation N L'} {Γ : LanglandsGroupTheory.Labels N (Fld n)} {S S' : Finset (Place (Fld n))} {Fr : DegOne (Fld n) → flow Γ} {c : P → Chain n}

def Bands.outside (X : Bands R Γ S Fr c) (sub : S ⊆ S') : Bands R Γ S' Fr c :=
  have le : {J ∈ X.legs | J.prime ∉ S'} ⊆ X.legs := Set.sep_subset ..
  { X with
    legs := {J ∈ X.legs | J.prime ∉ S'}
    countable := ⟨X.countable.1.mono le, X.countable.2⟩
    good _ := And.right
    enough J s out k := (X.enough J s (mt (@sub _) out) k).imp fun _ h => ⟨⟨h.1, fun m => out (Set.mem_of_eq_of_mem (s := (S' : Set _)) h.2.1.symm m)⟩, h.2⟩
    base := fewer X.base le
    orders := { X.orders with }
    flat J := X.flat (Set.inclusion le J)
    obeys := ⟨X.obeys.lifts, (X.obeys.fibre_le <| Set.inclusion le ·), (X.obeys.divides <| Set.inclusion le ·), (X.obeys.apart <| Set.inclusion le ·)⟩ }

end FormsAsCovers.Summit.Cover
