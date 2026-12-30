import Gln.GaussianModel.RankTwo.SecondReduction.Series.ValuedEmbeddings.Defs
import Gln.GaussianModel.RankTwo.SecondReduction.Series.ValuedEmbeddings.ExtensionToFibres

noncomputable section
namespace RankTwoForms.Integers.Series
open GaussianFoundations GaussianFoundations.Galois Maass Points Filter

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings] {W : AllFields τ L}
  (Φ : HugePrime Q W) {ι : Type} [Finite ι]

abbrev value (F : Far W) (A : RayPrime → L.Sub ι) : F.K.Sub ι := F.limit.lim fun i => A (F.p i)

abbrev fibre (F : Far W) (A : RayPrime → L.Sub ι) : F.K.Res.Sub ι := ValuedField.red (value F A)

structure Scene where
  F : Far W
  [countable : Countable F.I]
  [principal : F.Principal]
  unit : F.HasUnit Q Φ.unit
  σ : Φ.Copy F

attribute [instance] Scene.countable Scene.principal

inductive Wish
  | places (s : Set (PrimePlace L)) : (∀ᶠ i in Φ.𝒰, (Φ.p i, Φ.v i) ∈ s) → Wish
  | name (ι : Type) (_ : Finite ι) (A : RayPrime → L.Sub ι) (S : Set Site) : S.Finite → (∀ p, On S (A p)) → Wish
  | part (B : SubField Φ.Star) : IsPart B → Wish

variable {Φ} in
def Wish.scenes : Wish Φ → Set (Scene Φ)
  | places s _ => {x | ∀ᶠ i in x.F.𝒰, (x.F.p i, x.F.v i) ∈ s}
  | name _ _ A _ _ _ => {x | x.σ.IsLimitRepresentation A}
  | part B _ => {x | B ≤ x.σ.field}

def scenes : Filter (Scene Φ) := countableGenerate (Set.range Wish.scenes)

instance : CountableInterFilter (scenes Φ) := inferInstanceAs (CountableInterFilter (countableGenerate _))

variable {Φ} {S : Set Site}

theorem Wish.mem (w : Wish Φ) : w.scenes ∈ Series.scenes Φ := CountableGenerateSets.basic ⟨w, rfl⟩

theorem eventually_places {s : Set (PrimePlace L)} (h : ∀ᶠ i in Φ.𝒰, (Φ.p i, Φ.v i) ∈ s) : ∀ᶠ x in scenes Φ, ∀ᶠ i in x.F.𝒰, (x.F.p i, x.F.v i) ∈ s :=
  (Wish.places s h).mem

theorem eventually_names_of_finite_support {A : RayPrime → L.Sub ι} (f : S.Finite) (o : ∀ p, On S (A p)) : ∀ᶠ x in scenes Φ, x.σ.IsLimitRepresentation A := (Wish.name ι _ A S f o).mem

theorem eventually_part {B : SubField Φ.Star} (h : IsPart B) : ∀ᶠ x in scenes Φ, B ≤ x.σ.field := (Wish.part B h).mem

theorem eventually_field {X : Φ.Star.Sub ι} (h : finitary X) : ∀ᶠ x in scenes Φ, x.σ.field X :=
  (eventually_part (.single h)).mono fun _ l => l (SubField.single_self X)

end RankTwoForms.Integers.Series
