import Gln.GaussianModel.RankTwo.SecondReduction.Eigenvalues.Defs
import Gln.GaussianModel.RankTwo.Planes.Defs
import Gln.GaussianModel.RankTwo.BaseField.Windows
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Defs
import Gln.GaussianModel.MaassForms.RichFields.Specialisation
import Gln.GaussianModel.Foundations.LargeExtensions.Defs
import Gln.GaussianModel.Foundations.Statement.Codes

noncomputable section
namespace RankTwoForms.Integers
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Lin.Sub Filter Topology MeasureTheory ValuedField Planes

variable {τ : Scale} {L Ω : Lin} [World L] [Tensor Ω] {ι κ : Type} [Finite ι] [Finite κ]

variable (L) in
structure Layer where
  (M N : L.Sub Unit)
  bundle_M : Bdl M
  isBundle_layer : Bdl N
  lt : N < M

namespace Layer
variable (Λ : Layer L)

def size : ℝ := rk Λ.M - rk Λ.N

def cut (X : L.Sub ι) : L.Sub ι := X ⊓ Λ.M.pow ι ⊔ Λ.N.pow ι

def rank (X : L.Sub ι) : ℝ := (rk (Λ.cut X) - rk (Λ.N.pow ι)) / Λ.size

def height (X : L.Sub ι) : ℝ := (ht (Λ.cut X) - ht (Λ.N.pow ι)) / Λ.size

def test [Sheaves L] [Places L] (V : L.Div) (v : L.Place) (θ : ℝ) (f : Mat ι κ) (X : L.Sub ι) : ℝ :=
  (testAt V v θ (f.comp .fst + .snd) ((Λ.cut X).prod (Λ.N.pow κ)) - rk (Λ.N.pow κ)) / Λ.size

end Layer

variable (L) in
structure Layers where
  I : Type
  [countable_I : Countable I]
  l : Filter I
  [neBot : l.NeBot]
  sites : Set Site
  countable : sites.Countable
  layer : I → Layer L
  on_M (i) : On sites (layer i).M
  on_N (i) : On sites (layer i).N
  slopes : ∃ C, ∀ᶠ i in l, SlopesGe 0 (layer i).N (layer i).M (-C) ∧ -C ≤ (layer i).height (⊤ : L.Sub Unit)

attribute [instance] Layers.countable_I Layers.neBot

variable (L Ω) in
structure LayerReading extends Layers L where
  Rel {ι : Type} [Finite ι] (Y : Ω.Sub ι) (Z : I → L.Sub ι) : Prop
  cut_eq {ι : Type} [Finite ι] {Y : Ω.Sub ι} {Z} : Rel Y Z → ∀ i, (layer i).cut (Z i) = Z i
  tendsto_rank {ι : Type} [Finite ι] {Y : Ω.Sub ι} {Z} : Rel Y Z → Tendsto (fun i => (layer i).rank (Z i)) l (𝓝 (rk Y))
  top {ι : Type} [Finite ι] : Rel (⊤ : Ω.Sub ι) fun i => (layer i).cut ⊤
  inf {ι : Type} [Finite ι] {Y Y' : Ω.Sub ι} {Z Z'} : Rel Y Z → Rel Y' Z' → Rel (Y ⊓ Y') fun i => Z i ⊓ Z' i
  map {ι κ : Type} [Finite ι] [Finite κ] {Y : Ω.Sub ι} {Z} (f : Mat ι κ) : Rel Y Z → Rel (Y.map f) fun i => (layer i).cut ((Z i).map f)
  comap {ι κ : Type} [Finite ι] [Finite κ] {Y : Ω.Sub κ} {Z} (f : Mat ι κ) : Rel Y Z → Rel (Y.comap f) fun i => (layer i).cut ((Z i).comap f)
  perm {ι : Type} [Finite ι] {Y : Ω.Sub ι} {Z} {g : Equiv.Perm Site} : (∀ s ∈ sites, g s = s) → Rel Y Z → Rel (perm g Y) fun i => perm g (Z i)

namespace LayerReading
variable (ρ : LayerReading L Ω)

def Bounded (Y : Ω.Sub ι) : Prop := On ρ.sitesᶜ Y ∧ ∃ Z C, ρ.Rel Y Z ∧ ∀ᶠ i in ρ.l, Bdl (Z i) ∧ (ρ.layer i).height (Z i) ≤ C

def ActsAsBaseSubspace (Y : Ω.Sub ι) (X : L.Sub ι) : Prop := On ρ.sitesᶜ X ∧ ρ.Rel Y fun i => (ρ.layer i).cut X

def Integral [Sheaves L] [Places L] (W : AllFields τ L) (P : Set (PrimePlace L)) (G : Ω.Sub (ι ⊕ κ)) : Prop :=
  On ρ.sitesᶜ G ∧ rk G = Nat.card ι ∧ ∃ Z, ρ.Rel G Z ∧ ∃ l, ρ.l ≤ l ∧ l.IsCountablyGenerated ∧ ∀ᵐ v, ∀ p, (p, v) ∈ P → ∀ θ > 0,
    Tendsto (fun i => (ρ.layer i).test (power W p 1) v θ .fst (Z i)) l (𝓝 (Nat.card ι))

end LayerReading

variable {J : Type} {s t : J → Type} [∀ j, Finite (s j)] [∀ j, Finite (t j)]

structure IntegralPoint (F : SubField Ω) (G : ∀ j, Ω.Sub (s j ⊕ t j)) (A : Set J) where
  K : Lin
  [tensor : Tensor K]
  [valued : ValuedField K]
  emb : PartialFieldEmb F K
  graph (j : A) : K.Sub (s j ⊕ t j)
  integral (j) : poleLen (graph j) = 0
  specialises : Specialises emb (fun j : A => G j) graph

attribute [instance] IntegralPoint.tensor IntegralPoint.valued

structure Valuations [Sheaves L] [Places L] (W : AllFields τ L) (F : SubField Ω) (G : ∀ j, Ω.Sub (s j ⊕ t j)) (P : J → Set (PrimePlace L)) where
  good : Set (PrimePlace L)
  ae_good (p) : ∀ᵐ v ∂placesOver W.primes p, (p, v) ∈ good
  point (x) : x ∈ good → IntegralPoint F G {j | x ∈ P j}
  liouville {ι κ : Type} [Finite ι] [Finite κ] {Y : Ω.Sub ι} (f : Mat ι κ) {θ ε : ℝ} : F Y → 0 < θ → 0 < ε →
    Tendsto (fun p => placesOver W.primes p {v | ∃ h, test θ f ((point (p, v) h).emb Y) + ε < rk (Y.map f)}) cofinite (𝓝 0)

end RankTwoForms.Integers
