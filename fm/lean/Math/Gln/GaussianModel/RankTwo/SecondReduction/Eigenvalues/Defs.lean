import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Defs
import Gln.GaussianModel.MaassForms.RichFields.SubspaceComparison
import Gln.GaussianModel.Foundations.Galois.Defs

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology ValuedField
open scoped ENNReal NNReal

structure OpHom (L L' : Lin) where
  Rel {ι κ : Type} [Finite ι] [Finite κ] : L.Map ι κ → L'.Map ι κ → Prop
  unique {ι κ : Type} [Finite ι] [Finite κ] {a : L.Map ι κ} {b c} : Rel a b → Rel a c → b = c
  ofMat {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) : Rel (.ofMat f) (.ofMat f)
  comp {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {b : L.Map κ μ} {a : L.Map ι κ} {b' a'} : Rel b b' → Rel a a' → Rel (b.comp a) (b'.comp a')
  pair {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {a : L.Map ι κ} {b : L.Map ι μ} {a' b'} : Rel a a' → Rel b b' → Rel (a.pair b) (a'.pair b')

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ : Type} [Finite ι] [Finite κ]

def ValuedField.poleLen (X : K.Sub (ι ⊕ κ)) : ℝ≥0∞ := ⨆ θ > 0, .ofReal (θ * (Nat.card ι - test θ .fst X))

variable (K) in
structure ValuedExt where
  Ω : Lin
  [tensor : Tensor Ω]
  [valued : ValuedField Ω]
  emb : SitedFieldEmbedding K Ω
  test_eq {ι κ : Type} [Finite ι] [Finite κ] {θ : ℝ} (f : Mat ι κ) (X : K.Sub ι) : 0 < θ → test θ f (emb X) = test θ f X
  scalar (t : ℝ) : emb (scalarGraph t) = scalarGraph t

attribute [instance] ValuedExt.tensor ValuedExt.valued

variable (K) in
structure Eigenspace (R : Set Site) extends ValuedExt K where
  hom : OpHom K Ω
  map_perm {ι κ : Type} [Finite ι] [Finite κ] {a : K.Map ι κ} {a'} {g : Equiv.Perm Site} : (∀ s ∈ R, g s = s) → hom.Rel a a' →
    hom.Rel ((perm g).onMap a) ((perm g).onMap a')
  off {ι κ : Type} [Finite ι] [Finite κ] {a : K.Map ι κ} : On Rᶜ a.graph → poleLen a.graph ≠ ∞ → hom.Rel a (emb.onMap a)
  integral {ι κ : Type} [Finite ι] [Finite κ] {a : K.Map ι κ} {a'} : hom.Rel a a' → poleLen a.graph = 0 → poleLen a'.graph = 0

variable (K) in
structure Eigenvalue (R : Set Site) extends Eigenspace K R where
  «on» {ι κ : Type} [Finite ι] [Finite κ] {a : K.Map ι κ} {a'} {S} : hom.Rel a a' → On (R ∪ S) a.graph → On S a'.graph

class Eigenvalues : Prop where
  out {K : Lin} [Tensor K] [ValuedField K] {R : Set Site} {J : Type} [Countable J] {ι κ : J → Type} [∀ j, Finite (ι j)] [∀ j, Finite (κ j)]
    (a : ∀ j, K.Map (ι j) (κ j)) (c d : J → ℝ≥0) {ε : ℝ≥0∞} : R.Countable → R.Infinite → ε ≠ 0 → (∀ j, poleLen (a j).graph ≠ ∞) →
    (∀ i j, ∀ᶠ g in freshPerms R, Nat.card (ι i) * Nat.card (ι j) ≤ rk ((a i).graph.tens (perm g (a j).graph))) →
      ∃ (x : Eigenvalue K R) (b : ∀ j, x.Ω.Map (ι j) (κ j)), (∀ j, x.hom.Rel (a j) (b j)) ∧
        ∑' j, (c j * poleLen (b j).graph + d j * .ofReal (rk (b j).range)) ≤ ∑' j, (c j * poleLen (a j).graph + d j * .ofReal (rk (a j).range)) + ε

class GaloisValuations : Prop where
  extend {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {F N : SubField Ω} (σ : PartialFieldEmb F K) : IsGaloisExt F N → F.Rich →
    ∃ (V : ValuedExt K) (τ : PartialFieldEmb N V.Ω), ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, F X → τ X = V.emb (σ X)
  loss {Ω : Lin} [Tensor Ω] [Complete Ω] {F N : SubField Ω} {ι κ : Type} [Finite ι] [Finite κ] {X : Ω.Sub ι} (f : Mat ι κ) {ε : ℝ} :
    IsGaloisExt F N → F.Rich → N X → 0 < ε → ∃ (ι' κ' : Type) (_ : Finite ι') (_ : Finite κ') (Y : Ω.Sub ι') (f' : Mat ι' κ') (C : ℝ), F Y ∧ 0 ≤ C ∧
      ∀ {K : Lin} [Tensor K] [ValuedField K] (τ : PartialFieldEmb N K), ∀ θ > 0, rk (X.map f) - test θ f (τ X) ≤ ε + C * (rk (Y.map f') - test θ f' (τ Y))

end RankTwoForms
