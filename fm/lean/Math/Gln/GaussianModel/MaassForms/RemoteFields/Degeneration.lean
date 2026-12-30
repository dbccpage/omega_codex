import Gln.GaussianModel.MaassForms.RemoteFields.Defs
import Gln.GaussianModel.MaassForms.RichFields.PointCalculus
import Gln.GaussianModel.Foundations.Statement.Nullstellensatz.MeanField
import Gln.GaussianModel.Foundations.Flag.Integrals

noncomputable section
namespace Maass.Remote
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Nullstellensatz Filter Topology Finset
variable {k K L Ω : Lin} [Tensor k] [Tensor K] [Tensor L] [Tensor Ω] (P : Spins)

def prodOn (Y : L.Sub Unit) (A : Finset ℕ) : L.Sub Unit := A.inf fun n => P.copy n Y

structure Products (s : ℝ) (u : Finset ℕ → RankOneConstantFlag K) : Prop where
  «on» (A : Finset ℕ) (t) : On (P.sites A) (u A t)
  scoresIn (A) : (u A).LawSupportedIn (Set.Icc 0 1)
  mean (A) : (u A).mean = s ^ #A
  antitone : Antitone u
  symm (π : Equiv.Perm ℕ) (A t) : perm (P.move π) (u A t) = u (A.image π) t

structure FlatPair (e : SitedFieldEmbedding K L) where
  F : Extension K
  M : Extension L
  τ : SitedFieldEmbedding F.Ω M.Ω
  flat : FlatExt F.j
  comm : τ.comp F.j = M.j.comp e

structure IsStack (s : ℝ) (ρ : RankOneConstantFlag K) : Prop where
  «on» (t) : On (P.sites {0}) (ρ t)
  scoresIn : ρ.LawSupportedIn (Set.Icc 0 1)
  mean : ρ.mean = s

def FlatPair.test {e : SitedFieldEmbedding K L} (A : FlatPair e) (P : Spins) (ρ : RankOneConstantFlag A.F.Ω) (d : ℕ) (Z : L.Sub Unit) : ℝ :=
  (P.statePower (img A.τ.toEmb ρ) d).meanOn (A.M.j Z)

def NearlyFlat (e : SitedFieldEmbedding K L) (j : SitedFieldEmbedding L Ω) (P : Spins) (Y : Ω.Sub Unit) : Prop :=
  ∀ (d : ℕ) (α : Type) [Finite α] (Z : α → L.Sub Unit), (∀ a, On (P.sites (Set.Ici d))ᶜ (Z a)) → ∀ ε > 0,
    ∃ (A : FlatPair e) (ρ : _), IsStack P (rk Y) ρ ∧ ∀ a, rk (P.power Y d ⊓ j (Z a)) - ε ≤ A.test P ρ d (Z a)

structure FlatDegeneration [Complete K] [Complete L] (e : SitedFieldEmbedding K L) (j : SitedFieldEmbedding L Ω) (c : SitedFieldEmbedding k Ω) (R : Set Site) extends FlatPair e where
  sameF : HasNoNewConstants F.j
  sameM : HasNoNewConstants M.j
  δ : PSpec (On Rᶜ : Class k) F.Ω
  map_perm {ι : Type} [Finite ι] {Y : k.Sub ι} {g : Equiv.Perm Site} : On Rᶜ Y → (∀ s ∈ R, g s = s) → δ (perm g Y) = perm g (δ Y)
  le {ι : Type} [Finite ι] {Y : k.Sub ι} {Z : L.Sub ι} : On Rᶜ Y → On Rᶜ Z → rk (c Y ⊓ j Z) ≤ rk (τ (δ Y) ⊓ M.j Z)

theorem FlatDegeneration.on [Complete K] [Complete L] {e : SitedFieldEmbedding K L} {j : SitedFieldEmbedding L Ω} {c : SitedFieldEmbedding k Ω} {R S : Set Site} (D : FlatDegeneration e j c R)
    (r : R.Countable) {ι : Type} [Finite ι] {Y : k.Sub ι} (y : On Rᶜ Y) : On S Y → On (S ∪ R) (D.δ Y) := fun ⟨T, l, n, h⟩ =>
  ⟨T ∪ R, by gcongr, n.union r, fun g f => by rw [← D.map_perm y fun s m => f s (.inr m), h g fun s m => f s (.inl m)]⟩

class Averaging : Prop where
  out {L : Lin} [World L] [Sheaves L] [Places L] [Large L] (Θ : Theta L) (A : Set (PrimePlace L)) (t : ℕ → ℕ) {c : ENNReal} (P : Spins)
    (Y : ℕ → L.Sub Unit) {s : ℝ} : StrictMono t → 0 < c → (∀ n, c ≤ window Θ.primes 1 (t n) A) → (∀ n, Bdl (Y n) ∧ On (P.sites {0}) (Y n)) →
    Tendsto (fun n => ht (Y n)) atTop (𝓝 0) → Tendsto (fun n => rk (Y n)) atTop (𝓝 s) → 0 < s →
      ∃ π > 0, ∀ (Z : L.Sub Unit) (ℬ : Finset (Finset ℕ)), ∀ h > 0,
        (∀ B ∈ ℬ, ∀ᶠ n in atTop, ∀ x ∈ A, win x = t n → s ^ #B / 2 ≤ meetAt x.2 (h * depth Θ.primes x) (prodOn P (Y n) B) Z) →
          ∃ u, Products P s u ∧ (∀ B a, Θ.field (u B a)) ∧ ∀ B ∈ ℬ, π * s ^ #B ≤ (u B).meanOn Z

class DeFinetti : Prop where
  out {K L : Lin} [Tensor K] [Complete K] [Tensor L] [Complete L] (e : SitedFieldEmbedding K L) (P : Spins) {s θ θ' : ℝ} {r : ℕ} (Z : L.Sub Unit) :
    Rich K → Rich L → 0 < s → On (P.sites (Set.Ici r))ᶜ Z → θ' < θ →
    (∀ m, ∃ u : Finset ℕ → RankOneConstantFlag K, Products P s u ∧ ∀ B ⊆ range m, range r ⊆ B → θ * s ^ #B ≤ (img e.toEmb (u B)).meanOn Z) →
      ∃ (A : FlatPair e) (ρ : _), IsStack P s ρ ∧ θ' * s ^ r ≤ A.test P ρ r Z

class GoodPlaces : Prop where
  out {L Ω : Lin} [World L] [Sheaves L] [Places L] [Large L] [Tensor Ω] [Complete Ω] {Θ : Theta L} {I : Type} {𝒱 : Ultrafilter I}
    {x : I → PrimePlace L} {red : Point (FieldUltrapower 𝒱 L) Ω} {E : SubField L} (j : SitedFieldEmbedding L Ω) (P : Spins) {Y : (FieldUltrapower 𝒱 L).Sub Unit} :
    IsRemote Θ x red → Θ.field ≤ E → (∀ Z : L.Sub Unit, j Z = red (udiag 𝒱 L Z)) → low 𝒱 x Y → On (P.sites {0}) Y →
      NearlyFlat E.incl j P (red Y)

class DegenerationLimit : Prop where
  out {k K L Ω : Lin} [Tensor k] [Complete k] [Tensor K] [Complete K] [Tensor L] [Complete L] [Tensor Ω] [Complete Ω]
    (e : SitedFieldEmbedding K L) (j : SitedFieldEmbedding L Ω) (c : SitedFieldEmbedding k Ω) (b : SitedFieldEmbedding K k) {R : Set Site} : R.Countable → R.Infinite →
    Rich K → HasNoNewConstants e → HasNoNewConstants b → c.comp b = j.comp e →
    (∀ (P : Spins) (Y), On (P.sites {0}) Y → NearlyFlat e j P (c Y)) → Nonempty (FlatDegeneration e j c R)

end Maass.Remote
