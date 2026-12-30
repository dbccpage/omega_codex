import Gln.GaussianModel.SteinbergRankThree.Shimura.DecompositionGroups.CharacterEulerFactors
import Gln.GaussianModel.SteinbergRankThree.Shimura.DecompositionGroups.InducedFunctions
import Gln.GaussianModel.MaassForms.Reduction.Primes.LargePrimes
import Gln.GaussianModel.MaassForms.TwoLegs.Covers.LargeCovers
import Gln.GaussianModel.MaassForms.Congruence.Isogenies.Covers.Defs

noncomputable section
namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Motives Filter Decomposition
open Maass.Legs (CoverPoint Restricts)
open Maass.Reduction.Primes (IsOver)
open Maass.Congruence (SameCover)

variable {F : Type} [Field F] [NumberField F] {L L' : Lin} [World L] [World L'] {Θ : Integers.Theta L} {Θ' : Integers.Theta L'} {Z Z' : Flow}
  {N : Cover Θ Z} {W : Weil Z} {f : Z' →ₜ* Z}

def Artin.IsEuler (A : Artin Z F) (N : Cover Θ Z) : Prop := ∀ χ : Ideles.Class F →ₜ* Circle, ∀ᶠ p : Nat.Primes in cofinite,
  ∀ ⦃Ω : Lin⦄ [Tensor Ω] (x : CoverPoint N Ω), IsOver x p → ∀ j > 0, ∀ z ∈ x.periods, Z.pos z = (j : ℕ) * Real.log p →
    Real.log p * ind A (χ ·) z = ∑ x ∈ HeckeCharacters₂.powers F (p ^ j), Real.log (Ideles.pnorm x.1) * Decomposition.euler χ x.1 ^ (x.2 : ℕ)

def Weil.IsEuler (W : Weil Z) (N : Cover Θ Z) : Prop := ∀ (F : Type) [Field F] [NumberField F] (i : F →+* Qbar), (W.artin i).IsEuler N

theorem Artin.IsEuler.embed {A : Artin Z F} (h : A.IsEuler N) (φ : Galois.PartialFieldEmb N.field L') {N' : Cover Θ' Z'} (onto pos) (theta : ∀ t, Θ'.A t = φ (Θ.A t))
    (const : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, Neutral X → Neutral (φ X))
    (k : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, N.field X → N'.field (φ X) ∧ ∀ z, N'.act z (φ X) = φ (N.act (f z) X)) :
    (A.comap f onto pos).IsEuler N' := fun χ => (h χ).mono fun p h Ω _ x ⟨⟨s, t, ne⟩, u, m, l⟩ j q z per e => by
  let y : CoverPoint N Ω := x.comp (.ofPEmb φ.toPartialRankEmbedding N.act.constants_le φ.map_perm) const fun _ _ _ a => (k a).1
  have down {z} (m : z ∈ x.periods) : f z ∈ y.periods := fun ι _ X a => (congrArg (x ·) ((k a).2 z)).symm.trans (m ι _ (k a).1)
  rw [ind_comap]
  exact h y ⟨⟨s, t, by rwa [theta, theta] at ne⟩, _, down m, (pos u).trans l⟩ j q _ (down per) ((pos z).trans e)

namespace Weil.IsEuler
variable (h : W.IsEuler N)
include h

theorem embed (φ : Galois.PartialFieldEmb N.field L') {N' : Cover Θ' Z'} (onto pos) (theta : ∀ t, Θ'.A t = φ (Θ.A t))
    (const : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, Neutral X → Neutral (φ X))
    (k : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, N.field X → N'.field (φ X) ∧ ∀ z, N'.act z (φ X) = φ (N.act (f z) X)) :
    (W.comap f onto pos).IsEuler N' := fun F _ _ i => (h F i).embed φ onto pos theta const k

theorem extend (φ : Ext L L') {N' : Cover Θ' Z'} (onto pos) (theta : ∀ t, Θ'.A t = φ (Θ.A t))
    (k : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, N.field X → N'.field (φ X) ∧ ∀ z, N'.act z (φ X) = φ (N.act (f z) X)) :
    (W.comap f onto pos).IsEuler N' := h.embed (φ.toFieldEmbedding.toPartialFieldEmb _) onto pos theta (fun _ _ _ => φ.neutral_iff.2) k

theorem same {φ : Ext L L'} {N' : Cover Θ' Z} (s : SameCover φ N N') : W.IsEuler N' :=
  h.extend (f := .id Z) φ Function.surjective_id (fun _ => rfl) s.theta fun _ _ _ m => ⟨s.mem m, (s.act · m)⟩

theorem comap {N' : Cover Θ Z'} (r : Restricts N' N f) : (W.comap f r.surjective r.pos_eq).IsEuler N' :=
  h.extend (.id L) _ _ (fun _ => rfl) fun _ _ _ m => ⟨r.le m, fun z => (r.act_eq z m).symm⟩

end Weil.IsEuler
end SteinbergRankThree
