import Gln.GaussianModel.Ramanujan.FormalSchemes.Defs

noncomputable section
namespace RamanujanBound.Tube
open MvPolynomial

variable (k : Type) [Field k] (e d : ℕ)

abbrev Leaves.Ring : Type := MvPolynomial (Fin e ⊕ Fin d) k

structure Leaves where
  I : Ideal (Leaves.Ring k e d)
  Rel {S : Type} [CommRing S] [Algebra k S] [Algebra.FiniteType k S] (a b : Leaves.Ring k e d →ₐ[k] S) : Prop
  rel_self {S : Type} [CommRing S] [Algebra k S] [Algebra.FiniteType k S] {a : _ →ₐ[k] S} : Rel a a ↔ ∀ f ∈ I, IsNilpotent (a f)
  symm {S : Type} [CommRing S] [Algebra k S] [Algebra.FiniteType k S] {a b : _ →ₐ[k] S} : Rel a b → Rel b a
  trans {S : Type} [CommRing S] [Algebra k S] [Algebra.FiniteType k S] {a b c : _ →ₐ[k] S} : Rel a b → Rel b c → Rel a c
  map {S T : Type} [CommRing S] [Algebra k S] [Algebra.FiniteType k S] [CommRing T] [Algebra k T] [Algebra.FiniteType k T]
    {a b : _ →ₐ[k] S} (g : S →ₐ[k] T) : Rel a b → Rel (g.comp a) (g.comp b)
  nil {S : Type} [CommRing S] [Algebra k S] [Algebra.FiniteType k S] {a b : _ →ₐ[k] S} : Rel a b → ∀ f, IsNilpotent (a f - b f)
  exists_rel {S : Type} [CommRing S] [Algebra k S] [Algebra.FiniteType k S] {a : _ →ₐ[k] S} {ξ : Fin e → S} :
    Rel a a → (∀ i, IsNilpotent (ξ i)) → ∃ b, Rel a b ∧ ∀ i, b (X (.inl i)) = a (X (.inl i)) + ξ i
  unique {S : Type} [CommRing S] [Algebra k S] [Algebra.FiniteType k S] {a b : _ →ₐ[k] S} :
    Rel a b → (∀ i, a (X (.inl i)) = b (X (.inl i))) → a = b
  radicial : ∃ Q : ℕ, ∀ (S : Type) [CommRing S] [Algebra k S] [Algebra.FiniteType k S] (a b : _ →ₐ[k] S),
    Rel a b → (∀ f ∈ I, a f = 0) → (∀ f ∈ I, b f = 0) → ∀ f, (a f - b f) ^ Q = 0

namespace Leaves
variable {k e d} (ℒ : Leaves k e d)

instance {S : Type} [CommRing S] [Algebra k S] [Algebra.FiniteType k S] : Algebra.FiniteType k (DualNumber S) :=
  have : Module.Finite S (DualNumber S) := inferInstanceAs (Module.Finite S (S × S))
  .trans (S := S) inferInstance inferInstance

def tangent (a : Ring k e d →ₐ[k] k) (i : Fin d) : Ring k e d →ₐ[k] DualNumber k :=
  aeval fun j => algebraMap k _ (a (X j)) + if j = .inr i then DualNumber.eps else 0

theorem rel_tangent {a : Ring k e d →ₐ[k] k} (h : ℒ.Rel a a) (i : Fin d) : ℒ.Rel (tangent a i) (tangent a i) := by
  have : (TrivSqZeroExt.fstHom k k k).comp (tangent a i) = a := by ext; simp [tangent, apply_ite TrivSqZeroExt.fst, TrivSqZeroExt.algebraMap_eq_inl]
  rw [← this, ℒ.rel_self] at h
  exact ℒ.rel_self.2 fun f m => TrivSqZeroExt.isNilpotent_iff_isNilpotent_fst.2 (h f m)

structure Invariants (R : Type) [CommRing R] [Algebra k R] where
  ev {S : Type} [CommRing S] [Algebra k S] [Algebra.FiniteType k S] (a : Ring k e d →ₐ[k] S) : ℒ.Rel a a → R →ₐ[k] S
  ev_comp {S T : Type} [CommRing S] [Algebra k S] [Algebra.FiniteType k S] [CommRing T] [Algebra k T] [Algebra.FiniteType k T]
    (g : S →ₐ[k] T) (a h h') (f : R) : ev (g.comp a) h' f = g (ev a h f)
  ev_eq {S : Type} [CommRing S] [Algebra k S] [Algebra.FiniteType k S] {a b : _ →ₐ[k] S} (h h') : ℒ.Rel a b → ev a h = ev b h'
  eq_zero {f : R} : (∀ (S : Type) [CommRing S] [Algebra k S] [Algebra.FiniteType k S] (a : _ →ₐ[k] S) h, ev a h f = 0) → f = 0
  exists_eq (φ : ∀ (S : Type) [CommRing S] [Algebra k S] [Algebra.FiniteType k S] (a : _ →ₐ[k] S), ℒ.Rel a a → S) :
    (∀ (S T : Type) [CommRing S] [Algebra k S] [Algebra.FiniteType k S] [CommRing T] [Algebra k T] [Algebra.FiniteType k T]
      (g : S →ₐ[k] T) a b h h', ℒ.Rel (g.comp a) b → φ T b h' = g (φ S a h)) →
        ∃ f, ∀ (S : Type) [CommRing S] [Algebra k S] [Algebra.FiniteType k S] a h, ev a h f = φ S a h

def Invariants.jac {ℒ : Leaves k e d} {R : Type} [CommRing R] [Algebra k R] (ℛ : ℒ.Invariants R) (f : Fin d → R) (a : Ring k e d →ₐ[k] k)
    (h : ℒ.Rel a a) : k := Matrix.det (.of fun j i => (ℛ.ev _ (ℒ.rel_tangent h i) (f j)).snd)

def Invariants.ideal {ℒ : Leaves k e d} {R : Type} [CommRing R] [Algebra k R] (ℛ : ℒ.Invariants R) : Ideal R :=
  ⨅ (a : Ring k e d →ₐ[k] k) (h), RingHom.ker (ℛ.ev a h)

end Leaves
end RamanujanBound.Tube
