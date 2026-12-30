import Gln.GaussianModel.Foundations.Laurent.Transport.Defs
import Gln.GaussianModel.Foundations.CompactLieGroups.Defs

noncomputable section
namespace GaussianFoundations.Laurent
open Ser GaussianFoundations.Lie

section
variable {F : Type} [OpField F] {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G] (Y : Cover (Ser F) G)

def Cover.Unramified : Prop := ∃ (F' : Type) (_ : OpField F') (φ : F →ₒ F'), Y.image (map φ) ≋ 1

structure Cover.StronglyConnected : Prop where
  meromorphic : Y.Meromorphic
  out {F' : Type} [OpField F'] (φ : F →ₒ F') {n : ℕ} : n ≠ 0 → ((Y.image (expand n)).image (map φ)).Connected

structure Cover.GaussFacts (D : ℝ) : Prop where
  gauss {F' : Type} [OpField F'] (φ : F →ₒ F') {Γ : Subgroup G} {B : Set G} {a b : Frame} {X : Ser F} {X' : Ser F'} {r r' : ℝ} :
    Y.HasGroup Γ → IsOpen B → (∀ g g', ∃ x ∈ Γ, g * x * g' ∈ B) → (a, X) ⫫ (b, X') → X ∉ Val r → X' ∉ Val r' →
      map φ (Y a b B * X) * X' ∉ Val (r + r' + 2 * D) ∧ map φ (X * Y a b B) * X' ∉ Val (r + r' + 2 * D) ∧
      X' * map φ (Y a b B * X) ∉ Val (r + r' + 2 * D) ∧ X' * map φ (X * Y a b B) ∉ Val (r + r' + 2 * D)
  coset {F' : Type} [OpField F'] (φ : F →ₒ F') {H : Subgroup G} [IsClosed (H : Set G)] {s : Frame →[Sym] Label (Ser F') (G ⧸ H)}
    {T : Set (G ⧸ H)} (a : Frame) {X : Ser F} {r : ℝ} :
    Y.Connected → (Y.image (map φ)).IsSection s → IsOpen T → T.Nonempty → s a T * map φ X ∈ Val (r + 3 * D) → X ∈ Val r

structure Cover.ResidueFacts : Prop where
  trivial [AlgClosed F] : Y.Unramified → Y ≋ 1
  unramified : Y.Poles 0 → Y.Unramified
  invariant {s : Scalar (Ser F)} : Y.Unramified → 0 < ord s → Y.image (subst s) ≋ Y
  normal {F' : Type} [OpField F'] (φ : F →ₒ F') {H : Subgroup G} : Y.Connected → (Y.image (map φ)).Reduces H →
    ∃ (N : Subgroup G) (_ : N.Normal) (_ : IsClosed (N : Set G)), N ≤ H ∧ (Y.push (quotHom N)).Unramified
  reduces [AlgClosed F] {F' : Type} [OpField F'] (φ : F →ₒ F') {H : Subgroup G} : (Y.image (map φ)).Reduces H → Y.Reduces H
  strongly [AlgClosed F] : (∀ n : ℕ, (n : Scalar F) ≠ 0 → (Y.image (expand n)).Connected) → Y.StronglyConnected
  connected {s : Scalar (Ser F)} {n : ℕ} : Y.StronglyConnected → n ≠ 0 → ord s = n → ((n : Scalar F) ≠ 0 ∨ ∃ c, s = C.scalar c * t F ^ n) →
    (Y.image (subst s)).StronglyConnected
  boundary : Y.Tame → Y.StronglyConnected → Subgroup.center G = ⊥ → Y.image mulVar ≋ Y.image (map C)

end

class Gauss : Prop where
  out {F : Type} [OpField F] {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G] {Y : Cover (Ser F) G} {D : ℝ} :
    Y.Poles D → Y.GaussFacts D

class Residue : Prop where
  out {F : Type} [OpField F] {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G] [IsLie G] {Y : Cover (Ser F) G} :
    Y.Meromorphic → Y.ResidueFacts

end GaussianFoundations.Laurent
