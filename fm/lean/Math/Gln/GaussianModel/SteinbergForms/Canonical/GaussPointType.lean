import Gln.GaussianModel.SteinbergForms.Canonical.Defs
import Gln.GaussianModel.SteinbergForms.HodgeMetric.RationalSections.NearlyRationalLattices

noncomputable section
namespace SteinbergForms.Canonical
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField

variable {n : ℕ} {ι : Type} (C : ι → Chart n)

abbrev Family (a : Type) := ∀ p, (C p).Pt → (C p).K.Sub a

structure IsSample {F : Lin} [Tensor F] [ValuedField F] {P a : Type} [Finite a] (k k₀ : SubField F) (w : Weight P) (A : P → F.Sub a) : Prop where
  mean : w.IsMean
  mem (j) : k (A j)
  turns : Cover.Rational.Turns k₀ w A
  on : ∃ S : Set Site, S.Countable ∧ ∀ j, On S (A j)

structure Common where
  F : Lin
  [tensor : Tensor F]
  [valued : ValuedField F]
  emb (p) : SitedFieldEmbedding F (C p).K
  scales (p) : IsScalingEmbedding (emb p) 1
  k : SubField F := ⊤
  k₀ : SubField F := Data.const
  ground : Cover.Rational.Ground k k₀ := by exact ⟨Cover.Rational.split_top _, fun _ => trivial⟩
  Mem {a : Type} [Finite a] : Family C a → Prop
  const_mem {a : Type} [Finite a] (X : F.Sub a) : k X → Mem fun p _ => emb p X
  inf {a : Type} [Finite a] {A B : Family C a} : Mem A → Mem B → Mem fun p y => A p y ⊓ B p y
  map {a b : Type} [Finite a] [Finite b] {A : Family C a} (f : Mat a b) : Mem A → Mem fun p y => (A p y).map f
  comap {a b : Type} [Finite a] [Finite b] {A : Family C b} (f : Mat a b) : Mem A → Mem fun p y => (A p y).comap f
  perm {a : Type} [Finite a] {A : Family C a} (g : Equiv.Perm Site) : Mem A → Mem fun p y => perm g (A p y)
  exists_on {a : Type} [Finite a] {A : Family C a} : Mem A → ∃ S : Set Site, S.Countable ∧ ∀ p y, On S (A p y)
  flip {a : Type} [Finite a] {B : Family C a} {g : Equiv.Perm Site} {S R : Set Site} : Mem B → S.Countable → R.Countable → Disjoint S R → (∀ s ∉ S, g s = s) → ∀ ε > 0,
    ∃ Θ : F.Sub (Unit ⊕ Unit), k Θ ∧ On Rᶜ Θ ∧ Hall.Unimodular Θ ∧ IsPacking Θ ∧ ∀ p, ((C p).mean fun y => dist (turn (emb p Θ) (B p y)) (GaussianFoundations.perm g (B p y))) ≤ ε
  sample {a : Type} [Finite a] {B : Family C a} : Mem B → ∀ t, ∀ ε > 0, ∃ (P : Type) (w : Weight P) (A : P → F.Sub a), IsSample k k₀ w A ∧
    (∀ p r, (w fun j => |rk (A j) - r|) ≤ ((C p).mean fun y => |rk (B p y) - r|) + ε) ∧ ∀ p (M Z : (C p).K.Mod a), M ≤ ball (-t) → ball t ≤ Z → Z ≤ ball (-t) →
      |((C p).mean fun y => len M (Z ⊔ sub (B p y))) - w fun j => len M (Z ⊔ sub (emb p (A j)))| ≤ ε

attribute [instance] Common.tensor Common.valued

variable {C}

class Common.Full (Q : Common C) : Prop where
  all {a : Type} [Finite a] (X : Q.F.Sub a) : Q.k X

theorem Common.const (Q : Common C) {a : Type} [Finite a] (X : Q.F.Sub a)
    (h : Q.k X := by first | assumption | exact Common.Full.all _ | exact Class.top _ | exact Class.bot _) : Q.Mem fun p _ => Q.emb p X := Q.const_mem X h

end SteinbergForms.Canonical
