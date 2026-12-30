import Gln.GaussianModel.Foundations.Nullstellensatz.Flat.Types

noncomputable section
namespace GaussianFoundations.Nullstellensatz
open Galois Equiv Filter MeasureTheory

variable {V : ℕ → Type} {K M N Ω : Lin} [Sited K] [Sited N] [Sited Ω]

def away : Filter (Perm Site) := ⨅ S : {S : Set Site // S.Countable}, 𝓟 {g | Disjoint S.1 (g '' S.1)}

inductive OneCut (P : N.Sub Unit → Prop) : Multiset (Subquot N Unit) → Multiset (Subquot N Unit) → Prop
  | mk (S : Subquot N Unit) (c) {Z} (h : S.bot < Z) (k : Z < S.top) : P Z → OneCut P (S ::ₘ c) (⟨_, _, h⟩ ::ₘ ⟨_, _, k⟩ ::ₘ c)

@[simp] def Term.induce (B : Family V N) : ∀ {n}, Term V n → Lax N M → M.Sub (Fin n)
  | _, var a, φ => φ (B _ a)
  | _, top, _ => ⊤
  | _, inf e e', φ => e.induce B φ ⊓ e'.induce B φ
  | _, map f e, φ => (e.induce B φ).map f
  | _, comap f e, φ => (e.induce B φ).comap f
  | _, copy g e, φ => e.induce B (φ.comp (perm g).toLax)

namespace Family
variable (B : Family V N) (i : SitedFieldEmbedding K N)

def IsSubmodule {ι : Type} [Finite ι] (X : N.Sub ι) : Prop :=
  ∀ n a g, Indep (perm g (B n a)) X → rk ((perm g (B n a)).tens X) = rk (B n a) * rk X

protected structure IsModule : Prop where
  packings : (⊤ : SubField K).HasPackings
  constant (n : ℕ) (X : K.Sub (Fin n)) : ∃ a, B n a = i X
  le (n : ℕ) (a : V n) {ι : Type} [Finite ι] (X : N.Sub ι) : Indep (B n a) X → rk ((B n a).tens X) ≤ rk (B n a) * rk X
  eq (n a) : B.IsSubmodule (B n a)

inductive IsBlock : ∀ {n}, Term V n → Prop
  | member {n : ℕ} (a : V n) : IsBlock (.var a)
  | copy {n : ℕ} (g : Perm Site) {e : Term V n} : IsBlock e → IsBlock (.copy g e)
  | sum {m n : ℕ} {e : Term V m} {e' : Term V n} : IsBlock e → IsBlock e' → IsBlock ((e.comap (.pull (Fin.castAdd n))).inf (e'.comap (.pull (Fin.natAdd m))))
  | times {n : ℕ} {e : Term V n} {a : V n} (Q : K.Sub Unit) : IsBlock e → B n a = i (Q.pow _) → Indep (e.eval B) (i Q) → IsBlock (e.inf (.var a))
  | graph {m n : ℕ} {e : Term V n} {a : V m} (Γ : K.Sub (Fin m)) (p : Mat (Fin m) (Fin n)) : IsBlock e → B m a = i Γ → Γ ⊓ .ker p = ⊥ → e.eval B ≤ i (Γ.map p) →
    IsBlock ((Term.var a).inf (e.comap p))

structure Passes (B' : Family V Ω) : Prop where
  rk_eq {n : ℕ} {a : Term V n} : B.IsBlock i a → rk (a.eval B') = rk (a.eval B)
  into {m n : ℕ} {a : Term V m} {b : Term V n} (f) : B.IsBlock i a → B.IsBlock i b → (a.eval B).map f ≤ b.eval B → (a.eval B').map f ≤ b.eval B'
  onto {m n : ℕ} {a c : Term V m} {b : Term V n} (f) : B.IsBlock i a → B.IsBlock i b → B.IsBlock i c →
    (a.eval B).map f = b.eval B ∧ a.eval B ⊓ .ker f = c.eval B → (a.eval B').map f = b.eval B' ∧ a.eval B' ⊓ .ker f = c.eval B'

def pieceType (S : Subquot N Unit) : TermValueList V := fun e => limUnder away fun g => rk (e.2.induce B (S.lax.comp (perm g).toLax))

def Refines : Multiset (Subquot N Unit) → Multiset (Subquot N Unit) → Prop := Relation.ReflTransGen (OneCut B.IsSubmodule)

def IsMeasure (S : Subquot N Unit) (μ : Measure (TermValueList V)) : Prop := IsFiniteMeasure μ ∧
  ∀ F : TermValueList V → ℝ, Continuous F → Measurable F → ∀ ε > 0, ∀ c, B.Refines {S} c → ∃ c', B.Refines c c' ∧
    ∀ c'', B.Refines c' c'' → |(c''.map fun T => T.size * F (B.pieceType T)).sum - ∫ τ, F τ ∂μ| ≤ ε

open Classical in
def measure (X Y : N.Sub Unit) : Measure (TermValueList V) := if h : X < Y then Classical.epsilon (B.IsMeasure ⟨X, Y, h⟩) else 0

def IsPart (W : Set (TermValueList V)) (X : N.Sub Unit) : Prop := B.IsSubmodule X ∧ B.measure ⊥ X = (B.measure ⊥ ⊤).restrict W

end Family

def ModulePointProperties : Prop := ∀ (K N : Lin) [Tensor K] [Sited N] [Complete N] (i : SitedFieldEmbedding K N) (V) (B : Family V N), B.IsModule i →
  (∀ S : Subquot N Unit, B.IsSubmodule S.bot → B.IsSubmodule S.top →
    (∀ μ, B.IsMeasure S μ ↔ μ = B.measure S.bot S.top) ∧ (B.measure S.bot S.top).real .univ = S.size) ∧
  (∀ X Y Z, B.IsSubmodule X → B.IsSubmodule Y → B.IsSubmodule Z → X ≤ Y → Y ≤ Z → B.measure X Z = B.measure X Y + B.measure Y Z) ∧
  (∀ τ ∈ (B.measure ⊥ ⊤).support, ∃ (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω) (B' : Family V Ω), B'.type = τ ∧ B.Passes i B') ∧
  ∀ m n (a : Term V m) (f : Mat (Fin m) (Fin n)), B.IsBlock i a →
    Integrable (fun τ : TermValueList V => τ ⟨n, a.map f⟩) (B.measure ⊥ ⊤) ∧ ∫ τ, τ ⟨n, a.map f⟩ ∂B.measure ⊥ ⊤ ≤ rk ((a.eval B).map f)

def Theorem53 : Prop := ∀ (K N : Lin) [Tensor K] [Sited N] [Complete N] (i : SitedFieldEmbedding K N) (V) (B : Family V N), B.IsModule i → ∃ u : Label N (TermValueList V),
  (∀ W, MeasurableSet W → ∀ X, B.IsPart W X ↔ X = u W) ∧ u.In (On ∅) ∧ u.law = B.measure ⊥ ⊤ ∧
  (∀ X : N.Sub Unit, B.IsSubmodule X → ∀ W, MeasurableSet W → X = X ⊓ u W ⊔ X ⊓ u Wᶜ) ∧
  (∀ (U) (f : ∀ n, U n → V n) (F : SubField N) (W : Set (TermValueList U)), MeasurableSet W → (∀ (ι : Type) [Finite ι] (X : K.Sub ι), F (i X)) →
    (∀ n a, F (B n (f n a))) → F (u (TermValueList.rename f ⁻¹' W))) ∧
  ∀ (N' : Lin) [Sited N'] [Complete N'] (σ : SitedFieldEmbedding N N') (V') (B' : Family V' N') (f : ∀ n, V n → V' n), B'.IsModule (σ.comp i) →
    (∀ n a, B' n (f n a) = σ (B n a)) → ∀ W, MeasurableSet W → B'.IsPart (TermValueList.rename f ⁻¹' W) (σ (u W))

def ImitationsAreModules : Prop := ∀ (K L N : Lin) [Tensor K] [Tensor L] [Sited N] (i : SitedFieldEmbedding K N) (τ : SitedFieldEmbedding L N),
  (⊤ : SubField K).HasPackings → FlatExt i → ((Family.ofEmb i.toEmb).join (.ofEmb τ.toEmb)).IsModule i

end GaussianFoundations.Nullstellensatz
