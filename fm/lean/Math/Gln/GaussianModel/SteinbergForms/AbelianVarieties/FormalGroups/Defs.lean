import Gln.GaussianModel.SteinbergForms.AbelianVarieties.IntegralModels
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.FormalGroups.FormalMaps

noncomputable section
namespace SteinbergForms.Abelian
open MvPowerSeries NumberField

variable {V ι κ M K : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] [Fintype κ] [Field M] [Field K] {p : ℕ}

def IntegralAt (p : ℕ) (x : M) : Prop := ∃ k : ℕ, k.Coprime p ∧ IsIntegral ℤ (k * x)

variable (M) in
def QPlace.Separates (P : QPlace) : Prop := ∀ σ τ : M →+* Qbar, (∀ x, IsIntegral ℤ x → P.v (σ x - τ x) < 1) → σ = τ

def turn (φ : K →+* K) (j : ℕ) (σ : M →+* K) : M →+* K := φ.comp^[j] σ

def typical (p : ℕ) (c : ℕ → K) (i : ι) : MvPowerSeries ι K := Function.extend (fun j : ℕ => Finsupp.single i (p ^ j)) c 0

def Model.Lifts {W μ : Type} [AddCommGroup W] [Module ℚ W] [Fintype μ] {A : Torus V ι} {B : Torus W μ} {Λ Λ' P} (X : Model A Λ P) (Y : Model B Λ' P)
    (T : Matrix μ ι Qbar) (ψ : Germ ι μ P.ring) : Prop := Y.log.comp (ψ.map P.ring.subtype) = (Germ.ofMatrix T).comp X.log

namespace Torus
variable [NumberField M] [IsCMField M]

variable (M κ) in
structure Power (A : Torus V ι) extends A.Action M where
  conj_mem (σ : M →+* Qbar) : σ.comp (IsCMField.complexConj M : M →+* M) ∈ Set.range type ↔ σ ∉ Set.range type
  coord : V →ₗ[ℚ] ι → Qbar
  period : (M →+* Qbar) → ℂ
  emb_eq (a : V) (i : ι) : A.emb a i = period (type i) * toC (coord a i)
  col : ι → κ
  existsUnique (i : ι) (k : κ) : ∃! j, type j = type i ∧ col j = k

namespace Power
variable {A : Torus V ι} (α : A.Power κ M) (φ : Qbar →+* Qbar)

open Classical in
def steps (σ : M →+* Qbar) (j : ℕ) : ℕ := Nat.count (fun l => turn φ l σ ∈ Set.range α.type) j

open Classical in
def series (p : ℕ) (c : (M →+* Qbar) → ℕ → K) (τ : M →+* Qbar) (k : κ) : MvPowerSeries ι K :=
  ∑ i, typical p (fun j => if α.col i = k ∧ turn φ j (α.type i) = τ then c (α.type i) j else 0) i

structure Frame (Λ : Submodule ℤ V) (p : ℕ) (b : κ → V) : Prop where
  exists_eq (a : V) : ∃ x : κ → M, ∑ k, α.act (x k) (b k) = a
  mem_iff (x : κ → M) : Λ.mkQ (∑ k, α.act (x k) (b k)) ∈ tame Λ p ↔ ∀ k, IntegralAt p (x k)

def Normal {Λ P} (X : Model A Λ P) (b : κ → V) (c : (M →+* Qbar) → ℕ → Qbar) : Prop :=
  ∀ i, X.log i = ∑ k, α.coord (b k) i • α.series φ P.p c (α.type i) k

structure Curves (P : QPlace) (c : (M →+* Qbar) → ℕ → Qbar) : Prop where
  ne_zero (i : ι) : c (α.type i) 0 ≠ 0
  unit (i : ι) (j : ℕ) : turn φ j (α.type i) ∈ Set.range α.type →
    ∃ u : P.ringˣ, c (α.type i) j * P.p ^ α.steps φ (α.type i) j = u.1.1 * c (turn φ j (α.type i)) 0
  exists_model {Λ : Submodule ℤ V} [Λ.IsLattice ℚ] {b : κ → V} : α.Frame Λ P.p b → Nonempty (Model A Λ P) → ∃ X : Model A Λ P, α.Normal φ X b c

open Classical in
structure IsFrobenius {Λ P} (X : Model A Λ P) (π : M) (s : ℕ) : Prop where
  pos : 0 < s
  integral : IsIntegral ℤ π
  mul_conj : π * IsCMField.complexConj M π = P.p ^ s
  exists_germ : ∃ ψ, X.Lifts X (.diagonal fun i => α.type i π) ψ ∧ ψ.map P.res = .pow (P.p ^ s)

end Power
end Torus
end SteinbergForms.Abelian
