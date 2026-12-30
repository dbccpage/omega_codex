import Gln.GaussianModel.Foundations.Statement.Nullstellensatz.EliminationOfImaginaries
import Gln.GaussianModel.Foundations.Statement.Nullstellensatz.MeanField

noncomputable section
namespace GaussianFoundations.Nullstellensatz
open Galois Equiv

namespace Gates
variable {R : Type} [Field R] {K L : Lin} [Sited K] [Sited L]

abbrev Pt := Site × Fin 3

variable (R) in
abbrev Aut := (Pt →₀ R) ≃ₗ[R] (Pt →₀ R)

def gate (p q : Pt) : Aut R := if h : p = q then 1 else .transvection (f := Finsupp.lapply p) (v := .single q 1) (by simp [h])

def permute (π : Perm Pt) : Aut R := Finsupp.domLCongr π

def Within (S : Set Site) (γ : Aut R) : Prop := (∀ x p, p.1 ∉ S → γ x p = x p) ∧ ∀ x, (∀ p, p.1 ∈ S → x p = 0) → γ x = x

variable (R) in
def upward : Subgroup (Aut R) := .closure {γ | ∃ p q : Pt, p.2 = q.2 ∧ γ = permute (swap p q) ∨ p.2 < q.2 ∧ γ = gate p q}

variable (R) in
def general : Subgroup (Aut R) := .closure {γ | ∃ S : Set Site, S.Finite ∧ Within S γ}

structure Represents (Γ : Subgroup (Aut R)) (Θ : Aut R → K.Sub (Unit ⊕ Unit)) : Prop where
  iso {γ} : γ ∈ Γ → IsPacking (Θ γ)
  mul {γ δ} : γ ∈ Γ → δ ∈ Γ → ∀ x y z, Sum.elim x y ∈ Θ δ → Sum.elim y z ∈ Θ γ → Sum.elim x z ∈ Θ (γ * δ)
  «on» {γ S} : γ ∈ Γ → Within S γ → On S (Θ γ)

structure Preserved (Θ : Aut R → K.Sub (Unit ⊕ Unit)) (j : SitedFieldEmbedding K L) (X : Site → L.Sub Unit) : Prop where
  copy (g v) : perm g (X v) = X (g v)
  exchange {p q : Pt} (v) : p.2 = q.2 → turn (j (Θ (permute (swap p q)))) (X v) = X (swap p q (v, 1)).1
  rk_eq (v) : rk (X v) = 1 / 2
  gate {p q : Pt} (v) : p.2 < q.2 → turn (j (Θ (gate p q))) (X v) = X v

end Gates

open Gates

def IncompatibleConsistentSystems : Prop :=
  (∀ (K : Lin) [Tensor K] (Θ : _ → K.Sub _) (E : Extension K) (X), Represents (general (ZMod 2)) Θ → ¬Preserved Θ E.j X) ∧
  ∃ (K : Lin) (_ : Tensor K) (_ : Complete K) (Θ : _ → K.Sub _) (E' E'' : Extension K),
    Rich K ∧ HasNoNewConstants E'.j ∧ HasNoNewConstants E''.j ∧ Represents (upward (ZMod 2)) Θ ∧
    (∃ X, Preserved Θ E'.j X) ∧ (∃ Θ'', Represents (general (ZMod 2)) Θ'' ∧ ∀ γ ∈ upward (ZMod 2), Θ'' γ = E''.j (Θ γ)) ∧
    (∀ (E : Extension E''.Ω) (X), ¬Preserved Θ (E.j.comp E''.j) X) ∧
    (∀ (E : Extension E''.Ω) (σ : SitedFieldEmbedding E'.Ω E.Ω), σ.comp E'.j ≠ E.j.comp E''.j) ∧
    ∀ (E : Extension K) (X), FlatExt E.j → ¬Preserved Θ E.j X

def NoFlatSubspace : Prop := ∃ (K : Lin) (_ : Tensor K) (_ : Complete K) (P : Spins) (E : Extension K) (Z : E.Ω.Sub Unit),
  let ρ := (rk Z)⁻¹ • Flag.ind Z
  Rich K ∧ HasNoNewConstants E.j ∧ IsState (P.sites {0}) ρ ∧ ¬∃ (E' : Extension K) (Y : E'.Ω.Sub Unit), let ρ' := (rk Y)⁻¹ • Flag.ind Y
    FlatExt E'.j ∧ IsState (P.sites {0}) ρ' ∧ (∀ b, ρ.LawSupportedIn (Set.Iic b) → ρ'.LawSupportedIn (Set.Iic b)) ∧
      ∀ d C, P.IsTest d C → Flag.pair (P.statePower ρ d) (img E.j.toEmb C) ≤ Flag.pair (P.statePower ρ' d) (img E'.j.toEmb C)

def FlatnessNeeded : Prop :=
  ∃ (K : Lin) (_ : Tensor K) (_ : Complete K) (Θ : _ → K.Sub _) (E : Extension K) (σ : SitedFieldEmbedding E.Ω E.Ω) (X : Site → E.Ω.Sub Unit),
    let τ := typeOver E.j (Family.ofEmb (.id E.Ω))
    Rich K ∧ HasNoNewConstants E.j ∧ Represents (upward (ZMod 3)) Θ ∧
    σ.comp σ = .id _ ∧ σ.comp E.j = E.j ∧ Preserved Θ E.j X ∧ (∀ v, IsCompl (X v) (σ (X v))) ∧
    (∀ (E' : Extension E.Ω) (Y), Preserved Θ (E'.j.comp E.j) Y → (∀ v, Y v = E'.j (X v)) ∨ ∀ v, Y v = E'.j (σ (X v))) ∧
    ∃ D, IsCompactInvariant τ D ∧ (∀ (E' : Extension K) (α β : SitedFieldEmbedding E.Ω E'.Ω) (v),
        onPair D E'.j (.ofEmb α.toEmb) (.ofEmb β.toEmb) = dist (α (X v)) (β (X v))) ∧
      ∀ C : Closure K, ∃ (E' : Extension C.Ω) (α : SitedFieldEmbedding E.Ω E'.Ω), let B := Family.ofEmb α.toEmb; let B' := Family.ofEmb (α.comp σ).toEmb
        HasNoNewConstants E'.j ∧ typeOver (E'.j.comp C.j) B = τ ∧ typeOver E'.j B = typeOver E'.j B' ∧ onPair D (E'.j.comp C.j) B B' = 1

end GaussianFoundations.Nullstellensatz
