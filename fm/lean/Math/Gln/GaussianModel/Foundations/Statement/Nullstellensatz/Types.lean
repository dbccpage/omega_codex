import Gln.GaussianModel.Foundations.Galois.Main

noncomputable section
namespace GaussianFoundations.Nullstellensatz
open Galois Equiv

abbrev Rich (K : Lin) [Sited K] : Prop := (⊤ : SubField K).Rich

structure Extension (K : Lin) [Sited K] where
  Ω : Lin
  [tensor : Tensor Ω]
  [complete : Complete Ω]
  j : SitedFieldEmbedding K Ω

attribute [instance] Extension.tensor Extension.complete

abbrev SitedUltraproduct {I : Type} (𝒰 : Ultrafilter I) (K : I → Lin) [∀ i, Sited (K i)] (Ω : Lin) [Sited Ω] := UltraOn 𝒰 (.supported K) Ω

abbrev Family (V : ℕ → Type) (Ω : Lin) := ∀ n, V n → Ω.Sub (Fin n)

abbrev ElementIndices (K : Lin) : ℕ → Type := fun n => K.Sub (Fin n)

abbrev SumIndex (V V' : ℕ → Type) : ℕ → Type := fun n => V n ⊕ V' n

inductive Term (V : ℕ → Type) : ℕ → Type
  | var {n} : V n → Term V n
  | top {n} : Term V n
  | inf {n} : Term V n → Term V n → Term V n
  | map {m n} : Mat (Fin m) (Fin n) → Term V m → Term V n
  | comap {m n} : Mat (Fin m) (Fin n) → Term V n → Term V m
  | copy {n} : Perm Site → Term V n → Term V n

variable {V V' : ℕ → Type} {K Ω : Lin} [Sited K] [Sited Ω]

@[simp] def Term.eval (B : Family V Ω) : ∀ {n}, Term V n → Ω.Sub (Fin n)
  | _, var a => B _ a
  | _, top => ⊤
  | _, inf e e' => e.eval B ⊓ e'.eval B
  | _, map f e => (e.eval B).map f
  | _, comap f e => (e.eval B).comap f
  | _, copy g e => perm g (e.eval B)

abbrev TermValueList (V : ℕ → Type) := (Σ n, Term V n) → ℝ

def Family.type (B : Family V Ω) : TermValueList V := fun e => rk (e.2.eval B)

def Family.join (B : Family V Ω) (B' : Family V' Ω) : Family (SumIndex V V') Ω := fun n => Sum.elim (B n) (B' n)

def Family.ofEmb (j : Emb K Ω) : Family (ElementIndices K) Ω := fun _ X => j X

def typeOver (j : SitedFieldEmbedding K Ω) (B : Family V Ω) : TermValueList (SumIndex (ElementIndices K) V) := ((Family.ofEmb j.toEmb).join B).type

@[simp] def Term.shift (u : Site ↪ Site) : ∀ {n}, Term V n → Term V n
  | _, var a => var a
  | _, top => top
  | _, inf e e' => inf (e.shift u) (e'.shift u)
  | _, map f e => map f (e.shift u)
  | _, comap f e => comap f (e.shift u)
  | _, copy g e => copy (g.viaEmbedding u) (e.shift u)

variable (K V) in
def matrixTypes (S : Set Site) : Set (TermValueList (SumIndex (ElementIndices K) V)) :=
  {τ | ∃ (u : Site ↪ Site) (s : Emb K K) (B : Family V K), IsShift u s ∧ (∀ n a, On ((Set.range u)ᶜ ∪ u '' S) (B n a)) ∧
    τ = fun e => rk ((e.2.shift u).eval ((Family.ofEmb s).join B))}

def Flat (j : SitedFieldEmbedding K Ω) (B : Family V Ω) : Prop := ∀ S : Set Site, S.Countable →
  typeOver j (fun n (a : {a // On S (B n a)}) => B n a) ∈ closure (matrixTypes (fun n => {a // On S (B n a)}) K S)

def FlatExt (j : SitedFieldEmbedding K Ω) : Prop := Flat j (V := ElementIndices Ω) fun _ X => X

end GaussianFoundations.Nullstellensatz
