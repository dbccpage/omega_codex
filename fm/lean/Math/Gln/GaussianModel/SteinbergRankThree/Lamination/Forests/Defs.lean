import Gln.GaussianModel.SteinbergRankThree.Lamination.Forests.NormalCrossings
import Gln.GaussianModel.SteinbergRankThree.Lamination.Diagonals.Defs

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half Finset
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {V κ : Type}

variable (V) in
structure Forest where
  up : V → V ⊕ G × Hs
  depth : V → ℕ
  depth_lt {u v} : up v = .inl u → depth u < depth v

namespace Forest

variable (F : Forest V) (v : V)

def base (δ : Dˣ) (z : V → Hs) : Hs := unitMat δ • (F.up v).elim z Prod.snd

def addr (δ : Dˣ) (g : V → G) : Gt := shift ((F.up v).elim g Prod.fst) (g v) δ

def dist (δ : Dˣ) (z : V → Hs) : ℝ≥0 := gap (F.base v δ z) (z v)

structure Bears (U : Set Gt) (m : ℕ) : Prop where
  measurable : MeasurableSet U
  bounded : IsCompact (closure U)
  cover : ∃ l : List (Set Gt), l.length = m ∧ (∀ A ∈ l, MeasurableSet A ∧ Sparse graphSpread A) ∧ ∀ u ∈ U, ∃ A ∈ l, u ∈ A
  apart (g) : {δ | F.addr v δ g ∈ U}.Pairwise fun δ ε => ∃ η > 0, ∀ z, η ≤ gap (F.base v δ z) (F.base v ε z)

open Classical in
def load {α : Type} [AddCommMonoid α] [Fintype V] (p : V → α) (v : V) : α := p v + ∑ u with F.up u = .inl v, p u

variable [Fintype V] [DecidableEq V] (L : Cuts K (V → Hs) (V → G))

def ker (v : V) (ψ : Gt → ℝ) : L.Sub :=
  ⨅ (δ) (t) (Z) (_ : MeasurableSet Z) (_ : ∀ g ∈ Z, t ≤ ψ (F.addr v δ g)), LinearMap.ker (L.only Z * L.along v (F.base v δ) t)

def Locally (c : κ → V → Gt → ℝ) (s : L.Fun) : Prop := ∀ (S : Finset V) (δ : V → Dˣ) β Z, MeasurableSet Z → (∀ v ∈ S, 0 < β v) →
  (∀ g ∈ Z, ∀ k, ∃ v ∈ S, β v ≤ c k v (F.addr v (δ v) g)) → L.only Z s ∈ L.missing (fun v _ => F.dist v (δ v)) S β

end Forest

end SteinbergRankThree.Lam
