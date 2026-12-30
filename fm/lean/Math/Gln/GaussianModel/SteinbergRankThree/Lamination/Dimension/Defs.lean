import Gln.GaussianModel.SteinbergRankThree.Lamination.Defs
import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Module.Defs

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half Filter MeasureTheory MulOpposite

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Γ H : Type} [Leaf P]

@[simps] def Jets.jetAt (J : Jets K P) (z : P) : J.Fun →ₗ[(Bop K)ᵐᵒᵖ] Bop K where
  toFun s := s z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def RankLe (A : σ → (P → Cl) → P → Cl) (r : ℝ) : Prop := ∀ r' > r, ∀ᶠ 𝕜 : Coef in atTop, ∀ᶠ i in σ.𝒰, ∃ B : Finset (P → Cl),
  B.card ≤ r' * σ.N i ^ Fintype.card (Var P) ∧ ∀ f, IsFn 𝕜 f → A i f ∈ Submodule.span Cl (B : Set (P → Cl))

variable [TopologicalSpace H] [MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H]

structure Label.Source (L : Label K P Γ H) (j : Cocycle σ P Γ) where
  sites : Set Site
  countable : sites.Countable
  label_subset : L.sites ⊆ sites
  chart_subset : ↑L.chart.sites ⊆ sites
  sec : L.Fun
  sec_mem : sec ∈ L.sections j
  on_sec (z) : (sec z).On sites
  points : Finset P
  inv : P → Bop K
  on_inv (z) : (inv z).On sites
  generates {s} : s ∈ L.sections j → op (∑ z ∈ points, inv z * s z) • sec = s

namespace Label.Source

variable {L : Label K P Γ H} {j : Cocycle σ P Γ} (T : L.Source j)

def code : L.Fun →ₗ[(Bop K)ᵐᵒᵖ] Bop K := ∑ z ∈ T.points, T.inv z • L.jetAt z

theorem code_apply (s) : T.code s = ∑ z ∈ T.points, T.inv z * s z := by simp [code]

def proj : Bop K := T.code T.sec

def space : K.Sub Unit := (Bop.val T.proj).range

def sub (A : L.Sub) : K.Sub Unit := opSpan ((L.sections j ⊓ A).map T.code)

end Label.Source

end SteinbergRankThree.Lam
