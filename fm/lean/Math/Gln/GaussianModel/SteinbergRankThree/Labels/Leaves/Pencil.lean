import Gln.GaussianModel.SteinbergRankThree.Labels.Leaves.FunctionalMatrices
import Gln.GaussianModel.SteinbergRankThree.Labels.Leaves.Length
import Gln.GaussianModel.SteinbergRankThree.Adic.OrdinaryOperatorLaws

noncomputable section

namespace SteinbergRankThree
open GaussianFoundations Maass RankTwoForms Half Filter Matrix
open Fintype (card)

variable [Datum] {σ : Scale} {P : Type} [Leaf P] {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {U V : σ → Type}

class HasChart (V : σ → Type) [∀ i, Fintype (V i)] : Prop where
  poly : σ.Poly fun i => card (V i)
  nonempty : ∀ᶠ i in σ.𝒰, Nonempty (V i)

instance [∀ i, Fintype (U i)] [∀ i, Fintype (V i)] [u : HasChart U] [v : HasChart V] : HasChart fun i => U i × V i :=
  ⟨by simpa using u.poly.mul v.poly, by filter_upwards [u.nonempty, v.nonempty] with _ _ _ using inferInstance⟩

instance {α : Type} [Fintype α] [n : Nonempty α] : HasChart fun _ : σ => α := ⟨.const _, .of_forall fun _ => n⟩

instance {t : ℕ} [NeZero t] : HasChart fun i => Jet P (t * σ.N i) := ⟨poly_card_jet, .of_forall fun i => nonempty_jet (mul_pos (NeZero.pos t) (σ.N_pos i))⟩

variable (K P) in
structure Pencil where
  Basis : σ → Type
  [fintype : ∀ i, Fintype (Basis i)]
  [decEq : ∀ i, DecidableEq (Basis i)]
  chart : Chart Basis
  chart_one : ordMap K chart (fun _ => 1) = 1
  Index : Type
  [finite : Fintype Index]
  coef : Index → Bop K
  mat : Index → P → ∀ i, Matrix (Basis i) (Basis i) Cl
  analytic (j) : IsAnalytic (mat j)

attribute [instance] Pencil.fintype Pencil.decEq Pencil.finite

namespace Pencil
variable (a : Pencil P K)

protected structure IsSlow : Prop where
  slow : IsSlowFamily a.mat
  «on» (j) : (a.coef j).On (↑a.chart.sites)ᶜ

structure Off (S : Finset Site) : Prop where
  chart : Disjoint S a.chart.sites
  coef (j) : (a.coef j).On (↑S)ᶜ

protected def IsIntegral (ρ : ℕ) : Prop := ∀ j, ∃ r > (0 : ℝ), ‖a.coef j‖ * r ≤ 1 ∧ ∀ᶠ i in σ.𝒰, ∀ z ∈ region P ρ, ∀ u v, ‖a.mat j z i u v‖ ≤ r ^ σ.N i

def value (z : P) : Bop K := ∑ j, a.coef j * ordOp K a.chart (a.mat j z)

open Classical in
def op (R : Chart V) (μ : ∀ i, (P → Cl) → Matrix (V i) (V i) Cl) : Bop K :=
  if o : a.Off R.sites then ∑ j, a.coef j * ordOp K (R.tens a.chart o.chart) (actOn μ (a.mat j)) else 0

protected def len (μ : ∀ i, (P → Cl) → Matrix (V i) (V i) Cl) (θ : ℝ) : ℝ := ⨆ R, (a.op R μ).len θ

protected def rank (μ : ∀ i, (P → Cl) → Matrix (V i) (V i) Cl) : ℝ := ⨆ R, (a.op R μ).rank

def maxRank : ℝ := ⨆ z, (a.value z).rank

theorem rank_value_le (z) : (a.value z).rank ≤ a.maxRank := le_ciSup (f := fun z => (a.value z).rank) ⟨1, Set.forall_mem_range.2 fun _ => Bop.rank_le_one _⟩ z

variable {a} in
theorem op_eq {R : Chart V} (o : a.Off R.sites) (μ) : a.op R μ = ∑ j, a.coef j * ordOp K (R.tens a.chart o.chart) (actOn μ (a.mat j)) := dite_eq_left o

theorem exists_off : ∃ S : Set Site, S.Countable ∧ ∀ T : Finset Site, Disjoint S T → a.Off T := by
  obtain ⟨S, c, o⟩ := Bop.exists_on_family a.coef
  refine ⟨_, c.union a.chart.sites.countable_toSet, fun T d => ?_⟩
  rw [Set.disjoint_union_left] at d
  exact ⟨Finset.disjoint_coe.1 d.2.symm, fun j => (o j).mono d.1.subset_compl_right⟩

variable (V) in
theorem exists_chart [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [v : HasChart V] {S : Set Site} (c : S.Countable) :
    ∃ R : Chart V, a.Off R.sites ∧ Disjoint S R.sites ∧ ordMap K R (fun _ => 1) = 1 := by
  obtain ⟨T, t, o⟩ := a.exists_off
  obtain ⟨R, d, e⟩ := exists_chart_one K v.poly v.nonempty (t.union c)
  rw [Set.disjoint_union_left] at d
  exact ⟨R, o _ d.1, d.2, e⟩

end Pencil
end SteinbergRankThree
