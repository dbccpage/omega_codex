import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.RegularModule
import Gln.GaussianModel.SteinbergForms.FilledFibre.FractionOperators.SmallInMeasure

noncomputable section

namespace SteinbergForms.Canonical.Model

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filling
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (Deep)

variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {K : Lin} [Tensor K] [ValuedField K] (Y : Fibre n K)

abbrev RationalModelWeight := Fin 2 → ℚ

variable (n) in
def wt : RationalModelWeight →+ Filling.Divisor n := .mk' (fun w => .std n (w ·)) fun _ _ => by simp [← map_add, Pi.add_def]

structure Rationals where
  ring : Subring (Y.Pt → Bop K)
  smul_mem (g : Equiv.Perm Site) {f} : f ∈ ring → g • f ∈ ring
  inv_mem (m : ℕ) (c : Bop K) : m * c = 1 → (fun _ => c) ∈ ring
  scalar_mem (t : ℝ) (c : Bop K) : Bop.val c = scalarMap t → (fun _ => c) ∈ ring
  unit {D : Poles n} : Poles.deg D = 0 → ∃ a ∈ ring, ∃ b ∈ ring, Y.Integral D.div a ∧ Y.Integral (-D).div b ∧ ∀ᶠ y in Y.large, a y * b y = 1
  solve {I J : Type} [Fintype I] [Fintype J] {F : I → J → Y.Pt → Bop K} {b : I → Y.Pt → Bop K} {D : J → Poles n} {T : I → Set ℝ} {x : J → Y.Pt → Bop K} :
    (∀ i, ∀ f ∈ insert (b i) (Set.range (F i)), f ∈ ring ∧ ∀ᶠ y in Y.gauss.mean.ae, Deep 0 (f y)) → (∀ j, 0 ≤ Poles.deg (D j) ∧ Y.Integral (D j).div (x j)) →
      (∀ i, ∀ t ∈ T i, ∀ᶠ y in Y.gauss.mean.ae, Deep t ((∑ j, F i j * x j - b i) y)) →
    ∃ h : J → Y.Pt → Bop K, (∀ j, h j ∈ ring ∧ Y.Integral (D j).div (h j)) ∧ ∀ i, ∀ t ∈ T i, ∀ᶠ y in Y.gauss.mean.ae, Deep t ((∑ j, F i j * h j - b i) y)
  solve_countable {I J : Type} [Countable I] [Countable J] {F : I → J →₀ Y.Pt → Bop K} {b : I → Y.Pt → Bop K} {D : J → Poles n} {T : I → Set ℝ} :
    (∀ i, ∀ f ∈ insert (b i) (Set.range (F i)), f ∈ ring ∧ ∀ᶠ y in Y.gauss.mean.ae, Deep 0 (f y)) → (∀ j, 0 ≤ Poles.deg (D j)) →
      (∀ s : Finset I, ∃ x : J → Y.Pt → Bop K, (∀ j, Y.Integral (D j).div (x j)) ∧
        ∀ i ∈ s, ∀ t ∈ T i, ∀ᶠ y in Y.gauss.mean.ae, Deep t ((((F i).sum fun j f => f * x j) - b i) y)) →
    ∃ h : J → Y.Pt → Bop K, (∀ j, h j ∈ ring ∧ Y.Integral (D j).div (h j)) ∧
      ∀ i, ∀ t ∈ T i, ∀ᶠ y in Y.gauss.mean.ae, Deep t ((((F i).sum fun j f => f * h j) - b i) y)
  packing (k : ℕ) : ∃ P : FilledFibreForms.Packing K (Fin (k + 1)) ∅, ∀ i, (fun _ => P.u i) ∈ ring ∧ (fun _ => P.w i) ∈ ring

variable {Y} in
def Rationals.Spans (R : Rationals Y) (U : Set Site) (rel : ∀ w, K.Sub (Fin (Y.dim (wt n w)))) : Prop :=
  ∀ w : RationalModelWeight, (∀ k, 0 < w k) → ∀ ε > 0, ∀ S : Set Site, S.Countable → Disjoint U S → ∃ (N : ℕ) (v : RationalModelWeight) (h : Fin N → Y.Pt → Bop K), 0 ≤ v ∧ (∀ k, v k < w k) ∧
    (∀ j, h j ∈ R.ring ∧ Y.Integral (wt n v) (h j) ∧ Off (Y.sites ∪ S) (h j) ∧ ∀ u : RationalModelWeight, (∀ k, v k < u k) → (Y.act (wt n (u - v)) (wt n u) (h j)).range ≤ rel u) ∧
    exc (rel w) (Finset.univ.sup fun j => (Y.act (wt n (w - v)) (wt n w) (h j)).range) ≤ ε

variable {Y} in
def Rationals.HasBases (R : Rationals Y) (k : SubField K) : Prop := ∀ (A : Set (Y.Pt → Bop K)) (U : Set Site), A.Countable → A ⊆ R.ring → U.Countable →
  Disjoint Y.sites U → (∀ f ∈ A, ∀ y, (f y).On U) →
  ∃ (d : RationalModelWeight → ℕ) (g : ∀ v, K.Map (Fin (Y.dim (wt n v))) (Fin (d v))) (h : ∀ v, K.Map (Fin (d v)) (Fin (Y.dim (wt n v)))), ∀ v : RationalModelWeight, (∀ i, 0 < v i) →
    (g v).act (ball 0) ≤ ball 0 ∧ (h v).act (ball 0) ≤ ball 0 ∧ On Uᶜ (g v).graph ∧ On Uᶜ (h v).graph ∧ (h v).comp (g v) = Y.act _ _ 1 ∧
      ∀ w ≥ v, ∀ f ∈ A, Y.Integral (wt n w - wt n v) f → k (((g w).comp (Y.act _ _ f)).comp (h v)).graph

end SteinbergForms.Canonical.Model
