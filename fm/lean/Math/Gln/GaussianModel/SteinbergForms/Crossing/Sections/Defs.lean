import Gln.GaussianModel.SteinbergForms.Crossing.Gauge.FarNumber
noncomputable section
namespace SteinbergForms.Filling
open GaussianFoundations Maass RankTwoForms Filter Topology
open SteinbergRankThree (Bop)
open Divisor (std deg)
variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {K : Lin} [Tensor K] [ValuedField K] {ι : Type} [Fintype ι]

def Divisor.corner (m : Fin 2 → ℝ) (i : Fin 2 → Fin n) : Divisor n := ∑ k, .single (.coord k (i k)) (m k)

namespace Fibre
variable (Y : Fibre n K)

structure Narrow (ε : ℝ) (u : Y.Pt → Bop K) : Prop where
  mem : u ∈ Y.forms (ε • std n 1)
  rank : 1 - ε ≤ Y.gauss.rank u

structure Splitting (A : ι → Y.Pt → K.Sub Unit) (D : Divisor n) (ε : ℝ) (u : Y.Pt → Bop K) (p : ι → Y.Pt → Bop K) : Prop where
  narrow : Y.Narrow ε u
  mem (o) : p o ∈ Y.forms (D + ε • std n 1)
  into (o) : (Y.gauss.mean fun y => exc (Bop.val (p o y)).range (A o y)) ≤ ε
  fixes : (Y.gauss.mean fun y => exc ((Bop.val (u y)).preimage (Finset.univ.sup (A · y))) (Bop.val (u y - ∑ o, p o y)).ker) ≤ ε

def Splits (A : ι → Y.Pt → K.Sub Unit) (D : Divisor n) (ε : ℝ) : Prop := ∃ u p, Y.Splitting A D ε u p

structure CutsOut (A : Y.Pt → K.Sub Unit) (ε : ℝ) (u b : Y.Pt → Bop K) : Prop where
  narrow : Y.Narrow ε u
  off : Off Y.sites u
  near : (Y.gauss.mean fun y => dist ((Bop.val (u y)).preimage (A y)) (Bop.val (b y)).ker) ≤ ε

end Fibre

variable {Λ : Type} (l : Filter Λ) {K : Λ → Lin} [∀ j, Tensor (K j)] [∀ j, ValuedField (K j)] (Y : ∀ j, Fibre n (K j))

structure Split (A : ∀ j, ι → (Y j).Pt → (K j).Sub Unit) (m : Fin 2 → ℝ) : Prop where
  nonneg : 0 ≤ m
  off (j) : ∃ S : Set Site, S.Countable ∧ Disjoint S (Y j).sites ∧ ∀ o y, On S (A j o y)
  splits (i) : ∀ ε > 0, ∀ᶠ j in l, (Y j).Splits (A j) (.corner m i) ε

structure Presents (A : ∀ j, (Y j).Pt → (K j).Sub Unit) (D D' : Divisor n) (b : ∀ j, (Y j).Pt → Bop (K j)) : Prop where
  acts (j) : (Y j).Acts D D' (b j)
  cuts : ∃ ε u, Tendsto ε l (𝓝 0) ∧ ∀ j, 0 < ε j ∧ (Y j).CutsOut (A j) (ε j) ((u : ∀ j, (Y j).Pt → Bop (K j)) j) (b j)

def HasNumber (Z : ∀ j, (Y j).Pt → Bool) (q : ℕ) [NeZero q] (A : ∀ j, (Y j).Pt → (K j).Sub Unit) (D : Divisor n) (x : ℝ) : Prop :=
  ∃ D' b, Presents l Y A D D' b ∧ (∀ W, Tendsto (fun j => (Y j).defect (Z j) q D D' (b j) W) l (𝓝 0)) ∧
    Tendsto (fun j => (Y j).number (Z j) q D D' (b j)) l (𝓝 x)

end SteinbergForms.Filling
