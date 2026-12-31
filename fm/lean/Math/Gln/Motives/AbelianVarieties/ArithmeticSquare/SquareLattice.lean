import Mathlib
import Gln.Motives.AbelianVarieties.Flags
import Gln.Motives.AbelianVarieties.Primes
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace Motives
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags Filter Topology
export AbelianMotives (logPrime pWeight LogDensity logWindow)

def meet {V ι : Type*} [SemilatticeInf V] (X : V) (s : Finset ι) (f : ι → V) : V :=
  s.fold (· ⊓ ·) X f

section meet
variable {V ι : Type*} [SemilatticeInf V] {X Y : V} {s : Finset ι} {f : ι → V}

@[simp] theorem meet_empty : meet X ∅ f = X := rfl

theorem meet_insert [DecidableEq ι] (i : ι) : meet X (insert i s) f = meet X s f ⊓ f i := by
  rw [meet, Finset.fold_insert_idem, inf_comm]; rfl

theorem le_meet_iff : Y ≤ meet X s f ↔ Y ≤ X ∧ ∀ i ∈ s, Y ≤ f i :=
  Finset.fold_op_rel_iff_and le_inf_iff

theorem meet_le_base : meet X s f ≤ X := (le_meet_iff.1 le_rfl).1

theorem meet_le {i : ι} (hi : i ∈ s) : meet X s f ≤ f i := (le_meet_iff.1 le_rfl).2 i hi

end meet

@[ext] structure Strip (G : Type) where
  lo : ℝ
  hi : ℝ
  h : ℝ
  σ : G

namespace Strip
variable {G : Type}

structure Ok (B : Strip G) : Prop where
  le : B.lo ≤ B.hi
  short : B.hi - B.lo ≤ 1 / 2
  nonneg : 0 ≤ B.h

def mass [Fintype G] (B : Strip G) : ℝ := B.h * (B.hi - B.lo) / Fintype.card G

def comass [Fintype G] (B : Strip G) : ℝ := B.h * (Real.exp B.hi - Real.exp B.lo) / Fintype.card G

def Disj (B B' : Strip G) : Prop := B.σ = B'.σ → B.hi ≤ B'.lo ∨ B'.hi ≤ B.lo

structure Family {ι : Type} (s : Finset ι) (B : ι → Strip G) : Prop where
  ok : ∀ i ∈ s, (B i).Ok
  disj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (B i).Disj (B j)

structure Covers [Group G] (B B' : Strip G) (p : Nat.Primes) (τ : G) (Δ : ℝ) : Prop where
  ok : B.Ok
  ok' : B'.Ok
  shift : ∃ j : ℤ, B'.lo = B.lo + j * logPrime p ∧ B'.hi = B.hi + j * logPrime p ∧ B.σ = τ ^ j * B'.σ
  nonneg : 0 ≤ Δ
  depth : Δ ≤ (B.h - B'.h) * logPrime p * Real.exp (min B.lo B'.lo)

def InPeriod {ι : Type} (s : Finset ι) (B : ι → Strip G) (p : Nat.Primes) (w : ℝ) : Prop :=
  ∃ x, ∀ i ∈ s, x ≤ (B i).lo ∧ (B i).hi ≤ x + logPrime p ∧ (B i).h * logPrime p ≤ w

end Strip

end Motives
