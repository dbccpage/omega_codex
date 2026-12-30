import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Twist.WeakModulesAndReads

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FormsAsCovers.Summit.Generic
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Transport Filter Topology Finset GenericFibreTheory.Rational Robustness.Ranks
open Language.Thick (coh)
open Transport.Frame (rowModuleFunctor)
open Shear (tw)
open scoped NNReal ENNReal

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _
variable {ι G B S : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r N K : ℕ} [NeZero r] {𝔸 : Axes 𝒜 r}
  {A : Rich 𝔸} {η δ : ℝ}

theorem exists_weights (r k : ℕ) : ∃ c : Fin (r + 1) → ℝ, ∀ f : ℕ → ℝ, (fwdDiff 1)^[r + 1] f = 0 → f 0 = ∑ j, c j * f (k + j) := by
  let ev (n : ℕ) (f : {f : ℕ → ℝ // (fwdDiff 1)^[r + 1] f = 0}) : ℝ := f.1 n
  have step (k : ℕ) : ev k ∈ Submodule.span ℝ (.range fun j : Fin (r + 1) => ev (k + 1 + j)) := by
    refine (Submodule.smul_mem_iff _ (s := -(-1 : ℝ) ^ (r + 1)) (by simp)).1 ((Submodule.mem_span_range_iff_exists_fun _).2
      ⟨fun j => (-1) ^ (r - j) * (r + 1).choose (j + 1), funext fun f => ?_⟩)
    have := (fwdDiff_iter_eq_sum_shift 1 f.1 (r + 1) k).symm.trans (congrFun f.2 k)
    rw [sum_range_succ', sum_range] at this
    simpa [ev, eq_neg_iff_add_eq_zero, add_assoc, add_comm 1] using this
  have all : ev 0 ∈ Submodule.span ℝ (.range fun j : Fin (r + 1) => ev (k + j)) := by
    induction k with
    | zero => exact Submodule.subset_span ⟨0, rfl⟩
    | succ k ih => exact Submodule.span_le.2 (Set.range_subset_iff.2 (Fin.cases (step k) fun j => Submodule.subset_span ⟨j.castSucc, congrArg ev (by simp; omega)⟩)) ih
  exact ((Submodule.mem_span_range_iff_exists_fun _).1 all).imp fun c e f k => by simpa [ev] using congrFun e.symm ⟨f, k⟩

irreducible_def twistWeights (r k : ℕ) : Fin (r + 1) → ℝ := (exists_weights r k).choose

namespace Weak
variable {𝒰 : Ultrafilter ι} {L : ι → Stage r} (M : Weak N 𝒰 L)

structure Trails (k : ℕ) (X Z : M.Parts) (η : ℝ) : Prop where
  steady : M.Steady X ∧ M.Steady Z
  flawed : M.KoszulHomologyLE X ⊥ η
  late : ∀ᶠ i in 𝒰, ∀ n ∈ Ioc k (k + r + N), letI a := n • (M.𝔹 i).h; koszul (M.𝔹 i) ((Z i).mod ⊥) a ≤ .ofReal η ∧ gap (X i) (Z i) a ≤ η ∧ gap (Z i) (X i) a ≤ η

theorem flawed_twisted {X Y : M.Parts} {k : ℕ} (h : ∀ᶠ i in 𝒰, ∀ n ∈ Icc 1 N, koszul (M.𝔹 i) ((Y i).mod (X i)) ((n + k) • (M.𝔹 i).h) ≤ .ofReal η) :
    (M.twisted k).KoszulHomologyLE (fun i => (Y i).twisted _) (fun i => (X i).twisted _) η := h.mono fun i l n m => by
  change koszul (M.𝔹 i) (((Y i).twisted (k • (M.𝔹 i).h)).mod ((X i).twisted _)) (n • (M.𝔹 i).h) ≤ _
  rw [Part.mod_twisted, koszul_twisted, ← add_nsmul]; exact l n m

end Weak

variable (r) in
structure IsLong (k N : ℕ) : Prop where
  le : reach r ≤ N
  out {ι : Type} {𝒰 : Ultrafilter ι} {L : ι → Stage r} (M : Weak N 𝒰 L) : Nonempty (M.FiniteModuleReading (reach r)) ∧ Nonempty (M.FiniteModuleReading (reach r + (k + r)))

variable (r) in
theorem eventually_isLong (k) : ∀ᶠ N in atTop, IsLong r k N := 
  ((eventually_ge_atTop _).and ((eventually_nonempty_reading r _).and (eventually_nonempty_reading r _))).mono fun _ h => ⟨h.1, fun M => ⟨h.2.1 M, h.2.2 M⟩⟩

variable (r) in
irreducible_def twistCostConstant (k N : ℕ) : ℝ := 3 * reach r ^ 2 * N + 1 + (1 + ∑ j, |twistWeights r k j|) * ((|Scale.slack r| + 1) * (1 + N))

theorem twistCostConstant_nonneg {k} : 0 ≤ twistCostConstant r k N := by rw [twistCostConstant_def]; positivity

variable [HasStandard 𝔸] {D : Scale ι A} {R : ι → Type} [∀ i, Ring (R i)] [∀ i, Algebra ℚ (R i)] [∀ i, BigLength (R i)] {M : Weak N D.𝒰 fun i => D.stage (R i) i} {k : ℕ}
  {X Y Z Z' : M.Parts}

variable (M) in
abbrev Weak.polarisationTwist (Z : M.Parts) (k : ℕ) (i) : GrMod 𝒜 (ModuleCat.{0} (R i)) := ((Z i).mod ⊥).twist (k • (M.𝔹 i).h)

namespace Weak.Trails
variable (h : M.Trails k X Z η) (long : IsLong r k N) (pos : 0 < η)
include h long pos

theorem exists_values (j : Fin (r + 1)) : ∃ x, D.HasValues (N * η) (M.polarisationTwist Z (k + j)) x := by
  obtain ⟨ρ⟩ := (long.out (M.twisted (k + j))).1
  have flawed : (M.twisted (k + j)).KoszulHomologyLE (fun i => (Z i).twisted _) (fun i => (⊥ : Part (M.V i)).twisted _) η :=
    M.flawed_twisted (h.late.mono fun i l n m => (l (n + (k + j)) (by have := j.2; rw [mem_Icc] at m; rw [mem_Ioc]; omega)).1)
  obtain ⟨x, reads, -⟩ := D.exists_reads (R := R) ρ ((Steady.bot (M := M)).twisted (k + j)) (h.steady.2.twisted (k + j)) pos flawed
  exact ⟨x, (congrArg (fun V => D.Reads (R := R) (N * η) V x) (funext fun i => Part.mod_twisted (Z i) ⊥ ((k + j) • (M.𝔹 i).h))).mp reads, h.steady.2.onto_twist ⊥ (k + j)⟩

set_option maxHeartbeats 800000 in
theorem bracket (poly : D.IsPoly) {x : Fin (r + 1) → ι → ℝ} (values : ∀ j, D.HasValues (N * η) (M.polarisationTwist Z (k + j.1)) (x j)) (ρ : M.FiniteModuleReading (reach r)) (s : ℤˣ) :
    ∀ᶠ i in D.𝒰, |D.bracket (R := R) s (ρ.mod X ⊥) - (s : ℤ) * ∑ j, twistWeights r k j * x j i| ≤ twistCostConstant r k N * η := by
  obtain ⟨⟨σ⟩, y, short, near⟩ := And.intro (long.out M).2 (D.exists_reads ρ Steady.bot h.steady.1 pos h.flawed)
  obtain ⟨Q, deep, round⟩ := σ.rounds Steady.bot h.steady.1 pos h.flawed
  have both : M.Steady (X ⊓ Z) := fun i => (h.steady.1 i).both (h.steady.2 i) (M.weak i)
  have each (j : Fin (r + 1)) : ∀ᶠ i in D.𝒰, |D.t ((tw 𝔸 (R i) ((k + j) • D.h i)).obj (Q i)) - x j i| ≤ (|Scale.slack r| + 1) * (η + N * η) := by
    have le : reach r + (k + j) ≤ reach r + (k + r) := by have := j.2; omega
    have reads : D.Reads (R := R) (N * η) (fun i => ((X i).mod ⊥).twist ((k + j) • D.h i)) fun i => D.t ((tw 𝔸 (R i) ((k + j) • D.h i)).obj (Q i)) :=
      ⟨fun i => (σ.mod X ⊥ i).twist ((k + j) • D.h i), _, Scale.deep_twisted deep _, round.mono fun i l => ⟨l.1.twisted le, l.2.twisted (D.ample i) le, rfl⟩⟩
    have mem {n} (m : n ∈ Icc 1 (reach r)) : n + (k + j) ∈ Ioc k (k + r + N) := by have := j.2; have := long.le; simp at m ⊢; omega
    have inf {i} (U V : Part (M.V i)) (a) : gap (l := D.stage (R i) i) U (U ⊓ V) a = gap (l := D.stage (R i) i) U V a ∧
        gap (l := D.stage (R i) i) U (V ⊓ U) a = gap (l := D.stage (R i) i) U V a :=
      ⟨congrArg _ ((congrArg _ (inf_comm (U.row a) _)).trans (QuaternionForms.Gauge.inf_self ..)), congrArg _ (QuaternionForms.Gauge.inf_self ..)⟩
    replace reads := (reads.pull le_rfl (.of_forall (h.steady.1.casts_round (k + j)))).pull (W := M.polarisationTwist (X ⊓ Z) (k + j)) pos.le
      (h.late.mono fun i l => h.steady.1.casts_near both (fun _ => inf_le_left) fun n m => (inf ..).1.trans_le (l _ (mem m)).2.1)
    rw [zero_add] at reads
    exact Scale.HasValues.unique ⟨(values j).1.pull pos.le (h.late.mono fun i l => h.steady.2.casts_near both (fun _ => inf_le_right) fun n m => (inf ..).2.trans_le (l _ (mem m)).2.2),
      both.onto_twist ⊥ _⟩ reads (by positivity)
  have le : reach r ≤ reach r + (k + r) := le_self_add
  have first := Scale.HasValues.unique (x := (D.t <| Q ·)) (.mono ⟨⟨σ.mod X ⊥, Q, deep, round.mono fun i l => ⟨l.1.fewer le, l.2.fewer le, rfl⟩⟩, h.steady.1.isOnto ⊥⟩
    (le_add_of_nonneg_left pos.le)) (short.le (le_add_of_nonneg_left pos.le)) (by positivity)
  filter_upwards [eventually_all.2 each, first, near s η pos, round] with i each first near round
  obtain ⟨zero, diff⟩ := poly i round.2.has
  have sum : |D.t (Q i) - ∑ j, twistWeights r k j * x j i| ≤ (∑ j, |twistWeights r k j|) * ((|Scale.slack r| + 1) * (η + N * η)) := by
    rw [zero.symm.trans ((exists_weights r k).choose_spec _ diff), ← twistWeights_def, ← sum_sub_distrib, sum_mul]
    exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ => by rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_left (each j) (abs_nonneg _))
  rw [twistCostConstant_def]; rw [abs_le] at sum first near ⊢
  obtain rfl | rfl := Int.units_eq_one_or s <;> push_cast at near ⊢ <;> constructor <;> linarith only [sum.1, sum.2, first.1, first.2, near.1, near.2]

theorem bracket_mod (h' : M.Trails k Y Z' η) (poly : D.IsPoly) (le : X ≤ Y) (flawed : M.KoszulHomologyLE Y X η) {x y : Fin (r + 1) → ι → ℝ}
    (low : ∀ j, D.HasValues (N * η) (M.polarisationTwist Z (k + j.1)) (x j)) (high : ∀ j, D.HasValues (N * η) (M.polarisationTwist Z' (k + j.1)) (y j)) (ρ : M.FiniteModuleReading (reach r)) (s : ℤˣ) :
    ∀ᶠ i in D.𝒰, |D.bracket (R := R) s (ρ.mod Y X) - (s : ℤ) * ∑ j, twistWeights r k j * (y j i - x j i)| ≤ (2 * twistCostConstant r k N + 6 * reach r ^ 2 * N) * η := by
  filter_upwards [eventually_all.2 (h.bracket long pos poly low ρ), eventually_all.2 (h'.bracket long pos poly high ρ)] with i a b
  have add (s) := ρ.add (D.extends_bracket R s).1 Steady.bot h.steady.1 h'.steady.1 (fun _ _ => bot_le) le
  have close := D.close ρ h.steady.1 h'.steady.1 pos flawed
  have : (0 : ℝ) ≤ reach r ^ 2 * N * η := by positivity
  simp only [mul_sub, sum_sub_distrib, abs_le] at a b close ⊢
  have a' := a (-1); have b' := b (-1); specialize a 1; specialize b 1
  obtain rfl | rfl := Int.units_eq_one_or s <;> push_cast at a b a' b' ⊢ <;> constructor <;> linarith [add 1, add (-1)]

end Weak.Trails
end FormsAsCovers.Summit.Generic
