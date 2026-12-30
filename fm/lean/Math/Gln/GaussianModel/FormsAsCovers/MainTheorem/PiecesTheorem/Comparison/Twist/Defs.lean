import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.TestFunctional.DirectSum
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.MeanTests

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
  {A : Rich 𝔸} {η δ : ℝ} (D : Scale ι A) {R : ι → Type} [∀ i, Ring (R i)] [∀ i, Algebra ℚ (R i)] [∀ i, BigLength (R i)] {V : ∀ i, GrMod 𝒜 (ModuleCat.{0} (R i))} {x y : ι → ℝ}

namespace Scale

def IsPoly : Prop := ∀ i ⦃R : Type⦄ [Ring R] [Algebra ℚ R] [BigLength R] ⦃E : 𝔸.Mod R⦄, (D.κ i).Has (D.h i) E →
  letI f (j : ℕ) := D.t ((tw 𝔸 R (j • D.h i)).obj E); f 0 = D.t E ∧ (fwdDiff 1)^[r + 1] f = 0

variable (η V x) in
structure HasValues : Prop where
  reads : D.Reads η V x
  onto (i : ι) : IsOnto (V i) (D.κ i) (D.h i) (reach r)

variable {D}

theorem Reads.le (h : D.Reads η V x) (l : η ≤ δ) : D.Reads δ V x := Exists.imp (fun _ => .imp fun _ => And.imp_right fun k => Eventually.mono k fun _ ⟨c, n, e⟩ =>
  ⟨⟨c.1, c.2.imp fun _ k n m => (k n m).trans l⟩, ⟨n.has, n.roof.mono l, fun j m => (n.irreg j m).trans l⟩, e⟩) h

theorem HasValues.mono (h : D.HasValues η V x) (l : η ≤ δ) : D.HasValues δ V x := ⟨h.1.le l, h.2⟩

theorem HasValues.exists_isRead (h : D.HasValues η V x) {ν : ℝ → ℝ} (lim : Tendsto ν (𝓝[>] 0) (𝓝 0)) : ∃ (ω : ι → ℝ → ℝ) (Q : ∀ i, 𝔸.Mod (R i)), IsModulus D.𝒰 ω ∧
    (∀ i, ∀ θ ∈ Set.Icc 0 1, ν θ ≤ ω i θ) ∧ ∀ᶠ i in D.𝒰, Fibres.Finer.IsRead (D.κ i) (D.h i) (ω i) (V i) (Q i) η ∧ D.t (Q i) = x i := by
  obtain ⟨M, Q, deep, near⟩ := h.1
  replace lim : Tendsto (|ν ·|) (𝓝[>] 0) (𝓝 0) := by simpa using lim.abs
  refine ⟨_, Q, deep.modulus.add (η' := fun _ θ => |ν θ|) ⟨fun _ _ _ => abs_nonneg _, fun ε p => (lim.eventually_le_const p).mono fun _ l => .of_forall fun _ => l⟩,
    fun i θ m => le_add_of_nonneg_of_le (Kind.gauge_nonneg m.1) (le_abs_self _), near.mono fun i ⟨c, n, e⟩ => ⟨⟨h.2 i, ⟨_, c, n⟩, fun _ _ => le_add_of_nonneg_right (abs_nonneg _), ?_⟩, e⟩⟩
  simpa using! (n.has.thick.add ((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const (size (D.h i) (Q i)))).add lim

theorem HasValues.unique [HasStandard 𝔸] (h : D.HasValues η V x) (k : D.Reads η V y) (pos : 0 < η) : ∀ᶠ i in D.𝒰, |y i - x i| ≤ (|slack r| + 1) * η := by
  refine (k.same (c := 1) (c' := 1) h.1 pos.le pos (.of_forall fun i => by simpa using h.2 i) ?_).mono fun i l => ?_
  · obtain ⟨_, _, -, near⟩ := k
    refine near.mono fun i c α β _ _ a b s _ => ⟨_, ?_, one_mul _, one_mul _⟩
    refine ne_top_of_le_ne_top ((ENNReal.sum_ne_top (s := univ)).2 fun j _ => (elen_eq_top_bot _).symm.trans_ne (c.1.finite (b j).2)) ((QuaternionForms.Gauge.mono _ le_top le_rfl).trans ?_)
    rw [← Submodule.pi_top .univ, ← Submodule.pi_univ_bot]; exact (QuaternionForms.Gauge.pi ..).le
  grw [add_one_mul, ← le_abs_self (slack r)]; simpa using l

end FormsAsCovers.Summit.Generic.Scale
