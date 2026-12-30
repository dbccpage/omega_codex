import Gln.GaussianModel.SteinbergForms.HodgeMetric.FiniteDegreeVote.Sections
import Gln.GaussianModel.SteinbergRankThree.Adic.Douglas
import Gln.GaussianModel.RankTwo.Foundations.Weights.Basic

noncomputable section

namespace SteinbergForms.HodgeMetricFramesVote
open GaussianFoundations Maass RankTwoForms Filling Filter Topology Lin.Sub
open SteinbergRankThree (Bop)

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {P : Type} (Y : Fibre n K) {ε δ θ θ' : ℝ} {𝓖 𝓗 : Filter Y.Pt}

set_option linter.unusedSectionVars false

theorem mean_le_add {f g : Y.Pt → ℝ} (h : ∀ᶠ y in Y.gauss.mean.ae, f y ≤ g y + ε) (a : Bdd f := by fun_prop) (b : Bdd g := by fun_prop) :
    Y.gauss.mean f ≤ Y.gauss.mean g + ε := (Y.gauss.mean.mono_ae (g := (g · + ε)) h a).trans (by simp)

@[fun_prop] theorem bdd_rank (c : P → Bop K) : Bdd fun y => (c y).rank := .rk _

theorem mean_rank_mul {c e : Y.Pt → Bop K} (h : 1 - ε ≤ Y.gauss.mean fun y => (c y).rank) (k : 1 - δ ≤ Y.gauss.mean fun y => (e y).rank) :
    1 - (ε + δ) ≤ Y.gauss.mean fun y => ((c * e) y).rank := by
  have := mean_le_add Y (ε := 1) (f := fun y => (c y).rank + (e y).rank) (g := fun y => ((c * e) y).rank) <| .of_forall fun y => by
    rw [Pi.mul_apply]; linarith [Bop.le_rank_mul (c y) (e y)]
  rw [Weight.map_add] at this; linarith

def Likely (θ : ℝ) (𝓖 : Filter Y.Pt) : Prop := ∀ s ∈ 𝓖, ∀ D : Filling.Divisor n, D.Ample → ∀ δ > 0, ∃ c ∈ Y.forms D,
  (1 - θ ≤ Y.gauss.mean fun y => (c y).rank) ∧ ∃ ρ, Bdd ρ ∧ (∀ y, 0 ≤ ρ y) ∧ Y.gauss.mean ρ ≤ δ ∧ ∀ᶠ y in Y.gauss.mean.ae, y ∉ s → (c y).rank ≤ ρ y

namespace Likely
variable {Y} (h : Likely Y θ 𝓖)
include h

theorem mono (l : θ ≤ θ') : Likely Y θ' 𝓖 := fun s m D d δ p => have ⟨c, m, r, z⟩ := h s m D d δ p; ⟨c, m, by linarith, z⟩

theorem inf (k : Likely Y θ' 𝓗) : Likely Y (θ + θ') (𝓖 ⊓ 𝓗) := by
  rintro _ ⟨s, a, t, b, rfl⟩ D d δ p
  obtain ⟨c, m, r, ρ, _, pos, l, z⟩ := h s a _ (d.smul one_half_pos) _ (half_pos p)
  obtain ⟨c', m', r', ρ', _, pos', l', z'⟩ := k t b _ (d.smul one_half_pos) _ (half_pos p)
  refine ⟨_, Y.mul_mem' m m' (by module), mean_rank_mul Y r r', fun y => ρ y + ρ' y, by fun_prop, fun y => add_nonneg (pos y) (pos' y),
    by rw [Weight.map_add]; linarith, ?_⟩
  filter_upwards [z, z'] with y z z' out
  obtain o | o := not_and_or.1 out
  · exact le_add_of_le_of_nonneg ((rk_mono ((Bop.range_mul ..).trans_le (Lin.Map.image_mono _ le_top))).trans (z o)) (pos' y)
  · exact le_add_of_nonneg_of_le (pos y) (((congrArg rk (Bop.range_mul ..)).trans_le (Lin.Map.rk_image_le ..)).trans (z' o))

theorem ae : Likely Y θ (𝓖 ⊓ Y.gauss.mean.ae) := by
  rintro _ ⟨s, a, t, b, rfl⟩ D d δ p
  obtain ⟨c, m, r, ρ, bdd, pos, l, z⟩ := h s a D d δ p
  exact ⟨c, m, r, ρ, bdd, pos, l, by filter_upwards [z, b] with y z b out using z fun a => out ⟨a, b⟩⟩

theorem mean_le {f g : Y.Pt → ℝ} (l : ∀ᶠ y in 𝓖, f y ≤ g y) (k : ∀ y, f y ≤ g y + 1) (a : Bdd f := by fun_prop) (b : Bdd g := by fun_prop) :
    Y.gauss.mean f ≤ Y.gauss.mean g + θ := le_of_forall_pos_le_add fun δ p => by
  obtain ⟨c, -, r, ρ, _, pos, l, z⟩ := h _ l _ Divisor.ample_std δ p
  have := mean_le_add Y (f := fun y => f y + (c y).rank) (g := fun y => g y + ρ y) (ε := 1) <| z.mono fun y z => by
    by_cases e : f y ≤ g y
    exacts [by linarith [pos y, (c y).rank_le_one], by linarith [z e, k y]]
  rw [Weight.map_add, Weight.map_add] at this; linarith

end SteinbergForms.HodgeMetricFramesVote.Likely
