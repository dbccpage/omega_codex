import Gln.GaussianModel.SteinbergForms.FilledFibre.FractionOperators.FractionConstruction

noncomputable section
namespace SteinbergForms.Filling.Stage.FractionConstructionData
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Set
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop
variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] {ε δ μ : ℝ} {S Z : Set Site} {X α : Type} [Finite α] {J t : X → Bop K}
  {g : Equiv.Perm Site} (κ : FractionConstructionData S Z g J t μ δ ε) (pμ : 0 < μ)
include pμ

theorem len_frac_le {v a : Bop K} (d : Deep 0 v) (o : a.On Zᶜ) (x θ) : μ * (κ.frac v x a).len θ ≤ a.len (θ + δ) := by
  grw [frac_apply, κ.small.len_form_le, d.len_mul_right (θ := θ + δ) (t := θ + δ), κ.len_cut (κ.free_copy o), len_perm]
  linear_combination a.len (θ + δ) * κ.size_mul

variable (pε : 0 < ε) {x : α → X} {a : α → Bop K} (o : ∀ j, (a j).On Zᶜ) (e : ∀ j, J (x j) * a j = a j)
include pε o e

theorem exists_len {θ : α → ℝ} (d : ∀ j, Deep 0 (a j)) (p : ∀ j, 0 < θ j) :
    ∃ v : Bop K, v.On Sᶜ ∧ Deep 0 v ∧ ∀ j, (a j).len (θ j) ≤ μ * ((κ.frac v (x j) (a j)).len (θ j) + (2 * θ j + δ) * ε) := by
  have pc : 0 < κ.cut.rank := κ.cut.rank_nonneg.lt_of_ne' fun z => by simpa [z] using κ.size_mul
  obtain ⟨v, ov, dv, u, h⟩ := exists_section (q := fun j => κ.cut * g • a j) κ.left (fun j => κ.off_cut.mul (κ.off_copy (o j)))
    (κ.small.on_unit.mono κ.disjoint.subset_compl_left) κ.small.proj (fun j => κ.proj_cut.deep.mul ((d j).perm g))
    (fun j => by grw [κ.on_cut.rank_mul (κ.free_copy (o j)) disjoint_compl_right, rank_perm, ← e, rank_mul_le_left, κ.rank_jets, rank_cut]) p
    (show 0 < ε * (κ.cut.rank * μ) by positivity)
  refine ⟨v, ov, dv, fun j => ?_⟩
  have l := κ.small.le_len_form κ.copies (x := x j) (a := κ.cut * g • a j * v) (by rw [← mul_assoc, κ.cut_mul (κ.off (κ.on_jets _)), e]) (by rw [mul_assoc, u])
    ((κ.proj_cut.deep.mul ((d j).perm g) le_rfl).mul dv) (p j).le
  replace h := h j; rw [κ.len_cut (κ.free_copy (o j)), len_perm] at h; rw [← frac_apply, rank_cut] at l
  linear_combination (μ * κ.size) * h + μ * l + (μ * (2 * θ j + δ) * ε - (a j).len (θ j)) * κ.size_mul

theorem exists_count {η C : ℝ} (p : 0 < η) (c : 0 ≤ C) (d : ∀ j, Deep (-C) (a j)) (l : δ ≤ η) (k : δ + (6 * η + 2 * C + δ) * ε ≤ η * η) :
    ∃ v : Bop K, v.On Sᶜ ∧ Deep 0 v ∧ ∀ j, (a j).count η ≤ μ * ((κ.frac v (x j) (a j)).count (3 * η) + η) := by
  have shift (a : Bop K) (t) : ((power K C).1 * a).len (t + C) = a.len t :=
    le_antisymm ((Deep.power C).len_mul_left a) (by simpa using (Deep.power_inv C).len_mul_left (θ := t) (t := t + C) ((power K C).1 * a))
  obtain ⟨v, ov, dv, h⟩ := κ.exists_len (x := x) (θ := fun _ => 3 * η + C) pμ pε (fun j => (on_power _ C).mul (o j))
    (fun j => by rw [← ((on_power ∅ C).central (J (x j))).left_comm, e]) (fun j => (Deep.power C).mul (d j)) fun _ => by positivity
  refine ⟨v, ov, dv, fun j => le_of_mul_le_mul_left ?_ p⟩
  replace h := h j; rw [← κ.mul_frac _ _ _ (on_power ..), shift, shift] at h
  have r : (a j).count η ≤ μ := by grw [count_le_rank, ← e, rank_mul_le_left, κ.rank_jets]
  have n := κ.plain.nonneg
  linarith [κ.len_frac_le pμ dv (o j) (x j) (2 * η), ((a j).len_sub_len_mem (show 2 * η + δ ≤ 3 * η by linarith)).1, mul_le_mul_of_nonneg_left r n,
    mul_le_mul_of_nonneg_left ((κ.frac v (x j) (a j)).len_sub_len_mem (show 2 * η ≤ 3 * η by linarith)).2 pμ.le, mul_le_mul_of_nonneg_left k pμ.le,
    mul_le_mul_of_nonneg_left ((a j).count_mono (show η ≤ 2 * η + δ by linarith)) (sub_nonneg.2 l)]

end SteinbergForms.Filling.Stage.FractionConstructionData
