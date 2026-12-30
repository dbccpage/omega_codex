import Gln.GaussianModel.SteinbergForms.Leaf.Affinoid.AlgebraicModels
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Analytic.Cauchy

noncomputable section

namespace SteinbergForms.Leaf.Rigid

open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl Coef)
open Filter
open scoped NNReal Topology
open SteinbergRankThree.Half (Sums cauchy_of_sums sums_C sums_X)
open MvPowerSeries (coeff)

variable [SteinbergRankThree.Datum] {ι : Type} [Fintype ι] {𝕜 : Coef} {r B : ℝ≥0} {F G : MvPowerSeries ι Cl} {x : ι → Cl} {u v : Cl}

theorem sums_sub (h : Sums F x u) (k : Sums G x v) : Sums (F - G) x (u - v) := by simpa only [Sums, map_sub, sub_mul] using HasSum.sub h k

theorem le_of_sums (h : Sums F x u) (l : ‖x‖₊ ≤ r) (k : ∀ α, ‖coeff α F‖₊ * r ^ α.degree ≤ B) : ‖u‖₊ ≤ B :=
  SteinbergRankThree.Half.nnnorm_le_of_hasSum h fun α => (SteinbergRankThree.Half.nnnorm_monomial_le (pi_nnnorm_le_iff.1 l) _ α).trans (k α)

theorem coeff_le {f : (ι → Cl) → Cl} (h : ∀ x, ‖x‖₊ ≤ r → Sums F x (f x)) (k : ∀ x, ‖x‖₊ ≤ r → ‖f x‖₊ ≤ B) (α) : ‖coeff α F‖₊ * r ^ α.degree ≤ B :=
  cauchy_of_sums (fun x l => ⟨_, h x (pi_nnnorm_le_iff.2 l), k x (pi_nnnorm_le_iff.2 l)⟩) α

variable (ι 𝕜 r) in
def series : Subalgebra 𝕜.int ((ι → Cl) → Cl) where
  carrier := {f | ∃ F, (∀ α, coeff α F ∈ 𝕜) ∧ ∀ x, ‖x‖₊ ≤ r → Sums F x (f x)}
  add_mem' := fun ⟨F, a, h⟩ ⟨G, b, k⟩ => ⟨F + G, fun α => add_mem (a α) (b α), fun x l => (h x l).add (k x l)⟩
  mul_mem' := fun ⟨F, a, h⟩ ⟨G, b, k⟩ => ⟨F * G, fun α => by classical rw [MvPowerSeries.coeff_mul]; exact sum_mem fun _ _ => mul_mem (a _) (b _), fun x l => (h x l).mul (k x l)⟩
  algebraMap_mem' c := ⟨.C c.1, fun α => by classical rw [MvPowerSeries.coeff_C]; split; exacts [c.2.1, zero_mem _], fun _ _ => sums_C _⟩

theorem const_series (h : u ∈ 𝕜) : (fun _ => u) ∈ series ι 𝕜 r := ⟨.C u, fun α => by classical rw [MvPowerSeries.coeff_C]; split; exacts [h, zero_mem _], fun _ _ => sums_C _⟩

theorem apply_series (i) : (· i) ∈ series ι 𝕜 r := ⟨.X i, fun α => by classical rw [MvPowerSeries.coeff_X]; split <;> simp, fun _ _ => sums_X _⟩

theorem hull_series (p : 0 < r) : hull {x | ‖x‖₊ ≤ r} (series ι 𝕜 r) ≤ series ι 𝕜 r := fun f m => by
  choose g i l using fun k => (near_mono (frac_le le_rfl (const_series (by simp))) m).2 _ (pow_pos inv_ell_pos k)
  choose G a b using i
  have C (α) {j k} (o : j ≤ k) : ‖coeff α (G k) - coeff α (G j)‖₊ * r ^ α.degree ≤ (ℓ : ℝ≥0)⁻¹ ^ j := coeff_le (fun x m => sums_sub (b k x m) (b j x m))
    (fun x m => tri (flip_le ((l k x m).trans (pow_le_pow_right_of_le_one' inv_ell_lt.le o))) (l j x m)) α
  choose F m t using fun α => cauchySeq_tendsto_of_isComplete (u := fun k => coeff α (G k))
    (have : FiniteDimensional ℚ_[ℓ] 𝕜.field.toSubmodule := 𝕜.finite; 𝕜.field.toSubmodule.complete_of_finiteDimensional) (a · α) <|
    cauchySeq_of_le_geometric (ℓ : ℝ≥0)⁻¹ (r ^ α.degree)⁻¹ inv_ell_lt fun k => by
      rw [dist_eq_norm', le_inv_mul_iff₀' (by positivity)]; exact C α k.le_succ
  refine ⟨F, m, fun x m => Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p => ?_⟩
  lift ε to ℝ≥0 using p.le
  obtain ⟨k, o⟩ := NNReal.exists_pow_lt_of_lt_one p inv_ell_lt
  refine ((b k x m).eventually (Metric.closedBall_mem_nhds _ p)).mono fun s h => mem_closedBall_iff_norm.2 <|
    tri (tri ?_ (mem_closedBall_iff_norm.1 h)) (flip_le ((l k x m).trans o.le))
  rw [← Finset.sum_sub_distrib]; refine IsUltrametricDist.nnnorm_sum_le_of_forall_le fun α _ => ?_
  grw [← sub_mul, SteinbergRankThree.Half.nnnorm_monomial_le (pi_nnnorm_le_iff.1 m), ← o]
  exact le_of_tendsto (((t α).sub_const _).nnnorm.mul_const _) ((eventually_ge_atTop k).mono fun _ => C α)

variable (ι) in
theorem model_disc (p : u ≠ 0) : Model {x : ι → Cl | ‖x‖₊ ≤ ‖u‖₊} (Algebra.adjoin 𝕜.int (.range fun i x => x i / u)) := by
  refine ⟨⟨Subalgebra.fg_def.2 ⟨_, Set.toFinite _, rfl⟩, fun φ b _ => ?_⟩, Algebra.adjoin_le (Set.range_subset_iff.2 fun i x m => ?_)⟩
  · refine ⟨fun i => φ ⟨_, Algebra.subset_adjoin ⟨i, rfl⟩⟩ * u, pi_nnnorm_le_iff.2 fun i => by grw [nnnorm_mul, b, one_mul], DFunLike.congr_fun (AlgHom.adjoin_ext (φ₂ := ev _ _) ?_)⟩
    rintro _ ⟨i, rfl⟩; simp [p]
  · exact (nnnorm_div ..).trans_le (div_le_one_of_le₀ (pi_nnnorm_le_iff.1 m i) zero_le)

end SteinbergForms.Leaf.Rigid
