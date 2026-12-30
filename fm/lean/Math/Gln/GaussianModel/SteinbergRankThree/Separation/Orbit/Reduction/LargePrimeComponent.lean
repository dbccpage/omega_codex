import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.ClassicalTheorems
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.LocalPlaces

namespace SteinbergRankThree.Separation.Orbit
open Filter Topology
open scoped MatrixGroups

variable [Datum] {I : Type*} {l : Filter I} {p : I → ℕ} [∀ i, Fact (p i).Prime] {s : ∀ i, Split ℚ_[p i]} (t : Tendsto p l atTop) (h : ∀ i, (s i).Integral)
include t h

theorem tendsto_single {m : ∀ i, M3 ℚ_[p i]} (b : ∀ i j k, ‖m i j k‖ ≤ 1) : Tendsto (fun i => (s i).single (m i)) l (𝓝 0) := by
  refine Addr.hasBasis_small.tendsto_right_iff.2 fun N n => (t.eventually_gt_atTop N).mono fun i g => ?_
  have : (s i).single (m i) ∈ Addr.lattice N := (h i N _).2 fun j k => (b i j k).trans
    (Padic.norm_natCast_eq_one_iff.2 (Nat.coprime_of_lt_prime n g Fact.out)).ge
  exact fun k => GaussianFoundations.Ideles.small_mono dvd_rfl (by positivity) (Addr.lattice_eq_small.subset this k)

theorem exists_commuting (g : Gt) : ∃ γ : I → Gt, Tendsto γ l (𝓝 g) ∧ ∀ i, Commute ((s i).mat (γ i).1.1) (Matrix.single 0 0 1) := by
  let d i : M3 ℚ_[p i] := 1 + ((s i).val (reducedNorm₂ g.1.1) - 1) • Matrix.single 0 0 1
  have det i : (d i).det = ((s i).mat g.1.1).det := by rw [Split.det_mat]; simp [d, Matrix.det_fin_three]
  let m i : SL(3, ℚ_[p i]) := ⟨(s i).mat g.1⁻¹.1 * d i, by rw [Matrix.det_mul, det, ← Matrix.det_mul, ← map_mul]; simp⟩
  refine ⟨fun i => g * G.toGt ((s i).sl (m i)), ?_, fun i => ?_⟩
  · suffices k : Tendsto (fun i => (s i).sl (m i)) l (𝓝 1) by simpa using ((G.isOpenEmbedding_toGt.continuous.tendsto 1).comp k).const_mul g
    have a := tendsto_single t h (m := fun _ => 1) fun i j k => by rw [Matrix.one_apply]; split_ifs <;> simp
    have b := tendsto_single t h (m := fun _ => Matrix.single 0 0 1) fun i j k => by rw [Matrix.single_apply]; split_ifs <;> simp
    rw [Approximation.isInducing_val.tendsto_nhds_iff]
    convert ((a.const_mul (g.1⁻¹.1 - 1)).add (b.const_mul ((reducedNorm₂ g.1.1 - 1) • g.1⁻¹.1))).const_add 1 using 2 with i
    · simp only [Function.comp_apply, Split.val_sl, Split.val_gl, Split.mul_single, ← map_add]
      congr 2
      show (s i).mat g.1⁻¹.1 * d i - 1 = _
      simp only [d, Split.mat_smul, map_sub, map_one, mul_add, mul_one, mul_smul_comm, smul_mul_assoc]; abel
    · simp
  · have : (s i).mat (g * G.toGt ((s i).sl (m i))).1.1 = d i := by
      show (s i).mat (g.1.1 * ((s i).gl (m i)).1) = _
      rw [map_mul, Split.mat_gl]; show _ * (_ * d i) = _
      rw [← mul_assoc, ← map_mul]; simp
    exact this ▸ (Commute.one_left _).add_left ((Commute.refl _).smul_left _)

end SteinbergRankThree.Separation.Orbit
