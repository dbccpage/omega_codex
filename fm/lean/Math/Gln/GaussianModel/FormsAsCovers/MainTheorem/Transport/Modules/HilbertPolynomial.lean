import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.Modules.AmpleDegreeAxes

noncomputable section
namespace FormsAsCovers.Summit.Transport
open RamanujanBound RamanujanBound.Axes RamanujanBound.Hilbert FormsAsCovers.Language Finset Filter Grand Grand.GradedComplexes

variable {G : Type} [AddCommGroup G]

theorem diff_pow_mem {J : Ideal (AddMonoidAlgebra ℝ G)} (u : Unipotent J) {g : G} {n N : ℕ} (pos : (N : ℝ) ≠ 0) (m : diff (N • g) ^ n ∈ J) : diff g ^ n ∈ J := by
  obtain ⟨k, z⟩ := u.nil g
  have e (N : ℕ) : Ideal.Quotient.mk J (diff (N • g)) = Ideal.Quotient.mk J (.single g 1) ^ N - 1 := by
    rw [← map_pow, AddMonoidAlgebra.single_pow, one_pow]; exact map_sub ..
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_pow] at m ⊢
  rw [e, ← geom_sum_mul, mul_pow] at m
  rw [← one_nsmul g, e, pow_one]
  generalize Ideal.Quotient.mk J (.single g 1) = x at z m
  have nil : IsNilpotent (∑ i ∈ range N, (x ^ i - 1)) := ⟨k, zero_dvd_iff.1 (z ▸ pow_dvd_pow_of_dvd (dvd_sum fun i _ => sub_one_dvd_pow_sub_one x i) k)⟩
  have : IsUnit (∑ i ∈ range N, x ^ i) := by simpa using nil.isUnit_add_right_of_commute (pos.isUnit.map (algebraMap ℝ _)) (.all ..)
  exact (this.pow n).mul_right_eq_zero.1 m

theorem polyFun_ext_range [DecidableEq G] [Module ℝ G] {B S : Type} [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} {𝔸 : Axes 𝒜 r}
    {A : Rich 𝔸} {h : G} (am : IsAmple A h) {p q : PolyFun G} (e : ∀ a, Dom A h a → p a = q a) : p = q := PolyFun.ext fun g => by
  have u : Unipotent (ann ⇑(p - q)) := (p - q).2
  obtain ⟨n, m⟩ := u g
  obtain ⟨K, d⟩ := (am.eventually g).exists
  obtain ⟨N, big⟩ := exists_nat_gt (n * |K|)
  have pos : (0 : ℝ) < N := big.trans_le' (by positivity)
  have step : N • (N : ℝ)⁻¹ • g = g := by rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ pos.ne']
  have := shift_eq_sum_fwdDiff_iter ((N : ℝ)⁻¹ • g) (p - q) N 0
  rw [zero_add, step] at this
  refine sub_eq_zero.1 (this.trans (sum_eq_zero fun k _ => smul_eq_zero_of_right _ ?_))
  obtain l | l := le_total n k
  · have := mem_ann.1 (Ideal.pow_mem_of_pow_mem _ (diff_pow_mem u (g := (N : ℝ)⁻¹ • g) pos.ne' (step.symm ▸ m)) l)
    rw [iterate_eq]; exact congrFun this 0
  refine (fwdDiff_iter_eq_sum_shift ..).trans (sum_eq_zero fun i j => smul_eq_zero_of_right _ (sub_eq_zero.2 (e _ ?_)))
  refine (Dom.of_le am.nef (x := i / N * K) (y := 1) (mul_smul (i / N : ℝ) K h ▸ d.smul (x := i / N) (by positivity)) ?_).congr
  grw [div_mul_eq_mul_div, div_le_one pos, le_abs_self K, mem_range_succ_iff.1 j, l]; exact big.le

end FormsAsCovers.Summit.Transport
