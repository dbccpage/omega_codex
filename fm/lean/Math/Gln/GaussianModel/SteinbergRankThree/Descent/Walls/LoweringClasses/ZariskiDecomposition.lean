import Gln.GaussianModel.RankTwo.Descent.Classes.Order

noncomputable section
namespace SteinbergRankThree.Descent
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms RankTwoForms.Surf RankTwoForms.Descent Filter Topology
open scoped RealInnerProductSpace

theorem exists_min_of_midpoints {M : Type*} [MetricSpace M] [CompleteSpace M] {s : Set M} {f : M → ℝ} {C : ℝ} (closed : IsClosed s) (ne : s.Nonempty)
    (c : Continuous f) (b : BddBelow (f '' s)) (C0 : 0 ≤ C) (h : ∀ x ∈ s, ∀ y ∈ s, ∃ z ∈ s, dist x y ^ 2 ≤ C * (f x + f y - 2 * f z)) :
    ∃ x ∈ s, ∀ y ∈ s, f x ≤ f y := by
  obtain ⟨u, -, t, m⟩ := exists_seq_tendsto_sInf (ne.image f) b
  choose x m e using m
  have low y (m : y ∈ s) := csInf_le b ⟨y, m, rfl⟩
  have : CauchySeq x := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0, ← prod_atTop_atTop_eq]
    refine squeeze_zero (g := fun p => √(C * (u p.1 + u p.2 - 2 * sInf (f '' s)))) (fun _ => dist_nonneg) (fun p => Real.le_sqrt_of_sq_le ?_) ?_
    · obtain ⟨z, w, l⟩ := h _ (m p.1) _ (m p.2)
      grw [l, e, e, low z w]
    · simpa [two_mul] using ((((t.comp tendsto_fst).add (t.comp tendsto_snd)).sub_const (2 * sInf (f '' s))).const_mul C).sqrt
  obtain ⟨z, l⟩ := cauchySeq_tendsto_of_complete this
  exact ⟨z, closed.mem_of_tendsto l (.of_forall m), tendsto_nhds_unique (((c.tendsto z).comp l).congr e) t ▸ low⟩

variable {k : Lin} [Tensor k] [Complete k] {S : Surf k} {α γ : S.SystemClass₂}

theorem nef_of_effective (h : ∀ ξ, 0 ≼ ξ → 0 ≤ dot α ξ) : Nef α := by
  by_contra no
  obtain ⟨φ, u, lt, gt⟩ := geometric_hahn_banach_point_closed convex_nef isClosed_nef no
  obtain ⟨β, eq⟩ : ∃ β, ∀ γ, φ γ = dot γ β := by
    refine ⟨(![φ (![0, 1], 0), φ (![1, 0], 0)], (-1 / 2 : ℝ) • (InnerProductSpace.toDual ℝ _).symm (φ ∘L .inr ..)), fun γ => ?_⟩
    nth_rw 1 [show γ = γ.1 0 • (![1, 0], 0) + γ.1 1 • (![0, 1], 0) + (0, γ.2) by simp [Prod.ext_iff, funext_iff]]
    simp only [map_add, map_smul]
    simp [dot, real_inner_smul_left, real_inner_comm _ γ.2]
    ring
  have u0 : u < 0 := by simpa using gt 0 Nef.zero
  have : 0 ≼ β := le_of_dot_le fun γ n => le_of_forall_nat_mul (s := -u) fun m => by simpa [eq] using (gt _ (n.smul m.cast_nonneg)).le
  exact (lt.trans u0).not_ge (eq α ▸ h β this)

theorem exists_norm_sq_le (p : 0 < dot γ γ) : ∃ C ≥ 0, ∀ x, ‖x‖ ^ 2 ≤ C * (2 * dot γ x ^ 2 - dot γ γ * dot x x) := by
  set g := dot γ γ with hg
  let M := 32 * ‖γ‖ ^ 2 + 4 * g
  have M0 : 0 < M := by positivity
  refine ⟨M / g ^ 2, by positivity, fun x => ?_⟩
  let y : S.SystemClass₂ := (![x.1 1, x.1 0], -x.2)
  have n : ‖y‖ ≤ ‖x‖ := max_le_max ((pi_norm_le_iff_of_nonempty _).2 fun i => by fin_cases i <;> exact norm_le_pi_norm x.1 _) (norm_neg _).le
  have big : ‖x‖ ^ 2 ≤ dot y x := by
    rw [show dot y x = x.1 1 ^ 2 + x.1 0 ^ 2 + 2 * ‖x.2‖ ^ 2 by simp [dot, y, sq], ← Real.le_sqrt (norm_nonneg _) (by positivity)]
    refine max_le ((pi_norm_le_iff_of_nonempty _).2 (Fin.forall_fin_two.2 ⟨Real.abs_le_sqrt ?_, Real.abs_le_sqrt ?_⟩)) (Real.le_sqrt_of_sq_le ?_) <;> nlinarith
  have a : dot γ y ^ 2 ≤ (4 * (‖γ‖ * ‖x‖)) ^ 2 := by grw [← sq_abs, abs_dot_le, n]
  have b : -dot y y ≤ 4 * (‖x‖ * ‖x‖) := by grw [neg_le_abs, abs_dot_le]; gcongr
  have q : 2 * dot γ y ^ 2 - g * dot y y ≤ M * ‖x‖ ^ 2 := by simp only [M]; nlinarith
  have h := hodge p.le (g • y + M • x)
  simp only [dot_add_left, dot_add_right, dot_smul_left, dot_smul_right, ← hg, dot_comm x y] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), ← mul_le_mul_iff_right₀ M0]
  linarith [sq_nonneg (g * dot γ y - M * dot γ x), mul_le_mul_of_nonneg_left q (sq_nonneg g), mul_le_mul_of_nonneg_left big (by positivity : 0 ≤ g ^ 2 * M)]

theorem zariski (d : 0 ≤ γ.1) (p : 0 ≤ dot γ γ) : ∃ β, Nef β ∧ β ≼ γ ∧ dot γ γ ≤ dot β β := by
  have pos {η} (n : Nef η) : 0 ≤ dot γ η := by
    have := le_of_abs_le (abs_inner_le d n.fst_nonneg p (n.dot_nonneg n))
    unfold dot; linarith
  obtain z | p := p.eq_or_lt
  · exact ⟨0, .zero, le_of_dot_le fun η n => by simpa [dot_comm] using pos n, by simp [← z]⟩
  obtain ⟨C, C0, norm⟩ := exists_norm_sq_le p
  have hodge := hodge p.le
  have deg : 0 < dot γ (1, 0) := by
    rw [dot_self] at p
    simpa using show 0 < γ.1 1 + γ.1 0 by nlinarith [show 0 ≤ γ.1 0 from d 0, show 0 ≤ γ.1 1 from d 1, sq_nonneg ‖γ.2‖]
  generalize dot γ γ = g at *
  obtain ⟨β, n, min⟩ := exists_min_of_midpoints (f := fun β => 2 * dot γ β ^ 2 - g * dot β β - 2 * g * dot γ β) (C := 2 * C) isClosed_nef ⟨0, Nef.zero⟩
    (by fun_prop) ⟨-g ^ 2, Set.forall_mem_image.2 fun β _ => by linarith [hodge β, sq_nonneg (dot γ β - g)]⟩ (by positivity)
    fun x a y b => ⟨(2⁻¹ : ℝ) • (x + y), (Nef.add a b).smul (by norm_num), by
      grw [dist_eq_norm, norm]
      simp only [dot_add_left, dot_add_right, dot_sub_left, dot_sub_right, dot_smul_left, dot_smul_right]; linarith⟩
  have n : Nef β := n
  have key {η} (h : Nef (β + η)) : g * dot η β ≤ (2 * dot γ β - g) * dot γ η := by
    refine ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) (f := fun t => (2 * dot γ β - g) * dot γ η + t * (dot γ η ^ 2 - g * dot η η / 2))
      (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))) ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t m
    have := min _ (convex_nef.add_smul_mem n h (Set.Ioo_subset_Icc_self m))
    simp only [dot_add_left, dot_add_right, dot_smul_left, dot_smul_right, dot_comm β η] at this
    exact le_of_mul_le_mul_left (by linarith) m.1
  have eq := key (η := -β) (by simp)
  simp only [dot_neg_left, dot_neg_right] at eq
  have H := S.nef_rulings zero_le_one
  have s0 : 0 < dot γ β := by nlinarith [key (n.add H), mul_nonneg p.le (H.dot_nonneg n), mul_pos p deg]
  have own := key (n.add n)
  have t0 : 0 < 2 * dot γ β - g := by
    by_contra! l
    have a : dot (1, 0) β ≤ 0 := by nlinarith [key (n.add H)]
    obtain rfl : β = 0 := norm_le_zero_iff.1 (n.norm_le.trans (by simpa [add_comm] using a))
    simp at s0
  refine ⟨(g / (2 * dot γ β - g)) • β, n.smul (by positivity), le_of_dot_le fun η m => ?_, ?_⟩
  · rw [dot_smul_right, div_mul_eq_mul_div, div_le_iff₀' t0, dot_comm η γ]
    exact key (n.add m)
  · have : dot γ β ≤ g := by nlinarith [hodge β]
    simp only [dot_smul_left, dot_smul_right]
    field_simp
    nlinarith

end SteinbergRankThree.Descent
