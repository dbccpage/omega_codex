import Gln.GaussianModel.SteinbergRankThree.Lamination.FrameRank.Defs
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Building.NormDistance

noncomputable section

namespace SteinbergRankThree.Lam

open Half Set Matrix
open scoped Pointwise NNReal

variable [Datum] {y z : Hs} {m : GL (Fin 3) ℚ_[ℓ]} {δ : Dˣ}

theorem nnnorm_form_smul (h : z ∈ region Hs 0) (m : GL (Fin 3) ℚ_[ℓ]) (a) : ‖(m • z).form a‖₊ = ‖a ᵥ* m.1‖₊ / ‖m.1 2‖₊ := by
  simp [Hs.form_smul, Hs.factor, mem_region_zero.1 h, div_eq_inv_mul]

theorem smul_mem_zero (a : y ∈ region Hs 0) (b : z ∈ region Hs 0) (h : m • y ∈ region Hs 0) : m • z ∈ region Hs 0 := by
  simpa only [mem_region_zero (z := m • _), nnnorm_form_smul a, nnnorm_form_smul b] using h

theorem mem_vertexGroup (h : z ∈ region Hs 0) : δ ∈ vertexGroup ↔ unitMat δ • z ∈ region Hs 0 := by
  refine MulAction.mem_stabilizer_set.trans ⟨fun k => (k z).2 h, fun k y => ⟨fun a => ?_, fun a => smul_mem_zero h a k⟩⟩
  simpa using smul_mem_zero (m := (unitMat δ)⁻¹) k a (by simpa)

theorem exists_nnnorm_eq (a : Fin 3 → ℚ_[ℓ]) : ∃ c : ℚ_[ℓ], ‖a‖₊ = ‖c‖₊ :=
  let ⟨i, _, e⟩ := Finset.exists_mem_eq_sup _ Finset.univ_nonempty fun i => ‖a i‖₊; ⟨a i, e⟩

theorem exists_nnnorm_form_smul (h : z ∈ region Hs 0) (m : GL (Fin 3) ℚ_[ℓ]) (a) : ∃ c : ℚ_[ℓ], ‖(m • z).form a‖₊ = ‖c‖₊ := by
  obtain ⟨⟨b, e⟩, c, f⟩ := And.intro (exists_nnnorm_eq (a ᵥ* m.1)) (exists_nnnorm_eq (m.1 2))
  exact ⟨b / c, by rw [nnnorm_form_smul h, e, f, nnnorm_div]⟩

theorem ell_le_height (h : z ∈ region Hs 0) (n : δ ∉ vertexGroup) : ℓ ≤ height (unitMat δ • z) := by
  contrapose! n
  have k {b c : ℚ_[ℓ]} (l : ‖b‖₊ ≤ height (unitMat δ • z) * ‖c‖₊) : ‖b‖₊ ≤ ‖c‖₊ := by
    obtain rfl | p := eq_or_ne c 0
    · simpa using l
    have : ‖b / c‖₊ < ℓ := lt_of_le_of_lt (by rwa [nnnorm_div, div_le_iff₀ (by simpa)]) n
    have := (Padic.norm_le_pow_iff_norm_lt_pow_add_one (b / c) 0).2 (by rw [zero_add, zpow_one]; exact this)
    rwa [zpow_zero, norm_div, div_le_one (by simpa)] at this
  refine (mem_vertexGroup h).2 (mem_region_zero.2 fun a => ?_)
  obtain ⟨⟨b, e⟩, c, f : ‖(unitMat δ • z).form a‖₊ = _⟩ := And.intro (exists_nnnorm_eq a) (exists_nnnorm_form_smul h (unitMat δ) a)
  have u := Hs.form_le_height (unitMat δ • z) a; have v := Hs.le_height_mul_form (unitMat δ • z) a
  rw [e, f] at u v ⊢; exact le_antisymm (k u) (k v)

theorem exists_finset_vertices (R) : ∃ Δ : Finset Dˣ, ∀ z ∈ region Hs R, z.IsVertex → ∃ δ ∈ Δ, unitMat δ • z ∈ region Hs 0 := by
  classical
  have p : (0 : ℝ≥0) < ℓ ^ R := pow_pos ell_pos R
  let M (d : D) : Fin 3 → Fin 3 → ℚ_[ℓ] := matL d
  obtain ⟨t, c⟩ := (isCompact_closedBall (0 : Fin 3 → Fin 3 → ℚ_[ℓ]) (ℓ ^ R : ℝ≥0)).elim_finite_subcover
    (fun d => Metric.ball (M d) ((ℓ ^ R)⁻¹ : ℝ≥0)) (fun _ => Metric.isOpen_ball)
    fun x _ => mem_iUnion.2 (DenseRange.exists_dist_lt (f := M) denseRange_matL x (inv_pos.2 p))
  refine ⟨t.preimage Units.val Units.val_injective.injOn, fun z r ⟨m, h⟩ => ?_⟩
  replace r := mem_region_iff_height.1 r
  obtain ⟨x, e⟩ : ∃ x : Fin 3 → Fin 3 → ℚ_[ℓ], ∀ a : Fin 3 → ℚ_[ℓ], ‖∑ i, a i • z.form (x i)‖₊ = ‖a‖₊ := by
    obtain ⟨b, e⟩ := exists_nnnorm_form_smul h m⁻¹ (m.1 2)
    rw [inv_smul_smul] at e
    refine ⟨fun i => b⁻¹ • m.1 i, fun a => ?_⟩
    simp [← mem_region_zero.1 h a, Hs.form_smul, Hs.factor, e, smul_comm (a _), ← Finset.smul_sum, nnnorm_smul, Hs.form_vecMul]
  have b : ‖x‖₊ ≤ ℓ ^ R := pi_nnnorm_le_iff.2 fun i => by
    have k : ‖z.form (x i)‖₊ = 1 := by simpa [Pi.nnnorm_single, Pi.single_apply] using e (Pi.single i 1)
    exact (Hs.le_height_mul_form z _).trans (by simpa [k])
  obtain ⟨d, i, l⟩ := mem_iUnion₂.1 (c (mem_closedBall_zero_iff.2 b))
  replace l : ‖M d - x‖₊ < (ℓ ^ R : ℝ≥0)⁻¹ := mem_ball_iff_norm'.1 l
  have k (a) : ‖z.form (a ᵥ* matL d)‖₊ = ‖a‖₊ := by
    obtain rfl | n := eq_or_ne a 0
    · simp
    have : ‖∑ i, a i • z.form ((M d - x) i)‖₊ < ‖a‖₊ := by
      refine (IsUltrametricDist.nnnorm_sum_le_of_forall_le (C := ‖a‖₊ * (ℓ ^ R * ‖M d - x‖₊)) fun i _ => ?_).trans_lt
        (mul_lt_of_lt_one_right (by simpa) (by rwa [← lt_inv_mul_iff₀ p, mul_one]))
      rw [nnnorm_smul]; exact mul_le_mul' (nnnorm_le_pi_nnnorm ..) ((Hs.form_le_height ..).trans (mul_le_mul' r (nnnorm_le_pi_nnnorm ..)))
    rw [← e] at this ⊢
    rw [← max_eq_right this.le, ← IsUltrametricDist.nnnorm_add_eq_max_of_nnnorm_ne_nnnorm this.ne]
    simp only [Hs.form_vecMul, Pi.sub_apply, map_sub, smul_sub, Finset.sum_sub_distrib, sub_add_cancel]; rfl
  have n : d ≠ 0 := by rintro rfl; simpa using k 1
  refine ⟨.mk0 d n, by simpa, mem_region_zero.2 fun a => ?_⟩
  have : ‖z.form (matL d 2)‖₊ = 1 := by simpa [Pi.nnnorm_single, Matrix.row] using k (Pi.single 2 1)
  simp [Hs.form_smul, Hs.factor, k, this]

end SteinbergRankThree.Lam
