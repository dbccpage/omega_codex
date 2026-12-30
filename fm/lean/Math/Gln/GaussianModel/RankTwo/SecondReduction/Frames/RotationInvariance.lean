import Gln.GaussianModel.RankTwo.Leaf.Heights.OrbitVanishing

noncomputable section
namespace RankTwoForms.Integers.Frames
open GaussianFoundations Maass Leaf Filter Topology Finset
open scoped BigOperators

variable {τ : Scale} {F : Lin} [Tensor F] {𝒜 : Leaf.Line τ F} {𝓕 : Functions 𝒜} {A : Pt → F.Sub Unit} {v : ℕ} {b c n M : ℝ}

theorem expect_rotate (f : Angle → ℝ) (d a : ℕ) : 𝔼 i ∈ range d, f (.spot d i + .spot d a) = 𝔼 i ∈ range d, f (.spot d i) := by
  simp only [← Angle.spot_add]
  induction a with
  | zero => simp
  | succ a ih =>
    have := (sum_range_succ' (fun i : ℕ => f (.spot d (i + a))) d).symm.trans (sum_range_succ _ d)
    rw [Angle.spot_add d, Angle.spot_self] at this
    simp only [← ih]; simp only [expect_eq_sum_div_card]
    congr 1; simpa [add_assoc, add_comm (1 : ℝ)] using this

theorem bounded_rotate (h : 𝒜.Bounded A v M c) (s : 𝓕.Size b A) (o : ∀ z, On 𝒜.sitesᶜ (A z)) (φ : Angle) : 𝒜.Bounded (fun z => A (z + (φ, 0))) v M c := fun η p => by
  classical
  obtain ⟨ω, w, small⟩ := exists_pos_mul_lt (half_pos p) M
  obtain ⟨δ, q, near⟩ := 𝓕.continuous s ω w
  have near := eventually_cofinite.1 (eventually_comap.1 near)
  filter_upwards [h _ (half_pos p), eventually_gt_atTop 0, Angle.tendsto_mesh.eventually_le_const q] with d h d0 close
  filter_upwards [h, self_mem_nhdsWithin] with ε ⟨Z, h⟩ (e : 0 < ε)
  refine ⟨Z ∪ near.toFinset, fun k α Γ l i out anti => ?_⟩
  simp only [mem_union, not_or, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at out
  have h := h k α Γ l i (fun j => (out j).1) anti
  let f (j θ) := exc (Γ j) (Γ (j + 1) ⊔ 𝒜.zeros v (α j) ε ⊔ (A (θ, α j)).pow (Fin v))
  have key (j) : 𝔼 i ∈ range d, f j (.spot d i + φ) ≤ (𝔼 i ∈ range d, f j (.spot d i)) + ε * ω := by
    rw [← expect_rotate (f j) d (Angle.index d φ), ← expect_const (nonempty_range_iff.2 d0.ne') (ε * ω), ← expect_add_distrib]
    refine expect_le_expect fun i _ => ?_
    have := (out j).2 (.spot d i + φ, α j) rfl _ ((norm_sub_rev ..).trans_le ((Angle.norm_sub_spot d0 φ).trans close))
    rw [Prod.mk_add_mk, add_zero, add_add_sub_cancel] at this
    refine (excess_triangle₄ ..).trans (add_le_add le_rfl ?_)
    grw [sup_assoc, sup_assoc, sup_comm (Γ _), sup_comm (Γ _), excess_sup_right_le, Base.excess_zeros_sup_pow_le_mul (o _) (o _) e.le, excess_le_dist₂, this]
  have key := sum_le_sum (s := range k) fun j _ => key j
  simp only [f, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, Prod.mk_add_mk, add_zero] at key ⊢
  nlinarith

theorem nearly_rotate (h : 𝓕.Nearly A n v M) (s : 𝓕.Size b A) (φ : Angle) : 𝓕.Nearly (fun z => A (z + (φ, 0))) n v M := fun c B t ⟨S, T, d, j, x, y⟩ => by
  have e {b} {A : Pt → F.Sub Unit} (s : 𝓕.Size b A) (φ) : (𝓕.Size b fun z => A (z + (φ, 0))) ∧ (corank fun z => A (z + (φ, 0))) = corank A := by
    have t := 𝓕.affine (φ, 0) one_ne_zero s
    simp only [dilate_apply, one_smul, map_one, one_mul] at t
    exact ⟨t, congrArg (1 - ·) (tendsto_nhds_unique (𝓕.tendsto_rank t) ((𝓕.tendsto_rank s).comp (tendsto_comap_iff.2 (tendsto_comap.congr (by simp)))))⟩
  have x (z) : On S (A z) := by convert x (z.1 - φ, z.2); simp
  have := bounded_rotate (h c _ (e t (-φ)).1 ⟨S, T, d, j, x, fun _ => y _⟩) (𝓕.graded.sup s (e t (-φ)).1) (fun z => On.compl (Class.sup _ (On.inl (x z)) (On.inr (y _))) j) φ
  simpa [(e t _).2, (e s _).2, add_assoc, Prod.mk_zero_zero] using this

end RankTwoForms.Integers.Frames
