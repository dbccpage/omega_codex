import Gln.GaussianModel.Foundations.CompactLieGroups.SubgroupChains

noncomputable section
namespace GaussianFoundations.Lie
open NormedSpace Filter Topology Set Function Asymptotics
open scoped RealInnerProductSpace Pointwise
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [IsLie G]

theorem map_Exp_mul_nhds (p q : Alg G →L[ℝ] Alg G) (e : ∀ X, p X + q X = X) : map (fun X => Exp (p X) * Exp (q X)) (𝓝 0) = 𝓝 (1 : G) := by
  obtain ⟨r, h⟩ : ∃ r : (embedded G).A →L[ℝ] Alg G, ∀ X, r (diff (embedded G).ρ X) = X :=
    have ⟨r, h⟩ := (diff (embedded G).ρ).toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (diff_injective (embedded G).cont (embedded G).inj))
    ⟨r.toContinuousLinearMap, fun X => congr($h X)⟩
  have E := map_Exp (embedded G).cont
  generalize diff (embedded G).ρ = D at h E
  have l : ∀ᶠ g in 𝓝 (1 : G), Exp (r (matrixLog ((embedded G).ρ g))) = g := by
    rw [← map_Exp_nhds, eventually_map]
    exact ((D.continuous.tendsto' 0 0 D.map_zero).eventually eventually_matrixLog_exp).mono fun X e => by rw [E, e, h]
  have d := r.hasStrictFDerivAt.comp 0 (HasStrictFDerivAt.comp (g := matrixLog) (g' := .id ℝ _) 0
    (by simpa using hasStrictFDerivAt_matrixLog) (strict_exp_mul (D.comp p) (D.comp q)))
  have m := (d.congr_fderiv (g' := (ContinuousLinearEquiv.refl ℝ (Alg G) : Alg G →L[ℝ] Alg G)) (by ext1; simp [h, e])).map_nhds_eq_of_equiv
  simp only [map_zero, exp_zero, mul_one, matrixLog_one] at m
  rw [← map_Exp_nhds]; nth_rw 2 [← m]
  refine Filter.map_congr (((Continuous.tendsto' (f := fun X => Exp (p X) * Exp (q X)) (by fun_prop) 0 1 (by simp)).eventually l).mono fun X e => ?_)
    |>.trans Filter.map_map.symm
  simpa [E] using e.symm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {π : G →* V →L[ℝ] V} (c : Continuous π) (v : V)
include c

theorem orbit_open {U : Set G} (n : U ∈ 𝓝 1) : ∀ᶠ u in 𝓝 v, ∀ g, π g v = u → ∃ a ∈ U, π a v = u := by
  have k : IsClosed ((π · v) '' (interior U * {g | π g v = v})ᶜ) :=
    (c.clm_apply continuous_const).isClosedMap _ isOpen_interior.mul_right.isClosed_compl
  filter_upwards [k.compl_mem_nhds (x := v) fun ⟨g, m, e⟩ => m ⟨1, mem_interior_iff_mem_nhds.2 n, g, e, one_mul g⟩] with u h g e
  obtain ⟨a, m, b, k : π b v = v, rfl⟩ := not_not.1 fun m => h ⟨g, m, e⟩
  exact ⟨a, interior_subset m, by simpa [k] using e⟩

theorem hasDerivAt_orbit (X : Alg G) (t : ℝ) : HasDerivAt (fun t : ℝ => π (Exp (t • X)) v) (π (Exp (t • X)) (diff π X v)) t := by
  simpa [map_Exp c] using (hasDerivAt_exp_smul_const (diff π X) t).clm_apply (hasDerivAt_const _ v)

theorem Exp_apply_eq {X : Alg G} (h : diff π X v = 0) : π (Exp X) v = v := by
  simpa using is_const_of_deriv_eq_zero (fun t => (hasDerivAt_orbit c v X t).differentiableAt)
    (fun t => by rw [(hasDerivAt_orbit c v X t).deriv, h, map_zero]) 1 0

theorem orbit_flat : ∃ C > 0, ∀ᶠ u in 𝓝 v, ∀ g, π g v = u → ∃ X, ‖u - v - diff π X v‖ ≤ C * ‖u - v‖ ^ 2 := by
  obtain ⟨L, l⟩ : ∃ L : Alg G →ₗ[ℝ] V, ∀ X, L X = diff π X v := ⟨((ContinuousLinearMap.apply ℝ V v).comp (diff π)).toLinearMap, fun _ => rfl⟩
  obtain ⟨Q, k⟩ := L.ker.exists_isCompl
  obtain ⟨K, -, a⟩ := (L.domRestrict Q).exists_antilipschitzWith
    (LinearMap.ker_eq_bot'.2 fun X x => Subtype.ext (Submodule.disjoint_def.1 k.disjoint X x X.2))
  have lo : (fun X => X) =O[𝓝[Q] 0] fun X => diff π X v := .of_bound K <| eventually_nhdsWithin_of_forall fun X x => by
    simpa [l] using a.le_mul_norm (map_zero _) ⟨X, x⟩
  have R : (fun X => π (Exp X) v - v - diff π X v) =O[𝓝[Q] 0] fun X => ‖X‖ ^ 2 :=
    (((ContinuousLinearMap.apply ℝ V v).isBigO_comp _ _).trans (isBigO_diff c)).mono nhdsWithin_le_nhds
  have := lo.trans ((R.trans_isLittleO ((isLittleO_norm_pow_id one_lt_two).mono nhdsWithin_le_nhds)).trans_isBigO lo).right_isBigO_add
  obtain ⟨C, p, h⟩ := isBigO_iff'.1 (R.trans (this.norm_norm.pow 2))
  refine ⟨C, p, ?_⟩
  suffices ∀ᶠ g in 𝓝 1, ∃ X, ‖π g v - v - diff π X v‖ ≤ C * ‖π g v - v‖ ^ 2 from
    (orbit_open c v this).mono fun u h g e => by obtain ⟨a, m, rfl⟩ := h g e; exact m
  obtain ⟨p, q, e, hp, hq⟩ : ∃ p q : Alg G →L[ℝ] Alg G, (∀ Z, p Z + q Z = Z) ∧ (∀ Z, p Z ∈ Q) ∧ ∀ Z, q Z ∈ L.ker :=
    ⟨(Submodule.projection _ _ k.symm).toContinuousLinearMap, (Submodule.projection _ _ k).toContinuousLinearMap,
      Submodule.projection_add_projection_eq_self k.symm, Submodule.projection_apply_mem k.symm, Submodule.projection_apply_mem k⟩
  rw [← map_Exp_mul_nhds p q e, eventually_map]
  filter_upwards [(p.continuous.tendsto' 0 0 p.map_zero).eventually (eventually_nhdsWithin_iff.1 h)] with Z h
  exact ⟨p Z, by simpa [Exp_apply_eq c v ((l _).symm.trans (hq Z))] using h (hp Z)⟩

theorem orbit_unique : ∀ᶠ w in 𝓝 v, (∀ g, ‖v - w‖ ≤ ‖π g v - w‖) → ∀ g, ‖π g v - w‖ = ‖v - w‖ → π g v = v := by
  obtain ⟨C, p, h⟩ := orbit_flat c v
  obtain ⟨ε, e, h⟩ := Metric.eventually_nhds_iff.1 h
  filter_upwards [Metric.ball_mem_nhds v (half_pos e), Metric.ball_mem_nhds v (div_pos one_half_pos p)] with w a b min g e
  rw [mem_ball_iff_norm'] at a b
  obtain ⟨X, h⟩ := @h (π g v) (by grw [dist_triangle_right _ _ w, dist_eq_norm, dist_eq_norm]; linarith) g rfl
  have o : ⟪v - w, diff π X v⟫ = 0 := by
    simpa using IsLocalMin.hasDerivAt_eq_zero (.of_forall fun t => pow_le_pow_left₀ (norm_nonneg _) (by simpa using min _) 2)
      ((hasDerivAt_orbit c v X 0).sub_const w).norm_sq
  have s := norm_add_sq_real (v - w) (π g v - v)
  have i := neg_le_of_abs_le ((abs_real_inner_le_norm (v - w) _).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _)))
  rw [sub_add_sub_cancel', e] at s
  rw [inner_sub_right, o] at i
  rw [lt_div_iff₀ p] at b
  by_contra n
  have := mul_lt_mul_of_pos_right b (pow_pos (norm_pos_iff.2 (sub_ne_zero.2 n)) 2)
  linarith

end GaussianFoundations.Lie
