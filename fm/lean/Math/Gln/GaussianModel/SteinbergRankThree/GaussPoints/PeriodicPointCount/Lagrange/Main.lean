import Gln.GaussianModel.SteinbergRankThree.GaussPoints.PeriodicPointCount.Lagrange.Defs
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.PeriodicPointCount.Lagrange.Sections
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.PeriodicPointCount.Lagrange.IndependentTranslates

noncomputable section
namespace SteinbergRankThree.Gauss.Count
open GaussianFoundations GaussianFoundations.Galois Maass Divisor Filter Topology Finset Function Count.Lagrange
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P}

theorem Lagrange.exists_bump {n : ℕ} {ψ : Fin n → Profile G} {g : Fin n → G} {δ : ℝ} {γ : G}
    (h : γ ∈ tsupport (bumps (fun j => (ψ j).lower δ) g)) : ∃ j, bumps (fun j => (ψ j).lower δ) g γ + δ ≤ ψ j (γ * (g j)⁻¹) := by
  refine closure_minimal (t := {γ | ∃ j, bumps (fun j => (ψ j).lower δ) g γ + δ ≤ ψ j (γ * (g j)⁻¹)}) (fun γ => ?_) ?_ h
  · refine sup_induction (p := fun φ : Profile G => φ γ ≠ 0 → ∃ j, φ γ + δ ≤ ψ j (γ * (g j)⁻¹)) (by simp) (fun A a B b => ?_)
      fun j _ h => ⟨j, ?_⟩
    · rcases max_choice (A γ) (B γ) with e | e <;> rwa [Divisor.sup_apply, e]
    · simp only [about_group_apply, lower_apply] at h ⊢; grind
  · rw [Set.ofPred_exists]; exact isClosed_iUnion_of_finite fun j => isClosed_le (by fun_prop) (by fun_prop)

theorem exists_lagrange (v : S.Var) {H : Subgroup G} (o : IsOpen (H : Set G)) {y : P} (r : v.Rational y)
    (d : ∃ᶠ x in S.generic, ∃ g ∈ H, x = g • y) {T : Frame Ω G P} (m : T ∈ v.frames) {W : Set G} (w : W ∈ 𝓝 1) {ε : ℝ} (e : 0 < ε)
    {t : Frame Ω G P → Set (Profile G)} (k : ∀ T, t T ∈ thin G) :
    ∃ᶠ α in thin G, ∃ Ψ : Profile G, tsupport Ψ ⊆ H ∧ T.width ^ 2 - ε ≤ Ψ.area ∧ ∃ L : Lagrange v T α Ψ W ε, L.β ∈ t L.T' := by
  have u := T.unit_pos
  have m₀ := v.subset m
  obtain ⟨c, c₀, l⟩ := exists_between (max_lt u (show (1 - ε / 2) * T.unit < T.unit by nlinarith))
  obtain ⟨c₀, c₁⟩ := max_lt_iff.1 c₀
  obtain ⟨n, ψ, f, a, h⟩ := exists_translates v m (H := H) r d (inter_mem w (o.mem_nhds H.one_mem)) e l
  obtain ⟨δ, p, a, δε⟩ := (((tendsto_finsetSum univ fun j _ => (ψ j).tendsto_area_lower).eventually_const_le a).and
    (eventually_le_nhds e)).exists_gt
  have η : 0 < δ / 5 := by positivity
  apply Eventually.frequently
  filter_upwards [h, thin_ne_zero, thin_le η, thin_support (eventually_all.2 fun j => (ψ j).eventually_le_add η)] with α ⟨g, i, h⟩ α₀ α₁ α₂
  have left (j γ x) (q : 0 < α (x * γ⁻¹)) : ψ j (γ * (g j)⁻¹) ≤ ψ j (x * (g j)⁻¹) + δ / 5 := by
    simpa [mul_assoc] using α₂ (subset_tsupport _ q.ne') j (γ * (g j)⁻¹)
  have right := eventually_all.2 fun j => ((ψ j).about (g j)).star.eventually_le_add η
  have wide (j) := wide_bumps m₀ (wide_update (f · |>.1.toWide) j (S.fits_zero m₀).toWide) g
  have other {i j} (q : i ≠ j) : (ψ j).about (g j) ≤ bumps (update ψ i 0) g := by simpa [q.symm] using le_bumps (update ψ i 0) g j
  set Ψ := bumps (fun j => (ψ j).lower δ) g with hΨ
  have cover {γ} (q : γ ∈ tsupport Ψ) : ∃ j, Ψ γ + δ ≤ ψ j (γ * (g j)⁻¹) ∧ 0 < ψ j (γ * (g j)⁻¹) ∧ γ * (g j)⁻¹ ∈ W ∩ H :=
    (exists_bump q).imp fun j l => have q := (add_pos_of_nonneg_of_pos (Ψ.nonneg γ) p).trans_le l; ⟨l, q, (f j).2.1 (subset_tsupport _ q.ne')⟩
  have low (γ) : Ψ γ + δ ≤ ε := by
    by_cases q : γ ∈ tsupport Ψ
    · exact (cover q).elim fun j l => l.1.trans ((f j).2.2 _)
    · rwa [image_eq_zero_of_notMem_tsupport q, zero_add]
  refine ⟨Ψ, fun γ q => (cover q).elim fun j l => by simpa using H.mul_mem l.2.2.2 (i j), ?_, ?_⟩
  ·
    have d : ((univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint fun j => ((ψ j).lower δ).about (g j) := by
      refine fun i _ j _ q => Divisor.disjoint_def.2 fun γ => ?_
      simp only [about_group_apply, lower_apply, max_eq_left p.le, max_eq_right_iff]
      by_contra! b
      refine (h i γ (by linarith)).not_gt ((excess_eq_zero₂.2 ?_).trans_lt (mul_pos c₀ (area_pos.2 α₀)))
      rw [T.K_smul]
      refine T.K_anti _ (le_trans (Divisor.le_def.2 fun x => ?_) (other q))
      simp only [about_group_apply]
      rcases lt_or_ge 0 (α (x * γ⁻¹)) with z | z
      exacts [by linarith [left j γ x z, α₁ (x * γ⁻¹)], z.trans (nonneg ..)]
    rw [hΨ, bumps, finsetSup_eq_sum d, area_sum d]; simpa only [area_about]
  obtain ⟨V, nV, cV, sV⟩ := exists_mem_nhds_isClosed_subset (inter_mem S.nhd_mem right)
  obtain ⟨E, E₁, E₂, E₃⟩ := exists_profile_nhds nV
  have E₂ := (closure_minimal E₂ cV).trans sV
  obtain ⟨V, nV, E₁⟩ := exists_nhds_one_split E₁
  obtain ⟨T', m', s, l, fE, j⟩ := (v.fresh_mem.and <| (v.fresh_disjoint T.countable).and <| (v.fresh_wide T.width).and <|
    (v.fresh_fits ((E.tsupport_smul_subset ε).trans fun _ q => (E₂ q).1)).and <|
    eventually_all.2 fun j => excess_sub_mul_area_le_excess_sections v (bundle_wide v m (wide j)) (mul_pos (half_pos e) (mul_pos u (area_pos.2 α₀)))).exists
  obtain ⟨β, ⟨jets, fβ, β₀, β₁, β₂⟩, k⟩ := (((eventually_all.2 j).and <| (S.thin_fits fE.mem).and <| thin_ne_zero.and <|
    (thin_le η).and (thin_support nV)).and (k T')).exists
  have Z (j) := Γ_wide_le v m m' s l (wide j)
  refine ⟨⟨T', m', s.symm, β, fβ, β₀, n, g, fun j => v.Γ T' (T.K v.pt (bumps (update ψ j 0) g)), fun _ => v.const_Γ ..,
    fun j => (Z j).trans (by simp), V, nV, δ / 5, η, fun γ => by linarith [low γ], fun {γ} q => ?_⟩, k⟩
  obtain ⟨j, l, q, w, -⟩ := cover q
  have z := Ψ.nonneg γ
  have z₂ : 0 ≤ Ψ γ + 2 * δ / 5 := by positivity
  refine ⟨j, (Ψ γ + 2 * δ / 5) • E, w, fE.mono (Divisor.le_def.2 fun x => ?_), ?_, fun i q => ?_, fun χ s l x y a b => ?_⟩
  · simp only [Divisor.smul_apply]
    exact mul_le_mul_of_nonneg_right (max_le_max_right _ (by linarith [low γ])) (E.nonneg x)
  · have := jets j (T.K (γ • v.pt) α) (by rw [T.K_smul]; exact (v.dom_K m s _).2)
    simp only [T'.excess_mark_right _ _ (v.Γ_le ..), Generation.pow_unit] at this
    refine le_trans ?_ (this.trans (excess_mono₃ le_rfl (sup_le_sup inf_le_left inf_le_right)))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith [h j γ q, α.area_nonneg]) (mul_nonneg T'.unit_pos.le β.area_nonneg)
  · rw [T.K_smul, ← Frame.box, Frame.box_comm]
    refine (Z i).trans (T'.D_le_box T _ (InGraphs.mono (fun x y a b => ?_) (other q) le_rfl le_rfl))
    simp only [Divisor.smul_apply, max_eq_left z₂, about_group_apply] at a b ⊢
    have := (E₂ (subset_closure (right_ne_zero_of_mul a.ne'))).2 j y⁻¹
    simp only [star_apply, about_group_apply, smul_eq_mul, mul_inv_rev, inv_inv] at this
    linarith [left j γ y b, α₁ (y * γ⁻¹), mul_le_of_le_one_right z₂ (E₃ x)]
  · have z₁ := add_nonneg z η.le
    simp only [Divisor.smul_apply, max_eq_left z₂, max_eq_left z₁, smul_eq_mul] at b ⊢
    rw [show E (x * y) = 1 from E₁ _ (β₂ (subset_tsupport _ a.ne')) _ (s (subset_tsupport _ (right_ne_zero_of_mul b.ne')))]
    linarith [β₁ x, mul_le_of_le_one_right z₁ (l y)]

end SteinbergRankThree.Gauss.Count
