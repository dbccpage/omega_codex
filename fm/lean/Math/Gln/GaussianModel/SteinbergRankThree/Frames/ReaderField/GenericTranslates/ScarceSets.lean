import Gln.GaussianModel.SteinbergRankThree.Lamination.Cells.Grids
import Gln.GaussianModel.SteinbergRankThree.Frames.ReaderField.GenericTranslates.Defs
import Gln.GaussianModel.SteinbergRankThree.Frames.ReaderField.GenericTranslates.RandomWalk

noncomputable section
namespace SteinbergRankThree.Lam
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Half Filter Topology Set
open scoped NNReal MatrixGroups

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {S : Surface K 𝔾 Point}

local instance locallyFree_most : LocallyFree 𝔾 𝔾 := ⟨.of_forall fun _ _ => mul_eq_right.1⟩

open scoped Pointwise in
private theorem exists_openSubgroup {U : Set SL(3, ℚ_[ℓ])} (h : U ∈ 𝓝 1) : ∃ K : OpenSubgroup SL(3, ℚ_[ℓ]), ↑K ⊆ U := by
  have : TotallyDisconnectedSpace SL(3, ℚ_[ℓ]) := inferInstanceAs (TotallyDisconnectedSpace {m : Fin 3 → Fin 3 → ℚ_[ℓ] // Matrix.det m = 1})
  have : LocallyCompactSpace (M3 ℚ_[ℓ]) := inferInstanceAs (LocallyCompactSpace (Fin 3 → Fin 3 → ℚ_[ℓ]))
  have : LocallyCompactSpace SL(3, ℚ_[ℓ]) := Matrix.SpecialLinearGroup.isClosedEmbedding_val.locallyCompactSpace
  obtain ⟨B, nhd, sub, c⟩ := local_compact_nhds h
  obtain ⟨W, o : IsClopen W, one, le⟩ := loc_compact_Haus_tot_disc_of_zero_dim.mem_nhds_iff.1 nhd
  obtain ⟨V, m, k⟩ := compact_open_separated_mul_left (c.of_isClosed_subset o.1 le) o.2 subset_rfl
  refine ⟨⟨MulAction.stabilizer _ W, Subgroup.isOpen_of_mem_nhds _ (mem_of_superset (inter_mem m (inv_mem_nhds_one _ m)) fun v h => ?_)⟩,
    fun v (e : v • W = W) => sub (le (e.subset ⟨1, one, mul_one v⟩))⟩
  exact ((smul_set_subset_mul h.1).trans k).antisymm (subset_smul_set_iff.2 ((smul_set_subset_mul (a := v⁻¹) h.2).trans k))

theorem exists_near_translation (R) (a : Fin 2 → ℚ_[ℓ]) {r : ℝ≥0} (p : 0 < r) : ∃ τ : SL(3, ℚ_[ℓ]), ∀ᶠ h : SL(3, ℚ_[ℓ]) in 𝓝 τ, ∀ z ∈ region Hs R,
    ∀ i, ‖coord (h • z) i - (coord z i + algebraMap _ _ (a i))‖₊ ≤ r := by
  obtain ⟨τ, one, c⟩ : ∃ τ : SL(3, ℚ_[ℓ]), (∀ z : Hs, z.form (τ 2) = 1) ∧
      ∀ (z : Hs) (i : Fin 2), z.form (τ i.castSucc) = coord z i + algebraMap _ _ (a i) :=
    ⟨⟨!![1, 0, a 0; 0, 1, a 1; 0, 0, 1], by simp [Matrix.det_fin_three]⟩, by simp [Hs.form_apply, Fin.sum_univ_three], fun z i => by
      fin_cases i <;> simp [Hs.form_apply, Fin.sum_univ_three, Hs.coord_eq, Algebra.algebraMap_eq_smul_one]⟩
  let l := 𝓝 τ ×ˢ 𝓟 (region Hs R)
  suffices h : ∀ i : Fin 2, ∀ᶠ q in l, ‖coord (q.1 • q.2) i - q.2.form (τ i.castSucc)‖₊ ≤ r from
    ⟨τ, (eventually_prod_principal_iff.1 (eventually_all.2 h)).mono fun _ h z m i => by simpa only [c z i] using h z m i⟩
  intro i
  have m (v) : ∀ᶠ q in l, ‖q.2.form v‖ ≤ ℓ ^ R * ‖v‖ := eventually_prod_principal_iff.2 <| .of_forall fun _ z m => by
    have := (z.form_le_height v).trans (mul_le_mul_left (mem_region_iff_height.1 m) _)
    simpa only [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast, coe_nnnorm] using this
  have e (i) : Tendsto (fun q : SL(3, ℚ_[ℓ]) × Hs => q.2.form (q.1 i - τ i)) l (𝓝 0) := by
    have c : Continuous fun h : SL(3, ℚ_[ℓ]) => h i := (continuous_apply i).comp continuous_subtype_val
    have t : Tendsto (fun q : SL(3, ℚ_[ℓ]) × Hs => q.1 i) l (𝓝 (τ i)) := (c.tendsto τ).comp tendsto_fst
    have b := eventually_prod_principal_iff (f := 𝓝 τ) (p := fun q => q.2 ∈ region Hs R) |>.2 (.of_forall fun _ _ => id)
    refine squeeze_zero_norm' (a := fun q => ℓ ^ R * ‖q.1 i - τ i‖) (b.mono fun q r => ?_) (by simpa using (t.sub_const (τ i)).norm.const_mul ((ℓ : ℝ) ^ R))
    obtain ⟨_, h⟩ := (eventually_prod_principal_iff.1 (m (q.1 i - τ i))).exists
    exact h _ r
  have b : IsBoundedUnder (· ≤ ·) l (norm ∘ fun q => q.2.form (τ i.castSucc)) := isBoundedUnder_of_eventually_le (m (τ i.castSucc))
  have t := ((((e 2).add_const 1).inv₀ (by simp)).mul ((e i.castSucc).sub (isBoundedUnder_le_mul_tendsto_zero b (e 2)))).nnnorm
  filter_upwards [t.eventually_le_const (u := r) (by simpa)] with q h
  have n : q.2.form (q.1 2) ≠ 0 := Hs.factor_ne_zero q.1.toGL q.2
  rw [show coord (q.1 • q.2) i = (q.2.form (q.1 2))⁻¹ * q.2.form (q.1 i.castSucc) from Hs.vec_smul q.1.toGL q.2 i.castSucc]
  rw [map_sub, map_sub, one, sub_add_cancel] at h
  convert h using 2; field_simp; ring

theorem exists_uniform_grid (R j : ℕ) : ∃ (τ : Fin ((ℓ ^ j) ^ 2) → SL(3, ℚ_[ℓ])) (U : _ → Set SL(3, ℚ_[ℓ])), (∀ k, U k ∈ 𝓝 (τ k)) ∧
    ∀ z ∈ region Hs R, ∀ {n} (e : Fin n ↪ _) (h : Fin n → SL(3, ℚ_[ℓ])), (∀ k, h k ∈ U (e k)) → ∃ Y : _ → Set Hs,
      (∀ k, Y k ⊆ region Hs R ∧ ∃ r > 0, r * height (h k • z) < 1 ∧ disc (h k • z) r = Y k) ∧ Separates (h · • z) Y (18 * (R + 1) * ℓ ^ j) := by
  have p := ell_pos; have o := one_lt_ell; have n := (Fact.out : ℓ.Prime).ne_zero
  let b (k : Fin ((ℓ ^ j) ^ 2)) (i) : ℤ := finFunctionFinEquiv.symm k i
  choose τ near using fun k => exists_near_translation R (fun i => ℓ ^ (R + 1) * b k i) (r := (ℓ : ℝ≥0)⁻¹ ^ j * (ℓ : ℝ≥0)⁻¹ ^ (R + 1)) (by positivity)
  refine ⟨τ, _, near, fun z m _ e s h => ?_⟩
  replace h (k) := h k z m
  simp only [map_mul, map_pow, map_natCast, map_intCast] at h
  refine separates_grid (fun k => ?_) (fun k => b (e k))
    (fun k k' d => e.injective (finFunctionFinEquiv.symm.injective (funext fun i => Fin.ext ?_))) fun k k' i => ?_
  · refine disc_subset_region m (inv_pow_mul_height_lt m R.lt_add_one) fun i => ?_
    grw [← sub_add_cancel (_ - _) ((ℓ : Cl) ^ (R + 1) * b (e k) i), IsUltrametricDist.nnnorm_add_le_max, sub_sub, h, nnnorm_mul,
      IsUltrametricDist.nnnorm_intCast_le_one Cl, pow_le_one₀ (n := j) zero_le (inv_le_one_of_one_le₀ o.le)]
    simp
  · exact ((Nat.modEq_iff_dvd.2 ((Nat.cast_pow ℓ j).dvd.trans (d i))).eq_of_lt_of_lt (Fin.is_lt _) (Fin.is_lt _)).symm
  · have := (IsUltrametricDist.nnnorm_add_le_max ..).trans (max_le (h k' i) ((nnnorm_neg _).trans_le (h k i)))
    rw [← div_le_iff₀ (by positivity), ← nnnorm_ell, ← nnnorm_pow, ← nnnorm_div, nnnorm_ell] at this
    convert this using 2; push_cast; field_simp; ring

theorem exists_grid_hasSubquadraticCells (f : S.frames = frames K) {B} (few : S.HasSubquadraticCells (.id 𝔾) B) (R) {ε : ℝ} (p : 0 < ε) :
    ∃ N > 0, ∃ (τ : Fin N → SL(3, ℚ_[ℓ])) (U : _ → Set SL(3, ℚ_[ℓ])), (∀ k, U k ∈ 𝓝 (τ k)) ∧
      ∀ z ∈ region Hs R, ∀ g : 𝔾, {k | ∃ h ∈ U k, g • point (h • z) ∈ B}.ncard ≤ ε * N := by
  have := (Fact.out : ℓ.Prime).pos
  obtain ⟨R', C, c, onto⟩ := exists_card_mul_area_le_excess K R
  obtain ⟨V, v, sp⟩ := (eventually_sparse ((ℓ ^ R * ℓ ^ R') ^ 2 + 1)).exists_mem_of_smallSets
  obtain ⟨α, few, small, low⟩ := (few.and_eventually ((thin_support (G := 𝔾) v).and (tendsto_peak_thin.eventually_le_const one_pos))).exists
  obtain ⟨j, T, m, w, few⟩ := (((tendsto_pow_atTop_atTop_of_one_lt (r := (ℓ : ℝ)) one_lt_ell).const_mul_atTop
    (show 0 < C * (18 * (R + 1)) by positivity)).eventually (few (ε / (C * (18 * (R + 1))) ^ 2) (by positivity))).exists
  obtain ⟨τ, U, u, grid⟩ := exists_uniform_grid R j
  refine ⟨_, by positivity, τ, U, u, fun z r g => ?_⟩
  let e := (Finite.equivFin {k | ∃ h ∈ U k, g • point (h • z) ∈ B}).symm
  choose h u b using fun k => (e k).2
  obtain ⟨Y, hY, sep⟩ := grid z r (e.toEmbedding.trans (.subtype _)) h u
  refine (few _ _ b ?_).trans_eq (by push_cast; field_simp)
  replace onto := onto (fun k => (hY k).imp_right (.imp fun _ h => ⟨h.1, h.2.2⟩)) sep (by positivity) T (f ▸ m) (α.about g)
    (fun u δ p q z r r' => by
      rw [Function.mem_support, α.about_group_apply] at p q
      refine ((sp u g⁻¹).eq (by simpa using small (subset_closure p)) (small (subset_closure q)) fun h => (h z).not_gt ?_).symm
      grw [map_one, one_smul, spread_le_height, mem_region_iff_height.1 r, mem_region_iff_height.1 r']; exact lt_add_one _)
    (by grw [Divisor.peak_about, low, w]; push_cast; linarith)
  rw [Fintype.card_fin, Divisor.area_about] at onto
  exact onto.trans_eq (congrArg _ (Finset.inf_congr rfl fun _ _ => (T.K_smul g _ α).symm))

theorem spreads (f : S.frames = frames K) : S.Spreads (.id 𝔾) (range G.toGt) := fun B few V v ε p => by
  have q : 0 < ε / 4 := by positivity
  obtain ⟨R, rep⟩ := IsLamination.cocompact (P := Hs) (Γ := Γ) (H := G) isOpen_univ univ_nonempty
  obtain ⟨N, pos, τ, U, near, few⟩ := exists_grid_hasSubquadraticCells f few R q
  obtain ⟨H, sub⟩ := exists_openSubgroup (iInter_mem.2 fun k => (continuous_const_mul (τ k)).tendsto' 1 _ (mul_one _) (near k))
  choose γ close using fun k => Γ.denseRange_toSL.exists_mem_open (H.isOpen.preimage (continuous_const_mul (τ k)⁻¹)) ⟨τ k, by simp [one_mem]⟩
  let Λ := (H.toSubgroup.comap Γ.toSL).map Γ.toG
  obtain ⟨C, c, cover⟩ := Γ.exists_compact_G H.mem_nhds_one
  obtain ⟨n, pos', u, h⟩ := Spread.exists_translates (Λ := Λ) c.inv (fun g => let ⟨γ, a, b⟩ := cover g⁻¹ 1
    ⟨(Γ.toG γ)⁻¹, Λ.inv_mem ⟨γ, by simpa using b, rfl⟩, by simpa using a⟩) (G.isOpenEmbedding_toGt.continuous.tendsto' 1 1 rfl v) q
  refine ⟨n, pos', fun j => G.toGt (u j), fun j => ⟨_, rfl⟩, fun x => ?_⟩
  obtain ⟨g, z, r, rfl⟩ : ∃ g, ∃ z ∈ region Hs R, G.toGt g • point z = x := by
    obtain ⟨g, z, rfl⟩ := exists_place x
    obtain ⟨γ, -, m⟩ := rep g z
    exact ⟨(γ • g)⁻¹, _, m, place_smul γ g z⟩
  replace h := h {g | ∃ γ ∈ Λ, G.toGt (g * γ) • point z ∈ B}
    (fun γ m g => ⟨fun ⟨δ, a, b⟩ => ⟨_, Λ.mul_mem m a, by rwa [← mul_assoc]⟩, fun ⟨δ, a, b⟩ => ⟨_, Λ.mul_mem (Λ.inv_mem m) a, by
      rwa [mul_assoc, mul_inv_cancel_left]⟩⟩) N pos (fun k => Γ.toG (γ k))
    (fun g => (few z r (G.toGt g)).trans' (Nat.cast_le.2 (ncard_le_ncard (by
      rintro k ⟨_, ⟨δ, m, rfl⟩, b⟩
      refine ⟨Γ.toSL (γ k * δ), by simpa [mul_assoc] using mem_iInter.1 (sub (H.mul_mem (close k) m)) k, ?_⟩
      rwa [← Γ.smul_Hs, Γ.smul_eq_unitMat, point_smul, ← toGt_toG, smul_smul, ← map_mul, map_mul Γ.toG, ← mul_assoc])))) g
  rw [mul_div_cancel₀ _ four_ne_zero] at h
  exact h.trans' (Nat.cast_le.2 (ncard_le_ncard fun j b v m => ⟨1, one_mem _, by simpa [mul_smul] using b _ m⟩))

end SteinbergRankThree.Lam
