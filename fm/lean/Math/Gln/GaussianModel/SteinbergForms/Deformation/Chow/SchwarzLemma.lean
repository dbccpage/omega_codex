import Gln.GaussianModel.SteinbergForms.Deformation.Chow.VertexRestriction
import Gln.GaussianModel.SteinbergForms.Deformation.Chow.LatticeColength
import Gln.GaussianModel.SteinbergForms.Deformation.Generic.GenericCorankCost

noncomputable section
namespace SteinbergForms.Deform
open Filter Topology GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half MeasureTheory Length Set
open SteinbergRankThree (AdicField)
open scoped NNReal Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {y z : Hs₂} {θ : ℝ}

theorem exists_atlas {W : Set LeafGroup} (o : IsOpen W) (n : W.Nonempty) (b : volume W ≠ ⊤) {ρ : ℝ} (l : 1 < ρ) : ∃ (k : ℕ) (δ : Fin k → D'ˣ) (O : Fin k → Set LeafGroup),
    (∀ j, IsOpen (O j) ∧ O j ⊆ W) ∧ ∑ j, volume.real (O j) ≤ ρ * (Lam.haarRatio * Lam.vertexVolume) ∧
      ∃ V ∈ 𝓝 (1 : LeafGroup), ∀ ε g, ∃ (j : _) (γ : Γ), ε⁻¹ * γ * δ j ∈ Lam.vertexGroup ∧ ∀ v ∈ V, γ⁻¹ • g * v ∈ O j := by
  obtain ⟨F, d⟩ := Lam.Lists.exists_isDomain
  obtain ⟨p, -⟩ := Lam.exists_pieces (f := fun _ => ()) (A := F⁻¹) (.const _) o n d.measurable.inv (inv_closure F ▸ d.bounded.inv)
  have s : ∑ j, volume.real (p.Z j) = Lam.haarRatio * Lam.vertexVolume := by
    have := SteinbergRankThree.Haar.isInvInvariant (volume : Measure Gd)
    have := measureReal_iUnion_fintype (μ := volume) p.disjoint (fun j => (Lam.isOpenEmbedding_onLeaf _).measurableEmbedding.measurableSet_image.2 (p.measurable j))
      fun j => measure_ne_top_of_subset (iUnion_subset_iff.1 p.cover.le j) (by simpa using d.ne_top)
    rw [p.cover, Measure.real, Measure.measure_inv] at this
    rw [← d.volume_eq, Measure.real, this, Finset.mul_sum]; simp only [← Lam.volume_onLeaf]
  obtain ⟨ε, e, lt⟩ := (((by fun_prop : Continuous fun ε : ℝ => ∑ j, (volume.real (p.Z j) + ε)).tendsto' 0 _ (by simpa)).eventually_le_const
    (lt_mul_left (mul_pos Lam.haarRatio_pos Lam.Lists.vertexVolume_pos) l)).exists_gt
  choose O sub op v using fun j => (p.Z j).exists_isOpen_le_add volume (ENNReal.ofReal_pos.2 e).ne'
  refine ⟨_, p.δ, fun j => O j ∩ W, fun j => ⟨(op j).inter o, inter_subset_right⟩, lt.trans' (Finset.sum_le_sum fun j _ => ?_), ?_⟩
  · simpa [Measure.real, e.le] using ENNReal.toReal_le_add ((measure_mono inter_subset_left).trans (v j)) (measure_ne_top_of_subset (p.subset j) b) (by simp)
  obtain ⟨V, m, k⟩ : ∃ V ∈ 𝓝 (1 : LeafGroup), ∀ h ∈ closure F, ∃ j g, ∃ c ∈ Lam.vertexGroup, LeafGroup.toTranslationGroup g = toTranslationGroup (p.δ j * c) * h ∧ ∀ v ∈ V, g * v ∈ O j ∩ W := by
    refine d.bounded.induction_on ⟨_, univ_mem, by simp⟩ (fun _ _ l ⟨V, m, h⟩ => ⟨V, m, fun _ k => h _ (l k)⟩) (fun _ _ ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, inter_mem a c, by grind⟩) fun h _ => ?_
    obtain ⟨c, m, f⟩ := d.covers h
    obtain ⟨j, g, z, e⟩ := mem_iUnion.1 (p.cover.ge (inv_mem_inv.2 f))
    obtain ⟨U, u, V, v, l⟩ := mem_nhds_prod_iff.1 (continuous_mul.tendsto' (g, 1) g (mul_one g) (((op j).inter o).mem_nhds ⟨sub j z, p.subset j z⟩))
    exact ⟨_, mem_nhdsWithin_of_mem_nhds ((continuous_const_mul (toTranslationGroup (p.δ j * c))).tendsto' h (LeafGroup.toTranslationGroup g)
      (by rw [map_mul, mul_assoc, ← inv_eq_iff_eq_inv.2 e]; simp [Lam.onLeaf]) (LeafGroup.isOpenEmbedding_groupInclusion.image_mem_nhds.2 u)), V, v,
      fun _ ⟨g, a, b⟩ => ⟨j, g, c, m, b, fun _ k => l (mk_mem_prod a k)⟩⟩
  refine ⟨V, m, fun ε g => ?_⟩
  obtain ⟨c, m, f⟩ := d.covers (toTranslationGroup ε⁻¹ * LeafGroup.toTranslationGroup g)
  obtain ⟨j, g', c', m', e, l⟩ := k _ (subset_closure f)
  obtain ⟨γ, a, b⟩ := exists_gamma (δ := p.δ j * c' * c * ε⁻¹) (g := g' * g⁻¹) (by simp [e, mul_assoc])
  exact ⟨j, γ⁻¹, by simpa [a, mul_assoc] using inv_mem (mul_mem m' m), by simpa [Lam.smul_G, b] using l⟩

theorem scalar_smul (c : ℚ_[ℓ]ˣ) (z : Hs m) : Matrix.GeneralLinearGroup.scalar (Fin n) c • z = z := coord_injective <| funext fun i => by
  simp [Hs.coord_eq, Hs.vec_smul, Hs.factor, Hs.form_apply, Matrix.diagonal_apply, Algebra.smul_def, apply_ite]

theorem exists_isBounded {z : Hs m} {k : GL (Fin n) ℚ_[ℓ]} {R} (a : z ∈ region _ 0) (b : k • z ∈ region _ R) :
    ∃ c, IsBounded R (.scalar (Fin n) c * k) := by
  rw [Lam.mem_region_zero] at a
  rw [mem_region_iff_height] at b
  obtain ⟨i, e⟩ := Hs.exists_nnnorm_eq (k (.last m))
  replace e : ‖z.factor k‖₊ = ‖k (.last m) i‖₊ := (a _).trans e
  have p := z.factor_pos k
  refine ⟨(Units.mk0 _ (nnnorm_pos.1 (e ▸ p)))⁻¹, fun u v => ⟨?_, ?_⟩⟩
  · have := ((k • z).vec_le_height u).trans b
    grw [Hs.nnnorm_vec_smul, a, e, ← nnnorm_le_pi_nnnorm _ v] at this
    simpa [← NNReal.coe_le_coe, inv_mul_eq_div, -map_inv] using this
  · have := (k • z).le_height_mul_form (k⁻¹ u)
    grw [b, Hs.nnnorm_form_smul, a, ← Matrix.mul_apply_eq_vecMul, k.inv_mul, ← nnnorm_le_pi_nnnorm (k⁻¹ u) v,
      show ‖(1 : Mat ℚ_[ℓ]) u‖₊ ≤ 1 from pi_nnnorm_le_iff.2 fun _ => by rw [Matrix.one_apply]; split_ifs <;> simp, mul_one_div, le_div_iff₀ p, e] at this
    rw [mul_inv_rev, ← map_inv]; simpa [← NNReal.coe_le_coe] using this

variable {α : Type} [Fintype α] {B : Bounds} {r : Width}

theorem one_le_logb_pole {y : Hs m} (v : Lam.IsVertex y) (h : y ∉ region _ 0) : 1 ≤ Real.logb ℓ (pole y) :=
  (Real.logb_self_eq_one SteinbergRankThree.Bop.one_lt).ge.trans <|
    Real.logb_le_logb_of_le SteinbergRankThree.Bop.one_lt (one_pos.trans SteinbergRankThree.Bop.one_lt) ((v.ell_le_height h).trans (polar.height_le y))

theorem logb_pole_nonneg (y : Hs m) : 0 ≤ Real.logb ℓ (pole y) := Real.logb_nonneg SteinbergRankThree.Bop.one_lt (polar.one_le y)

theorem poles_nonneg {x : Width} (p : 0 ≤ x) (y) : 0 ≤ poles x y := Finset.sum_nonneg fun j _ => mul_nonneg (p j) (logb_pole_nonneg _)

theorem Deformation.le_of_vertex (X : Deformation α K 6 B r) {γ : Γ} {k k' : LocalGL₂} (hy : y ∈ region Hs₂ 1) (v : ∀ j, Lam.IsVertex (y j))
    (hz : z ∈ region Hs₂ 0) (e : γ • k' • z = k • y) (p : r.Pos) (t : 0 ≤ θ) (g) : (X.fibre g k' z).ThetaConfigurationLe K (X.fibre (Γ.toG γ * g) k y) θ (B.C * poles r y) := by
  have one (j) (a : GL (Fin n) ℚ_[ℓ]) (g h) {z} (m : z ∈ region Hs₂ 6) (o : z j ∈ region _ 0) (l : (Pi.mulSingle j a : LocalGL₂) • z ∈ region Hs₂ 6) (e : a • z j = y j) :
      (X.fibre g (h * Pi.mulSingle j a) z).ThetaConfigurationLe K (X.fibre g h ((Pi.mulSingle j a : LocalGL₂) • z)) θ (B.C * (r j * Real.logb ℓ (pole (y j)))) := by
    have s (c) : X.fibre g (h * Pi.mulSingle j a) = X.fibre g (h * Pi.mulSingle j (.scalar (Fin n) c * a)) ∧
        (Pi.mulSingle j a : LocalGL₂) • z = (Pi.mulSingle j (.scalar (Fin n) c * a) : LocalGL₂) • z := by
      refine ⟨(X.scalar (Pi.mulSingle j c) g _).symm.trans (congrArg _ ?_), ?_⟩ <;> ext1 i <;> obtain rfl | e := eq_or_ne i j <;> simp [*, mul_smul, scalar_smul]
      rw [← mul_assoc, Matrix.GeneralLinearGroup.scalar_commute, mul_assoc]
    by_cases u : y j ∈ region _ 0
    · obtain ⟨c, b⟩ := exists_isBounded o (e ▸ u)
      rw [(s c).1, (s c).2]; exact (X.vertex j g h b z m o θ t).1.mono (by simp [polar.one _ u])
    · obtain ⟨c, b⟩ := exists_isBounded (R := 6) o (e ▸ region_mono (by simp) (mem_region_pi.1 hy j))
      rw [(s c).2] at l
      rw [(s c).1, (s c).2]; exact (X.frame j g h b z m l θ t).1.mono (by have := p j; grw [← one_le_logb_pole (v j) u, mul_one])
  obtain ⟨c, h⟩ : ∃ c, unitMat γ.1 * k' = k * c := ⟨_, (mul_inv_cancel_left ..).symm⟩
  obtain rfl : c • z = y := smul_left_cancel k (by rwa [← mul_smul, ← h, mul_smul])
  have f : Pi.mulSingle 0 (c 0) * Pi.mulSingle 1 (c 1) = c := by ext1 j; fin_cases j <;> simp
  have a : z ∈ region Hs₂ 6 := region_mono (by simp) hz
  have b : c • z ∈ region Hs₂ 6 := region_mono (by simp) hy
  have d : (Pi.mulSingle 1 (c 1) : LocalGL₂) • z ∈ region Hs₂ 6 :=
    mem_region_pi.2 (Fin.forall_fin_two.2 ⟨by simpa using mem_region_pi.1 a 0, by simpa using mem_region_pi.1 b 1⟩)
  have := (one 1 (c 1) (Γ.toG γ * g) _ a (mem_region_pi.1 hz _) d rfl).trans
    (one 0 (c 0) _ k d (by simpa using mem_region_pi.1 hz 0) (by rwa [← mul_smul, f]) (by simp))
  rw [mul_assoc, ← mul_smul, f, ← h] at this
  exact ((X.invariant γ g k' z a θ t).2.trans this).mono (by simp only [poles, Fin.sum_univ_two]; linarith)

theorem around_mem_nearVertex (h : z ∈ region Hs₂ 0) {δ : ℝ} (d : 1 < δ) (R) : around (R + 1) δ z ∈ nearVertex Hs₂ := by
  lift δ to ℝ≥0 using by positivity
  refine eventually_nearVertex.2 ⟨δ ⊓ ℓ, lt_min d one_lt_ell, fun y l => ⟨mem_region_iff_height.2 (l.trans (inf_le_of_right_le (le_self_pow₀ one_lt_ell.le (by simp)))), ?_⟩⟩
  have k (y : Hs₂) (a) (w : a ∈ walls (P := Hs₂)) : ‖a (coord y)‖₊ ≤ height y := by
    obtain ⟨c, n, e⟩ := Leaf.isWall a w
    replace n : ‖c‖₊ = 1 := NNReal.eq n
    rw [e]; refine (IsUltrametricDist.nnnorm_add_le_max ..).trans (max_le ?_ (IsUltrametricDist.nnnorm_sum_le_of_forall_le fun i _ => ?_))
    · simpa using (n.le.trans' le_sup_left).trans (one_le_height y)
    · grw [nnnorm_smul, coord_le_height, (nnnorm_le_pi_nnnorm c.2 i).trans (show ‖c.2‖₊ ≤ 1 from n ▸ norm_snd_le c), one_mul]
  intro a w
  simp only [← coe_nnnorm]; norm_cast
  grw [← l.trans inf_le_left]
  exact ⟨(k y a w).trans (le_mul_of_one_le_right' (by simpa [height_eq_one h] using one_le_wall_mul_height w z)),
    (k z a w).trans (by simpa [height_eq_one h, mul_comm] using one_le_wall_mul_height w y)⟩

theorem IsCover.sharp {t : Hs₂ → _} (c : IsCover t) {a : Width} (grow : ∀ᶠ z in nearVertex Hs₂, ∀ s ≥ 0, ‖t z‖ ≤ (ℓ : ℝ) ^ s → poles a z ≤ s)
    {ι : Type} {u : ι → ℝ → Hs₂ → ℝ} {δ A η κ : ℝ} (d : 1 < δ) (p : 0 ≤ A) (e : 0 < η) (len : ∀ i, ∀ z ∈ region Hs₂ 4, IsLength K (around 5 δ z) (u i))
    (con : ∀ i z, (∀ θ ≥ 0, 0 ≤ u i θ z) ∧ ConcaveOn ℝ (Ici 0) (u i · z))
    (step : ∀ i, ∀ y ∈ region Hs₂ 1, (∀ j, Lam.IsVertex (y j)) → ∃ i', ∃ z ∈ region Hs₂ 0, ∀ θ ≥ 0, u i' θ z ≤ u i θ y + A * poles a y)
    (grid : ∀ i, ∃ τ, ‖τ‖ < 1 ∧ ∃ C : ℝ, ∀ θ ≥ 0, ∀ z ∈ region Hs₂ 0, ‖t z - τ‖ ≤ (ℓ : ℝ) ^ (-C - θ / η) → κ * θ ≤ u i θ z)
    (i) (h : z ∈ region Hs₂ 0) (q : 0 ≤ θ) : (κ - A / η) * θ ≤ u i θ z := by
  obtain ⟨δ', d', l⟩ := exists_between d
  have super (i) : IsSuper (region Hs₂ 4) (u i) := .of_around d' fun z m =>
    (len i z m).isSuper (inner_around z (by positivity) l) (fun z _ => (con i z).1) fun z _ => (con i z).2
  obtain ⟨s, k, (o : 0 < s)⟩ := ((c.schwarz (σ := σ) (K := K) (inter_mem (around_mem_nearVertex h d 4)
    (grow.and (tendsto_comap.eventually_lt_const one_lt_ell)))).and self_mem_nhdsWithin).exists
  have (N : ℕ) : ∀ i, ∀ z ∈ region Hs₂ 0, (κ - A / η) * (N * (η * s)) ≤ u i (N * (η * s)) z := by
    induction N with
    | zero => exact fun i z _ => by simpa using (con i z).1 0 le_rfl
    | succ N ih =>
    intro i x m
    obtain ⟨τ, l, C, g⟩ := grid i
    rw [Nat.cast_succ, add_one_mul]
    refine le_of_eq_of_le (by field_simp; ring) (k _ ((len i z (region_mono (by simp) h)).mono inter_subset_left) (fun z _ => con i z) τ l η e _ (by positivity)
      ((κ - A / η) * (N * (η * s)) - A * s) κ 0 C (fun x m l => ?_) ((eventually_ge_atTop 0).mono (by simpa using g)) x m)
    have sum (y : Hs₂) (L : ℝ) : ∑ j, (L / 2 - A * a j / Real.log ℓ * Real.log (pole (y j))) = L - A * poles a y := by
      simp only [poles, Fin.sum_univ_two, Real.logb]; ring
    have lt {y : Hs₂} {j} (h : Lam.spread (x j) (y j) ≤ ℓ) : height (y j) < ℓ ^ 2 := (Lam.height_le_spread (x j) _).trans_lt <| by
      grw [h, (height_pi_le.1 (le_refl (height x))).2 j, sq]; exact mul_lt_mul_of_pos_left m.2.2 (one_pos.trans one_lt_ell)
    have := IsSuper.le_of_vertices (z := x) (θ := N * (η * s)) ((super i).mono fun y h => region_mono (a := 2) (by simp) <|
      mem_region_pi.2 fun j => mem_region_iff_height.2 (lt (h j)).le) (fun j => onChambers_pole ((κ - A / η) * (N * (η * s)) / 2) (A * a j / Real.log ℓ))
      (by positivity) fun y h => by
        obtain ⟨i', z, m, k⟩ := step i y (mem_region_pi.2 fun j => (h j).2.mem_region_of_lt (lt (h j).1)) fun j => (h j).2
        rw [sum]; linarith [ih i' z m, k (N * (η * s)) (by positivity)]
    rw [sum] at this
    linarith [mul_le_mul_of_nonneg_left (m.2.1 s o.le l) p]
  exact mul_le_of_concave (b := 0) (con i z).2 ((con i z).1 0 le_rfl)
    ((tendsto_natCast_atTop_atTop.atTop_mul_const (mul_pos e o)).frequently (.of_forall fun N => by simpa using this N i z h)) q

end SteinbergForms.Deform
