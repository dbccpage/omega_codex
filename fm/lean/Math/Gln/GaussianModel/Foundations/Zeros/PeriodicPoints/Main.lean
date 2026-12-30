import Gln.GaussianModel.Foundations.Zeros.PeriodicPoints.OrbitPiece

noncomputable section
namespace GaussianFoundations.Cross
open Filter Topology Rules Square MeasureTheory Metric Set
open scoped Pointwise
variable {L : Lin} [World L] [Sheaves L] {Z : Flow} {C : Square L Z} {ℓ t : ℝ}

def classes (H : Subgroup Z) (t : ℝ) : Set Z := {z | ∃ g, ∃ u ∈ H, Z.pos u = t ∧ g * u * g⁻¹ = z}

theorem pos_of_classes {H : Subgroup Z} {z} : z ∈ classes H t → Z.pos z = t := by rintro ⟨g, u, -, e, rfl⟩; simpa

theorem isCompact_classes {H : Subgroup Z} (c : IsClosed (H : Set Z)) (t) : IsCompact (classes H t) := by
  convert (Z.isCompact_ker.prod ((Z.isCompact_preimage_pos (isCompact_singleton (x := t))).inter_right c)).image
    (f := fun p => p.1 * p.2 * p.1⁻¹) (by fun_prop)
  refine Set.ext fun z => ⟨fun ⟨g, u, m, p, e⟩ => ⟨(Z.phase g, u), ⟨Z.pos_phase g, p, m⟩, ?_⟩, fun ⟨p, m, e⟩ => ⟨_, _, m.2.2, m.2.1, e⟩⟩
  change Z.real _ * g * u * (Z.real _ * g)⁻¹ = z
  rw [mul_inv_rev, ← mul_assoc, mul_inv_eq_iff_eq_mul, ← Z.real_comm _ z, ← e]; group

theorem exists_pieces {H : Subgroup Z} (h : ∀ u ∈ H, |Z.pos u| < ℓ → Z.pos u = 0) {r : ℝ} (p : 0 < r) : ∃ (n : ℕ) (U : _root_.Fin n → Set Z),
    (∀ j, IsOpen (U j) ∧ U j ⊆ Z.pos ⁻¹' Ioo 0 ℓ ∧ ∃ z, ∀ s ∈ U j, ∃ u ∈ H, Z.pos u = 0 ∧ dist s (z * u) < r) ∧
    (Pairwise fun j k => ∀ s ∈ U j, ∀ s' ∈ U k, s⁻¹ * s' ∉ H) ∧ ℓ ≤ ∑ j, volume.real (U j) := by
  let I := H ⊓ Z.ker
  let d (z s : Z) := infDist (z⁻¹ * s) I
  have cd z : Continuous (d z) := (continuous_infDist_pt _).comp (continuous_const_mul _)
  have inv z s u (m : u ∈ I) : d z (s * u) ≤ d z s := (le_infDist ⟨1, I.one_mem⟩).2 fun y hy =>
    (infDist_le_dist_of_mem (I.mul_mem hy m)).trans (by simp [← mul_assoc])
  have ex z : ∃ ρ, volume {s | d z s = ρ} = 0 ∧ ρ ∈ Ioo 0 r := by
    simpa using ((Measure.countable_meas_level_set_pos (μ := volume) (cd z).measurable).dense_compl ℝ).exists_between p
  choose ρ null mem using ex
  have slab := Z.isCompact_preimage_pos (isCompact_Icc (a := 0) (b := ℓ))
  obtain ⟨T, cover⟩ := slab.elim_finite_subcover (fun z => {s | d z s < ρ z}) (fun z => isOpen_lt (cd z) continuous_const)
    fun z _ => mem_iUnion.2 ⟨z, by simpa [d, infDist_zero_of_mem (s := (I : Set Z)) I.one_mem] using (mem z).1⟩
  obtain ⟨n, z, hz⟩ := T.finite_toSet.fin_embedding
  let U j := Z.pos ⁻¹' Ioo 0 ℓ ∩ ({s | d (z j) s < ρ (z j)} ∩ ⋂ i < j, {s | ρ (z i) < d (z i) s})
  have far {j k} (l : j < k) s (m : s ∈ U j) s' (m' : s' ∈ U k) : s⁻¹ * s' ∉ H := fun e => by
    have := inv (z j) s _ ⟨e, h _ e (by have := m.1; have := m'.1; simp at *; grind)⟩
    rw [mul_inv_cancel_left] at this
    exact (this.trans_lt m.2.1).not_gt (mem_iInter₂.1 m'.2.2 j l)
  refine ⟨n, U, fun j => ⟨(isOpen_Ioo.preimage Z.continuous_pos).inter ((isOpen_lt (cd _) continuous_const).inter
    (isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const (cd _))), inter_subset_left, z j, fun s m => ?_⟩,
    fun j k ne s m s' m' e => ne.lt_or_gt.elim (far · s m s' m' e) (far · s' m' s m (by simpa using H.inv_mem e)), ?_⟩
  · obtain ⟨u, hu, l⟩ := (infDist_lt_iff ⟨1, I.one_mem⟩).1 m.2.1
    exact ⟨u, hu.1, hu.2, by rw [← dist_mul_left (z j), mul_inv_cancel_left] at l; exact l.trans (mem _).2⟩
  · refine le_trans ((ENNReal.ofReal_le_iff_le_toReal ((measure_mono (iUnion_subset (s := U) fun j => inter_subset_left.trans (preimage_mono Ioo_subset_Icc_self))).trans_lt
      slab.measure_lt_top).ne).1 ?_) (measureReal_iUnion_fintype_le U)
    refine le_trans (by simp [Z.volume_preimage_pos]) (measure_mono_ae (s := Z.pos ⁻¹' Ioo 0 ℓ) ?_)
    filter_upwards [ae_all_iff.2 fun j => measure_eq_zero_iff_ae_notMem.1 (null (z j))] with s ne m
    obtain ⟨y, hy, l⟩ := mem_iUnion₂.1 (cover (Ioo_subset_Icc_self m))
    obtain ⟨j, rfl⟩ := hz.ge hy
    obtain ⟨j, l, least⟩ := wellFounded_lt.has_min {j | d (z j) s < ρ (z j)} ⟨j, l⟩
    exact mem_iUnion.2 ⟨j, m, l, mem_iInter₂.2 fun i l => (lt_or_gt_of_ne (ne i)).resolve_left (least i · l)⟩

variable {β : Type} [Fintype β] {Φ : β → Lin} [∀ i, Tensor (Φ i)]

structure Orbits (x : ∀ i, PPoint C.Const C.Alg (Φ i)) (H : β → Subgroup Z) (ℓ : ℝ) : Prop where
  closed (i) : IsClosed (H i : Set Z)
  length (i) : ∀ u ∈ H i, |Z.pos u| < ℓ → Z.pos u = 0
  period (i) : ∀ u ∈ H i, ∀ X : L.Sub Unit, C.Alg X → x i (C.tr u X) = x i X
  independent (n : β → ℕ) (A : ∀ i, _root_.Fin (n i) → Z → ℝ) : (∀ i j, IsProfile (A i j) ∧ Continuous (A i j) ∧ tsupport (A i j) ⊆ Z.pos ⁻¹' Ioo 0 ℓ) →
    (∀ i, Pairwise fun j k => ∀ s ∈ tsupport (A i j), ∀ s' ∈ tsupport (A i k), s⁻¹ * s' ∉ H i) → ∀ ε > 0, ∃ᶠ F in wide C,
    ∀ X Y, ∑ i, ∑ j, F.width * (1 - rk (x i (F.Γ X ⊔ F.Γ Y) ⊔ x i (F.K (A i j)))) ≤ F.width * (1 - rk (F.Γ X ⊔ F.Γ Y)) + ε

theorem le_of_forall_mul {a b : ℝ} (k : ℝ) (h : ∀ ε > 0, a ≤ b + k * ε) : a ≤ b :=
  le_of_forall_pos_le_add fun _ p => let ⟨ε, q, l⟩ := exists_pos_mul_lt p k; by linarith [h ε q]

variable [C.Wide] [C.Subadditive] [C.Flat] [C.Cancels] [C.Composes] {x : ∀ i, PPoint C.Const C.Alg (Φ i)} {H : β → Subgroup Z} {κ : Measure Z} {w : ℝ}

theorem Orbits.le_integral (h : Orbits x H ℓ) (k : C.energy.Crosses κ) (ex : ∀ i, ∃ θ ∈ H i, Z.pos θ = t) (wt : Weight C (Real.exp t) w)
    {B} (b : C.energy.Tame B) (off : 1 ∉ tsupport B) (one : ∀ i, ∀ z ∈ classes (H i) (-t), 1 < B z) {c : ℝ} (pos : 0 < c) (lt : c < w) :
    c / Real.exp t * (Fintype.card β * ℓ) ≤ ∫ z, B z ∂κ := by
  choose θ mθ pθ using ex
  have eθ i : Z.exp (θ i) = Real.exp t := congrArg _ (pθ i)
  obtain ⟨q, l, l'⟩ := exists_between lt
  obtain ⟨δ, pδ, sδ⟩ := (isCompact_iUnion fun i => isCompact_classes (h.closed i) (-t)).exists_thickening_subset_open
    (isOpen_lt continuous_const b.2) (iUnion_subset one)
  obtain ⟨r, pr, r₁, r₂⟩ := ((eventually_lt_nhds (half_pos pδ)).and ((Continuous.tendsto' (f := fun r => Real.exp (2 * r) * q) (by fun_prop) 0 q
    (by simp)).eventually (ge_mem_nhds l'))).exists_gt
  choose n U hU far full using fun i => exists_pieces (h.length i) pr
  refine le_of_forall_mul (c / Real.exp t * ∑ i, (n i : ℝ) + 1) fun η hη => ?_
  have o i j : IsOpenProfile ((U i j).indicator fun _ => (1 : ℝ)) := ⟨indicator_nonneg (by simp), (hU i j).1.lowerSemicontinuous_indicator zero_le_one,
    ⟨1, forall_mem_range.2 (indicator_le_self' (by simp))⟩, .intro (Z.isCompact_setOf_pos_mem_Icc 0 ℓ) fun z m => indicator_of_notMem (fun a => m (Ioo_subset_Icc_self ((hU i j).2.1 a))) _⟩
  choose φ f wi m using fun i j => exists_fin_within C (o i j) hη
  have sφ i j : tsupport ((c / Real.exp t) • φ i j) ⊆ U i j := fun z a =>
    mem_of_indicator_ne_zero (((wi i j).1.nonneg z).trans_lt ((wi i j).3 z (tsupport_smul_subset_right (fun _ => (_ : ℝ)) _ a))).ne'
  have loc i j := piece (x i) (h.period i _ (inv_mem (mθ i))) pos l (eθ i ▸ wt) b.1 (f i j) (wi i j) (o i j) (indicator_le_self' (by simp)) fun s s' a a' => by
    obtain ⟨z, hz⟩ := (hU i j).2.2
    obtain ⟨u, mu, pu, d⟩ := hz s (mem_of_indicator_ne_zero a); obtain ⟨u', mu', pu', d'⟩ := hz s' (mem_of_indicator_ne_zero a')
    refine ⟨le_of_lt (sδ (mem_thickening_iff.2 ⟨z * u * (θ i)⁻¹ * (z * u')⁻¹, mem_iUnion.2
      ⟨i, z, _, mul_mem (mul_mem mu (inv_mem (mθ i))) (inv_mem mu'), by simp [pu, pu', pθ], by group⟩, (Z.dist_mul_mul_le ..).trans_lt ?_⟩)), ?_⟩
    · rw [dist_mul_right, dist_inv_inv]; linarith
    · have e := abs_le.1 ((Z.abs_pos_sub_le _ _).trans d.le); have e' := abs_le.1 ((Z.abs_pos_sub_le _ _).trans d'.le)
      rw [Z.pos_mul] at e e'; have := pos.trans l
      grw [Flow.exp, Flow.exp, ← show Real.exp (2 * r) * q ≤ w from r₂, ← mul_assoc, ← Real.exp_add]; gcongr; linarith
  have rad : Zeros.RadonOn {1}ᶜ κ := k.radon
  obtain ⟨δ', pδ', near⟩ := rad.abs_integral_crossCorrelation_sub_le isOpen_compl_singleton (b.within (subset_compl_singleton_iff.2 off)) hη
  obtain ⟨δ'', pδ'', sub⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem (ball_mem_nhds 1 pδ') ((isClosed_tsupport B).compl_mem_nhds off))
  obtain ⟨α, a, loc⟩ := ((C.eventually_diagonal pδ'').and (eventually_all.2 fun i => eventually_all.2 (loc i))).exists
  obtain ⟨s₁, s₂⟩ := subset_inter_iff.1 ((closure_minimal (fun _ => a.thin.near) isClosed_closedBall).trans sub)
  have d := subset_compl_iff_disjoint_right.1 s₂
  have ta : C.energy.Tame α := ⟨a.fin, a.continuous⟩
  have near := (abs_le.1 (near α (ta.within s₁))).2
  rw [show ∫ z, Zeros.corr α B z ∂κ = C.cross 0 α B from (k.len .zero ta b d).symm, show Zeros.comass α = mass α from a.comass] at near
  obtain ⟨G, wG⟩ := (wide_gt (C := C) (mass (0 + α + B))).exists
  obtain ⟨top, e₁, e₂⟩ := Crossing.plain ⟨.zero, a.fin, b.1, inf_eq_zero ta.nonneg b.nonneg d⟩ G wG
  have key : c / Real.exp t * (∑ i, ∑ j, mass (φ i j)) * (1 - rk (G.K α)) ≤ Sheaf.height (Sheaf.sheaf (G.K α) ⊔ Sheaf.sheaf (G.K B)) := by
    refine le_of_forall_mul (∑ i, (n i : ℝ) + 2) fun ε hε => ?_
    have t := ((Sec.of C (G.bundle_kernel_of_finite a.fin)).sup (Sec.of C (G.bundle_kernel_of_finite b.1))).height; rw [top, rk_top, Nat.card_unique, Nat.cast_one] at t
    obtain ⟨F, ind, lim, loc⟩ := ((h.independent n (fun i j => (c / Real.exp _) • φ i j)
      (fun i j => ⟨(wi i j).1.smul (by positivity), (wi i j).2.const_smul (_ : ℝ), (sφ i j).trans (hU i j).2.1⟩)
      (fun i j k ne s a s' a' => far i ne s (sφ i j a) s' (sφ i k a')) ε hε).and_eventually
      ((t.eventually (ge_mem_nhds (lt_add_of_pos_right _ hε))).and (eventually_all.2 fun i => eventually_all.2 fun j => loc i j G ε hε))).exists
    have := Finset.sum_le_sum (s := .univ) fun i _ => Finset.sum_le_sum (s := .univ) fun j _ => loc i j
    simp only [eθ, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at this ind
    linarith [ind (G.K α) (G.K B)]
  have total : Fintype.card β * ℓ - (∑ i, (n i : ℝ)) * η ≤ ∑ i, ∑ j, mass (φ i j) := by
    refine le_trans ?_ (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (m i j).le)
    simpa [mass, integral_indicator (hU _ _).1.measurableSet, Finset.sum_mul] using Finset.sum_le_sum (s := .univ) fun i _ => full i
  have : c / Real.exp t * ∑ i, ∑ j, mass (φ i j) ≤ ∫ z, B z ∂κ + η := le_of_mul_le_mul_left (by
    linear_combination mul_le_mul_of_nonneg_left key G.width_pos.le + e₁ + near - c / Real.exp t * (∑ i, ∑ j, mass (φ i j)) * e₂) a.mass_pos
  grw [← total] at this; linarith

theorem Orbits.le_measure (h : Orbits x H ℓ) (k : C.energy.Crosses κ) (n : 0 ≤ ℓ) (p : 0 < t) (ex : ∀ i, ∃ θ ∈ H i, Z.pos θ = t)
    (wt : Weight C (Real.exp t) w) : .ofReal (Fintype.card β * ℓ * w) ≤ κ (⋃ i, classes (H i) t) := by
  rcases le_or_gt w 0 with l | pos
  · simp [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ Fintype.card β * ℓ) l)]
  have c := isCompact_iUnion fun i => isCompact_classes (h.closed i) (-t)
  have at' z (m : z ∈ ⋃ i, classes (H i) (-t)) : Z.pos z = -t := (mem_iUnion.1 m).elim fun _ => pos_of_classes
  have off : ⋃ i, classes (H i) (-t) ⊆ {1}ᶜ := subset_compl_singleton_iff.2 fun m => p.ne' (by simpa using at' _ m)
  refine le_trans ?_ (measure_mono (s := (·⁻¹) ⁻¹' ⋃ i, classes (H i) (-t)) fun z m => ?_); swap
  · obtain ⟨i, g, u, m, p, e⟩ := mem_iUnion.1 m
    exact mem_iUnion.2 ⟨i, g, u⁻¹, inv_mem m, by simp [p], inv_injective (by rw [← show _ = z⁻¹ from e]; group)⟩
  have le {B : Z → ℝ} b o (one : ∀ z ∈ ⋃ i, classes (H i) (-t), 1 < B z) {c} := h.le_integral (c := c) k ex wt b o fun i z m => one z (mem_iUnion.2 ⟨i, m⟩)
  generalize ⋃ i, classes (H i) (-t) = S at *
  rw [← Measure.map_apply measurable_inv c.measurableSet, k.inv, withDensity_apply _ c.measurableSet,
    setLIntegral_congr_fun (g := fun _ => .ofReal (Real.exp t)) c.measurableSet fun z m => by simp [Flow.exp, at' z m, Real.exp_neg], setLIntegral_const,
    ← ofReal_measureReal (k.radon.finite c off).ne, ← ENNReal.ofReal_mul (Real.exp_nonneg t)]
  gcongr ENNReal.ofReal ?_
  obtain ⟨δ, pδ, s⟩ := c.exists_cthickening_subset_open isOpen_compl_singleton off
  have lim := (ENNReal.tendsto_toReal (k.radon.finite c off).ne).comp
    (tendsto_measure_cthickening_of_isClosed ⟨δ, pδ, (k.radon.finite c.cthickening s).ne⟩ c.isClosed)
  refine le_of_tendsto_of_tendsto (b := 𝓝[>] (0 : ℝ)) (f := fun ε => Fintype.card β * ℓ * (w - ε))
    (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp)))
    (tendsto_nhdsWithin_of_tendsto_nhds ((Continuous.tendsto' (f := fun ε => Real.exp t * (1 + 2 * ε)) (by fun_prop) _ _ (by simp)).mul lim)) ?_
  filter_upwards [Ioo_mem_nhdsGT pδ, Ioo_mem_nhdsGT pos] with ε ⟨q, l⟩ ⟨_, l'⟩
  obtain ⟨f, one, cf, sf, r⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen c isOpen_thickening (self_subset_thickening q _)
  have wf := (Zeros.Within.mk f.continuous cf (fun z => (r z).1) (sf.trans (thickening_subset_cthickening ..))).smul (show 0 ≤ 1 + 2 * ε by positivity)
  obtain ⟨B, b, hi, lo⟩ := C.energy.exists_tame_le wf.1 wf.2 wf.3 q
  have sB := (Zeros.tsupport_subset_of_le b.nonneg hi).trans wf.4
  have s := (cthickening_mono l.le _).trans s
  have h₁ := le b (fun m => s (sB m) rfl) (fun z m => by have := lo z; simp [one m] at this; linarith) (sub_pos.2 l') (sub_lt_self _ q)
  have h₂ := norm_setIntegral_le_of_norm_le_const (f := B) (C := 1 + 2 * ε) (k.radon.finite c.cthickening s) fun z _ => by
    rw [Real.norm_of_nonneg (b.nonneg z)]; exact (hi z).trans (mul_le_of_le_one_right (by positivity) (r z).2)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z m => image_eq_zero_of_notMem_tsupport fun a => m (sB a)] at h₂
  have := h₁.trans ((le_abs_self _).trans h₂)
  rw [div_mul_eq_mul_div, div_le_iff₀ (Real.exp_pos t), Measure.real] at this
  simp only [Function.comp]; linarith

end GaussianFoundations.Cross
