import Gln.GaussianModel.Foundations.Zeros.PeriodicPoints.Main

noncomputable section
namespace Maass.Legs.Frobenius
open GaussianFoundations GaussianFoundations.Cross Filter Topology GaussianFoundations.Rules GaussianFoundations.Rules.Square MeasureTheory Metric Set

variable {L Φ : Lin} [World L] [Sheaves L] [Tensor Φ] {Z : Flow} {C : Rules.Square L Z} {ℓ δ : ℝ} {H : Subgroup Z} {θ : Z} {κ : Measure Z}

theorem exists_slices {O : Set Z} (o : IsOpen O) (sub : O ⊆ Z.pos ⁻¹' Ioo 0 ℓ) {r : ℝ} (p : 0 < r) : ∃ (n : ℕ) (U : _root_.Fin n → Set Z),
    (∀ j, IsOpen (U j) ∧ U j ⊆ O ∧ ∀ s ∈ U j, ∀ s' ∈ U j, |Z.pos s' - Z.pos s| < r) ∧ (Pairwise fun j k => ∀ s ∈ U j, ∀ s' ∈ U k, Z.pos s ≠ Z.pos s') ∧
      volume.real O ≤ ∑ j, volume.real (U j) := by
  let U (j : _root_.Fin ⌈ℓ / r⌉₊) := O ∩ {s | Z.pos s / r ∈ Ioo (j : ℝ) (j + 1)}
  have floor {j s} (m : s ∈ U j) : ⌊Z.pos s / r⌋₊ = j := Nat.floor_eq_on_Ico _ _ (Ioo_subset_Ico_self m.2)
  refine ⟨_, U, fun j => ⟨o.inter (isOpen_Ioo.preimage (by fun_prop)), inter_subset_left, fun s ⟨_, a, b⟩ s' ⟨_, a', b'⟩ => ?_⟩,
    fun j k ne s a s' b e => ne (Fin.ext (by rw [← floor a, e, floor b])), le_trans ?_ (measureReal_iUnion_fintype_le U)⟩
  · rw [lt_div_iff₀ p] at a a'; rw [div_lt_iff₀ p] at b b'
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  refine ENNReal.toReal_mono (measure_ne_top_of_subset (iUnion_subset fun _ _ m => by exact Ioo_subset_Icc_self (sub m.1)) (Z.isCompact_setOf_pos_mem_Icc 0 ℓ).measure_ne_top)
    (measure_mono_ae ?_)
  filter_upwards [Z.measurePreserving_pos.quasiMeasurePreserving.ae ((countable_range fun k : ℕ => k * r).ae_notMem volume)] with s no m
  exact mem_iUnion.2 ⟨⟨⌊Z.pos s / r⌋₊, Nat.floor_lt_ceil_of_lt_of_pos (by gcongr; exact (sub m).2) (div_pos ((sub m).1.trans (sub m).2) p)⟩, m,
    (Nat.floor_le (div_pos (sub m).1 p).le).lt_of_ne fun e => no ⟨_, (eq_div_iff p.ne').1 e⟩, Nat.lt_floor_add_one _⟩

variable [C.Wide] [C.Subadditive] [C.Flat] [C.Cancels] [C.Composes] {x : GaussianFoundations.PPoint C.Const C.Alg Φ} (h : Cross.Orbits (fun _ : Unit => x) (fun _ => H) ℓ)
  (k : C.energy.Crosses κ) (mθ : θ ∈ H) (wt : Weight C (Z.exp θ) 1)
include h k mθ wt

theorem le_integral (pδ : 0 < δ) (short : δ ≤ ℓ / 2) {B} (b : C.energy.Tame B) (off : 1 ∉ tsupport B)
    (one : ∀ z ∈ closedBall θ⁻¹ (3 * δ) ∩ Z.pos ⁻¹' {-Z.pos θ}, 1 < B z) : 4⁻¹ / Z.exp θ * volume.real (ball (Z.real (ℓ / 2)) δ) ≤ ∫ z, B z ∂κ := by
  obtain ⟨ρ, pρ, sρ⟩ := ((isCompact_closedBall θ⁻¹ (3 * δ)).inter_right (isClosed_singleton.preimage Z.continuous_pos)).exists_thickening_subset_open
    (isOpen_lt continuous_const b.2) one
  obtain ⟨r, pr, r₀, r₁, r₂⟩ := ((eventually_lt_nhds pδ).and ((eventually_lt_nhds pρ).and ((Real.continuous_exp.tendsto' 0 1 Real.exp_zero).eventually
    (ge_mem_nhds one_lt_two)))).exists_gt
  have slab : ball (Z.real (ℓ / 2)) δ ⊆ Z.pos ⁻¹' Ioo 0 ℓ := fun s m => by
    have := abs_lt.1 ((Z.abs_pos_sub_le _ _).trans_lt m); rw [Z.pos_real] at this
    constructor <;> linarith
  obtain ⟨n, U, hU, far, full⟩ := exists_slices isOpen_ball slab pr
  replace slab j := (hU j).2.1.trans slab
  have pc : 0 < 4⁻¹ / Z.exp θ := div_pos (by simp) (Real.exp_pos _)
  refine le_of_forall_mul (4⁻¹ / Z.exp θ * n + 1) fun η hη => ?_
  have o j : IsOpenProfile ((U j).indicator fun _ => (1 : ℝ)) := ⟨indicator_nonneg (by simp), (hU j).1.lowerSemicontinuous_indicator zero_le_one,
    ⟨1, forall_mem_range.2 (indicator_le_self' (by simp))⟩,
    .intro (Z.isCompact_setOf_pos_mem_Icc 0 ℓ) fun z m => indicator_of_notMem (fun a => m (Ioo_subset_Icc_self (slab j a))) _⟩
  choose φ f wi m using fun j => exists_fin_within C (o j) hη
  have sφ j : tsupport ((4⁻¹ / Z.exp θ) • φ j) ⊆ U j := fun z a =>
    mem_of_indicator_ne_zero (((wi j).1.nonneg z).trans_lt ((wi j).3 z (tsupport_smul_subset_right (fun _ => (_ : ℝ)) _ a))).ne'
  have loc j := piece x (c := 4⁻¹) (q := 2⁻¹) (h.period () _ (inv_mem mθ)) (by simp) (by norm_num) wt b.1 (f j) (wi j) (o j) (indicator_le_self' (by simp))
    fun s s' a a' => by
      replace a := mem_of_indicator_ne_zero a; replace a' := mem_of_indicator_ne_zero a'
      have l := (hU j).2.2 s a s' a'
      have d : dist (s * θ⁻¹ * s'⁻¹) (s * θ⁻¹ * s'⁻¹ * Z.real (Z.pos s' - Z.pos s)) < r := by
        rwa [← sub_zero (_ - _), abs_sub_comm, ← Z.dist_real, ← dist_mul_left (s * θ⁻¹ * s'⁻¹), Z.real_zero, mul_one] at l
      refine ⟨le_of_lt (sρ (mem_thickening_iff.2 ⟨_, ⟨(dist_triangle_left _ _ (s * θ⁻¹ * s'⁻¹)).trans ?_, by simp; ring⟩, d.trans r₁⟩)), ?_⟩
      · have := Z.dist_mul_mul_le (s * θ⁻¹) s'⁻¹ (Z.real (ℓ / 2) * θ⁻¹) (Z.real (ℓ / 2))⁻¹
        rw [dist_mul_right s, dist_inv_inv, Z.real_comm, mul_inv_cancel_right] at this
        linarith [mem_ball.1 ((hU j).2.1 a), mem_ball.1 ((hU j).2.1 a')]
      · have := (Real.exp_le_exp.2 (abs_lt.1 l).2.le).trans r₂
        rw [Real.exp_sub, div_le_iff₀ (Real.exp_pos _)] at this
        simp only [Flow.exp]; linarith
  generalize 4⁻¹ / Z.exp θ = c at *
  have rad : Zeros.RadonOn {1}ᶜ κ := k.radon
  obtain ⟨δ', pδ', near⟩ := rad.abs_integral_crossCorrelation_sub_le isOpen_compl_singleton (b.within (subset_compl_singleton_iff.2 off)) hη
  obtain ⟨δ'', pδ'', sub⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem (ball_mem_nhds 1 pδ') ((isClosed_tsupport B).compl_mem_nhds off))
  obtain ⟨α, a, loc⟩ := ((C.eventually_diagonal pδ'').and (eventually_all.2 loc)).exists
  obtain ⟨s₁, s₂⟩ := subset_inter_iff.1 ((closure_minimal (fun _ => a.thin.near) isClosed_closedBall).trans sub)
  have d := subset_compl_iff_disjoint_right.1 s₂
  have ta : C.energy.Tame α := ⟨a.fin, a.continuous⟩
  have near := (abs_le.1 (near α (ta.within s₁))).2
  rw [show ∫ z, Zeros.corr α B z ∂κ = C.cross 0 α B from (k.len .zero ta b d).symm, show Zeros.comass α = mass α from a.comass] at near
  obtain ⟨G, wG⟩ := (wide_gt (C := C) (mass (0 + α + B))).exists
  obtain ⟨top, e₁, e₂⟩ := Crossing.plain ⟨.zero, a.fin, b.1, inf_eq_zero ta.nonneg b.nonneg d⟩ G wG
  have key : c * (∑ j, mass (φ j)) * (1 - rk (G.K α)) ≤ Sheaf.height (Sheaf.sheaf (G.K α) ⊔ Sheaf.sheaf (G.K B)) := by
    refine le_of_forall_mul (n + 2) fun ε hε => ?_
    have t := ((Sec.of C (G.bundle_kernel_of_finite a.fin)).sup (Sec.of C (G.bundle_kernel_of_finite b.1))).height; rw [top, rk_top, Nat.card_unique, Nat.cast_one] at t
    obtain ⟨F, ind, lim, loc⟩ := ((h.independent (fun _ => n) (fun _ j => c • φ j)
      (fun _ j => ⟨(wi j).1.smul pc.le, (wi j).2.const_smul (_ : ℝ), (sφ j).trans (slab j)⟩)
      (fun _ j k ne s a s' a' m => far ne s (sφ j a) s' (sφ k a') (by
        obtain ⟨_, _⟩ := slab j (sφ j a); obtain ⟨_, _⟩ := slab k (sφ k a')
        have := h.length () _ m; rw [Z.pos_mul, Z.pos_inv] at this
        linarith [this (abs_lt.2 ⟨by linarith, by linarith⟩)])) ε hε).and_eventually
      ((t.eventually (ge_mem_nhds (lt_add_of_pos_right _ hε))).and (eventually_all.2 fun j => loc j G ε hε))).exists
    have := Finset.sum_le_sum (s := .univ) fun j _ => loc j
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at this
    simp only [Fintype.sum_unique, ← Finset.mul_sum] at ind
    linarith [ind (G.K α) (G.K B)]
  have total : volume.real (ball (Z.real (ℓ / 2)) δ) - n * η ≤ ∑ j, mass (φ j) :=
    le_trans (by simpa [mass, integral_indicator (hU _).1.measurableSet] using full) (Finset.sum_le_sum fun j _ => (m j).le)
  have : c * ∑ j, mass (φ j) ≤ ∫ z, B z ∂κ + η := le_of_mul_le_mul_left (by
    linear_combination mul_le_mul_of_nonneg_left key G.width_pos.le + e₁ + near - c * (∑ j, mass (φ j)) * e₂) a.mass_pos
  grw [← total] at this; linarith

theorem mem_support (pℓ : 0 < ℓ) (nz : Z.pos θ ≠ 0) : θ ∈ (κ.restrict (Z.pos ⁻¹' {Z.pos θ})).support := by
  refine nhds_basis_closedBall.mem_measureSupport.2 fun ρ pρ => pos_iff_ne_zero.2 fun null => ?_
  obtain ⟨δ, pδ, short, small⟩ := ((eventually_le_nhds (half_pos pℓ)).and (eventually_le_nhds (show 0 < ρ / 3 by positivity))).exists_gt
  have le {B} := le_integral (B := B) h k mθ wt pδ short
  have c : IsCompact (closedBall θ⁻¹ (3 * δ) ∩ Z.pos ⁻¹' {-Z.pos θ}) := (isCompact_closedBall ..).inter_right (isClosed_singleton.preimage Z.continuous_pos)
  have off : closedBall θ⁻¹ (3 * δ) ∩ Z.pos ⁻¹' {-Z.pos θ} ⊆ {1}ᶜ := subset_compl_singleton_iff.2 (by simp [nz])
  replace null : κ (closedBall θ⁻¹ (3 * δ) ∩ Z.pos ⁻¹' {-Z.pos θ}) = 0 := by
    rw [Measure.restrict_apply measurableSet_closedBall] at null
    refine measure_mono_null (fun z m => ?_) (Measure.preimage_null_of_map_null measurable_inv.aemeasurable (k.inv ▸ withDensity_absolutelyContinuous κ _ null))
    exact ⟨mem_closedBall.2 (by rw [← dist_inv_inv, inv_inv]; linarith [mem_closedBall.1 m.1]), by simp [show Z.pos z = _ from m.2]⟩
  have pos : 0 < 4⁻¹ / Z.exp θ * volume.real (ball (Z.real (ℓ / 2)) δ) :=
    mul_pos (div_pos (by simp) (Real.exp_pos _)) (ENNReal.toReal_pos (measure_ball_pos _ _ pδ).ne' measure_ball_ne_top)
  generalize closedBall θ⁻¹ (3 * δ) ∩ Z.pos ⁻¹' {-Z.pos θ} = S at *
  obtain ⟨r, pr, s⟩ := c.exists_cthickening_subset_open isOpen_compl_singleton off
  have lim := (ENNReal.tendsto_toReal (k.radon.finite c off).ne).comp
    (tendsto_measure_cthickening_of_isClosed ⟨r, pr, (k.radon.finite c.cthickening s).ne⟩ c.isClosed)
  obtain ⟨ε, q, l, lt⟩ := ((eventually_le_nhds pr).and ((lim.const_mul 3).eventually (gt_mem_nhds (lt_of_eq_of_lt (by simp [null]) pos)))).exists_gt
  obtain ⟨f, one, cf, sf, r⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen c isOpen_thickening (self_subset_thickening q _)
  have wf := (Zeros.Within.mk f.continuous cf (fun z => (r z).1) (sf.trans (thickening_subset_cthickening ..))).smul zero_le_three
  obtain ⟨B, b, hi, lo⟩ := C.energy.exists_tame_le wf.1 wf.2 wf.3 one_pos
  have sB := (Zeros.tsupport_subset_of_le b.nonneg hi).trans wf.4
  have s := (cthickening_mono l _).trans s
  have h₁ := le b (fun m => s (sB m) rfl) fun z m => by have := lo z; simp [one m] at this; linarith
  have h₂ := norm_setIntegral_le_of_norm_le_const (f := B) (C := 3) (k.radon.finite c.cthickening s) fun z _ => by
    rw [Real.norm_of_nonneg (b.nonneg z)]; exact (hi z).trans (mul_le_of_le_one_right (by positivity) (r z).2)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z m => image_eq_zero_of_notMem_tsupport fun a => m (sB a)] at h₂
  exact (h₁.trans ((le_abs_self _).trans h₂)).not_gt lt

end Maass.Legs.Frobenius
