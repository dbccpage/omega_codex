import Gln.GaussianModel.QuaternionForms.Tree.NormalSubgroupsAndDiscs

noncomputable section
namespace QuaternionForms.Stepanov
open Set Function MeasureTheory Topology Filter Ram
open scoped ENNReal
set_option linter.unusedSectionVars false

variable {F E D B R : Type} [VField F] [VComplete F] [VField E] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [Scaled.Discrete D]
  {S : Scaling F D} {Δ : Disc S} {r s t : ℝ} {P Q : Profile D} {e : Const F →ᵣ 𝒪 E}

variable (Δ) in
structure Whole (r : ℝ) : Prop where
  one : 1 ≤ r
  ram : Δ.ram r = inertia D

theorem Whole.pos (h : Whole Δ r) : 0 < r := one_pos.trans_le h.one
theorem Whole.plain (h : Whole Δ r) : Δ.Plain := (Δ.ram_le 1).antisymm (h.ram.ge.trans (Δ.descends_ram.anti h.one))
theorem subset_of_le (h : P ≤ unit D) : tsupport P ⊆ inertia D := tsupport_unit (D := D) ▸ Profile.tsupport_mono h

theorem lintegral_inertia (k : tsupport P ⊆ inertia D) (μ : Measure D) : ∫⁻ σ in inertia D, .ofReal (P σ) ∂μ = ∫⁻ σ, .ofReal (P σ) ∂μ :=
  setLIntegral_eq_of_support_subset fun σ m => k (P.mem_tsupport (by simpa using m))

theorem lintegral_prob (k : tsupport P ⊆ inertia D) : ∫⁻ σ, .ofReal (P σ) ∂prob (inertia D) = .ofReal P.mass := by
  rw [prob_inertia, lintegral_inertia k, P.lintegral_haar]

namespace Whole
variable (h : Whole Δ r)
include h

section
variable {x y : Point e} {γ : inertia D}

theorem G_eq (k : tsupport P ⊆ inertia D) (d : y.depth = 1) (l : Δ.overlap x y ≤ .ofReal r) : Δ.G P x y = .ofReal P.mass * Δ.overlap x y := by
  rw [PreDisc.G, ← lintegral_inertia k, green_uniform Δ h.ram d l, lintegral_smul_measure, lintegral_prob k, smul_eq_mul, mul_comm]

theorem G_eq_add (k : tsupport P ⊆ inertia D) (d : y.depth = 1) (l : .ofReal r ≤ Δ.overlap x y) (g : IsSheetOrPole Δ x y γ) :
    Δ.G P x y = .ofReal P.mass * .ofReal r + (∫⁻ s in {s : ℝ | r < s ∧ ENNReal.ofReal s ≤ Δ.overlap x y}, ∫⁻ σ, .ofReal (P (γ * σ)) ∂prob (Δ.ram s)) +
      (if Δ.overlap x y = ∞ then ∞ else 0) * .ofReal (P γ) := by
  rw [PreDisc.G, ← lintegral_inertia k, h.plain.green_eq d fun _ => g, lintegral_map (by fun_prop) (by fun_prop), lintegral_add_measure,
    Δ.descends_ram.lintegral_spread (by fun_prop), ← lintegral_inter_add_sdiff _ _ (measurableSet_Iic (a := r)), lintegral_smul_measure, lintegral_dirac,
    show {r : ℝ | 0 < r ∧ ENNReal.ofReal r ≤ Δ.overlap x y} ∩ Iic r = Ioc 0 r from
      Set.ext fun s => ⟨fun m => ⟨m.1.1, m.2⟩, fun m => ⟨⟨m.1, (ENNReal.ofReal_le_ofReal m.2).trans l⟩, m.2⟩⟩,
    setLIntegral_congr_fun measurableSet_Ioc (g := fun _ => .ofReal P.mass) fun s m => ?_, setLIntegral_const, Real.volume_Ioc, sub_zero]
  · simp only [mul_one, smul_eq_mul]; congr 4; ext; have := h.pos; simp; grind
  rw [(Δ.ram_le s).antisymm (h.ram.ge.trans (Δ.descends_ram.anti m.2)), ← lintegral_prob k]
  conv_rhs => rw [← map_mul_left_prob isCompact_inertia γ.2, lintegral_map (by fun_prop) (by fun_prop)]

theorem le_G (k : tsupport P ⊆ inertia D) (d : y.depth = .ofReal t) (p : 1 ≤ t) : .ofReal P.mass * min (Δ.overlap x y) (.ofReal r) ≤ Δ.G P x y := by
  have q := one_pos.trans_le p
  obtain ⟨E', _, φ, e⟩ := exists_rescale E (inv_pos.2 q)
  have a : φ.depth ≠ 0 := by simpa [e]
  have b : φ.depth ≠ ∞ := by simp [e]
  have d : (y.map φ).depth = 1 := (NHom.depth_comp _ φ (.inr a)).trans (by rw [← Point.depth, d, e, ← ENNReal.ofReal_mul' q.le]; simp [q.ne'])
  rw [← ENNReal.mul_le_mul_iff_right a b, ← Δ.G_map φ a b, mul_left_comm, mul_min, ← overlap_map Δ φ a b]
  grw [show φ.depth ≤ 1 by simpa [e] using inv_le_one_of_one_le₀ p, one_mul]
  obtain l | l := le_or_gt (Δ.overlap (x.map φ) (y.map φ)) (.ofReal r)
  · rw [h.G_eq k d l, min_eq_left l]
  obtain ⟨γ, g⟩ := exists_isSheetOrPole Δ d (lt_of_le_of_lt (by simpa using h.one) l)
  rw [h.G_eq_add k d l.le g, min_eq_right l.le, add_assoc]; exact le_self_add
end

variable [NRing B] [NRing R] [HasConst B] {c : Const F →ᵣ B} {d : Const F →ᵣ R} {V : Vars c d Unit} {y : Pt B} [y.IsAnchored] {p : Pt R} {a b : Point c}
  {u w : Pt R → ℝ≥0∞} {M : ℝ≥0∞}

theorem lintegral_le (o : a.depthAt y = 1) (i : IsPot (V.space y) u) (l : .ofReal r ≤ Δ.GAt (unit D) b a y) (d : b.depthAt y = .ofReal t) (p : 1 ≤ t)
    (k : ∀ᶠ σ in 𝓝 1, u (V.point y (S.move σ b)) ≤ M) : ∫⁻ q, u q ∂omega Δ V y a r ≤ M := by
  obtain ⟨Q, n, k, j⟩ := ((Profile.thin_ne_zero 1).and ((Profile.thin_subset k).and (Profile.thin_subset (Scaled.Discrete.isOpen.mem_nhds (one_mem (inertia D)))))).exists
  have z : b.depthAt y ≠ 0 := by simpa [d] using one_pos.trans_le p
  have m := hasMass_cap Δ (V := V) (P := unit D) (o.trans_ne one_ne_zero) h.pos
  have := Δ.lintegral_zeros_mono (m.const_mul Q.mass_nonneg) (hasMass_pot_of_depthAt_ne_zero Δ (P := Q) z) (fun q m => by
    rw [← GAt_extendedPoint Δ m] at l
    simp only [cap, Δ.greenAt_eq_green_map, G_unit] at l ⊢
    rw [← min_overlap Δ l]; exact h.le_G j ((depthAt_of_mem_space m).trans d) p) i
  rw [zeros_mul Δ m, lintegral_smul_measure, Δ.zeros_greenFunctionAt V z] at this
  refine (ENNReal.mul_le_mul_iff_right (by simpa using n) ENNReal.ofReal_ne_top).1 (this.trans ((lintegral_map_le _ ?_).trans ?_))
  · simpa only [mv_point] using (continuous_mv (S := S) (point_mem (V := V) z)).aemeasurable
  · exact (lintegral_mono_ae (Q.ae_pos.mono fun σ m => k (Q.mem_tsupport m))).trans (by simp [mul_comm])

theorem lintegral_le_of_le (o : a.depthAt y = 1) (i : IsPot (V.space y) u) (l : .ofReal r ≤ Δ.GAt (unit D) b a y) (d : b.depthAt y = .ofReal t) (p : 1 ≤ t)
    (k : Continuous u) : ∫⁻ q, u q ∂omega Δ V y a r ≤ u (V.point y b) := le_of_forall_gt_imp_ge_of_dense fun M m => h.lintegral_le o i l d p <| by
  simpa [mv_point] using ((k.comp (continuous_mv (S := S) (point_mem (V := V) (y := y) (a := b) (by simpa [d] using one_pos.trans_le p)))).tendsto 1).eventually_le_const
    (by simpa using m)

omit h in
theorem _root_.QuaternionForms.Stepanov.zeros_le (o : a.depthAt y = 1) (i : Δ.Integrable V y u) (k : tsupport P ⊆ inertia D) (l : ∀ p ∈ V.space y, pot Δ V P a p ≤ u p) :
    Δ.zeros V y (pot Δ V P a) ≤ Δ.zeros V y u := by
  have z := o.trans_ne one_ne_zero
  have c : Continuous fun σ => V.point y (S.move σ a) := by simpa only [mv_point] using continuous_mv (S := S) (point_mem (V := V) z)
  have j := S.move_injective (o.trans_ne ENNReal.one_ne_top)
  have q (σ τ) : (V.var ()).EqAt (S.move σ (V.old a)) (V.point y (S.move τ a)) ↔ τ = σ := by
    rw [point_eq, Point.eqAt_comap, ← j.eq_iff]; simp [Point.EqAt, Point.ext_iff]
  have e := c.measurableEmbedding fun σ τ e => (q τ σ).1 (by simp only [e, q])
  have fin (Q : Profile D) : ∫⁻ p, cap Δ V Q a 1 p ∂Δ.zeros V y u ≠ ∞ := by
    obtain ⟨δ, p, f⟩ := (hasMass_pot_of_depthAt_ne_zero Δ (V := V) (P := Q) z).tendsto 1 one_pos
    have m := (Vars.hasMass_t (V := V) (K := {y})).min_const one_pos
    have := Δ.reciprocity i m ▸ Δ.zeros_min_t (V := V) (y := y) one_pos ▸ i.lt_top
    have n : max (.ofReal (Q.mass + 1)) (max δ⁻¹ 1) ≠ ∞ := by simpa using p.ne'
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top n (le_add_self.trans_lt this).ne) ((lintegral_mono_ae (Δ.ae_zeros.mono fun x m => ?_)).trans_eq (lintegral_const_mul' _ _ n))
    rw [mul_min]; refine le_min ?_ (min_le_of_right_le (by simp))
    obtain l | l := le_or_gt (V.t x) δ
    · exact min_le_of_left_le ((f x m l).2.trans (by gcongr; simp))
    · exact min_le_of_right_le (by rw [ENNReal.ofReal_one, ← ENNReal.inv_mul_cancel p.ne' l.ne_top]; gcongr; simp)
  have key (Q : Profile D) : P.measure {σ | 0 < Q σ} ≤ Δ.zeros V y u {p | pot Δ V Q a p = ∞} := by
    have m := (Δ.lowerSemicontinuous_greenAt (P := Q) (V.var ()) (V.old a)).measurable
    have t := tendsto_lintegral_filter_of_dominated_convergence (l := atTop) (F := fun (n : ℕ) p => min ((n : ℝ≥0∞)⁻¹ * pot Δ V Q a p) 1)
      (f := {p | pot Δ V Q a p = ∞}.indicator 1) _ (.of_forall fun _ => by fun_prop)
      ((eventually_ge_atTop 1).mono fun n l => ae_of_all _ fun p => min_le_min (mul_le_of_le_one_left' (by simpa)) (by simp)) (fin Q) (ae_of_all _ fun p => by
        by_cases e : pot Δ V Q a p = ∞
        · simp [e]
        · simpa [e] using (ENNReal.Tendsto.mul_const ENNReal.tendsto_inv_nat_nhds_zero (.inr e)).min (tendsto_const_nhds (x := 1)))
    have t := (ENNReal.Tendsto.mul_const (b := Δ.boundary V y u * .ofReal Q.mass) ENNReal.tendsto_inv_nat_nhds_zero (.inr (by finiteness))).add t
    rw [zero_mul, zero_add, lintegral_indicator_one (measurableSet_eq_fun m measurable_const)] at t
    refine ge_of_tendsto t ((eventually_gt_atTop 0).mono fun n p => ?_)
    have w := hasMass_cap Δ (V := V) (P := Q) z (Nat.cast_pos.2 p)
    have x := lintegral_mono_ae ((Δ.ae_zeros (V := V) (y := y) (u := cap Δ V Q a n)).mono l)
    rw [Δ.reciprocity i w, Δ.reciprocity (Δ.integrable_of_hasMass (hasMass_pot_of_depthAt_ne_zero Δ z)) w, Δ.zeros_greenFunctionAt V z, e.lintegral_map] at x
    have p : (n : ℝ≥0∞) ≠ 0 := by simpa using p.ne'
    rw [← ENNReal.mul_le_mul_iff_right p (by simp), mul_add, ← lintegral_const_mul' _ _ (by simp)]
    refine le_trans ?_ (le_add_self.trans (x.trans_eq (by simp [cap, mul_min, ENNReal.mul_inv_cancel_left p])))
    rw [← lintegral_indicator_const (measurableSet_lt measurable_const Q.measurable)]
    exact lintegral_mono (indicator_le fun σ m => by rw [cap, pot_point_eq_GAt, Δ.greenAt_eq_green_map, Δ.G_pole z (S.map_move ..) m]; simp)
  let μ := ((Δ.zeros V y u).comap fun σ => V.point y (S.move σ a)).restrict (inertia D)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 <| ne_top_of_le_ne_top (fin (unit D)) <| (e.comap_apply ..).trans_le <|
    meas_le_lintegral₀ ((Δ.lowerSemicontinuous_greenAt _ _).measurable.min measurable_const).aemeasurable <| forall_mem_image.2 fun σ m => by
      rw [← pot, pot_point_eq_GAt]; simp [Δ.greenAt_eq_green_map, overlap_move_left Δ m, overlap_self Δ z]
  rw [Δ.zeros_greenFunctionAt V z]
  refine (Measure.map_mono (le_trans (b := μ) (fun A => ?_) Measure.restrict_le_self) e.measurable).trans ((e.map_comap _).trans_le Measure.restrict_le_self)
  rw [A.measure_eq_iInf_isOpen μ]
  refine le_iInf₂ fun U s => le_iInf fun v => (measure_mono_ae (t := U ∩ inertia D) (P.ae_pos.mono fun σ p m => ⟨s m, k (P.mem_tsupport p)⟩)).trans ?_
  rw [Measure.restrict_apply v.measurableSet, (v.inter Scaled.Discrete.isOpen).measure_eq_iSup_isCompact, e.comap_apply]
  refine iSup₂_le fun K s => iSup_le fun c => ?_
  obtain ⟨Q, f, s, -⟩ := Profile.exists_bump c (v.inter Scaled.Discrete.isOpen) s
  refine (measure_mono fun σ m => by simp [f σ m]).trans ((key Q).trans (measure_mono_ae (Δ.ae_zeros.mono fun p m (e : _ = ∞) => ?_)))
  obtain ⟨σ, n, e⟩ : ∃ σ ∈ tsupport Q, (V.var ()).EqAt (S.move σ (V.old a)) p := by
    contrapose! e; rw [pot, Δ.greenAt_eq_green_map]; exact (Δ.G_lt_top e).ne
  refine ⟨σ, s n, ?_⟩
  beta_reduce; rw [← (V.mem_space.1 m).1, point_eq, Pt.comap_comap, Pt.comap_eq]
  exact Eq.trans (congrArg _ (V.hom_ext (by simp) fun _ b => by simpa using congr($e b).symm)) p.pt_hom

theorem schwarz_mean (o : a.depthAt y = 1) (o' : b.depthAt y = 1) (n : .ofReal r ≤ Δ.GAt (unit D) b a y) (i : Δ.Integrable V y u) (k : tsupport P ⊆ inertia D)
    (k' : tsupport Q ⊆ inertia D) (l : ∀ p ∈ V.space y, pot Δ V P a p ≤ u p) :
    .ofReal Q.mass * ∫⁻ q, u q ∂omega Δ V y a r + ∫⁻ σ, pot Δ V P a (V.point y (S.move σ b)) ∂Q.measure ≤
      ∫⁻ σ, u (V.point y (S.move σ b)) ∂Q.measure + .ofReal Q.mass * (.ofReal r * .ofReal P.mass) := by
  have m := hasMass_pot_of_depthAt_ne_zero Δ (V := V) (P := P) (o.trans_ne one_ne_zero)
  have : IsFiniteMeasure (Δ.zeros V y (pot Δ V P a)) := ⟨by simp [Δ.zeros_univ m]⟩
  obtain ⟨ν, e⟩ : ∃ ν, Δ.zeros V y u = ν + Δ.zeros V y (pot Δ V P a) := ⟨_, (Measure.sub_add_cancel_of_le (zeros_le o i k l)).symm⟩
  have x : .ofReal Q.mass * ∫⁻ p, cap Δ V (unit D) a r p ∂ν ≤ ∫⁻ p, pot Δ V Q b p ∂ν := by
    refine (lintegral_const_mul_le ..).trans (lintegral_mono_ae ((ae_add_measure_iff.1 (e ▸ Δ.ae_zeros)).1.mono fun q m => ?_))
    rw [← GAt_extendedPoint Δ m] at n
    simp only [cap, Δ.greenAt_eq_green_map, G_unit] at n ⊢
    rw [← min_overlap Δ n]; exact h.le_G k' ((depthAt_of_mem_space m).trans (by simpa)) le_rfl
  have x' : ∫⁻ p, cap Δ V (unit D) a r p ∂Δ.zeros V y (pot Δ V P a) ≤ .ofReal r * .ofReal P.mass :=
    (lintegral_mono fun _ => min_le_right ..).trans (by simp [Δ.zeros_univ m])
  grw [lintegral_omega Δ (o.trans_ne one_ne_zero) h.pos i, Δ.poisson_jensen V (o'.trans_ne one_ne_zero) i,
    Δ.poisson_jensen V (o'.trans_ne one_ne_zero) (Δ.integrable_of_hasMass m), Δ.boundary_of_hasMass m, e, lintegral_add_measure, lintegral_add_measure, ← x, ← x']
  exact le_of_eq (by simp; ring)

end Whole
end QuaternionForms.Stepanov
