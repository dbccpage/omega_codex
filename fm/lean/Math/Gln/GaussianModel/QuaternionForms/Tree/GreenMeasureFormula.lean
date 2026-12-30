import Gln.GaussianModel.QuaternionForms.Tree.GreenMeasureLimit

noncomputable section
namespace QuaternionForms.Ram
open Set Function MeasureTheory Topology Filter
open scoped ENNReal
set_option linter.unusedSectionVars false

variable {F E D : Type} [VField F] [VComplete F] [VField E] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [Scaled.Discrete D]
  {S : Scaling F D} (Δ : Disc S) {r s : ℝ} {c : Const F →ᵣ 𝒪 E} {x y z : Point c} {μ : Measure D} {σ γ γ' γ'' : D}

theorem functional_eq_iff_map_eq_restrict_inertia (h : μ (inertia D) ≠ ∞) (m : Measure (inertia D)) [IsFiniteMeasure m] (f : C(inertia D, inertia D)) {g : D → D} (k : Measurable g)
    (e : ∀ σ, f σ = g σ) : (∀ φ, fn m (.comp φ f) = du μ φ) ↔ (m.map Subtype.val).map g = μ.restrict (inertia D) := by
  have := isFinite_measureOnInertia.2 h
  rw [Measure.map_map k measurable_subtype_coe, show g ∘ Subtype.val = Subtype.val ∘ f from (funext e).symm,
    ← Measure.map_map measurable_subtype_coe f.measurable, ← map_measureOnInertia, emb.map_injective.eq_iff]
  have e (φ : C(inertia D, ℝ)) : fn m (φ.comp f) = fn (m.map f) φ := by simp [fn_apply, integral_map f.measurable.aemeasurable φ.continuous.aestronglyMeasurable]
  simp only [e]
  exact ⟨fun h => eq_of_fn_eq (DFunLike.ext _ _ h), fun h _ => by rw [h]; rfl⟩

theorem mem_stab_measureFunctional (h : μ (inertia D) ≠ ∞) {σ : inertia D} : σ ∈ stab (du μ) ↔ (μ.restrict (inertia D)).map (· * σ.1) = μ.restrict (inertia D) := by
  have := isFinite_measureOnInertia.2 h
  simpa only [map_measureOnInertia] using! functional_eq_iff_map_eq_restrict_inertia h (onI μ) ⟨(· * σ), by fun_prop⟩ (measurable_mul_const σ.1) fun _ => rfl

theorem mem_ram {σ : inertia D} : σ.1 ∈ Δ.ram s ↔ σ ∈ (rays Δ).L s := by
  refine ⟨fun h => (rays Δ).mem_L.2 fun p => ?_, fun h => ⟨σ.2, fun E _ c x y t l => ?_⟩⟩
  · have g := generic_ray Δ p
    have e := (greenFunctionAt_unit Δ).symm.trans g.overlap_self
    rw [Δ.greenAt_eq] at e
    rw [rays_ν, nu, gd, Δ.greenAt_eq, mem_stab_measureFunctional (by simp [e])]
    exact h.2 _ _ ((depthAt_of_mem_space g.mem).trans (by simp [Point.depth])) e.le
  obtain z | z := eq_or_ne (Δ.overlap x y) 0
  · simp [Measure.restrict_eq_zero.2 z]
  have f := ne_top_of_le_ne_top ENNReal.ofReal_ne_top l
  have p := ENNReal.toReal_pos z f
  exact (mem_stab_measureFunctional f).1 ((below_nu Δ (y := .ground E) (a := x) (b := y) (by simpa) (by simp [f]) p).stab_le ((rays Δ).mem_L.1
    ((rays Δ).descends.anti (ENNReal.toReal_le_of_le_ofReal (ENNReal.ofReal_pos.1 (z.bot_lt.trans_le l)).le l) h) p))

theorem _root_.QuaternionForms.Disc.ram_le (s : ℝ) : Δ.ram s ≤ inertia D := fun _ => And.left

theorem ram_eq : Δ.ram = fun s => ((rays Δ).L s).map (inertia D).subtype := funext fun _ =>
  le_antisymm (fun σ m => ⟨⟨σ, m.1⟩, (mem_ram Δ).1 m, rfl⟩) (Subgroup.map_le_iff_le_comap.2 fun _ => (mem_ram Δ).2)

theorem _root_.QuaternionForms.Disc.descends_ram : Descends Δ.ram := ram_eq Δ ▸ (rays Δ).descends.map _ continuous_subtype_val

@[simp] theorem _root_.QuaternionForms.Disc.ram_zero : Δ.ram 0 = inertia D := (Δ.ram_le 0).antisymm fun σ m => (mem_ram Δ (σ := ⟨σ, m⟩)).2 (by simp [Rays.mem_L])

theorem map_spread_L (A) : (spread (rays Δ).L A).map Subtype.val = spread Δ.ram A := ram_eq Δ ▸ (rays Δ).descends.map_spread (inertia D).subtype continuous_subtype_val A

def tip := mv S (.tensor _) (rays Δ).exists_base.choose.1 (ray Δ 1)

theorem generic_tensor_tip : Generic Δ (.tensor _) (.ground F) (.id F) 1 (tip Δ) := (generic_ray Δ one_pos).move _

def mixing : Measure D := (Δ.greenAt ((Vars.tensor _).var ()) ((Vars.tensor _).old (.id F)) (tip Δ)).restrict (inertia D)

instance : IsProbabilityMeasure (mixing Δ) := ⟨by simpa [mixing, greenFunctionAt_unit] using (generic_tensor_tip Δ).overlap_self⟩
instance : IsFiniteMeasure (onI (mixing Δ)) := isFinite_measureOnInertia.2 (by simp)
theorem map_mixing : (onI (mixing Δ)).map Subtype.val = mixing Δ := by simp [map_measureOnInertia, mixing]
theorem functional_mixing_eq_gd : du (mixing Δ) = gd Δ (.tensor _) (tip Δ) (.id F) := congrArg fn (emb.map_injective (by rw [map_mixing, map_measureOnInertia]; rfl))

theorem centred (p : 1 < s) : (rays Δ).Centred (fn (onI (mixing Δ) + spread (rays Δ).L (Ioc 1 s))) s := by
  rw [fn_add, ← du, functional_mixing_eq_gd, tip, greenDistribution_move]; exact (rays Δ).exists_base.choose_spec s p

theorem sheet_iff (e : Δ.overlap x y = .ofReal s) (p : 1 < s) {γ : inertia D} :
    Δ.Sheet (mixing Δ) x y γ ↔ (rays Δ).Centred (du (Δ.green x y) ∘L lt γ⁻¹) s := by
  have f := e.trans_ne ENNReal.ofReal_ne_top
  have k := functional_eq_iff_map_eq_restrict_inertia f (onI (mixing Δ) + spread (rays Δ).L (Ioc 1 s)) ⟨(γ * ·), by fun_prop⟩ (measurable_const_mul γ.1) fun _ => rfl
  rw [Measure.map_add _ _ measurable_subtype_coe, map_mixing, map_spread_L] at k
  have t : (Δ.overlap x y).toReal = s := by simp [e, (one_pos.trans p).le]
  refine ⟨fun h => ?_, fun h => ⟨γ.2, f, t ▸ (k.1 fun φ => ?_).symm⟩⟩
  · convert centred Δ p using 1; ext φ
    exact (k.2 (t ▸ h.green).symm _).symm.trans (congrArg _ (by ext; simp))
  · rw [h.unique p (centred Δ p)]; exact congrArg (du _) (by ext; simp)

def IsSheetOrPole (x y : Point c) (γ : inertia D) : Prop := x = S.move γ y ∨ Δ.Sheet (mixing Δ) x y γ

theorem exists_isSheetOrPole (t : y.depth = 1) (d : 1 < Δ.overlap x y) : ∃ γ, IsSheetOrPole Δ x y γ := by
  obtain f | f := eq_or_ne (Δ.overlap x y) ∞
  · exact (exists_pole Δ f).imp fun _ => .inl
  have p := ENNReal.toReal_strict_mono f d
  obtain ⟨γ, h⟩ := exists_centred Δ (y := .ground E) (a := x) (b := y) (by simpa) (by simp [f]) p
  exact ⟨γ⁻¹, .inr ((sheet_iff Δ (ENNReal.ofReal_toReal f).symm p).2 (by simpa using h))⟩

theorem isSheetOrPole_mul {γ γ' γ''} (t : y.depth = 1) (p : 1 < s) (d : .ofReal s ≤ Δ.overlap x y) (d' : .ofReal s ≤ Δ.overlap y z) (a : IsSheetOrPole Δ x y γ)
    (b : IsSheetOrPole Δ y z γ') (k : IsSheetOrPole Δ x z γ'') : ↑(γ''⁻¹ * (γ * γ')) ∈ Δ.ram s := by
  refine (mem_ram Δ).2 ((rays Δ).descends.left fun u l => ?_)
  obtain ⟨r, m, l⟩ := exists_between (max_lt l p)
  have f {x y : Point c} {γ} (d : .ofReal s ≤ Δ.overlap x y) (a : IsSheetOrPole Δ x y γ) : Links Δ (.ground E) r x y γ⁻¹ := by
    refine ⟨by simpa using ((ENNReal.ofReal_lt_ofReal_iff (one_pos.trans p)).2 l).trans_le d, a.imp (by rintro rfl; simp [Point.EqAt]) fun a => ?_⟩
    exact ⟨_, by simp [a.finite], (sheet_iff Δ (ENNReal.ofReal_toReal a.finite).symm (p.trans_le ((ENNReal.ofReal_le_iff_le_toReal a.finite).1 d))).1 a⟩
  have := inv_mem (links_mul Δ (max_lt_iff.1 m).2 (by simpa) (f d a) (f d' b) (f (overlap_trans Δ d d') k))
  exact (rays Δ).descends.anti (max_lt_iff.1 m).1.le (Subgroup.Normal.mem_comm inferInstance (by simpa [mul_assoc] using this))

theorem exists_lintegral : ∃ τ : inertia D, ∀ φ : C(inertia D, ℝ), 0 ≤ φ → 1 ∉ tsupport φ →
    ∫⁻ σ, .ofReal (φ (τ * σ)) ∂(onI (mixing Δ) + spread (rays Δ).L (Ioi 1)) = .ofReal (kappa Δ φ) := by
  choose! γ h using fun s (p : 1 < s) => (rays Δ).exists_centred_self p
  obtain ⟨U, τ, u, t⟩ := tendsto_kappa Δ γ
  refine ⟨τ, fun φ p n => tendsto_nhds_unique (Tendsto.mono_left ?_ u) (ENNReal.tendsto_ofReal (t φ n))⟩
  refine Tendsto.congr' (f₁ := fun s => ∫⁻ σ, .ofReal (φ (τ * σ)) ∂(onI (mixing Δ) + spread (rays Δ).L (Ioc 1 s))) ((eventually_gt_atTop 1).mono fun s l => ?_) ?_
  · exact (ofReal_integral_eq_lintegral_ofReal (integrable_cont (lt τ φ).continuous) (ae_of_all _ fun _ => p _)).symm.trans
      (congrArg _ ((fn_apply _ (lt τ φ)).symm.trans congr($((h s l).unique l (centred Δ l)) _)))
  simp only [lintegral_add_measure, (rays Δ).descends.lintegral_spread (f := fun σ => .ofReal (φ (τ * σ))) (by fun_prop), ← Iic_inter_Ioi,
    ← Measure.restrict_restrict measurableSet_Iic, ← withDensity_apply _ measurableSet_Iic]
  exact .const_add _ ((tendsto_measure_Iic_atTop _).trans_eq (by simp))

theorem exists_finite : ∃ τ : inertia D, (∀ C, IsClosed C → τ⁻¹ ∉ C → spread (rays Δ).L (Ioi 1) C ≠ ∞) ∧ ∀ φ : C(inertia D, ℝ), 0 ≤ φ → 1 ∉ tsupport φ →
    ∫⁻ σ, .ofReal (φ (τ * σ)) ∂(onI (mixing Δ) + spread (rays Δ).L (Ioi 1)) = .ofReal (kappa Δ φ) := by
  refine (exists_lintegral Δ).imp fun τ h => ⟨fun C k n => ?_, h⟩
  obtain ⟨φ, s, e, p⟩ := exists_tsupport_one_of_isOpen_isClosed (isOpen_compl_singleton (x := 1)) isClosed_closure.isCompact
    (k.preimage (continuous_const_mul τ⁻¹)) (by simpa)
  refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans (Measure.le_add_left (ν' := onI (mixing Δ)) le_rfl C)
    (le_trans ?_ (h φ (fun σ => (p σ).1) (by simpa using s)).le))
  exact meas_le_lintegral₀ (by fun_prop) fun σ m => by simp [e (x := τ * σ) (by simpa)]

theorem _root_.QuaternionForms.Disc.eq_one_of_mem_ram (h : ∀ s, σ ∈ Δ.ram s) : σ = 1 := by
  lift σ to inertia D using (h 0).1
  obtain ⟨τ, f, -⟩ := exists_finite Δ
  by_contra n
  obtain ⟨U, V, u, v, a, b, d⟩ := t2_separation (x := τ⁻¹) (y := σ * τ⁻¹) (by simpa using n)
  have k := (u.inter (v.preimage (continuous_const_mul σ))).isClosed_compl
  have := f _ k (by simp [a, b])
  refine (measure_union_ne_top this (t := (σ * ·) ⁻¹' (U ∩ (σ * ·) ⁻¹' V)ᶜ) ?_) ?_
  · rw [(rays Δ).descends.spread_apply (by exact k.measurableSet)] at this
    rw [(rays Δ).descends.spread_apply (measurable_const_mul σ k.measurableSet)]
    simpa only [← Measure.map_apply (measurable_const_mul σ) k.measurableSet, fun r => map_mul_left_prob ((rays Δ).descends.compact r) ((mem_ram Δ).1 (h r))]
  · rw [show _ ∪ _ = univ by grind, (rays Δ).descends.spread_univ, Real.volume_Ioi]

theorem crossing_inertia : Δ.crossing.restrict (inertia D) = (mixing Δ + spread Δ.ram (Ioi 1)).restrict {1}ᶜ := by
  obtain ⟨τ, f, h⟩ := exists_finite Δ
  have d := (rays Δ).descends
  obtain rfl : τ = 1 := Subtype.ext <| Δ.eq_one_of_mem_ram fun s => (mem_ram Δ).2 <| by_contra fun n => f _ (d.compact s).isClosed (by simpa) <| by
    rw [d.spread_apply (d.compact s).measurableSet, eq_top_iff]
    refine le_trans ?_ (lintegral_mono_set (Ioi_subset_Ioi (le_max_left 1 s)))
    simp [setLIntegral_congr_fun measurableSet_Ioi fun r (m : max 1 s < r) => prob_of_subset (d.compact r) (d.anti (max_lt_iff.1 m).2.le)]
  have o : IsOpen ({1}ᶜ ∩ inertia D : Set D) := isOpen_compl_singleton.inter Scaled.Discrete.isOpen
  have n {σ} (m : σ ∈ ({1}ᶜ ∩ inertia D : Set D)) : Point.id F ≠ S.move σ (.id F) := fun e =>
    m.1 (S.move_injective (x := .id F) (by simp [Point.depth]) (by simpa using e.symm))
  rw [PreDisc.crossing, Measure.restrict_restrict measurableSet_inertia, inter_comm, ← map_mixing, ← map_spread_L, ← Measure.map_add _ _ measurable_subtype_coe,
    ← Profile.restrict_eq_restrict (μ := (onI (mixing Δ) + spread (rays Δ).L (Ioi 1)).map Subtype.val) o (fun K s k => Δ.green_lt_top k fun _ m => n (s m))]
  · simp [emb.restrict_map, show (Subtype.val : inertia D → D) ⁻¹' inertia D = univ from eq_univ_of_forall Subtype.prop]
  intro P s
  let φ : C(inertia D, ℝ) := ⟨(P ·), by fun_prop⟩
  have e : positivePartProfile φ = P := by
    ext σ; rw [prof_apply]; split_ifs with z
    exacts [by simp [φ], (P.eq_zero_of_notMem fun m => z (s m).2).symm]
  have := h φ (fun _ => P.nonneg _) fun m => (s (tsupport_comp_subset_preimage P continuous_subtype_val m)).1 rfl
  rw [kappa, ev_green, e, show positivePartProfile (-φ) = 0 by ext; simp [prof_apply, φ]] at this
  simpa [emb.lintegral_map, (Δ.G_lt_top fun _ m => n (s m)).ne] using! this

end QuaternionForms.Ram
