import Gln.GaussianModel.RankTwo.Lattices.MinkowskiReduction
import Gln.GaussianModel.RankTwo.Lattices.CongruenceSubgroups

noncomputable section
namespace RankTwoForms.Lattices
open Matrix Filter Topology MeasureTheory Set Maass.Adelic.AdelicHaarMeasure
open scoped MatrixGroups ENNReal

abbrev Lat := G ⧸ Γ

instance countable_sl : Countable SL(2, FldInt) := Function.Injective.countable (f := fun (γ : SL(2, FldInt)) (i j : Fin 2) => γ i j) Subtype.val_injective
theorem finite_size_ofSL (g : G) (R : ℝ) : {γ | size (g * ofSL γ) ≤ R}.Finite :=
  ((Set.Finite.pi fun _ => finite_grid g 0 R).preimage (f := fun (γ : SL(2, FldInt)) (j i : Fin 2) => γ i j)
    fun γ _ δ _ e => Matrix.SpecialLinearGroup.ext γ δ fun i j => congr($e j i)).subset fun γ h j _ =>
      mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonempty _).2 fun i => (abs_le_size (g * ofSL γ) i j).trans h)
theorem ofInt_cases (γ) : ∃ δ ∈ Γ₀, ofSL δ = ofInt γ ∨ fricke * ofSL δ = ofInt γ := by
  by_cases e : γ ∈ IntMat.even
  · exact Exists.imp (fun _ => .imp_right .inl) e
  · obtain ⟨δ, m, k⟩ : IntMat.fricke⁻¹ * γ ∈ IntMat.even := by simp [IntMat.mul_mem_even, e]
    exact ⟨δ, m, .inr (by simp [k])⟩
theorem finite_size_le (g : G) (R : ℝ) : {γ | size (g * ofInt γ) ≤ R}.Finite :=
  ((((finite_size_ofSL g R).image ofSL).union ((finite_size_ofSL (g * fricke) R).image (fricke * ofSL ·))).preimage ofInt_injective.injOn).subset fun γ h =>
    have ⟨δ, _, e⟩ := ofInt_cases γ
    e.imp (fun e => ⟨δ, by rwa [mem_ofPred, e], e⟩) fun (e : fricke * _ = _) => ⟨δ, by rwa [mem_ofPred, mul_assoc, e], e⟩
instance : DiscreteTopology Γ := discreteTopology_of_isOpen_singleton_one <| isOpen_singleton_of_finite_mem_nhds _
  (((continuous_size.comp continuous_subtype_val).tendsto _).eventually_le_const (u := 3) (by norm_num)) <| by
    have := finite_size_le 1 3; simp only [one_mul] at this; exact this

variable {g h : G}
theorem mem_Γ_iff : g ∈ Γ ↔ ∃ γ, ofInt γ = g := by rw [← range_ofInt]; rfl
@[simp] theorem mk_mul_ofInt (g γ) : ((g * ofInt γ : G) : Lat) = g := QuotientGroup.mk_mul_of_mem _ (ofInt_mem γ)
theorem mk_mul_ofSL (g) {γ} (m : γ ∈ Γ₀) : ((g * ofSL γ : G) : Lat) = g := QuotientGroup.mk_mul_of_mem _ (ofSL_mem m)
theorem mk_eq_mk : (g : Lat) = h ↔ ∃ γ, g * ofInt γ = h := QuotientGroup.eq.trans (mem_Γ_iff.trans (exists_congr fun _ => eq_inv_mul_iff_mul_eq))
@[simp] theorem mk_mul_slide (g) (n : FldInt) : ((g * slide n : G) : Lat) = g := by rw [← ofInt_slide, mk_mul_ofInt]
@[simp] theorem mk_mul_upper (g) (n : FldInt) : ((g * upper (n : Adele) : G) : Lat) = g := by rw [← ofInt_upper, mk_mul_ofInt]
@[simp] theorem mk_mul_fricke (g : G) : ((g * fricke : G) : Lat) = g := by rw [← ofInt_fricke, mk_mul_ofInt]
@[simp] theorem mk_neg (g) : ((-g : G) : Lat) = g := by simpa using mk_mul_ofInt g (-1)
theorem periodic_horo (y) (n : FldInt) : Function.Periodic (fun θ => (horo y θ : Lat)) n := fun θ => by simp [horo_add]
theorem exists_smul_eq (Λ Λ' : Lat) : ∃ g ∈ IdentityComponent, g • Λ = Λ' := by
  have k (Λ : Lat) : ∃ g ∈ IdentityComponent, (g : Lat) = Λ := (exists_mul_mem_identityComponent Λ.out).elim fun _ h => ⟨_, h, by simp⟩
  obtain ⟨⟨g, a, rfl⟩, h, b, rfl⟩ := And.intro (k Λ) (k Λ')
  exact ⟨h * g⁻¹, mul_mem b (inv_mem a), by simp⟩
instance : PathConnectedSpace Lat := by
  rw [pathConnectedSpace_iff_univ, ← eq_univ_of_forall (s := (· • ((1 : G) : Lat)) '' (IdentityComponent : Set G)) (exists_smul_eq _)]
  exact isPathConnected_identityComponent.image (by fun_prop)

theorem exists_least {φ : G → ℝ} (l : ∀ g, size g ≤ φ g) (Λ : Lat) : ∃ g : G, g = Λ ∧ ∀ h : G, h = Λ → φ g ≤ φ h := by
  induction Λ using QuotientGroup.induction_on with | H g
  obtain ⟨γ, m⟩ := (tendsto_atTop.2 fun R => (finite_size_le g R).subset fun γ h => (l _).trans (le_of_not_ge h) :
    Tendsto (fun γ => φ (g * ofInt γ)) cofinite atTop).exists_forall_le
  exact ⟨g * ofInt γ, by simp, fun h e => by obtain ⟨δ, rfl⟩ := mk_eq_mk.1 e.symm; exact m δ⟩

theorem discrete_map (K : Subgroup IntMat) : DiscreteTopology (K.map ofInt) :=
  DiscreteTopology.of_subset (s := (Γ : Set G)) (inferInstanceAs (DiscreteTopology Γ)) ((K.map_le_range _).trans range_ofInt.le)
theorem covol_map (K : Subgroup IntMat) [K.FiniteIndex] : covol (K.map ofInt) = K.index * covol Γ := by
  have := discrete_map K
  have := Fintype.ofFinite (_ ⧸ K)
  have k {Λ : Subgroup G} {s} (h : Transversal Λ s) [DiscreteTopology Λ] : covol Λ = volume s := by
    rw [covol, quotientMeasure_eq (h.fundamental _), Measure.map_apply QuotientGroup.measurable_coe .univ]; simp
  obtain ⟨s, h⟩ := exists_transversal Γ
  obtain ⟨t, l, e⟩ := h.exists_sub ((K.map_le_range _).trans range_ofInt.le) (σ := fun c : _ ⧸ K => ofInt c.out) (fun _ => ofInt_mem _) (by
    intro _ m
    obtain ⟨γ, rfl⟩ := mem_Γ_iff.1 m
    simp only [← map_inv, ← map_mul, Subgroup.mem_map_iff_mem ofInt_injective]
    simp only [← QuotientGroup.eq, Quotient.out_eq, existsUnique_eq]) volume
  simpa [k l, k h, Subgroup.index] using e _ .univ
theorem volume_cusps : ∃ C ≥ 0, ∀ t > 0, quotientMeasure Γ {Λ | ∀ g : G, g = Λ → t ≤ size g} ≤ .ofReal (C / t ^ (2 * fldDeg)) := by
  obtain ⟨S, C, c, h⟩ := Reduction.exists_reduced
  obtain ⟨D, d, vol⟩ := Reduction.volume_siegelSet
  choose! m k using fun a => @Reduction.exists_mem_siegelSet a
  refine ⟨S.card * D * C ^ (2 * fldDeg), by positivity, fun t p =>
    ((measure_mono fun Λ l => ?_).trans (quotientMeasure_image_le _ (⋃ a ∈ S, (· * m a) ⁻¹' Reduction.siegelSet (C / t)))).trans ?_⟩
  · obtain ⟨γ, e, a, s, n, h⟩ := h Λ.out
    obtain ⟨δ, f, k⟩ := k a n _ (C / t) fun v => (h v).trans (div_le_div_of_nonneg_left c.le p (l _ (by simp [mk_mul_ofSL, e])))
    exact ⟨_, mem_iUnion₂.2 ⟨a, s, k⟩, by simp [mk_mul_ofSL, e, f]⟩
  · grw [measure_biUnion_finset_le]
    simp only [measure_preimage_mul_right, Finset.sum_const]
    grw [vol _ (by positivity), ← ENNReal.ofReal_nsmul]
    exact (congrArg _ (by simp [div_pow]; ring)).le
instance : IsLattice Γ := have ⟨_, _, h⟩ := volume_cusps
  ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((h 2 two_pos).trans' (measure_mono fun _ _ g _ => two_le_size g))⟩
instance isLattice_map (K : Subgroup IntMat) [K.FiniteIndex] : IsLattice (K.map ofInt) :=
  have := discrete_map K; ⟨covol_map K ▸ ENNReal.mul_ne_top (by simp) IsLattice.finite⟩

theorem exists_basis : ∃ b : Lat → G, Measurable b ∧ ∀ Λ, b Λ = Λ ∧ ∀ γ, size (b Λ) ≤ size (b Λ * ofInt γ) := by
  classical
  obtain ⟨t, d⟩ := exists_transversal Γ
  obtain ⟨s, m, e, -⟩ := d.exists_section
  obtain ⟨u, o⟩ := exists_surjective_nat Γ
  have h Λ : ∃ n, ∀ γ : Γ, size (s Λ * u n) ≤ size (s Λ * u n * γ) := by
    obtain ⟨g, k, l⟩ := exists_least (fun _ => le_rfl) Λ
    obtain ⟨n, j⟩ := o ⟨_, QuotientGroup.eq.1 ((e Λ).trans k.symm)⟩
    exact ⟨n, fun γ => by simpa [j] using l (g * γ) (by simpa)⟩
  exact ⟨_, Measurable.find (f := fun n Λ => s Λ * u n) (fun _ => by fun_prop)
    (fun _ => measurableSet_setOfPred.2 (.forall fun _ => .le' (by fun_prop) (by fun_prop))) h,
    fun Λ => ⟨by simp [e], fun γ => Nat.find_spec (h Λ) ⟨_, ofInt_mem γ⟩⟩⟩

def basis : Lat → G := exists_basis.choose
@[fun_prop] theorem measurable_basis : Measurable basis := exists_basis.choose_spec.1
@[simp] theorem mk_basis (Λ) : (basis Λ : Lat) = Λ := (exists_basis.choose_spec.2 Λ).1
@[fun_prop] theorem measurable_mk {Λ : Subgroup G} : Measurable ((↑) : G → G ⧸ Λ) := QuotientGroup.measurable_coe

def coord (g : G) : IntMat := (mk_eq_mk.1 (mk_basis g)).choose
@[simp] theorem basis_mul_coord (g : G) : basis g * ofInt (coord g) = g := (mk_eq_mk.1 (mk_basis g)).choose_spec
theorem coord_eq {γ} : coord g = γ ↔ basis g * ofInt γ = g :=
  ⟨fun e => by simp [← e], fun e => ofInt_injective (mul_left_cancel ((basis_mul_coord g).trans e.symm))⟩
@[simp] theorem coord_basis (Λ) : coord (basis Λ) = 1 := by simp [coord_eq]
@[simp] theorem coord_mul (g γ) : coord (g * ofInt γ) = coord g * γ := by simp [coord_eq, ← mul_assoc]
theorem measurable_coord {X : Type*} [MeasurableSpace X] (F : IntMat → X) : Measurable fun g => F (coord g) :=
  let : MeasurableSpace IntMat := ⊤
  measurable_from_top.comp (measurable_to_countable' fun γ => by
    simpa [preimage, coord_eq] using measurableSet_eq_fun (f := fun g : G => basis g * ofInt γ) (by fun_prop) measurable_id)

def altitude (Λ : Lat) : ℝ := size (basis Λ)
theorem altitude_le (g : G) : altitude g ≤ size g := ((exists_basis.choose_spec.2 g).2 (coord g)).trans_eq (congrArg size (basis_mul_coord g))
theorem two_le_altitude (Λ) : 2 ≤ altitude Λ := two_le_size _
theorem altitude_smul_le (g : G) (Λ) : altitude (g • Λ) ≤ size g * altitude Λ := by
  grw [show g • Λ = (g * basis Λ : G) from congrArg (g • ·) (mk_basis Λ).symm, altitude_le, size_mul_le]; rfl
@[fun_prop] theorem measurable_altitude : Measurable altitude := by unfold altitude; fun_prop
theorem isCompact_altitude_le (R : ℝ) : IsCompact {Λ | altitude Λ ≤ R} := by
  convert (isCompact_size_le R).image (QuotientGroup.continuous_mk (N := Γ))
  exact subset_antisymm (fun Λ h => ⟨basis Λ, h, by simp⟩) (forall_mem_image.2 fun g h => (altitude_le g).trans h)

theorem exists_even_basis (g : G) : ∃ h, ∃ γ ∈ Γ₀, size h ≤ size fricke * altitude g ∧ h * ofSL γ = g := by
  obtain ⟨γ, m, e | e⟩ := ofInt_cases (coord g)
  · exact ⟨basis g, γ, m, le_mul_of_one_le_left (size_pos _).le (one_le_two.trans (two_le_size _)), by simp [e]⟩
  · exact ⟨basis g * fricke, γ, m, (size_mul_le ..).trans_eq (mul_comm ..), by simp [mul_assoc, e]⟩

theorem exists_shortest : ∃ C > 0, ∀ g : G, ∃ a : Fin 2 → FldInt, a ≠ 0 ∧ ∀ v, markAt (g.1 *ᵥ fun i => a i) v ≤ C / altitude g := by
  obtain ⟨_, C, c, h⟩ := Reduction.exists_reduced
  refine ⟨C, c, fun g => ?_⟩
  obtain ⟨γ, e, a, -, n, h⟩ := h g
  refine ⟨γ.1 *ᵥ a, mt (eq_zero_of_mulVec_eq_zero (by simp)) n, fun v => ?_⟩
  exact (vec_mul_ofSL .. ▸ h v).trans (div_le_div_of_nonneg_left c.le (size_pos _) (mk_mul_ofSL g e ▸ altitude_le _))
theorem volume_altitude_pow : ∃ C > 0, ∀ t > 0, volume.real {Λ | t ≤ altitude Λ} ≤ C / t ^ (2 * fldDeg) := by
  obtain ⟨C, n, h⟩ := volume_cusps
  have c := covol_pos Γ
  refine ⟨(C + 1) / (covol Γ).toReal, by positivity, fun t p => ?_⟩
  have := (h t p).trans' (measure_mono (s := {Λ | t ≤ altitude Λ}) fun Λ (h : t ≤ _) g e => h.trans (e ▸ altitude_le g))
  rw [quotientMeasure_eq_smul] at this
  replace := ENNReal.toReal_le_of_le_ofReal (by positivity) this
  rw [div_right_comm, le_div_iff₀' c]
  exact (ENNReal.toReal_mul.ge.trans this).trans (by gcongr; simp)
theorem volume_altitude : ∃ C > 0, ∀ t > 0, volume.real {Λ | t ≤ altitude Λ} ≤ C / t ^ 2 := by
  obtain ⟨C, c, h⟩ := volume_altitude_pow
  refine ⟨C + 1, by positivity, fun t p => (le_total 1 t).elim (fun l => (h t p).trans ?_) fun l => measureReal_le_one.trans ?_⟩
  · have := fldDeg_pos; gcongr <;> grind
  · rw [one_le_div (by positivity)]; nlinarith
theorem integrable_altitude_pow : Integrable fun Λ => altitude Λ ^ fldDeg := by
  obtain ⟨C, p, h⟩ := volume_altitude_pow
  have z Λ : 0 ≤ altitude Λ := (size_pos _).le
  have n : 0 ≤ᵐ[volume] (altitude · ^ fldDeg) := .of_forall fun _ => pow_nonneg (z _) _
  refine ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal n).2 ?_⟩
  rw [lintegral_eq_lintegral_meas_le _ n (by fun_prop)]
  refine (setLIntegral_mono (by fun_prop) fun t (q : 0 < t) => ?_).trans_lt (integrable_inv_one_add_sq.const_mul (1 + C)).restrict.lintegral_lt_top
  obtain ⟨t, r, rfl⟩ : ∃ u > 0, u ^ fldDeg = t := ⟨_, by positivity, Real.rpow_inv_natCast_pow q.le fldDeg_pos.ne'⟩
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ((le_div_iff₀ (by positivity)).2 ?_)
  simp only [pow_le_pow_iff_left₀ r.le (z _) fldDeg_pos.ne', ← pow_mul']
  linarith [(le_div_iff₀ (by positivity)).1 (h t r), measureReal_le_one (μ := volume) (s := {Λ | t ≤ altitude Λ})]

theorem integrable_altitude : Integrable altitude := integrable_altitude_pow.mono' (by fun_prop) <| .of_forall fun Λ =>
  (abs_of_pos (size_pos _)).trans_le (le_self_pow₀ (one_le_two.trans (two_le_altitude Λ)) fldDeg_pos.ne')

theorem integrable_log_altitude : Integrable fun Λ => Real.log (altitude Λ) := integrable_altitude.mono' measurable_altitude.log.aestronglyMeasurable
  (.of_forall fun Λ => have := two_le_altitude Λ; (abs_of_nonneg (Real.log_nonneg (by linarith))).trans_le (Real.log_le_self (by linarith)))

end RankTwoForms.Lattices
