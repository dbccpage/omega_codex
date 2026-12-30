import Gln.GaussianModel.RankTwo.Automorphic.LevelOneMaassForms.PlaneLattices.HaarMeasure

noncomputable section
namespace Automorphic.Plain
open Matrix Filter Topology MeasureTheory Set Maass.Adelic.AdelicHaarMeasure
open scoped MatrixGroups ENNReal

def Γ : Subgroup G := ofInt.range
abbrev Lat := G ⧸ Γ
abbrev Γm (N : ℕ) : Subgroup G := (CongruenceSubgroup.Gamma N).map ofInt

scoped instance : DiscreteTopology Γ := inferInstanceAs (DiscreteTopology (SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom ℝ)).range)

variable {g h : G}
@[simp] theorem mk_mul_ofInt (g γ) : ((g * ofInt γ : G) : Lat) = g := QuotientGroup.mk_mul_of_mem _ ⟨γ, rfl⟩
theorem mk_eq_mk : (g : Lat) = h ↔ ∃ γ, g * ofInt γ = h := QuotientGroup.eq.trans (exists_congr fun _ => eq_inv_mul_iff_mul_eq)
@[simp] theorem mk_mul_lower (g) (n : ℤ) : ((g * lower (n : ℝ) : G) : Lat) = g := by rw [← ofInt_lower, mk_mul_ofInt]
@[simp] theorem mk_mul_upper (g) (n : ℤ) : ((g * upper (n : ℝ) : G) : Lat) = g := by rw [← ofInt_upper, mk_mul_ofInt]
@[simp] theorem mk_mul_quarter (g : G) : ((g * quarter : G) : Lat) = g := by rw [← ofInt_quarter, mk_mul_ofInt]
@[simp] theorem mk_neg (g) : ((-g : G) : Lat) = g := by simpa using mk_mul_ofInt g (-1)
theorem periodic_horo (y) : Function.Periodic (fun θ => (horo y θ : Lat)) 1 := fun θ => by simpa [horo_add] using mk_mul_lower (horo y θ) 1

theorem finite_size_le (g : G) (R : ℝ) : {γ | size (g * ofInt γ) ≤ R}.Finite :=
  have e : IsClosedEmbedding ofInt := Real.isClosedEmbedding_intCast.specialLinearGroup_map
  (((Homeomorph.mulLeft g).isClosedEmbedding.comp e).isCompact_preimage (isCompact_size_le R)).finite_of_discrete

theorem exists_least {φ : G → ℝ} (l : ∀ g, size g ≤ φ g) (Λ : Lat) : ∃ g : G, g = Λ ∧ ∀ h : G, h = Λ → φ g ≤ φ h := by
  induction Λ using QuotientGroup.induction_on with | H g
  obtain ⟨γ, m⟩ := (tendsto_atTop.2 fun R => (finite_size_le g R).subset fun γ h => (l _).trans (le_of_not_ge h) :
    Tendsto (fun γ => φ (g * ofInt γ)) cofinite atTop).exists_forall_le
  exact ⟨g * ofInt γ, by simp, fun h e => by obtain ⟨δ, rfl⟩ := mk_eq_mk.1 e.symm; exact m δ⟩

theorem exists_reduced (Λ : Lat) : ∃ g : G, g = Λ ∧ |angle g| ≤ 1 / 2 ∧ ‖mark g‖ ≤ 8 / size g := by
  obtain ⟨g, e, m⟩ := exists_least (φ := fun g => g 0 0 ^ 2 + g 1 0 ^ 2 + (g 0 1 ^ 2 + g 1 1 ^ 2) + 4) (fun g => by
    have k (x : ℝ) : |x| ≤ x ^ 2 + 1 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
    grw [size_eq, k, k, k, k]; linarith) Λ
  wlog l : g 0 1 ^ 2 + g 1 1 ^ 2 ≤ g 0 0 ^ 2 + g 1 0 ^ 2
  · exact this Λ (g * quarter) (by simpa) (fun h e => .trans (by simp [Matrix.mul_apply]; linarith) (m h e)) (by simp [Matrix.mul_apply]; linarith)
  obtain ⟨θ, t, k⟩ : ∃ θ, |θ| ≤ 1 / 2 ∧ horo (mark g) θ = Λ :=
    ⟨_, abs_sub_round (angle g), by simpa [e] using (periodic_horo (mark g)).sub_int_mul_eq (x := angle g) (round (angle g))⟩
  have n := mark_ne_zero g
  refine ⟨_, k, by rwa [angle_horo n], ?_⟩
  replace m := m _ k
  change mark g 0 ^ 2 + mark g 1 ^ 2 ≤ _ at l
  change _ + (mark g 0 ^ 2 + mark g 1 ^ 2) + _ ≤ _ + (mark _ 0 ^ 2 + mark _ 1 ^ 2) + _ at m
  generalize mark g = y at *
  have p := sq_pos_of_ne n
  have d : (horo y θ 0 0 ^ 2 + horo y θ 1 0 ^ 2) * (y 0 ^ 2 + y 1 ^ 2) = 1 + θ ^ 2 * (y 0 ^ 2 + y 1 ^ 2) ^ 2 := by
    simp [coe_horo n]; field_simp; ring
  have w := mark_horo n θ
  generalize horo y θ = h at *
  rw [w] at m ⊢
  have u : θ ^ 2 ≤ 1 / 4 := by grw [← sq_abs, t]; norm_num
  have c j : (h 0 j ^ 2 + h 1 j ^ 2) * (y 0 ^ 2 + y 1 ^ 2) ≤ 2 ^ 2 := by
    have a {X Y : ℝ} (p : 0 < Y) (l : Y ≤ X) (d : X * Y = 1 + θ ^ 2 * Y ^ 2) : X * Y ≤ 2 ^ 2 ∧ Y * Y ≤ 2 ^ 2 := by
      have := mul_le_mul_of_nonneg_right u (sq_nonneg Y)
      constructor <;> nlinarith
    have := a p (by linarith) d
    fin_cases j
    exacts [this.1, by subst w; exact this.2]
  have s (v : Fin 2 → ℝ) i : v i ^ 2 ≤ v 0 ^ 2 + v 1 ^ 2 := by fin_cases i <;> simp [sq_nonneg]
  refine (pi_norm_le_iff_of_nonempty _).2 fun k => (le_div_iff₀' (size_pos h)).2 ?_
  have b i j : |h i j| * |y k| ≤ 2 := le_of_sq_le_sq (by grw [mul_pow, sq_abs, sq_abs, s (h · j) i, s y k, c]) two_pos.le
  simp only [size_eq, add_mul, Real.norm_eq_abs]
  grw [b, b, b, b]; norm_num

def siegel (r : ℝ) : Set G := (fun g => (mark g, angle g)) ⁻¹' Metric.closedBall 0 r ×ˢ Metric.closedBall 0 (1 / 2)
theorem volume_siegel {r : ℝ} (p : 0 ≤ r) : volume (siegel r) = .ofReal ((2 * r) ^ 2) := by
  rw [siegel, preserving_mark.measure_preimage (by measurability), Measure.volume_eq_prod, Measure.prod_prod, Real.volume_pi_closedBall _ p]; simp
theorem mem_siegel {Λ : Lat} {t : ℝ} (p : 0 < t) (l : ∀ g : G, g = Λ → t ≤ size g) : Λ ∈ (↑) '' siegel (8 / t) := by
  obtain ⟨g, e, a, b⟩ := exists_reduced Λ
  exact ⟨g, ⟨mem_closedBall_zero_iff.2 (b.trans (by grw [← l g e])), mem_closedBall_zero_iff.2 a⟩, e⟩

theorem discrete_map (K : Subgroup SL(2, ℤ)) : DiscreteTopology (K.map ofInt) :=
  DiscreteTopology.of_subset (s := (Γ : Set G)) (inferInstanceAs (DiscreteTopology Γ)) (K.map_le_range _)
theorem covol_map_le (K : Subgroup SL(2, ℤ)) [K.FiniteIndex] : covol (K.map ofInt) ≤ K.index * 64 := by
  have := discrete_map K
  refine ((measure_mono ?_).trans (quotientMeasure_image_le _ (⋃ c : _ ⧸ K, (· * (ofInt c.out)⁻¹) ⁻¹' siegel (8 / 2)))).trans ?_
  · rintro ⟨g⟩ -
    obtain ⟨h, m, e⟩ := mem_siegel (Λ := g) two_pos fun g _ => two_le_size g
    obtain ⟨γ, rfl⟩ := mk_eq_mk.1 e
    obtain ⟨k, e⟩ := QuotientGroup.mk_out_eq_mul K γ
    exact ⟨h * ofInt γ * ofInt k, mem_iUnion.2 ⟨γ, by simpa [e, mul_assoc]⟩, QuotientGroup.mk_mul_of_mem _ ⟨k, k.2, rfl⟩⟩
  · have := Fintype.ofFinite (_ ⧸ K)
    grw [measure_iUnion_fintype_le]
    simp only [measure_preimage_mul_right, volume_siegel (by norm_num : (0 : ℝ) ≤ 8 / 2)]
    norm_num [Subgroup.index]
scoped instance isLattice_map (K : Subgroup SL(2, ℤ)) [K.FiniteIndex] : IsLattice (K.map ofInt) :=
  have := discrete_map K; ⟨ne_top_of_le_ne_top (by finiteness) (covol_map_le K)⟩
scoped instance : IsLattice Γ := by rw [Γ, MonoidHom.range_eq_map]; infer_instance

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
    fun Λ => ⟨by simp [e], fun γ => Nat.find_spec (h Λ) ⟨_, γ, rfl⟩⟩⟩

def basis : Lat → G := exists_basis.choose
@[fun_prop] theorem measurable_basis : Measurable basis := exists_basis.choose_spec.1
@[simp] theorem mk_basis (Λ) : (basis Λ : Lat) = Λ := (exists_basis.choose_spec.2 Λ).1
@[fun_prop] theorem measurable_mk {Λ : Subgroup G} : Measurable ((↑) : G → G ⧸ Λ) := QuotientGroup.measurable_coe

def coord (g : G) : SL(2, ℤ) := (mk_eq_mk.1 (mk_basis g)).choose
@[simp] theorem basis_mul_coord (g : G) : basis g * ofInt (coord g) = g := (mk_eq_mk.1 (mk_basis g)).choose_spec
theorem coord_eq {γ} : coord g = γ ↔ basis g * ofInt γ = g :=
  ⟨fun e => by simp [← e], fun e => ofInt_injective (mul_left_cancel ((basis_mul_coord g).trans e.symm))⟩
@[simp] theorem coord_basis (Λ) : coord (basis Λ) = 1 := by simp [coord_eq]
@[simp] theorem coord_mul (g γ) : coord (g * ofInt γ) = coord g * γ := by simp [coord_eq, ← mul_assoc]
scoped instance instCountableSpecialLinearGroupFinOfNatNatInt_gaussianModel : Countable SL(2, ℤ) := inferInstanceAs (Countable {A : Fin 2 → Fin 2 → ℤ // Matrix.det A = 1})
theorem measurable_coord {X : Type*} [MeasurableSpace X] (F : SL(2, ℤ) → X) : Measurable fun g => F (coord g) :=
  let : MeasurableSpace SL(2, ℤ) := ⊤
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

theorem volume_altitude : ∃ C > 0, ∀ t > 0, volume.real {Λ | t ≤ altitude Λ} ≤ C / t ^ 2 := by
  have c := covol_pos Γ
  refine ⟨256 / (covol Γ).toReal, by positivity, fun t p => ?_⟩
  have := (measure_mono (s := {Λ | t ≤ altitude Λ}) fun Λ h => mem_siegel p fun g e => h.trans (e ▸ altitude_le g)).trans (quotientMeasure_image_le Γ _)
  rw [volume_siegel (by positivity), quotientMeasure_eq_smul] at this
  replace := ENNReal.toReal_le_of_le_ofReal (by positivity) this
  rw [div_right_comm, le_div_iff₀' c]
  exact (ENNReal.toReal_mul.ge.trans this).trans_eq (by ring)

theorem integrable_altitude : Integrable altitude := by
  obtain ⟨C, p, h⟩ := volume_altitude
  have n : 0 ≤ᵐ[volume] altitude := .of_forall fun _ => (size_pos _).le
  refine ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal n).2 ?_⟩
  rw [lintegral_eq_lintegral_meas_le _ n (by fun_prop)]
  refine (setLIntegral_mono (by fun_prop) fun t (q : 0 < t) => ?_).trans_lt (integrable_inv_one_add_sq.const_mul (1 + C)).restrict.lintegral_lt_top
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ((le_div_iff₀ (by positivity)).2 ?_)
  linarith [(le_div_iff₀ (by positivity)).1 (h t q), measureReal_le_one (μ := volume) (s := {Λ | t ≤ altitude Λ})]

theorem integrable_log_altitude : Integrable fun Λ => Real.log (altitude Λ) := integrable_altitude.mono' measurable_altitude.log.aestronglyMeasurable
  (.of_forall fun Λ => have := two_le_altitude Λ; (abs_of_nonneg (Real.log_nonneg (by linarith))).trans_le (Real.log_le_self (by linarith)))

end Automorphic.Plain
