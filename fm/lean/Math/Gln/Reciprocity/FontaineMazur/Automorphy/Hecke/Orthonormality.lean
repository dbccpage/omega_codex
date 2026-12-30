import Gln.Reciprocity.FontaineMazur.Automorphy.Hecke.LoweringOperator
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.FontaineMazur.Automorphy.ShalikaSeries.HaarMeasure
import Gln.Reciprocity.FontaineMazur.Automorphy.Basic.Topology

noncomputable section

open NumberField Finset MeasureTheory Filter
open Science.SphericalFunctions (upperUnipotent twoRho torus_conj_mem)
open LocalHarmonicAnalysis.Sph (ind)
open scoped Classical ENNReal

namespace FontaineMazurTheory.Automorphy.Hecke

variable {K : Type} [Field K] [NumberField K] {v : Place K} {n k N : ℕ} {a : Place K → Fin k → ℂ} {w W : G K n → ℂ}

theorem continuous_raise {D : ℝ} (hD : DegreeLE D w) (h : Continuous w) (a : Place K → Fin k → ℂ) : Continuous (raise a w) :=
  continuous_iff_continuousAt.2 fun g => (continuous_act (weighted n a 1 (D - degree g + 1)) h).continuousAt.congr <|
    ((continuous_degree.tendsto g).eventually_const_le (sub_one_lt _)).mono fun _ _ => (raise_eq_act hD a (by linarith)).symm

theorem continuous_lower {D : ℝ} (hD : DegreeGE D w) (h : Continuous w) (a : Place K → Fin k → ℂ) : Continuous (lower a w) :=
  continuous_iff_continuousAt.2 fun g => (continuous_act (push dual (weighted n a 1 (degree g - D + 1))) h).continuousAt.congr <|
    ((continuous_degree.tendsto g).eventually_le_const (lt_add_one _)).mono fun _ _ => (lower_eq_act hD a (by linarith)).symm

theorem continuous_component : Continuous (component v : G K n → _) :=
  Continuous.units_map _ (continuous_id.matrix_map (continuous_at v))

theorem continuous_single : Continuous (single v : _ → G K n) := LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.continuous.comp (LocalHarmonicAnalysis.NumberFieldFlath.continuous_finitePlaceEmbedding v)

theorem continuous_exponent : Continuous (exponent : Local v n → _) := continuous_iff_continuousAt.2 fun x => by
  have : IsOpen (RamanujanSelberg.KO v n : Set (Local v n)) := RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL (v := v) (n := n) ▸ SymplecticTransfer.integralGLSubgroup_open
  refine tendsto_nhds_of_eventually_eq (((this.preimage (continuous_const.mul continuous_id : Continuous (x⁻¹ * ·))).eventually_mem
    (by simp)).mono fun y hy => ?_)
  simpa using exponent_right (c := x⁻¹ * y) hy x

private theorem measurableSet_exponent (x : Local v n) (P : (Fin n → ℤ) → Prop) :
    MeasurableSet {g : G K n | P (exponent (component v g * x))} :=
  ((isOpen_discrete {μ | P μ}).preimage (continuous_exponent.comp (continuous_component.mul continuous_const))).measurableSet

private theorem component_rat {γ : GL (Fin n) K} (h : γ ∈ unipotent n K) : component v (rat K γ) ∈ upperUnipotent _ n :=
  mem_upperUnipotent_iff.2 (map_mem_unipotent _ (map_mem_unipotent _ h))

private theorem ind_injective : Function.Injective (ind (n := n)) := fun S T h => Finset.ext fun i => by
  have := congrFun h i; unfold ind at this; split_ifs at this <;> simp_all

private theorem exists_neighbours (v : Place K) (S : Finset (Fin n)) : ∃ (X : Finset (Local v n ⧸ RamanujanSelberg.KO v n)) (c : ℝ), 0 < c ∧ ∀ g : Local v n,
    #{x ∈ X | exponent (g * x.out) = exponent g + ind S} = c * RamanujanSelberg.q v ^ twoRho (ind S) ∧
    #{x ∈ X | exponent (g * dual x.out) = exponent g - ind S} = c := by
  have le : #S ≤ n := by simpa using S.card_le_univ
  have := q_pos v; have ne := root_ne_zero v
  refine ⟨(finite_orbit' (torusAt v fun i : Fin n => if (i : ℕ) < #S then 1 else 0)).toFinset,
    √(RamanujanSelberg.q v) ^ (#S * (n - #S)) / √(RamanujanSelberg.q v) ^ twoRho (ind S), by positivity, fun g => ?_⟩
  let F (ν : Fin n → ℤ) (g : Local v n) : ℂ := if exponent g = ν then 1 else 0
  have fix (ν) : Fixed (RamanujanSelberg.KO v n) (F ν) := fun c hc g => by simp only [F, exponent_right hc]
  have flat (ν μ) : FlatAt (F ν) μ := fun u hu _ g => by
    simp only [F, ← exponent_left (torus_conj_mem (ϖ := SymplecticTransfer.unif v) μ hu) (torusAt v μ * g), mul_assoc, inv_mul_cancel_left]
  have move {t} (ht : t ∈ keeping (RamanujanSelberg.KO v n)) (ν) : act t (F ν) (torusAt v (exponent g)) = act t (F ν) g := by
    obtain ⟨μ, u, hu, c, hc, rfl⟩ := exists_iwasawa g
    simp only [exponent_eq hu hc, ht _ (fix ν) c hc]; simp only [act_left, F, exponent_left hu]
  have h1 := profile_elementary (fix (exponent g + ind S)) (flat _ (exponent g)) le
  have h2 := profile_dual_elementary (fix (exponent g - ind S)) (flat _ (exponent g - 1)) le
  rw [profile, move elementary_mem] at h1
  rw [profile, move (dual_mem_keeping elementary_mem)] at h2
  have sub : twoRho (exponent g - ind S) = twoRho (exponent g) - twoRho (ind S) := by rw [eq_sub_iff_add_eq, ← twoRho_add, sub_add_cancel]
  simp [elementary, le, doubleCoset, profile, F, ind_injective.eq_iff, twoRho_add, sub, zpow_add₀ ne, zpow_sub₀ ne, div_eq_mul_inv,
    zpow_ne_zero _ ne, inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ ne)] at h1 h2
  constructor <;> apply Complex.ofReal_injective <;> push_cast <;> rw [← root]
  · rw [h1, ← root_sq, sq, mul_zpow]; field_simp
  · rw [h2, div_eq_mul_inv]

theorem lintegral_cell {f : G K n → ℝ≥0∞} (meas : Measurable f) (left : FixedBy (unipotent n K) f) (right : ∀ x g, f (g * single v x) = f g)
    (μ : Fin n → ℤ) : ∫⁻ g, (if exponent (component v g) = μ then f g else 0) ∂quotientMeasure (unipotent n K) =
      .ofReal (RamanujanSelberg.q v ^ twoRho μ) * ∫⁻ g, (if exponent (component v g) = 0 then f g else 0) ∂quotientMeasure (unipotent n K) := by
  let m (μ) := ∫⁻ g, (if exponent (component v g) = μ then f g else 0) ∂quotientMeasure (unipotent n K)
  let J (μ ν x) := ∫⁻ g, (if exponent (component v g * x) = ν then if exponent (component v g) = μ then f g else 0 else 0)
    ∂quotientMeasure (unipotent n K)
  have pos := q_pos v
  have swap (μ ν x) : J μ ν x = J ν μ x⁻¹ := by
    refine (FixedBy.lintegral_mul_right (fun γ hγ g => ?_) (single v x⁻¹)).symm.trans (lintegral_congr fun g => ?_)
    · simp only [map_mul, mul_assoc, exponent_left (component_rat hγ), left γ hγ]
    · simp only [map_mul, component_single, inv_mul_cancel_right, right, ← ite_and, and_comm]
  have fix (μ ν x) {c} (hc : c ∈ RamanujanSelberg.KO v n) : J μ ν (x * c) = J μ ν x := by simp only [J, ← mul_assoc, exponent_right hc]
  have flip (μ ν x) : J ν μ (dual x) = J μ ν x := by
    obtain ⟨c, hc, c', hc', e⟩ := exists_dual_eq x
    rw [swap, e, fix _ _ _ hc', swap, mul_inv_rev, fix _ _ _ (inv_mem hc), ← swap]
  have total {μ ν} {X : Finset (Local v n ⧸ RamanujanSelberg.KO v n)} (r : _ → Local v n) {c : ℝ}
      (h : ∀ g, exponent g = μ → #{x ∈ X | exponent (g * r x) = ν} = c) : ∑ x ∈ X, J μ ν (r x) = .ofReal c * m μ := by
    rw [← lintegral_finsetSum _ fun x _ => .ite (measurableSet_exponent _ (· = ν))
      (.ite (by simpa only [mul_one] using measurableSet_exponent (v := v) 1 (· = μ)) meas measurable_const) measurable_const,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun g => ?_
    by_cases e : exponent (component v g) = μ
    · simp [e, ← h _ e, ← sum_filter]
    · simp [e]
  have step (S μ) : m (μ + ind S) = .ofReal (RamanujanSelberg.q v ^ twoRho (ind S)) * m μ := by
    obtain ⟨X, c, c0, h⟩ := exists_neighbours v S
    rw [← ENNReal.mul_right_inj (a := .ofReal c) (by simpa) ENNReal.ofReal_ne_top, ← mul_assoc, ← ENNReal.ofReal_mul c0.le,
      ← total (ν := μ) (X := X) (fun x => dual x.out) fun g e => by simpa [e] using (h g).2,
      ← total (ν := μ + ind S) (X := X) (·.out) fun g e => e ▸ (h g).1]
    simp only [flip]
  have per (ν : Fin n → ℤ) : Function.Periodic (fun μ => ENNReal.ofReal (RamanujanSelberg.q v ^ (-twoRho μ)) * m μ) ν := by
    rw [show ν = ∑ i, ν i • ind {i} by ext; simp [ind]]
    refine sum_induction _ _ (fun _ _ => Function.Periodic.add_period) (by simp) fun i _ => Function.Periodic.zsmul (fun μ => ?_) _
    simp only [step, ← mul_assoc, ← ENNReal.ofReal_mul (zpow_pos pos _).le, ← zpow_add₀ pos.ne', twoRho_add, neg_add, neg_add_cancel_right]
  have := congrArg (ENNReal.ofReal (RamanujanSelberg.q v ^ twoRho μ) * ·) (per μ 0)
  simpa only [zero_add, ← mul_assoc, ← ENNReal.ofReal_mul (zpow_pos pos _).le, ← zpow_add₀ pos.ne', add_neg_cancel, twoRho_zero, neg_zero,
    zpow_zero, ENNReal.ofReal_one, one_mul] using this

variable (n) in
def slice (N : ℕ) (e : Place K →₀ ℕ) : Set (G K n) := {g | ∀ v, ¬Divides v N → detOrder v g = e v}

theorem measurableSet_slice (e : Place K →₀ ℕ) : MeasurableSet (slice n N e) := by
  simp only [slice, Set.setOf_forall, detOrder_eq, order_eq_sum]
  exact (isClosed_iInter fun v => isClosed_iInter fun _ => (isClosed_discrete {μ : Fin n → ℤ | ∑ i, μ i = e v}).preimage
    (continuous_exponent.comp continuous_component)).measurableSet

variable (n) in
def mass (a : Place K → Fin k → ℂ) (e : Place K →₀ ℕ) : ℝ := e.prod fun v => localMass n (a v)

theorem mass_nonneg (e : Place K →₀ ℕ) : 0 ≤ mass n a e := prod_nonneg fun _ _ => localMass_nonneg

theorem mass_single (pos : 0 < n) : mass n a (.single v 1) = ‖∑ i, a v i‖ ^ 2 := by simp [mass, localMass_one pos]

variable (K n k) in
theorem exists_mass_le : ∃ C : ℕ, ∀ a : Place K → Fin k → ℂ, (∀ v i, ‖a v i‖ ≤ 1) → ∀ e, mass n a e ≤ e.prod fun _ m => (m + 1 : ℝ) ^ C :=
  (exists_localMass_le n k).imp fun _ h _ ha _ => prod_le_prod₀ (fun _ _ => localMass_nonneg) fun v _ => h _ (ha v) _

private theorem sum_cells (z : Fin k → ℂ) (m : ℕ) (ν : Fin n → ℤ) (F : (Fin n → ℤ) → ℝ≥0∞) (hF : schur z ν = 0 → F ν = 0) :
    (if ∑ i, ν i = m then F ν else 0) = ∑ μ ∈ piAntidiag univ m, if ν = fun i => (μ i : ℤ) then F ν else 0 := by
  by_cases ne : schur z ν = 0
  · simp [hF ne]
  lift ν to Fin n → ℕ using nonneg_of_schur_ne_zero ne
  have (μ : Fin n → ℕ) : ((fun i => (ν i : ℤ)) = fun i => (μ i : ℤ)) ↔ ν = μ := by simp [funext_iff]
  simp only [this, sum_ite_eq, mem_piAntidiag, mem_univ, implies_true, and_true]; norm_cast

private theorem exists_lintegral_step (h : HasCells N a W) (wh : IsWhittaker W) (meas : Measurable W) (hv : ¬Divides v N)
    {e : Place K →₀ ℕ} (he : e v = 0) : ∃ X, ∀ m, ∫⁻ g in slice n N (.single v m + e), ‖W g‖ₑ ^ 2 ∂quotientMeasure (unipotent n K) =
      .ofReal (localMass n (a v) m) * X := by
  let Φ := (slice n N e).indicator fun g => ‖W g‖ₑ ^ 2
  let f (g : G K n) := Φ ((single v (component v g))⁻¹ * g)
  have pos := q_pos v
  have val (x y) (one : component v y = 1) : f (single v x * y) = Φ y := by simp [f, one]
  have inv {u} (hu : u ∈ unipotent n (Adele K)) (g) : Φ (u * g) = Φ g := by
    obtain ⟨x, rfl⟩ := mem_unipotent_iff_exists.1 hu
    have : upper x * g ∈ slice n N e ↔ g ∈ slice n N e := by simp [slice, detOrder_eq, order_of_unipotent (component_upper x)]
    simp only [Φ, Set.indicator_apply, this, wh x, ← ofReal_norm, norm_mul, LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK_nrm, one_mul]
  have mf : Measurable f := ((meas.enorm.pow_const 2).indicator (measurableSet_slice e)).comp
    ((continuous_single.comp continuous_component).inv.mul continuous_id).measurable
  have cell := lintegral_cell (v := v) mf (fun γ hγ g => by
    obtain ⟨x, hx, -⟩ := exists_upper_eq (component_rat (v := v) hγ)
    refine (congrArg Φ ?_).trans (inv (mul_mem (inv_mem (hx ▸ upper_mem x)) (show rat K γ ∈ _ from map_mem_unipotent _ hγ)) _)
    exact ext_components (by simp) fun w => by rcases eq_or_ne w v with rfl | ne <;> simp [component_single_ne, mul_assoc, *]) fun x' g => by
    obtain ⟨x, y, one, rfl⟩ := exists_single_mul v g
    rw [← (commute_single one x').right_comm, ← map_mul, val _ _ one, val _ _ one]
  let c (μ : Fin n → ℤ) := ENNReal.ofReal (‖schur (a v) μ‖ ^ 2 / RamanujanSelberg.q v ^ twoRho μ)
  have pointwise (m g) : (slice n N (.single v m + e)).indicator (fun g => ‖W g‖ₑ ^ 2) g =
      ∑ μ ∈ piAntidiag univ m, c (fun i => (μ i : ℕ)) * if exponent (component v g) = fun i => (μ i : ℤ) then f g else 0 := by
    refine Eq.trans ?_ ((sum_cells (a v) m (exponent (component v g)) (c · * f g) (by simp +contextual [c])).trans
      (sum_congr rfl fun μ _ => by split_ifs with e <;> simp [e]))
    obtain ⟨x, y, one, rfl⟩ := exists_single_mul v g
    have mem : single v x * y ∈ slice n N (.single v m + e) ↔ order x = m ∧ y ∈ slice n N e := by
      simp only [slice, Set.mem_setOf, detOrder_eq]
      rw [← and_forall_ne v, ← and_forall_ne v (p := fun w => ¬Divides w N → order (component w y) = e w)]
      simp +contextual [hv, one, he, component_single_ne]
    have norm : ‖W (single v x * y)‖ₑ ^ 2 = c (exponent x) * ‖W y‖ₑ ^ 2 := by
      simp only [c, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      rw [← ENNReal.ofReal_mul (by positivity), h.norm_apply hv x one, mul_pow, mul_pow, ← norm_pow, inv_pow, sq (root v ^ _), ← mul_zpow, ← sq,
        root_sq, norm_inv, norm_zpow, Complex.norm_of_nonneg pos.le, inv_mul_eq_div]
    simp only [val x y one, Φ, Set.indicator_apply, mem, norm, map_mul, component_single, one, mul_one, order_eq_sum, ite_and, mul_ite, mul_zero]
  refine ⟨∫⁻ g, (if exponent (component v g) = 0 then f g else 0) ∂quotientMeasure (unipotent n K), fun m => ?_⟩
  rw [← lintegral_indicator (measurableSet_slice _), lintegral_congr (pointwise m), lintegral_finsetSum _ fun μ _ =>
    .const_mul (.ite (by simpa only [mul_one] using measurableSet_exponent (v := v) 1 (· = fun i => (μ i : ℤ))) mf measurable_const) _,
    localMass, ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _, sum_mul]
  refine sum_congr rfl fun μ _ => ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, cell, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ (by positivity)]

theorem HasCells.lintegral_slice (h : HasCells N a W) (wh : IsWhittaker W) (meas : Measurable W) {e : Place K →₀ ℕ}
    (he : ∀ v, Divides v N → e v = 0) : ∫⁻ g in slice n N e, ‖W g‖ₑ ^ 2 ∂quotientMeasure (unipotent n K) =
      .ofReal (mass n a e) * ∫⁻ g in slice n N 0, ‖W g‖ₑ ^ 2 ∂quotientMeasure (unipotent n K) := by
  induction e using ideal_induction with
  | zero => simp [mass]
  | step v m e z hm ih =>
    obtain ⟨X, hX⟩ := exists_lintegral_step h wh meas (by simpa [hm] using he v) z
    have zero := hX 0
    rw [Finsupp.single_zero, zero_add, localMass_zero, ENNReal.ofReal_one, one_mul, ih fun w hw => Nat.eq_zero_of_add_eq_zero_left (he w hw)] at zero
    rw [hX, ← zero, mass, mass, prod_step (by simp) z, ENNReal.ofReal_mul localMass_nonneg, mul_assoc]

theorem lintegral_lower {D : ℝ} (h : HasCells N (0 : Place K → Fin k → ℂ) w) (wh : IsWhittaker w) (cont : Continuous w) (hD : DegreeGE D w)
    (ha : Omits N a) (d : (discr K).natAbs ∣ N) {e : Place K →₀ ℕ} (he : ∀ v, Divides v N → e v = 0) :
    ∫⁻ g in slice n N e, ‖lower a w g‖ₑ ^ 2 ∂quotientMeasure (unipotent n K) =
      .ofReal (mass n a e) * ∫⁻ g, ‖w g‖ₑ ^ 2 ∂quotientMeasure (unipotent n K) := by
  rw [(h.lower ha d).lintegral_slice (isWhittaker_lower a wh) (continuous_lower hD cont a).measurable he,
    setLIntegral_congr_fun (measurableSet_slice 0) (g := fun g => ‖w g‖ₑ ^ 2) fun g hg => by simp only [h.lower_eq_self ha hg],
    setLIntegral_eq_of_support_subset (s := slice n N 0) (f := fun g => ‖w g‖ₑ ^ 2) fun g hg v hv =>
      (detOrder_eq g).trans (h.order_eq_zero (by simpa using hg) hv rfl)]

end FontaineMazurTheory.Automorphy.Hecke
