import Gln.GaussianModel.RankTwo.Automorphic.Measure.HaarTamagawaMeasure
import Gln.GaussianModel.RankTwo.Automorphic.Measure.ReductionTheory

noncomputable section
namespace Automorphic
open NumberField MeasureTheory Topology GaussianFoundations.Ideles RankTwoForms.Statement
open Matrix.GeneralLinearGroup (map upperRightHom)
open mixedEmbedding (mixedSpace)
open scoped Matrix ENNReal
variable {F : Type} [Field F] [NumberField F] {α E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P f : GA F → ℝ≥0∞} {H : GA F → E} {g h : GA F}
attribute [local instance] countable

variable (F) in
abbrev specialGL : Subgroup (GL (Fin 2) F) := Matrix.GeneralLinearGroup.det.ker

instance instCountableGeneralLinearGroupFinOfNatNat : Countable (GL (Fin 2) F) := 
  have : Countable (Matrix (Fin 2) (Fin 2) F) := inferInstanceAs (Countable (Fin 2 → Fin 2 → F))
  Units.val_injective.countable

theorem ratGL_injective : Function.Injective (rationalToAdelicGL2 (F := F)) := fun _ _ e =>
  Units.ext (Matrix.map_injective (AdeleRing.algebraMap_injective (𝓞 F) F) (congrArg Units.val e))

variable (F) in
theorem exists_fundamental : ∃ s : Set (GA F), MeasurableSet s ∧ ∀ g, ∃! γ : specialGL F, rationalToAdelicGL2 γ.1 * g ∈ s := by
  let Λ := (specialGL F).map rationalToAdelicGL2
  have : DiscreteTopology Λ := by
    have c (i j) : ∀ᶠ g : Λ in 𝓝 1, g.1.1 i j - (1 : Λ).1.1 i j ∈ cube F (1 / 2) :=
      (((Units.continuous_val.comp continuous_subtype_val).matrix_elem i j).sub continuous_const).tendsto' _ 0 (sub_self _) (cube_mem_nhds one_half_pos)
    refine discreteTopology_of_isOpen_singleton_one (isOpen_singleton_of_finite_mem_nhds _
      (Filter.eventually_all.2 fun i => Filter.eventually_all.2 (c i)) ((Set.finite_singleton 1).subset ?_))
    rintro ⟨_, γ, _, rfl⟩ m
    obtain rfl : γ = 1 := Units.ext (Matrix.ext fun i j => sub_eq_zero.1 (eq_zero_of_mem_cube (r := 1 / 2) (by simpa [Matrix.one_apply] using m i j) one_half_lt_one))
    exact Subtype.ext (map_one rationalToAdelicGL2)
  obtain ⟨s, t⟩ := Maass.Adelic.AdelicHaarMeasure.exists_transversal Λ
  refine ⟨Inv.inv ⁻¹' s, measurable_inv t.measurable, fun g => ?_⟩
  obtain ⟨_, ⟨γ, d, rfl⟩, m⟩ := t.meets g⁻¹
  refine ⟨⟨γ, d⟩⁻¹, by simpa using m, fun δ n => ?_⟩
  have := t.unique _ n _ m ⟨_, mul_mem δ.2 d, by simp [mul_assoc]⟩
  rw [mul_inv_rev, mul_right_inj, ← map_inv] at this
  exact inv_eq_iff_eq_inv.1 (Subtype.ext (ratGL_injective this))

variable (F) in
irreducible_def slLaw : Measure (GA F) := (slHaar F).restrict (exists_fundamental F).choose

instance : SigmaFinite (slLaw F) := by rw [slLaw_def]; infer_instance

theorem ae_det_slLaw : ∀ᵐ g ∂slLaw F, g.det = 1 := slLaw_def F ▸ ae_restrict_of_ae ae_det_slHaar

theorem lintegral_mul_tsum (m : Measurable P) (n : Measurable f) :
    ∫⁻ g, P g * ∑' γ : specialGL F, f (rationalToAdelicGL2 γ.1 * g) ∂slHaar F = ∫⁻ g, (∑' γ : specialGL F, P (rationalToAdelicGL2 γ.1 * g)) * f g ∂slHaar F := by
  simp only [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
  rw [lintegral_tsum fun _ => by fun_prop, lintegral_tsum fun _ => by fun_prop, ← (Equiv.inv _).tsum_eq]
  refine tsum_congr fun γ => ?_
  rw [← (preserving_left (h := rationalToAdelicGL2 γ.1) (by rw [det_ratGL, γ.2, map_one])).lintegral_comp (by fun_prop)]; simp

private theorem exists_weight : ∃ ρ : GA F → ℝ≥0∞, Measurable ρ ∧ (∀ g, ∑' γ : specialGL F, ρ (rationalToAdelicGL2 γ.1 * g) = 1) ∧
    ∀ P : GA F → ℝ≥0∞, ∫⁻ g, P g ∂slLaw F = ∫⁻ g, ρ g * P g ∂slHaar F := by
  classical
  obtain ⟨m, u⟩ := (exists_fundamental F).choose_spec
  refine ⟨_, measurable_one.indicator m, fun g => ?_, fun P => ?_⟩
  · obtain ⟨γ, a, b⟩ := u g
    exact (tsum_eq_single γ fun δ n => Set.indicator_of_notMem (mt (b δ) n) _).trans (Set.indicator_of_mem a _)
  · rw [slLaw_def, ← lintegral_indicator m]; simp only [Set.indicator_apply, ite_mul, Pi.one_apply, one_mul, zero_mul]

theorem lintegral_tsum_slLaw (n : Measurable f) : ∫⁻ g, ∑' γ : specialGL F, f (rationalToAdelicGL2 γ.1 * g) ∂slLaw F = ∫⁻ g, f g ∂slHaar F := by
  obtain ⟨ρ, m, o, e⟩ := exists_weight (F := F)
  simp only [e, lintegral_mul_tsum m n, o, one_mul]

theorem IsModular.lintegral_both (i : IsModular P) (m : Measurable P) {δ} (d : (rationalToAdelicGL2 δ * h).det = 1) :
    ∫⁻ g, P (rationalToAdelicGL2 δ * g * h) ∂slLaw F = ∫⁻ g, P g ∂slLaw F := by
  obtain ⟨ρ, _, o, e⟩ := exists_weight (F := F)
  rw [e P, ← (preserving_both d).lintegral_comp (by fun_prop), ← lintegral_tsum_slLaw (by fun_prop)]
  refine lintegral_congr fun g => ?_
  rw [← one_mul (P _), ← o (rationalToAdelicGL2 δ * g * h), ← ENNReal.tsum_mul_right, ← (MulAut.conjNormal δ).toEquiv.tsum_eq]
  refine tsum_congr fun γ => ?_
  rw [← i _ (MulAut.conjNormal δ γ).2]; simp [mul_assoc]

theorem IsModular.lintegral_mul (i : IsModular P) (m : Measurable P) (d : h.det = 1) : ∫⁻ g, P (g * h) ∂slLaw F = ∫⁻ g, P g ∂slLaw F := by
  simpa using i.lintegral_both m (h := h) (δ := 1) (by simpa)

theorem IsModular.comp {β : Type*} {H : GA F → α} (i : IsModular H) (f : α → β) : IsModular fun g => f (H g) := fun γ d g => congrArg f (i γ d g)

theorem identDistrib_of_lintegral {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace α] {μ ν} {f : X → α} {g : Y → α}
    (m : Measurable f) (n : Measurable g) (h : ∀ P : α → ℝ≥0∞, Measurable P → ∫⁻ x, P (f x) ∂μ = ∫⁻ y, P (g y) ∂ν) :
    ProbabilityTheory.IdentDistrib f g μ ν :=
  ⟨m.aemeasurable, n.aemeasurable, Measure.ext_of_lintegral _ fun P p => by rw [lintegral_map p m, lintegral_map p n, h P p]⟩

theorem IsModular.identDistrib [MeasurableSpace α] {H : GA F → α} (i : IsModular H) (m : Measurable H) (d : h.det = 1) :
    ProbabilityTheory.IdentDistrib (fun g => H (g * h)) H (slLaw F) (slLaw F) :=
  identDistrib_of_lintegral (by fun_prop) m fun P p => (i.comp P).lintegral_mul (p.comp m) d

theorem IsModular.integral_mul (i : IsModular H) (m : StronglyMeasurable H) (d : h.det = 1) : ∫ g, H (g * h) ∂slLaw F = ∫ g, H g ∂slLaw F := by
  borelize E; exact (i.identDistrib m.measurable d).integral_eq

theorem tsum_reduced (d : g.det = 1) (f : (Fin 2 → F) → ℝ≥0∞) :
    ∑' γ : specialGL F, (domain F).indicator (fun _ => f (γ.1.1 1)) (unipotentPart (rationalToAdelicGL2 γ.1 * g)) = ∑' v : {v : Fin 2 → F // v ≠ 0}, f v := by
  have r (b : F) (γ : GL (Fin 2) F) : (upperRightHom b * γ).1 1 = γ.1 1 := by ext1; simp [Matrix.mul_apply]
  have u {γ : GL (Fin 2) F} (o : γ.det = 1) : ∃! b, unipotentPart (rationalToAdelicGL2 (upperRightHom b * γ) * g) ∈ domain F := by
    simp only [map_mul, map_upper, mul_assoc, unipotentPart_upper_mul (g := rationalToAdelicGL2 γ * g) (by rw [map_mul, det_ratGL]; simp [o, d]), add_comm _ (unipotentPart _)]
    exact existsUnique_add_mem_domain _
  let S := {γ : specialGL F | unipotentPart (rationalToAdelicGL2 γ.1 * g) ∈ domain F}
  let j (γ : S) : {v : Fin 2 → F // v ≠ 0} := ⟨γ.1.1.1 1, (isCoprime_row γ.1.1).ne_zero⟩
  refine (tsum_subtype S fun γ => f (γ.1.1 1)).symm.trans ((Equiv.ofBijective j ⟨?_, fun v => ?_⟩).tsum_eq fun v => f v)
  · rintro ⟨⟨γ, a⟩, p⟩ ⟨⟨δ, b⟩, q⟩ e
    obtain ⟨x, rfl⟩ : ∃ x, γ = upperRightHom x * δ := ⟨_, eq_upper_mul (a.trans b.symm) (congrArg Subtype.val e)⟩
    obtain rfl : x = 0 := (u b).unique p (by rwa [AddChar.map_zero_eq_one, one_mul])
    simp only [AddChar.map_zero_eq_one, one_mul]
  · obtain ⟨γ, o, e⟩ := exists_row_eq v.2
    obtain ⟨b, m, -⟩ := u o
    exact ⟨⟨⟨_, mul_mem (det_upper b) o⟩, m⟩, Subtype.ext ((r b γ).trans e)⟩

theorem IsModular.lintegral_tsum_vec {K : GA F → (Fin 2 → Adele F) → ℝ≥0∞} (i : IsModular K) (m : Measurable K.uncurry) :
    ∫⁻ g, ∑' v : {v : Fin 2 → F // v ≠ 0}, K g (vec v g) ∂slLaw F = ∫⁻ y, lintegralConstantTerm (K · y) (ofRow y) := by
  classical
  have n : Measurable fun g => if unipotentPart g ∈ domain F then K g (g.1 1) else 0 :=
    .ite (measurable_unipotentPart measurableSet_domain) (m.comp (measurable_id.prodMk (continuous_row_adelicGL 1).measurable)) measurable_const
  refine (lintegral_congr_ae (ae_det_slLaw.mono fun g d => ?_)).trans ((lintegral_tsum_slLaw n).trans ?_)
  · exact (tsum_reduced d fun v => K g (vec v g)).symm.trans (tsum_congr fun γ => by rw [i _ γ.2, row_ratGL_mul, Set.indicator_apply])
  · rw [← preserving_ofRow.lintegral_comp n, lintegral_prod _ (n.fun_comp preserving_ofRow.1).aemeasurable]
    refine lintegral_congr_ae (ae_row_ofRow.mono fun y e => ?_)
    have (x : Adele F) : unipotentPart (upperRightHom x * ofRow y) = x := by rw [unipotentPart, row_upper_mul, e, mul_inv_cancel_right]; simp
    simp only [lintegralConstantTerm, ← lintegral_indicator measurableSet_domain, this, row_upper_mul, e, Set.indicator_apply]

instance : IsFiniteMeasure (slLaw F) := by
  obtain ⟨r, h⟩ := exists_short_vec F
  have c := isCompact_univ_pi fun _ : Fin 2 => isCompact_cube (K := F) (r := r)
  have := IsModular.lintegral_tsum_vec (K := fun _ => _) (fun _ _ _ => rfl) ((measurable_one.indicator c.measurableSet).comp measurable_snd)
  simp only [lintegralConstantTerm, setLIntegral_const, volume_domain, mul_one, lintegral_indicator_one c.measurableSet] at this
  refine ⟨lt_of_le_of_lt ?_ (this.trans_lt c.measure_lt_top)⟩
  refine lintegral_one.ge.trans (lintegral_mono_ae (ae_det_slLaw.mono fun g d => ?_))
  obtain ⟨v, n, m⟩ := h g d
  grw [← ENNReal.le_tsum ⟨v, n⟩]; simp [m]

end Automorphic
