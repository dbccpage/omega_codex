import Gln.GaussianModel.Ramanujan.Automorphic.Volume.Main
import Gln.GaussianModel.Ramanujan.Automorphic.HeckeLatticeSums
import Gln.GaussianModel.MaassForms.Adelic.Measure.FundamentalDomain

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Cusp
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement Matrix
open scoped MatrixGroups
variable {n : ℕ} {E : Type} [Field E] [NumberField E]

def slAt (v : Place E) : SL(n, v.adicCompletion E) →* AdelicSpecialLinear n E :=
  .mk' (fun γ => ⟨matrixAt v γ.toGL, Adele.ext
    ((arch.map_det _).trans (congr(($(compArch_matrixAt γ.toGL)).1.det).trans (by simp))) fun w => ((ev w).map_det _).trans (by
      change (comp w (matrixAt v γ.toGL)).1.det = _
      obtain rfl | ne := eq_or_ne w v <;> simp [*])⟩) fun _ _ => Subtype.ext (by simp only [map_mul]; rfl)

@[simp] theorem toGL_slAt {v : Place E} (γ : SL(n, _)) : (slAt v γ).toGL = matrixAt v γ.toGL := Units.ext rfl

variable (n E) in
structure Domain where
  haar : Measure (AdelicSpecialLinear n E)
  set : Set (AdelicSpecialLinear n E)
  [pos : haar.IsOpenPosMeasure]
  [right : haar.IsMulRightInvariant]
  left (γ) : MeasurePreserving (globalSL γ * ·) haar haar
  measurable : MeasurableSet set
  unique (g) : ∃! γ, globalSL γ * g ∈ set
  one : haar set = 1
attribute [instance] Domain.pos Domain.right

instance : Nonempty (Domain n E) := by
  obtain ⟨μ, D, _, _, left, m, u, fin⟩ := finite_volume n E
  have : μ D ≠ 0 := fun z => isOpen_univ.measure_ne_zero μ Set.univ_nonempty <|
    measure_mono_null (fun g _ => Set.mem_iUnion.2 (u g).exists) (measure_iUnion_null fun γ => (left γ).preimage_null z)
  have _ := Measure.isOpenPosMeasure_smul μ (ENNReal.inv_ne_zero.2 fin.ne)
  exact ⟨(μ D)⁻¹ • μ, D, fun γ => (left γ).smul_measure _, m, u, ENNReal.inv_mul_cancel this fin.ne⟩

namespace Domain
variable (D : Domain n E)

def back (g : AdelicSpecialLinear n E) : SL(n, E) := (D.unique g).choose

def point (g : AdelicSpecialLinear n E) : D.set := ⟨globalSL (D.back g) * g, (D.unique g).choose_spec.1⟩

theorem back_eq {g γ} : D.back g = γ ↔ globalSL γ * g ∈ D.set := ⟨fun e => e ▸ (D.point g).2, (D.unique g).unique (D.point g).2⟩

theorem back_mul (γ g) : D.back (globalSL γ * g) * γ = D.back g := (D.back_eq.2 (by rw [map_mul, mul_assoc]; exact (D.point _).2)).symm
theorem point_mul (γ g) : D.point (globalSL γ * g) = D.point g := Subtype.ext (by simp only [point, ← D.back_mul γ g, map_mul, mul_assoc])
@[simp] theorem point_val (ω : D.set) : D.point ω = ω := Subtype.ext (by simp [point, (D.back_eq (g := ω) (γ := 1)).2 (by simp)])

theorem measurableSet_back (γ) : MeasurableSet {g | D.back g = γ} := by simp only [back_eq]; exact (D.left γ).measurable D.measurable

theorem measurable_point : Measurable D.point := by
  let : MeasurableSpace SL(n, E) := ⊤
  exact .subtype_mk <| (measurable_from_prod_countable_left (f := fun p : AdelicSpecialLinear n E × SL(n, E) => globalSL p.2 * p.1)
    fun γ => (D.left γ).measurable).comp (measurable_id.prodMk (measurable_to_countable' D.measurableSet_back))

instance : MulAction (AdelicSpecialLinear n E) D.set where
  smul g ω := D.point (ω * g⁻¹)
  one_smul ω := (congrArg D.point (by simp)).trans (D.point_val ω)
  mul_smul g h ω := (D.point_mul (D.back (ω * h⁻¹)) _).symm.trans <| congrArg D.point (by
    change _ = globalSL _ * _ * _
    simp only [_root_.mul_inv_rev, mul_assoc])

theorem smul_def (g : AdelicSpecialLinear n E) (ω : D.set) : g • ω = D.point (ω * g⁻¹) := rfl

instance : MeasurableConstSMul (AdelicSpecialLinear n E) D.set := ⟨fun _ => D.measurable_point.comp (measurable_subtype_coe.mul_const _)⟩

instance : StandardBorelSpace D.set := have := Maass.Adelic.AdelicHaarMeasure.polish (G := AdelicSpecialLinear n E); D.measurable.standardBorel

def measure : Measure D.set := D.haar.comap Subtype.val

theorem measure_apply (s : Set D.set) : D.measure s = D.haar (D.point ⁻¹' s ∩ D.set) := by
  rw [measure, comap_subtype_coe_apply D.measurable, Set.inter_comm, ← Subtype.image_preimage_coe, Set.preimage_preimage]
  simp

instance : IsProbabilityMeasure D.measure := ⟨by simp [measure_apply, D.one]⟩

theorem measurePreserving (g : AdelicSpecialLinear n E) : MeasurePreserving (g • ·) D.measure D.measure := by
  let : MulAction SL(n, E) (AdelicSpecialLinear n E) := .compHom _ globalSL
  have : MeasurableConstSMul SL(n, E) (AdelicSpecialLinear n E) := ⟨fun γ => (D.left γ).measurable⟩
  have : SMulInvariantMeasure SL(n, E) (AdelicSpecialLinear n E) D.haar := ⟨fun γ _ m => (D.left γ).measure_preimage m.nullMeasurableSet⟩
  have p : IsFundamentalDomain SL(n, E) D.set D.haar := .mk' D.measurable.nullMeasurableSet D.unique
  have q : IsFundamentalDomain SL(n, E) ((· * g⁻¹) ⁻¹' D.set) D.haar :=
    .mk' (measurable_mul_const _ D.measurable).nullMeasurableSet fun x => by
      have := D.unique (x * g⁻¹)
      simp only [← mul_assoc] at this
      exact this
  refine ⟨measurable_const_smul g, Measure.ext fun s m => ?_⟩
  rw [Measure.map_apply (measurable_const_smul g) m, measure_apply, measure_apply, ← measure_preimage_mul_right _ g⁻¹ (_ ⁻¹' s ∩ _),
    Set.preimage_inter, q.measure_set_eq p (measurable_mul_const _ (D.measurable_point m)) fun γ => Set.ext fun x =>
      .of_eq (congrArg (· ∈ s) ((congrArg D.point (mul_assoc ..)).trans (D.point_mul γ _)))]
  exact congrArg (D.haar <| · ∩ _) <| Set.ext fun x => .of_eq (congrArg (· ∈ s) ((congrArg D.point (mul_assoc ..)).trans (D.point_mul ..)))

variable (v : Place E) (φ : GA n E → ℂ) (g : GA n E)

def form (A : LatAt n v) (ω : D.set) : ℂ := latFun v φ A (ω.1.toGL * g)

variable {v φ g}

theorem apply_point (left : ∀ γ g, φ (global γ * g) = φ g) (x) : φ ((D.point x).1.toGL * g) = φ (x.toGL * g) := by
  rw [← left (D.back x).toGL (x.toGL * g), ← mul_assoc]
  exact congrArg (φ <| · * g) (Units.ext rfl)

theorem eq_zero_of_ae (c : Continuous φ) (left : ∀ γ g, φ (global γ * g) = φ g) (h : ∀ᵐ ω ∂D.measure, φ (ω.1.toGL * g) = 0) : φ g = 0 := by
  have h := (ae_restrict_iff' D.measurable).1 ((ae_restrict_iff_subtype D.measurable (p := fun x => φ (x.toGL * g) = 0)).2 h)
  have : (fun x : AdelicSpecialLinear n E => φ (x.toGL * g)) = 0 := Measure.eq_of_ae_eq (μ := D.haar)
    ((ae_all_iff.2 fun γ => (D.left γ).quasiMeasurePreserving.ae h).mono fun x h => (D.apply_point left x).symm.trans (h _ (D.point x).2))
    (c.comp (SpecialLinearGroup.continuous_toGL.mul_const g)) continuous_const
  simpa using congrFun this 1

variable (c : IsCuspForm φ)
include c

theorem measurable_form (A) : Measurable (D.form v φ g A) :=
  (c.continuous.comp (((SpecialLinearGroup.continuous_toGL.comp continuous_subtype_val).mul_const g).mul_const _)).measurable

theorem form_smul (u : IsUnramified v φ) (e : comp v g = 1) (γ : SL(n, _)) (A ω) : D.form v φ g (γ • A) (slAt v γ • ω) = D.form v φ g A ω := by
  rw [form, smul_def, D.apply_point (φ := latFun v φ _) (fun γ g => by simp only [latFun, mul_assoc, c.left]), Lat.sl_smul, latFun_smul u, mul_assoc,
    commute_matrixAt e, map_mul, map_inv, toGL_slAt, mul_assoc, inv_mul_cancel_left, form]

end Domain
end RamanujanBound.Cusp
