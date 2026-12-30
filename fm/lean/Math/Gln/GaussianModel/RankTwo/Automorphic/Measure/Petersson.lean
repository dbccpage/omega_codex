import Gln.GaussianModel.RankTwo.Automorphic.Measure.SiegelFormula
import Gln.GaussianModel.RankTwo.Automorphic.StandardLFunction.IdeleHaarMeasure

noncomputable section
namespace Automorphic
open NumberField MeasureTheory Topology GaussianFoundations.Ideles RankTwoForms.Statement
open Matrix.GeneralLinearGroup (map upperRightHom)
open mixedEmbedding (mixedSpace)
open scoped Matrix ENNReal
open ComplexConjugate
variable {F : Type} [Field F] [NumberField F] {α E : Type*} [NormedAddCommGroup E] {P : GA F → ℝ≥0∞} {H : GA F → E}

theorem IsProjective.comp {β : Type*} {H : GA F → α} (i : IsProjective H) (f : α → β) : IsProjective fun g => f (H g) :=
  ⟨fun _ _ => congrArg f (i.left ..), fun _ _ => congrArg f (i.central ..)⟩

theorem IsProjective.isModular {H : GA F → α} (i : IsProjective H) (h : GA F) : IsModular fun g => H (g * h) :=
  fun γ _ g => by simp only [mul_assoc, i.left]

theorem IsProjective.lintegral_coset (i : IsProjective P) (m : Measurable P) {h k : GA F} {t} (e : (h.det : Class F) = real F t * k.det) :
    ∫⁻ g, P (g * k) ∂slLaw F = ∫⁻ g, P (g * h) ∂slLaw F := by
  obtain ⟨a, e⟩ := QuotientGroup.eq.1 e.symm
  rw [← add_halves t, realIdele_add] at e
  generalize realIdele F (t / 2) = z at e
  rw [← (i.isModular h).lintegral_both (by fun_prop) (δ := diagonalGL a 1) (h := k * diagonalGL z z * h⁻¹)]
  · refine lintegral_congr fun g => ?_
    rw [mul_assoc, inv_mul_cancel_right, mul_assoc, i.left, ← mul_assoc, ← diagonalGL_comm, i.central]
  · rw [map_mul, det_ratGL, map_mul, map_inv, ← mul_assoc, mul_inv_eq_one, ← eq_inv_mul_iff_mul_eq.1 e]
    simp only [det_diagonalGL, map_mul, mul_one]; ac_rfl

variable (F) in
irreducible_def glLaw : Measure (GA F) :=
  ((volume.restrict (pos ⁻¹' .Ioc 0 1)).prod (slLaw F)).map fun z : Class F × GA F => z.2 * diagonalGL (classRep z.1) 1

@[fun_prop] theorem measurable_diagonalGL {X : Type*} [MeasurableSpace X] {a d : X → Idele F} (m : Measurable a) (n : Measurable d) :
    Measurable fun x => diagonalGL (a x) (d x) :=
  (continuous_diagonalGL (X := Idele F × Idele F) continuous_fst continuous_snd).measurable.comp (m.prodMk n)

theorem lintegral_glLaw (m : Measurable P) :
    ∫⁻ g, P g ∂glLaw F = ∫⁻ c : Class F in pos ⁻¹' .Ioc 0 1, ∫⁻ g, P (g * diagonalGL (classRep c) 1) ∂slLaw F := by
  rw [glLaw_def, lintegral_map m (by fun_prop), lintegral_prod _ (Measurable.aemeasurable (by fun_prop))]

instance : IsProbabilityMeasure (glLaw F) :=
  ⟨by simpa [Facts.measurePreserving_pos.measure_preimage nullMeasurableSet_Ioc] using lintegral_glLaw (F := F) (measurable_const (a := 1))⟩

theorem IsProjective.lintegral_mul (i : IsProjective P) (m : Measurable P) (h : GA F) : ∫⁻ g, P (g * h) ∂glLaw F = ∫⁻ g, P g ∂glLaw F := by
  rw [lintegral_glLaw m, ← (measurePreserving_mul_left volume (real F (-pos (h.det : Class F)) * h.det)).setLIntegral_comp_preimage_emb
    (measurableEmbedding_mulLeft _), lintegral_glLaw (by fun_prop)]
  simp only [Set.preimage_preimage, pos_mul, pos_real, neg_add_cancel, zero_add]
  simp only [mul_assoc]
  exact lintegral_congr fun c => i.lintegral_coset m (t := -pos (h.det : Class F)) (by simp [mul_comm c])

theorem IsProjective.identDistrib [MeasurableSpace α] {H : GA F → α} (i : IsProjective H) (m : Measurable H) (h : GA F) :
    ProbabilityTheory.IdentDistrib (fun g => H (g * h)) H (glLaw F) (glLaw F) :=
  identDistrib_of_lintegral (by fun_prop) m fun P p => (i.comp P).lintegral_mul (p.comp m) h

theorem IsProjective.integral_mul {H : GA F → ℂ} (i : IsProjective H) (m : Measurable H) (h : GA F) : ∫ g, H (g * h) ∂glLaw F = ∫ g, H g ∂glLaw F :=
  (i.identDistrib m h).integral_eq

theorem IsProjective.eq_zero (i : IsProjective H) (c : Continuous H) (z : ∀ᵐ g ∂glLaw F, H g = 0) : H = 0 := by
  borelize E
  refine funext fun g => by_contra fun n => NeZero.ne (glLaw F .univ) (measure_null_of_locally_null _ fun x _ => ?_)
  exact ⟨_, nhdsWithin_le_nhds ((c.comp (continuous_mul_const (x⁻¹ * g))).continuousAt.eventually_ne (y := 0) (by simpa using n)),
    (i.identDistrib c.measurable (x⁻¹ * g)).symm.ae_snd (p := (· = 0)) (measurableSet_singleton 0) z⟩

structure IsAutomorphic (ω : Idele F → Circle) (φ : GA F → ℂ) : Prop where
  continuous : Continuous φ
  bounded : ∃ C, ∀ g, ‖φ g‖ ≤ C
  left (γ : GL (Fin 2) F) (g) : φ (rationalToAdelicGL2 γ * g) = φ g
  central (z g) : φ (diagonalGL z z * g) = ω z * φ g

variable {ω : Idele F → Circle} {φ ψ : GA F → ℂ}

theorem _root_.RankTwoForms.Statement.Eigenform.isAutomorphic (f : Eigenform F) : IsAutomorphic f.ω f.φ := ⟨f.continuous, f.bounded, f.left, f.central⟩

theorem IsAutomorphic.mul (a : IsAutomorphic ω φ) (h : GA F) : IsAutomorphic ω fun g => φ (g * h) :=
  ⟨a.continuous.comp (continuous_mul_const h), a.bounded.imp fun _ b _ => b _, fun _ _ => by rw [mul_assoc, a.left], fun _ _ => by rw [mul_assoc, a.central]⟩

def petersson (φ ψ : GA F → ℂ) : ℂ := ∫ g, φ g * conj (ψ g) ∂glLaw F

theorem conj_petersson (φ ψ : GA F → ℂ) : conj (petersson φ ψ) = petersson ψ φ := by simp [petersson, ← integral_conj, mul_comm]

theorem IsAutomorphic.integrable (a : IsAutomorphic ω φ) (b : IsAutomorphic ω ψ) : Integrable (fun g => φ g * conj (ψ g)) (glLaw F) := by
  obtain ⟨⟨C, p⟩, D, q⟩ := And.intro a.bounded b.bounded
  exact .bdd_mul (.of_bound b.continuous.star.aestronglyMeasurable D (.of_forall (by simpa))) a.continuous.aestronglyMeasurable (.of_forall p)

theorem IsAutomorphic.isProjective (a : IsAutomorphic ω φ) (b : IsAutomorphic ω ψ) : IsProjective fun g => φ g * conj (ψ g) :=
  ⟨fun _ _ => by rw [a.left, b.left], fun _ _ => by rw [a.central, b.central, map_mul, mul_mul_mul_comm, Complex.mul_conj]; simp⟩

theorem IsAutomorphic.petersson_mul (a : IsAutomorphic ω φ) (b : IsAutomorphic ω ψ) (h : GA F) :
    petersson (fun g => φ (g * h)) (fun g => ψ (g * h)) = petersson φ ψ :=
  (a.isProjective b).integral_mul (a.continuous.mul b.continuous.star).measurable h

theorem IsAutomorphic.eq_zero (a : IsAutomorphic ω φ) (z : petersson φ φ = 0) : φ = 0 := by
  have i := (a.integrable a).re
  have e := (a.isProjective a).eq_zero (a.continuous.mul a.continuous.star)
  simp only [petersson, Complex.mul_conj, integral_complex_ofReal, Complex.ofReal_eq_zero] at z i e
  simpa [funext_iff] using e ((integral_eq_zero_iff_of_nonneg (fun _ => Complex.normSq_nonneg _) i).1 z)

end Automorphic
