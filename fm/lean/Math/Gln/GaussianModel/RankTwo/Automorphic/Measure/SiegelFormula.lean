import Gln.GaussianModel.RankTwo.Automorphic.Measure.FundamentalDomain
import Gln.GaussianModel.RankTwo.Automorphic.Measure.Poisson.Main

noncomputable section
namespace Automorphic
open NumberField MeasureTheory Topology GaussianFoundations.Ideles RankTwoForms.Statement
open Matrix.GeneralLinearGroup (map upperRightHom)
open mixedEmbedding (mixedSpace)
open scoped Matrix ENNReal
variable {F : Type} [Field F] [NumberField F] {α E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : GA F → ℝ≥0∞} {H : GA F → E} {g h : GA F}
attribute [local instance] countable

theorem IsModular.periodic {H : GA F → α} (i : IsModular H) (g) (a : F) (x) : H (upperRightHom (algebraMap F _ a + x) * g) = H (upperRightHom x * g) := by
  rw [AddChar.map_add_eq_mul, ← map_upper, mul_assoc, i _ (det_upper a)]

theorem IsModular.lintegralConstantTerm_upper (i : IsModular P) (x g) : lintegralConstantTerm P (upperRightHom x * g) = lintegralConstantTerm P g := by
  simpa only [lintegralConstantTerm, AddChar.map_add_eq_mul, mul_assoc] using Tate.Periodic.lintegral_add (f := fun x => P (upperRightHom x * g)) (i.periodic g) x

theorem IsModular.lintegralConstantTerm_diag (i : IsModular P) (a : Fˣ) (g) : lintegralConstantTerm P (diagonalGL (diag a)⁻¹ (diag a) * g) = lintegralConstantTerm P g := by
  refine .trans (lintegral_congr fun x => ?_) (Tate.Periodic.lintegral_mul (f := fun x => P (upperRightHom x * g)) (i.periodic g) (a * a).ne_zero)
  rw [← i (diagonalGL a a⁻¹) (by simp), ratGL_diagonal, ← mul_assoc, diagonalGL_mul_upper, mul_assoc, ← mul_assoc (diagonalGL ..), diagonalGL_mul]
  simp

theorem IsModular.constTerm_upper {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : GA F → E} (i : IsModular H) (x g) :
    constTerm H (upperRightHom x * g) = constTerm H g := by
  simpa only [constTerm, AddChar.map_add_eq_mul, mul_assoc] using Tate.Periodic.integral_add (f := fun x => H (upperRightHom x * g)) (i.periodic g) x

theorem IsModular.lintegralConstantTerm_ofRow (i : IsModular P) (d : g.det = 1) : lintegralConstantTerm P (ofRow (g.1 1)) = lintegralConstantTerm P g := by
  rw [← i.lintegralConstantTerm_upper, upper_unipotentPart d]

theorem IsModular.constTerm_ofRow {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : GA F → E} (i : IsModular H) (d : g.det = 1) :
    constTerm H (ofRow (g.1 1)) = constTerm H g := by
  rw [← i.constTerm_upper, upper_unipotentPart d]

@[fun_prop] theorem measurable_lintegralConstantTerm (m : Measurable P) : Measurable (lintegralConstantTerm P) :=
  .lintegral_prod_right' (f := fun z : GA F × Adele F => P (upperRightHom z.2 * z.1)) (by fun_prop)

theorem IsModular.lintegral_siegel_formula (i : IsModular P) (m : Measurable P) {Φ : (Fin 2 → Adele F) → ℝ≥0∞} (n : Measurable Φ) :
    ∫⁻ g, P g * ∑' v : {v : Fin 2 → F // v ≠ 0}, Φ (vec v g) ∂slLaw F = ∫⁻ y, lintegralConstantTerm P (ofRow y) * Φ y := by
  simp only [← ENNReal.tsum_mul_left]
  exact ((i.comp fun p y => p * Φ y).lintegral_tsum_vec (by fun_prop)).trans (lintegral_congr fun y => lintegral_mul_const _ (by fun_prop))

theorem IsModular.siegel {H : GA F → ℂ} (i : IsModular H) (m : Measurable H) (b : ∃ C, ∀ g, ‖H g‖ ≤ C) {Φ : (Fin 2 → Adele F) → ℂ} (n : Measurable Φ)
    (j : Integrable Φ) : Integrable (fun g => H g * ∑' v : {v : Fin 2 → F // v ≠ 0}, Φ (vec v g)) (slLaw F) ∧
      ∫ g, H g * ∑' v : {v : Fin 2 → F // v ≠ 0}, Φ (vec v g) ∂slLaw F = ∫ y, constTerm H (ofRow y) * Φ y := by
  let V := {v : Fin 2 → F // v ≠ 0}
  let : MeasurableSpace V := ⊤
  have a : Measurable fun z : GA F × V => H z.1 * Φ (vec z.2.1 z.1) := measurable_from_prod_countable_left fun v => m.mul (n.comp (continuous_vec v.1).measurable)
  have c : Measurable fun z : (Fin 2 → Adele F) × Adele F => H (upperRightHom z.2 * ofRow z.1) := by fun_prop
  have e := identDistrib_of_lintegral (μ := (slLaw F).prod .count) (ν := volume.prod (volume.restrict (domain F))) a (c.fun_mul (n.fun_comp measurable_fst))
    fun P p => by
      rw [lintegral_prod _ (p.fun_comp a).aemeasurable, lintegral_prod _ (Measurable.aemeasurable (by fun_prop))]
      simp only [lintegral_count]
      exact (i.comp fun h y => P (h * Φ y)).lintegral_tsum_vec (by fun_prop)
  obtain ⟨C, b⟩ := b
  have r := (j.comp_fst (volume.restrict (domain F))).bdd_mul c.aestronglyMeasurable (.of_forall fun _ => b _)
  have l := e.integrable_iff.2 r
  have s : (fun g => ∫ v : V, H g * Φ (vec v.1 g) ∂.count) =ᵐ[slLaw F] fun g => H g * ∑' v : V, Φ (vec v.1 g) :=
    l.prod_right_ae.mono fun g k => (integral_countable k).trans (by simp [tsum_mul_left])
  refine ⟨l.integral_prod_left.congr s, ?_⟩
  rw [← integral_congr_ae s, ← integral_prod _ l, e.integral_eq, integral_prod _ r]
  simp only [constTerm, integral_mul_const]

instance : IsProbabilityMeasure (slLaw F) := by
  obtain ⟨Φ, Ψ, c, d, i, j, p, q, n, e⟩ := Tate.exists_poisson_pair (F := F)
  have key {Φ : (Fin 2 → Adele F) → ℂ} (c : Continuous Φ) (i : Integrable Φ) (s : ∀ g : GA F, g.det = 1 → Summable fun v => Φ (vec v g)) :
      ∫ g, ∑' v, Φ (vec v g) ∂slLaw F = (slLaw F).real .univ * Φ 0 + ∫ y, Φ y := by
    obtain ⟨a, b⟩ := IsModular.siegel (H := fun _ => 1) (fun _ _ _ => rfl) measurable_const ⟨1, by simp⟩ c.measurable i
    simp only [one_mul, constTerm, integral_const, probReal_univ, one_smul] at a b
    rw [← b, ← Complex.real_smul, ← integral_const, ← integral_add (integrable_const _) a]
    refine integral_congr_ae (ae_det_slLaw.mono fun g o => ((s g o).tsum_subtype_add_tsum_subtype_compl {0}).symm.trans ?_)
    rw [tsum_singleton 0 fun v => Φ (vec v g), vec_zero]; rfl
  choose! s a b using e
  have := (key c i fun g o => (a g o).summable).symm.trans ((integral_congr_ae (ae_det_slLaw.mono fun g o =>
    (a g o).tsum_eq.trans (b g o).tsum_eq.symm)).trans (key d j fun g o => (b g o).summable))
  refine isProbabilityMeasure_iff_real.2 (Complex.ofReal_eq_one.1 (mul_right_cancel₀ (sub_ne_zero.2 n) ?_))
  linear_combination this - p + q

theorem IsModular.eq_zero {E : Type*} [NormedAddCommGroup E] {H : GA F → E} (i : IsModular H) (c : Continuous H) (z : ∀ᵐ g ∂slLaw F, H g = 0)
    (d : g.det = 1) : H g = 0 := by
  borelize E
  by_contra n
  refine ae_det_slLaw.frequently (measure_eq_zero_iff_ae_notMem.1 (measure_null_of_locally_null {x : GA F | x.det = 1} fun x (o : _ = _) => ?_))
  exact ⟨_, nhdsWithin_le_nhds ((c.comp (continuous_mul_const (x⁻¹ * g))).continuousAt.eventually_ne (y := 0) (by simpa)),
    (i.identDistrib (h := x⁻¹ * g) c.measurable (by simp [o, d])).symm.ae_snd (p := (· = 0)) (measurableSet_singleton 0) z⟩

end Automorphic
