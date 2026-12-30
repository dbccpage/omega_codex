import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.FlickerUnfolding.Unfolding
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.FlickerUnfolding.LastRowSum

noncomputable section
namespace AutomorphicGLn.Family
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic MeasureTheory FlickerUnfolding

variable {k : Type} [Field k] [NumberField k] {n p₀ : ℕ} {ψ : AddChar (Adele k) Circle}

theorem FlickerUnfolding.measurable_cut {q : ℕ} (hq : 0 < q) {f : G k n → ℂ} (h : Measurable f) : Measurable (cut q f) := by
  have o : IsOpen {y : Adele k | ∃ x ∈ realAdeles k, ∀ v : Place k, below v ∣ q →
      Valued.v ((y - x).2 v) ≤ Valued.v ((q : Adele k).2 v)} := isOpen_iff_forall_mem_open.2 fun y ⟨x, hx, h⟩ =>
    ⟨{y' | IsMul q (y' - y)}, fun y' h' => ⟨x, hx, fun v hv => sub_add_sub_cancel y' y x ▸ Valued.v.map_add_le (h' v) (h v hv)⟩,
      (isClopen_isMul hq.ne').2.preimage (continuous_sub_right y), by simp⟩
  refine h.indicator (IsOpen.measurableSet ?_)
  simp only [IsRealMod, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
    o.preimage (continuous_entry i j)

theorem FlickerUnfolding.measurable_interaction (δ : k) {F : G k n → ℂ} (h : Measurable F) : Measurable (interaction δ F) :=
  have this (v) : Measurable (rowSum F v) := .tsum fun _ => by fun_prop
  (this _).add (.tsum fun _ => this _)

variable [IsImaginaryQuadratic k]

open Matrix in
theorem FlickerUnfolding.interaction_mul (hn : 0 < n) (δ : k) {F : G k n → ℂ} (per : IsPeriodic F) :
    LeftInv (global k n ⊓ real k n ⊓ MirabolicSubgroup₄ k n : Subgroup (G k n)) (interaction δ F) := by
  rintro _ ⟨⟨⟨γ, rfl⟩, r⟩, mir⟩ g
  obtain ⟨i, hi⟩ : ∃ i : Fin n, i.1 + 1 = n := ⟨⟨n - 1, by omega⟩, by simp; omega⟩
  have last : lastBasis ᵥ* γ.1 = lastBasis := (lastBasis_vecMul _ hi).trans
    (funext fun j => (principal k).injective (hasRow_lastBasis_iff.2 mir i j hi))
  have this (i j) : ∃ x : ℚ, γ i j = x := principal_mem_realAdeles_iff.1 (mem_real_iff.1 r i j)
  choose A hA using this
  have unit : IsUnit (Matrix.of A) := (isUnit_iff_isUnit_det _).2 (Ne.isUnit fun h => (isUnits_det_units γ).ne_zero (by
    rw [show γ.1 = (Rat.castHom k).mapMatrix (.of A) from Matrix.ext hA, ← RingHom.map_det, h, map_zero]))
  have inj := vecMul_injective_of_isUnit unit
  let e : {b : Fin n → ℚ // b ≠ 0} ≃ {b : Fin n → ℚ // b ≠ 0} :=
    (Equiv.ofBijective _ ⟨inj, vecMul_surjective_iff_isUnit.2 unit⟩).subtypeEquiv fun b => (inj.ne_iff' (zero_vecMul _)).symm
  simp only [interaction, rowSum_mul per]
  conv_rhs => rw [← e.tsum_eq]
  congr 2
  · exact (smul_vecMul δ lastBasis γ.1).trans (congrArg _ last)
  funext b
  congr 1
  change (lastBasis + δ • fun j => (b.1 j : k)) ᵥ* γ.1 = _
  rw [add_vecMul, last, smul_vecMul]
  ext j
  simp [show (e b).1 = b.1 ᵥ* .of A from rfl, vecMul, dotProduct, hA]

variable (k n) in
theorem FlickerUnfolding.exists_sameOn (H : Subgroup (G k n)) : ∃ c : NNReal, 0 < c ∧ SameOn (global k n ⊓ real k n ⊓ H : Subgroup (G k n))
    (quot (global k n ⊓ real k n ⊓ H : Subgroup (G k n)) (real k n : Set (G k n))) (c • dquot (global k n ⊓ real k n ⊓ H) (real k n)) :=
  have h := isQuot_dquot (Γ := global k n ⊓ real k n ⊓ H) (fun _ h => h.1.1) (.of _ isClosed_real) fun _ h => h.1.2
  (h.small.isQuot h.large h.subset).unique h

theorem integral_orbitSum_mirabolic (hψ : IsChar p₀ ψ) (n : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ F : G k n → ℂ, IsWhittaker ψ F →
    Continuous F → CompactMod (Uni k n) F → Fixed (real k n ⊓ Kmax k n : Subgroup (G k n)) F →
    Integrable (orbitSum (MirabolicSubgroup₄ k n) F) (quot (global k n ⊓ real k n ⊓ MirabolicSubgroup₄ k n : Subgroup (G k n)) (real k n : Set (G k n))) ∧
    ∫ g, orbitSum (MirabolicSubgroup₄ k n) F g ∂quot (global k n ⊓ real k n ⊓ MirabolicSubgroup₄ k n : Subgroup (G k n)) (real k n : Set (G k n)) =
      c * flickerIntegral₂ F := by
  obtain ⟨a, ha, same⟩ := exists_sameOn k n (MirabolicSubgroup₄ k n)
  obtain ⟨c, hc, h⟩ := exists_integral_eq_flickerIntegral₂ n hψ
  refine ⟨a * c, by positivity, fun F hF cont cpt fix => ?_⟩
  have m := (continuous_orbitSum (MirabolicSubgroup₄ k n) cpt cont).measurable
  have inv : LeftInv (global k n ⊓ real k n ⊓ MirabolicSubgroup₄ k n : Subgroup (G k n)) (orbitSum (MirabolicSubgroup₄ k n) F) :=
    fun γ h => orbitSum_mul (hF.isPeriodic hψ) ⟨h.1.1, h.2⟩
  rw [same.integrable m inv, same.integral m inv, integral_smul_nnreal_measure, integral_orbitSum hψ hF cont cpt, h F hF cont cpt fix]
  exact ⟨(FlickerUnfolding.integrable_tsum (fun _ => Continuous.measurable (by fun_prop))
    (tsum_lintegral_ne_top hψ Uni_le_Mir hF cont cpt)).smul_measure_nnreal, by simp [NNReal.smul_def, mul_assoc]⟩

variable (k) in
theorem FlickerUnfolding.exists_period (hn : 0 < n) : ∃ c : ℝ, 0 < c ∧ ∀ F : G k n → ℂ, IsPeriodic F → Measurable F →
    Integrable (orbitSum ⊤ F) (dquot (global k n ⊓ real k n ⊓ ⊤) (real k n)) →
    period (poincare F) = c * ∫ g, orbitSum ⊤ F g ∂dquot (global k n ⊓ real k n ⊓ ⊤) (real k n) := by
  have hR : IsClosedSub (real k n : Set (G k n)) := .of _ isClosed_real
  obtain ⟨c, hc, same⟩ := (isQuot_autMeasure hn hR fun g h => by
    obtain ⟨x, rfl⟩ := mem_scalars_iff.1 h
    exact torus_realUnit_mem_real ..).unique (isQuot_dquot (Γ := global k n ⊓ real k n) inf_le_left hR fun _ h => h.2)
  rw [inf_top_eq]
  refine ⟨c, hc, fun F per mF int => ?_⟩
  have m : Measurable (orbitSum ⊤ F) := .tsum fun _ => by fun_prop
  have inv : LeftInv ((global k n : Set (G k n)) ∩ real k n) (orbitSum ⊤ F) := fun γ h => orbitSum_mul per ⟨h.1, trivial⟩
  have cz : Continuous fun x : ℝ => realUnit k x 1 := Units.continuous_iff.2
    ⟨(by fun_prop : Continuous fun x : ℝ => ((Real.exp x : ℂ), (realUnit k 0 1).1.2)),
      (Continuous.inv₀ (f := fun x : ℝ => (Real.exp x : ℂ)) (by fun_prop) (by simp)).prodMk
        (continuous_const (y := (realUnit k 0 1)⁻¹.1.2))⟩
  have mz : Measurable fun x : ℝ => (torus fun _ => realUnit k x 1 : G k n) := Continuous.measurable (by fun_prop)
  have int := (same.integrable m inv).2 int.smul_measure_nnreal
  have eq := same.integral m inv
  rw [integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul, integral_mconv int,
    integral_integral_swap (f := fun z g => orbitSum ⊤ F (z * g)) (int.comp_measurable measurable_mul)] at eq
  rw [← eq]
  exact integral_congr_ae (.of_forall fun g => (integral_map mz.aemeasurable (m.comp (measurable_mul_const g)).aestronglyMeasurable).symm)

theorem period_poincare_cut (hψ : IsChar p₀ ψ) (hn : 0 < n) {δ : k} (hδ : ∀ x : ℚ, δ ≠ x) : ∃ κ κ' : ℝ, 0 < κ ∧ 0 < κ' ∧
    ∀ (q : ℕ) (y : ℝ) (f : G k n → ℂ), 0 < q → IsTest p₀ ψ y f →
    Integrable (interaction δ (cut q f)) (quot (global k n ⊓ real k n ⊓ MirabolicSubgroup₄ k n : Subgroup (G k n)) (real k n : Set (G k n))) ∧
    period (poincare (cut q f)) = κ * flickerIntegral₂ f +
      κ' * ∫ g, interaction δ (cut q f) g ∂quot (global k n ⊓ real k n ⊓ MirabolicSubgroup₄ k n : Subgroup (G k n)) (real k n : Set (G k n)) := by
  obtain ⟨a, ha, same⟩ := exists_sameOn k n (MirabolicSubgroup₄ k n)
  obtain ⟨b, hb, hperiod⟩ := exists_period k hn
  obtain ⟨c, hc, h⟩ := exists_integral_eq_flickerIntegral₂ n hψ
  refine ⟨b * c, b / a, by positivity, by positivity, fun q y f hq hf => ?_⟩
  have cont : Continuous f := hf.smooth.continuous []
  have per := (hf.whittaker.isPeriodic hψ).cut_rows q
  have m := measurable_cut hq cont.measurable
  have cpt := hf.compactMod
  have fin := ne_top_of_le_ne_top (tsum_lintegral_ne_top hψ le_top hf.whittaker cont cpt) (ENNReal.tsum_le_tsum fun c =>
    lintegral_mono fun g => enorm_indicator_le_enorm_self (s := {g | IsRealMod q g}) f (c.out.1 * g))
  obtain ⟨int, eq⟩ := integral_orbitSum_top hn hδ per m
    (cpt.imp fun C h => ⟨h.1, fun g ne => h.2 g (Set.indicator_apply_ne_zero.1 ne).2⟩) fin
  have ae : orbitSum (MirabolicSubgroup₄ k n) f =ᵐ[dquot (global k n ⊓ real k n ⊓ MirabolicSubgroup₄ k n) (real k n)] orbitSum (MirabolicSubgroup₄ k n) (cut q f) :=
    ae_restrict_of_ae <| (isHaar_ae_mem (IsClosedSub.of _ isClosed_real).isHaar).mono fun g hg => tsum_congr fun c =>
      (Set.indicator_of_mem (s := {g | IsRealMod q g}) (fun i j hi => ⟨g i j, mem_real_iff.1 hg i j, fun v _ => by
        rw [mul_apply_of_mem_Mir c.out.2.2 g hi]; simp⟩) f).symm
  have int₁ := (FlickerUnfolding.integrable_tsum (fun _ => Continuous.measurable (by fun_prop))
    (tsum_lintegral_ne_top hψ Uni_le_Mir hf.whittaker cont cpt)).congr ae
  have int₂ : Integrable (interaction δ (cut q f)) _ := (integrable_add_iff_integrable_right' int₁).1 int
  have mi := measurable_interaction δ m
  have inv := interaction_mul hn δ per
  refine ⟨(same.integrable mi inv).2 int₂.smul_measure_nnreal, ?_⟩
  rw [hperiod _ per m (FlickerUnfolding.integrable_tsum (fun _ => by fun_prop) fin), eq, integral_add int₁ int₂, ← integral_congr_ae ae,
    integral_orbitSum hψ hf.whittaker cont cpt, h f hf.whittaker cont cpt hf.real, same.integral mi inv,
    integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
  have : ((a : ℝ) : ℂ) ≠ 0 := by simpa using ha.ne'
  push_cast
  field_simp

end AutomorphicGLn.Family
