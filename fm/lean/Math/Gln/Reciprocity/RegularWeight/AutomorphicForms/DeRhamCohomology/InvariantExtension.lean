import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.Defs
import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.SmoothLocalSections
import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.Statements
import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.FirstOrderOperators
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.GroupCohomology.TwistedAcyclicity
import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.Duality
section
open scoped Matrix Topology Classical ComplexConjugate Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace InvariantFormExtension
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ}
  {w : S.CoefficientSystem δ} {Γ : Subgroup (G × Gf)} {Kf : Subgroup Gf} {m : ℕ} {L : ArithmeticGroupCohomology.Level ℂ Gf}

def invariantExtension₂ (Γ : Subgroup (G × Gf)) (b : G × Gf → ℝ) (T : ℝ) (ζ : Frm G Gf ι δ) : Frm G Gf ι δ := fun x =>
  if h : ∃ γ ∈ Γ, T < b (γ * x) then ζ (h.choose * x) else 0

theorem invariantExtension_eq_of_lt (C : Cusps S Γ Kf m) (j : Fin m) {T : ℝ} (hT : 0 ≤ T) {ζ : Frm G Gf ι δ}
    (hζ : ∀ γ ∈ parabolicRationalPoints Γ (C.par j), ∀ x, ζ (γ * x) = ζ x) {x : G × Gf} {γ : G × Gf} (hγ : γ ∈ Γ)
    (h : T < C.b j (γ * x)) : invariantExtension₂ Γ (C.b j) T ζ x = ζ (γ * x) := by
  have hex : ∃ γ ∈ Γ, T < C.b j (γ * x) := ⟨γ, hγ, h⟩
  simp only [invariantExtension₂, dif_pos hex]
  obtain ⟨h1, h2⟩ := hex.choose_spec
  set γ₁ := hex.choose
  have hm : γ * γ₁⁻¹ ∈ Γ := Γ.mul_mem hγ (Γ.inv_mem h1)
  have e : γ * γ₁⁻¹ * (γ₁ * x) = γ * x := by group
  have hP := C.uniq j _ hm (γ₁ * x) (by linarith) (by rw [e]; linarith)
  rw [← e, hζ _ ⟨hm, hP⟩]

theorem invariantExtension_eq_zero_of_not_lt {b : G × Gf → ℝ} {T : ℝ} {ζ : Frm G Gf ι δ} {x : G × Gf} (h : ∀ γ ∈ Γ, ¬ T < b (γ * x)) :
    invariantExtension₂ Γ b T ζ x = 0 := by
  have : ¬ ∃ γ ∈ Γ, T < b (γ * x) := fun ⟨γ, hγ, h'⟩ => h γ hγ h'
  simp only [invariantExtension₂, dif_neg this]

theorem invariantExtension₂_phiModuleDegree {b : G × Gf → ℝ} {T : ℝ} {ζ : Frm G Gf ι δ} {k : ℕ} (h : HasFormDegree k ζ) : HasFormDegree k (invariantExtension₂ Γ b T ζ) := by
  intro x P hP
  simp only [invariantExtension₂]
  split_ifs
  · exact h _ P hP
  · rfl

theorem norm_invariantExtension_le {b : G × Gf → ℝ} {T : ℝ} {ζ : Frm G Gf ι δ} {B : ℝ} (hB0 : 0 ≤ B) (h : ∀ x, ‖ζ x‖ ≤ B) (x : G × Gf) :
    ‖invariantExtension₂ Γ b T ζ x‖ ≤ B := by
  simp only [invariantExtension₂]
  split_ifs
  · exact h _
  · simpa using hB0

theorem isContinuousEquivariantForm_invariantExtension (C : Cusps S Γ Kf m) (hK : L.K ≤ Kf) : ∃ M : ℝ, 0 ≤ M ∧ ∀ (j : Fin m) (T : ℝ), 0 ≤ T →
    ∀ ζ : Frm G Gf ι δ, IsContinuousEquivariantForm w (parabolicRationalPoints Γ (C.par j)) L ζ → (∀ w, ζ w ≠ 0 → T + M < C.b j w) →
    IsContinuousEquivariantForm w Γ L (invariantExtension₂ Γ (C.b j) T ζ) := by
  obtain ⟨U, hU, hUn⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨Cl, hCl⟩ := C.lip (U ×ˢ {1}) (hU.prod isCompact_singleton)
  refine ⟨max (2 * Cl) 0, le_max_right _ _, fun j T hT ζ hζ hs0 => ?_⟩
  have hCl0 : 0 ≤ Cl := le_trans (abs_nonneg _) (hCl j 1 (1, 1) ⟨mem_of_mem_nhds hUn, rfl⟩)
  have hs : ∀ w, ζ w ≠ 0 → T + 2 * Cl < C.b j w := fun w hw => by
    have := hs0 w hw
    rw [max_eq_left (by linarith)] at this; exact this
  have hinv : ∀ γ ∈ parabolicRationalPoints Γ (C.par j), ∀ x, ζ (γ * x) = ζ x := hζ.1.inv
  have lipU : ∀ γ x (u : G), u ∈ U → |C.b j (γ * (x.1 * u, x.2)) - C.b j (γ * x)| ≤ Cl := by
    intro γ x u hu
    have := hCl j (γ * x) (u, 1) ⟨hu, rfl⟩
    have e : γ * x * (u, 1) = γ * (x.1 * u, x.2) := by ext <;> simp [mul_assoc]
    rwa [e] at this
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro k hk x
    have e : ∀ γ, C.b j (γ * (x.1 * k, x.2)) = C.b j (γ * x) := fun γ => by
      have := C.right j k hk 1 Kf.one_mem (γ * x)
      rw [mul_one] at this; rw [← this]; congr 1; ext <;> simp [mul_assoc]
    by_cases h : ∃ γ ∈ Γ, T < C.b j (γ * x)
    · obtain ⟨γ, hγ, hb⟩ := h
      rw [invariantExtension_eq_of_lt C j hT hinv hγ hb, invariantExtension_eq_of_lt C j hT hinv hγ (by rw [e]; exact hb)]
      have := hζ.1.eqK k hk (γ * x)
      convert this using 3; ext <;> simp [mul_assoc]
    · rw [invariantExtension_eq_zero_of_not_lt (x := (x.1 * k, x.2)) (fun γ hγ h' => h ⟨γ, hγ, by rwa [e] at h'⟩),
        invariantExtension_eq_zero_of_not_lt (x := x) (fun γ hγ h' => h ⟨γ, hγ, h'⟩), Matrix.mulVec_zero]
  · intro γ' hγ' x
    by_cases h : ∃ γ ∈ Γ, T < C.b j (γ * (γ' * x))
    · obtain ⟨γ, hγ, hb⟩ := h
      rw [invariantExtension_eq_of_lt C j hT hinv hγ hb, invariantExtension_eq_of_lt C j hT hinv (Γ.mul_mem hγ hγ') (by rwa [mul_assoc]), mul_assoc]
    · rw [invariantExtension_eq_zero_of_not_lt (x := γ' * x) (fun γ hγ h' => h ⟨γ, hγ, h'⟩), invariantExtension_eq_zero_of_not_lt (x := x) (fun γ hγ h' =>
        h ⟨γ * γ'⁻¹, Γ.mul_mem hγ (Γ.inv_mem hγ'), by rwa [mul_assoc, inv_mul_cancel_left]⟩)]
  · intro u x
    have e : ∀ γ, C.b j (γ * (x.1, x.2 * u)) = C.b j (γ * x) := fun γ => by
      have := C.right j 1 S.K.one_mem u (hK u.2) (γ * x)
      rw [mul_one] at this; rw [← this]; congr 1; ext <;> simp [mul_assoc]
    by_cases h : ∃ γ ∈ Γ, T < C.b j (γ * x)
    · obtain ⟨γ, hγ, hb⟩ := h
      rw [invariantExtension_eq_of_lt C j hT hinv hγ hb, invariantExtension_eq_of_lt C j hT hinv hγ (by rw [e]; exact hb)]
      have := hζ.1.lev u (γ * x)
      convert this using 2; ext <;> simp [mul_assoc]
    · rw [invariantExtension_eq_zero_of_not_lt (x := (x.1, x.2 * u)) (fun γ hγ h' => h ⟨γ, hγ, by rwa [e] at h'⟩),
        invariantExtension_eq_zero_of_not_lt (x := x) (fun γ hγ h' => h ⟨γ, hγ, h'⟩), smul_zero]
  · intro y
    refine continuous_iff_continuousAt.2 fun x₀ => ?_
    have hnb : ∀ᶠ x in 𝓝 x₀, x₀⁻¹ * x ∈ U := by
      have : Tendsto (fun x => x₀⁻¹ * x) (𝓝 x₀) (𝓝 1) := by
        have := (continuous_const_mul x₀⁻¹).tendsto x₀
        rwa [inv_mul_cancel] at this
      exact this hUn
    have near : ∀ x, x₀⁻¹ * x ∈ U → ∀ γ, |C.b j (γ * (x, y)) - C.b j (γ * (x₀, y))| ≤ Cl := by
      intro x hx γ
      have := lipU γ (x₀, y) _ hx
      simpa [mul_inv_cancel_left] using this
    by_cases hA : ∃ γ ∈ Γ, T + Cl < C.b j (γ * (x₀, y))
    · obtain ⟨γ, hγ, hb⟩ := hA
      have hc : ContinuousAt (fun x => ζ (γ * (x, y))) x₀ := by
        have : (fun x : G => ζ (γ * (x, y))) = fun x => ζ (γ.1 * x, γ.2 * y) := rfl
        rw [this]; exact ((hζ.2 (γ.2 * y)).comp (continuous_const.mul continuous_id)).continuousAt
      refine hc.congr ?_
      filter_upwards [hnb] with x hx
      have := near x hx γ
      exact (invariantExtension_eq_of_lt C j hT hinv hγ (by linarith [(abs_le.1 this).1])).symm
    · refine (continuousAt_const (y := (0 : Finset ι × δ → ℂ))).congr ?_
      filter_upwards [hnb] with x hx
      by_cases h : ∃ γ ∈ Γ, T < C.b j (γ * (x, y))
      · obtain ⟨γ, hγ, hb⟩ := h
        rw [invariantExtension_eq_of_lt C j hT hinv hγ hb]
        by_contra hne
        have h1 := hs _ (Ne.symm hne)
        have h2 := near x hx γ
        exact hA ⟨γ, hγ, by linarith [(abs_le.1 h2).2]⟩
      · exact (invariantExtension_eq_zero_of_not_lt (x := (x, y)) (fun γ hγ h' => h ⟨γ, hγ, h'⟩)).symm

end InvariantFormExtension
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Classical ComplexConjugate Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace CutoffFormDecay
open InvariantFormExtension
open LocallySymmetricDeRham.CuspHeightOrbitBound (cut cut_cont cut_K cut_left cut_lev)
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ}
  {w : S.CoefficientSystem δ} {Γ : Subgroup (G × Gf)} {Kf : Subgroup Gf} {m : ℕ} {L : ArithmeticGroupCohomology.Level ℂ Gf}
  {μ : Measure G} [IsTwoSidedHaarMeasure μ] {Φ : G → Matrix (Finset ι) (Finset ι) ℝ}

theorem form_isContinuousEquivariantForm {c : Frm G Gf ι δ} (h : Form w Γ L c) : IsContinuousEquivariantForm w Γ L c := ⟨h.1, fun y => (h.2 y).cont⟩

theorem formSmoothing_zero_eq_zero (μ : Measure G) (Φ : G → Matrix (Finset ι) (Finset ι) ℝ) : formSmoothing w μ Φ (0 : Frm G Gf ι δ) = 0 := by
  funext x; simp [formSmoothing]

theorem dExt_zero : dExt w (0 : Frm G Gf ι δ) = 0 := by
  funext x; simp [dExt, rightDerivative]

theorem formSmoothing_congr (μ : Measure G) (Φ : G → Matrix (Finset ι) (Finset ι) ℝ) {c c' : Frm G Gf ι δ} (x : G × Gf)
    (h : ∀ z, Φ z ≠ 0 → c (x.1 * z, x.2) = c' (x.1 * z, x.2)) : formSmoothing w μ Φ c x = formSmoothing w μ Φ c' x := by
  unfold formSmoothing
  congr 1; funext z
  by_cases hz : Φ z = 0
  · have : complexify₂ (Φ z) = 0 := by rw [hz]; ext; simp [complexify₂]
    simp [this]
  · rw [h z hz]

theorem dRt_congr {c c' : Frm G Gf ι δ} (Z : S.g) (x : G × Gf) (h : ∀ᶠ g in 𝓝 x.1, c (g, x.2) = c' (g, x.2)) :
    rightDerivative S Z c x = rightDerivative S Z c' x := by
  unfold rightDerivative
  apply Filter.EventuallyEq.deriv_eq
  have := ((continuous_const_mul x.1).comp (S.ex_cont Z)).tendsto 0
  simp only [Function.comp_def, S.ex_zero, mul_one] at this
  exact this.eventually h

theorem dExt_congr {c c' : Frm G Gf ι δ} (x : G × Gf) (h : ∀ᶠ g in 𝓝 x.1, c (g, x.2) = c' (g, x.2)) :
    dExt w c x = dExt w c' x := by
  have h0 : c x = c' x := h.self_of_nhds
  unfold dExt
  simp only [h0, dRt_congr _ x h]

theorem dsmoo_congr (μ : Measure G) (Φ : G → Matrix (Finset ι) (Finset ι) ℝ) {c c' : Frm G Gf ι δ} (x : G × Gf)
    (h : ∀ᶠ g in 𝓝 x.1, ∀ z, Φ z ≠ 0 → c (g * z, x.2) = c' (g * z, x.2)) :
    dExt w (formSmoothing w μ Φ c) x = dExt w (formSmoothing w μ Φ c') x :=
  dExt_congr x (h.mono fun g hg => formSmoothing_congr μ Φ (g, x.2) hg)

theorem invariantExtension_zero (C : Cusps S Γ Kf m) (j : Fin m) (T : ℝ) : invariantExtension₂ Γ (C.b j) T (0 : Frm G Gf ι δ) = 0 := by
  funext x; simp only [invariantExtension₂]; split_ifs <;> rfl

theorem isContinuousEquivariantForm_cut_smul (hΦ : EulerPoincareKernel S μ Φ) (C : Cusps S Γ Kf m) (hK : L.K ≤ Kf) (j : Fin m) (T₂ : ℝ)
    {η₀ : Frm G Gf ι δ} (h : IsContinuousEquivariantForm w (parabolicRationalPoints Γ (C.par j)) L η₀) :
    IsContinuousEquivariantForm w (parabolicRationalPoints Γ (C.par j)) L (fun x => ((cut μ Φ (C.b j) T₂ x : ℝ) : ℂ) • η₀ x) := by
  refine ⟨⟨fun k hk x => ?_, fun γ hγ x => ?_, fun u x => ?_⟩, fun y => ?_⟩
  · rw [cut_K hΦ _ _ hk, Matrix.mulVec_smul, h.1.eqK k hk x]
  · rw [cut_left _ _ γ (fun w => C.inv j γ hγ.1 hγ.2 w), h.1.inv γ hγ x]
  · rw [cut_lev _ _ (u : Gf) (fun w => by simpa using C.right j 1 S.K.one_mem u (hK u.2) w), h.1.lev u x, smul_comm]
  · exact (Complex.continuous_ofReal.comp (cut_cont hΦ (C.meas j) T₂ y)).smul (h.2 y)

theorem norm_le_and_norm_le_exp_neg_height (C : Cusps S Γ Kf m) {Q : Set G} {Cq Cl B0 N : ℝ}
    (hCl : ∀ j (w : G × Gf) q, q ∈ Q → C.b j w - Cl ≤ C.b j (w.1 * q, w.2)) (hCl0 : 0 ≤ Cl) (hN : 0 ≤ N)
    {c : Frm G Gf ι δ} (F : Frm G Gf ι δ → Frm G Gf ι δ)
    (hbd : ∀ x B, (∀ q ∈ Q, ‖c (x.1 * q, x.2)‖ ≤ B) → ‖F c x‖ ≤ Cq * B)
    (hc : ∀ w, ‖c w‖ ≤ B0 ∧ ∀ j, ‖c w‖ ≤ B0 * Real.exp (-N * C.b j w)) (x : G × Gf) :
    ‖F c x‖ ≤ |Cq| * B0 * Real.exp (N * Cl) ∧
      ∀ j, ‖F c x‖ ≤ |Cq| * B0 * Real.exp (N * Cl) * Real.exp (-N * C.b j x) := by
  have hB0 : 0 ≤ B0 := le_trans (norm_nonneg _) (hc x).1
  have hE1 : 1 ≤ Real.exp (N * Cl) := Real.one_le_exp (by positivity)
  constructor
  · calc ‖F c x‖ ≤ Cq * B0 := hbd x B0 (fun q _ => (hc _).1)
      _ ≤ |Cq| * B0 := mul_le_mul_of_nonneg_right (le_abs_self _) hB0
      _ ≤ |Cq| * B0 * Real.exp (N * Cl) := le_mul_of_one_le_right (by positivity) hE1
  · intro j
    have h := hbd x (B0 * Real.exp (N * Cl) * Real.exp (-N * C.b j x)) (fun q hq => by
      calc _ ≤ B0 * Real.exp (-N * C.b j (x.1 * q, x.2)) := (hc _).2 j
        _ ≤ B0 * Real.exp (N * Cl + -N * C.b j x) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [hCl j x q hq])) hB0
        _ = _ := by rw [Real.exp_add]; ring)
    calc ‖F c x‖ ≤ Cq * (B0 * Real.exp (N * Cl) * Real.exp (-N * C.b j x)) := h
      _ ≤ |Cq| * (B0 * Real.exp (N * Cl) * Real.exp (-N * C.b j x)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ = _ := by ring

end CutoffFormDecay
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology Classical ComplexConjugate Kronecker Pointwise
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace CuspDecayStep
open InvariantFormExtension CutoffFormDecay DecayReductionStatements
open LocallySymmetricDeRham.CuspHeightOrbitBound (cut cut_bd cut_one cut_zero phi_supp)

theorem decayReductionCuspStep_of_deepCuspPrimitive : DeepCuspPrimitive → DecayReductionCuspStep := by
  intro hE hC hF hS hCu G A ι κ Gf δ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S w hGf μ _ Φ hΦ Γ L Kf m C hK hL T
  obtain ⟨TE, hTE⟩ := hE hC hF hS G A ι κ Gf δ S w hGf μ Φ hΦ Γ L Kf m C hK hL T
  obtain ⟨hS1, -⟩ := hS G A ι κ Gf δ S w hGf μ
  obtain ⟨hSc, Q, Cq, hQ, hbd⟩ := hS1 Φ hΦ Γ L
  obtain ⟨hCl, hCd, -⟩ := hC G A ι κ Gf δ S w hGf Γ L
  obtain ⟨Ks, hKs, hKs1, hKs2⟩ := phi_supp Φ hΦ.cs
  obtain ⟨U, hU, hUn⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨W, hWdef⟩ : ∃ W : Set G, W = ({1} ∪ U) * ({1} ∪ Ks) * ({1} ∪ Ks) * ({1} ∪ Q) := ⟨_, rfl⟩
  have hWc : IsCompact W := by
    rw [hWdef]
    exact (((isCompact_singleton.union hU).mul (isCompact_singleton.union hKs)).mul
      (isCompact_singleton.union hKs)).mul (isCompact_singleton.union hQ)
  have mem : ∀ a ∈ ({1} ∪ U : Set G), ∀ b ∈ ({1} ∪ Ks : Set G), ∀ c ∈ ({1} ∪ Ks : Set G),
      ∀ d ∈ ({1} ∪ Q : Set G), a * b * c * d ∈ W := fun a ha b hb c hc d hd => by
    rw [hWdef]; exact Set.mul_mem_mul (Set.mul_mem_mul (Set.mul_mem_mul ha hb) hc) hd
  have o1 : ∀ s : Set G, (1 : G) ∈ ({1} ∪ s : Set G) := fun s => Or.inl rfl
  have hm1 : ∀ u ∈ U, ∀ z ∈ Ks, ∀ z' ∈ Ks, u * z * z' ∈ W := fun u hu z hz z' hz' => by
    have := mem u (Or.inr hu) z (Or.inr hz) z' (Or.inr hz') 1 (o1 _); rwa [mul_one] at this
  have hm2 : ∀ u ∈ U, ∀ z ∈ Ks, u * z ∈ W := fun u hu z hz => by
    have := mem u (Or.inr hu) z (Or.inr hz) 1 (o1 _) 1 (o1 _); rwa [mul_one, mul_one] at this
  have hm3 : ∀ z ∈ Ks, z ∈ W := fun z hz => by
    have := mem 1 (o1 _) z (Or.inr hz) 1 (o1 _) 1 (o1 _); rwa [one_mul, mul_one, mul_one] at this
  have hm4 : ∀ q ∈ Q, q ∈ W := fun q hq => by
    have := mem 1 (o1 _) 1 (o1 _) 1 (o1 _) q (Or.inr hq); rwa [one_mul, one_mul, one_mul] at this
  obtain ⟨Cl₀, hCl0⟩ := C.lip (W ×ˢ {1}) (hWc.prod isCompact_singleton)
  obtain ⟨Cl, hCldef⟩ : ∃ Cl : ℝ, Cl = max Cl₀ 0 := ⟨_, rfl⟩
  have hClnn : 0 ≤ Cl := by rw [hCldef]; exact le_max_right _ _
  have lipA : ∀ j (v : G × Gf) q, q ∈ W → |C.b j (v.1 * q, v.2) - C.b j v| ≤ Cl := fun j v q hq => by
    have := hCl0 j v (q, 1) ⟨hq, rfl⟩
    have e : v * (q, (1 : Gf)) = (v.1 * q, v.2) := by ext <;> simp
    rw [e] at this
    exact this.trans (by rw [hCldef]; exact le_max_left _ _)
  have lip : ∀ j (v : G × Gf) q, q ∈ W → C.b j v - Cl ≤ C.b j (v.1 * q, v.2) := fun j v q hq => by
    linarith [(abs_le.1 (lipA j v q hq)).1]
  have lipU : ∀ j (v : G × Gf) q, q ∈ W → C.b j (v.1 * q, v.2) ≤ C.b j v + Cl := fun j v q hq => by
    linarith [(abs_le.1 (lipA j v q hq)).2]
  obtain ⟨M, hM0, hext⟩ := isContinuousEquivariantForm_invariantExtension (w := w) (L := L) C hK
  obtain ⟨T₂, hT₂⟩ : ∃ T₂ : ℝ, T₂ = M + Cl + 1 := ⟨_, rfl⟩
  refine ⟨max (T + Cl) (max (TE + 1) (T₂ + Cl + 1)), fun J j₀ β k hβ hk hd hc hj₀ hvan => ?_⟩
  obtain ⟨η₀, hη₀, hη₀d, hdec, hη₀v, hk0, hTE'⟩ := hTE j₀ β k hβ hk hd hc
  obtain ⟨Mχ, hMχ⟩ := cut_bd (μ := μ) hΦ (C.b j₀) T₂
  have hMχ0 : 0 ≤ Mχ := le_trans (abs_nonneg _) (hMχ 1)
  obtain ⟨ζ, hζdef⟩ : ∃ ζ : Frm G Gf ι δ, ζ = fun x => ((cut μ Φ (C.b j₀) T₂ x : ℝ) : ℂ) • η₀ x := ⟨_, rfl⟩
  have hζ : IsContinuousEquivariantForm w (parabolicRationalPoints Γ (C.par j₀)) L ζ := by rw [hζdef]; exact isContinuousEquivariantForm_cut_smul hΦ C hK j₀ T₂ hη₀
  have hζs : ∀ v, ζ v ≠ 0 → 0 + M < C.b j₀ v := by
    intro v hv
    by_contra hlt
    apply hv
    have h0 : cut μ Φ (C.b j₀) T₂ v = 0 := cut_zero _ _ v (fun z hz hT => by
      have := lipU j₀ v z (hm3 z (hKs2 hz))
      exact hlt (by linarith))
    rw [hζdef]; simp [h0]
  obtain ⟨η, hηdef⟩ : ∃ η : Frm G Gf ι δ, η = invariantExtension₂ Γ (C.b j₀) 0 ζ := ⟨_, rfl⟩
  have hη : IsContinuousEquivariantForm w Γ L η := by rw [hηdef]; exact hext j₀ 0 le_rfl ζ hζ hζs
  have hsη : Form w Γ L (formSmoothing w μ Φ η) := (hSc η hη).1
  have hdη : Form w Γ L (dExt w (formSmoothing w μ Φ η)) := (hCd _ hsη).1
  have hsβ : Form w Γ L (formSmoothing w μ Φ β) := (hSc β (form_isContinuousEquivariantForm hβ)).1
  have e1 : formSmoothing w μ Φ β - dExt w (formSmoothing w μ Φ η) = (-1 : ℂ) • dExt w (formSmoothing w μ Φ η) + formSmoothing w μ Φ β := by
    rw [neg_one_smul]; abel
  have hζb : ∀ v, ‖ζ v‖ ≤ Mχ * ‖η₀ v‖ := fun v => by
    rw [hζdef, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hMχ v) (norm_nonneg _)
  have hηB : ∀ N : ℝ, 0 ≤ N → ∃ B' : ℝ, ∀ v, ‖η v‖ ≤ B' ∧ ∀ j', ‖η v‖ ≤ B' * Real.exp (-N * C.b j' v) := by
    intro N hN
    obtain ⟨B, hB⟩ := hdec N
    have hB' : 0 ≤ |B| := abs_nonneg _
    refine ⟨Mχ * |B|, fun v => ?_⟩
    by_cases h : ∃ γ ∈ Γ, 0 < C.b j₀ (γ * v)
    · obtain ⟨γ, hγ, hb⟩ := h
      rw [hηdef, invariantExtension_eq_of_lt C j₀ le_rfl hζ.1.inv hγ hb]
      by_cases hz : ζ (γ * v) = 0
      · rw [hz, norm_zero]
        exact ⟨by positivity, fun j' => by positivity⟩
      · have norms_le_uniformBound := hζs _ hz
        have hpos : 0 < C.b j₀ (γ * v) := by linarith
        have h1 : ‖η₀ (γ * v)‖ ≤ |B| := by
          refine (hB (γ * v) hpos).1.trans ((mul_le_mul_of_nonneg_right (le_abs_self B) (Real.exp_pos _).le).trans ?_)
          exact mul_le_of_le_one_right hB' (Real.exp_le_one_iff.2 (by nlinarith))
        refine ⟨(hζb _).trans (mul_le_mul_of_nonneg_left h1 hMχ0), fun j' => ?_⟩
        by_cases hj' : 0 < C.b j' v
        · have := (hB (γ * v) hpos).2 j' γ⁻¹ (Γ.inv_mem hγ) (by rwa [inv_mul_cancel_left])
          rw [inv_mul_cancel_left] at this
          calc ‖ζ (γ * v)‖ ≤ Mχ * ‖η₀ (γ * v)‖ := hζb _
            _ ≤ Mχ * (|B| * Real.exp (-N * C.b j' v)) := mul_le_mul_of_nonneg_left
                (this.trans (mul_le_mul_of_nonneg_right (le_abs_self B) (Real.exp_pos _).le)) hMχ0
            _ = _ := by ring
        · have : 1 ≤ Real.exp (-N * C.b j' v) := Real.one_le_exp (by nlinarith)
          calc ‖ζ (γ * v)‖ ≤ Mχ * |B| := (hζb _).trans (mul_le_mul_of_nonneg_left h1 hMχ0)
            _ ≤ Mχ * |B| * Real.exp (-N * C.b j' v) := le_mul_of_one_le_right (by positivity) this
    · rw [hηdef, invariantExtension_eq_zero_of_not_lt (fun γ hγ h' => h ⟨γ, hγ, h'⟩), norm_zero]
      exact ⟨by positivity, fun j' => by positivity⟩
  have hFβ₁ : Form w Γ L (formSmoothing w μ Φ β - dExt w (formSmoothing w μ Φ η)) := by rw [e1]; exact (hCl _ _ (-1) hdη hsβ).1
  refine ⟨η, hη, ?_, hFβ₁, ?_, ?_, ?_, ?_⟩
  · obtain ⟨B', hB'⟩ := hηB 0 le_rfl
    exact ⟨B', fun v => (hB' v).1⟩
  · intro x P hP
    have h1 : formSmoothing w μ Φ β x P = 0 := (hSc β (form_isContinuousEquivariantForm hβ)).2.1 k hk x P hP
    have h2 : dExt w (formSmoothing w μ Φ η) x P = 0 := by
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · have hζ0 : ζ = 0 := by rw [hζdef, hk0 rfl]; funext x; simp
        have : η = 0 := by rw [hηdef, hζ0]; exact invariantExtension_zero C j₀ 0
        rw [this, formSmoothing_zero_eq_zero, dExt_zero]; rfl
      · have hd1 : HasFormDegree (k - 1) η := by
          rw [hηdef]; exact invariantExtension₂_phiModuleDegree (fun x P hP => by rw [hζdef]; simp [hη₀d x P hP])
        have := ((hCd _ hsη).2.2.2.2.2.1 (k - 1) ((hSc η hη).2.1 (k - 1) hd1)).1
        rw [Nat.sub_add_cancel hkpos] at this
        exact this x P hP
    simp [h1, h2]
  · intro N hN
    obtain ⟨Bβ, hBβ⟩ := hd N hN
    obtain ⟨Bη, hBη⟩ := hηB N hN
    have D1 := norm_le_and_norm_le_exp_neg_height C (Q := Q) (Cq := Cq) (c := β) (fun j v q hq => lip j v q (hm4 q hq)) hClnn hN (formSmoothing w μ Φ)
      (fun x B' h => (hbd β (fun y => (hβ.2 y).cont) x B' h).1) hBβ
    have D2 := norm_le_and_norm_le_exp_neg_height C (Q := Q) (Cq := Cq) (c := η) (fun j v q hq => lip j v q (hm4 q hq)) hClnn hN
      (fun c => dExt w (formSmoothing w μ Φ c)) (fun x B' h => (hbd η hη.2 x B' h).2) hBη
    refine ⟨|Cq| * Bβ * Real.exp (N * Cl) + |Cq| * Bη * Real.exp (N * Cl), fun x => ⟨?_, fun j => ?_⟩⟩
    · show ‖formSmoothing w μ Φ β x - dExt w (formSmoothing w μ Φ η) x‖ ≤ _
      exact (norm_sub_le _ _).trans (add_le_add (D1 x).1 (D2 x).1)
    · show ‖formSmoothing w μ Φ β x - dExt w (formSmoothing w μ Φ η) x‖ ≤ _
      calc _ ≤ ‖formSmoothing w μ Φ β x‖ + ‖dExt w (formSmoothing w μ Φ η) x‖ := norm_sub_le _ _
        _ ≤ _ := add_le_add ((D1 x).2 j) ((D2 x).2 j)
        _ = _ := by ring
  · rw [e1, (hCl _ _ (-1) hdη hsβ).2.1, (hCd _ hsη).2.2.1, smul_zero, zero_add,
      (hSc β (form_isContinuousEquivariantForm hβ)).2.2.2.1 hβ]
    intro j x hx
    obtain ⟨γ, hγ, hb⟩ := hx
    have hb1 : T + Cl < C.b j (γ * x) := (le_max_left _ _).trans_lt hb
    have h0 : formSmoothing w μ Φ (dExt w β) x = formSmoothing w μ Φ 0 x := formSmoothing_congr μ Φ x fun z hz => by
      refine hc j _ ⟨γ, hγ, ?_⟩
      have := lip j (γ * x) z (hm3 z (hKs1 z hz))
      have e : γ * (x.1 * z, x.2) = ((γ * x).1 * z, (γ * x).2) := by ext <;> simp [mul_assoc]
      rw [e]; linarith
    rw [h0, formSmoothing_zero_eq_zero]; rfl
  · rintro j hj x ⟨γ, hγ, hb⟩
    rw [← hFβ₁.1.inv γ hγ x]
    generalize γ * x = y at hb ⊢
    have hT₂0 : 0 < T₂ := by rw [hT₂]; linarith
    have hb1 : T + Cl < C.b j y := (le_max_left _ _).trans_lt hb
    have hb2 : TE + 1 < C.b j y := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hb
    have hb3 : T₂ + Cl + 1 < C.b j y := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hb
    have hnb : ∀ᶠ g in 𝓝 y.1, y.1⁻¹ * g ∈ U := by
      have := (continuous_const_mul y.1⁻¹).tendsto y.1
      rw [inv_mul_cancel] at this
      exact this hUn
    show formSmoothing w μ Φ β y - dExt w (formSmoothing w μ Φ η) y = 0
    rcases Finset.mem_insert.1 hj with hjj | hjJ
    · rw [hjj] at hb1 hb2 hb3
      rw [← hTE' y (by linarith), sub_eq_zero]
      apply dsmoo_congr
      filter_upwards [hnb] with g hg z hz
      have hzK := hKs1 z hz
      have hgz : (g * z, y.2) = (y.1 * (y.1⁻¹ * g * z), y.2) := by simp [mul_assoc]
      have hpos : 0 < C.b j₀ (1 * (g * z, y.2)) := by
        rw [one_mul, hgz]; have := lip j₀ y _ (hm2 _ hg z hzK); linarith
      rw [hηdef, invariantExtension_eq_of_lt C j₀ le_rfl hζ.1.inv (Γ.one_mem) hpos, one_mul, hζdef]
      show η₀ (g * z, y.2) = ((cut μ Φ (C.b j₀) T₂ (g * z, y.2) : ℝ) : ℂ) • η₀ (g * z, y.2)
      rw [cut_one hΦ _ _ _ (fun z' hz' => ?_), Complex.ofReal_one, one_smul]
      show T₂ < C.b j₀ (g * z * z', y.2)
      have e : (g * z * z', y.2) = (y.1 * (y.1⁻¹ * g * z * z'), y.2) := by simp [mul_assoc]
      rw [e]; have := lip j₀ y _ (hm1 _ hg z hzK z' (hKs2 hz')); linarith
    · have hjne : j₀ ≠ j := fun h => hj₀ (h ▸ hjJ)
      have hs0 : formSmoothing w μ Φ β y = 0 := by
        have h0 : formSmoothing w μ Φ β y = formSmoothing w μ Φ 0 y := formSmoothing_congr μ Φ y fun z hz => by
          refine hvan j hjJ _ ⟨1, Γ.one_mem, ?_⟩
          rw [one_mul]; have := lip j y z (hm3 z (hKs1 z hz)); show T < C.b j (y.1 * z, y.2); linarith
        rw [h0, formSmoothing_zero_eq_zero]; rfl
      have hd0 : dExt w (formSmoothing w μ Φ η) y = 0 := by
        rw [dsmoo_congr μ Φ (c' := 0) y ?_, formSmoothing_zero_eq_zero, dExt_zero]
        · rfl
        filter_upwards [hnb] with g hg z hz
        have hgz : (g * z, y.2) = (y.1 * (y.1⁻¹ * g * z), y.2) := by simp [mul_assoc]
        have hbj : T₂ + 1 ≤ C.b j (g * z, y.2) ∧ T < C.b j (g * z, y.2) := by
          rw [hgz]; have := lip j y _ (hm2 _ hg z (hKs1 z hz)); constructor <;> linarith
        show η (g * z, y.2) = 0
        by_cases h : ∃ γ₁ ∈ Γ, 0 < C.b j₀ (γ₁ * (g * z, y.2))
        · obtain ⟨γ₁, hγ₁, hp⟩ := h
          rw [hηdef, invariantExtension_eq_of_lt C j₀ le_rfl hζ.1.inv hγ₁ hp, hζdef]
          show ((cut μ Φ (C.b j₀) T₂ _ : ℝ) : ℂ) • η₀ (γ₁ * (g * z, y.2)) = 0
          rw [hη₀v _ (fun t ht => ?_), smul_zero]
          refine hvan j hjJ _ ⟨γ₁⁻¹, Γ.inv_mem hγ₁, ?_⟩
          have hc' := C.cmp j₀ j hjne γ₁⁻¹ (Γ.inv_mem hγ₁) (γ₁ * (g * z, y.2)) t ht hp
            (by rw [inv_mul_cancel_left]; linarith [hbj.1])
          rw [inv_mul_cancel_left] at hc'
          linarith [hbj.2]
        · rw [hηdef, invariantExtension_eq_zero_of_not_lt (fun γ hγ h' => h ⟨γ, hγ, h'⟩)]
      rw [hs0, hd0, sub_zero]

end CuspDecayStep
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology ComplexConjugate Pointwise Classical Kronecker
open Filter LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (Disc complexify₂)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace LocallyFiniteAverageCodifferential
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ} {w : S.CoefficientSystem δ}
  {L : ArithmeticGroupCohomology.Level ℂ Gf} {Γ : Subgroup (G × Gf)} {e e' : Frm G Gf ι δ}
variable (Γ) in
def av (e : Frm G Gf ι δ) : Frm G Gf ι δ := fun z => ∑ᶠ γ : Γ, e ((γ : G × Gf)⁻¹ * z)
variable (Γ) in
def LF (e : Frm G Gf ι δ) : Prop :=
  ∀ z : G × Gf, ∃ W ∈ 𝓝 z.1, {γ : Γ | ∃ w ∈ W, e ((γ : G × Gf)⁻¹ * (w, z.2)) ≠ 0}.Finite
theorem locallyFinite_of_compact_support (hd : Disc Γ) {Q : Set (G × Gf)} (hQ : IsCompact Q) (he : ∀ z, e z ≠ 0 → z ∈ Q) : LF Γ e := by
  intro z
  obtain ⟨W, hWc, hW⟩ := exists_compact_mem_nhds z.1
  refine ⟨W, hW, ?_⟩
  have hc : IsCompact ((W ×ˢ {z.2}) * Q⁻¹) := (hWc.prod isCompact_singleton).mul hQ.inv
  refine ((hd _ hc).preimage (f := Subtype.val) Subtype.val_injective.injOn).subset ?_
  rintro γ ⟨w, hw, h⟩
  refine ⟨?_, γ.2⟩
  have : (γ : G × Gf) = (w, z.2) * ((γ : G × Gf)⁻¹ * (w, z.2))⁻¹ := by group
  rw [this]
  exact Set.mul_mem_mul (Set.mk_mem_prod hw (Set.mem_singleton _)) (Set.inv_mem_inv.2 (he _ h))
theorem fin_at (h : LF Γ e) (z : G × Gf) : {γ : Γ | e ((γ : G × Gf)⁻¹ * z) ≠ 0}.Finite := by
  obtain ⟨W, hW, hf⟩ := h z
  exact hf.subset fun γ hγ => ⟨z.1, mem_of_mem_nhds hW, hγ⟩
theorem mem_at (h : LF Γ e) (z : G × Gf) (γ : Γ) (hγ : e ((γ : G × Gf)⁻¹ * z) ≠ 0) : γ ∈ (fin_at h z).toFinset :=
  (fin_at h z).mem_toFinset.2 hγ
theorem av_eq_finset_sum {T : Finset Γ} {z : G × Gf} (hT : ∀ γ : Γ, e ((γ : G × Gf)⁻¹ * z) ≠ 0 → γ ∈ T) :
    av Γ e z = ∑ γ ∈ T, e ((γ : G × Gf)⁻¹ * z) :=
  finsum_eq_sum_of_support_subset _ fun γ hγ => hT γ hγ
theorem mv_sum {I : Type} (M : Matrix (Finset ι × δ) (Finset ι × δ) ℂ) (T : Finset I) (v : I → Finset ι × δ → ℂ) :
    M *ᵥ ∑ γ ∈ T, v γ = ∑ γ ∈ T, M *ᵥ v γ := map_sum (Matrix.mulVecLin M) v T
theorem e_K (he : Form w ⊥ L e) {k : G} (hk : k ∈ S.K) {v : G × Gf} (h : e v = 0) : e (v.1 * k, v.2) = 0 := by
  have := he.1.eqK k⁻¹ (S.K.inv_mem hk) (v.1 * k, v.2)
  simp only [mul_inv_cancel_right] at this
  have e0 : (v.1, v.2) = v := rfl
  rw [e0, h, Matrix.mulVec_zero] at this
  exact this.symm
theorem av_mul_left_invariant (γ : Γ) (x : G × Gf) : av Γ e ((γ : G × Gf) * x) = av Γ e x := by
  unfold av
  rw [← finsum_comp_equiv (Equiv.mulLeft γ)]
  refine finsum_congr fun δ => ?_
  simp [mul_assoc]
theorem isSmoothForm_av (hL : LF Γ e) (hs : IsSmoothForm S e) : IsSmoothForm S (av Γ e) := fun y x₀ => by
  obtain ⟨W, hW, hfin⟩ := hL (x₀, y)
  have hsm : UnitaryBaseChange.IsLocallySmoothRestriction S.toLG fun w => ∑ γ ∈ hfin.toFinset, e ((γ : G × Gf)⁻¹ * (w, y)) :=
    IsLocallySmoothRestriction.sum _ fun γ => (hs (((γ : G × Gf)⁻¹).2 * y)).shL ((γ : G × Gf)⁻¹).1
  obtain ⟨Fn, hFn, hev⟩ := hsm x₀
  refine ⟨Fn, hFn, (hev.and hW).mono fun w hw => ?_⟩
  rw [← hw.1]
  exact av_eq_finset_sum (fun γ hγ => hfin.mem_toFinset.2 ⟨w, hw.2, hγ⟩)
theorem form_av (hL : LF Γ e) (he : Form w ⊥ L e) : Form w Γ L (av Γ e) := by
  refine ⟨⟨fun k hk x => ?_, fun γ hγ x => av_mul_left_invariant ⟨γ, hγ⟩ x, fun u x => ?_⟩, isSmoothForm_av hL he.2⟩
  · have e1 : ∀ γ : G × Gf, γ * (x.1 * k, x.2) = ((γ * x).1 * k, (γ * x).2) := fun γ =>
      Prod.ext (by simp [mul_assoc]) rfl
    have hT : ∀ γ : Γ, e ((γ : G × Gf)⁻¹ * (x.1 * k, x.2)) ≠ 0 → γ ∈ (fin_at hL x).toFinset := fun γ hγ =>
      mem_at hL x γ fun h0 => hγ (by rw [e1]; exact e_K he hk h0)
    rw [av_eq_finset_sum hT, av_eq_finset_sum (mem_at hL x), mv_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [e1]; exact he.1.eqK k hk _
  · have e1 : ∀ γ : G × Gf, γ * (x.1, x.2 * u) = ((γ * x).1, (γ * x).2 * u) := fun γ =>
      Prod.ext rfl (by simp [mul_assoc])
    have hT : ∀ γ : Γ, e ((γ : G × Gf)⁻¹ * (x.1, x.2 * u)) ≠ 0 → γ ∈ (fin_at hL x).toFinset := fun γ hγ =>
      mem_at hL x γ fun h0 => hγ (by rw [e1, he.1.lev u, h0, smul_zero])
    rw [av_eq_finset_sum hT, av_eq_finset_sum (mem_at hL x), Finset.smul_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [e1]; exact he.1.lev u _
theorem av_phiModuleDegree {k : ℕ} (hL : LF Γ e) (hd : HasFormDegree k e) : HasFormDegree k (av Γ e) := fun x P hP => by
  rw [av_eq_finset_sum (mem_at hL x), Finset.sum_apply]
  exact Finset.sum_eq_zero fun γ _ => hd _ P hP
theorem hasCompactSupportModLattice_av {Q : Set (G × Gf)} (hQ : IsCompact Q) (he : ∀ z, e z ≠ 0 → z ∈ Q) : HasCompactSupportModLattice Γ (av Γ e) := by
  refine ⟨Q, hQ, fun x hx => ?_⟩
  by_contra hn
  apply hx
  refine finsum_eq_zero_of_forall_eq_zero fun γ => ?_
  by_contra h0
  exact hn ⟨γ, γ.2, _, he _ h0, by simp⟩
theorem av_smul_add₂ (hL : LF Γ e) (hL' : LF Γ e') (s : ℂ) : av Γ (s • e + e') = s • av Γ e + av Γ e' := by
  funext z
  have h1 : ∀ γ : Γ, e ((γ : G × Gf)⁻¹ * z) ≠ 0 → γ ∈ (fin_at hL z).toFinset ∪ (fin_at hL' z).toFinset :=
    fun γ h => Finset.mem_union_left _ (mem_at hL z γ h)
  have h2 : ∀ γ : Γ, e' ((γ : G × Gf)⁻¹ * z) ≠ 0 → γ ∈ (fin_at hL z).toFinset ∪ (fin_at hL' z).toFinset :=
    fun γ h => Finset.mem_union_right _ (mem_at hL' z γ h)
  have h3 : ∀ γ : Γ, (s • e + e') ((γ : G × Gf)⁻¹ * z) ≠ 0 → γ ∈ (fin_at hL z).toFinset ∪ (fin_at hL' z).toFinset := by
    intro γ h
    by_contra hn
    have a := fun hh => hn (h1 γ hh)
    have b := fun hh => hn (h2 γ hh)
    apply h
    simp [not_not.1 a, not_not.1 b]
  rw [av_eq_finset_sum h3, Pi.add_apply, Pi.smul_apply, av_eq_finset_sum h1, av_eq_finset_sum h2, Finset.smul_sum, ← Finset.sum_add_distrib]
  rfl
theorem groupAverage_smul (hL : LF Γ e) (s : ℂ) : av Γ (s • e) = s • av Γ e := by
  funext z
  have h3 : ∀ γ : Γ, (s • e) ((γ : G × Gf)⁻¹ * z) ≠ 0 → γ ∈ (fin_at hL z).toFinset := by
    intro γ h
    refine mem_at hL z γ fun h0 => h ?_
    simp [h0]
  rw [av_eq_finset_sum h3, Pi.smul_apply, av_eq_finset_sum (mem_at hL z), Finset.smul_sum]
  rfl
theorem av_comp_mul_left (γ : Γ) : av Γ (fun z => e ((γ : G × Gf) * z)) = av Γ e := by
  funext z
  unfold av
  rw [← finsum_comp_equiv (Equiv.mulRight γ)]
  simp [mul_assoc]
theorem rightDerivative_av_finite_sum (hL : LF Γ e) (hs : IsSmoothForm S e) (z : G × Gf) : ∃ T : Finset Γ,
    (∀ Z, rightDerivative S Z (av Γ e) z = ∑ γ ∈ T, rightDerivative S Z e ((γ : G × Gf)⁻¹ * z)) ∧
    (∀ Z, ∀ γ : Γ, γ ∉ T → rightDerivative S Z e ((γ : G × Gf)⁻¹ * z) = 0) ∧ ∀ γ : Γ, e ((γ : G × Gf)⁻¹ * z) ≠ 0 → γ ∈ T := by
  obtain ⟨W, hW, hfin⟩ := hL z
  have ev : ∀ Z : S.g, ∀ᶠ t in 𝓝 (0 : ℝ), z.1 * S.ex Z t ∈ W := fun Z => by
    have c : ContinuousAt (fun t => z.1 * S.ex Z t) 0 :=
      S.toLG.emb.isInducing.continuousAt_iff.2 (cR (L := S.toLG) Z z.1).continuousAt
    apply c.eventually
    simpa [S.ex_zero] using hW
  have e1 : ∀ (γ : G × Gf) (Z : S.g) (t : ℝ), ((γ⁻¹ * z).1 * S.ex Z t, (γ⁻¹ * z).2) = γ⁻¹ * (z.1 * S.ex Z t, z.2) :=
    fun γ Z t => Prod.ext (by simp [mul_assoc]) rfl
  refine ⟨hfin.toFinset, fun Z => ?_, fun Z γ hγ => ?_, fun γ hγ => hfin.mem_toFinset.2 ⟨z.1, mem_of_mem_nhds hW, hγ⟩⟩
  · have h1 : (fun t => av Γ e (z.1 * S.ex Z t, z.2)) =ᶠ[𝓝 0]
        fun t => ∑ γ ∈ hfin.toFinset, e ((γ : G × Gf)⁻¹ * (z.1 * S.ex Z t, z.2)) :=
      (ev Z).mono fun t ht => av_eq_finset_sum fun γ hγ => hfin.mem_toFinset.2 ⟨_, ht, hγ⟩
    have h2 : HasDerivAt (fun t => ∑ γ ∈ hfin.toFinset, e ((γ : G × Gf)⁻¹ * (z.1 * S.ex Z t, z.2)))
        (∑ γ ∈ hfin.toFinset, rightDerivative S Z e ((γ : G × Gf)⁻¹ * z)) 0 := by
      refine HasDerivAt.fun_sum fun γ _ => ?_
      have := (hs ((γ : G × Gf)⁻¹ * z).2).hR Z ((γ : G × Gf)⁻¹ * z).1
      simp only [e1] at this
      have e2 : rightDerivative S Z e ((γ : G × Gf)⁻¹ * z) = UnitaryBaseChange.rightLieDerivative₂ S.toLG Z (fun x => e (x, ((γ : G × Gf)⁻¹ * z).2)) ((γ : G × Gf)⁻¹ * z).1 := rfl
      rw [e2]; exact this
    exact h1.deriv_eq.trans h2.deriv
  · have h1 : (fun t => e (((γ : G × Gf)⁻¹ * z).1 * S.ex Z t, ((γ : G × Gf)⁻¹ * z).2)) =ᶠ[𝓝 0] fun _ => 0 :=
      (ev Z).mono fun t ht => by
        change e (((γ : G × Gf)⁻¹ * z).1 * S.ex Z t, ((γ : G × Gf)⁻¹ * z).2) = 0
        rw [e1]
        by_contra h0
        exact hγ (hfin.mem_toFinset.2 ⟨_, ht, h0⟩)
    exact h1.deriv_eq.trans (by simp)
theorem dCod_av (hL : LF Γ e) (hs : IsSmoothForm S e) : dCod w (av Γ e) = av Γ (dCod w e) := by
  funext z
  obtain ⟨T, h1, h2, h3⟩ := rightDerivative_av_finite_sum hL hs z
  have hT : ∀ γ : Γ, dCod w e ((γ : G × Gf)⁻¹ * z) ≠ 0 → γ ∈ T := by
    intro γ h
    by_contra hn
    apply h
    have h0 : e ((γ : G × Gf)⁻¹ * z) = 0 := by
      by_contra h0
      exact hn (h3 γ h0)
    simp [dCod, h2 _ γ hn, h0]
  rw [av_eq_finset_sum hT]
  have h4 := av_eq_finset_sum (e := e) h3
  simp only [dCod, h1, h4, mv_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
end LocallyFiniteAverageCodifferential
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology ComplexConjugate Kronecker
open MeasureTheory Filter LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ latticeImage OpenLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace TestFormUnfolding
open LocallyFiniteAverageCodifferential LocallySymmetricDeRham.ConjugateExtensionCodifferential LocallySymmetricDeRham.UnfoldingIntegral LocallySymmetricDeRham.FormPairingChainMap
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ}
  (w : S.CoefficientSystem δ) (g : Glob G Gf) (L : ArithmeticGroupCohomology.Level ℂ Gf)
def testElement (a : δ) (F : LocallySymmetricDeRham.Frm G Gf ι) : Frm G Gf ι δ := fun x p => conj (w.W x.1 a p.2) * F x p.1
theorem fltD_tst_eq_ite (a b : δ) (F : LocallySymmetricDeRham.Frm G Gf ι) : dualFlatFrameComponent w (testElement w a F) b = if b = a then F else 0 := by
  funext x P
  have h : w.W x.1 * w.W x.1⁻¹ = 1 := by rw [← map_mul]; simp
  have h2 : ∑ e, w.W x.1 a e * w.W x.1⁻¹ e b = (1 : Matrix δ δ ℂ) a b := by rw [← h]; rfl
  have h3 : ∀ e, (w.W x.1⁻¹)ᴴ b e * (conj (w.W x.1 a e) * F x P) = conj (w.W x.1 a e * w.W x.1⁻¹ e b) * F x P := fun e => by
    rw [Matrix.conjTranspose_apply, map_mul]
    simp only [starRingEnd_apply]
    ring
  show ∑ e, (w.W x.1⁻¹)ᴴ b e * (conj (w.W x.1 a e) * F x P) = _
  simp only [h3]
  rw [← Finset.sum_mul, ← map_sum, h2, Matrix.one_apply]
  by_cases hb : b = a
  · simp [hb]
  · simp [hb, Ne.symm hb]
theorem tst_translate_eq_sum (a : δ) (F : LocallySymmetricDeRham.Frm G Gf ι) (γ x : G × Gf) :
    testElement w a F (γ * x) = ∑ e, conj (w.W γ.1 a e) • testElement w e (fun z => F (γ * z)) x := by
  funext p
  show conj (w.W (γ.1 * x.1) a p.2) * F (γ * x) p.1 = _
  rw [map_mul, Matrix.mul_apply, map_sum, Finset.sum_mul, Finset.sum_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp [testElement, mul_assoc]
theorem tst_smul_add (a : δ) (s : ℂ) (F F' : LocallySymmetricDeRham.Frm G Gf ι) : testElement w a (s • F + F') = s • testElement w a F + testElement w a F' := by
  funext x p
  simp only [testElement, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring
theorem degree_tst {k : ℕ} (a : δ) {F : LocallySymmetricDeRham.Frm G Gf ι} (h : LocallySymmetricDeRham.HasDegree₂ k F) : HasFormDegree k (testElement w a F) := fun x p hp => by
  simp [testElement, h x p.1 hp]
def FlatFrameForCoefficients : Prop :=
  (∀ c : Frm G Gf ι δ, (IsSmoothForm S c ↔ ∀ a, LocallySymmetricDeRham.IsSmoothForm₂ S (flt w c a)) ∧ (IsSmoothForm S c ↔ ∀ a, LocallySymmetricDeRham.IsSmoothForm₂ S (dualFlatFrameComponent w c a)) ∧
    (IsSmoothForm S c → ∀ a, flt w (dExt w c) a = LocallySymmetricDeRham.dExt S (flt w c a) ∧ dualFlatFrameComponent w (dCod w c) a = LocallySymmetricDeRham.dCod S (dualFlatFrameComponent w c a)) ∧
    (∀ L, (IsEquivariantForm w ⊥ L c ↔ ∀ a, LocallySymmetricDeRham.IsEquivariantForm₃ S ⊥ L (flt w c a)) ∧ (IsEquivariantForm w ⊥ L c ↔ ∀ a, LocallySymmetricDeRham.IsEquivariantForm₃ S ⊥ L (dualFlatFrameComponent w c a))) ∧
    ∀ c' x, ∑ p, c x p * conj (c' x p) = ∑ a, ∑ P, flt w c a x P * conj (dualFlatFrameComponent w c' a x P)) ∧
  (∀ F : δ → LocallySymmetricDeRham.Frm G Gf ι, (∃! c : Frm G Gf ι δ, flt w c = F) ∧ ∃! c : Frm G Gf ι δ, dualFlatFrameComponent w c = F)
variable {w L}
theorem form_flt (h : FlatFrameForCoefficients (Gf := Gf) w) (c : Frm G Gf ι δ) : Form w ⊥ L c ↔ ∀ a, LocallySymmetricDeRham.Form S ⊥ L (flt w c a) := by
  have h1 := h.1 c
  constructor
  · rintro ⟨e, s⟩ a
    exact ⟨(h1.2.2.2.1 L).1.1 e a, h1.1.1 s a⟩
  · intro f
    exact ⟨(h1.2.2.2.1 L).1.2 fun a => (f a).1, h1.1.2 fun a => (f a).2⟩
theorem form_dualFlatFrameComponent (h : FlatFrameForCoefficients (Gf := Gf) w) (c : Frm G Gf ι δ) : Form w ⊥ L c ↔ ∀ a, LocallySymmetricDeRham.Form S ⊥ L (dualFlatFrameComponent w c a) := by
  have h1 := h.1 c
  constructor
  · rintro ⟨e, s⟩ a
    exact ⟨(h1.2.2.2.1 L).2.1 e a, h1.2.1.1 s a⟩
  · intro f
    exact ⟨(h1.2.2.2.1 L).2.2 fun a => (f a).1, h1.2.1.2 fun a => (f a).2⟩
theorem form_tst (h : FlatFrameForCoefficients (Gf := Gf) w) {F : LocallySymmetricDeRham.Frm G Gf ι} (hF : LocallySymmetricDeRham.Form S ⊥ L F) (a : δ) : Form w ⊥ L (testElement w a F) :=
  (form_dualFlatFrameComponent h _).2 fun b => by
    rw [fltD_tst_eq_ite]
    split_ifs
    · exact hF
    · exact LocallySymmetricDeRham.FormComplexRepresentation.form_zero S L
theorem dCod_tst (h : FlatFrameForCoefficients (Gf := Gf) w) {F : LocallySymmetricDeRham.Frm G Gf ι} (hF : LocallySymmetricDeRham.Form S ⊥ L F) (a : δ) :
    dCod w (testElement w a F) = testElement w a (LocallySymmetricDeRham.dCod S F) := by
  refine (h.2 (dualFlatFrameComponent w (dCod w (testElement w a F)))).2.unique rfl ?_
  funext b
  rw [((h.1 _).2.2.1 (form_tst h hF a).2 b).2, fltD_tst_eq_ite, fltD_tst_eq_ite]
  split_ifs
  · rfl
  · funext x; simp [LocallySymmetricDeRham.dCod, LocallySymmetricDeRham.dRight]
theorem cont_sum {X : Type} [TopologicalSpace X] {c Φ : X → Finset ι × δ → ℂ} (hc : Continuous c) (hΦ : Continuous Φ) :
    Continuous fun x => ∑ p, c x p * conj (Φ x p) :=
  continuous_finset_sum _ fun P _ => ((continuous_apply P).comp hc).mul (Complex.continuous_conj.comp ((continuous_apply P).comp hΦ))
variable {g}
theorem integrable_sum_mul_conj {c Φ : Frm G Gf ι δ} (hcc : Continuous c) (hcΦ : Continuous Φ) (hc : Form w (latticeImage g) L c)
    (hΦ : Form w (latticeImage g) L Φ) (hs : HasCompactSupportModLattice (latticeImage g) Φ) :
    Integrable (fun x => ∑ p, c (g.e x) p * conj (Φ (g.e x) p)) (g.μ.restrict g.D) := by
  have fin : IsFiniteMeasure (g.μ.restrict g.D) := ⟨by simpa using g.vol⟩
  have hu := cont_sum hcc hcΦ
  obtain ⟨Q, hQ, e⟩ := hs
  obtain ⟨B, hB⟩ := LocallySymmetricDeRham.RightDerivativeIntegral.bdd_of hu (fun γ hγ x => by simp only [hc.1.inv γ hγ x, hΦ.1.inv γ hγ x]) hQ
    fun x hx => e x fun h0 => hx (by simp [h0])
  exact Integrable.of_bound (hu.comp g.e.continuous).aestronglyMeasurable B (.of_forall fun x => hB _)
theorem inl {c Φ Ψ : Frm G Gf ι δ} (s : ℂ) (hcc : Continuous c) (hcΦ : Continuous Φ) (hcΨ : Continuous Ψ) (hc : Form w (latticeImage g) L c)
    (hΦ : Form w (latticeImage g) L Φ) (hΨ : Form w (latticeImage g) L Ψ) (sΦ : HasCompactSupportModLattice (latticeImage g) Φ) (sΨ : HasCompactSupportModLattice (latticeImage g) Ψ) :
    formInnerProduct g c (s • Φ + Ψ) = conj s * formInnerProduct g c Φ + formInnerProduct g c Ψ := by
  have e : ∀ x, ∑ P, c (g.e x) P * conj ((s • Φ + Ψ) (g.e x) P) =
      conj s * (∑ P, c (g.e x) P * conj (Φ (g.e x) P)) + ∑ P, c (g.e x) P * conj (Ψ (g.e x) P) := fun x => by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun P _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul]
    ring
  simp only [formInnerProduct, e]
  rw [integral_add ((integrable_sum_mul_conj hcc hcΦ hc hΦ sΦ).const_mul _) (integrable_sum_mul_conj hcc hcΨ hc hΨ sΨ), integral_const_mul]
variable (g)
theorem sum_pt {e c : Frm G Gf ι δ} (hL : LF (latticeImage g) e) (hc : ∀ γ ∈ latticeImage g, ∀ x, c (γ * x) = c x) (x : g.H) :
    ∑' γ : g.Γ, ∑ P, c (g.e (γ⁻¹ • x)) P * conj (e (g.e (γ⁻¹ • x)) P) =
      ∑ P, c (g.e x) P * conj (av (latticeImage g) e (g.e x) P) := by
  let E : g.Γ ≃ latticeImage g := (g.Γ.equivMapOfInjective g.e.toMulEquiv.toMonoidHom g.e.injective).toEquiv
  have hE : ∀ γ : g.Γ, g.e (γ⁻¹ • x) = ((E γ : latticeImage g) : G × Gf)⁻¹ * g.e x := by
    intro γ
    have e1 : ((E γ : latticeImage g) : G × Gf) = g.e γ := rfl
    have e2 : γ⁻¹ • x = (γ : g.H)⁻¹ * x := rfl
    rw [e1, e2, map_mul, map_inv]
  let F : latticeImage g → ℂ := fun d => ∑ P, c (g.e x) P * conj (e ((d : G × Gf)⁻¹ * g.e x) P)
  have h1 : ∀ γ : g.Γ, ∑ P, c (g.e (γ⁻¹ • x)) P * conj (e (g.e (γ⁻¹ • x)) P) = F (E γ) := by
    intro γ
    simp only [F, hE, hc _ ((latticeImage g).inv_mem (E γ).2)]
  simp only [h1]
  rw [E.tsum_eq F, tsum_eq_sum (s := (fin_at hL (g.e x)).toFinset) fun d hd => ?_, av_eq_finset_sum (mem_at hL (g.e x))]
  · simp only [F, Finset.sum_apply, map_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
  · have : e ((d : G × Gf)⁻¹ * g.e x) = 0 := by
      by_contra h0
      exact hd (mem_at hL _ d h0)
    simp [F, this]
variable (L)
theorem unfolding_integral_eq_measure_mul_pair (hn : ∀ u, ‖(L.χ u : ℂ)‖ = 1) (hK : IsCompact (L.K : Set Gf)) {c : LocallySymmetricDeRham.Frm G Gf ι} (hc : Continuous c)
    (hl : ∀ (u : L.K) (x : G × Gf), c (x.1, x.2 * u) = (L.χ u : ℂ) • c x)
    (y : Gf) {φ : G → Finset ι → ℂ} (hφ : HasCompactSupport φ) (he : Continuous (ext L y φ)) :
    ∫ x in g.D, ∑' γ : g.Γ, (fun z => ∑ P, c z P * conj (ext L y φ z P)) (g.e (γ⁻¹ • x)) ∂g.μ =
      (g.μf.real (L.K : Set Gf) : ℂ) * pair g.μG (fun x => c (x, y)) φ := by
  haveI := g.hf
  let h : G × Gf → ℂ := fun z => ∑ P, c z P * conj (ext L y φ z P)
  have hcont : Continuous h := continuous_finset_sum _ fun P _ =>
    ((continuous_apply P).comp hc).mul (Complex.continuous_conj.comp ((continuous_apply P).comp he))
  have hsupp : HasCompactSupport h := HasCompactSupport.intro (supp_cpt L hK hφ y) fun z hz => by
    have : ext L y φ z = 0 := by
      by_contra h0
      exact hz (ext_supp L y φ z h0)
    simp [h, this]
  let s : Set Gf := (fun y' => y⁻¹ * y') ⁻¹' (L.K : Set Gf)
  have hms : MeasurableSet s := (hK.isClosed.preimage (continuous_const.mul continuous_id)).measurableSet
  have inner : ∀ y', ∫ x, h (x, y') ∂g.μG = s.indicator (fun _ => pair g.μG (fun x => c (x, y)) φ) y' := by
    intro y'
    by_cases hy : y' ∈ s
    · rw [Set.indicator_of_mem hy]
      exact integral_congr_ae (.of_forall fun x => slice_pos L hn hl y y' x φ hy)
    · rw [Set.indicator_of_notMem hy]
      simp only [h, slice_neg L y y' _ φ hy, integral_zero]
  rw [unfold_int g h hcont hsupp, int_prod g h hcont hsupp]
  simp only [inner]
  rw [integral_indicator_const _ hms]
  have e3 : g.μf.real s = g.μf.real (L.K : Set Gf) := by
    simp only [Measure.real, s, measure_preimage_mul]
  rw [e3, Complex.real_smul]
theorem unfolding_eq (h : FlatFrameForCoefficients (Gf := Gf) w) (hn : ∀ u, ‖(L.χ u : ℂ)‖ = 1) (hK : IsCompact (L.K : Set Gf)) {c : Frm G Gf ι δ}
    (hi : ∀ γ ∈ latticeImage g, ∀ x, c (γ * x) = c x) (a : δ) (hc : Continuous (flt w c a))
    (hl : ∀ (u : L.K) (x : G × Gf), flt w c a (x.1, x.2 * u) = (L.χ u : ℂ) • flt w c a x)
    (y : Gf) {φ : G → Finset ι → ℂ} (hφ : HasCompactSupport φ) (he : Continuous (ext L y φ))
    (hL : LF (latticeImage g) (testElement w a (ext L y φ))) :
    formInnerProduct g c (av (latticeImage g) (testElement w a (ext L y φ))) =
      (g.μf.real (L.K : Set Gf) : ℂ) * pair g.μG (fun x => flt w c a (x, y)) φ := by
  have hsum : ∀ z, ∑ p, c z p * conj (testElement w a (ext L y φ) z p) = ∑ P, flt w c a z P * conj (ext L y φ z P) := fun z => by
    rw [(h.1 c).2.2.2.2 (testElement w a (ext L y φ)) z]
    simp only [fltD_tst_eq_ite]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  have pt : (fun x => ∑ P, c (g.e x) P * conj (av (latticeImage g) (testElement w a (ext L y φ)) (g.e x) P)) =
      fun x => ∑' γ : g.Γ, (fun z => ∑ P, flt w c a z P * conj (ext L y φ z P)) (g.e (γ⁻¹ • x)) := funext fun x => by
    rw [← sum_pt g hL hi x]
    simp only [hsum]
  unfold formInnerProduct
  rw [pt]
  exact unfolding_integral_eq_measure_mul_pair g L hn hK hc hl y hφ he
end TestFormUnfolding
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology ComplexConjugate Kronecker
open MeasureTheory Filter LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ latticeImage OpenLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace TestFormAveraging
open LocallyFiniteAverageCodifferential TestFormUnfolding LocallySymmetricDeRham.ConjugateExtensionCodifferential LocallySymmetricDeRham.UnfoldingIntegral LocallySymmetricDeRham.FormPairingChainMap LocallySymmetricDeRham.CompactSupportCodifferential
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ}
  (w : S.CoefficientSystem δ) (g : Glob G Gf) (L : ArithmeticGroupCohomology.Level ℂ Gf)
theorem tst_map_smul (a : δ) (s : ℂ) (F : LocallySymmetricDeRham.Frm G Gf ι) : testElement w a (s • F) = s • testElement w a F := by
  funext x p
  simp only [testElement, Pi.smul_apply, smul_eq_mul]
  ring
theorem av_sum_smul {Γ : Subgroup (G × Gf)} {T : δ → Frm G Gf ι δ} (hL : ∀ e, LF Γ (T e)) (s : δ → ℂ) :
    av Γ (fun z => ∑ e, s e • T e z) = ∑ e, s e • av Γ (T e) := by
  classical
  funext z
  let B : Finset Γ := Finset.univ.biUnion fun e => (fin_at (hL e) z).toFinset
  have hB : ∀ e, ∀ γ : Γ, T e ((γ : G × Gf)⁻¹ * z) ≠ 0 → γ ∈ B := fun e γ h =>
    Finset.mem_biUnion.2 ⟨e, Finset.mem_univ _, mem_at (hL e) z γ h⟩
  have hS : ∀ γ : Γ, (fun z => ∑ e, s e • T e z) ((γ : G × Gf)⁻¹ * z) ≠ 0 → γ ∈ B := by
    intro γ h
    by_contra hn
    apply h
    refine Finset.sum_eq_zero fun e _ => ?_
    have : T e ((γ : G × Gf)⁻¹ * z) = 0 := by
      by_contra h0
      exact hn (hB e γ h0)
    simp [this]
  rw [av_eq_finset_sum hS, Finset.sum_apply]
  simp only [Pi.smul_apply, fun e => av_eq_finset_sum (e := T e) (hB e), Finset.smul_sum]
  rw [Finset.sum_comm]
def AveragedTestForm (a : δ) (y : Gf) (φ : G → Finset ι → ℂ) : Frm G Gf ι δ := av (latticeImage g) (testElement w a (ext L y φ))
variable {L}
theorem mem_tsupport_prod_of_tst_ne_zero (a : δ) (y : Gf) (φ : G → Finset ι → ℂ) (z : G × Gf) (hz : testElement w a (ext L y φ) z ≠ 0) :
    z ∈ tsupport φ ×ˢ ((fun u => y * u) '' (L.K : Set Gf)) :=
  ext_supp L y φ z fun h0 => hz (funext fun p => by simp [testElement, h0])
theorem lfA (hK : IsCompact (L.K : Set Gf)) {φ : G → Finset ι → ℂ} (hφ : HasCompactSupport φ) (a : δ) (y : Gf) :
    LF (latticeImage g) (testElement w a (ext L y φ)) :=
  locallyFinite_of_compact_support (LocallySymmetricDeRham.CentrelessPartitionOfUnity.disc g) (supp_cpt L hK hφ y) (mem_tsupport_prod_of_tst_ne_zero w a y φ)
variable {w}
theorem form_Av (h : FlatFrameForCoefficients (Gf := Gf) w) (hK : IsCompact (L.K : Set Gf)) {k : ℕ} {φ : G → Finset ι → ℂ} (hφ : φ ∈ TestFormsOfDegree S k) (a : δ) (y : Gf) :
    Form w (latticeImage g) L (AveragedTestForm w g L a y φ) :=
  form_av (lfA w g hK hφ.2.2.1 a y) (form_tst h (ext_form L y hφ) a)
variable (w)
theorem degree_Av (hK : IsCompact (L.K : Set Gf)) {k : ℕ} {φ : G → Finset ι → ℂ} (hφ : φ ∈ TestFormsOfDegree S k) (a : δ) (y : Gf) :
    HasFormDegree k (AveragedTestForm w g L a y φ) :=
  av_phiModuleDegree (lfA w g hK hφ.2.2.1 a y) (degree_tst w a (ext_phiModuleDegree L y hφ))
theorem hasCompactSupportModLattice_averagedTestForm (hK : IsCompact (L.K : Set Gf)) {φ : G → Finset ι → ℂ} (hφ : HasCompactSupport φ) (a : δ) (y : Gf) :
    HasCompactSupportModLattice (latticeImage g) (AveragedTestForm w g L a y φ) :=
  hasCompactSupportModLattice_av (supp_cpt L hK hφ y) (mem_tsupport_prod_of_tst_ne_zero w a y φ)
theorem Av_conj_linear (hK : IsCompact (L.K : Set Gf)) {φ ψ : G → Finset ι → ℂ} (hφ : HasCompactSupport φ) (hψ : HasCompactSupport ψ)
    (a : δ) (y : Gf) (s : ℂ) : AveragedTestForm w g L a y (s • φ + ψ) = conj s • AveragedTestForm w g L a y φ + AveragedTestForm w g L a y ψ := by
  unfold AveragedTestForm
  rw [ext_lin, tst_smul_add, av_smul_add₂ (lfA w g hK hφ a y) (lfA w g hK hψ a y)]
variable {w}
theorem dCod_Av (h : FlatFrameForCoefficients (Gf := Gf) w) (hK : IsCompact (L.K : Set Gf)) {k : ℕ} {φ : G → Finset ι → ℂ} (hφ : φ ∈ TestFormsOfDegree S (k + 1)) (a : δ) (y : Gf) :
    dCod w (AveragedTestForm w g L a y φ) = AveragedTestForm w g L a y (groupCodifferential S φ) := by
  unfold AveragedTestForm
  rw [dCod_av (lfA w g hK hφ.2.2.1 a y) (form_tst h (ext_form L y hφ) a).2, dCod_tst h (ext_form L y hφ) a, ext_dCod L hφ.1 y]
variable (w)
theorem averagedTestForm_mul_right (hn : ∀ u, ‖(L.χ u : ℂ)‖ = 1) (hK : IsCompact (L.K : Set Gf)) {φ : G → Finset ι → ℂ} (hφ : HasCompactSupport φ)
    (a : δ) (y : Gf) (u : L.K) : AveragedTestForm w g L a (y * u) φ = conj (L.χ u : ℂ) • AveragedTestForm w g L a y φ := by
  unfold AveragedTestForm
  rw [ext_right L hn y u, tst_map_smul, groupAverage_smul (lfA w g hK hφ a y)]
theorem averagedTestForm_eq_sum_translate (hK : IsCompact (L.K : Set Gf)) {k : ℕ} {ψ : G → Finset ι → ℂ} (hψ : ψ ∈ TestFormsOfDegree S k) (γ : latticeImage g) (a : δ) (y : Gf) :
    AveragedTestForm w g L a y ψ = ∑ e, conj (w.W (γ : G × Gf).1 a e) • AveragedTestForm w g L e ((γ : G × Gf).2⁻¹ * y) (leftTranslate₂ (γ : G × Gf).1 ψ) := by
  unfold AveragedTestForm
  have e1 : (fun z => testElement w a (ext L y ψ) ((γ : G × Gf) * z)) =
      fun z => ∑ e, conj (w.W (γ : G × Gf).1 a e) • testElement w e (ext L ((γ : G × Gf).2⁻¹ * y) (leftTranslate₂ (γ : G × Gf).1 ψ)) z := by
    funext z
    have e2 : ext L ((γ : G × Gf).2⁻¹ * y) (leftTranslate₂ (γ : G × Gf).1 ψ) = fun z => ext L y ψ ((γ : G × Gf) * z) :=
      funext (ext_transl L (γ : G × Gf) y ψ)
    rw [tst_translate_eq_sum, e2]
  rw [← av_comp_mul_left γ, e1, av_sum_smul fun e => lfA w g hK (leftTranslate_mem_Ck S _ hψ).2.2.1 e _]
end TestFormAveraging
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology ComplexConjugate Kronecker
open MeasureTheory Filter LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ latticeImage OpenLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace InvariantTwistedFunctional
open LocallyFiniteAverageCodifferential TestFormUnfolding TwistedComplexByRepresentation LocallySymmetricDeRham.FormComplexRepresentation LocallySymmetricDeRham.FormTranslation LocallySymmetricDeRham.CompactSupportCodifferential LocallySymmetricDeRham.DualFormComplex
variable {j : ℕ} {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ}
  (w : S.CoefficientSystem δ) {L : ArithmeticGroupCohomology.Level ℂ Gf} {Γ : Subgroup (G × Gf)}
abbrev CoefficientMatrixRep (Γ : Subgroup (G × Gf)) : Γ →* Matrix δ δ ℂ := w.W.comp ((MonoidHom.fst G Gf).comp Γ.subtype)
theorem formSpace_sum {k : ℕ} (s : δ → ℂ) (m : δ → sp S L (ι := ι) k) (x : G × Gf) (P : Finset ι) :
    (∑ b, s b • m b : sp S L (ι := ι) k).1 x P = ∑ b, s b * (m b).1 x P := by
  let ev : sp S L (ι := ι) k →ₗ[ℂ] ℂ := { toFun := fun m => m.1 x P, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact (map_sum ev _ _).trans (Finset.sum_congr rfl fun b _ => map_smul ev _ _)
theorem sp'_sum {k : ℕ} (s : δ → ℂ) (m : δ → sp' S L (ι := ι) k) (y : Gf) (ψ : TestFormsOfDegree S (ι := ι) k) :
    (∑ b, s b • m b : sp' S L (ι := ι) k).1 y ψ = ∑ b, s b * (m b).1 y ψ := by
  let ev : sp' S L (ι := ι) k →ₗ[ℂ] ℂ := { toFun := fun m => m.1 y ψ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact (map_sum ev _ _).trans (Finset.sum_congr rfl fun b _ => map_smul ev _ _)
theorem tw_flt {k : ℕ} (γ : Γ) (v : δ → sp S L (ι := ι) k) (c : Frm G Gf ι δ) (hv : ∀ a, (v a).1 = flt w c a) (a : δ) :
    (twR (Rep.of (rho S L Γ (ι := ι) k)) (CoefficientMatrixRep w Γ) γ v a : sp S L (ι := ι) k).1 = flt w (fun z => c ((γ : G × Gf)⁻¹ * z)) a := by
  funext x P
  have e0 : (twR (Rep.of (rho S L Γ (ι := ι) k)) (CoefficientMatrixRep w Γ) γ v a : sp S L (ι := ι) k) =
      ∑ b, w.W (γ : G × Gf).1 a b • (rho S L Γ k γ (v b) : sp S L (ι := ι) k) := rfl
  rw [e0, formSpace_sum]
  have hW : w.W (γ : G × Gf).1 * w.W (((γ : G × Gf)⁻¹ * x).1) = w.W x.1 := by
    rw [← map_mul]; simp
  have h2 : ∀ e, ∑ b, w.W (γ : G × Gf).1 a b * w.W (((γ : G × Gf)⁻¹ * x).1) b e = w.W x.1 a e := fun e => by rw [← hW]; rfl
  have e1 : ∀ b, (rho S L Γ k γ (v b) : sp S L (ι := ι) k).1 x P =
      ∑ e, w.W (((γ : G × Gf)⁻¹ * x).1) b e * c ((γ : G × Gf)⁻¹ * x) (P, e) := fun b => by
    rw [rho_apply, hv]; rfl
  simp only [e1, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [← mul_assoc]
  rw [← Finset.sum_mul, h2]
theorem form_bot {c : Frm G Gf ι δ} (h : Form w Γ L c) : Form w ⊥ L c :=
  ⟨⟨h.1.eqK, fun γ hγ x => by rw [Subgroup.mem_bot.1 hγ, one_mul], h.1.lev⟩, h.2⟩
theorem form_of_bot {c : Frm G Gf ι δ} (h : Form w ⊥ L c) (hi : ∀ γ ∈ Γ, ∀ x, c (γ * x) = c x) : Form w Γ L c :=
  ⟨⟨h.1.eqK, hi, h.1.lev⟩, h.2⟩
theorem form_zero (Γ : Subgroup (G × Gf)) (L : ArithmeticGroupCohomology.Level ℂ Gf) : Form w Γ L (0 : Frm G Gf ι δ) :=
  ⟨⟨fun k _ x => by simp, fun γ _ x => rfl, fun u x => by simp⟩, fun y => smooth_const_lieGroup _⟩
theorem dExt_zero : dExt w (0 : Frm G Gf ι δ) = 0 := by funext x; simp [dExt, rightDerivative]
theorem dCod_zero : dCod w (0 : Frm G Gf ι δ) = 0 := by funext x; simp [dCod, rightDerivative]
theorem flt_zero (a : δ) : flt w (0 : Frm G Gf ι δ) a = 0 := by funext x P; simp [flt]
theorem phiModuleDegree_flt {c : Frm G Gf ι δ} {k : ℕ} (h : HasFormDegree k c) (a : δ) : LocallySymmetricDeRham.HasDegree₂ k (flt w c a) := fun x P hP =>
  Finset.sum_eq_zero fun b _ => by rw [h x (P, b) hP, mul_zero]
theorem hasCompactSupportModLattice_smul_add {c c' : Frm G Gf ι δ} (s : ℂ) (h : HasCompactSupportModLattice Γ c) (h' : HasCompactSupportModLattice Γ c') : HasCompactSupportModLattice Γ (s • c + c') := by
  obtain ⟨Q, hQ, hc⟩ := h
  obtain ⟨Q', hQ', hc'⟩ := h'
  refine ⟨Q ∪ Q', hQ.union hQ', fun x hx => ?_⟩
  by_cases h0 : c x = 0
  · have : c' x ≠ 0 := by intro h1; apply hx; simp [h0, h1]
    obtain ⟨γ, hγ, q, hq, e⟩ := hc' x this; exact ⟨γ, hγ, q, Or.inr hq, e⟩
  · obtain ⟨γ, hγ, q, hq, e⟩ := hc x h0; exact ⟨γ, hγ, q, Or.inl hq, e⟩
theorem hasCompactSupportModLattice_zero : HasCompactSupportModLattice Γ (0 : Frm G Gf ι δ) := ⟨∅, isCompact_empty, fun x hx => absurd rfl hx⟩
def CompactInvariantForms (hlin : ∀ (c c' : Frm G Gf ι δ) (s : ℂ), Form w Γ L c → Form w Γ L c' → Form w Γ L (s • c + c')) (k : ℕ) :
    Submodule ℂ (Frm G Gf ι δ) where
  carrier := {Φ | Form w Γ L Φ ∧ HasFormDegree k Φ ∧ HasCompactSupportModLattice Γ Φ}
  add_mem' := fun {a b} ha hb => by
    have := hlin a b 1 ha.1 hb.1
    simp only [one_smul] at this
    exact ⟨this, fun x P hP => by simp [ha.2.1 x P hP, hb.2.1 x P hP], by simpa using hasCompactSupportModLattice_smul_add 1 ha.2.2 hb.2.2⟩
  zero_mem' := ⟨form_zero w Γ L, fun x P _ => rfl, hasCompactSupportModLattice_zero⟩
  smul_mem' := fun s a ha => by
    have := hlin a 0 s ha.1 (form_zero w Γ L)
    simp only [add_zero] at this
    exact ⟨this, fun x P hP => by simp [ha.2.1 x P hP], by simpa using hasCompactSupportModLattice_smul_add s ha.2.2 (hasCompactSupportModLattice_zero : HasCompactSupportModLattice Γ (0 : Frm G Gf ι δ))⟩
def uPrime (B : Gf → TestFormsOfDegree S (ι := ι) j → Frm G Gf ι δ) (C : ℝ) (H : Frm G Gf ι δ →ₗ[ℂ] ℂ)
    (h2 : ∀ y φ ψ (s : ℂ), B y (s • φ + ψ) = conj s • B y φ + B y ψ)
    (h5 : ∀ (u : L.K) y φ, B (y * u) φ = conj (L.χ u : ℂ) • B y φ) : sp' S L (ι := ι) j :=
  ⟨fun y => { toFun := fun ψ => conj (H (B y ψ)) * (C : ℂ)⁻¹
              map_add' := fun φ ψ => by
                have := h2 y φ ψ 1; simp only [one_smul, map_one] at this
                simp [this, add_mul]
              map_smul' := fun s φ => by
                have := h2 y φ 0 s; simp only [add_zero] at this
                have h0 : B y 0 = 0 := by
                  have := h2 y 0 0 1; simp only [one_smul, add_zero, map_one] at this
                  exact left_eq_add.mp this
                simp [this, h0, mul_assoc] },
   fun u y => by
    ext φ
    simp [h5, mul_assoc]⟩
theorem uPrime_inv (C : ℝ) (H : Frm G Gf ι δ →ₗ[ℂ] ℂ) (B : δ → Gf → TestFormsOfDegree S (ι := ι) j → Frm G Gf ι δ)
    (h2 : ∀ a y φ ψ (s : ℂ), B a y (s • φ + ψ) = conj s • B a y φ + B a y ψ)
    (h5 : ∀ a (u : L.K) y φ, B a (y * u) φ = conj (L.χ u : ℂ) • B a y φ) (γ : Γ)
    (hs : ∀ a y (ψ : TestFormsOfDegree S (ι := ι) j), B a y ψ = ∑ e, conj (w.W (γ : G × Gf).1 a e) •
      B e ((γ : G × Gf).2⁻¹ * y) ⟨leftTranslate₂ (γ : G × Gf).1 ψ.1, leftTranslate_mem_Ck S _ ψ.2⟩) :
    twR (Rep.of (rho' S L Γ (ι := ι) j)) (CoefficientMatrixRep w Γ) γ (fun a => uPrime (B a) C H (h2 a) (h5 a)) =
      fun a => uPrime (B a) C H (h2 a) (h5 a) := by
  funext a
  apply Subtype.ext; funext y; ext ψ
  have e0 : (twR (Rep.of (rho' S L Γ (ι := ι) j)) (CoefficientMatrixRep w Γ) γ (fun a => uPrime (B a) C H (h2 a) (h5 a)) a : sp' S L (ι := ι) j) =
      ∑ b, w.W (γ : G × Gf).1 a b • (rho' S L Γ j γ (uPrime (B b) C H (h2 b) (h5 b)) : sp' S L (ι := ι) j) := rfl
  rw [e0, sp'_sum]
  change _ = conj (H (B a y ψ)) * (C : ℂ)⁻¹
  rw [hs a y ψ, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_smul, smul_eq_mul, map_mul, Complex.conj_conj, mul_assoc]
  rfl
end InvariantTwistedFunctional
end AutomorphicCohomology
end
end
section
open scoped Matrix Topology ComplexConjugate Kronecker
open MeasureTheory Filter LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ latticeImage OpenLev IsStarShapedChart)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace TwistedDualityCore
open LocallyFiniteAverageCodifferential TestFormUnfolding TestFormAveraging InvariantTwistedFunctional TwistedComplexByRepresentation LocallySymmetricDeRham.FormComplexRepresentation LocallySymmetricDeRham.FormTranslation LocallySymmetricDeRham.CompactSupportCodifferential LocallySymmetricDeRham.DualFormComplex LocallySymmetricDeRham.FormPairingChainMap LocallySymmetricDeRham.ConjugateExtensionCodifferential LocallySymmetricDeRham.UnfoldingIntegral
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ}
  {w : S.CoefficientSystem δ}
def vF (hW : FlatFrameForCoefficients (Gf := Gf) w) {L : ArithmeticGroupCohomology.Level ℂ Gf} {c : Frm G Gf ι δ} {k : ℕ} (hc : Form w ⊥ L c) (hk : HasFormDegree k c) :
    δ → sp S L (ι := ι) k := fun a => ⟨flt w c a, (form_flt hW c).1 hc a, phiModuleDegree_flt w hk a⟩
theorem core (hW : FlatFrameForCoefficients (Gf := Gf) w) (hC : Calc) (hl : HasCompactOpenSubgroupBasis Gf) (hS : IsStarShapedChart S) (g : Glob G Gf) (L : ArithmeticGroupCohomology.Level ℂ Gf) (hO : OpenLev L)
    (hK : IsCompact (L.K : Set Gf)) (c : Frm G Gf ι δ) (k : ℕ) (hc : Form w (latticeImage g) L c) (hk : HasFormDegree k c) (hd : dExt w c = 0)
    (horth : ∀ c', Form w (latticeImage g) L c' → HasFormDegree k c' → HasCompactSupportModLattice (latticeImage g) c' → dCod w c' = 0 → formInnerProduct g c c' = 0) :
    IsExactForm w (latticeImage g) L c := by
  haveI : IsTwoSidedHaarMeasure g.μG := g.hG
  have hVC := LocallySymmetricDeRham.calc_holds
  have hP := LocallySymmetricDeRham.poincareLemmaSymmetricSpace_holds
  have h := LocallySymmetricDeRham.DualityExactnessStatements.dh hVC S hl L
  have h' : TestFormCodifferentialProperties (ι := ι) S := LocallySymmetricDeRham.cHs_holds hVC G A ι κ Gf S hl
  have hI := LocallySymmetricDeRham.integrationByPartsTestForms_holds hVC G A ι κ Gf S hl L g.μG
  have hD := LocallySymmetricDeRham.deg0_holds hVC hP G A ι κ Gf S hl hS L g.μG h h'
  obtain ⟨f, hf⟩ := LocallySymmetricDeRham.CentrelessPartitionOfUnity.exists_smoothPartitionOfUnityMod S g L LocallySymmetricDeRham.BasicFormResolution.invariantPartitionOfUnity_holds hl hO hK
  have hcal := hC G A ι κ Gf δ S w hl (latticeImage g) L
  have hcc : ∀ b, Form w (latticeImage g) L b → Continuous b := fun b hb => hcal.2.2.1 hO b ⟨hb.1, fun y => (hb.2 y).cont⟩
  have hc0 : Form w ⊥ L c := form_bot w hc
  have hfl : ∀ a, LocallySymmetricDeRham.Form S ⊥ L (flt w c a) := (form_flt hW c).1 hc0
  have hdc : ∀ a, LocallySymmetricDeRham.dExt S (flt w c a) = 0 := fun a => by
    have := ((hW.1 c).2.2.1 hc.2 a).1
    rw [hd, flt_zero] at this
    exact this.symm
  have hC0 : ((g.μf.real (L.K : Set Gf) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast real_ne g L hO hK
  have hflc : ∀ a, Continuous (flt w c a) := fun a =>
    (hVC G A ι κ Gf S hl ⊥ L).2.2.1 hO _ ⟨(hfl a).1, fun y => ((hfl a).2 y).cont⟩
  have hun : ∀ j a y (φ : TestFormsOfDegree S (ι := ι) j), formInnerProduct g c (AveragedTestForm w g L a y φ.1) =
      (g.μf.real (L.K : Set Gf) : ℂ) * pair g.μG (fun x => flt w c a (x, y)) φ.1 := fun j a y φ => by
    have he := ext_form L y φ.2
    exact unfolding_eq g L hW hO.1 hK hc.1.inv a (hflc a) (hfl a).1.lev y φ.2.2.2.1
      ((hVC G A ι κ Gf S hl ⊥ L).2.2.1 hO _ ⟨he.1, fun y => (he.2 y).cont⟩) (lfA w g hK φ.2.2.2.1 a y)
  cases k with
  | zero =>
    have hz : ∀ a, vF hW hc0 hk a = 0 := fun a => hD.1 (vF hW hc0 hk a) (Subtype.ext (hdc a)) (by
      apply Subtype.ext; funext y; ext φ
      change pair g.μG (fun x => flt w c a (x, y)) φ.1 = 0
      have e := hun 0 a y φ
      have fo := form_Av g hW hK φ.2 a y
      have dg := degree_Av w g hK φ.2 a y
      have o := horth _ fo dg (hasCompactSupportModLattice_averagedTestForm w g hK φ.2.2.2.1 a y) (((hcal.2.1 _ fo).2.2.2.2.2.1 0 dg).2.2 rfl)
      rw [o] at e
      exact (mul_eq_zero.1 e.symm).resolve_left hC0)
    have h0 : c = 0 := (hW.2 (flt w c)).1.unique rfl (funext fun a => by
      rw [flt_zero]; exact (congrArg Subtype.val (hz a)).symm)
    exact ⟨0, form_zero w _ L, by rw [h0, InvariantTwistedFunctional.dExt_zero w]⟩
  | succ j =>
    have hlin : ∀ (a b : Frm G Gf ι δ) (s : ℂ), Form w (latticeImage g) L a → Form w (latticeImage g) L b → Form w (latticeImage g) L (s • a + b) :=
      fun a b s ha hb => (hcal.1 a b s ha hb).1
    let W := CompactInvariantForms w hlin (j + 1)
    let Aop : W →ₗ[ℂ] Frm G Gf ι δ :=
      { toFun := fun u => dCod w u.1
        map_add' := fun a b => by simpa using (hcal.1 a.1 b.1 1 a.2.1 b.2.1).2.2
        map_smul' := fun s a => by
          simpa [dCod_zero] using (hcal.1 a.1 0 s a.2.1 (form_zero w _ L)).2.2 }
    let Fop : W →ₗ[ℂ] ℂ :=
      { toFun := fun u => conj (formInnerProduct g c u.1)
        map_add' := fun a b => by
          have := inl (g := g) (c := c) (Φ := a.1) (Ψ := b.1) 1 (hcc c hc) (hcc _ a.2.1) (hcc _ b.2.1) hc a.2.1 b.2.1 a.2.2.2 b.2.2.2
          simp only [one_smul, map_one, one_mul] at this
          simp [this]
        map_smul' := fun s a => by
          have := inl (g := g) (c := c) (Φ := a.1) (Ψ := 0) s (hcc c hc) (hcc _ a.2.1) continuous_const hc a.2.1 (form_zero w _ L) a.2.2.2 hasCompactSupportModLattice_zero
          have e0 : formInnerProduct g c (0 : Frm G Gf ι δ) = 0 := by simp [formInnerProduct]
          simp only [add_zero, e0] at this
          simp [this] }
    obtain ⟨Hf, hH⟩ := LocallySymmetricDeRham.FunctionalFactorsThroughMap.factor Aop Fop (fun u hu => by
      have := horth u.1 u.2.1 u.2.2.1 u.2.2.2 hu
      simp [Fop, this])
    let B : δ → Gf → TestFormsOfDegree S (ι := ι) j → Frm G Gf ι δ := fun a y ψ => AveragedTestForm w g L a y ψ.1
    have hB2 : ∀ a y φ ψ (s : ℂ), B a y (s • φ + ψ) = conj s • B a y φ + B a y ψ := fun a y φ ψ s =>
      Av_conj_linear w g hK φ.2.2.2.1 ψ.2.2.2.1 a y s
    have hB5 : ∀ a (u : L.K) y φ, B a (y * u) φ = conj (L.χ u : ℂ) • B a y φ := fun a u y φ =>
      averagedTestForm_mul_right w g hO.1 hK φ.2.2.2.1 a y u
    let u' : δ → sp' S L (ι := ι) j := fun a => uPrime (B a) (g.μf.real (L.K : Set Gf)) Hf (hB2 a) (hB5 a)
    have hdu : ∀ a, dualDifferential h' j (u' a) = fmap g.μG (j + 1) (vF hW hc0 hk a) := fun a => by
      apply Subtype.ext; funext y; ext φ
      change conj (Hf (AveragedTestForm w g L a y (groupCodifferential S φ.1))) * ((g.μf.real (L.K : Set Gf) : ℝ) : ℂ)⁻¹ = pair g.μG (fun x => flt w c a (x, y)) φ.1
      rw [← dCod_Av g hW hK φ.2 a y]
      have e4 := hH ⟨AveragedTestForm w g L a y φ.1, form_Av g hW hK φ.2 a y, degree_Av w g hK φ.2 a y, hasCompactSupportModLattice_averagedTestForm w g hK φ.2.2.2.1 a y⟩
      change Hf (dCod w (AveragedTestForm w g L a y φ.1)) = conj (formInnerProduct g c (AveragedTestForm w g L a y φ.1)) at e4
      rw [e4, Complex.conj_conj, hun (j + 1) a y φ]
      field_simp
    have hv : ∀ γ : latticeImage g, twR (Rep.of (rho S L (latticeImage g) (ι := ι) (j + 1))) (CoefficientMatrixRep w (latticeImage g)) γ (vF hW hc0 hk) = vF hW hc0 hk := fun γ => by
      funext a
      apply Subtype.ext
      rw [tw_flt w γ (vF hW hc0 hk) c (fun _ => rfl) a]
      have e : (fun z => c ((γ : G × Gf)⁻¹ * z)) = c := funext fun z => hc.1.inv _ ((latticeImage g).inv_mem γ.2) z
      rw [e]; rfl
    obtain ⟨u, hu1, hu2⟩ := cmp_tw LocallySymmetricDeRham.cmp_holds (cx (latticeImage g) h) (cx' (L := L) (latticeImage g) h') (fm g.μG (latticeImage g) h h') (CoefficientMatrixRep w (latticeImage g))
      (fun k v => formFunctional_chain g.μG (latticeImage g) h h' hI k v)
      (fun k => ⟨TwistedModuleAcyclicity.acyclic_twist_rho LocallySymmetricDeRham.retractAcyclic_holds hf k _, TwistedModuleAcyclicity.acyclic_twist_rho_prime LocallySymmetricDeRham.retractAcyclic_holds hf k _⟩)
      (fun k v hv => by
        obtain ⟨β, hβ1, hβ2, hβ3⟩ := LocallySymmetricDeRham.exR_holds hVC hP G A ι κ Gf S hl hS L v.1 k v.2.1 v.2.2 (congrArg Subtype.val hv)
        exact ⟨⟨β, hβ1, hβ2⟩, Subtype.ext hβ3⟩)
      (fun k F hF => LocallySymmetricDeRham.exR'_holds hVC hP G A ι κ Gf S hl hS L h' k F hF)
      hD.1 hD.2 j (vF hW hc0 hk) u' hv (fun a => Subtype.ext (hdc a))
      (fun γ => uPrime_inv w _ Hf B hB2 hB5 γ fun a y ψ => averagedTestForm_eq_sum_translate w g hK ψ.2 γ a y) hdu
    obtain ⟨β, hβ, -⟩ := (hW.2 fun a => (u a : sp S L (ι := ι) j).1).1
    have hβf : Form w ⊥ L β := (form_flt hW β).2 fun a => by
      rw [hβ]; exact (u a : sp S L (ι := ι) j).2.1
    have invβ : ∀ γ : latticeImage g, (fun z => β ((γ : G × Gf)⁻¹ * z)) = β := fun γ =>
      (hW.2 (flt w β)).1.unique (funext fun a => by
        refine (tw_flt w γ u β (fun a => (congrFun hβ a).symm) a).symm.trans ?_
        rw [hβ]
        exact congrArg Subtype.val (congrFun (hu1 γ) a)) rfl
    refine ⟨β, form_of_bot w hβf fun γ hγ x => ?_, (hW.2 (flt w c)).1.unique (funext fun a => ?_) rfl⟩
    · have := congrFun (invβ ⟨γ⁻¹, (latticeImage g).inv_mem hγ⟩) x
      simpa using this
    · rw [((hW.1 β).2.2.1 hβf.2 a).1, congrFun hβ a]
      exact congrArg Subtype.val (hu2 a)
end TwistedDualityCore
theorem dual_holds : ClosedOrthogonalIsExact := by
  intro hFl hC G A ι κ Gf δ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S w hl hS g L hO hK c k hc hk hd horth
  have hF := hFl G A ι κ Gf δ S w hl
  exact TwistedDualityCore.core (w := w) ⟨hF.2.1, hF.2.2.1⟩ hC hl hS g L hO hK c k hc hk hd horth
end AutomorphicCohomology
end
end
