import Gln.Reciprocity.RegularWeight.RepresentationTheory.HighestWeight.PolynomialDecomposition
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Eigensystems.DoubleCosetPushforward
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Eigensystems.FunctionComparison
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.DoubleCosetCount
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL dbl IsLev)
open WeightedShifting (cong)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace LocalEigenvalueFinalAssembly
open MvPolynomial SphericalLevelStatements
theorem flat_complex (K : Type) [Field K] [Algebra K ℂ] : Module.Flat K ℂ := inferInstance
theorem finalJ_main : LocalEigenvalueStatements.FinalJ := by
  intro hW hE hA hD hO hF hI hC F _ _ p _ ι n P wt S J y hn hw hS hov hJ hy
  have hp : p.Prime := Fact.out
  obtain ⟨l, rfl, ⟨E₀, W₀, hE₀, hW₀⟩, c₀, hc₀⟩ := hW F p ι n wt hn fun τ => (hw τ).1
  have good : ∀ w, (P.loc w).Good := fun w => (LocalHarmonicAnalysis.locAll.1 F n P w).1.1
  have ex : ∀ w, ∃ (m : ℕ) (v : (P.loc w).Y), v ≠ 0 ∧ ∀ z ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w n m, (P.loc w).π z v = v :=
    fun w => UnitaryTraceFormula.LocalRepresentationTraces.fixes_ex UnitaryTraceFormula.os0 (good w)
  choose m₃ v hv0 hv1 using ex
  obtain ⟨m₁, hm₁, hsym⟩ : ∃ m₁ : Pl F → ℕ, (∀ w, m₃ w ≤ m₁ w) ∧ ∀ w, m₁ (cP w) = m₁ w :=
    ⟨fun w => max (m₃ w) (m₃ (cP w)), fun w => le_max_left _ _, fun w => by
      show max (m₃ (cP w)) (m₃ (cP (cP w))) = max (m₃ w) (m₃ (cP w))
      rw [show cP (cP w) = w from AutomorphyLiftingStatement.cPl_cPl w]
      exact max_comm _ _⟩
  let y' : ∀ w, (P.loc w).Y := fun w => if w ∈ S then v w else y w
  have y0 : ∀ w, y' w ≠ 0 := fun w => by
    by_cases h : w ∈ S
    · simp only [y', if_pos h]; exact hv0 w
    · simp only [y', if_neg h]; exact (hy w h).1
  have yS : ∀ m : Pl F → ℕ, (∀ w, m₁ w ≤ m w) → ∀ w ∈ S, ∀ z ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w n (m w), (P.loc w).π z (y' w) = y' w :=
    fun m hm w h z hz => by
      simp only [y', if_pos h]
      exact hv1 w z (CongruenceLevelFixedVectors.congruenceSubgroup_antitone₂ w n ((hm₁ w).trans (hm w)) hz)
  have yJ : ∀ w ∉ S, ∀ z ∈ J w, (P.loc w).π z (y' w) = y' w := fun w h z hz => by
    simp only [y', if_neg h]; exact (hy w h).2 z hz
  have yo : ∀ w ∉ S, y' w = y w := fun w h => by simp only [y', if_neg h]
  have d1 : 1 ≤ Module.finrank ℚ F := Module.finrank_pos
  have vec : ∀ (k : ℕ) (m : Pl F → ℕ), (∀ w ∉ UnitaryTraceFormula.ovP F p, m w = m₁ w) → (∀ w ∈ UnitaryTraceFormula.ovP F p, k * Module.finrank ℚ F ≤ m w) →
      c₀ + 2 + S.sup m₁ ≤ k → (∀ w, m₁ w ≤ m w) ∧ ∀ w ∈ UnitaryTraceFormula.ovP F p, 2 * Module.finrank ℚ F ≤ m w := fun k m h1 h2 hk =>
    ⟨fun w => by
      by_cases h : w ∈ UnitaryTraceFormula.ovP F p
      · have a1 : m₁ w ≤ S.sup m₁ := Finset.le_sup (hov h)
        have a2 := h2 w h
        have a3 := Nat.mul_le_mul_left k d1
        omega
      · exact (h1 w h).ge, fun w h => le_trans (Nat.mul_le_mul_right _ (by omega)) (h2 w h)⟩
  let md : Pl F → ℕ := fun w => if w ∈ UnitaryTraceFormula.ovP F p then (c₀ + 2 + S.sup m₁) * Module.finrank ℚ F else m₁ w
  have md1 : ∀ w ∉ UnitaryTraceFormula.ovP F p, md w = m₁ w := fun w h => if_neg h
  have md2 : ∀ w ∈ UnitaryTraceFormula.ovP F p, (c₀ + 2 + S.sup m₁) * Module.finrank ℚ F ≤ md w := fun w h => (if_pos h).ge
  refine ⟨n ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP F), c₀ + 2 + S.sup m₁, m₁, le_rfl, hsym,
    fun T X _ _ a s pl z θ hx => ⟨fun k m h1 h2 I hK Q hQ => ?_, ?_⟩⟩
  · have cond : ∀ x, pl x ∉ S ∧ a.op (s x) - MonoidAlgebra.mapDomain (localToAdelicGL (pl x))
        (MonoidAlgebra.mapRingHom _ (Int.castRingHom (Ol p)) (z x)) ∈ (LocalEigenvalueStatements.levelTopAtPlaces (Ol p) n S J).ideal ∧
        (P.loc (pl x)).π.asAlgebraHom (MonoidAlgebra.mapRingHom _ (Int.castRingHom ℂ) (z x)) (y' (pl x)) =
          ι (θ x) • y' (pl x) := fun x => by
      obtain ⟨a1, a2, a3⟩ := hx x
      exact ⟨a1, a2, by rw [yo _ a1]; exact a3⟩
    let _ : Algebra (Ol p) ℂ := (toC ι).toAlgebra
    by_cases hk : c₀ + 2 + S.sup m₁ ≤ k
    · obtain ⟨W, w1, w2⟩ := hc₀ k S m hov h2 (by omega)
      obtain ⟨v1, v2⟩ := vec k m h1 h2 hk
      obtain ⟨j, hj, f1, f2⟩ := hE F p n P l S J m y' (Ol p) T a W hp hn hw hJ hov v2 y0 (yS m v1) yJ
        (ComplexBaseChangeFlat.flat_C ι) (hC.1 _) w1
      obtain ⟨o, ho⟩ := HeckeEvaluationDescent.alg_o hO s θ ((p : Ol p) ^ (k - c₀)) (Q ^ (n ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP F) + 1)) f1
        (fun Q' h => HeckeEvaluationDescent.ev_zero ι θ Q' (f2 X s pl z (fun x => ι (θ x)) cond Q' h)) fun x => by
          rw [map_pow]
          exact hD hI (Ol p) T _ _ l.δ _ a _ (p : Ol p) W (k - c₀) k _ (aeval s Q) (Nat.cast_ne_zero.2 hp.ne_zero)
            (Nat.sub_le _ _) w2 (fun j hj => hK j hj _ hQ) j hj x
      refine ⟨(p : Ol p) ^ (2 + S.sup m₁) * o, ?_⟩
      rw [← map_pow, ho, show k - c₀ = k - (c₀ + 2 + S.sup m₁) + (2 + S.sup m₁) by omega, pow_add]
      push_cast
      ring
    · obtain ⟨W, w1, -⟩ := hc₀ _ S md hov md2 (by omega)
      obtain ⟨v1, v2⟩ := vec _ md md1 md2 le_rfl
      obtain ⟨j, -, f1, f2⟩ := hE F p n P l S J md y' (Ol p) T a W hp hn hw hJ hov v2 y0 (yS md v1) yJ
        (ComplexBaseChangeFlat.flat_C ι) (hC.1 _) w1
      obtain ⟨o, ho⟩ := HeckeEvaluationDescent.alg_o hO s θ 1 (Q ^ (n ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP F) + 1)) f1
        (fun Q' h => HeckeEvaluationDescent.ev_zero ι θ Q' (f2 X s pl z (fun x => ι (θ x)) cond Q' h))
        fun x => ⟨_, by rw [map_one, one_smul]⟩
      refine ⟨o, ?_⟩
      rw [← map_pow, ho, show k - (c₀ + 2 + S.sup m₁) = 0 by omega]
      simp
  · obtain ⟨v1, v2⟩ := vec _ md md1 md2 le_rfl
    obtain ⟨b, hb⟩ := HeckeEvaluationDescent.desc hA E₀ (Ol p) T X (prodGL fun w => if w ∈ S then ⊤ else J w) a s pl z
      fun x => (hx x).2.1
    let _ : Algebra E₀ ℂ := (ι.toRingHom.comp (algebraMap E₀ (Ql p))).toAlgebra
    obtain ⟨j, -, f1, f2⟩ := hE F p n P l S J md y' E₀ (MvPolynomial X E₀) b (W₀.comp (cong n S md).subtype) hp hn hw hJ
      hov v2 y0 (yS md v1) yJ (flat_complex _) (hC.2 _) fun γ i j => hW₀ γ.1 i j
    have f3 := f2 X MvPolynomial.X pl z (fun x => ι (θ x)) fun x => by
      obtain ⟨a1, -, a3⟩ := hx x
      exact ⟨a1, hb x, by rw [yo _ a1]; exact a3⟩
    obtain ⟨E', e1, e2⟩ := hF p E₀ _ _ (aeval θ) hE₀ f1 fun Q h =>
      HeckeEvaluationDescent.ev_zero ι θ Q (f3 Q fun x => by rw [aeval_X_left_apply]; exact h x)
    refine ⟨E', e1, fun x => ?_⟩
    have := e2 (MvPolynomial.X x)
    rwa [aeval_X] at this
end LocalEigenvalueFinalAssembly
theorem finalJ_holds : LocalEigenvalueStatements.FinalJ := LocalEigenvalueFinalAssembly.finalJ_main
end AutomorphicCohomology
