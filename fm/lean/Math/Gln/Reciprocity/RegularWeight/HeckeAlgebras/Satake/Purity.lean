import Gln.Functoriality.SmallRank.Statements.AutomorphicRepresentations.CuspForms
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.Basic
import Gln.Functoriality.SmallRank.AutomorphicForms.IsobaricTwists.Ramanujan
import Gln.Functoriality.SmallRank.TraceFormula.TwistedSpectralSide.CuspidalData
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.ArchimedeanFactor
import Gln.Reciprocity.RegularWeight.Statements.LocalGlobalCompatibility.HeckeRingsGaloisPoints
import Gln.Functoriality.SmallRank.TraceFormula.TwistedSpectralSide.DeterminantTwists
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
section
open NumberField
open scoped Classical
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.RankZeroSatake
variable {F : CharactersWithLocalConditions.Fld} [NumberField F]

theorem gl_zero_eq (w : Pl F) (g h : AutomorphicComparison.GLv (Fin 0) w) : g = h :=
  Units.ext (Matrix.ext fun i _ => i.elim0)

theorem hecke_zero (hl : AutomorphicRepresentationsGL.T.LocalComponentsAdmissible) (P : AutomorphicRepresentationsGL.Cusp F (Fin 0)) (w : Pl F) (hs : (P.loc w).Sph) :
    ∃ α, AutomorphicRepresentationsGL.HeckeM (P.loc w) α := by
  have gd := (hl F 0 P w).1.1
  have he : IsEmpty (Fin (AutomorphicRepresentationsGL.borel 0).r) := ⟨fun i => Nat.not_lt_zero _ i.2⟩
  obtain ⟨y, y0, -⟩ := hs
  refine ⟨Fin.elim0, ⟨y, y0, fun k _ => by rw [gl_zero_eq w k 1, map_one]; rfl⟩, 0, ⟨_, le_rfl, ?_, ?_⟩, fun a => a.elim0⟩
  · intro h f _
    have : SymplecticTransfer.rt h f = f := funext fun x => by simp only [SymplecticTransfer.rt, gl_zero_eq w (x * h) x]
    rwa [this]
  · let φ₀ : AutomorphicComparison.GLv (Fin 0) w → PiTensorProduct ℂ fun i => (AutomorphicRepresentationsGL.triv (AutomorphicComparison.GLv ((AutomorphicRepresentationsGL.borel 0).B i) w)).Y :=
      fun _ => PiTensorProduct.tprod ℂ (fun i => isEmptyElim i)
    let T : (AutomorphicComparison.GLv (Fin 0) w → PiTensorProduct ℂ fun i => (AutomorphicRepresentationsGL.triv (AutomorphicComparison.GLv ((AutomorphicRepresentationsGL.borel 0).B i) w)).Y) →ₗ[ℂ]
        (P.loc w).Y := (LinearMap.toSpanSingleton ℂ _ y).comp ((PiTensorProduct.isEmptyEquiv _).toLinearMap.comp
      (LinearMap.proj 1))
    refine ⟨T, ?_, fun g f _ => ?_⟩
    · have m : φ₀ ∈ AutomorphicComparison.ParabolicInducedSpace (AutomorphicRepresentationsGL.borel 0) (fun _ => AutomorphicRepresentationsGL.triv _) 0 := by
        refine Submodule.subset_span ⟨?_, fun l p g _ => ?_⟩
        · show IsOpen {h | SymplecticTransfer.rt h φ₀ = φ₀}
          rw [Set.eq_univ_of_forall (s := {h | SymplecticTransfer.rt h φ₀ = φ₀}) fun h => rfl]
          exact isOpen_univ
        · simp only [φ₀, Finset.univ_eq_empty, Finset.prod_empty, one_smul, PiTensorProduct.map_tprod]
          exact congrArg _ (funext fun i => isEmptyElim i)
      have ym : y ∈ (AutomorphicComparison.ParabolicInducedSpace (AutomorphicRepresentationsGL.borel 0) (fun _ => AutomorphicRepresentationsGL.triv _) 0).map T :=
        Submodule.mem_map.2 ⟨φ₀, m, by simp [T, φ₀]⟩
      rcases gd.2.2 ((AutomorphicComparison.ParabolicInducedSpace (AutomorphicRepresentationsGL.borel 0) (fun _ => AutomorphicRepresentationsGL.triv _) 0).map T) (fun h ξ hξ => by rw [gl_zero_eq w h 1, map_one]; exact hξ) with b | b
      · rw [b] at ym; exact absurd ((Submodule.mem_bot ℂ).1 ym) y0
      · exact b
    · have : SymplecticTransfer.rt g f = f := funext fun x => by simp only [SymplecticTransfer.rt, gl_zero_eq w (x * g) x]
      rw [this, gl_zero_eq w g 1, map_one]
      rfl

theorem sat_zero (hl : AutomorphicRepresentationsGL.T.LocalComponentsAdmissible) (P : AutomorphicRepresentationsGL.Cusp F (Fin 0)) (w : Pl F) (hs : (P.loc w).Sph) :
    AutomorphicTensorProduct.sat (P.loc w) = 0 := by
  obtain ⟨α, h⟩ := hecke_zero hl P w hs
  obtain ⟨α', -, e⟩ := Classical.epsilon_spec (p := fun t => ∃ α, AutomorphicRepresentationsGL.HeckeM (P.loc w) α ∧ t = AutomorphicRepresentationsGL.ms α) ⟨_, α, h, rfl⟩
  unfold AutomorphicTensorProduct.sat
  rw [e]
  simp [AutomorphicRepresentationsGL.ms]

end AutomorphicCohomology.RankZeroSatake
end
end
section
open NumberField
open scoped Classical
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.SatakePurityTwist
variable {F : CharactersWithLocalConditions.Fld} [NumberField F] [IsCMField F]

theorem cong_tw (ti : TwistedTraceFormula.S.TwInf) {n : ℕ} (hn : 0 < n) (P : AutomorphicRepresentationsGL.Cusp F (Fin n))
    (wt : (F →+* ℂ) → Fin n → ℤ) (hw : P.Wt wt) (x : ℝ) (φ : F →+* ℂ) :
    CyclicBaseChange.Cong 1 (CyclicBaseChange.exI φ (AutomorphicTensorProduct.cf (P.twAbs (x : ℂ)) hn)) := by
  intro a ha b hb
  have e : CyclicBaseChange.exI φ (AutomorphicTensorProduct.cf (P.twAbs (x : ℂ)) hn) = ((P.twAbs (x : ℂ)).inf φ).map (·.re) := rfl
  rw [e, ti F n P (x : ℂ) φ hn, (hw φ).2, Multiset.map_map, Multiset.map_map] at ha hb
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 ha
  obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hb
  refine ⟨wt φ j - wt φ i + (i : ℤ) - (j : ℤ), ?_⟩
  simp only [Function.comp, AutomorphicRepresentationsGL.rhoB, Complex.add_re, Complex.neg_re, Complex.intCast_re, Complex.sub_re,
    Complex.div_re, Complex.natCast_re, Complex.one_re, Complex.ofReal_re]
  push_cast
  ring_nf

theorem pos (I : AutomorphicTensorProduct.In) (pinf : CyclicBaseChange.TemperedOfCongruentAtInfinity) (dx : CyclicBaseChange.ExponentDictionary) (ti : TwistedTraceFormula.S.TwInf) (ts : TwistedTraceFormula.S.TwSat) {n : ℕ} (hn : 0 < n)
    (P : AutomorphicRepresentationsGL.Cusp F (Fin n)) (wt : (F →+* ℂ) → Fin n → ℤ) (hw : P.Wt wt) :
    ∃ s : ℝ, ∀ w, (P.loc w).Sph → ∀ z ∈ AutomorphicTensorProduct.sat (P.loc w), ‖z‖ = (SymplecticTransfer.qv w : ℝ) ^ s := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨x, hx⟩ := P.exists_unitary
  obtain ⟨pl⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have md := (UnitaryTraceFormula.TwistInfinitesimalCharacter.mod_one I pinf dx (AutomorphicTensorProduct.cf (P.twAbs (x : ℂ)) hn) hx
    ⟨pl.embedding, cong_tw ti hn P wt hw x pl.embedding⟩).1
  refine ⟨x, fun w hs z hz => ?_⟩
  have hs' : ((P.twAbs (x : ℂ)).loc w).Sph := AutomorphicTensorProduct.Sl.sph_abs (x : ℂ) hs
  have m : z * (SymplecticTransfer.qv w : ℂ) ^ (-(x : ℂ)) ∈ AutomorphicTensorProduct.sat ((P.twAbs (x : ℂ)).loc w) := by
    rw [ts F n P (x : ℂ) w hn hs]; exact Multiset.mem_map_of_mem _ hz
  have h1 := md w hs' _ m
  have q0 : (0 : ℝ) < SymplecticTransfer.qv w := by linarith [BaseChangeAndInduction.UnitarityOfLifts.one_lt_residueCard₁₁ w]
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos q0] at h1
  simp only [Complex.neg_re, Complex.ofReal_re] at h1
  rw [Real.rpow_neg q0.le] at h1
  have qx : 0 < SymplecticTransfer.qv w ^ x := Real.rpow_pos_of_pos q0 x
  field_simp at h1
  exact h1

end AutomorphicCohomology.SatakePurityTwist
end
end
section
noncomputable section
namespace AutomorphicCohomology
theorem pureSat_holds : WeightedShifting.PureSat := by
  intro F _ _ n P wt hw
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, fun w hs z hz => by rw [RankZeroSatake.sat_zero LocalCoefficients.locF_holds P w hs] at hz; exact absurd hz (Multiset.notMem_zero z)⟩
  · exact SatakePurityTwist.pos CyclicBaseChange.Top.inn CyclicBaseChange.Top.pInf CyclicBaseChange.Top.exponentDictionary_holds TwistedTraceFormula.S.twInf TwistedTraceFormula.S.twSat hn P wt hw
end AutomorphicCohomology
end
end
