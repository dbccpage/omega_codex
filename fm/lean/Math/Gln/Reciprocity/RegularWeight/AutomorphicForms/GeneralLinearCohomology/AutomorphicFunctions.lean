import Gln.Reciprocity.RegularWeight.AutomorphicForms.QuasiSplitUnitary.ParabolicSubgroups
import Gln.Functoriality.SmallRank.TraceFormula.GeneralisedEigenfunctions.PointwiseOperators
import Gln.Functoriality.SmallRank.TraceFormula.TwistedSpectralSide.NormalHeckeOperators
import Gln.Functoriality.SmallRank.HeckeAlgebras.SphericalOperators.Commutation
import Gln.Functoriality.SmallRank.LieTheory.PerelomovPopov.GelfandWords
import Gln.Functoriality.SmallRank.LieTheory.PerelomovPopov.EmptyWord
import Gln.Functoriality.SmallRank.LieTheory.PerelomovPopov.LeviCentre
section
open scoped NumberField Matrix Topology Classical Kronecker Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (Level LocalisationVanishes GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL IsLev)
open LocallySymmetricDeRham (ParabolicData Cusps latticeImage OpenLev IsIsotypicVector pullLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] TwistedTraceFormula.complexPlaceLinearOrder
namespace AutomorphicCohomology.FormFunctionStatements
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} [LG (GiN E n)] [LG (GfN E n)] {l : GeneralLinearWeight E (n + 1)}
abbrev FormEntryFunction (u : GeneralLinearDatum l) (ψ : Frm (GiN E n) (GfN E n) (ιN E n) l.δN) (p : Finset (ιN E n) × l.δN) : AutomorphicRepresentationsGL.GA E (Fin (n + 1)) → ℂ :=
  fun x => ψ (u.d.g.e x) p
end AutomorphicCohomology.FormFunctionStatements
namespace AutomorphicCohomology
open FormFunctionStatements
def PullbackLevelOpen : Prop := ForAllGeneralLinearData fun E _ _ n _ _ l u => ∀ (L : Level ℂ (GLa E (n + 1))) S, IsProductLevelGL L S → OpenLev (pulledBackGeneralLinearLevel L)
def SquareIntegrableModerateGrowth : Prop := ForAllGeneralLinearData fun E _ _ n _ _ l u => ∀ (L : Level ℂ (GLa E (n + 1))) S ψ Φ, IsProductLevelGL L S → OpenLev (pulledBackGeneralLinearLevel L) →
  Form u.w u.Γ (pulledBackGeneralLinearLevel L) ψ → SqI u.d.g ψ → EulerPoincareKernel (SymmetricSpaceGL E n) u.d.g.μG Φ → formSmoothing u.w u.d.g.μG Φ ψ = ψ →
  ∀ p, UnitaryConverseTheorem.HasLocallyUniformModerateGrowth (K := E) (n := n + 1) (FormEntryFunction u ψ p) ∧ TwistedTraceFormula.S.HUm (FormEntryFunction u ψ p)
def ZKt : Prop := ForAllGeneralLinearData fun E _ _ n _ _ l u => ∃ dg : ℕ, ∀ (L : Level ℂ (GfN E n)) ψ, IsEquivariantForm u.w u.Γ L ψ →
  ∀ p, TwistedTraceFormula.S.KTd dg (FormEntryFunction u ψ p) ∧ AutomorphicRepresentationsGL.IsRightTranslationFinite (TwistedTraceFormula.S.ArchimedeanMaximalCompactSet E (n + 1)) (FormEntryFunction u ψ p)
def ZHk : Prop := ForAllGeneralLinearData fun E _ _ n _ _ l u => ∀ (L : Level ℂ (GLa E (n + 1))) S ψ (v : Pl E) (k : ℕ) (c : ℂ), IsProductLevelGL L S →
  v ∉ S → k ∈ Finset.Icc 1 (n + 1) → IsEquivariantForm u.w u.Γ (pulledBackGeneralLinearLevel L) ψ → heckeActionForm (tN v k) ψ = c • ψ →
  ∀ p (a : AutomorphicRepresentationsGL.GA E (Fin (n + 1))), TwistedTraceFormula.S.hR v k (fun y => FormEntryFunction u ψ p (a.1, y)) a.2 = c * FormEntryFunction u ψ p a
def ZSm : Prop := ForAllGeneralLinearData fun E _ _ n _ _ l u => ∀ (L : Level ℂ (GfN E n)) ψ, Form u.w u.Γ L ψ →
  ∀ p (w : AutomorphicRepresentationsGL.CP E) (a : AutomorphicRepresentationsGL.GA E (Fin (n + 1))), AutomorphicRepresentationsGL.SmoothG fun g : GL (Fin (n + 1)) ℂ => FormEntryFunction u ψ p (a * AutomorphicRepresentationsGL.jC w g)
def IsobaricSumFromEigendata : Prop := TwistedTraceFormula.S.EigToDat' → TwistedTraceFormula.S.DataComp' → ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (l : GeneralLinearWeight E (n + 1))
  (J : ∀ v : Pl E, Subgroup (GLv (Fin (n + 1)) v)) (S : Finset (Pl E)) (F : AutomorphicRepresentationsGL.GA E (Fin (n + 1)) → ℂ) (c : Pl E → ℕ → ℂ) (dg : ℕ),
  TwistedTraceFormula.S.Lvl J → (∀ v ∉ S, J v = SymplecticTransfer.IntegralGLSubgroup v (Fin (n + 1))) → TwistedTraceFormula.S.Hyp J F → TwistedTraceFormula.S.HUm F → TwistedTraceFormula.S.KTd dg F →
  (∀ τ, TwistedTraceFormula.S.HasGelfandEigenvalues F τ (Finset.univ.val.map fun j => -((l.a τ j : ℂ) + AutomorphicRepresentationsGL.rhoB (n + 1) j) + l.ex / 2)) →
  (∀ v ∉ S, ∀ k ∈ Finset.Icc 1 (n + 1), ∀ a : AutomorphicRepresentationsGL.GA E (Fin (n + 1)), TwistedTraceFormula.S.hR v k (fun x => F (a.1, x)) a.2 = c v k * F a) →
  IsIsobaricEigensystem (n + 1) 2 S fun v k => c v k * (SymplecticTransfer.qv v : ℂ) ^ ((k : ℂ) * l.ex / 2)
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Topology Classical Kronecker Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (Level LocalisationVanishes GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL IsLev)
open LocallySymmetricDeRham (OpenLev pullLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] TwistedTraceFormula.complexPlaceLinearOrder
namespace AutomorphicCohomology.LevelIntersection
open TwistedTraceFormula.S
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} [LG (GiN E n)] [LG (GfN E n)]
theorem mem_prod {J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)} {y : GfN E n} : eN E n y ∈ prodGL J ↔ y ∈ CompactIdempotent.K1 J := by
  rw [CompactIdempotent.mem_K1, prodGL, Subgroup.mem_iInf]
  rfl
theorem lvlMin {J J' : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)} {S : Finset (Pl E)} (h : IsLev J) (h' : IsLev J')
    (e : ∀ w ∉ S, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) (e' : ∀ w ∉ S, J' w = SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) :
    TwistedTraceFormula.IsLevel fun w => J w ⊓ J' w := by
  refine ⟨fun w => ⟨(h.1 w).1.inter (h'.1 w).1, inf_le_left.trans (h.1 w).2⟩, S.finite_toSet.subset fun w hw => ?_⟩
  by_contra q
  exact hw (by simp only [e w q, e' w q, inf_idem])
theorem zLev {L : Level ℂ (GLa E (n + 1))} {S : Finset (Pl E)} (hL : IsProductLevelGL L S) : OpenLev (pulledBackGeneralLinearLevel (E := E) (n := n) L) := by
  obtain ⟨J1, l1, e1, m1⟩ := hL.prod
  obtain ⟨J2, l2, m2, c2⟩ := hL.ker
  have lv := lvlMin l1 l2 m1 m2
  have l1' : TwistedTraceFormula.IsLevel J1 := l1
  set K' : Subgroup (GfN E n) := CompactIdempotent.K1 (fun w => J1 w ⊓ J2 w) with hK'
  have memK : ∀ y, y ∈ (pulledBackGeneralLinearLevel (E := E) (n := n) L).K ↔ y ∈ CompactIdempotent.K1 J1 := fun y => by
    show eN E n y ∈ L.K ↔ _
    rw [e1, mem_prod]
  have le1 : K' ≤ (pulledBackGeneralLinearLevel (E := E) (n := n) L).K := fun y hy => (memK y).2 (CompactIdempotent.mem_K1 _ |>.2 fun w => ((CompactIdempotent.mem_K1 _).1 hy w).1)
  have triv : ∀ (y : GfN E n) (hy : y ∈ K'), (pulledBackGeneralLinearLevel (E := E) (n := n) L).χ ⟨y, le1 hy⟩ = 1 := fun y hy =>
    c2 ⟨eN E n y, (memK y).2 (CompactIdempotent.mem_K1 _ |>.2 fun w => ((CompactIdempotent.mem_K1 _).1 hy w).1)⟩ (mem_prod.2 (CompactIdempotent.mem_K1 _ |>.2 fun w => ((CompactIdempotent.mem_K1 _).1 hy w).2))
  refine ⟨fun u => ?_, K', CompactIdempotent.K1_open _ lv, CompactIdempotent.K1_compact _ lv, le1, triv⟩
  have cK : CompactSpace (pulledBackGeneralLinearLevel (E := E) (n := n) L).K := by
    refine isCompact_iff_compactSpace.1 ?_
    have : ((pulledBackGeneralLinearLevel (E := E) (n := n) L).K : Set (GfN E n)) = (CompactIdempotent.K1 J1 : Set (GfN E n)) := Set.ext memK
    rw [this]
    exact CompactIdempotent.K1_compact _ l1'
  have hop : IsOpen ((K'.subgroupOf (pulledBackGeneralLinearLevel (E := E) (n := n) L).K : Subgroup _) : Set (pulledBackGeneralLinearLevel (E := E) (n := n) L).K) :=
    (CompactIdempotent.K1_open _ lv).preimage continuous_subtype_val
  have fin := Subgroup.quotient_finite_of_isOpen _ hop
  obtain ⟨m, m0, -, hm⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (Subgroup.index_ne_zero_of_finite (H := K'.subgroupOf (pulledBackGeneralLinearLevel (E := E) (n := n) L).K)) u
  have t := triv _ (Subgroup.mem_subgroupOf.1 hm)
  have t2 : ((pulledBackGeneralLinearLevel (E := E) (n := n) L).χ u) ^ m = 1 := by rw [← map_pow]; exact t
  have t3 : (((pulledBackGeneralLinearLevel (E := E) (n := n) L).χ u : ℂˣ) : ℂ) ^ m = 1 := by
    rw [← Units.val_pow_eq_pow_val, t2, Units.val_one]
  exact Complex.norm_eq_one_of_pow_eq_one t3 m0.ne'
end AutomorphicCohomology.LevelIntersection
end
end
section
open scoped NumberField Matrix Topology Classical Kronecker Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (Level GLa localToAdelicGL localComponentGL)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] TwistedTraceFormula.complexPlaceLinearOrder
namespace AutomorphicCohomology
namespace OrbitInclusion
open FormFunctionStatements
theorem orb {H : Type} [Group H] (U : Subgroup H) (g : H) : MulAction.orbit U (g : H ⧸ U) = UnitaryTraceComparison.dc U g := by
  ext c
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u.1, u.2, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨⟨u, hu⟩, rfl⟩
theorem inc_eq {E : CharactersWithLocalConditions.Fld} [NumberField E] {N : ℕ} (w : Pl E) (g : GLv (Fin N) w) : UnitaryTraceFormula.inc w g = localToAdelicGL w g := by
  refine Units.ext (Matrix.ext fun a b => AutomorphicRepresentationsGL.ext_ev fun u => ?_)
  have key : SimpleTraceFormula.cp u (UnitaryTraceFormula.inc w g) = localComponentGL u (localToAdelicGL w g) := by
    by_cases h : u = w
    · subst h
      rw [(TwistedTraceFormula.HeckeCommutation.inc_spec u g).1]
      exact Units.ext (Matrix.ext fun _ _ => (AutomorphicRepresentationsGL.ev_update_self _ _ _).symm)
    · rw [(TwistedTraceFormula.HeckeCommutation.inc_spec w g).2 u h]
      exact (Units.ext (Matrix.ext fun a b => (AutomorphicRepresentationsGL.ev_update_ne h _ _).trans (by
        simp [Matrix.one_apply, apply_ite (AutomorphicRepresentationsGL.ev u)]))).symm
  exact congrArg (fun x : GL (Fin N) (Fv E u) => x.val a b) key
end OrbitInclusion
open FormFunctionStatements OrbitInclusion in
theorem zHk_holds : ZHk := by
  intro E _ _ n _ _ l u L S ψ v k c _ _ _ _ hk p a
  have hf := TwistedTraceFormula.HeckeCommutation.finite_doubleCoset_integralGL (N := n + 1) v (UnitaryTraceFormula.tk v (n + 1) k)
  have h := congrFun (congrFun hk (u.d.g.e a)) p
  have e : ∀ s : GLv (Fin (n + 1)) v ⧸ SymplecticTransfer.IntegralGLSubgroup v (Fin (n + 1)),
      u.d.g.e ((a.1, a.2 * UnitaryTraceFormula.inc v s.out) : AutomorphicRepresentationsGL.GA E (Fin (n + 1))) =
        ((u.d.g.e a).1, (u.d.g.e a).2 * (e0 E (n + 1)).symm (localToAdelicGL v s.out)) := fun s => by
    have e1 : ((a.1, a.2 * UnitaryTraceFormula.inc v s.out) : AutomorphicRepresentationsGL.GA E (Fin (n + 1))) = a * (1, UnitaryTraceFormula.inc v s.out) :=
      Prod.ext (mul_one _).symm rfl
    have e2 : u.d.g.e ((1, UnitaryTraceFormula.inc v s.out) : AutomorphicRepresentationsGL.GA E (Fin (n + 1))) = (1, (e0 E (n + 1)).symm (localToAdelicGL v s.out)) :=
      Prod.ext (by simp [UnitaryTraceFormula.adelicEquiv_fst]) (by simp [UnitaryTraceFormula.adelicEquiv_snd, inc_eq])
    rw [e1, map_mul, e2]
    exact Prod.ext (mul_one _) rfl
  have T : heckeActionForm (tN v k) ψ (u.d.g.e a) p =
      ∑ s ∈ hf.toFinset, ψ ((u.d.g.e a).1, (u.d.g.e a).2 * (e0 E (n + 1)).symm (localToAdelicGL v s.out)) p := by
    unfold heckeActionForm tN ArithmeticGroupCohomology.dbl
    rw [orb, finsum_mem_eq_finite_toFinset_sum _ hf, map_sum, LinearMap.sum_apply, Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [ArithmeticGroupCohomology.transl_single, one_smul]
    rfl
  rw [TwistedTraceFormula.S.hR, finsum_mem_eq_finite_toFinset_sum _ hf]
  show ∑ s ∈ hf.toFinset, ψ (u.d.g.e ((a.1, a.2 * UnitaryTraceFormula.inc v s.out) : AutomorphicRepresentationsGL.GA E (Fin (n + 1)))) p = c * ψ (u.d.g.e a) p
  simp only [e]
  rw [← T, h]
  rfl
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Topology Classical Kronecker Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (ParabolicData Cusps latticeImage OpenLev IsIsotypicVector pullLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
attribute [local instance] TwistedTraceFormula.complexPlaceLinearOrder
namespace WignerLemma
theorem lam_eq {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {N : ℕ} (l : GeneralLinearWeight E N) (τ : E →+* ℂ) :
    (Finset.univ.val.map fun a => ShiftedWeightParameter.xz l τ a - ((N : ℂ) - 1) / 2) =
      Finset.univ.val.map fun j => -((l.a τ j : ℂ) + AutomorphicRepresentationsGL.rhoB N j) + l.ex / 2 := by
  congr 1; funext j; simp only [ShiftedWeightParameter.xz]; ring
theorem shiftedParameter_eq {N : ℕ} (lam : Fin N → ℂ) :
    TwistedTraceFormula.S.PerelomovPopovSeries.PerelomovPopovSequence₂ (Finset.univ.val.map fun j => lam j + ((N : ℂ) - 1) / 2) = UnitaryWhittaker.pp lam :=
  TwistedTraceFormula.S.generatingIdentity_unique (TwistedTraceFormula.S.PerelomovPopovSeries.generatingIdentity_generatingSeries _) (TwistedTraceFormula.S.PerelomovPopovSequence.generatingFunction_perelomovPopov lam)
theorem gelfandInvariantEigenvalues_of (h : GelfandInvariantAction) : GelfandInvariantEigenvalues := by
  intro hE hC hS E _ _ n _ _ l u L ψ hL hF hd hc hsq hΦ p τ hcx k
  rw [h hE hC hS E n l u L ψ hL hF hd hc hsq hΦ p τ hcx k]
  exact congrArg (fun γ : ℕ → ℂ => γ k • fun x => ψ (u.d.g.e x) p)
    (shiftedParameter_eq (fun j => -((l.a τ j : ℂ) + AutomorphicRepresentationsGL.rhoB (n + 1) j) + (l.ex : ℂ) / 2)).symm
theorem harmonicEntriesSmooth_of (h : ZSm) : HarmonicEntriesSmooth := by
  intro hE hC hS E _ _ n _ _ l u L ψ hL hF hd hc hsq hΦ p w a
  exact h E n l u L ψ hF p w a
theorem wignerLemmaHarmonicForms_of (h1 : HarmonicEntriesSmooth) (h2 : GelfandInvariantEigenvalues) : WignerLemmaHarmonicForms := by
  intro hE hC hS E _ _ n _ _ l u L ψ hL hF hd hc hsq hΦ p τ
  have hcx : (InfinitePlace.mk τ).IsComplex := IsTotallyComplex.isComplex _
  have ae := TwistedTraceFormula.S.PerelomovPopovSeries.archEigen_of_gelfandTrace TwistedTraceFormula.S.opsRC TwistedTraceFormula.S.gtrPoly TwistedTraceFormula.S.prinNe (fun x => ψ (u.d.g.e x) p) τ hcx
    (AutomorphicRepresentationsGL.jC ⟨_, hcx⟩) _ (by split_ifs <;> simp) (h1 hE hC hS E n l u L ψ hL hF hd hc hsq hΦ p ⟨_, hcx⟩)
    (fun k => rfl) (ShiftedWeightParameter.xz l τ) (h2 hE hC hS E n l u L ψ hL hF hd hc hsq hΦ p τ hcx)
  rwa [lam_eq] at ae
theorem wignerLemmaHarmonicForms_of' (h1 : ZSm) (h2 : GelfandInvariantAction) : WignerLemmaHarmonicForms := wignerLemmaHarmonicForms_of (harmonicEntriesSmooth_of h1) (gelfandInvariantEigenvalues_of h2)
theorem wignerLemmaHarmonicForms_of'' (h1 : ZSm) (h2 : KugaCasimirEigenfunction) (h3 : GelfandActionOfCasimir) : WignerLemmaHarmonicForms := wignerLemmaHarmonicForms_of' h1 (h3 h2)
end WignerLemma
end AutomorphicCohomology
end
end
section
end
section
open scoped NumberField Matrix Topology Classical Kronecker Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open LocallySymmetricDeRham (ParabolicData Cusps latticeImage OpenLev IsIsotypicVector pullLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] TwistedTraceFormula.complexPlaceLinearOrder
namespace AutomorphicCohomology
namespace SmoothRightDerivative
theorem smG {N : ℕ} {f : GL (Fin N) ℂ → ℂ}
    (h : ∀ x, ∃ F : Matrix (Fin N) (Fin N) ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) F ∧ ∀ᶠ y in 𝓝 x, f y = F y.val) : AutomorphicRepresentationsGL.SmoothG f := by
  let Gx : (Fin N → Fin N → ℂ) → GL (Fin N) ℂ := fun x => if h : (Matrix.of x).det ≠ 0 then .mkOfDetNeZero _ h else 1
  have Ge : ∀ g : GL (Fin N) ℂ, Gx (fun a b => g.val a b) = g := fun g => (dif_pos (AutomorphicRepresentationsGL.Loc.ent_mem g)).trans (Units.ext rfl)
  let T : (Fin N → Fin N → ℂ) →L[ℝ] Matrix (Fin N) (Fin N) ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun F => Matrix.of F, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  refine ⟨fun x => f (Gx x), fun x hx => ContDiffAt.contDiffWithinAt ?_, fun g => congrArg f (Ge g).symm⟩
  obtain ⟨F, h1, h2⟩ := h (Gx x)
  have e : (Gx x).val = T x := by
    have : Gx x = .mkOfDetNeZero _ hx := dif_pos hx
    rw [this]
    rfl
  have h3 : ∀ᶠ M in 𝓝 (T x), ∃ y : GL (Fin N) ℂ, y.val = M ∧ f y = F M := by
    have m := (Units.isOpenEmbedding_val (R := Matrix (Fin N) (Fin N) ℂ)).map_nhds_eq (Gx x)
    have h4 : ∀ᶠ M in Filter.map Units.val (𝓝 (Gx x)), ∃ y : GL (Fin N) ℂ, y.val = M ∧ f y = F M :=
      eventually_map.2 (h2.mono fun y hy => ⟨y, rfl, hy⟩)
    rw [← e]
    exact m.ge h4
  refine ((h1.comp T.contDiff).contDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [T.continuous.continuousAt.eventually h3] with z hz
  obtain ⟨y, a, b⟩ := hz
  have : z = fun i j => y.val i j := by rw [a]; rfl
  show f (Gx z) = F (T z)
  rw [← b, this, Ge]
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ}
theorem embedding_complexPlace_eq (d : UnitaryTraceFormula.LatticeDatumChoices E n) (i : (A0 E n).I) (h : GL (Fin (n + 1)) ℂ) :
    d.g.e (AutomorphicRepresentationsGL.jC i h) = (Pi.mulSingle (M := fun _ : (A0 E n).I => GL (Fin (n + 1)) ℂ) i h, 1) := by
  have e : d.g.j1 (Pi.mulSingle (M := fun _ : (A0 E n).I => GL (Fin (n + 1)) ℂ) i h) = AutomorphicRepresentationsGL.jC i h := TwistedTraceFormula.S.BorelEquivariantFunctions.jP_eq_jC d i h
  exact (congrArg d.g.e e.symm).trans (d.g.e.apply_symm_apply _)
theorem e_mul (d : UnitaryTraceFormula.LatticeDatumChoices E n) (x : AutomorphicRepresentationsGL.GA E (Fin (n + 1))) (i : (A0 E n).I) (h : GL (Fin (n + 1)) ℂ) :
    d.g.e (x * AutomorphicRepresentationsGL.jC i h) = ((d.g.e x).1 * Pi.mulSingle (M := fun _ : (A0 E n).I => GL (Fin (n + 1)) ℂ) i h, (d.g.e x).2) := by
  have e := map_mul d.g.e x (AutomorphicRepresentationsGL.jC i h)
  rw [embedding_complexPlace_eq] at e
  exact e.trans (Prod.ext rfl (mul_one _))
variable [LG (GiN E n)] [LG (GfN E n)] {δ : Type} [Fintype δ] [DecidableEq δ]
theorem lie_dRt (d : UnitaryTraceFormula.LatticeDatumChoices E n) {c : Frm (GiN E n) (GfN E n) (ιN E n) δ} (hc : IsSmoothForm (SymmetricSpaceGL E n) c) (i : (A0 E n).I)
    (Xm : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (Z : (SymmetricSpaceGL E n).g)
    (hZ : ∀ t, (SymmetricSpaceGL E n).ex Z t = Pi.mulSingle (M := fun _ : (A0 E n).I => GL (Fin (n + 1)) ℂ) i (AutomorphicRepresentationsGL.matrixExpGL Xm t)) (p) :
    AutomorphicRepresentationsGL.lieDerivativeAlong (AutomorphicRepresentationsGL.jC i) Xm (fun x => c (d.g.e x) p) = fun x => rightDerivative (SymmetricSpaceGL E n) Z c (d.g.e x) p := by
  funext x
  have h := hasDerivAt_pi.1 ((hc (d.g.e x).2).hR Z (d.g.e x).1) p
  refine Eq.trans ?_ h.deriv
  unfold AutomorphicRepresentationsGL.lieDerivativeAlong
  congr 1
  funext t
  show c (d.g.e (x * _)) p = c (_ * (SymmetricSpaceGL E n).ex Z t, _) p
  rw [e_mul, hZ]
theorem isSmoothForm_rightDerivative {c : Frm (GiN E n) (GfN E n) (ιN E n) δ} (hc : IsSmoothForm (SymmetricSpaceGL E n) c) (Z : (SymmetricSpaceGL E n).g) :
    IsSmoothForm (SymmetricSpaceGL E n) (rightDerivative (SymmetricSpaceGL E n) Z c) := fun y => (hc y).smooth_rightLieDerivative Z
theorem smoothG_complexPlace_of_smooth (d : UnitaryTraceFormula.LatticeDatumChoices E n) {c : Frm (GiN E n) (GfN E n) (ιN E n) δ} (hc : IsSmoothForm (SymmetricSpaceGL E n) c) (p) (i : (A0 E n).I)
    (a : AutomorphicRepresentationsGL.GA E (Fin (n + 1))) : AutomorphicRepresentationsGL.SmoothG fun g : GL (Fin (n + 1)) ℂ => c (d.g.e (a * AutomorphicRepresentationsGL.jC i g)) p := by
  have hv := ((hc (d.g.e a).2).app p).shL (d.g.e a).1
  refine smG fun x0 => ?_
  obtain ⟨F, hF, hev⟩ := hv (Pi.mulSingle i x0)
  refine ⟨fun a => F (Function.update ((SymmetricSpaceGL E n).r 1) i a), hF.comp (contDiff_update _ _ i), ?_⟩
  refine (((continuous_mulSingle (A := fun _ : (A0 E n).I => GL (Fin (n + 1)) ℂ) i).tendsto x0).eventually hev).mono fun y hy => ?_
  have e : (SymmetricSpaceGL E n).r (Pi.mulSingle i y) = Function.update ((SymmetricSpaceGL E n).r 1) i y.val := by
    funext j; rcases eq_or_ne j i with rfl | h
    · rw [Function.update_self]
      show (Pi.mulSingle (M := fun _ : (A0 E n).I => GL (Fin (n + 1)) ℂ) j y j).val = _
      rw [Pi.mulSingle_eq_same]
    · rw [Function.update_of_ne h]
      show (Pi.mulSingle (M := fun _ : (A0 E n).I => GL (Fin (n + 1)) ℂ) i y j).val = _
      rw [Pi.mulSingle_eq_of_ne h]
      rfl
  exact (congrArg (fun z => c z p) (e_mul d a i y)).trans (hy.trans (congrArg F e))
end SmoothRightDerivative
end AutomorphicCohomology
end
end
