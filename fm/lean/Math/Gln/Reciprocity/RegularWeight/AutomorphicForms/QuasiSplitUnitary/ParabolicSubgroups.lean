import Gln.Reciprocity.RegularWeight.AutomorphicForms.GeneralLinearCohomology.Statements
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.GroupCohomology.CochainMaps
import Gln.Functoriality.SmallRank.TraceFormula.OrbitalIntegrals.TransferInvariance
import Gln.Functoriality.SmallRank.TraceFormula.UnitarySpectralSide.LocalOperators
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.Defs
import Gln.Reciprocity.RegularWeight.AutomorphicForms.GeneralLinearCohomology.GraysonHeights
import Gln.Functoriality.SmallRank.AutomorphicForms.CohomologyU22.BlockTriangularMatrices
import Gln.Functoriality.SmallRank.AutomorphicForms.LatticeDatum.Existence
import Gln.Functoriality.SmallRank.AutomorphicForms.LatticeDatum.SpectralComparison
import Gln.Functoriality.SmallRank.TraceFormula.TwistedSpectralSide.IteratedConstantTerms
import Gln.Functoriality.SmallRank.Statements.TraceFormula.TwistedTraceFormula
import Gln.Functoriality.SmallRank.Lattices.AdelicLatticeDegree.Polygons
import Gln.Reciprocity.RegularWeight.RealGroups.ComplexPlace.MatrixCoefficients
import Gln.Reciprocity.RegularWeight.AutomorphicForms.HarmonicForms.TorusWeights
import Gln.Functoriality.SmallRank.LieTheory.PerelomovPopov.GeneratingIdentity
section
open ArithmeticGroupCohomology (Level LocalisationVanishes GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL IsLev)
open NumberField
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace ParabolicPrincipalLevel
theorem parJ_zero_eq_top₂ (R : Type) [CommRing R] (N : ℕ) : parJ R N 0 = ⊤ := by
  refine eq_top_iff.2 fun g _ => ⟨fun i j h => ?_, fun i j h => ?_⟩ <;> simp at h
theorem parJ_eq_top_of_le (R : Type) [CommRing R] {N j : ℕ} (hj : N ≤ j) : parJ R N j = ⊤ := by
  have e : ∀ x : Fin N, decide (j ≤ x.val) = false := fun x => by
    have := x.2
    simp; omega
  refine eq_top_iff.2 fun g _ => ⟨fun x y h => ?_, fun x y h => ?_⟩ <;> simp [e] at h
theorem parS_empty_eq_top (R : Type) [CommRing R] (N : ℕ) : standardParabolic R N ∅ = ⊤ := by simp [standardParabolic]
theorem parS_eq_insert_image_of_min (R : Type) [CommRing R] {a b : ℕ} {σ : Finset ℕ} (ha : a ∈ σ)
    (hmin : ∀ x ∈ σ, 0 < x → x < a + b → a ≤ x) :
    standardParabolic R (a + b) σ = standardParabolic R (a + b) (insert a (((σ.filter (a < ·)).image (· - a)).image (a + ·))) := by
  refine le_antisymm (le_iInf₂ fun j hj => iInf₂_le j ?_) (le_iInf₂ fun j hj => ?_)
  · simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter] at hj
    rcases hj with rfl | ⟨y, ⟨x, ⟨hx, hax⟩, rfl⟩, rfl⟩
    · exact ha
    · rwa [show a + (x - a) = x by omega]
  · rcases Nat.eq_zero_or_pos j with rfl | h0
    · rw [parJ_zero_eq_top₂]; exact le_top
    rcases Nat.lt_or_ge j (a + b) with h1 | h1
    · refine iInf₂_le j ?_
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter]
      rcases Nat.lt_or_ge a j with h2 | h2
      · exact .inr ⟨j - a, ⟨j, ⟨hj, h2⟩, rfl⟩, by omega⟩
      · exact .inl (le_antisymm h2 (hmin j hj h0 h1))
    · rw [parJ_eq_top_of_le R h1]; exact le_top
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E]
theorem levG_levP (m : Pl E → ℕ) (S : Finset (Pl E)) (hm : ∀ v ∉ S, m v = 0) (N : ℕ) : IsProductLevelGL (principalLevel₂ (E := E) N m) S := by
  have h0 : ∀ w ∉ S, UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N (m w) = SymplecticTransfer.IntegralGLSubgroup w (Fin N) := fun w hw => by
    rw [hm w hw]; exact (UnitaryTraceFormula.os0 E w N).2.2.2.2.1
  have hJ : IsLev fun w => UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N (m w) :=
    ⟨fun w => ⟨UnitaryTraceFormula.LocalOperatorTraces.isOpen_principalCongruenceSubgroup₄ UnitaryTraceFormula.os0 w N (m w), UnitaryTraceFormula.LocalOperatorTraces.principalCongruenceSubgroup_le_maximalCompact₃ UnitaryTraceFormula.os0 w N (m w)⟩,
      S.finite_toSet.subset fun w hw => by
        by_contra h
        exact hw (h0 w h)⟩
  exact ⟨⟨_, hJ, rfl, h0⟩, ⟨_, hJ, h0, fun x _ => rfl⟩⟩
def parabolicSatakeMap (S : Finset (Pl E)) (a b : ℕ) : TS S (a + b) →ₐ[ℂ] MvPolynomial ({v : Pl E // v ∉ S} × (Fin a ⊕ Fin b)) ℂ :=
  MvPolynomial.aeval fun p => ∑ q ∈ Finset.range (a + 1) ×ˢ Finset.range (b + 1) with q.1 + q.2 = p.2.val + 1,
    MvPolynomial.C ((SymplecticTransfer.qv p.1.1 : ℂ) ^ (q.1 * (b - q.2))) *
      ((if h : 1 ≤ q.1 ∧ q.1 ≤ a then MvPolynomial.X (p.1, .inl ⟨q.1 - 1, by omega⟩) else 1) *
        if h : 1 ≤ q.2 ∧ q.2 ≤ b then MvPolynomial.X (p.1, .inr ⟨q.2 - 1, by omega⟩) else 1)
theorem isSat_parabolicSatakeMap (S : Finset (Pl E)) (a b : ℕ) : IsSat (parabolicSatakeMap S a b) := fun v k => by
  rw [parabolicSatakeMap, MvPolynomial.aeval_X]
end ParabolicPrincipalLevel
namespace ParabolicPrincipalLevel
section gen
variable {T 𝒢 Γ δ : Type} [CommRing T] [Algebra ℂ T] [Group 𝒢] [Group Γ] [Fintype δ] [DecidableEq δ]
theorem coh_top (hCoh : CohIso) {L : Level ℂ 𝒢} (a : L.Act T) (W : Γ →* Matrix δ δ ℂ) (ι : Γ →* 𝒢) (H : Subgroup Γ) (hH : H = ⊤)
    (k : ℕ) (t : T) (h : ∀ x : coefficientCohomology a (matRep (W.comp H.subtype)) (ι.comp H.subtype) k, t • x = 0) :
    ∀ x : coefficientCohomology a (matRep W) ι k, t • x = 0 := by
  subst hH
  obtain ⟨e⟩ := hCoh.1 T (⊤ : Subgroup Γ) Γ Subgroup.topEquiv (coefficientModule a (matRep (W.comp (⊤ : Subgroup Γ).subtype)) (ι.comp (⊤ : Subgroup Γ).subtype))
    (coefficientModule a (matRep W) ι) (LinearEquiv.refl T _) (fun γ x => rfl) k
  intro x
  apply e.symm.injective
  rw [map_smul, h, map_zero]
theorem exists_annihilator_of_dies (θ : T →ₐ[ℂ] ℂ) (C : ℕ → ModuleCat T) (h : ∀ k, LocalisationVanishes (RingHom.ker θ) (C k)) (n : ℕ) :
    ∃ t, θ t ≠ 0 ∧ ∀ k ≤ n, ∀ x : C k, t • x = 0 := by
  induction n with
  | zero =>
    obtain ⟨t, ht, hk⟩ := h 0
    exact ⟨t, fun h0 => ht (RingHom.mem_ker.2 h0), fun k hk0 x => by
      obtain rfl : k = 0 := by omega
      exact hk x⟩
  | succ n ih =>
    obtain ⟨t, ht, hk⟩ := ih
    obtain ⟨s, hs, hk'⟩ := h (n + 1)
    refine ⟨t * s, ?_, fun k hle x => ?_⟩
    · rw [map_mul]; exact mul_ne_zero ht fun h0 => hs (RingHom.mem_ker.2 h0)
    · rcases Nat.lt_or_ge k (n + 1) with h1 | h1
      · rw [mul_comm, mul_smul, hk k (by omega) x, smul_zero]
      · obtain rfl : k = n + 1 := by omega
        rw [mul_smul, hk' x, smul_zero]
theorem dies_pi_of_pow_smul_eq_zero (θ' : T →ₐ[ℂ] ℂ) (n : ℕ) (C : Fin (n + 1) → Type) [∀ j, AddCommGroup (C j)] [∀ j, Module T (C j)] (u : T)
    (hu : θ' u ≠ 0) (h : ∀ j, ∀ x : C j, u ^ (j.val + 1) • x = 0) : LocalisationVanishes (RingHom.ker θ') (∀ j, C j) := by
  refine ⟨u ^ (n + 1), fun h0 => hu ?_, fun x => funext fun j => ?_⟩
  · have := RingHom.mem_ker.1 h0
    rw [map_pow] at this
    exact pow_eq_zero_iff (by omega) |>.1 this
  · have e : u ^ (n + 1) = u ^ (n - j.val) * u ^ (j.val + 1) := by
      rw [← pow_add]; congr 1; have := j.2; omega
    rw [Pi.smul_apply, e, mul_smul, h, smul_zero]; rfl
end gen
section rep
variable {Γ Δ δ : Type} [Group Γ] [Group Δ] [Fintype δ] [DecidableEq δ]
theorem rep_inl (W : Γ × Δ →* Matrix δ δ ℂ) (H : Subgroup Δ) :
    (matRep (W.comp ((MonoidHom.id Γ).prodMap H.subtype))).comp (MonoidHom.inl Γ H) = matRep (W.comp (MonoidHom.inl Γ Δ)) := rfl
theorem rep_inr (W : Γ × Δ →* Matrix δ δ ℂ) (H : Subgroup Δ) :
    (matRep (W.comp ((MonoidHom.id Γ).prodMap H.subtype))).comp (MonoidHom.inr Γ H) =
      matRep ((W.comp (MonoidHom.inr Γ Δ)).comp H.subtype) := rfl
end rep
end ParabolicPrincipalLevel
end AutomorphicCohomology
end
end
section
open ArithmeticGroupCohomology (Level LocalisationVanishes GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL IsLev)
open NumberField
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace ParabolicInductionStep
open ProductLevelAction ParabolicPrincipalLevel
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E]
theorem step_core (hCoh : CohIso) (hPartsDef24 : ProdKill) (hLy : ModuleLyingOver₂) (hSph : SphEx) (hSat : SatakeIntegralityIsobaric₂) (hLevi : Levi) (hPol : PolRes)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (IHa : ∀ σ, ParabolicCohomologyVanishing E a 1 σ) (IHb : ∀ σ, ParabolicCohomologyVanishing E b 1 σ) (σ' : Finset ℕ) :
    ParabolicCohomologyVanishing E (a + b) 2 (insert a (σ'.image (a + ·))) := by
  intro S m A δ _ _ W θ n hm hA hW hθ
  obtain ⟨⟨aA, hAs⟩, -⟩ := hSph E a (principalLevel₂ a m) S (levG_levP m S hm a)
  obtain ⟨⟨aB, hBs⟩, -⟩ := hSph E b (principalLevel₂ b m) S (levG_levP m S hm b)
  obtain ⟨B, hB1, hB2⟩ := exists_act (K := (principalLevel₂ (E := E) a m).K) (K' := (principalLevel₂ (E := E) b m).K) (V := {v : Pl E // v ∉ S})
    (α := Fin a) (β := Fin b) aA aB
  have hφ := isSat_parabolicSatakeMap S a b
  obtain ⟨hInt, hIso⟩ := hSat E S a b (parabolicSatakeMap S a b) hφ ha hb
  have hinl : ∀ v i, B.op (MvPolynomial.X (v, .inl i)) - MonoidAlgebra.mapDomain (MonoidHom.inl _ (GLa E b))
      (ArithmeticGroupCohomology.dbl ℂ (localToAdelicGL v.1) (SymplecticTransfer.IntegralGLSubgroup v.1 (Fin a)) (UnitaryTraceFormula.tk v.1 a (i.val + 1))) ∈
        (Level.triv ℂ ((principalLevel₂ (E := E) a m).K.prod (principalLevel₂ (E := E) b m).K)).ideal := fun v i => by
    have h := hB1 (MvPolynomial.X (v, i))
    rw [MvPolynomial.rename_X] at h
    have h2 := inl_ideal (K' := (principalLevel₂ (E := E) b m).K) (hAs (v, i))
    rw [map_sub] at h2
    have := add_mem h h2
    rwa [show MonoidAlgebra.mapDomain (MonoidHom.inl (GLa E a) (GLa E b)) (aA.op (MvPolynomial.X (v, i))) =
      monoidAlgebraInl _ _ (aA.op (MvPolynomial.X (v, i))) from rfl, sub_add_sub_cancel] at this
  have hinr : ∀ v i, B.op (MvPolynomial.X (v, .inr i)) - MonoidAlgebra.mapDomain (MonoidHom.inr (GLa E a) _)
      (ArithmeticGroupCohomology.dbl ℂ (localToAdelicGL v.1) (SymplecticTransfer.IntegralGLSubgroup v.1 (Fin b)) (UnitaryTraceFormula.tk v.1 b (i.val + 1))) ∈
        (Level.triv ℂ ((principalLevel₂ (E := E) a m).K.prod (principalLevel₂ (E := E) b m).K)).ideal := fun v i => by
    have h := hB2 (MvPolynomial.X (v, i))
    rw [MvPolynomial.rename_X] at h
    have h2 := inr_ideal (K := (principalLevel₂ (E := E) a m).K) (hBs (v, i))
    rw [map_sub] at h2
    have := add_mem h h2
    rwa [show MonoidAlgebra.mapDomain (MonoidHom.inr (GLa E a) (GLa E b)) (aB.op (MvPolynomial.X (v, i))) =
      monoidAlgebraInr _ _ (aB.op (MvPolynomial.X (v, i))) from rfl, sub_add_sub_cancel] at this
  obtain ⟨δ', _, _, W', hW1, hW2, hK⟩ := hLevi hCoh hPol E S m a b σ' (parabolicSatakeMap S a b) A B δ W hm hφ hA hW hinl hinr
  obtain ⟨t, ht, hk⟩ := hLy (TS S (a + b)) (MvPolynomial ({v : Pl E // v ∉ S} × (Fin a ⊕ Fin b)) ℂ)
    (∀ j : Fin (n + 1), coefficientCohomology B (matRep (W'.comp ((MonoidHom.id _).prodMap (standardParabolic E b σ').subtype)))
      ((rationalToAdelicGL₅ E a).prodMap ((rationalToAdelicGL₅ E b).comp (standardParabolic E b σ').subtype)) j.val) (parabolicSatakeMap S a b) θ hInt (fun θ' hθ' => by
    by_cases h1 : IsIsobaricEigensystem a 1 S (heckeEigensystemOfHom (θ'.comp (MvPolynomial.rename (Prod.map id Sum.inl))))
    · have h2 : ¬ IsIsobaricEigensystem b 1 S (heckeEigensystemOfHom (θ'.comp (MvPolynomial.rename (Prod.map id Sum.inr)))) := fun h2 =>
        hθ (by have := hIso θ' h1 h2; rwa [hθ'] at this)
      have hd := fun j => IHb σ' S m aB δ' (W'.comp (MonoidHom.inr _ _)) _ j hm hBs hW2 h2
      obtain ⟨s, hs, hk⟩ := exists_annihilator_of_dies _ _ hd n
      refine dies_pi_of_pow_smul_eq_zero θ' n _ (MvPolynomial.rename cR s) hs fun j x =>
        (hPartsDef24 _ _ _ _ _ _ _ _ _ (rationalToAdelicGL₅ E a) ((rationalToAdelicGL₅ E b).comp (standardParabolic E b σ').subtype) _ B j.val).2 aB s _ (hB2 s) ?_ x
      rw [rep_inr]
      exact fun k hle y => hk k (by have := j.2; omega) y
    · have hd : ∀ j, LocalisationVanishes (RingHom.ker (θ'.comp (MvPolynomial.rename (Prod.map id Sum.inl))))
          (coefficientCohomology aA (matRep (W'.comp (MonoidHom.inl _ _))) (rationalToAdelicGL₅ E a) j) := fun j => by
        obtain ⟨s, hs, hk⟩ := IHa ∅ S m aA δ' (W'.comp (MonoidHom.inl _ _)) _ j hm hAs hW1 h1
        exact ⟨s, hs, coh_top hCoh aA _ _ _ (parS_empty_eq_top E a) j s hk⟩
      obtain ⟨s, hs, hk⟩ := exists_annihilator_of_dies _ _ hd n
      refine dies_pi_of_pow_smul_eq_zero θ' n _ (MvPolynomial.rename cL s) hs fun j x =>
        (hPartsDef24 _ _ _ _ _ _ _ _ _ (rationalToAdelicGL₅ E a) ((rationalToAdelicGL₅ E b).comp (standardParabolic E b σ').subtype) _ B j.val).1 aA s _ (hB1 s) ?_ x
      rw [rep_inl]
      exact fun k hle y => hk k (by have := j.2; omega) y)
  refine ⟨t ^ (n + 1), fun h0 => ht ?_, hK t n fun k hle x => ?_⟩
  · have := RingHom.mem_ker.1 h0
    rw [map_pow] at this
    exact pow_eq_zero_iff (by omega) |>.1 this
  · have := congrFun (hk (Pi.single ⟨k, by omega⟩ x)) ⟨k, by omega⟩
    rw [Pi.smul_apply, Pi.single_eq_same] at this
    exact this
end ParabolicInductionStep
theorem parStep_holds : ParStep := by
  intro hCoh hPartsDef24 hLy hRes hSph hSat hLevi hPol E _ _ N IH σ hσ
  obtain ⟨a, haσ, ha0, haN, hmin⟩ : ∃ a ∈ σ, 0 < a ∧ a < N ∧ ∀ x ∈ σ, 0 < x → x < N → a ≤ x := by
    have hne : (σ.filter fun x => 0 < x ∧ x < N).Nonempty := by
      obtain ⟨j, hj, h0, h1⟩ := hσ
      exact ⟨j, Finset.mem_filter.2 ⟨hj, h0, h1⟩⟩
    have h := Finset.min'_mem _ hne
    rw [Finset.mem_filter] at h
    exact ⟨_, h.1, h.2.1, h.2.2, fun x h1 h2 h3 => Finset.min'_le _ _ (Finset.mem_filter.2 ⟨h1, h2, h3⟩)⟩
  obtain ⟨b, rfl⟩ : ∃ b, N = a + b := ⟨N - a, by omega⟩
  have hb : 0 < b := by omega
  intro S m A δ _ _ W θ n hm hA hW hθ
  rw [ParabolicPrincipalLevel.parS_eq_insert_image_of_min E haσ hmin]
  exact ParabolicInductionStep.step_core hCoh hPartsDef24 hLy hSph hSat hLevi hPol ha0 hb (IH a (by omega) ha0) (IH b (by omega) hb) _ S m A δ W θ n hm hA hW hθ
end AutomorphicCohomology
end
end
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
namespace AutomorphicCohomology
variable (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ)
abbrev GfN : Type := FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1))
abbrev GiN : Type := (A0 E n).ArchimedeanGLProduct
attribute [local instance] TwistedTraceFormula.complexPlaceLinearOrder
abbrev ιN : Type := Σₗ _ : (A0 E n).I, Sy.ιP (n + 1)
abbrev SymmetricSpaceGL := symP (n + 1) (A0 E n).I
abbrev eN : GfN E n →* GLa E (n + 1) := (e0 E (n + 1)).toMulEquiv.toMonoidHom
abbrev KfN : Subgroup (GfN E n) := (prodGL fun w => SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))).comap (eN E n)
variable {E n}
def GeneralLinearWeight.ex {N : ℕ} (l : GeneralLinearWeight E N) : ℝ := (∑ τ, ∑ j, (l.a τ j : ℝ)) / (N * Fintype.card (AutomorphicRepresentationsGL.CP E))
def GeneralLinearWeight.Uni {N : ℕ} (l : GeneralLinearWeight E N) : Prop := ∀ i, ∀ k ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin N), (l.ξ i k)ᴴ * l.ξ i k = 1 ∧ (l.ξ' i k)ᴴ * l.ξ' i k = 1
def GeneralLinearWeight.dN (l : GeneralLinearWeight E (n + 1)) (i : (A0 E n).I) : ℕ := l.d i
def GeneralLinearWeight.dN' (l : GeneralLinearWeight E (n + 1)) (i : (A0 E n).I) : ℕ := l.d' i
abbrev GeneralLinearWeight.f (l : GeneralLinearWeight E (n + 1)) (i : (A0 E n).I) : Type := Fin (l.dN i) × Fin (l.dN' i)
abbrev GeneralLinearWeight.δN (l : GeneralLinearWeight E (n + 1)) : Type := ∀ i : (A0 E n).I, l.f i
structure GeneralLinearDatum [LG (GiN E n)] [LG (GfN E n)] (l : GeneralLinearWeight E (n + 1)) : Type 1 where
  d : UnitaryTraceFormula.LatticeDatumChoices E n
  c : ∀ i : (A0 E n).I, (complexGLSymmetricSpace (n + 1)).CoefficientSystem (l.f i)
  cW : ∀ i g, (c i).W g = ((‖g.val.det‖ ^ (-l.ex) : ℝ) : ℂ) • (l.ξ i g ⊗ₖ l.ξ' i (Matrix.GeneralLinearGroup.map (starRingEnd ℂ) g))
  uni : l.Uni
  lie : LocallySymmetricDeRham.MatrixLieAlgebraData (I := (A0 E n).I) (SymmetricSpaceGL E n)
  finiteAdelicGLGroupData : HasCompactOpenSubgroupBasis (GfN E n)
  smoothSymmetricSpaceGL : d.g.SmoothedCuspFormsBounded₃ (SymmetricSpaceGL E n)
  M : Rp (GfN E n)
  i : M.Y →ₗ[ℂ] (Finset (ιN E n) × l.δN → d.g.π.E)
  harm : Harm (Sym.CoefficientSystem.pi (fun _ => complexGLSymmetricSpace (n + 1)) (-1) (Or.inr rfl) (generalLinearSymmetricSpace_sign (n + 1) _) c) d.g M i
  comparisonCondition : UnitaryTraceFormula.IsSpectralComparison d.g M i d.cor
variable [LG (GiN E n)] [LG (GfN E n)] {l : GeneralLinearWeight E (n + 1)}
abbrev GeneralLinearDatum.w (u : GeneralLinearDatum l) : (SymmetricSpaceGL E n).CoefficientSystem l.δN := Sym.CoefficientSystem.pi (fun _ => complexGLSymmetricSpace (n + 1)) (-1) (Or.inr rfl) (generalLinearSymmetricSpace_sign (n + 1) _) u.c
abbrev GeneralLinearDatum.Γ (u : GeneralLinearDatum l) : Subgroup (GiN E n × GfN E n) := latticeImage u.d.g
abbrev pulledBackGeneralLinearLevel (L : Level ℂ (GLa E (n + 1))) : Level ℂ (GfN E n) := pullLev (eN E n) L
def GeneralLinearDatumExists : Prop := UnitaryTraceFormula.AllK fun E _ _ => ∀ n, ∃ (_ : LG (GiN E n)) (_ : LG (GfN E n)), ∀ l : GeneralLinearWeight E (n + 1), l.Uni → Nonempty (GeneralLinearDatum l)
def ForAllGeneralLinearData (P : ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) [LG (GiN E n)] [LG (GfN E n)] (l : GeneralLinearWeight E (n + 1)), GeneralLinearDatum l → Prop) : Prop :=
  UnitaryTraceFormula.AllK fun E _ _ => ∀ n [LG (GiN E n)] [LG (GfN E n)] l (u : GeneralLinearDatum l), P E n l u
structure IsStandardCuspSystem (d : UnitaryTraceFormula.LatticeDatumChoices E n) (C : Cusps (SymmetricSpaceGL E n) (latticeImage d.g) (KfN E n) n) (F : Flags C) : Prop where
  dec : SmoothedCuspFormRapidDecay d.g C
  par : ∀ j x, x ∈ (C.par j).P ↔ ∀ i, x i ∈ parJ ℂ (n + 1) (j.val + 1)
def GeneralLinearCusps : Prop := GraysonHeightProperties → TwistedTraceFormula.C.DegreeInvariance → TwistedTraceFormula.C.DegreeSupermodularNorthcott → UnitaryTraceFormula.AllK fun E _ _ => ∀ n [LG (GiN E n)] [LG (GfN E n)] (d : UnitaryTraceFormula.LatticeDatumChoices E n),
  LocallySymmetricDeRham.MatrixLieAlgebraData (I := (A0 E n).I) (SymmetricSpaceGL E n) → ∃ C F, IsStandardCuspSystem d C F
def GeneralLinearCohomologyComparison : Prop := CohIso → ZSplit → TwChar → ForAllGeneralLinearData fun E _ _ n _ _ l u => ∀ (L : Level ℂ (GLa E (n + 1))) S, IsProductLevelGL L S →
  OpenLev (pulledBackGeneralLinearLevel L) ∧ IsCompact ((pulledBackGeneralLinearLevel L).K : Set (GfN E n)) ∧ (pulledBackGeneralLinearLevel L).K ≤ KfN E n ∧
  ∀ (T : Type) [CommRing T] [Algebra ℂ T] (a : L.Act T), ∃ a' : (pulledBackGeneralLinearLevel L).Act T,
    (∀ t g, (a'.op t).coeff g = (a.op t).coeff (eN E n g) * ((AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet ((1, eN E n g) : AutomorphicRepresentationsGL.GA E _)) ^ (-l.ex / 2) : ℝ) : ℂ)) ∧
    ∀ (σ : Finset ℕ) (Δ : Subgroup (GiN E n × GfN E n)) (W : GLq E (n + 1) →* Matrix l.δ l.δ ℂ),
      (∀ γ, W γ = Matrix.of (l.ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ)) →
      (∀ x, x ∈ Δ ↔ x ∈ u.Γ ∧ ∀ i, x.1 i ∈ standardParabolic ℂ (n + 1) σ) → LocallySymmetricDeRham.Disc Δ ∧
      Nonempty (latticeCoefficientCohomology u.w Δ a' 0 ≃ₗ[T] coefficientCohomology a (matRep (W.comp (standardParabolic E _ σ).subtype)) ((rationalToAdelicGL₅ E _).comp (standardParabolic E _ σ).subtype) 0) ∧
      ∀ k, Nonempty (latticeCoefficientCohomology u.w Δ a' (k + 1) ≃ₗ[T]
        coefficientCohomology a (matRep (W.comp (standardParabolic E _ σ).subtype)) ((rationalToAdelicGL₅ E _).comp (standardParabolic E _ σ).subtype) (k + 1) ×
        coefficientCohomology a (matRep (W.comp (standardParabolic E _ σ).subtype)) ((rationalToAdelicGL₅ E _).comp (standardParabolic E _ σ).subtype) k)
def tN (v : Pl E) (k : ℕ) : MonoidAlgebra ℂ (GfN E n) := ArithmeticGroupCohomology.dbl ℂ ((e0 E (n + 1)).symm.toMulEquiv.toMonoidHom.comp (localToAdelicGL v))
  (SymplecticTransfer.IntegralGLSubgroup v (Fin (n + 1))) (UnitaryTraceFormula.tk v (n + 1) k)
def WignerLemmaHarmonicForms : Prop := LocallySymmetricDeRham.EulerPoincareProperties → Calc → SmoothingProperties → ForAllGeneralLinearData fun E _ _ n _ _ l u => ∀ L ψ, OpenLev L → Form u.w u.Γ L ψ → dExt u.w ψ = 0 → dCod u.w ψ = 0 →
  SqI u.d.g ψ → (∃ Φ, EulerPoincareKernel (SymmetricSpaceGL E n) u.d.g.μG Φ ∧ formSmoothing u.w u.d.g.μG Φ ψ = ψ) → ∀ p τ,
  TwistedTraceFormula.S.HasGelfandEigenvalues (fun x => ψ (u.d.g.e x) p) τ (Finset.univ.val.map fun j => -((l.a τ j : ℂ) + AutomorphicRepresentationsGL.rhoB (n + 1) j) + l.ex / 2)
def HarmonicEigenformIsEisenstein : Prop := TwistedTraceFormula.S.EigToDat' → TwistedTraceFormula.S.DataComp' → WignerLemmaHarmonicForms → LocallySymmetricDeRham.EulerPoincareProperties → Calc → SmoothingProperties → ForAllGeneralLinearData fun E _ _ n _ _ l u =>
  ∀ (L : Level ℂ (GLa E (n + 1))) S ψ (c : Pl E → ℕ → ℂ), IsProductLevelGL L S → Form u.w u.Γ (pulledBackGeneralLinearLevel L) ψ → dExt u.w ψ = 0 → dCod u.w ψ = 0 →
  SqI u.d.g ψ → IsOrthogonalToCuspForms u.d.g ψ → (∃ Φ, EulerPoincareKernel (SymmetricSpaceGL E n) u.d.g.μG Φ ∧ formSmoothing u.w u.d.g.μG Φ ψ = ψ) → ψ ≠ 0 →
  (∀ v ∉ S, ∀ k ∈ Finset.Icc 1 (n + 1), heckeActionForm (tN v k) ψ = c v k • ψ) →
  IsIsobaricEigensystem (n + 1) 2 S fun v k => c v k * (SymplecticTransfer.qv v : ℂ) ^ ((k : ℂ) * l.ex / 2)
def CuspFormPurity : Prop := ∀ (N : ℕ) (Y : SymplecticTransfer.URep (GL (Fin N) ℂ)) (u₀ : Y.E) (φ : Multiset (ℤ × ℂ)) (a b : Fin N → ℤ) (s : ℝ), u₀ ≠ 0 →
  Antitone a → Antitone b → AutomorphicRepresentationsGL.HasComplexParameter (MonoidHom.id _) (kFiniteCoefficientSpan Y u₀) φ → (∀ p ∈ φ, |p.2.re| < 1 / 2) →
  AutomorphicRepresentationsGL.pz φ = entryMultiset (fun j => -((a j : ℂ) + AutomorphicRepresentationsGL.rhoB N j) + s) → AutomorphicRepresentationsGL.antiholomorphicExponents φ = entryMultiset (fun j => -((b j : ℂ) + AutomorphicRepresentationsGL.rhoB N j) + s) → 0 < N →
  (∀ j, (a j + b j.rev : ℝ) = 2 * s) ∧ φ = Finset.univ.val.map fun j : Fin N => (b j.rev - a j - ((N : ℤ) - 1 - 2 * j), (0 : ℂ))
def TemperedPrincipalSeriesCochains : Prop := ∀ (N d d' : ℕ) (a b : Fin N → ℤ) (ξ : GL (Fin N) ℂ →* WeilDeligneTheory.Mat d ℂ) (ξ' : GL (Fin N) ℂ →* WeilDeligneTheory.Mat d' ℂ) (s : ℝ)
  (c : (complexGLSymmetricSpace N).CoefficientSystem (Fin d × Fin d')) (Y : SymplecticTransfer.URep (GL (Fin N) ℂ)) (u₀ : Y.E), Antitone a → Antitone b → DefiniteUnitaryGroup.IsHighestWeightRep a ξ → DefiniteUnitaryGroup.IsHighestWeightRep b ξ' →
  (∀ g, c.W g = ((‖g.val.det‖ ^ (-s) : ℝ) : ℂ) • (ξ g ⊗ₖ ξ' (Matrix.GeneralLinearGroup.map (starRingEnd ℂ) g))) →
  (∀ j, (a j + b j.rev : ℝ) = s) → u₀ ≠ 0 → AutomorphicRepresentationsGL.HasComplexParameter (MonoidHom.id _) (kFiniteCoefficientSpan Y u₀)
    (Finset.univ.val.map fun j : Fin N => (b j.rev - a j - ((N : ℤ) - 1 - 2 * j), (0 : ℂ))) →
  c.RelativeLieCochains (LocalHarmonicAnalysis.ur Y) ≠ ⊥ ∧ (complexGLSymmetricSpace N).CasimirActsByScalar (LocalHarmonicAnalysis.ur Y) c.cas ∧
    ∀ x ∈ c.RelativeLieCochains (LocalHarmonicAnalysis.ur Y), ∀ p, x p ≠ 0 → N * (N - 1) / 2 ≤ p.1.card ∧ p.1.card ≤ N * (N + 1) / 2
def WtN : Prop := CuspFormPurity → TemperedPrincipalSeriesCochains → ForAllGeneralLinearData fun E _ _ n _ _ l u => ∀ Zs Pi y, u.d.cor Zs Pi → y ≠ 0 → (∀ p, u.i y p ∈ Zs) →
  (Pi.twAbs (-l.ex / 2)).Wt l.a ∧ ∀ p, u.i y p ≠ 0 → cohomologyBottomDegree E (n + 1) ≤ p.1.card ∧ p.1.card ≤ cohomologyBottomDegree E (n + 1) + lz E (n + 1) + 1
def GeneralLinearArchimedeanComponent : Prop := CuspFormPurity → TemperedPrincipalSeriesCochains → ForAllGeneralLinearData fun E _ _ n _ _ l u => ∀ Pi : Cusp E (Fin (n + 1)), Pi.Wt l.a →
  ∃ Zs y, u.d.cor Zs (Pi.twAbs (l.ex / 2)) ∧ y ≠ 0 ∧ ∀ p, u.i y p ∈ Zs
def HarmonicModuleLocalVectors : Prop := ForAllGeneralLinearData fun E _ _ n _ _ l u => ∀ (L : Level ℂ (GLa E (n + 1))) S, IsProductLevelGL L S →
  (∀ (X : Type) (t : X → MonoidAlgebra ℂ (GfN E n)) (θ : X → ℂ) y, y ≠ 0 → IsIsotypicVector (pulledBackGeneralLinearLevel L) u.M y →
    (∀ x, u.M.π.asAlgebraHom (t x) y = θ x • y) → ∃ Zs Pi y', u.d.cor Zs Pi ∧ y' ≠ 0 ∧ (∀ p, u.i y' p ∈ Zs) ∧
      (∀ p, u.i y' p ≠ 0 → u.i y p ≠ 0) ∧ ∀ w, ∃ z : (Pi.loc w).Y, z ≠ 0 ∧
        (∀ g (h : localToAdelicGL w g ∈ L.K), (Pi.loc w).π g z = (L.χ ⟨localToAdelicGL w g, h⟩ : ℂ) • z) ∧ ∀ x r,
          MonoidAlgebra.mapDomain (eN E n) (t x) - MonoidAlgebra.mapDomain (localToAdelicGL w) r ∈ L.ideal → (Pi.loc w).π.asAlgebraHom r z = θ x • z) ∧
  ∀ Zs Pi y₀ (z : ∀ w, (Pi.loc w).Y), u.d.cor Zs Pi → y₀ ≠ 0 → (∀ p, u.i y₀ p ∈ Zs) →
    (∀ w, z w ≠ 0 ∧ ∀ g (h : localToAdelicGL w g ∈ L.K), (Pi.loc w).π g (z w) = (L.χ ⟨localToAdelicGL w g, h⟩ : ℂ) • z w) →
    ∃ y, y ≠ 0 ∧ (∀ p, u.i y p ∈ Zs) ∧ IsIsotypicVector (pulledBackGeneralLinearLevel L) u.M y ∧ (∀ k, (∀ p, p.1.card ≠ k → u.i y₀ p = 0) → ∀ p, p.1.card ≠ k → u.i y p = 0) ∧
      ∀ t w r (s : ℂ), MonoidAlgebra.mapDomain (eN E n) t - MonoidAlgebra.mapDomain (localToAdelicGL w) r ∈ L.ideal →
        (Pi.loc w).π.asAlgebraHom r (z w) = s • z w → u.M.π.asAlgebraHom t y = s • y
def EigensystemOffParabolicCohomology : Prop := DeRhamInputs → DeRhamIsomorphism → MayerVietorisGermVanishing → FlowHomotopyLimit → InteriorCohomologyFinite → ForAllCoefficientSystems fun G A ι κ Gf δ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S w => LocallySymmetricDeRham.IsStarShapedChart S →
  ∀ (g : Glob G Gf) (L : Level ℂ Gf) Kf m (C : Cusps S (latticeImage g) Kf m) (F : Flags C) (T : Type) [CommRing T] [Algebra ℂ T] (a : L.Act T)
    (θ : T →ₐ[ℂ] ℂ) (k : ℕ), L.K ≤ Kf → OpenLev L → IsCompact (L.K : Set Gf) →
    (∀ σ : Finset (Fin m), σ.Nonempty → ∀ j, LocalisationVanishes (RingHom.ker θ) (latticeCoefficientCohomology w (parabolicRationalPoints (latticeImage g) (F.par σ)) a j)) →
    ¬ LocalisationVanishes (RingHom.ker θ) (latticeCoefficientCohomology w (latticeImage g) a k) → ∃ c, Form w (latticeImage g) L c ∧ HasFormDegree k c ∧ dExt w c = 0 ∧ HasCompactSupportModLattice (latticeImage g) c ∧
      ¬ IsExactForm w (latticeImage g) L c ∧ ∀ t, ∃ b, Form w (latticeImage g) L b ∧ HasCompactSupportModLattice (latticeImage g) b ∧ heckeActionForm (a.op t) c - θ t • c = dExt w b
def GeneralLinearCohomologyInputs : Prop := DeRhamInputs ∧ DeRhamIsomorphism ∧ MayerVietorisGermVanishing ∧ FlowHomotopyLimit ∧ InteriorCohomologyFinite ∧ HarmonicCuspFormsInject ∧ HarmonicProjection₂ ∧ CohIso ∧ ZSplit ∧ NilExt ∧ TwChar ∧ ResAct ∧ SphEx ∧ HighestWeightDecomposition ∧ GeneralLinearDatumExists ∧
  GraysonHeightProperties ∧ GeneralLinearCusps ∧ GeneralLinearCohomologyComparison ∧ WignerLemmaHarmonicForms ∧ HarmonicEigenformIsEisenstein ∧ CuspFormPurity ∧ TemperedPrincipalSeriesCochains ∧ WtN ∧ GeneralLinearArchimedeanComponent ∧ HarmonicModuleLocalVectors ∧ EigensystemOffParabolicCohomology ∧ TwistedTraceFormula.C.DegreeInvariance ∧ TwistedTraceFormula.C.DegreeSupermodularNorthcott ∧ TwistedTraceFormula.S.EigToDat' ∧ TwistedTraceFormula.S.DataComp'
def Top (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (N : ℕ) : Prop := ∀ (wt : (E →+* ℂ) → Fin N → ℤ) (V : Type)
  [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GLq E N) V) (L : Level ℂ (GLa E N)) (S : Finset (Pl E)) (T : Type) [CommRing T]
  [Algebra ℂ T] (a : L.Act T) (θ : T →ₐ[ℂ] ℂ) (s : Pl E → ℕ → T) (k : ℕ), IsWt wt ρ → IsProductLevelGL L S →
  (∀ v ∉ S, ∀ j ∈ Finset.Icc 1 N, ActsAsSphericalHeckeOperator a v j (s v j)) → ¬ LocalisationVanishes (RingHom.ker θ) (coefficientCohomology a ρ (rationalToAdelicGL₅ E N) k) →
  ¬ IsIsobaricEigensystem N 2 S (fun v j => θ (s v j)) → (cohomologyBottomDegree E N ≤ k ∧ k ≤ cohomologyBottomDegree E N + lz E N) ∧ ∃ Pi : Cusp E (Fin N), Pi.Wt wt ∧ LocEig a θ Pi
def TopOf : Prop := GeneralLinearCohomologyInputs → UnitaryTraceFormula.AllK fun E _ _ => ∀ N, 0 < N → (∀ σ : Finset ℕ, (∃ j ∈ σ, 0 < j ∧ j < N) → ParabolicCohomologyVanishing E N 2 σ) → Top E N
def CohomologyStatementOfInputs : Prop := GeneralLinearCohomologyInputs → A2i
def EndOf : Prop := CohIso → HighestWeightDecomposition → SphEx → (UnitaryTraceFormula.AllK fun E _ _ => ∀ N, (∀ N' < N, 0 < N' → ∀ σ, ParabolicCohomologyVanishing E N' 1 σ) → ∀ σ : Finset ℕ,
    (∃ j ∈ σ, 0 < j ∧ j < N) → ParabolicCohomologyVanishing E N 2 σ) →
  (UnitaryTraceFormula.AllK fun E _ _ => ∀ N, 0 < N → (∀ σ : Finset ℕ, (∃ j ∈ σ, 0 < j ∧ j < N) → ParabolicCohomologyVanishing E N 2 σ) → Top E N) → A2o ∧ FrN
end AutomorphicCohomology
end
end
section
open Matrix Complex
open scoped Kronecker Matrix.Norms.Operator
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.LocalComponentAssembly
open AutomorphicRepresentationsGL LocalHarmonicAnalysis UnitaryBaseChange UnitaryBaseChange.Sy UnitaryBaseChange.ExteriorWeightCohomology AutomorphicCohomology.ComplexPlaceStatements
theorem temperedPrincipalSeriesCochains_of (hF : ComplexFrobeniusReciprocity) (hW : WtA) (h1 : CasimirEigenvalueCoefficients) (h2 : CasimirEigenvalue₃) : TemperedPrincipalSeriesCochains := by
  intro N d d' a b ξ ξ' s c Y u₀ _ _ ha hb hc hs h0 hp
  obtain ⟨e, -, he, m⟩ := hp
  rw [UnitaryBaseChange.ExteriorWeightCohomology.kFiniteCoefficientSpan_eq] at m
  have z : ∀ i, (e i).2 = 0 := fun i => by
    have : e i ∈ Finset.univ.val.map e := Multiset.mem_map.2 ⟨i, by simp, rfl⟩
    rw [← he] at this
    obtain ⟨j, -, q⟩ := Multiset.mem_map.1 this
    rw [← q]
  have e1 := congrArg (Multiset.map fun p : ℤ × ℂ => (p.1 : ℂ)) he
  rw [Multiset.map_map, Multiset.map_map] at e1
  obtain ⟨π, hπ⟩ := ex_perm e1.symm
  have hk : ∀ i, (e i).1 = b (π i).rev - a (π i) - ((N : ℤ) - 1 - 2 * (π i)) := fun i => Int.cast_injective (α := ℂ) (hπ i)
  simp only [z] at m
  obtain ⟨f1, f2⟩ := hF N _ c Y u₀ (fun i => (e i).1) h0 m fun p q => by
    refine ⟨fun g => ξ g p.1 q.1 * ξ' (AutomorphicRepresentationsGL.Loc.cjG g) p.2 q.2, ?_, fun κ hκ => ?_⟩
    · refine AutomorphicRepresentationsGL.Loc.smoothG_mul (UnitaryBaseChange.Wt.Alg.sm ha.1 _ _) (AutomorphicRepresentationsGL.Loc.smoothG_comp (UnitaryBaseChange.Wt.Alg.sm hb.1 p.2 q.2) (θ := AutomorphicRepresentationsGL.Loc.cjG) fun i j => ?_)
      exact ⟨fun x => starRingEnd ℂ (x i j), (Complex.conjCLE.contDiff.comp (by fun_prop)).contDiffOn, fun _ => rfl⟩
    · have : ‖κ.val.det‖ = 1 := by
        have := congrArg (fun M => ‖det M‖) (AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact.1 hκ)
        simp only [det_mul, det_conjTranspose, norm_mul, norm_star, det_one, norm_one] at this
        nlinarith [norm_nonneg κ.val.det]
      rw [hc, this, Real.one_rpow]
      simp only [ofReal_one, one_smul, kroneckerMap_apply]
      rfl
  obtain ⟨w1, w2⟩ := hW N d d' a b ξ ξ' s c _ π ha hb hc hk
  refine ⟨f1 w1, h2 N Y u₀ _ _ h0 m (h1 N d d' a b ξ ξ' s c _ π ha hb hc hs hk), fun x hx p hp => ?_⟩
  obtain ⟨v, q, v1, v2, v3⟩ := f2 x hx p hp
  exact v3 ▸ w2 v q v1 v2
end AutomorphicCohomology.LocalComponentAssembly
end
end
section
open Matrix Complex
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.WeightPuritySorting
open AutomorphicRepresentationsGL LocalHarmonicAnalysis UnitaryBaseChange UnitaryBaseChange.ExteriorWeightCohomology AutomorphicCohomology.ComplexPlaceStatements
theorem sort_eq {N : ℕ} {a b : Fin N → ℤ} {s : ℝ} (ha : Antitone a) (hb : Antitone b) (π : Equiv.Perm (Fin N))
    (h : ∀ j, -((a j : ℂ) + rhoB N j) + s = (b (π j) : ℂ) + rhoB N (π j) - s) (j) : (a j + b j.rev : ℝ) = 2 * s := by
  have r : ∀ j, (a j : ℝ) + b (π j) + ((N : ℝ) - 1) - (j : ℕ) - (π j : ℕ) = 2 * s := fun j => by
    have e : (((a j : ℝ) + b (π j) + ((N : ℝ) - 1) - (j : ℕ) - (π j : ℕ) : ℝ) : ℂ) = ((2 * s : ℝ) : ℂ) := by
      have := h j
      simp only [rhoB] at this
      push_cast
      linear_combination -this
    exact_mod_cast e
  have m : StrictMono fun j => (π j).rev := fun i j l => by
    rw [Fin.rev_lt_rev]
    by_contra! q
    have e : (a i : ℝ) + b (π i) - (i : ℕ) - (π i : ℕ) = (a j : ℝ) + b (π j) - (j : ℕ) - (π j : ℕ) := by linarith [r i, r j]
    have e' : a i + b (π i) - (i : ℕ) - (π i : ℕ) = a j + b (π j) - (j : ℕ) - (π j : ℕ) := by exact_mod_cast e
    have h1 := ha l.le
    have h2 := hb q
    have h3 : (i : ℕ) < j := l
    have h4 : (π i : ℕ) ≤ π j := q
    omega
  have e : π j = j.rev := Fin.rev_eq_iff.1 (m.apply_eq (x := j))
  have := r j
  rw [e, Fin.val_rev, Nat.cast_sub (by omega)] at this
  push_cast at this
  linarith
theorem cuspFormPurity_of_symU (hS : UnitaryInfinitesimalHermitian) : CuspFormPurity := by
  intro N Y u₀ φ a b s h0 ha hb hp hr e1 e2 _
  rw [UnitaryBaseChange.ExteriorWeightCohomology.kFiniteCoefficientSpan_eq] at hp
  have q := hS N Y u₀ φ h0 hp
  rw [e1, e2, entryMultiset, entryMultiset, Multiset.map_map] at q
  obtain ⟨π, hπ⟩ := ex_perm q
  have key := sort_eq (s := s) ha hb π fun j => (hπ j).trans (by simp [rhoB, map_ofNat]; ring)
  have keyC : ∀ j, (a j : ℂ) + b j.rev = 2 * s := fun j => by exact_mod_cast congrArg Complex.ofReal (key j)
  refine ⟨key, ?_⟩
  obtain ⟨e, -, rfl, -⟩ := hp
  rw [AutomorphicRepresentationsGL.pz, Multiset.map_map] at e1
  rw [AutomorphicRepresentationsGL.antiholomorphicExponents, Multiset.map_map] at e2
  obtain ⟨σ, hσ⟩ := ex_perm e1
  obtain ⟨τ, hτ⟩ := ex_perm e2
  conv_rhs => rw [← Multiset.map_univ_val_equiv σ, Multiset.map_map]
  refine Multiset.map_congr rfl fun i _ => ?_
  have h1 := hσ i
  have h2 := hτ i
  have h3 := keyC (σ i)
  simp only [Function.comp_apply, rhoB] at h1 h2
  have s1 : (e i).2 = ((b (σ i).rev - b (τ i) - ((N : ℤ) - 1) + (σ i : ℕ) + (τ i : ℕ) : ℤ) : ℂ) / 2 := by
    push_cast
    linear_combination (h1 + h2 - h3) / 2
  have r := hr _ (Multiset.mem_map.2 ⟨i, by simp, rfl⟩)
  generalize b (σ i).rev - b (τ i) - ((N : ℤ) - 1) + (σ i : ℕ) + (τ i : ℕ) = m at s1
  rw [s1, Complex.div_ofNat_re, Complex.intCast_re, abs_lt] at r
  have l1 : (-1 : ℝ) < m := by linarith [r.1]
  have l2 : (m : ℝ) < 1 := by linarith [r.2]
  have l1 : -1 < m := by exact_mod_cast l1
  have l2 : m < 1 := by exact_mod_cast l2
  have z : (e i).2 = 0 := by rw [s1, show m = 0 by omega]; simp
  refine Prod.ext (Int.cast_injective (α := ℂ) ?_) z
  rw [z] at h1
  simp only [Function.comp_apply]
  push_cast
  linear_combination 2 * h1 - h3
end AutomorphicCohomology.WeightPuritySorting
end
end
section
namespace AutomorphicCohomology
theorem purN_proof : CuspFormPurity := WeightPuritySorting.cuspFormPurity_of_symU CasimirSymmetry.symU_holds
theorem temperedPrincipalSeriesCochains_holds : TemperedPrincipalSeriesCochains := LocalComponentAssembly.temperedPrincipalSeriesCochains_of FrobeniusReciprocityComplex.complexFrobeniusReciprocity_holds TorusWeightDiagonal.wtA_holds CoefficientCasimirProof.casimirEigenvalueCoefficients_holds CasimirSymmetry.casimir_statement_holds
end AutomorphicCohomology
end
section
open scoped NumberField Matrix Topology Classical Kronecker Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open LocallySymmetricDeRham (ParabolicData Cusps latticeImage)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace GeneralLinearCuspStatements
attribute [local instance] TwistedTraceFormula.complexPlaceLinearOrder
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ}
def ht (j : Fin n) (x : GiN E n × GfN E n) : ℝ :=
  gray (TwistedTraceFormula.C.deg ((UnitaryTraceFormula.eH E n).symm x)) (TwistedTraceFormula.C.standardFlagSubspace E (n + 1) (j.val + 1))
def ForAllGeneralLinearCuspData (P : ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) [LG (GiN E n)] [LG (GfN E n)], UnitaryTraceFormula.LatticeDatumChoices E n → Prop) : Prop :=
  GraysonHeightProperties → TwistedTraceFormula.C.DegreeInvariance → TwistedTraceFormula.C.DegreeSupermodularNorthcott → UnitaryTraceFormula.AllK fun E _ _ => ∀ n [LG (GiN E n)] [LG (GfN E n)] (d : UnitaryTraceFormula.LatticeDatumChoices E n),
    LocallySymmetricDeRham.MatrixLieAlgebraData (I := (A0 E n).I) (SymmetricSpaceGL E n) → P E n d
def HeightParabolicInvariance : Prop := ForAllGeneralLinearCuspData fun E _ _ n _ _ d => ∀ γ ∈ latticeImage d.g, ∀ (j : Fin n),
  (∀ i, γ.1 i ∈ parJ ℂ (n + 1) (j.val + 1)) → ∀ x, ht j (γ * x) = ht j x
def HeightLocalProperties : Prop := ForAllGeneralLinearCuspData fun E _ _ n _ _ d =>
  (∀ (j : Fin n), ∀ k ∈ (SymmetricSpaceGL E n).K, ∀ u ∈ KfN E n, ∀ x : GiN E n × GfN E n, ht j (x.1 * k, x.2 * u) = ht j x) ∧
  (∀ (j : Fin n) (y : GfN E n), Measurable fun x => ht j (x, y)) ∧
  ∀ Q : Set (GiN E n × GfN E n), IsCompact Q → ∃ C, ∀ (j : Fin n) x, ∀ q ∈ Q, |ht j (x * q) - ht j x| ≤ C
def HeightReductionTheory : Prop := ForAllGeneralLinearCuspData fun E _ _ n _ _ d =>
  (∀ (j : Fin n), ∀ γ ∈ latticeImage d.g, ∀ x, 0 < ht j x → 0 < ht j (γ * x) → ∀ i, γ.1 i ∈ parJ ℂ (n + 1) (j.val + 1)) ∧
  (∀ (σ : Finset (Fin n)) T x, 0 ≤ T → (∀ j ∈ σ, ∃ γ ∈ latticeImage d.g, T < ht j (γ * x)) →
    ∃ γ ∈ latticeImage d.g, ∀ j ∈ σ, T < ht j (γ * x)) ∧
  ∀ T, ∃ Q, IsCompact Q ∧ ∀ x, (∀ (j : Fin n), ∀ γ ∈ latticeImage d.g, ht j (γ * x) ≤ T) → ∃ γ ∈ latticeImage d.g, ∃ q ∈ Q, x = γ * q
def StandardParabolicFlows : Prop := ForAllGeneralLinearCuspData fun E _ _ n _ _ d => ∃ pp : Finset (Fin n) → ParabolicData (SymmetricSpaceGL E n),
  (∀ (j : Fin n) x, x ∈ (pp {j}).P ↔ ∀ i, x i ∈ parJ ℂ (n + 1) (j.val + 1)) ∧
  (∀ σ : Finset (Fin n), σ.Nonempty → ∀ x, x ∈ (pp σ).P ↔ ∀ j ∈ σ, x ∈ (pp {j}).P) ∧
  (∀ j, (pp {j}).IsContracting) ∧
  (∀ σ, ∀ j ∈ σ, ∀ x t, 0 ≤ t → ht j x + t ≤ ht j ((pp σ).flow t x)) ∧
  ∀ j j', j ≠ j' → ∀ γ ∈ latticeImage d.g, ∀ x t, 0 ≤ t → 0 < ht j x → 0 < ht j' (γ * x) →
    ht j' (γ * x) ≤ ht j' (γ * (pp {j}).flow t x)
def CuspFormHeightDecay : Prop := ForAllGeneralLinearCuspData fun E _ _ n _ _ d => ∀ C : Cusps (SymmetricSpaceGL E n) (latticeImage d.g) (KfN E n) n,
  (∀ j x, C.b j x = ht j x) → SmoothedCuspFormRapidDecay d.g C
theorem cusps_of_height_properties (h1 : HeightParabolicInvariance) (h2 : HeightLocalProperties) (h3 : HeightReductionTheory) (h4 : StandardParabolicFlows) (h5 : CuspFormHeightDecay) : GeneralLinearCusps := by
  intro hG hD1 hD2 E _ _ n _ _ d hL
  obtain ⟨pp, pJ, pS, pC, pU, pM⟩ := h4 hG hD1 hD2 E n d hL
  have iv := h1 hG hD1 hD2 E n d hL
  obtain ⟨lR, lM, lL⟩ := h2 hG hD1 hD2 E n d hL
  obtain ⟨rU, rF, rC⟩ := h3 hG hD1 hD2 E n d hL
  let C : Cusps (SymmetricSpaceGL E n) (latticeImage d.g) (KfN E n) n :=
    { par := fun j => pp {j}
      b := ht
      ctr := pC
      inv := fun j γ hγ hP x => iv γ hγ j ((pJ j γ.1).1 hP) x
      uniq := fun j γ hγ x ha hb => (pJ j γ.1).2 (rU j γ hγ x ha hb)
      right := lR
      meas := lM
      lip := lL
      up := fun j x t ht0 => pU {j} j (Finset.mem_singleton_self j) x t ht0
      cmp := fun j j' hne γ hγ x t ht0 ha hb => pM j j' hne γ hγ x t ht0 ha hb
      cpt := rC }
  let F : Flags C :=
    { par := pp
      mem := fun σ hσ x => pS σ hσ x
      up := pU
      flag := rF }
  exact ⟨C, F, ⟨h5 hG hD1 hD2 E n d hL C fun _ _ => rfl, fun j x => pJ j x⟩⟩
end GeneralLinearCuspStatements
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
namespace ShiftedWeightParameter
def xz {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {N : ℕ} (l : GeneralLinearWeight E N) (τ : E →+* ℂ) : Fin N → ℂ :=
  fun j => -((l.a τ j : ℂ) + AutomorphicRepresentationsGL.rhoB N j) + (l.ex : ℂ) / 2 + ((N : ℂ) - 1) / 2
end ShiftedWeightParameter
def HarmonicEntriesSmooth : Prop := LocallySymmetricDeRham.EulerPoincareProperties → Calc → SmoothingProperties → ForAllGeneralLinearData fun E _ _ n _ _ l u => ∀ L ψ, OpenLev L → Form u.w u.Γ L ψ →
  dExt u.w ψ = 0 → dCod u.w ψ = 0 → SqI u.d.g ψ → (∃ Φ, EulerPoincareKernel (SymmetricSpaceGL E n) u.d.g.μG Φ ∧ formSmoothing u.w u.d.g.μG Φ ψ = ψ) →
  ∀ p (w : AutomorphicRepresentationsGL.CP E), TwistedTraceFormula.S.SmJ (AutomorphicRepresentationsGL.jC w) (fun x => ψ (u.d.g.e x) p)
open Classical in
def GelfandInvariantEigenvalues : Prop := LocallySymmetricDeRham.EulerPoincareProperties → Calc → SmoothingProperties → ForAllGeneralLinearData fun E _ _ n _ _ l u => ∀ L ψ, OpenLev L → Form u.w u.Γ L ψ →
  dExt u.w ψ = 0 → dCod u.w ψ = 0 → SqI u.d.g ψ → (∃ Φ, EulerPoincareKernel (SymmetricSpaceGL E n) u.d.g.μG Φ ∧ formSmoothing u.w u.d.g.μG Φ ψ = ψ) →
  ∀ p (τ : E →+* ℂ) (hc : (InfinitePlace.mk τ).IsComplex) (k : Fin (n + 1 + 1)),
    TwistedTraceFormula.S.gelfandInvariantTrace (TwistedTraceFormula.S.eH (if τ = (InfinitePlace.mk τ).embedding then -Complex.I else Complex.I) (AutomorphicRepresentationsGL.jC ⟨_, hc⟩)) k
      (fun x => ψ (u.d.g.e x) p) = TwistedTraceFormula.S.PerelomovPopovSeries.PerelomovPopovSequence₂ (Finset.univ.val.map (ShiftedWeightParameter.xz l τ)) k • (fun x => ψ (u.d.g.e x) p)
open Classical in
def GelfandInvariantAction : Prop := LocallySymmetricDeRham.EulerPoincareProperties → Calc → SmoothingProperties → ForAllGeneralLinearData fun E _ _ n _ _ l u => ∀ L ψ, OpenLev L → Form u.w u.Γ L ψ →
  dExt u.w ψ = 0 → dCod u.w ψ = 0 → SqI u.d.g ψ → (∃ Φ, EulerPoincareKernel (SymmetricSpaceGL E n) u.d.g.μG Φ ∧ formSmoothing u.w u.d.g.μG Φ ψ = ψ) →
  ∀ p (τ : E →+* ℂ) (hc : (InfinitePlace.mk τ).IsComplex) (k : ℕ),
    TwistedTraceFormula.S.gelfandInvariantTrace (TwistedTraceFormula.S.eH (if τ = (InfinitePlace.mk τ).embedding then -Complex.I else Complex.I) (AutomorphicRepresentationsGL.jC ⟨_, hc⟩)) k
      (fun x => ψ (u.d.g.e x) p) = UnitaryWhittaker.pp (fun j => -((l.a τ j : ℂ) + AutomorphicRepresentationsGL.rhoB (n + 1) j) + (l.ex : ℂ) / 2) k •
        (fun x => ψ (u.d.g.e x) p)
def KugaCasimirEigenfunction : Prop := LocallySymmetricDeRham.EulerPoincareProperties → Calc → SmoothingProperties → ForAllGeneralLinearData fun E _ _ n _ _ l u => ∀ L ψ, OpenLev L → Form u.w u.Γ L ψ →
  dExt u.w ψ = 0 → dCod u.w ψ = 0 → SqI u.d.g ψ → (∃ Φ, EulerPoincareKernel (SymmetricSpaceGL E n) u.d.g.μG Φ ∧ formSmoothing u.w u.d.g.μG Φ ψ = ψ) →
  ∀ p (i : (UnitaryTraceFormula.A0 E n).I),
    (∑ a, AutomorphicRepresentationsGL.lieDerivativeAlong (AutomorphicRepresentationsGL.jC i) ((complexGLSymmetricSpace (n + 1)).Y a).1 (AutomorphicRepresentationsGL.lieDerivativeAlong (AutomorphicRepresentationsGL.jC i) ((complexGLSymmetricSpace (n + 1)).Y a).1 fun x => ψ (u.d.g.e x) p)) -
    (∑ b, AutomorphicRepresentationsGL.lieDerivativeAlong (AutomorphicRepresentationsGL.jC i) ((complexGLSymmetricSpace (n + 1)).X b).1 (AutomorphicRepresentationsGL.lieDerivativeAlong (AutomorphicRepresentationsGL.jC i) ((complexGLSymmetricSpace (n + 1)).X b).1 fun x => ψ (u.d.g.e x) p)) =
      ((u.c i).cas : ℂ) • fun x => ψ (u.d.g.e x) p
def GelfandActionOfCasimir : Prop := KugaCasimirEigenfunction → GelfandInvariantAction
end AutomorphicCohomology
end
end
