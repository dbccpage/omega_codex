import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriCongruence.ShimuraVarietyStatement
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCuspForms.WeylInvariantProducts
import Gln.Functoriality.SmallRank.HeckeAlgebras.HeckePolynomials.DoubleCosets
import Gln.Functoriality.SmallRank.TraceFormula.OrdinaryFixedPoints.ParabolicSubgroup
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriCongruence.EigenvectorOperators
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalData.PlacesOverPrime
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.MassTransportAdjoint
import Gln.Functoriality.SmallRank.Adeles.UnitarySimilitudeGroup.SimilitudeFactor
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalData.Transport
section
open scoped Matrix NumberField
open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori
namespace IwahoriSubgroupComparison
open UnitarySimilitudeShimura
variable {k : Fld} [NumberField k] {w : Pl k} {N : ℕ}

theorem nlt (x : Ew k w) : ‖x‖ < 1 ↔ Valued.v x < 1 := Valued.toNormedField.norm_lt_one_iff

theorem iwahori_eq_iwahoriSubgroupGL : (AutomorphicRepresentationsGL.Iw w N : Subgroup (GLw w N)) = IwahoriSubgroupCompactOpen.iwahoriSubgroupGL w N := by
  ext g
  rw [SimpleTraceFormula.Iw.mem_I, IwahoriSubgroupCompactOpen.mem_iwahoriSubgroupGL]
  show _ ↔ g ∈ IntegralGLSet w N ∧ _
  rw [← LocalHeckeLift.mem_kos, LocalHeckeLift.kos_eq]
  exact and_congr Iff.rfl (forall₂_congr fun a b => imp_congr_right fun _ => nlt _)

theorem unif_ne : ((SymplecticTransfer.unif w : (Ew k w)ˣ) : Ew k w) ≠ 0 := Units.ne_zero _

theorem diagonal_unit_pow_mem_iwahoriSubgroupGL (c : (Ew k w)ˣ) (hc : Valued.v (c : Ew k w) = 1) (a : Fin N → ℤ) :
    SymplecticTransfer.dg (fun i => c ^ a i) ∈ IwahoriSubgroupCompactOpen.iwahoriSubgroupGL w N := by
  have hv : ∀ i, Valued.v (((c ^ a i : (Ew k w)ˣ)) : Ew k w) = 1 := fun i => by
    rw [Units.val_zpow_eq_zpow_val, map_zpow₀, hc, one_zpow]
  have hv' : ∀ i, Valued.v ((((c ^ a i)⁻¹ : (Ew k w)ˣ)) : Ew k w) = 1 := fun i => by
    rw [Units.val_inv_eq_inv_val, map_inv₀, hv, inv_one]
  refine ⟨⟨fun i j => ?_, fun i j => ?_⟩, fun i j hij => ?_⟩
  · show Valued.v ((SymplecticTransfer.dg (fun i => c ^ a i)).val i j) ≤ 1
    rw [SymplecticTransfer.diagonalGL_val, Matrix.diagonal_apply]
    split_ifs with h
    · rw [hv]
    · simp
  · show Valued.v ((SymplecticTransfer.dg (fun i => c ^ a i))⁻¹.val i j) ≤ 1
    change Valued.v ((Matrix.diagonal fun i => ((c ^ a i)⁻¹ : (Ew k w)ˣ).val) i j) ≤ 1
    rw [Matrix.diagonal_apply]
    split_ifs with h
    · rw [hv']
    · simp
  · rw [SymplecticTransfer.diagonalGL_val, Matrix.diagonal_apply_ne _ (Fin.ne_of_gt hij)]
    simp

theorem mem_iwahoriDoubleCoset_iff (a : Fin N → ℤ) (g : GLw w N) :
    g ∈ EichlerShimuraIwahori.J.IwT w N a ↔ ∃ u ∈ IwahoriSubgroupCompactOpen.iwahoriSubgroupGL w N, ∃ u' ∈ IwahoriSubgroupCompactOpen.iwahoriSubgroupGL w N, g = u * SymplecticTransfer.tμ N w a * u' := by
  constructor
  · rintro ⟨x, hx, y, hy, ϖ, hϖ, e⟩
    have hϖ0 : ϖ ≠ 0 := fun h => by
      rw [h, map_zero] at hϖ; exact WithZero.exp_ne_zero hϖ.symm
    set c : (Ew k w)ˣ := Units.mk0 (ϖ * (SymplecticTransfer.unif w : Ew k w)⁻¹) (mul_ne_zero hϖ0 (inv_ne_zero unif_ne)) with hcdef
    have hc : Valued.v (c : Ew k w) = 1 := by
      rw [hcdef, Units.val_mk0, map_mul, map_inv₀, hϖ, UnitarySimilitudeShimura.HeckePolynomialTransfer.val_unif, mul_inv_cancel₀ (by simp)]
    refine ⟨x, hx, SymplecticTransfer.dg (fun i => c ^ a i) * y, mul_mem (diagonal_unit_pow_mem_iwahoriSubgroupGL c hc a) hy, ?_⟩
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, Units.val_mul, e, SymplecticTransfer.tμ, SymplecticTransfer.diagonalGL_val, SymplecticTransfer.diagonalGL_val, mul_assoc, mul_assoc,
      ← mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
    congr 3
    funext i
    rw [Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, ← mul_zpow, hcdef, Units.val_mk0,
      mul_comm ϖ, ← mul_assoc, mul_inv_cancel₀ unif_ne, one_mul]
  · rintro ⟨u, hu, u', hu', rfl⟩
    refine ⟨u, hu, u', hu', SymplecticTransfer.unif w, UnitarySimilitudeShimura.HeckePolynomialTransfer.val_unif, ?_⟩
    rw [Units.val_mul, Units.val_mul, SymplecticTransfer.tμ, SymplecticTransfer.diagonalGL_val]
    simp only [Units.val_zpow_eq_zpow_val]

end IwahoriSubgroupComparison
end EichlerShimuraIwahori
end
end
section
open scoped Classical NumberField Matrix
open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori
namespace IwahoriOpenCompact
open UnitarySimilitudeShimura
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AdConj k} {w : Pl k}

theorem isOpen_iwahori₃ : IsOpen ((AutomorphicRepresentationsGL.Iw w N : Subgroup (GLw w N)) : Set (GLw w N)) := by
  rw [IwahoriSubgroupComparison.iwahori_eq_iwahoriSubgroupGL]; exact IwahoriSubgroupCompactOpen.isOpen_iwahoriSubgroupGL

theorem isCompact_iwahori₃ : IsCompact ((AutomorphicRepresentationsGL.Iw w N : Subgroup (GLw w N)) : Set (GLw w N)) := by
  rw [IwahoriSubgroupComparison.iwahori_eq_iwahoriSubgroupGL]; exact IwahoriSubgroupCompactOpen.isCompact_iwahoriSubgroupGL

theorem iPoly_of_comp (hw : conjPlace k w ≠ w) (ψ : Spl B N w) {π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → Fin 1 → ℂ)}
    {σ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin N) w)} (hσ : DefiniteUnitaryGroup.Comp (tr1 (FiniteAdelicUnitaryGroup₄ B C)) π ψ σ) {α : Fin N → ℂ} (hα : NonPolarizableAndCovers.HasIwahoriEigenvector σ α) :
    EichlerShimuraIwahori.J.HasIwahoriRefinement C (tr1 _) π ψ α := by
  obtain ⟨j, Jj⟩ := HeckeEigenvectors.exists_isLocalSection (B := B) (C := C) (N := N) hw ψ
  obtain ⟨g, φ, φ0, hφπ, hφ⟩ := hσ
  obtain ⟨hα0, y, y0, hyfix, hy⟩ := hα
  have hφj : ∀ (x : GLw w N) z, φ (σ.π x z) = act (tr1 _) (j x) (φ z) := fun x z => by
    have := hφ (j x) (Jj.gv x) z
    rwa [Jj.ii] at this
  have f0 : φ y ≠ 0 := fun e => by
    rcases g.2.2 (LinearMap.ker φ) (fun x z hz => by
      rw [LinearMap.mem_ker, hφj, LinearMap.mem_ker.1 hz, map_zero]) with e' | e'
    · exact y0 ((Submodule.eq_bot_iff _).1 e' y e)
    · exact φ0 (LinearMap.ker_eq_top.1 e')
  have fixI : ∀ x ∈ (AutomorphicRepresentationsGL.Iw w N : Subgroup (GLw w N)), σ.π x y = y := fun x hx =>
    (Representation.mem_invariants _ _).1 hyfix ⟨x, hx⟩
  refine ⟨hα0, φ y, hφπ y, f0, fun u hu => ?_, fun a ha => ?_⟩
  · rw [← HeckeEigenvectors.IsLocalSection.localSection_localComponent Jj hu.1, ← hφj]
    rw [fixI _ (by rw [IwahoriSubgroupComparison.iwahori_eq_iwahoriSubgroupGL]; exact hu.2)]
  · set t := SymplecticTransfer.tμ N w a
    have hfin := UnitarySimilitudeShimura.B1.finite_doubleCoset_of_isOpen_isCompact _ isOpen_iwahori₃ isCompact_iwahori₃ t
    set D := hfin.toFinset
    have memD : ∀ c, c ∈ D ↔ ∃ u ∈ (AutomorphicRepresentationsGL.Iw w N : Subgroup (GLw w N)), c = ((u * t : GLw w N) : GLw w N ⧸ AutomorphicRepresentationsGL.Iw w N) :=
      fun c => by simp [D]
    have outT : ∀ c ∈ D, c.out ∈ EichlerShimuraIwahori.J.IwT w N a := fun c hc => by
      obtain ⟨u, hu, rfl⟩ := (memD c).1 hc
      obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul (AutomorphicRepresentationsGL.Iw w N : Subgroup (GLw w N)) (u * t)
      rw [e, IwahoriSubgroupComparison.mem_iwahoriDoubleCoset_iff]
      refine ⟨u, by rw [← IwahoriSubgroupComparison.iwahori_eq_iwahoriSubgroupGL]; exact hu, h, by rw [← IwahoriSubgroupComparison.iwahori_eq_iwahoriSubgroupGL]; exact h.2, rfl⟩
    refine ⟨D.image fun c => j c.out, fun b hb => ?_, fun g' hg' hT => ?_, ?_⟩
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hb
      exact ⟨Jj.gv _, by rw [Jj.ii]; exact outT c hc⟩
    · obtain ⟨u, hu, u', hu', e⟩ := (IwahoriSubgroupComparison.mem_iwahoriDoubleCoset_iff a _).1 hT
      set c : GLw w N ⧸ (AutomorphicRepresentationsGL.Iw w N : Subgroup (GLw w N)) := ((splitPlaceProjection C ψ g' : GLw w N) : GLw w N ⧸ AutomorphicRepresentationsGL.Iw w N)
      have hcD : c ∈ D := by
        refine (memD c).2 ⟨u, by rw [IwahoriSubgroupComparison.iwahori_eq_iwahoriSubgroupGL]; exact hu, ?_⟩
        refine QuotientGroup.eq.2 ?_
        rw [e, show (u * SymplecticTransfer.tμ N w a * u')⁻¹ * (u * SymplecticTransfer.tμ N w a) = u'⁻¹ by group, IwahoriSubgroupComparison.iwahori_eq_iwahoriSubgroupGL]
        exact inv_mem hu'
      have key : ∀ c' : GLw w N ⧸ (AutomorphicRepresentationsGL.Iw w N : Subgroup (GLw w N)), (j c'.out)⁻¹ * g' ∈ EichlerShimuraIwahori.J.IwahoriPreimage C ψ ↔ c' = c :=
        fun c' => by
          constructor
          · intro h
            have := GlobalIwahoriHeckeFunctions.iw_mem_iwg_of_mem_IwG h
            rw [map_mul, map_inv, Jj.ii, ← IwahoriSubgroupComparison.iwahori_eq_iwahoriSubgroupGL] at this
            rw [← QuotientGroup.out_eq' c']
            exact QuotientGroup.eq.2 this
          · rintro rfl
            refine GlobalIwahoriHeckeFunctions.inv_mul_mem_globalIwahori (Jj.gv _) hg' ?_
            rw [Jj.ii, ← IwahoriSubgroupComparison.iwahori_eq_iwahoriSubgroupGL]
            exact QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
      refine ⟨j c.out, ⟨Finset.mem_image_of_mem _ hcD, (key c).2 rfl⟩, ?_⟩
      rintro b ⟨hb, h⟩
      obtain ⟨c', -, rfl⟩ := Finset.mem_image.1 hb
      rw [(key c').1 h]
    · have inj : Set.InjOn (fun c : GLw w N ⧸ (AutomorphicRepresentationsGL.Iw w N : Subgroup (GLw w N)) => j c.out) D := by
        intro c _ c' _ e
        have := congrArg (splitPlaceProjection C ψ) e
        simp only [Jj.ii] at this
        rw [← QuotientGroup.out_eq' c, ← QuotientGroup.out_eq' c', this]
      rw [Finset.sum_image inj]
      have e1 : ∀ c ∈ D, act (tr1 _) (j c.out) (φ y) = φ (σ.π c.out y) := fun c _ => (hφj _ _).symm
      rw [Finset.sum_congr rfl e1, ← map_sum, ← map_smul, ← hy a ha]
      congr 1
      unfold UnitaryBaseChange.hk
      exact (finsum_mem_eq_finite_toFinset_sum (fun c => σ.π c.out y) hfin).symm

end IwahoriOpenCompact
end EichlerShimuraIwahori
end
end
section
open scoped NumberField Classical
open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open AutomorphicComparison (Rp GLv)
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.J
def SupercuspidalNoIwahoriEigenvector : Prop := ∀ (E : Fld) [NumberField E] (w : Pl E) (N : ℕ) (ρ : Rp (GLv (Fin N) w)) (α : Fin N → ℂ),
  1 < N → AutomorphicRepresentationsGL.SC ρ → ¬ NonPolarizableAndCovers.HasIwahoriEigenvector ρ α
def LocalComponentsUnitary : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
  [StarRing B] [StarModule k B] [FiniteDimensional k B] (N : ℕ) (C : AdConj k) (S : Finset (Pl k))
  (π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → Fin 1 → ℂ)) (w : Pl k) (ψ : Spl B N w) (σ : Rp (GLv (Fin N) w)),
  UnitaryLift.Unr k → Odd N → 1 < N → Datum B N C S → conjPlace k w ≠ w → Const (RationalPoints B C) (UnitarySimilitudeShimura.tr1 _) π → Comp (UnitarySimilitudeShimura.tr1 _) π ψ σ →
  LocalHarmonicAnalysis.IsUnitarizableSmooth σ.π
def IwahoriEigenvaluesQIntegral : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
  [StarRing B] [StarModule k B] [FiniteDimensional k B] (N : ℕ) (C : AdConj k) (S : Finset (Pl k))
  (π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → Fin 1 → ℂ)) (w : Pl k) (ψ : Spl B N w) (α : Fin N → ℂ),
  UnitaryLift.Unr k → Odd N → 1 < N → Datum B N C S → Const (RationalPoints B C) (UnitarySimilitudeShimura.tr1 _) π → conjPlace k w ≠ w →
  HasIwahoriRefinement C (UnitarySimilitudeShimura.tr1 _) π ψ α → ∀ j ≤ N, ∃ c : ℕ,
    IsIntegral ℤ ((UnitarySimilitudeShimura.qw w : ℂ) ^ c / NonPolarizableAndCovers.refinementEigenvalue w α (fun i : Fin N => if (i : ℕ) < j then 0 else -1))
def OddRankIwahoriOfUnitaryRefinement : Prop := UnitaryRefinementIwahoriRelation → NonPolarizableAndCovers.IwahoriRefinements → RefinementsAsMultisets → SupercuspidalNoIwahoriEigenvector → LocalComponentsUnitary → IwahoriEigenvaluesQIntegral → IwahoriRelationWeightZeroOddRank
end EichlerShimuraIwahori.J
end
end
section
open scoped NumberField Classical
open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori
namespace IwahoriLocalDataComparison
open UnitarySimilitudeShimura
variable {k : Fld} [NumberField k] {w : Pl k} {N : ℕ}

theorem uev_add_eq_mul (w : Pl k) (α : Fin N → ℂ) (hα : ∀ i, α i ≠ 0) (a b : Fin N → ℤ) :
    NonPolarizableAndCovers.refinementEigenvalue w α (a + b) = NonPolarizableAndCovers.refinementEigenvalue w α a * NonPolarizableAndCovers.refinementEigenvalue w α b := by
  have hq : ((SymplecticTransfer.qv w : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < SymplecticTransfer.qv w := SymplecticTransfer.residueCard_pos₃ w
    exact_mod_cast this.ne'
  unfold NonPolarizableAndCovers.refinementEigenvalue
  simp only [Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib, Complex.cpow_add _ _ hq]
  rw [show (∏ i, α i ^ (a i + b i)) = (∏ i, α i ^ a i) * ∏ i, α i ^ b i by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ => zpow_add₀ (hα i) _ _]
  ring

def initialOneExponents (N j : ℕ) : Fin N → ℤ := fun i => if (i : ℕ) < j then 1 else 0

theorem tailNegOneExponents_add_one (N j : ℕ) : IwahoriDominantCocharacters.tailNegOneExponents N j + (fun _ => 1) = initialOneExponents N j := by
  funext i; simp only [Pi.add_apply, IwahoriDominantCocharacters.tailNegOneExponents, initialOneExponents]; split_ifs <;> norm_num

theorem antitone_initialOneExponents (N j : ℕ) : Antitone (initialOneExponents N j) := by
  intro i i' h
  have h' : (i : ℕ) ≤ i' := h
  simp only [initialOneExponents]; split_ifs <;> omega

theorem one_anti (N : ℕ) : Antitone (fun _ : Fin N => (1 : ℤ)) := fun _ _ _ => le_refl _

theorem iwahoriSubgroup_eq (w : Pl k) (N : ℕ) : EichlerShimuraIwahori.IwahoriHeckeStatements.iwahoriSubgroup (Classicality.LocalDataIwahori.ld (F := k) w) N = IwahoriSubgroupCompactOpen.iwahoriSubgroupGL w N := by
  rw [Classicality.LocalDataIwahori.iwahoriSubgroup_eq]; exact IwahoriSubgroupComparison.iwahori_eq_iwahoriSubgroupGL

theorem lamD_eq (w : Pl k) (N j : ℕ) :
    EichlerShimuraIwahori.IwahoriHeckeStatements.uniformizerCocharacter (Classicality.LocalDataIwahori.ld (F := k) w) N j = SymplecticTransfer.tμ N w (initialOneExponents N j) := by
  apply Units.ext
  show Matrix.diagonal (fun a : Fin N => ((if (a : ℕ) < j then (Classicality.LocalDataIwahori.ld (F := k) w).ϖ else 1 :
    (AdelicSymplecticBasics.Fv k w)ˣ) : AdelicSymplecticBasics.Fv k w)) = (SymplecticTransfer.tμ N w (initialOneExponents N j) : Matrix (Fin N) (Fin N) (AdelicSymplecticBasics.Fv k w))
  rw [SymplecticTransfer.tμ, SymplecticTransfer.diagonalGL_val]
  congr 1
  funext i
  simp only [initialOneExponents]
  split_ifs <;> simp [Classicality.LocalDataIwahori.ld]

end IwahoriLocalDataComparison
end EichlerShimuraIwahori
end
end
section
open scoped NumberField Classical
open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori
namespace IwahoriEigenvalueIntegralityBound
open UnitarySimilitudeShimura Hk LocalHeckeLift

theorem ev_trans {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
    [StarModule k B] {C : AdConj k} (g : FiniteAdelicUnitaryGroup₄ B C) (f : FiniteAdelicUnitaryGroup₄ B C → Fin 1 → ℂ) (x : FiniteAdelicUnitaryGroup₄ B C) :
    act (tr1 _) g f x 0 = f (x * g) 0 := by
  have := congrFun (HeckeEigenvectors.evalZero_act_trivial g f) x
  simpa [HeckeEigenvectors.ev0, HeckeEigenvectors.rightTranslation_apply₈] using this

theorem hecke_smul_unit_kernel {Γ : Type} [Group Γ] {H : Subgroup Γ} {V : Type} [AddCommGroup V] [Module ℂ V]
    {ρ : Γ →* Module.End ℂ V} {x : V} (hx : x ∈ subgroupFixedVectors H ρ) (c : ℤ) :
    hk H ρ (c • EichlerShimuraIwahori.IwahoriHeckeStatements.doubleCosetIndicator₃ (A := ℤ) H 1) x = (c : ℂ) • x := by
  have hv : ∀ g, (c • EichlerShimuraIwahori.IwahoriHeckeStatements.doubleCosetIndicator₃ (A := ℤ) H 1) g = if g ∈ H then c else 0 := fun g => by
    simp only [Pi.smul_apply, EichlerShimuraIwahori.IwahoriHeckeStatements.doubleCosetIndicator₃, smul_eq_mul, mul_one]
    by_cases hg : g ∈ H
    · rw [if_pos ⟨g, hg, 1, one_mem _, by simp⟩, if_pos hg, mul_one]
    · rw [if_neg (fun ⟨a, ha, b, hb, e⟩ => hg (by rw [e]; simpa using mul_mem ha hb)), if_neg hg, mul_zero]
  rw [hk_apply_eq_sum_of_support_subset _ {((1 : Γ) : Γ ⧸ H)} (fun δ hδ => by
    rw [hv, if_neg]
    intro h
    exact hδ (Finset.mem_singleton.2 (by
      rw [← QuotientGroup.out_eq' δ]; exact QuotientGroup.eq.2 (by simpa using inv_mem h))))]
  rw [Finset.sum_singleton]
  obtain ⟨h, hh, e⟩ := HeckeEigenvectors.out_mk (K := H) (1 : Γ)
  rw [e, one_mul, hv, if_pos hh, mem_subgroupFixedVectors₂.1 hx h hh, ← Int.cast_smul_eq_zsmul ℂ]

theorem hFn_of_goodK {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] {H : Subgroup Γ}
    (ho : IsOpen (H : Set Γ)) (hc : IsCompact (H : Set Γ)) {V : Γ → ℤ} (hV : EichlerShimuraIwahori.IwahoriHeckeStatements.GoodK H V) : HFn H V := by
  refine ⟨fun a ha g => ⟨?_, ?_⟩, ?_⟩
  · have := hV.1 a ha 1 (one_mem _) g; rwa [mul_one] at this
  · have := hV.1 1 (one_mem _) a ha g; rwa [one_mul] at this
  · obtain ⟨S, hS⟩ := hV.2
    refine (Set.Finite.biUnion S.finite_toSet fun s _ => UnitarySimilitudeShimura.B1.finite_doubleCoset_of_isOpen_isCompact H ho hc s).subset fun δ hδ => ?_
    obtain ⟨s, hs, a, ha, b, hb, e⟩ := hS δ.out hδ
    simp only [Set.mem_iUnion]
    refine ⟨s, hs, a, ha, ?_⟩
    rw [← QuotientGroup.out_eq' δ, e]
    exact QuotientGroup.eq.2 (by simpa [mul_assoc] using hb)

theorem qw_eq_absNorm {k : Fld} [NumberField k] (w : Pl k) : qw w = Ideal.absNorm w.asIdeal := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]; rfl

theorem iwahoriEigenvaluesQIntegral_of_quasiInverse (hI : EichlerShimuraIwahori.IwahoriHeckeStatements.IwahoriHeckeIntegralQuasiInverse) : J.IwahoriEigenvaluesQIntegral := by
  intro k _ _ B _ _ _ _ _ N C S π w ψ α hU hO h1 hD hc hw hIP j hj
  obtain ⟨hα, f, hf, f0, hKw, hE⟩ := hIP
  obtain ⟨jm, Jj⟩ := HeckeEigenvectors.exists_isLocalSection (B := B) (C := C) (N := N) hw ψ
  obtain ⟨hΔ, h0 | ⟨V, hVo, hVc, hfix⟩⟩ := UnitarySimilitudeShimura.Ex.form_left_invariant_and_smooth (hc.1 hf)
  · exact absurd h0 f0
  set K := HeckeEigenvectors.lev (splitPlaceProjection C ψ) jm Jj.ii Jj.comm (IwahoriSubgroupCompactOpen.iwahoriSubgroupGL w N) V with hKdef
  have ko : IsOpen (K : Set (FiniteAdelicUnitaryGroup₄ B C)) := HeckeEigenvectors.lev_open (HeckeEigenvectors.continuous_localComponent₆ ψ) Jj.cont IwahoriSubgroupCompactOpen.isOpen_iwahoriSubgroupGL hVo
  have kc : IsCompact (K : Set (FiniteAdelicUnitaryGroup₄ B C)) := HeckeEigenvectors.lev_cpt (HeckeEigenvectors.continuous_localComponent₆ ψ) Jj.cont IwahoriSubgroupCompactOpen.isCompact_iwahoriSubgroupGL hVc
  obtain ⟨⟨X, hX⟩, -⟩ := HeckeEigenvectors.finite_doubleCosets_and_stabilizers hD (by omega) ko kc
  set F : FiniteAdelicUnitaryGroup₄ B C → ℂ := fun x => f x 0 with hF
  have hΔF : ∀ γ ∈ RationalPoints B C, ∀ x, F (γ * x) = F x := fun γ hγ x => by simp only [F, hΔ γ hγ x]
  have hiw : ∀ g ∈ IwahoriSubgroupCompactOpen.iwahoriSubgroupGL w N, ∀ x, F (x * jm g) = F x := fun g hg x => by
    simp only [F]; rw [← ev_trans (jm g) f x, hKw _ (GlobalIwahoriHeckeFunctions.map_mem_globalIwahori Jj hg)]
  have hKF : ∀ b ∈ K, ∀ x, F (x * b) = F x := fun b hb x => by
    have e : b = jm (splitPlaceProjection C ψ b) * ((jm (splitPlaceProjection C ψ b))⁻¹ * b) := by group
    rw [e, ← mul_assoc]
    simp only [F]; rw [hfix _ hb.2]
    exact hiw _ hb.1 x
  have F0 : F ≠ 0 := by
    obtain ⟨x, hx⟩ := Function.ne_iff.1 f0
    refine Function.ne_iff.2 ⟨x, fun e => hx (funext fun i => ?_)⟩
    rw [Subsingleton.elim i 0]; exact e
  have sumE : ∀ (a : Fin N → ℤ), Antitone a → ∃ (J : Finset (FiniteAdelicUnitaryGroup₄ B C)), GlobalIwahoriHeckeFunctions.IsIwahoriCosetRepresentatives ψ (EichlerShimuraIwahori.J.IwT w N a) J ∧
      ∀ x, ∑ b ∈ J, ((1 : ℤ) : ℂ) * F (x * b) = NonPolarizableAndCovers.refinementEigenvalue w α a * F x := fun a ha => by
    obtain ⟨J, h1, h2, hs⟩ := hE a ha
    refine ⟨J, ⟨h1, h2⟩, fun x => ?_⟩
    have := congrFun (congrFun hs x) 0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    simp only [Int.cast_one, one_mul, F, ← this]
    exact Finset.sum_congr rfl fun b _ => (ev_trans b f x).symm
  obtain ⟨J1, -, s1⟩ := sumE _ (IwahoriLocalDataComparison.one_anti N)
  have i1 := IntegralHeckeEigenvalues.int_eig hX hΔF hKF F0 J1 id (fun _ => 1) _ s1
  obtain ⟨Vk, gV, hV⟩ := hI (AdelicSymplecticBasics.Fv k w) (Classicality.LocalDataIwahori.ld (F := k) w) N j hj
  obtain ⟨-, hcnv⟩ := hV ℤ
  rw [IwahoriLocalDataComparison.iwahoriSubgroup_eq] at gV
  rw [IwahoriLocalDataComparison.iwahoriSubgroup_eq, IwahoriLocalDataComparison.lamD_eq] at hcnv
  set ρ : GLw w N →* Module.End ℂ (FiniteAdelicUnitaryGroup₄ B C → Fin 1 → ℂ) := (act (tr1 (FiniteAdelicUnitaryGroup₄ B C))).comp jm with hρ
  have hfρ : f ∈ subgroupFixedVectors (IwahoriSubgroupCompactOpen.iwahoriSubgroupGL w N) ρ := mem_subgroupFixedVectors₂.2 fun g hg => hKw _ (GlobalIwahoriHeckeFunctions.map_mem_globalIwahori Jj hg)
  set t := SymplecticTransfer.tμ N w (IwahoriLocalDataComparison.initialOneExponents N j) with ht
  set D : GLw w N → ℤ := EichlerShimuraIwahori.IwahoriHeckeStatements.doubleCosetIndicator₃ (A := ℤ) (IwahoriSubgroupCompactOpen.iwahoriSubgroupGL w N) t with hDdef
  obtain ⟨J', h1', h2', hs'⟩ := hE _ (IwahoriLocalDataComparison.antitone_initialOneExponents N j)
  have hA : ∀ g, D g = if g ∈ EichlerShimuraIwahori.J.IwT w N (IwahoriLocalDataComparison.initialOneExponents N j) then 1 else 0 := fun g =>
    if_congr (IwahoriSubgroupComparison.mem_iwahoriDoubleCoset_iff _ g).symm rfl rfl
  have hl : ∀ x ∈ IwahoriSubgroupCompactOpen.iwahoriSubgroupGL w N, ∀ g, x * g ∈ EichlerShimuraIwahori.J.IwT w N (IwahoriLocalDataComparison.initialOneExponents N j) ↔ g ∈ EichlerShimuraIwahori.J.IwT w N (IwahoriLocalDataComparison.initialOneExponents N j) :=
    fun x hx g => by
      rw [IwahoriSubgroupComparison.mem_iwahoriDoubleCoset_iff, IwahoriSubgroupComparison.mem_iwahoriDoubleCoset_iff]
      constructor
      · rintro ⟨u, hu, u', hu', e⟩
        exact ⟨x⁻¹ * u, mul_mem (inv_mem hx) hu, u', hu', by rw [mul_assoc, mul_assoc, ← mul_assoc u, ← e]; group⟩
      · rintro ⟨u, hu, u', hu', e⟩
        exact ⟨x * u, mul_mem hx hu, u', hu', by rw [e]; group⟩
  have hr : ∀ x ∈ IwahoriSubgroupCompactOpen.iwahoriSubgroupGL w N, ∀ g, g * x ∈ EichlerShimuraIwahori.J.IwT w N (IwahoriLocalDataComparison.initialOneExponents N j) ↔ g ∈ EichlerShimuraIwahori.J.IwT w N (IwahoriLocalDataComparison.initialOneExponents N j) :=
    fun x hx g => by
      rw [IwahoriSubgroupComparison.mem_iwahoriDoubleCoset_iff, IwahoriSubgroupComparison.mem_iwahoriDoubleCoset_iff]
      constructor
      · rintro ⟨u, hu, u', hu', e⟩
        exact ⟨u, hu, u' * x⁻¹, mul_mem hu' (inv_mem hx), by rw [← mul_assoc, ← e]; group⟩
      · rintro ⟨u, hu, u', hu', e⟩
        exact ⟨u, hu, u' * x, mul_mem hu' hx, by rw [e]; group⟩
  have hDi : D = (EichlerShimuraIwahori.J.IwT w N (IwahoriLocalDataComparison.initialOneExponents N j)).indicator 1 := funext fun g => by
    rw [hA]; simp [Set.indicator]
  have hD : HFn (IwahoriSubgroupCompactOpen.iwahoriSubgroupGL w N) D := by rw [hDi]; exact GlobalIwahoriHeckeFunctions.heckeFunction_indicator₂ Jj hl hr ⟨h1', h2'⟩
  have hUf : hk (IwahoriSubgroupCompactOpen.iwahoriSubgroupGL w N) ρ D f = NonPolarizableAndCovers.refinementEigenvalue w α (IwahoriLocalDataComparison.initialOneExponents N j) • f := by
    rw [← GlobalIwahoriHeckeFunctions.sum_representatives_eq_iwahoriHecke Jj hD hA ⟨h1', h2'⟩ hfρ]; exact hs'
  have hVf : HFn (IwahoriSubgroupCompactOpen.iwahoriSubgroupGL w N) Vk := hFn_of_goodK IwahoriSubgroupCompactOpen.isOpen_iwahoriSubgroupGL IwahoriSubgroupCompactOpen.isCompact_iwahoriSubgroupGL gV
  have hconv : conv (IwahoriSubgroupCompactOpen.iwahoriSubgroupGL w N) Vk D = ((qw w : ℤ) ^ (j * (N - j))) • EichlerShimuraIwahori.IwahoriHeckeStatements.doubleCosetIndicator₃ (A := ℤ) (IwahoriSubgroupCompactOpen.iwahoriSubgroupGL w N) 1 := by
    have e := hcnv
    simp only [Int.cast_id] at e
    rw [qw_eq_absNorm]
    exact e
  have hne : ∀ a, NonPolarizableAndCovers.refinementEigenvalue w α a ≠ 0 := fun a => mul_ne_zero
    (fun h => HeckeUEigenvalueIntegrality.residueCard_complex_ne_zero w ((Complex.cpow_eq_zero_iff _ _).1 h).1)
    (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hα i))
  have hVeig : hk (IwahoriSubgroupCompactOpen.iwahoriSubgroupGL w N) ρ Vk f =
      (((qw w : ℂ) ^ (j * (N - j))) / NonPolarizableAndCovers.refinementEigenvalue w α (IwahoriLocalDataComparison.initialOneExponents N j)) • f := by
    have e := Hk.heckeOperator_conv hVf hD hfρ
    rw [hconv, hecke_smul_unit_kernel hfρ, hUf, map_smul] at e
    have e2 := congrArg (fun x => (NonPolarizableAndCovers.refinementEigenvalue w α (IwahoriLocalDataComparison.initialOneExponents N j))⁻¹ • x) e
    simp only [smul_smul, inv_mul_cancel₀ (hne _), one_smul] at e2
    rw [← e2]
    push_cast
    rw [div_eq_inv_mul]
  have i2 : IsIntegral ℤ (((qw w : ℂ) ^ (j * (N - j))) / NonPolarizableAndCovers.refinementEigenvalue w α (IwahoriLocalDataComparison.initialOneExponents N j)) := by
    refine IntegralHeckeEigenvalues.int_eig hX hΔF hKF F0 (sup hVf) (fun δ => jm δ.out) (fun δ => Vk δ.out) _ fun x => ?_
    have e := congrFun (congrFun hVeig x) 0
    rw [hk_eq hVf, LinearMap.sum_apply] at e
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at e
    simp only [F, ← e]
    refine Finset.sum_congr rfl fun δ _ => ?_
    rw [LinearMap.smul_apply, Pi.smul_apply, Pi.smul_apply, zsmul_eq_mul, hρ, MonoidHom.comp_apply, ev_trans]
  refine ⟨j * (N - j), ?_⟩
  have eq : ((qw w : ℂ) ^ (j * (N - j))) / NonPolarizableAndCovers.refinementEigenvalue w α (fun i : Fin N => if (i : ℕ) < j then 0 else -1) =
      NonPolarizableAndCovers.refinementEigenvalue w α (fun _ => 1) * (((qw w : ℂ) ^ (j * (N - j))) / NonPolarizableAndCovers.refinementEigenvalue w α (IwahoriLocalDataComparison.initialOneExponents N j)) := by
    rw [← IwahoriLocalDataComparison.tailNegOneExponents_add_one, IwahoriLocalDataComparison.uev_add_eq_mul w α hα]
    have h1 := hne (IwahoriDominantCocharacters.tailNegOneExponents N j)
    have h2 := hne (fun _ => 1)
    change _ / NonPolarizableAndCovers.refinementEigenvalue w α (IwahoriDominantCocharacters.tailNegOneExponents N j) = _
    field_simp
  rw [eq]
  exact i1.mul i2

end IwahoriEigenvalueIntegralityBound
end EichlerShimuraIwahori

namespace EichlerShimuraIwahori.J
def OddRankIwahoriOfQuasiInverse : Prop := UnitaryRefinementIwahoriRelation → NonPolarizableAndCovers.IwahoriRefinements → RefinementsAsMultisets → LocalComponentsUnitary → EichlerShimuraIwahori.IwahoriHeckeStatements.IwahoriHeckeIntegralQuasiInverse → IwahoriRelationWeightZeroOddRank
end EichlerShimuraIwahori.J
end
end
section
open scoped Classical NumberField
open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori
namespace LocalComponentUnitarity
open UnitarySimilitudeShimura

theorem locUz : J.LocalComponentsUnitary := by
  intro k _ _ B _ _ _ _ _ N C S π w ψ σ hU hO h1 hD hw hc hσ
  obtain ⟨jm, Jj⟩ := HeckeEigenvectors.exists_isLocalSection (B := B) (C := C) (N := N) hw ψ
  obtain ⟨g, φ, φ0, hφπ, hφ⟩ := hσ
  have hφj : ∀ (x : GLw w N) z, φ (σ.π x z) = act (tr1 _) (jm x) (φ z) := fun x z => by
    have := hφ (jm x) (Jj.gv x) z
    rwa [Jj.ii] at this
  have ker0 : LinearMap.ker φ = ⊥ := by
    rcases g.2.2 (LinearMap.ker φ) (fun x z hz => by
      rw [LinearMap.mem_ker, hφj, LinearMap.mem_ker.1 hz, map_zero]) with e' | e'
    · exact e'
    · exact absurd (LinearMap.ker_eq_top.1 e') φ0
  set φ' : σ.Y →ₗ[ℂ] (FiniteAdelicUnitaryGroup₄ B C → ℂ) := (HeckeEigenvectors.ev0 (FiniteAdelicUnitaryGroup₄ B C)).toLinearMap ∘ₗ φ with hφ'
  have inj : Function.Injective φ' := by
    intro a b e
    have := (HeckeEigenvectors.ev0 (FiniteAdelicUnitaryGroup₄ B C)).injective e
    exact LinearMap.ker_eq_bot.1 ker0 this
  have hl : ∀ y, InvariantHermitianPositivity.IsLeftSubgroupInvariant (RationalPoints B C) (φ' y) := fun y γ hγ x => by
    show φ y (γ * x) 0 = φ y x 0
    rw [(UnitarySimilitudeShimura.Ex.form_left_invariant_and_smooth (hc.1 (hφπ y))).1 γ hγ x]
  obtain ⟨V₀, hV₀o, hV₀c⟩ := HeckeEigenvectors.ex_V hc.1 hc.2.1
  have hr : ∀ y, ∃ K : Subgroup (FiniteAdelicUnitaryGroup₄ B C), AutomorphicInnerProductUnitarity.IsOpenCompact K ∧ InvariantHermitianPositivity.IsRightSubgroupInvariant K (φ' y) := fun y => by
    rcases (UnitarySimilitudeShimura.Ex.form_left_invariant_and_smooth (hc.1 (hφπ y))).2 with h0 | ⟨V, hVo, hVc, hV⟩
    · refine ⟨V₀, ⟨hV₀o, hV₀c⟩, fun u _ x => ?_⟩
      simp [φ', HeckeEigenvectors.ev0, h0]
    · refine ⟨V, ⟨hVo, hVc⟩, fun u hu x => ?_⟩
      show φ y (x * u) 0 = φ y x 0
      rw [hV u hu x]
  have hdom : ∀ K : Subgroup (FiniteAdelicUnitaryGroup₄ B C), AutomorphicInnerProductUnitarity.IsOpenCompact K → ∃ S' : Finset (FiniteAdelicUnitaryGroup₄ B C ⧸ K), HeckeEigenvectors.Dom (RationalPoints B C) S' := by
    intro K hK
    obtain ⟨⟨X, hX⟩, hs⟩ := HeckeEigenvectors.finite_doubleCosets_and_stabilizers hD (by omega) hK.1 hK.2
    exact ⟨_, HeckeEigenvectors.dom_of hX hs⟩
  have heq : ∀ h y, φ' (σ.π h y) = fun z => φ' y (z * jm h) := fun h y => by
    simp only [φ', LinearMap.comp_apply, LinearEquiv.coe_coe, hφj]
    rw [HeckeEigenvectors.evalZero_act_trivial]
    rfl
  exact AutomorphicInnerProductUnitarity.unitz_of hdom φ' hr hl inj σ.π jm heq

end LocalComponentUnitarity
end EichlerShimuraIwahori

namespace EichlerShimuraIwahori.J
def OddRankIwahoriOfRefinementRelation : Prop := UnitaryRefinementIwahoriRelation → NonPolarizableAndCovers.IwahoriRefinements → RefinementsAsMultisets → IwahoriRelationWeightZeroOddRank
end EichlerShimuraIwahori.J
end
end
