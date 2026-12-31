import Gln.Functoriality.SmallRank.AutomorphicForms.MaassForms.HeckeEigenvalueBound
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.DedekindDomains.CompletionIntegersAdicComplete
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DegreeConcentration.SplitComponents
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.UnipotentElements
import Gln.Reciprocity.RegularWeight.Families.PatchedFunctor.Defs
import Gln.Reciprocity.RegularWeight.PadicGroups.SupercuspidalTypes.Statements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryLevels.FiniteQuotientContinuity
import Gln.Reciprocity.RegularWeight.Adeles.UnitaryGroup.FixedPoints
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.GlobalData
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.LevelIdeal
section
open IsDedekindDomain NumberField
open AdelicSymplecticBasics (Pl Fv)
noncomputable section
namespace IntegralDuality
namespace CompletedIntegersAdicComplete

theorem isAdicComplete_of_pow_le₂ {R : Type} [CommRing R] {I J : Ideal R} (hc : IsAdicComplete J R) (hIJ : I ≤ J) (e : ℕ)
    (he : J ^ (e + 1) ≤ I) : IsAdicComplete I R := by
  have mono : ∀ n, (I ^ n • ⊤ : Submodule R R) ≤ J ^ n • ⊤ := fun n =>
    Submodule.smul_mono_left (Ideal.pow_right_mono hIJ n)
  have deep : ∀ n, (J ^ ((e + 1) * n) • ⊤ : Submodule R R) ≤ I ^ n • ⊤ := fun n => by
    rw [pow_mul]; exact Submodule.smul_mono_left (Ideal.pow_right_mono he n)
  refine { toIsHausdorff := ?_, toIsPrecomplete := ?_ }
  · rw [isHausdorff_iff]
    intro x hx
    exact (isHausdorff_iff.1 hc.toIsHausdorff) x fun n => (hx n).mono (mono n)
  · rw [isPrecomplete_iff]
    intro f hf
    obtain ⟨L, hL⟩ := (isPrecomplete_iff.1 hc.toIsPrecomplete) f fun {m n} h => (hf h).mono (mono m)
    refine ⟨L, fun n => ?_⟩
    have h1 : f n ≡ f ((e + 1) * n) [SMOD (I ^ n • ⊤ : Submodule R R)] := hf (Nat.le_mul_of_pos_left n (Nat.succ_pos e))
    exact h1.trans ((hL ((e + 1) * n)).mono (deep n))

variable {L : Type} [Field L] [NumberField L]

theorem isAdicComplete_adicCompletionIntegers₂ (w : Pl L) (l : ℕ) (hl : (l : 𝓞 L) ∈ w.asIdeal) (h0 : l ≠ 0) :
    IsAdicComplete (Ideal.span {(l : w.adicCompletionIntegers L)}) (w.adicCompletionIntegers L) := by
  have hc := HeightOneSpectrum.isAdicComplete_adicCompletionIntegers (R := 𝓞 L) L w
  have hne : (l : w.adicCompletionIntegers L) ≠ 0 := fun h => by
    have : ((l : w.adicCompletionIntegers L) : Fv L w) = 0 := by rw [h]; rfl
    simp [h0] at this
  have hnu : (l : w.adicCompletionIntegers L) ∈ IsLocalRing.maximalIdeal (w.adicCompletionIntegers L) := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have h1 := (MaassForm.norm_nat_lt w l).2 hl
    obtain ⟨u, hu⟩ := hu
    have hm : ‖((u⁻¹ : (w.adicCompletionIntegers L)ˣ) : Fv L w)‖ ≤ 1 := (SymplecticTransfer.mem_int_iff _).1 (u⁻¹ : (w.adicCompletionIntegers L)ˣ).1.2
    have hp : ((u : w.adicCompletionIntegers L) : Fv L w) * ((u⁻¹ : (w.adicCompletionIntegers L)ˣ) : Fv L w) = 1 := by
      rw [← Subring.coe_mul]; simp
    rw [hu] at hp
    have : ‖((l : w.adicCompletionIntegers L) : Fv L w)‖ = ‖(l : Fv L w)‖ := by simp
    have h2 := congrArg norm hp
    rw [norm_mul, norm_one, this] at h2
    nlinarith [norm_nonneg ((u⁻¹ : (w.adicCompletionIntegers L)ˣ) : Fv L w), norm_nonneg (l : Fv L w)]
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (w.adicCompletionIntegers L)
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hne hϖ
  have hmax : IsLocalRing.maximalIdeal (w.adicCompletionIntegers L) = Ideal.span {ϖ} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ
  have hI : Ideal.span {(l : w.adicCompletionIntegers L)} = Ideal.span {ϖ ^ n} := by
    rw [hu, Ideal.span_singleton_mul_left_unit u.isUnit]
  have hn : n ≠ 0 := by
    rintro rfl
    rw [hu, pow_zero, mul_one] at hnu
    exact (IsLocalRing.mem_maximalIdeal _).1 hnu u.isUnit
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  refine isAdicComplete_of_pow_le₂ hc ?_ e ?_
  · rw [Ideal.span_le, Set.singleton_subset_iff]; exact hnu
  · rw [hI, hmax, Ideal.span_singleton_pow]

end CompletedIntegersAdicComplete
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ ix4)
set_option linter.unusedSectionVars false
namespace CompletedIntegersAdicComplete
variable [Rank] {E : Fld} [NumberField E] [IsCMField E] {w : Pl E}

theorem congruence_conjPlace_inv {m : ℕ} {x : UUa E} (h : SymplecticTransfer.Cong w m (unitaryLocalComponent w x).val) : SymplecticTransfer.Cong (cP w) m (unitaryLocalComponent (cP w) x⁻¹).val :=
  fun c d => by
  obtain ⟨a, rfl⟩ := ix4.surjective c
  obtain ⟨b, rfl⟩ := ix4.surjective d
  have hh := h (ix4 b.swap) (ix4 a.swap)
  rw [Matrix.sub_apply, AutomorphicCohomology.SplitPairComponents.cmp_val] at hh
  rw [Matrix.sub_apply, AutomorphicCohomology.SplitPairComponents.cmp_val, AutomorphicCohomology.SplitPairComponents.inv_val, AutomorphicCohomology.SplitPairComponents.ev_star]
  have e : (b.swap = a.swap) ↔ a = b := by
    rw [(Function.LeftInverse.injective Sum.swap_leftInverse).eq_iff, eq_comm]
  have e1 : (1 : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv E (cP w))) (ix4 a) (ix4 b) =
      DefiniteUnitaryGroup.cw (UnitaryLift.cA E) rfl ((1 : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv E w)) (ix4 b.swap) (ix4 a.swap)) := by
    simp only [Matrix.one_apply, ix4.injective.eq_iff, e]
    split_ifs <;> simp
  rw [e1, ← map_sub]
  exact (WeightedShifting.ConjugateApproximation.norm_le_iff_of_valuation_eq _ (DefiniteUnitaryGroup.cw (UnitaryLift.cA E) rfl _) (DefiniteUnitaryGroup.valuation_localConj (UnitaryLift.cA E) rfl _).symm m).1 hh

theorem cmpUU_conj_mem_km {m : ℕ} {x : UUa E} (h : unitaryLocalComponent w x ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) m) :
    unitaryLocalComponent (cP w) x ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ (cP w) (2 * Rank.r) m := by
  rw [WeightedShifting.LeviSectionEntries.mem_principalCongruence_iff_cong] at h ⊢
  have h2 : SymplecticTransfer.Cong w m (unitaryLocalComponent w x⁻¹).val := by rw [map_inv]; exact h.2
  have a1 := congruence_conjPlace_inv h2
  rw [inv_inv] at a1
  refine ⟨a1, ?_⟩
  rw [← map_inv]; exact congruence_conjPlace_inv h.1

theorem mem_prod {J : ∀ u : Pl E, Subgroup (GL (Fin (2 * Rank.r)) (Fv E u))} {m : ℕ} {j} (hj : IsLocalUnitaryEmbedding w j)
    (h1 : UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) m ≤ J w) (h2 : UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ (cP w) (2 * Rank.r) m ≤ J (cP w)) {g}
    (hg : g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) m) : j g ∈ unitaryProductLevel₂ J :=
  Subgroup.mem_iInf.2 fun t => by
    show unitaryLocalComponent t (j g) ∈ J t
    by_cases e : t = w
    · subst e; rw [hj.self]; exact h1 hg
    by_cases e' : t = cP w
    · subst e'
      exact h2 (cmpUU_conj_mem_km (by rw [hj.self]; exact hg))
    rw [hj.other g t e e']; exact one_mem _

section ker
variable {J : ∀ u : Pl E, Subgroup (GL (Fin (2 * Rank.r)) (Fv E u))} {G : Type} [Group G] [Finite G]
  (φ : unitaryProductLevel₂ J →* G) {j : GL (Fin (2 * Rank.r)) (Fv E w) →* UUa E} {A : Subgroup (GL (Fin (2 * Rank.r)) (Fv E w))}
  (hA : ∀ g ∈ A, j g ∈ unitaryProductLevel₂ J)

def restrictedLevelHom : A →* G := φ.comp (MonoidHom.codRestrict (j.comp A.subtype) _ fun g => hA g.1 g.2)
def restrictedLevelKernel : Subgroup (GL (Fin (2 * Rank.r)) (Fv E w)) := (restrictedLevelHom φ hA).ker.map A.subtype

theorem restrictedLevelKernel_le : restrictedLevelKernel φ hA ≤ A := by
  rintro _ ⟨a, -, rfl⟩; exact a.2

theorem map_eq_one_of_mem_restrictedLevelKernel {g} (hg : g ∈ restrictedLevelKernel φ hA) : ∃ h : j g ∈ unitaryProductLevel₂ J, φ ⟨j g, h⟩ = 1 := by
  obtain ⟨a, ha, rfl⟩ := hg
  exact ⟨hA a.1 a.2, ha⟩

theorem restrictedLevelKernel_relIndex_ne_zero : (restrictedLevelKernel φ hA).relIndex A ≠ 0 := by
  have e : (restrictedLevelKernel φ hA).subgroupOf A = (restrictedLevelHom φ hA).ker := by
    ext a
    rw [Subgroup.mem_subgroupOf]
    constructor
    · rintro ⟨b, hb, e⟩
      rwa [← Subtype.ext e]
    · intro h; exact ⟨a, h, rfl⟩
  rw [Subgroup.relIndex, e]
  exact Subgroup.FiniteIndex.index_ne_zero

end ker
end CompletedIntegersAdicComplete
open NumberField IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
set_option linter.unusedSectionVars false
namespace CompletedIntegersAdicComplete
variable {L : Fld} [NumberField L] {w : Pl L} {N : ℕ}

def integralGLInclusion (w : Pl L) (N : ℕ) : GL (Fin N) (w.adicCompletionIntegers L) →* GL (Fin N) (Fv L w) :=
  Units.map ((w.adicCompletionIntegers L).subtype.mapMatrix : Matrix (Fin N) (Fin N) _ →+* _).toMonoidHom

theorem integralGLInclusion_val (g : GL (Fin N) (w.adicCompletionIntegers L)) (i k) : (integralGLInclusion w N g).val i k = (g.val i k : Fv L w) := rfl

theorem integralGLInclusion_sub_one (g : GL (Fin N) (w.adicCompletionIntegers L)) (i k) :
    ((integralGLInclusion w N g).val - 1) i k = (((g.val - 1) i k : w.adicCompletionIntegers L) : Fv L w) := by
  rw [Matrix.sub_apply, Matrix.sub_apply, integralGLInclusion_val, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem integralGLInclusion_mem_integralGL (g : GL (Fin N) (w.adicCompletionIntegers L)) : integralGLInclusion w N g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N) := by
  refine SymplecticTransfer.mem_integralGLSubgroup.2 ⟨fun i k => (SymplecticTransfer.mem_int_iff _).1 (g.val i k).2, fun i k => ?_⟩
  rw [← map_inv, integralGLInclusion_val]
  exact (SymplecticTransfer.mem_int_iff _).1 ((g⁻¹).val i k).2

theorem exists_integralGLInclusion_eq {x : GL (Fin N) (Fv L w)} (hx : x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N)) : ∃ g, integralGLInclusion w N g = x := by
  obtain ⟨h1, h2⟩ := SymplecticTransfer.mem_integralGLSubgroup.1 hx
  let f : Matrix (Fin N) (Fin N) (w.adicCompletionIntegers L) →+* Matrix (Fin N) (Fin N) (Fv L w) :=
    (w.adicCompletionIntegers L).subtype.mapMatrix
  have finj : Function.Injective f := Matrix.map_injective Subtype.val_injective
  let P : Matrix (Fin N) (Fin N) (w.adicCompletionIntegers L) := fun i k => ⟨x.val i k, (SymplecticTransfer.mem_int_iff _).2 (h1 i k)⟩
  let Q : Matrix (Fin N) (Fin N) (w.adicCompletionIntegers L) := fun i k => ⟨(x⁻¹).val i k, (SymplecticTransfer.mem_int_iff _).2 (h2 i k)⟩
  have hP : f P = x.val := rfl
  have hQ : f Q = (x⁻¹).val := rfl
  have e1 : P * Q = 1 := finj (by rw [map_mul, map_one, hP, hQ]; exact x.mul_inv)
  have e2 : Q * P = 1 := finj (by rw [map_mul, map_one, hP, hQ]; exact x.inv_mul)
  exact ⟨⟨P, Q, e1, e2⟩, Units.ext rfl⟩

theorem dvd_of_norm {l : ℕ} (hl : (l : Fv L w) ≠ 0) (m : ℕ) (y : w.adicCompletionIntegers L)
    (h : ‖(y : Fv L w)‖ ≤ ‖(l : Fv L w)‖ ^ m) : (l : w.adicCompletionIntegers L) ^ m ∣ y := by
  have hp : (l : Fv L w) ^ m ≠ 0 := pow_ne_zero m hl
  have hz : (y : Fv L w) / (l : Fv L w) ^ m ∈ w.adicCompletionIntegers L := by
    rw [SymplecticTransfer.mem_int_iff, norm_div, norm_pow]
    exact div_le_one_of_le₀ h (by positivity)
  refine ⟨⟨_, hz⟩, Subtype.ext ?_⟩
  show (y : Fv L w) = (((l : w.adicCompletionIntegers L) ^ m : w.adicCompletionIntegers L) : Fv L w) * ((y : Fv L w) / (l : Fv L w) ^ m)
  rw [show (((l : w.adicCompletionIntegers L) ^ m : w.adicCompletionIntegers L) : Fv L w) = (l : Fv L w) ^ m by simp,
    mul_div_cancel₀ _ hp]

section loc
variable [Rank] [IsCMField L]

theorem loc_kill (sm : Classicality.T.SmFin) {J : ∀ u : Pl L, Subgroup (GL (Fin (2 * Rank.r)) (Fv L u))} (hJ : ArithmeticGroupCohomology.IsLev J)
    {G : Type} [Group G] [Finite G] (φ : unitaryProductLevel₂ J →* G) {l : ℕ} (hl : l.Prime) (hw : (l : 𝓞 L) ∈ w.asIdeal)
    {j : GL (Fin (2 * Rank.r)) (Fv L w) →* UUa L} (hj : IsLocalUnitaryEmbedding w j) :
    ∃ M, ∀ x ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) M, ∃ h : j x ∈ unitaryProductLevel₂ J, φ ⟨j x, h⟩ = 1 := by
  obtain ⟨m1, hm1⟩ := AutomorphicCohomology.PrincipalCongruenceIndex.exists_congruenceSubgroup_le_of_isOpen (J w) (hJ.1 w).1
  obtain ⟨m2, hm2⟩ := AutomorphicCohomology.PrincipalCongruenceIndex.exists_congruenceSubgroup_le_of_isOpen (J (cP w)) (hJ.1 (cP w)).1
  have hA : ∀ g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) (max m1 m2), j g ∈ unitaryProductLevel₂ J := fun g hg =>
    CompletedIntegersAdicComplete.mem_prod hj (fun x hx => hm1 (WeightedShifting.LeviSectionEntries.lvl hx (le_max_left _ _)))
      (fun x hx => hm2 (WeightedShifting.LeviSectionEntries.lvl hx (le_max_right _ _))) hg
  set B := CompletedIntegersAdicComplete.restrictedLevelKernel φ hA
  have hAK : (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) (max m1 m2)).relIndex (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) ≠ 0 := by
    rw [UnitaryTraceFormula.UltrametricIntegralMatrices.Km_eq_principalCongruenceSubgroupGL]; exact Subgroup.FiniteIndex.index_ne_zero
  have hBK : B.relIndex (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) ≠ 0 := Subgroup.relIndex_ne_zero_trans (CompletedIntegersAdicComplete.restrictedLevelKernel_relIndex_ne_zero φ hA) hAK
  have hrg : (integralGLInclusion w (2 * Rank.r)).range ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)) := by
    rintro _ ⟨g, rfl⟩; exact integralGLInclusion_mem_integralGL g
  have hH : (B.comap (integralGLInclusion w (2 * Rank.r))).relIndex ⊤ ≠ 0 := by
    rw [Subgroup.relIndex_top_right, Subgroup.index_comap]
    exact fun h => hBK (Subgroup.relIndex_eq_zero_of_le_right hrg h)
  have hl0 : (l : Fv L w) ≠ 0 := by exact_mod_cast hl.ne_zero
  obtain ⟨m, hm⟩ := sm (w.adicCompletionIntegers L) (Fin (2 * Rank.r)) l ⊤ (B.comap (integralGLInclusion w (2 * Rank.r))) hl
    (CompletedIntegersAdicComplete.isAdicComplete_adicCompletionIntegers₂ w l hw hl.ne_zero) (fun _ _ => trivial) hH
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (pow_pos (norm_pos_iff.2 hl0) m) (inv_lt_one_of_one_lt₀ (SymplecticTransfer.one_lt_residueCard₇ w))
  refine ⟨M, fun x hx => CompletedIntegersAdicComplete.map_eq_one_of_mem_restrictedLevelKernel φ hA ?_⟩
  obtain ⟨g, rfl⟩ := exists_integralGLInclusion_eq (WeightedShifting.LeviSectionEntries.mem_integralGLSubgroup_of_mem_congruenceLevel hx)
  have hc := ((WeightedShifting.LeviSectionEntries.mem_principalCongruence_iff_cong _).1 hx).1
  exact hm g fun i k => dvd_of_norm hl0 m _ (by rw [← integralGLInclusion_sub_one]; exact (hc i k).trans hM.le)

end loc
end CompletedIntegersAdicComplete
end IntegralDuality
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality
namespace ConjugateComponentRemoval
variable [Rank] {L : Fld} [NumberField L] [IsCMField L] {J : ∀ u : Pl L, Subgroup (GL (Fin (2 * Rank.r)) (Fv L u))}

theorem comp_strip {w : Pl L} {j : GL (Fin (2 * Rank.r)) (Fv L w) →* UUa L} (hj : IsLocalUnitaryEmbedding w j) (k : UUa L) (u : Pl L) :
    unitaryLocalComponent u ((j (unitaryLocalComponent w k))⁻¹ * k) = if u = w ∨ u = cP w then 1 else unitaryLocalComponent u k := by
  have hw : unitaryLocalComponent w ((j (unitaryLocalComponent w k))⁻¹ * k) = 1 := by rw [map_mul, map_inv, hj.self, inv_mul_cancel]
  split_ifs with h
  · rcases h with rfl | rfl
    · exact hw
    · exact AutomorphicCohomology.SplitPairComponents.component_conjPlace_eq_one hw
  · rw [not_or] at h
    rw [map_mul, map_inv, hj.other _ u h.1 h.2, inv_one, one_mul]

variable {G : Type} [Group G] (φ : unitaryProductLevel₂ J →* G) (S₀ : Finset (Pl L)) (P : Set (Pl L)) (M : Pl L → ℕ)
  (jj : ∀ w : Pl L, GL (Fin (2 * Rank.r)) (Fv L w) →* UUa L)

theorem strip (hP : ∀ w ∈ P, w ∈ S₀) (m : ℕ) (hm : ∀ w ∈ P, M w ≤ m)
    (hK : ∀ w ∈ P, IsLocalUnitaryEmbedding w (jj w) ∧ ∀ x ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) (M w), ∃ h : jj w x ∈ unitaryProductLevel₂ J, φ ⟨jj w x, h⟩ = 1) (n : ℕ) :
    ∀ k : unitaryProductLevel₂ J, (S₀.filter fun w => unitaryLocalComponent w k.1 ≠ 1).card ≤ n → (∀ w ∈ P, unitaryLocalComponent w k.1 ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) m) →
      (∀ w ∉ P, unitaryLocalComponent w k.1 = 1) → φ k = 1 := by
  induction n with
  | zero =>
    intro k hc h1 h2
    have hk : k = 1 := Subtype.ext (AutomorphicCohomology.SplitPairComponents.adelicUnitary_ext₂ fun u => by
      rw [Subgroup.coe_one, map_one]
      by_cases hu : u ∈ P
      · by_contra hne
        have : u ∈ S₀.filter fun w => unitaryLocalComponent w k.1 ≠ 1 := Finset.mem_filter.2 ⟨hP u hu, hne⟩
        rw [Nat.le_zero, Finset.card_eq_zero] at hc
        rw [hc] at this; exact Finset.notMem_empty _ this
      · exact h2 u hu)
    rw [hk, map_one]
  | succ n ih =>
    intro k hc h1 h2
    by_cases hex : ∃ w ∈ S₀, unitaryLocalComponent w k.1 ≠ 1
    · obtain ⟨w, hwS, hne⟩ := hex
      have hwP : w ∈ P := by by_contra hn; exact hne (h2 w hn)
      obtain ⟨hj, hloc⟩ := hK w hwP
      obtain ⟨h, hφ⟩ := hloc _ (WeightedShifting.LeviSectionEntries.lvl (h1 w hwP) (hm w hwP))
      set a : unitaryProductLevel₂ J := ⟨jj w (unitaryLocalComponent w k.1), h⟩
      have hcs := comp_strip hj k.1
      have e : ((a⁻¹ * k : unitaryProductLevel₂ J) : UUa L) = (jj w (unitaryLocalComponent w k.1))⁻¹ * k.1 := rfl
      have hk' : φ (a⁻¹ * k) = 1 := by
        refine ih _ ?_ (fun u hu => ?_) (fun u hu => ?_)
        · have hsub : (S₀.filter fun u => unitaryLocalComponent u (a⁻¹ * k : unitaryProductLevel₂ J).1 ≠ 1) ⊆
              (S₀.filter fun u => unitaryLocalComponent u k.1 ≠ 1).erase w := by
            intro u hu
            rw [Finset.mem_filter, e, hcs] at hu
            split_ifs at hu with hh
            · exact absurd rfl hu.2
            · rw [not_or] at hh
              exact Finset.mem_erase.2 ⟨hh.1, Finset.mem_filter.2 hu⟩
          have := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨hwS, hne⟩)] at this
          omega
        · rw [e, hcs]; split_ifs
          · exact one_mem _
          · exact h1 u hu
        · rw [e, hcs]; split_ifs
          · rfl
          · exact h2 u hu
      rw [← mul_inv_cancel_left a k, map_mul, hk', mul_one]
      exact hφ
    · simp only [not_exists, not_and, not_not] at hex
      exact ih k (by
        rw [Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun u hu => not_not.2 (hex u hu))]
        exact Nat.zero_le n) h1 h2

end ConjugateComponentRemoval

theorem kmFin : FiniteQuotientContinuity := by
  intro sm _ L _ _ l _ S₀ S J G _ _ φ hS
  have hl : l.Prime := Fact.out
  have loc : ∀ w, w ∈ UnitaryTraceFormula.ovP L l → ∃ M : ℕ, ∃ j : GL (Fin (2 * Rank.r)) (Fv L w) →* UUa L, IsLocalUnitaryEmbedding w j ∧
      ∀ x ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) M, ∃ h : j x ∈ unitaryProductLevel₂ J, φ ⟨j x, h⟩ = 1 := by
    intro w hw
    have hc : cP w ≠ w := (hS.split w (hS.sub (hS.ov hw))).1
    obtain ⟨j, hj, -⟩ := IwahoriModel.VC.localUnitaryEmbedding_exists L w hc
    obtain ⟨M, hM⟩ := CompletedIntegersAdicComplete.loc_kill sm hS.lev φ hl hw hj
    exact ⟨M, j, hj, hM⟩
  choose! M jj hjj hM using loc
  exact ⟨S₀.sup M, fun k h1 h2 => ConjugateComponentRemoval.strip φ S₀ (UnitaryTraceFormula.ovP L l) M jj (fun w hw => hS.ov hw) _
    (fun w hw => Finset.le_sup (hS.ov hw)) (fun w hw => ⟨hjj w hw, hM w hw⟩) _ k le_rfl h1 h2⟩

end IntegralDuality
end
end
section

open ChangeOfWeight NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa localComponentGL prodGL)
open NormFunctor (LvJ MaximalCompactAtQ GQ)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace DoubleCosetKernel
variable {L : Fld} [NumberField L] {m l q : ℕ} {U : Ultrafilter ℕ} {Λ : Classicality.AuxiliaryLocalData L l q U}
  {𝒬 : Classicality.GlobalLevelData Λ m (GLa L m)} {J₀ : LvJ L m} {ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool}

theorem j_mem (hG : Classicality.GeneralLinearGlobalData 𝒬 J₀ ix) (n : ℕ) {u : GQ (Λ.w n) m} (hu : u ∈ MaximalCompactAtQ (Λ.w n) m) :
    (𝒬.D n).j u ∈ prodGL J₀ := by
  unfold prodGL
  rw [Subgroup.mem_iInf]
  intro w'
  rw [Subgroup.mem_comap]
  by_cases h : ∃ i, w' = Λ.w n i
  · obtain ⟨i, rfl⟩ := h
    rw [← hG.proj n ((𝒬.D n).j u) i, (𝒬.D n).pj, (hG.off n i).2, NormFunctor.LocalComponentCommutation.integralGL_eq_Kx]
    exact ((Subgroup.mem_pi _).1 hu) i (Set.mem_univ _)
  · simp only [not_exists] at h
    rw [hG.emb n u w' h]
    exact one_mem _

theorem p_mem (hG : Classicality.GeneralLinearGlobalData 𝒬 J₀ ix) (n : ℕ) {c : GLa L m} (hc : c ∈ prodGL J₀) :
    (𝒬.D n).p c ∈ MaximalCompactAtQ (Λ.w n) m := by
  refine (Subgroup.mem_pi _).2 fun i _ => ?_
  have h := (Subgroup.mem_iInf.1 hc) (Λ.w n i)
  rw [Subgroup.mem_comap, (hG.off n i).2, NormFunctor.LocalComponentCommutation.integralGL_eq_Kx] at h
  rw [hG.proj]
  exact h

theorem mem_maximalCompact_of_mem_prodGL (hG : Classicality.GeneralLinearGlobalData 𝒬 J₀ ix) (n : ℕ) {u : GQ (Λ.w n) m} (hu : (𝒬.D n).j u ∈ prodGL J₀) :
    u ∈ MaximalCompactAtQ (Λ.w n) m := by
  have h := p_mem hG n hu
  rwa [(𝒬.D n).pj] at h

theorem j_inj (n : ℕ) : Function.Injective (𝒬.D n).j := fun a b h => by
  rw [← (𝒬.D n).pj a, ← (𝒬.D n).pj b, h]

theorem exists_kernelSet_of_doubleCoset (hG : Classicality.GeneralLinearGlobalData 𝒬 J₀ ix) (n : ℕ) (g : GQ (Λ.w n) m) (Y : Multiset (GLa L m))
    (hY : (𝒬.D n).IsDoubleCosetList (MaximalCompactAtQ (Λ.w n) m) g Y) : ∃ s : Finset (GLa L m), Y = s.val ∧
      (∀ h ∈ s, ∀ w ∈ UnitaryTraceFormula.ovP L l, localComponentGL w h = 1) ∧ (∀ h ∈ s, ∀ h' ∈ s, h⁻¹ * h' ∈ prodGL J₀ → h = h') ∧
      (∀ k ∈ prodGL J₀, ∀ h ∈ s, ∃ h' ∈ s, (k * h)⁻¹ * h' ∈ prodGL J₀) := by
  obtain ⟨Z, rfl, hZ, hU⟩ := hY
  refine ⟨Z.map ⟨_, j_inj n⟩, by rw [Finset.map_val]; rfl, ?_, ?_, ?_⟩
  · intro h hh w hw
    obtain ⟨z, -, rfl⟩ := Finset.mem_map.1 hh
    exact hG.emb n z w fun i he => (hG.off n i).1 (he ▸ hw)
  · intro h hh h' hh' hm
    obtain ⟨z₁, hz₁, rfl⟩ := Finset.mem_map.1 hh
    obtain ⟨z₂, hz₂, rfl⟩ := Finset.mem_map.1 hh'
    simp only [Function.Embedding.coeFn_mk] at hm ⊢
    rw [← map_inv, ← map_mul] at hm
    have h12 := mem_maximalCompact_of_mem_prodGL hG n hm
    obtain ⟨c, hc, c', hc', e⟩ := hZ z₂ hz₂
    have hu1 : z₂⁻¹ * (c * g) ∈ MaximalCompactAtQ (Λ.w n) m := by
      rw [e, show (c * g * c')⁻¹ * (c * g) = c'⁻¹ by group]; exact inv_mem hc'
    have hu2 : z₁⁻¹ * (c * g) ∈ MaximalCompactAtQ (Λ.w n) m := by
      rw [show z₁⁻¹ * (c * g) = (z₁⁻¹ * z₂) * (z₂⁻¹ * (c * g)) by group]; exact mul_mem h12 hu1
    rw [(hU c hc).unique ⟨hz₁, hu2⟩ ⟨hz₂, hu1⟩]
  · intro k hk h hh
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.1 hh
    obtain ⟨c, hc, c', hc', e⟩ := hZ z hz
    set D := 𝒬.D n
    set pc := D.p k
    have hpc : pc ∈ MaximalCompactAtQ (Λ.w n) m := p_mem hG n hk
    obtain ⟨z', ⟨hz', hu⟩, -⟩ := hU (pc * c) (mul_mem hpc hc)
    refine ⟨D.j z', Finset.mem_map.2 ⟨z', hz', rfl⟩, ?_⟩
    simp only [Function.Embedding.coeFn_mk]
    set d := (D.j pc)⁻¹ * k
    have hd : D.p d = 1 := by simp [d, pc, D.pj]
    have hk' : k = D.j pc * d := by simp [d]
    have hcm : d * D.j z = D.j z * d := (D.cm d z hd).eq
    have ee : (k * D.j z)⁻¹ * D.j z' = (k⁻¹ * D.j pc) * D.j ((z'⁻¹ * (pc * c * g) * c')⁻¹) := by
      rw [show (z'⁻¹ * (pc * c * g) * c')⁻¹ = z⁻¹ * pc⁻¹ * z' by rw [e]; group, map_mul, map_mul, map_inv, map_inv,
        hk', mul_assoc (D.j pc) d (D.j z), hcm]
      group
    rw [ee]
    refine mul_mem (mul_mem (inv_mem hk) (j_mem hG n hpc)) (j_mem hG n (inv_mem (mul_mem ?_ hc')))
    exact hu
end DoubleCosetKernel
end IntegralDuality
end
end
section
open NumberField Matrix Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent unitaryProductLevel₂ siegel)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace IntegralDuality
namespace StrongApproximationModLevel
open WeightedShifting.SiegelUnipotentShape WeightedShifting.SiegelUnipotentPower WeightedShifting.UnipotentEntryCongruence
variable {F : Type} [Field F] [NumberField F]

theorem ent_conj_le {ι : Type} [Fintype ι] (w : Pl F) (G' Z G : Matrix ι ι (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (C ε : ℝ) (hC : 0 ≤ C)
    (hε : 0 ≤ ε) (hG' : ∀ i j, ‖AutomorphicRepresentationsGL.ev w (G' i j)‖ ≤ C) (hG : ∀ i j, ‖AutomorphicRepresentationsGL.ev w (G i j)‖ ≤ C)
    (hZ : ∀ i j, ‖AutomorphicRepresentationsGL.ev w (Z i j)‖ * (C * C) ≤ ε) (i j : ι) : ‖AutomorphicRepresentationsGL.ev w ((G' * Z * G) i j)‖ ≤ ε := by
  simp only [Matrix.mul_apply, Finset.sum_mul, map_sum, map_mul]
  refine SymplecticTransfer.norm_sum_le_of_le_local _ _ hε fun l _ => SymplecticTransfer.norm_sum_le_of_le_local _ _ hε fun k _ => ?_
  rw [norm_mul, norm_mul]
  calc ‖AutomorphicRepresentationsGL.ev w (G' i k)‖ * ‖AutomorphicRepresentationsGL.ev w (Z k l)‖ * ‖AutomorphicRepresentationsGL.ev w (G l j)‖ ≤ C * ‖AutomorphicRepresentationsGL.ev w (Z k l)‖ * C := by
        gcongr
        · exact hG' i k
        · exact hG l j
    _ = ‖AutomorphicRepresentationsGL.ev w (Z k l)‖ * (C * C) := by ring
    _ ≤ ε := hZ k l

variable [Rank] [IsCMField F]
theorem dense_lev (J : ∀ w : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F w))) (hJ : ArithmeticGroupCohomology.IsLev J)
    (g x : UUa F) (h21 : (UnitaryLift.mat x).toBlocks₂₁ = 0) (h11 : (UnitaryLift.mat x).toBlocks₁₁ = 1) :
    ∃ (B : Matrix (Fin Rank.r) (Fin Rank.r) F) (hB : B ∈ skewAdjoint (Matrix (Fin Rank.r) (Fin Rank.r) F)),
      g⁻¹ * ((rationalToAdelicUnitary₂ F (UnitaryLift.nH ⟨B, hB⟩))⁻¹ * x) * g ∈ unitaryProductLevel₂ J := by
  obtain ⟨h22, hXs⟩ := unip_shape x h21 h11
  obtain ⟨Xb, hXb⟩ : ∃ Xb, (UnitaryLift.mat x).toBlocks₁₂ = Xb := ⟨_, rfl⟩
  rw [hXb] at hXs
  have hxm : UnitaryLift.mat x = 1 + fromBlocks 0 Xb 0 0 := by
    conv_lhs => rw [← fromBlocks_toBlocks (UnitaryLift.mat x)]
    rw [h11, h21, h22, hXb]
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  obtain ⟨T, C, hC1, hTC⟩ := exists_finset_bound_of_finite_adeles (F := F) (fun q : Bool × UnitaryLift.EvenUnitaryIndex Rank.r × UnitaryLift.EvenUnitaryIndex Rank.r =>
    if q.1 then UnitaryLift.mat g q.2.1 q.2.2 else UnitaryLift.mat g⁻¹ q.2.1 q.2.2)
  have hG : ∀ w i j, ‖AutomorphicRepresentationsGL.ev w (UnitaryLift.mat g i j)‖ ≤ if w ∈ T then C else 1 := fun w i j => by
    simpa using hTC w (true, i, j)
  have hG' : ∀ w i j, ‖AutomorphicRepresentationsGL.ev w (UnitaryLift.mat g⁻¹ i j)‖ ≤ if w ∈ T then C else 1 := fun w i j => by
    simpa using hTC w (false, i, j)
  have hGC : ∀ w i j, ‖AutomorphicRepresentationsGL.ev w (UnitaryLift.mat g i j)‖ ≤ C := fun w i j =>
    (hG w i j).trans (by split_ifs <;> linarith)
  have hGC' : ∀ w i j, ‖AutomorphicRepresentationsGL.ev w (UnitaryLift.mat g⁻¹ i j)‖ ≤ C := fun w i j =>
    (hG' w i j).trans (by split_ifs <;> linarith)
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (C * C) (by norm_num : (1 : ℝ) < 2)
  set T2 := hJ.2.toFinset with hT2
  choose m hm using fun w => AutomorphicCohomology.PrincipalCongruenceIndex.exists_congruenceSubgroup_le_of_isOpen (J w) (hJ.1 w).1
  set N := ∑ w ∈ T2, m w with hN
  obtain ⟨B, hB, -, hBT⟩ := WeightedShifting.ConjugateApproximation.approx Xb hXs ∅ (T ∪ T2) (fun w hw => by simp at hw) (M + N)
  have hBsk : B ∈ skewAdjoint (Matrix (Fin Rank.r) (Fin Rank.r) F) := by
    rw [skewAdjoint.mem_iff]
    show Bᴴ = -B
    rw [← sub_eq_zero, sub_neg_eq_add, add_comm]; exact hB
  refine ⟨B, hBsk, ?_⟩
  let f := algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)
  let γ0 : UUq F := UnitaryLift.nH ⟨B, hBsk⟩
  have hγm : UnitaryLift.mat γ0 = fromBlocks 1 B 0 1 := rfl
  let u0 : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := fromBlocks 0 (B.map f) 0 0
  have hr : UnitaryLift.mat (rationalToAdelicUnitary₂ F γ0) = 1 + u0 := by
    show (UnitaryLift.mat γ0).map f = _
    rw [hγm]
    ext (i | i) (j | j) <;> simp [u0, Matrix.one_apply, apply_ite f]
  have hu0 : u0 * u0 = 0 := by simp [u0, fromBlocks_multiply]
  have hq1 : ∀ w : Pl F, 0 ≤ (SymplecticTransfer.qv w)⁻¹ := fun w => inv_nonneg.2 (SymplecticTransfer.residueCard_pos₃ w).le
  have hq2 : ∀ w : Pl F, (SymplecticTransfer.qv w)⁻¹ ≤ 1 := fun w => inv_le_one_of_one_le₀ (SymplecticTransfer.one_lt_residueCard₇ w).le
  let Z : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := fromBlocks 0 (Xb - B.map f) 0 0
  have hy1 : UnitaryLift.mat ((rationalToAdelicUnitary₂ F γ0)⁻¹ * x) = 1 + Z := by
    have hinv := (pow_mats (rationalToAdelicUnitary₂ F γ0) u0 hr hu0 1).2
    rw [pow_one] at hinv
    rw [mat_mul, hinv, hxm]
    ext (i | i) (j | j) <;>
      simp [u0, Z, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sum_type, Matrix.add_apply, sub_eq_add_neg]
  have hZ : Z * Z = 0 := by simp [Z, fromBlocks_multiply]
  have hgg : UnitaryLift.mat g * UnitaryLift.mat g⁻¹ = 1 := by rw [← mat_mul, mul_inv_cancel]; rfl
  have hgg' : UnitaryLift.mat g⁻¹ * UnitaryLift.mat g = 1 := by rw [← mat_mul, inv_mul_cancel]; rfl
  set V := UnitaryLift.mat g⁻¹ * Z * UnitaryLift.mat g with hVdef
  have hz : UnitaryLift.mat (g⁻¹ * ((rationalToAdelicUnitary₂ F γ0)⁻¹ * x) * g) = 1 + V := by
    rw [mat_mul, mat_mul, hy1, Matrix.mul_add, Matrix.mul_one, add_mul, hgg', hVdef]
  have hV : V * V = 0 := by
    rw [hVdef]
    calc _ = UnitaryLift.mat g⁻¹ * Z * (UnitaryLift.mat g * UnitaryLift.mat g⁻¹) * Z * UnitaryLift.mat g := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hgg, Matrix.mul_one, Matrix.mul_assoc (UnitaryLift.mat g⁻¹), hZ]; simp
  have hZb : ∀ w a b, ‖AutomorphicRepresentationsGL.ev w (Z a b)‖ ≤ if w ∈ T ∪ T2 then (SymplecticTransfer.qv w)⁻¹ ^ (M + N) else 1 := by
    intro w a b
    have h0 : 0 ≤ if w ∈ T ∪ T2 then (SymplecticTransfer.qv w)⁻¹ ^ (M + N) else (1 : ℝ) := by
      split_ifs
      · exact pow_nonneg (hq1 w) _
      · exact zero_le_one
    rcases a with i | i <;> rcases b with j | j <;>
      simp only [Z, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        Matrix.zero_apply, map_zero, norm_zero, Matrix.sub_apply, Matrix.map_apply]
    · exact h0
    · exact hBT w (by simp) i j
    · exact h0
    · exact h0
  have h2M : ∀ w : Pl F, (SymplecticTransfer.qv w)⁻¹ ^ M * (C * C) ≤ 1 := fun w => by
    have h2 : (SymplecticTransfer.qv w)⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) (SymplecticTransfer.two_le_residueCard₃ w)
    calc (SymplecticTransfer.qv w)⁻¹ ^ M * (C * C) ≤ (1 / 2) ^ M * 2 ^ M :=
          mul_le_mul (pow_le_pow_left₀ (hq1 w) h2 M) hM.le (by positivity) (by positivity)
      _ = 1 := by rw [← mul_pow]; norm_num
  change _ ∈ unitaryProductLevel₂ _
  rw [unitaryProductLevel₂, Subgroup.mem_iInf]
  intro w
  rw [Subgroup.mem_comap]
  by_cases hw2 : w ∈ T2
  · have hmN : m w ≤ N := Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) hw2
    refine hm w (principalCongruence_le_of_level_le w _ hmN (mem_principalCongruence_of_sq_eq_zero w _ V hz hV N fun i j => ?_))
    refine ent_conj_le w _ Z _ C _ (by linarith) (pow_nonneg (hq1 w) N) (hGC' w) (hGC w) (fun a b => ?_) i j
    have h1 : ‖AutomorphicRepresentationsGL.ev w (Z a b)‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ (M + N) := by simpa [hw2] using hZb w a b
    calc ‖AutomorphicRepresentationsGL.ev w (Z a b)‖ * (C * C) ≤ (SymplecticTransfer.qv w)⁻¹ ^ (M + N) * (C * C) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (SymplecticTransfer.qv w)⁻¹ ^ N * ((SymplecticTransfer.qv w)⁻¹ ^ M * (C * C)) := by ring
      _ ≤ (SymplecticTransfer.qv w)⁻¹ ^ N * 1 := mul_le_mul_of_nonneg_left (h2M w) (pow_nonneg (hq1 w) N)
      _ = _ := mul_one _
  · have hJw : J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)) := by
      by_contra c; exact hw2 (hJ.2.mem_toFinset.2 c)
    rw [hJw]
    apply integralGL_unip w _ V hz hV
    intro i j
    by_cases hwT : w ∈ T
    · refine ent_conj w _ Z _ C (by linarith) (hGC' w) (hGC w) (fun a b => ?_) i j
      have h1 : ‖AutomorphicRepresentationsGL.ev w (Z a b)‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ (M + N) := by simpa [hwT] using hZb w a b
      calc ‖AutomorphicRepresentationsGL.ev w (Z a b)‖ * (C * C) ≤ (SymplecticTransfer.qv w)⁻¹ ^ M * (C * C) :=
            mul_le_mul_of_nonneg_right (h1.trans (pow_le_pow_of_le_one (hq1 w) (hq2 w) (by omega))) (by positivity)
        _ ≤ 1 := h2M w
    · refine ent_conj w _ Z _ 1 zero_le_one (fun a b => by simpa [hwT] using hG' w a b)
        (fun a b => by simpa [hwT] using hG w a b) (fun a b => ?_) i j
      rw [mul_one, mul_one]; simpa [hwT, hw2] using hZb w a b
end StrongApproximationModLevel
end IntegralDuality
end
end
