import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.Statements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.AutomorphicForms.MaassForms.HeckeEigenvalueBound
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.DedekindDomains.CompletionIntegersAdicComplete
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.FiniteAdeles
section
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace RayClassStatements
open scoped Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
def RcProd : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (A : Type) [CommRing A] (η : LocalGlobalTorsion.RC L A), Finite A →
  ∀ x : Lˣ, (Function.mulSupport fun w : Pl L => η.loc w (algebraMap L (Fv L w) (x : L))).Finite ∧
    ∏ᶠ w : Pl L, η.loc w (algebraMap L (Fv L w) (x : L)) = 1
def HenselU : Prop := ∀ (L : Fld) [NumberField L] (w : Pl L) (e : ℕ), Nat.Coprime e (Ideal.absNorm w.asIdeal) →
  ∀ u : Fv L w, ‖u - 1‖ < 1 → ∃ v : Fv L w, v ^ e = u
def KerNbhd : Prop := ∀ (L : Fld) [NumberField L] (U : Subgroup (AutomorphicRepresentationsGL.FiniteAdeles₄ L)ˣ), IsOpen (U : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ L)ˣ) →
  ∃ T : Finset (Pl L), ∀ z : (AutomorphicRepresentationsGL.FiniteAdeles₄ L)ˣ, (∀ w ∈ T, AutomorphicRepresentationsGL.ev w z.val = 1) → (∀ w ∉ T, Valued.v (AutomorphicRepresentationsGL.ev w z.val) = 1) → z ∈ U
end RayClassStatements
end WeightedShifting
end
end
section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace HenselUnits
open scoped Classical
open NumberField Polynomial IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)
variable {F : Type} [Field F] [NumberField F]
theorem nat_not_mem (v : Pl F) (e : ℕ) (h : Nat.Coprime e (Ideal.absNorm v.asIdeal)) : (e : 𝓞 F) ∉ v.asIdeal := by
  intro he
  have hN := Ideal.absNorm_mem v.asIdeal
  have hg := Nat.gcd_eq_gcd_ab e (Ideal.absNorm v.asIdeal)
  rw [h] at hg
  have e' : (1 : 𝓞 F) = (e : 𝓞 F) * ((e.gcdA (Ideal.absNorm v.asIdeal) : ℤ) : 𝓞 F) +
      ((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 F) * ((e.gcdB (Ideal.absNorm v.asIdeal) : ℤ) : 𝓞 F) := by
    have := congrArg (Int.cast : ℤ → 𝓞 F) hg
    push_cast at this; exact this
  have h1 : (1 : 𝓞 F) ∈ v.asIdeal := by
    rw [e']
    exact add_mem (Ideal.mul_mem_right _ _ he) (Ideal.mul_mem_right _ _ hN)
  exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
theorem mem_max (v : Pl F) (x : v.adicCompletionIntegers F) (hx : ‖(x : Fv F v)‖ < 1) :
    x ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) := by
  rw [IsLocalRing.mem_maximalIdeal]
  intro hu
  obtain ⟨u, hu⟩ := hu.exists_right_inv
  have e : (x : Fv F v) * (u : Fv F v) = 1 := by
    have := congrArg (fun y : v.adicCompletionIntegers F => (y : Fv F v)) hu
    simpa using this
  have e2 := congrArg norm e
  rw [norm_mul, norm_one] at e2
  have l2 : ‖(u : Fv F v)‖ ≤ 1 := (SymplecticTransfer.mem_int_iff _).1 u.2
  nlinarith [norm_nonneg (u : Fv F v), norm_nonneg (x : Fv F v)]
theorem unit_of (v : Pl F) (x : v.adicCompletionIntegers F) (hx : ‖(x : Fv F v)‖ = 1) : IsUnit x := by
  have h0 : (x : Fv F v) ≠ 0 := fun e => by rw [e, norm_zero] at hx; exact zero_ne_one hx
  let y : v.adicCompletionIntegers F := ⟨(x : Fv F v)⁻¹, (SymplecticTransfer.mem_int_iff _).2 (by rw [norm_inv, hx, inv_one])⟩
  have hxy : x * y = 1 := Subtype.ext (show (x : Fv F v) * (x : Fv F v)⁻¹ = 1 from mul_inv_cancel₀ h0)
  exact ⟨⟨x, y, hxy, by rw [mul_comm]; exact hxy⟩, rfl⟩
theorem henselU : RayClassStatements.HenselU := by
  intro L _ w e he u hu
  have hu1 : ‖u‖ ≤ 1 := by
    have : u = (u - 1) + 1 := by ring
    rw [this]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hu.le (by simp))
  have he0 : e ≠ 0 := by
    rintro rfl
    rw [Nat.coprime_zero_left, Ideal.absNorm_eq_one_iff] at he
    exact w.isPrime.ne_top he
  have hen : ‖((e : ℕ) : Fv L w)‖ = 1 :=
    le_antisymm (MaassForm.norm_nat_le w e) (not_lt.1 fun h => nat_not_mem w e he ((MaassForm.norm_nat_lt w e).1 h))
  let U : w.adicCompletionIntegers L := ⟨u, (SymplecticTransfer.mem_int_iff _).2 hu1⟩
  have hc := HeightOneSpectrum.isAdicComplete_adicCompletionIntegers (R := 𝓞 L) L w
  have hh := IsAdicComplete.henselianRing (w.adicCompletionIntegers L)
    (IsLocalRing.maximalIdeal (w.adicCompletionIntegers L))
  obtain ⟨r, hr, -⟩ := hh.is_henselian (X ^ e - C U) (monic_X_pow_sub_C U he0) 1
    (by
      simp only [eval_sub, eval_pow, eval_X, one_pow, eval_C]
      refine mem_max w _ ?_
      rw [← norm_neg]
      simpa [U] using hu)
    (by
      simp only [derivative_sub, derivative_X_pow, derivative_C, sub_zero, eval_mul, eval_C, eval_pow, eval_X,
        one_pow, mul_one]
      refine (unit_of w _ ?_).map _
      simpa using hen)
  refine ⟨(r : Fv L w), ?_⟩
  have h2 : r ^ e - U = 0 := by simpa using hr
  have h3 := congrArg (fun z : w.adicCompletionIntegers L => (z : Fv L w)) h2
  simp only [ZeroMemClass.coe_zero, AddSubgroupClass.coe_sub, SubmonoidClass.coe_pow] at h3
  exact sub_eq_zero.1 h3
end HenselUnits
end WeightedShifting
end
end
section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace KernelNeighbourhood
open scoped Classical Topology
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
variable {K : Type} [Field K] [NumberField K]
theorem exists_nhds {x : AutomorphicRepresentationsGL.FiniteAdeles₄ K} {U : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ K)} (hU : U ∈ 𝓝 x) : ∃ (T : Finset (Pl K)) (ε : ℝ),
    0 < ε ∧ ∀ y, (∀ v ∈ T, ‖AutomorphicRepresentationsGL.ev v y - AutomorphicRepresentationsGL.ev v x‖ ≤ ε) → (∀ v, ‖AutomorphicRepresentationsGL.ev v y - AutomorphicRepresentationsGL.ev v x‖ ≤ 1) → y ∈ U := by
  have hc : IsCompact ((· + x) '' (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ K : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ K))) := AutomorphicRepresentationsGL.isCompact_integralFiniteAdeles₄.image (by fun_prop)
  obtain ⟨⟨T, m⟩, hm⟩ := CompatibilityTheory.exists_subset_nhds_of_isCompact (U := U)
    (V := fun p : Finset (Pl K) × ℕ => (· + x) '' (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ K : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) ∩
      ⋂ v ∈ p.1, {y | ‖AutomorphicRepresentationsGL.ev v y - AutomorphicRepresentationsGL.ev v x‖ ≤ (1 / 2) ^ p.2})
    (directed_of_isDirected_le fun p q (h : p ≤ q) => Set.inter_subset_inter_right _ fun y hy =>
      Set.mem_iInter₂.2 fun v hv => le_trans (Set.mem_iInter₂.1 hy v (Finset.mem_of_subset h.1 hv))
        (pow_le_pow_of_le_one (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num) h.2))
    (fun p => hc.inter_right (isClosed_biInter fun v _ =>
      isClosed_le ((AutomorphicRepresentationsGL.ev_cont v).sub continuous_const).norm continuous_const))
    fun y hy => by
      obtain rfl : y = x := AutomorphicRepresentationsGL.ext_ev fun v => by
        rw [← sub_eq_zero, ← norm_le_zero_iff]
        exact ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
          (by norm_num)) fun k => Set.mem_iInter₂.1 (Set.mem_iInter.1 hy ({v}, k)).2 v (by simp)
      exact hU
  exact ⟨T, (1 / 2) ^ m, by positivity, fun y h h' =>
    hm ⟨⟨y - x, fun v => by rw [map_sub]; exact h' v, by simp⟩, Set.mem_iInter₂.2 h⟩⟩
theorem mem_of (T T' : Finset (Pl K)) (hT : T' ⊆ T) (ε : ℝ) (hε : 0 < ε) (A : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ K))
    (hA : ∀ y, (∀ v ∈ T', ‖AutomorphicRepresentationsGL.ev v y - AutomorphicRepresentationsGL.ev v 1‖ ≤ ε) → (∀ v, ‖AutomorphicRepresentationsGL.ev v y - AutomorphicRepresentationsGL.ev v 1‖ ≤ 1) → y ∈ A)
    (z : AutomorphicRepresentationsGL.FiniteAdeles₄ K) (h1 : ∀ w ∈ T, AutomorphicRepresentationsGL.ev w z = 1) (h2 : ∀ w ∉ T, Valued.v (AutomorphicRepresentationsGL.ev w z) = 1) : z ∈ A := by
  refine hA z (fun v hv => ?_) (fun v => ?_)
  · rw [h1 v (hT hv), map_one, sub_self, norm_zero]; exact hε.le
  · by_cases hv : v ∈ T
    · rw [h1 v hv, map_one, sub_self, norm_zero]; exact zero_le_one
    · rw [map_one]
      exact SymplecticTransfer.norm_sub_le_of_le_local ((Valued.toNormedField.norm_le_one_iff).2 (h2 v hv).le) (by simp)
theorem ev_inv (z : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ) (v : Pl K) : AutomorphicRepresentationsGL.ev v (z⁻¹ : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ).val * AutomorphicRepresentationsGL.ev v z.val = 1 := by
  rw [← map_mul, Units.inv_mul, map_one]
theorem kerNbhd : RayClassStatements.KerNbhd := by
  intro L _ U hUo
  have hU1 : (U : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ L)ˣ) ∈ 𝓝 (1 : (AutomorphicRepresentationsGL.FiniteAdeles₄ L)ˣ) := hUo.mem_nhds U.one_mem
  have key := @nhds_inf _ (.induced (Units.val : (AutomorphicRepresentationsGL.FiniteAdeles₄ L)ˣ → AutomorphicRepresentationsGL.FiniteAdeles₄ L) inferInstance)
    (.induced (fun u : (AutomorphicRepresentationsGL.FiniteAdeles₄ L)ˣ => ((u⁻¹ : (AutomorphicRepresentationsGL.FiniteAdeles₄ L)ˣ) : AutomorphicRepresentationsGL.FiniteAdeles₄ L)) inferInstance) 1
  rw [nhds_induced (Units.val : (AutomorphicRepresentationsGL.FiniteAdeles₄ L)ˣ → AutomorphicRepresentationsGL.FiniteAdeles₄ L),
    nhds_induced (fun u : (AutomorphicRepresentationsGL.FiniteAdeles₄ L)ˣ => ((u⁻¹ : (AutomorphicRepresentationsGL.FiniteAdeles₄ L)ˣ) : AutomorphicRepresentationsGL.FiniteAdeles₄ L)), ← Units.topology_eq_inf] at key
  rw [key] at hU1
  obtain ⟨t₁, ht₁, t₂, ht₂, hsub⟩ := Filter.mem_inf_iff_superset.1 hU1
  obtain ⟨A, hA, hA1⟩ := Filter.mem_comap.1 ht₁
  obtain ⟨B, hB, hB1⟩ := Filter.mem_comap.1 ht₂
  rw [Units.val_one] at hA
  rw [inv_one, Units.val_one] at hB
  obtain ⟨TA, εA, hεA, hTA⟩ := exists_nhds hA
  obtain ⟨TB, εB, hεB, hTB⟩ := exists_nhds hB
  refine ⟨TA ∪ TB, fun z h1 h2 => hsub ⟨hA1 ?_, hB1 ?_⟩⟩
  · exact mem_of (TA ∪ TB) TA Finset.subset_union_left εA hεA A hTA z.val h1 h2
  · refine mem_of (TA ∪ TB) TB Finset.subset_union_right εB hεB B hTB _ (fun w hw => ?_) (fun w hw => ?_)
    · have e := ev_inv z w
      rw [h1 w hw, mul_one] at e; exact e
    · have e := congrArg Valued.v (ev_inv z w)
      rw [map_mul, h2 w hw, mul_one, map_one] at e; exact e
end KernelNeighbourhood
end WeightedShifting
end
end
