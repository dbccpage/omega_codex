import Gln.Functoriality.SmallRank.Assembly.VanishingBelowMiddleDegree.DoubleCosetFunctions
import Gln.Reciprocity.RegularWeight.AutomorphicForms.CharacteristicZeroLift.Substatements
import Gln.Reciprocity.RegularWeight.Families.PatchedFunctor.VariableIdeals
section
open CategoryTheory ArithmeticGroupCohomology MiddleDegreeVanishing.FunctionModuleTranslation
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicCohomology
namespace InducedModuleRestriction
variable {S T T' Λ Γ 𝒢 M : Type} [CommRing S] [CommRing T] [Algebra S T] [CommRing T'] [CommRing Λ] [Group Γ] [Group 𝒢]
  [AddCommGroup M] [Module Λ M] [Module S M] [Algebra S Λ] [IsScalarTower S Λ M] [Algebra Λ T']
variable {K' K : Subgroup 𝒢} [(K'.subgroupOf K).Normal] (κ : Representation Λ K M)
def levelActionRestrictScalars : K →* Module.End S M where
  toFun k := (κ k).restrictScalars S
  map_one' := by ext v; simp
  map_mul' x y := by ext v; simp
abbrev LevelQuotient (K' K : Subgroup 𝒢) : Type := K ⧸ K'.subgroupOf K
def piQ (K' K : Subgroup 𝒢) [(K'.subgroupOf K).Normal] : K →* LevelQuotient K' K := QuotientGroup.mk' _
variable (hκ : ∀ k : K, k.1 ∈ K' → κ k = 1)
def levelQuotientRep : Rep.{0} S (LevelQuotient K' K) := Rep.of (QuotientGroup.lift (K'.subgroupOf K) (levelActionRestrictScalars (S := S) κ) fun k hk => by
  ext v; simp [levelActionRestrictScalars, hκ k (Subgroup.mem_subgroupOf.1 hk)])
theorem levelQuotientRep_rho (k : K) (v : M) : (levelQuotientRep (S := S) κ hκ).ρ (piQ K' K k) v = κ k v := rfl
theorem datum {a' : (Level.triv S K').Act T} (hle : K' ≤ K)
    (hc : ∀ s, ∀ k ∈ K, MonoidAlgebra.single k (1 : S) * a'.op s - a'.op s * MonoidAlgebra.single k 1 ∈ (Level.triv S K').ideal) :
    Datum a' (piQ K' K) where
  incl := hle
  kern k := by
    show (QuotientGroup.mk k : LevelQuotient K' K) = 1 ↔ _
    rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
  surj := QuotientGroup.mk'_surjective _
  comm := hc
section iso
variable {a' : (Level.triv S K').Act T} (D : Datum a' (piQ K' K)) {ι : Γ →* 𝒢} {𝓜 : Rep.{0} T' Γ} {ev : 𝓜.V →+ (𝒢 → M)}
  (hI : AutomorphicCohomology.IsInducedFunctionModule ι K κ 𝓜 ev)
include hI in
theorem equiv_of (k : K) (g : 𝒢) (x : 𝓜.V) : ev x (g * k) = (levelQuotientRep (S := S) κ hκ).ρ (piQ K' K k)⁻¹ (ev x g) := by
  rw [← map_inv, levelQuotientRep_rho]; exact (hI.rng (ev x)).1 ⟨x, rfl⟩ k g
def toM : 𝓜.V →+ (equivariantFunctionRep D ι (levelQuotientRep (S := S) κ hκ)).V where
  toFun x := mkM D ι _ (ev x) (fun k g => equiv_of κ hκ hI k g x)
  map_zero' := equivariantFunctionRep_ext D ι fun g => by show ev 0 g = 0; rw [map_zero]; rfl
  map_add' x y := equivariantFunctionRep_ext D ι fun g => by show ev (x + y) g = ev x g + ev y g; rw [map_add]; rfl
theorem valM_toM (x : 𝓜.V) (g : 𝒢) : equivariantFunctionVal D ι (toM κ hκ D hI x) g = ev x g := rfl
theorem toM_bijective : Function.Bijective (toM κ hκ D hI) := by
  refine ⟨fun x y h => hI.inj (funext fun g => ?_), fun v => ?_⟩
  · rw [← valM_toM κ hκ D hI x g, ← valM_toM κ hκ D hI y g, h]
  · obtain ⟨x, hx⟩ := (hI.rng (equivariantFunctionVal D ι v)).2 fun k g => by
      rw [isEquiv_equivariantFunctionVal D ι v k g, ← map_inv, levelQuotientRep_rho]
    exact ⟨x, equivariantFunctionRep_ext D ι fun g => by rw [valM_toM, hx]⟩
def inducedModuleAddEquiv : (equivariantFunctionRep D ι (levelQuotientRep (S := S) κ hκ)).V ≃+ 𝓜.V := (AddEquiv.ofBijective _ (toM_bijective κ hκ D hI)).symm
theorem toM_inducedModuleAddEquiv (v : (equivariantFunctionRep D ι (levelQuotientRep (S := S) κ hκ)).V) : toM κ hκ D hI (inducedModuleAddEquiv κ hκ D hI v) = v :=
  (AddEquiv.ofBijective _ (toM_bijective κ hκ D hI)).apply_symm_apply v
theorem toM_rho (γ : Γ) (x : 𝓜.V) : toM κ hκ D hI (𝓜.ρ γ x) = (equivariantFunctionRep D ι (levelQuotientRep (S := S) κ hκ)).ρ γ (toM κ hκ D hI x) :=
  equivariantFunctionRep_ext D ι fun g => hI.act γ x g
theorem eps_rho (γ : Γ) (v : (equivariantFunctionRep D ι (levelQuotientRep (S := S) κ hκ)).V) :
    inducedModuleAddEquiv κ hκ D hI ((equivariantFunctionRep D ι (levelQuotientRep (S := S) κ hκ)).ρ γ v) = 𝓜.ρ γ (inducedModuleAddEquiv κ hκ D hI v) :=
  (toM_bijective κ hκ D hI).1 (by rw [toM_inducedModuleAddEquiv, toM_rho, toM_inducedModuleAddEquiv])
theorem eps_smul (fT : T → T') (hop : ∀ r x g, ev (fT r • x) g = transl M (a'.op r) (ev x) g) (r : T)
    (v : (equivariantFunctionRep D ι (levelQuotientRep (S := S) κ hκ)).V) : inducedModuleAddEquiv κ hκ D hI (r • v) = fT r • inducedModuleAddEquiv κ hκ D hI v := by
  refine (toM_bijective κ hκ D hI).1 ?_
  rw [toM_inducedModuleAddEquiv]
  refine equivariantFunctionRep_ext D ι fun g => ?_
  have hv : ev (inducedModuleAddEquiv κ hκ D hI v) = equivariantFunctionVal D ι v := funext fun g' => by rw [← valM_toM κ hκ D hI, toM_inducedModuleAddEquiv]
  rw [valM_toM, hop, hv]
  rfl
end iso
theorem indM_res_subgroup {ι : Γ →* 𝒢} {𝓜 : Rep.{0} T' Γ} {ev : 𝓜.V →+ (𝒢 → M)} (hI : AutomorphicCohomology.IsInducedFunctionModule ι K κ 𝓜 ev) (H : Subgroup Γ) :
    AutomorphicCohomology.IsInducedFunctionModule (ι.comp H.subtype) K κ (Rep.res H.subtype 𝓜) ev where
  inj := hI.inj
  rng := hI.rng
  act γ x g := hI.act γ.1 x g
  sca := hI.sca
end InducedModuleRestriction
end AutomorphicCohomology
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing MvPowerSeries

noncomputable section
namespace Classicality
namespace WeightRingMaximalIdeal
section
variable {R : Type} [CommRing R]

theorem sup_pow_le_sup_pow_right (A B : Ideal R) (r : ℕ) : (A ⊔ B) ^ r ≤ A ⊔ B ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    calc (A ⊔ B) ^ (r + 1) = (A ⊔ B) ^ r * (A ⊔ B) := by rw [pow_succ]
    _ ≤ (A ⊔ B ^ r) * (A ⊔ B) := Ideal.mul_mono_left ih
    _ ≤ A ⊔ B ^ (r + 1) := by
      rw [Ideal.sup_mul, Ideal.mul_sup (B ^ r) A B, pow_succ]
      apply sup_le
      · exact le_sup_of_le_left (Ideal.mul_le_left (I := A) (J := A ⊔ B))
      · apply sup_le
        · exact le_sup_of_le_left (Ideal.mul_le_right (I := B ^ r) (J := A))
        · exact le_sup_right
end

section
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem maxLe2 (fd : FiniteDimensional ℚ_[l] E) {ϖ : OE E} (hϖ : Irreducible ϖ) [IsLocalRing (OE E)] :
    maximalIdeal (PS E 2) ≤
      Ideal.ofList (([0, 1] : List (Fin 2)).map X) ⊔ Ideal.span {(C ϖ : PS E 2)} := by
  intro f hf
  rw [VariableIdealRegularity.memI]
  intro m hm
  have hm0 : m = 0 := Finsupp.ext fun j => hm j (by fin_cases j <;> simp)
  subst hm0
  rw [coeff_zero_eq_constantCoeff_apply]
  exact IntegerRingPowerSeriesRegularity.dvd_of_max fd hϖ (LocalLiftingRing.A.mem_max.1 hf)

theorem finite_quotient_of_X_mem_of_C_pow_mem (fd : FiniteDimensional ℚ_[l] E) {ϖ : OE E} (hϖ : Irreducible ϖ) [IsLocalRing (OE E)] (r : ℕ)
    (K : Ideal (PS E 2)) (hX : ∀ j : Fin 2, (X j : PS E 2) ∈ K) (hC : (C (ϖ ^ r) : PS E 2) ∈ K) :
    Finite (PS E 2 ⧸ K) := by
  have hle : maximalIdeal (PS E 2) ^ r ≤ K := by
    refine le_trans (Ideal.pow_right_mono (maxLe2 fd hϖ) r) (le_trans (sup_pow_le_sup_pow_right _ _ r) ?_)
    rw [Ideal.span_singleton_pow, ← map_pow]
    refine sup_le (Ideal.span_le.2 fun x hx => ?_) ((Ideal.span_singleton_le_iff_mem _).2 hC)
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    exact hX j
  have : Finite (PS E 2 ⧸ maximalIdeal (PS E 2) ^ r) := PolarisedDeformation.ca2.fin_pow fd (LocalLiftingRing.A.mvPowerSeriesCompleteLocal fd (Fin 2)) r
  exact Finite.of_surjective _ (Ideal.Quotient.factor_surjective (S := maximalIdeal (PS E 2) ^ r) hle)

theorem regB_uniformizer_X_zero_X_one (fd : FiniteDimensional ℚ_[l] E) {ϖ : OE E} (hϖ : Irreducible ϖ) [IsLocalRing (OE E)] :
    T.RegularModuloPowers (C ϖ : PS E 2) [] [X 0, X 1] := fun r => by
  rw [← map_pow]
  have hw := VariablesWeaklyRegular.wrX (σ := Fin 2) (O := OE E) ([0, 1] : List (Fin 2)) [] (by decide) (ϖ ^ r)
  simp only [List.map_nil, List.map_cons] at hw
  refine ⟨hw, finite_quotient_of_X_mem_of_C_pow_mem fd hϖ r _ (fun j => ?_) ?_⟩
  · apply Ideal.mem_sup_right
    apply Ideal.subset_span
    fin_cases j <;> simp
  · exact Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))

theorem wrC (b : OE E) (hb : b ≠ 0) : RingTheory.Sequence.IsWeaklyRegular (PS E 2) ([] ++ [(C b : PS E 2)]) := by
  have := VariablesWeaklyRegular.isWeaklyRegular_map_X_append_C (σ := Fin 2) (O := OE E) [] (by simp) (b := b) fun c hc => (mul_eq_zero.1 hc).resolve_left hb
  simpa using this

theorem xMax [IsLocalRing (PS E 2)] (i : Fin 2) : (X i : PS E 2) ∈ maximalIdeal (PS E 2) := by
  rw [mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff]
  simp
end
end WeightRingMaximalIdeal
end Classicality
end
end
