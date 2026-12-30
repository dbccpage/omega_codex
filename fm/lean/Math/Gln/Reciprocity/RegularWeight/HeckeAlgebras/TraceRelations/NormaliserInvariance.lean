import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic.Group
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TraceRelations.TraceSurjective
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.TraceCharacterisation
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.UProductsTraceRelation
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.LevelCochains.FunctionSpaces
section

set_option linter.unusedVariables false
namespace Classicality
namespace CosetSumRightInvariance

theorem sum_right {G V : Type} [Group G] [AddCommMonoid V] (H : Subgroup G) (Y : Finset G) (F : G → V) (d : G)
    (hF : ∀ y, ∀ k ∈ H, F (y * k) = F y) (hd : ∀ k ∈ H, d * k * d⁻¹ ∈ H)
    (hrep : ∀ y ∈ Y, ∃ y', y' ∈ Y ∧ y'⁻¹ * (y * d) ∈ H)
    (huniq : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, y₂⁻¹ * y₁ ∈ H → y₁ = y₂) :
    ∑ y ∈ Y, F (y * d) = ∑ y ∈ Y, F y := by
  classical
  let φ : ∀ y ∈ Y, G := fun y hy => (hrep y hy).choose
  have hφY : ∀ y hy, φ y hy ∈ Y := fun y hy => (hrep y hy).choose_spec.1
  have hφH : ∀ y hy, (φ y hy)⁻¹ * (y * d) ∈ H := fun y hy => (hrep y hy).choose_spec.2
  have hinj : ∀ a₁ ha₁ a₂ ha₂, φ a₁ ha₁ = φ a₂ ha₂ → a₁ = a₂ := by
    intro a₁ ha₁ a₂ ha₂ he
    have h1 := hφH a₁ ha₁
    have h2 := hφH a₂ ha₂
    rw [he] at h1
    have h3 := H.mul_mem (H.inv_mem h2) h1
    have h4 := hd _ h3
    have e : d * (((φ a₂ ha₂)⁻¹ * (a₂ * d))⁻¹ * ((φ a₂ ha₂)⁻¹ * (a₁ * d))) * d⁻¹ = a₂⁻¹ * a₁ := by group
    rw [e] at h4
    exact huniq a₁ ha₁ a₂ ha₂ h4
  have hsurj : ∀ b ∈ Y, ∃ a ha, φ a ha = b := fun b hb => by
    obtain ⟨a, ha, hab⟩ := Finset.surj_on_of_inj_on_of_card_le φ hφY (fun a₁ a₂ ha₁ ha₂ h => hinj a₁ ha₁ a₂ ha₂ h) le_rfl b hb
    exact ⟨a, ha, hab.symm⟩
  refine Finset.sum_bij φ hφY hinj hsurj fun y hy => ?_
  have e : y * d = φ y hy * ((φ y hy)⁻¹ * (y * d)) := by group
  rw [e, hF _ _ (hφH y hy)]

end CosetSumRightInvariance
end Classicality
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq)
open NormFunctor (LvJ IsHyperspecialOutsideLevel MaximalCompactAtQ IwahoriPowerSubgroupPi GQ IwQ)
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace TraceRelationsConjugate
open T
section
variable {L : Fld} [NumberField L] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ₂ : AuxiliaryLocalData L l (q + q) U} {n : ℕ}

theorem diamondElementPi_mem_iwahori (i : Fin q) (b : Fin m) : NormFunctor.diamondElementPi (Λ₂.u n) (Fin.natAdd q i, b) ∈ IwQ (Λ₂.w n) m :=
  NormFunctor.AntitoneHeckeRelation.diamondElementPi_mem_iwahoriPi (fun j => (Λ₂.tw n j).unit) _

theorem d_one (i j : Fin q) (b : Fin m) : NormFunctor.diamondElementPi (Λ₂.u n) (Fin.natAdd q i, b) (Fin.castAdd q j) = 1 := by
  unfold NormFunctor.diamondElementPi
  exact Pi.mulSingle_eq_of_ne (by intro h; rw [Fin.ext_iff] at h; simp at h; omega) _

theorem rep_d {Y : Finset (GQ (Λ₂.w n) m)} (hY : TraceMapCharacterisation.IsRep Λ₂ m n Y) (i : Fin q) (b : Fin m) :
    ∀ y ∈ Y, ∃ y', y' ∈ Y ∧ y'⁻¹ * (y * NormFunctor.diamondElementPi (Λ₂.u n) (Fin.natAdd q i, b)) ∈ IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n) := by
  intro y hy
  have hk : y * NormFunctor.diamondElementPi (Λ₂.u n) (Fin.natAdd q i, b) ∈ MaximalCompactAtQ (Λ₂.w n) m :=
    mul_mem (hY.1 y hy).1 (NormFunctor.PermutationDoubleCosets.iwahoriPi_le_maximalCompactAtQ (diamondElementPi_mem_iwahori i b))
  have h1 : ∀ j, (y * NormFunctor.diamondElementPi (Λ₂.u n) (Fin.natAdd q i, b)) (Fin.castAdd q j) = 1 := fun j => by
    rw [Pi.mul_apply, (hY.1 y hy).2 j, d_one, mul_one]
  obtain ⟨y', ⟨hy', hr⟩, -⟩ := hY.2 _ hk h1
  exact ⟨y', hy', hr⟩

theorem rep_uniq {Y : Finset (GQ (Λ₂.w n) m)} (hY : TraceMapCharacterisation.IsRep Λ₂ m n Y) :
    ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, y₂⁻¹ * y₁ ∈ IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n) → y₁ = y₂ := by
  intro y₁ h₁ y₂ h₂ h
  obtain ⟨y, -, hu⟩ := hY.2 y₁ (hY.1 y₁ h₁).1 (hY.1 y₁ h₁).2
  rw [hu y₁ ⟨h₁, by rw [inv_mul_cancel]; exact one_mem _⟩, hu y₂ ⟨h₂, h⟩]
end
theorem trGenC : TraceRelations.TrGenC := by
  intro L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc
    n X Y hY i b x₂ z
  have hf := (Pk₂.hC.rng n X _).1 ⟨x₂, rfl⟩
  unfold TraceMapCharacterisation.trZ
  have e1 : ∀ y, Pk₂.e n X ((𝒬₂.δ J n (Fin.natAdd q i, b) : 𝒬₂.R J n) • x₂) (((𝒬₂.D n).j y)⁻¹ • z) =
      (fun y => Pk₂.e n X x₂ (((𝒬₂.D n).j y)⁻¹ • z)) (y * NormFunctor.diamondElementPi (Λ₂.u n) (Fin.natAdd q i, b)) := fun y => by
    show _ = Pk₂.e n X x₂ (((𝒬₂.D n).j (y * NormFunctor.diamondElementPi (Λ₂.u n) (Fin.natAdd q i, b)))⁻¹ • z)
    rw [Pk₂.hC.dia, smul_smul, map_mul, mul_inv_rev]
  simp only [e1]
  refine CosetSumRightInvariance.sum_right (IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n)) Y (fun y => Pk₂.e n X x₂ (((𝒬₂.D n).j y)⁻¹ • z)) _ (fun y k hk => ?_)
    (fun k hk => (NormFunctor.AntitoneHeckeRelation.iwahori_normalizes_powerSubgroup (TraceRelationsConjugate.diamondElementPi_mem_iwahori i b)).2 k hk) (TraceRelationsConjugate.rep_d hY i b) (TraceRelationsConjugate.rep_uniq hY)
  show Pk₂.e n X x₂ (((𝒬₂.D n).j (y * k))⁻¹ • z) = Pk₂.e n X x₂ (((𝒬₂.D n).j y)⁻¹ • z)
  rw [map_mul, mul_inv_rev, ← smul_smul]
  exact hf _ (inv_mem (DoubleCosetTranslateLift.j_mem (𝒬₂.D n) ((NormFunctor.PermutationDoubleCosets.iwahoriPowerSubgroupPi_le_iwahoriPi _).trans NormFunctor.PermutationDoubleCosets.iwahoriPi_le_maximalCompactAtQ) hk)) _

end TraceRelationsConjugate
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq)
open NormFunctor (LvJ IsHyperspecialOutsideLevel MaximalCompactAtQ IwahoriPowerSubgroupPi GQ IwQ)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace IwahoriTorusOperators
open T
def TorusOperatorsPreserveIwahoriTrace : Prop := ForallGLData fun L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp => ∀ (Λ₂ : AuxiliaryLocalData L l (q + q) U)
  (𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)) ix₂ (c₂ : ℕ → PlaceRankIndex (q + q) m → Fin h → LaurentRingAtQ O (q + q) m) (Pk₂ : CochainPackage 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) η c₂) (hD : IsDbl Λ Λ₂),
  GeneralLinearGlobalData 𝒬₂ Jl ix₂ → (∀ n, Λ.κ n = 0 ∨ (l : A) ^ n ∈ J ^ Λ.κ n) → (∀ n j, ∃ i, ix n i = ix₂ n j) →
  (∀ n i, (∀ k ≤ m, 0 < k → ∃ j, ix n j = (cP (Λ.w n i), k, true)) ∧ ∃ j, ix n j = (cP (Λ.w n i), m, false)) →
  (∀ n i b a, c₂ n (Fin.castAdd q i, b) a = extendLaurent (c n (i, b) a) ∧ c₂ n (Fin.natAdd q i, b) a = 0) →
  ∀ n (z : PlaceRankIndex q m), IwahoriTrace.PreservesIwahoriTraceRelation hD Pk Pk₂ n (𝒬.t J n z : 𝒬.R J n) (𝒬₂.t J n (Fin.castAdd q z.1, z.2) : 𝒬₂.R J n) ∧
    IwahoriTrace.PreservesIwahoriTraceRelation hD Pk Pk₂ n ((𝒬.t J n z)⁻¹ : (𝒬.R J n)ˣ) ((𝒬₂.t J n (Fin.castAdd q z.1, z.2))⁻¹ : (𝒬₂.R J n)ˣ)
def UPresQc : Prop := ForallGLData fun L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp => ∀ (Λ₂ : AuxiliaryLocalData L l (q + q) U)
  (𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)) ix₂ (c₂ : ℕ → PlaceRankIndex (q + q) m → Fin h → LaurentRingAtQ O (q + q) m) (Pk₂ : CochainPackage 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) η c₂) (hD : IsDbl Λ Λ₂),
  GeneralLinearGlobalData 𝒬₂ Jl ix₂ → (∀ n, Λ.κ n = 0 ∨ (l : A) ^ n ∈ J ^ Λ.κ n) → (∀ n j, ∃ i, ix n i = ix₂ n j) →
  (∀ n i, (∀ k ≤ m, 0 < k → ∃ j, ix n j = (cP (Λ.w n i), k, true)) ∧ ∃ j, ix n j = (cP (Λ.w n i), m, false)) →
  (∀ n i b a, c₂ n (Fin.castAdd q i, b) a = extendLaurent (c n (i, b) a) ∧ c₂ n (Fin.natAdd q i, b) a = 0) →
  ∀ n (z : PlaceRankIndex q m) X (Y : Finset (GQ (Λ₂.w n) m)), (∀ y ∈ Y, ∀ i, y (Fin.castAdd q i) = 1) → ∀ x x₂,
    TracePreservingOperators.Rel hD Pk Pk₂ n X Y x x₂ → TracePreservingOperators.Rel hD Pk Pk₂ n X Y
      ((∏ i ∈ TameTaylorWilesSystems.firstS m (z.2.val + 1), (𝒬.t J n (z.1, i) : 𝒬.R J n)) • x)
      ((∏ i ∈ TameTaylorWilesSystems.firstS m (z.2.val + 1), (𝒬₂.t J n (Fin.castAdd q z.1, i) : 𝒬₂.R J n)) • x₂)
end IwahoriTorusOperators
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory IsDedekindDomain
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq)
open NormFunctor (LvJ IsHyperspecialOutsideLevel MaximalCompactAtQ IwahoriPowerSubgroupPi GQ piQ)
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace UOperatorTracePreservation
open T CoefficientCastHom BottomLevelComparison LocalGroupInclusion
section
variable {L : Fld} [NumberField L] [IsCMField L] {m l q h : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U} {Λ₂ : AuxiliaryLocalData L l (q + q) U}
  {𝒬 : GlobalLevelData Λ m (GLa L m)} {𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)} {O A : Type} [CommRing O] [CommRing A] [Algebra O A] {J : Ideal A}
  {η : Fin h → A} {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m} {c₂ : ℕ → PlaceRankIndex (q + q) m → Fin h → LaurentRingAtQ O (q + q) m}

theorem trace_prod_hecke_castAdd_smul_eq_sum (Pk₂ : CochainPackage 𝒬₂ J (GLq L m) (AdelicGLBiSet L m) η c₂) (n : ℕ) (hw : ∀ i, Λ.w n i = Λ₂.w n (Fin.castAdd q i))
    (X : ModuleCat.{0} A) (Y : Finset (GQ (Λ₂.w n) m)) (hY : ∀ y ∈ Y, ∀ i, y (Fin.castAdd q i) = 1) (x₂ : ((Pk₂.𝒞.F n).obj X).V)
    (z : PlaceRankIndex q m) (Z : Finset (GQ (Λ.w n) m))
    (hDc : (𝒬₂.D n).IsDoubleCosetList (IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n)) (piQ (Λ₂.π n) (Fin.castAdd q z.1) (TameTaylorWilesSystems.firstS m (z.2.val + 1)))
      ((Z.val.map (placesInclusionHom hw)).map (𝒬₂.D n).j)) (g : GLa L m) :
    TraceMapCharacterisation.trZ 𝒬₂ n Y (Pk₂.e n X ((∏ i ∈ TameTaylorWilesSystems.firstS m (z.2.val + 1), (𝒬₂.t J n (Fin.castAdd q z.1, i) : 𝒬₂.R J n)) • x₂))
      (toZ g) = (Z.val.map fun a => trF Pk₂ n X Y x₂ (g * (𝒬₂.D n).j (placesInclusionHom hw a))).sum := by
  have hu := fun z' => Pk₂.hC.upOperator n X (Fin.castAdd q z.1, z.2) x₂ z' _ hDc
  dsimp only at hu
  unfold TraceMapCharacterisation.trZ trF TraceMapCharacterisation.trZ
  rw [sum_swap]
  apply Finset.sum_congr rfl
  intro y hy
  rw [hu, Multiset.map_map, Multiset.map_map]
  apply congrArg
  apply Multiset.map_congr rfl
  intro a _
  simp only [Function.comp_apply]
  rw [smul_toZ, smul_toZ, smul_toZ, mul_assoc, mul_assoc, ← map_mul, ← map_mul,
    (InclusionDoubleCoset.comm_iota hw y (hY y hy) a).eq]

end

theorem uPresQc : IwahoriTorusOperators.UPresQc := by
  intro L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp hm hG hJ hA hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc
    n z X Y hY x x₂ hR g0
  have hw : ∀ i, Λ.w n i = Λ₂.w n (Fin.castAdd q i) := fun i => (hD.fst n i).1
  have hπ : ∀ i, Λ₂.π n (Fin.castAdd q i) = hw i ▸ Λ.π n i := fun i => (hD.fst n i).2.1
  obtain ⟨Xs, Z, rfl, h1, h2⟩ := NormFunctor.SphericalDoubleCosets₂.exists_doubleCoset_reps_of_finite (𝒬.D n) (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n))
    (piQ (Λ.π n) z.1 (TameTaylorWilesSystems.firstS m (z.2.val + 1))) (NormFunctor.AntitoneHeckeRelation.finite_heckeQuotient_iwahoriPowerSubgroupPi _)
  have hDc₂ := InclusionDoubleCoset.doubleCosetSystem_placesInclusionHom hw (𝒬₂.D n) _ Z h1 h2
  rw [InclusionDoubleCoset.placesInclusionHom_uniformizerDiagonal hw (Λ.π n) (Λ₂.π n) hπ] at hDc₂
  rw [← toZ_ofZ g0]
  generalize ofZ g0 = g
  rw [HeckeProductTraceSums.trace_prod_hecke_smul_eq_cast_sum hD Pk Pk₂ n X Y x x₂ hR z Z ⟨Z, rfl, h1, h2⟩, trace_prod_hecke_castAdd_smul_eq_sum Pk₂ n hw X Y hY x₂ z Z hDc₂]
  congr 1
  apply congrArg
  apply Multiset.map_congr rfl
  intro a _
  have hu := LocalComponentTraceComparison.u_mem hG hG₂ n hw a
  have e1 := inv1 hD Pk Pk₂ n X Y x x₂ hR _ (inv_mem hu) (g * (𝒬₂.D n).j (placesInclusionHom hw a))
  have e0 : ∀ a b : GLa L m, g * b * (a⁻¹ * b)⁻¹ = g * a := fun a b => by group
  rw [e0] at e1
  exact e1

end UOperatorTracePreservation
end Classicality
end
end
