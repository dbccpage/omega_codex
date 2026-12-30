import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriCongruence.ShimuraVarietyStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.Places
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriCongruence.Statement
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriCongruence.TwistInvariance
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.EigenformStatements
import Gln.Functoriality.SmallRank.Adeles.UnitarySimilitudeGroup.Main
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.MassTransportAdjoint
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.GaloisCharacter
section
open scoped Classical NumberField TensorProduct Matrix Topology ComplexConjugate
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori
namespace HeckeUOnIwahoriEigenvector
open UnitarySimilitudeShimura Hk LocalHeckeLift UnitarySimilitudeShimura.Ex
section
variable {Γ : Type} [Group Γ] {K : Subgroup Γ} {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : Γ →* Module.End ℂ V}

theorem hecke_translate_central {φ : Γ → ℤ} (hφ : HFn K φ) {x : V} (hx : x ∈ subgroupFixedVectors K ρ) (c : Γ) (hc : ∀ g, c * g = g * c) :
    hk K ρ (fun δ => φ (δ * c⁻¹)) x = ρ c (hk K ρ φ x) := by
  have e : (fun δ => φ (δ * c⁻¹)) = fun δ => φ (c⁻¹ * δ) := funext fun δ => by
    congr 1
    have := hc δ
    calc δ * c⁻¹ = c⁻¹ * (c * δ) * c⁻¹ := by group
      _ = c⁻¹ * δ := by rw [this]; group
  have hA : ∀ δ ∉ sup hφ, φ δ.out = 0 := fun δ h => by by_contra h'; exact h ((mem_sup hφ).2 h')
  rw [e, hk_apply_eq_sum_of_support_subset _ ((sup hφ).image (c • ·)) (fun η hη => by
      by_contra h; exact hη (mem_img hφ c η h)) x, shift hφ hx c _ subset_rfl, hk_apply_eq_sum_of_support_subset φ (sup hφ) hA x,
    map_sum]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [map_mul, Module.End.mul_apply, map_zsmul]
end

variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AdConj k} {w : Pl k} {E₀ : Fld}
  {ψ : Spl B N w} {j : GLw w N →* FiniteAdelicUnitaryGroup₄ B C}
  {hF : ReducedNormProperties N k B} {hN : Odd N} {π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → Fin 1 → ℂ)} {χ : AdelicCentre₂ C →* ℂˣ}
  {lam : U1 C →* ℂˣ}

variable (hF hN χ) in
def yfAddMonoidHom : (FiniteAdelicUnitaryGroup₄ B C → Fin 1 → ℂ) →+ (UnitarySimilitudeGroupType B C → ℂ) where
  toFun := ExtendedForm hF hN χ
  map_zero' := funext fun g => by simp [ExtendedForm]
  map_add' := Yf_map_add

theorem hk_UF_false_Yf (D : UnitarySimilitudeShimura.Ex.Dat hF hN π χ lam) {f : FiniteAdelicUnitaryGroup₄ B C → Fin 1 → ℂ} (hf : f ∈ π) {K : Subgroup (UnitarySimilitudeGroupType B C)}
    (hK : V.IsIwahoriLevelAt E₀ K ψ) {a : GLw w N →* UnitarySimilitudeGroupType B C} (hI : IsInc ψ a) (hc : ∀ g δ, cwG ψ δ = 1 → Commute (a g) δ)
    (Jj : HeckeEigenvectors.IsLocalSection ψ j) (hy : ExtendedForm hF hN χ f ∈ subgroupFixedVectors K (rt _)) (c : UnitarySimilitudeGroupType B C) (m : ℕ) (t : ℂ)
    (hE : EichlerShimuraIwahori.J.IsIwahoriHeckeEigenfunction C (tr1 _) ψ (IwahoriDominantCocharacters.tailNegOneExponents N m) f t) :
    hk K (rt _) (V.IwahoriHeckeFunction K ψ c m false) (ExtendedForm hF hN χ f) = conj t • ExtendedForm hF hN χ f := by
  obtain ⟨J, hJ1, hJ2, hsum⟩ := hE
  have hR : GlobalIwahoriHeckeFunctions.IsIwahoriCosetRepresentatives ψ (V.IwahoriDoubleCoset₂ w N m) J := by rw [← IwahoriDominantCocharacters.iwahoriDoubleCoset_tailNegOneExponents]; exact ⟨hJ1, hJ2⟩
  set Dm : GLw w N → ℤ := (V.IwahoriDoubleCoset₂ w N m).indicator 1 with hDm
  have hD : HFn (IwahoriSubgroupCompactOpen.iwahoriSubgroupGL w N) Dm :=
    GlobalIwahoriHeckeFunctions.heckeFunction_indicator₂ Jj (fun x hx g => IwahoriDominantCocharacters.mul_mem_iwahoriDoubleCoset_left m hx g) (fun x hx g => IwahoriDominantCocharacters.mul_mem_iwahoriDoubleCoset_right m hx g) hR
  have hA : ∀ g, Dm g = if g ∈ V.IwahoriDoubleCoset₂ w N m then 1 else 0 := fun g => by simp [Dm, Set.indicator]
  have S := IwahoriDominantCocharacters.sp_iwahori_of_iwAt hK hI hc
  have e0 : V.IwahoriHeckeFunction K ψ c m false = upW K ψ Dm := by funext δ; simp [V.IwahoriHeckeFunction, Dm]
  rw [e0, localLift_eq_lift hI, S.heckeOperator_lift_eq hD hy]
  have aj : ∀ g, a g = unitaryToSimilitude₃ (j g) := fun g =>
    LocalHeckeLift.isLocalAtPlace_ext ψ (hI g).1 ⟨j g, Jj.gv g, rfl⟩ ((hI g).2.trans (Jj.ii g).symm)
  set ρ : FiniteAdelicUnitaryGroup₄ B C →* Module.End ℂ (UnitarySimilitudeGroupType B C → ℂ) := (rt (UnitarySimilitudeGroupType B C)).comp unitaryToSimilitude₃ with hρ
  have eρ : (rt (UnitarySimilitudeGroupType B C)).comp a = ρ.comp j := MonoidHom.ext fun g => by simp [ρ, aj]
  have hfix : ExtendedForm hF hN χ f ∈ subgroupFixedVectors (IwahoriSubgroupCompactOpen.iwahoriSubgroupGL w N) (ρ.comp j) := mem_subgroupFixedVectors₂.2 fun g hg => by
    rw [← eρ, MonoidHom.comp_apply]; exact mem_subgroupFixedVectors₂.1 hy _ (S.aK g hg)
  rw [eρ, ← GlobalIwahoriHeckeFunctions.sum_representatives_eq_iwahoriHecke Jj hD hA hR hfix]
  have e1 : ∀ b ∈ J, ρ b (ExtendedForm hF hN χ f) = yfAddMonoidHom hF hN χ (act (tr1 _) b f) := fun b _ => by
    simp only [ρ, MonoidHom.comp_apply]
    exact rt_toGU_Yf D hf b
  rw [Finset.sum_congr rfl e1, ← map_sum, hsum]
  exact Yf_smul_eq_conj_smul t f

theorem commute_of_isCentralScalar {c : UnitarySimilitudeGroupType B C} {a : ℚ} (h : IsOppositeCentral E₀ w a c) : ∀ g, c * g = g * c := by
  obtain ⟨z, hz1, -⟩ := h
  obtain ⟨y₁, -, rfl⟩ := exists_adelicCentre_of_val_eq_tmul_one hz1
  exact iZ_mul_comm y₁

theorem hk_UF_Yf (D : UnitarySimilitudeShimura.Ex.Dat hF hN π χ lam) {f : FiniteAdelicUnitaryGroup₄ B C → Fin 1 → ℂ} (hf : f ∈ π) {K : Subgroup (UnitarySimilitudeGroupType B C)}
    (hK : V.IsIwahoriLevelAt E₀ K ψ) {a : GLw w N →* UnitarySimilitudeGroupType B C} (hI : IsInc ψ a) (hc : ∀ g δ, cwG ψ δ = 1 → Commute (a g) δ)
    (Jj : HeckeEigenvectors.IsLocalSection ψ j) (hy : ExtendedForm hF hN χ f ∈ subgroupFixedVectors K (rt _)) {c : UnitarySimilitudeGroupType B C} {q : ℚ} (hcz : IsOppositeCentral E₀ w q c) {z : ℂ}
    (hz : rt _ c (ExtendedForm hF hN χ f) = z • ExtendedForm hF hN χ f) (m : ℕ) (t : ℂ)
    (hE : EichlerShimuraIwahori.J.IsIwahoriHeckeEigenfunction C (tr1 _) ψ (IwahoriDominantCocharacters.tailNegOneExponents N m) f t) (b : Bool) :
    hk K (rt _) (V.IwahoriHeckeFunction K ψ c m b) (ExtendedForm hF hN χ f) = (z ^ (if b then 1 else 0) * conj t) • ExtendedForm hF hN χ f := by
  cases b
  · simp only [Bool.false_eq_true, if_false, pow_zero, one_mul]
    exact hk_UF_false_Yf D hf hK hI hc Jj hy c m t hE
  · simp only [if_true, pow_one]
    have hE' := hE
    obtain ⟨J, hJ1, hJ2, -⟩ := hE
    have hR : GlobalIwahoriHeckeFunctions.IsIwahoriCosetRepresentatives ψ (V.IwahoriDoubleCoset₂ w N m) J := by rw [← IwahoriDominantCocharacters.iwahoriDoubleCoset_tailNegOneExponents]; exact ⟨hJ1, hJ2⟩
    have hD : HFn (IwahoriSubgroupCompactOpen.iwahoriSubgroupGL w N) ((V.IwahoriDoubleCoset₂ w N m).indicator 1) :=
      GlobalIwahoriHeckeFunctions.heckeFunction_indicator₂ Jj (fun x hx g => IwahoriDominantCocharacters.mul_mem_iwahoriDoubleCoset_left m hx g) (fun x hx g => IwahoriDominantCocharacters.mul_mem_iwahoriDoubleCoset_right m hx g) hR
    have S := IwahoriDominantCocharacters.sp_iwahori_of_iwAt hK hI hc
    have hφ : HFn K (V.IwahoriHeckeFunction K ψ c m false) := by
      have e0 : V.IwahoriHeckeFunction K ψ c m false = upW K ψ ((V.IwahoriDoubleCoset₂ w N m).indicator 1) := by funext δ; simp [V.IwahoriHeckeFunction]
      rw [e0, localLift_eq_lift hI]; exact S.heckeFunction_lift hD
    have e1 : V.IwahoriHeckeFunction K ψ c m true = fun δ => V.IwahoriHeckeFunction K ψ c m false (δ * c⁻¹) := by funext δ; simp [V.IwahoriHeckeFunction]
    rw [e1, hecke_translate_central hφ hy c (commute_of_isCentralScalar hcz), hk_UF_false_Yf D hf hK hI hc Jj hy c m t hE', map_smul, hz,
      smul_smul, mul_comm]
end HeckeUOnIwahoriEigenvector
end EichlerShimuraIwahori
end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology ComplexConjugate
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A WithZero Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori
namespace CentralUnitsIwahoriExtension
open UnitarySimilitudeShimura UnitarySimilitudeShimura.E

def CentralUnitsMemLevel (E₀ : Fld) {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
    [StarModule k B] {C : AdConj k} (K : Subgroup (UnitarySimilitudeGroupType B C)) (w : Pl k) : Prop :=
  ∀ (a : ℚ) δ, Valued.v (a : Ew k w) = 1 → IsOppositeCentral E₀ w a δ → δ ∈ K

open UnitarySimilitudeShimura.Ex in
theorem iExt (hS : StSoft) (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
    [StarRing B] [StarModule k B] [FiniteDimensional k B] (N : ℕ) [NeZero N] (C : AdConj k) (S : Finset (Pl k))
    (π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → Fin 1 → ℂ)) (hH : Hyp k E₀ B N C S) (hc : Const (RationalPoints B C) (tr1 _) π)
    (hm : MultOne C (tr1 _) π) (hg : Gen C N (tr1 _) π) (w₀ : Pl k) (ψ₀ : Spl B N w₀) (α : Fin N → ℂ)
    (hs : SplitE E₀ w₀) (hp : EichlerShimuraIwahori.J.HasIwahoriRefinement C (tr1 _) π ψ₀ α) :
    ∃ (P : Submodule ℂ (UnitarySimilitudeGroupType B C → ℂ)) (ω : WeilDeligneTheory.IdeleGroup₄ k →* ℂˣ),
    ConstU P ∧ IsExt π P ∧ HasMultiplicityOneRegular P ∧ HasGenericSplitParameters N P ∧ ClassFieldsTheory.IsOpenKernelHeckeCharacter₃ ω ∧ (∃ m, 0 < m ∧ ∀ y, ω y ^ m = 1) ∧
    (∃ K₁ : Subgroup (UnitarySimilitudeGroupType B C), IsOpen (K₁ : Set (UnitarySimilitudeGroupType B C)) ∧ IsCompact (K₁ : Set (UnitarySimilitudeGroupType B C)) ∧ V.IsIwahoriLevelAt E₀ K₁ ψ₀ ∧
      ∃ y ∈ P, y ≠ 0 ∧ y ∈ subgroupFixedVectors K₁ (rt _) ∧ ∀ K : Subgroup (UnitarySimilitudeGroupType B C), K ≤ K₁ → V.IsIwahoriLevelAt E₀ K ψ₀ →
        ∀ (c : UnitarySimilitudeGroupType B C) (q : ℚ) (z : ℂ), IsOppositeCentral E₀ w₀ q c → rt _ c y = z • y → ∀ (m : ℕ) (b : Bool),
          hk K (rt _) (V.IwahoriHeckeFunction K ψ₀ c m b) y = (z ^ (if b then 1 else 0) * conj (NonPolarizableAndCovers.refinementEigenvalue w₀ α (IwahoriDominantCocharacters.tailNegOneExponents N m))) • y) ∧
    ∀ w (K : Subgroup (UnitarySimilitudeGroupType B C)), SplitE E₀ w → CentralUnitsMemLevel E₀ K w → P ⊓ subgroupFixedVectors K (rt _) ≠ ⊥ → ClassFieldsTheory.UnrAt ω w ∧
      ∀ c (b : (w.adicCompletion k)ˣ), IsOppositeCentral E₀ w ((qw w : ℚ)⁻¹) c → WeilDeligneTheory.F.od b = 1 →
        ∀ y ∈ P, rt _ c y = ((ω (WeilDeligneTheory.F.atI w b) : ℂˣ) : ℂ) • y := by
  have hn : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hN := hH.odd
  have hB := hH.base
  have hF : ReducedNormProperties N k B := reducedNormStatement_holds N k B hn hH.dat.central hH.dat.dim
  have fdE : FiniteDimensional ℚ E₀ := FiniteDimensional.of_injective
    (IntermediateField.inclusion hB.le).toLinearMap (IntermediateField.inclusion hB.le).injective
  have : NumberField E₀ := { to_finiteDimensional := fdE }
  obtain ⟨-, -, hsplit, -, hK⟩ := hS k E₀ B N C S hH
  obtain ⟨a, hI, ha, hcw, hcomm⟩ := hsplit w₀ ψ₀ (HeckeEigenvectors.split_ne hs)
  obtain ⟨j, Jj⟩ := HeckeEigenvectors.exists_isLocalSection (B := B) (C := C) (N := N) (HeckeEigenvectors.split_ne hs) ψ₀
  obtain ⟨lam, hl1, hl2, ⟨V₀, hVo, hVc, hVl⟩, m, hm0, hlm⟩ := exists_lam hc
  obtain ⟨M, hM, hW⟩ := exists_M hVo hVl
  have hKo := UnitarySimilitudeShimura.Ex.lev_open hF hN hVo hM
  have hKc := UnitarySimilitudeShimura.Ex.lev_cpt hF hN hVo hVc hM
  obtain ⟨X, hX⟩ := (hK _ hKo hKc).1
  obtain ⟨χ, h1, h2, h3, h4, m', hm', h5⟩ := exists_chi hF hN hB hl2 hW w₀ hm0 hlm
    (fun b hb => (UnitarySimilitudeShimura.Ex.mem_lev.1 hb).2) hX
  have D : UnitarySimilitudeShimura.Ex.Dat hF hN π χ lam := ⟨hc, hl1, h1, fun u => conj_unit hm0 (hlm u), h2⟩
  obtain ⟨hα, f, hf, f0, hKw, hEig⟩ := hp
  obtain ⟨K₁, o1, c1, g1, hy1⟩ := IwahoriLevelSubgroup.iwahori_level_properties D hM h3 h4 ψ₀ hI ha hcw hcomm hf f0 hKw
  refine ⟨ExtendedFormSpace hF hN π χ, om hB χ, ConstU_Pm D hM h3, IsExt_Pm D, MultU_Pm D hm hVo hVc, regular_of_isExtension (IsExt_Pm D) hg,
    Hk_om hB hM h3 h2, ⟨m', hm', ideleCharacter_pow_eq_one hB h5⟩,
    ⟨K₁, o1, c1, g1, ExtendedForm hF hN χ f, ⟨f, hf, rfl⟩, fun e => f0 (eq_zero_of_Yf_eq_zero D hf e), hy1, ?_⟩, ?_⟩
  · intro K hKle hK' c q z hcz hz n b
    exact HeckeUOnIwahoriEigenvector.hk_UF_Yf D hf hK' hI hcomm Jj (fixedVectors_anti hKle _ hy1) hcz hz n _
      (hEig _ (IwahoriDominantCocharacters.antitone_tailNegOneExponents N n)) b
  · intro w K hsw hG hne
    obtain ⟨y₀, ⟨⟨f₁, hf₁, rfl⟩, hfix⟩, y0⟩ := (Submodule.ne_bot_iff _).1 hne
    have hY : ∀ y ∈ OppositeSimilitudeUnits C E₀ w, χ y = 1 := fun y hy => by
      obtain ⟨b, hb, hcomp⟩ := hy
      have hmem : iZ (B := B) y ∈ K := hG b _ hb ⟨_, coe_iZ y, hcomp⟩
      have e := Hk.mem_subgroupFixedVectors₂.1 hfix _ hmem
      obtain ⟨x, hx⟩ := Function.ne_iff.1 y0
      have e2 := congrFun e x
      rw [rightTranslation_apply_eq, Yf_mul_iZ_eq_char_mul D hf₁] at e2
      refine Units.ext (mul_right_cancel₀ hx ?_)
      rw [e2, Units.val_one, one_mul]
    refine ⟨UnrAt_om hB hsw hM h3 hY, fun c b hcz hb y hy => ?_⟩
    obtain ⟨z, hz1, hz2⟩ := hcz
    obtain ⟨y₁, e1, rfl⟩ := exists_adelicCentre_of_val_eq_tmul_one hz1
    obtain ⟨f₂, hf₂, rfl⟩ := hy
    rw [← ideleCharacter_uniformizer hB hsw hM h3 hY (y₀ := y₁) (by rw [e1]; exact hz2) hb]
    funext x
    rw [rightTranslation_apply_eq, Yf_mul_iZ_eq_char_mul D hf₂]
    rfl

end CentralUnitsIwahoriExtension
end EichlerShimuraIwahori
end
end
section
open scoped NumberField Classical ComplexConjugate
open NumberField Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori
namespace RefinementHeckePolynomial
variable {k : Fld} [NumberField k] {N : ℕ}

theorem cpow_sum' {ι : Type} {x : ℂ} (hx : x ≠ 0) (s : Finset ι) (f : ι → ℂ) :
    x ^ (∑ i ∈ s, f i) = ∏ i ∈ s, x ^ f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, Complex.cpow_add _ _ hx, ih]

def tf (w : Pl k) (α : Fin N → ℂ) (j : Fin N) : ℂ := ((SymplecticTransfer.qv w : ℝ) : ℂ) ^ (-AutomorphicRepresentationsGL.rhoB N j) * (α j)⁻¹

theorem heckeUEigenvalue_tail_eq_prod (w : Pl k) (α : Fin N → ℂ) (hq : ((SymplecticTransfer.qv w : ℝ) : ℂ) ≠ 0) (m : ℕ) :
    NonPolarizableAndCovers.refinementEigenvalue w α (IwahoriDominantCocharacters.tailNegOneExponents N m) = ∏ j : Fin N, if m ≤ (j : ℕ) then tf w α j else 1 := by
  unfold NonPolarizableAndCovers.refinementEigenvalue
  rw [cpow_sum' hq, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [IwahoriDominantCocharacters.tailNegOneExponents, tf]
  by_cases h : (j : ℕ) < m
  · rw [if_pos h, if_neg (by omega)]
    simp
  · rw [if_neg h, if_pos (by omega)]
    simp [mul_neg]

theorem prod_step (g : Fin N → ℂ) (i : ℕ) (hi : i < N) :
    (∏ j : Fin N, if i ≤ (j : ℕ) then g j else 1) = g ⟨i, hi⟩ * ∏ j : Fin N, if i + 1 ≤ (j : ℕ) then g j else 1 := by
  have e : ∀ j : Fin N, (if i ≤ (j : ℕ) then g j else 1) =
      (if j = ⟨i, hi⟩ then g j else 1) * (if i + 1 ≤ (j : ℕ) then g j else 1) := fun j => by
    by_cases h1 : j = ⟨i, hi⟩
    · subst h1; simp
    · have h2 : (j : ℕ) ≠ i := fun e => h1 (Fin.ext e)
      rw [if_neg h1, one_mul]
      by_cases h3 : i ≤ (j : ℕ)
      · rw [if_pos h3, if_pos (by omega)]
      · rw [if_neg h3, if_neg (by omega)]
  rw [Finset.prod_congr rfl fun j _ => e j, Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ]
  simp

theorem heckeUEigenvalue_tail_succ (w : Pl k) (α : Fin N → ℂ) (hq : ((SymplecticTransfer.qv w : ℝ) : ℂ) ≠ 0) (i : ℕ) (hi : i < N) :
    NonPolarizableAndCovers.refinementEigenvalue w α (IwahoriDominantCocharacters.tailNegOneExponents N i) = tf w α ⟨i, hi⟩ * NonPolarizableAndCovers.refinementEigenvalue w α (IwahoriDominantCocharacters.tailNegOneExponents N (i + 1)) := by
  rw [heckeUEigenvalue_tail_eq_prod w α hq, heckeUEigenvalue_tail_eq_prod w α hq, prod_step _ i hi]

theorem uEigenvalue_tailNegOneExponents_ne_zero (w : Pl k) (α : Fin N → ℂ) (hq : ((SymplecticTransfer.qv w : ℝ) : ℂ) ≠ 0) (hα : ∀ i, α i ≠ 0) (m : ℕ) :
    NonPolarizableAndCovers.refinementEigenvalue w α (IwahoriDominantCocharacters.tailNegOneExponents N m) ≠ 0 := by
  rw [heckeUEigenvalue_tail_eq_prod w α hq]
  refine Finset.prod_ne_zero_iff.2 fun j _ => ?_
  split_ifs
  · exact mul_ne_zero (fun h => hq ((Complex.cpow_eq_zero_iff _ _).1 h).1) (inv_ne_zero (hα j))
  · exact one_ne_zero

theorem fac_term (v e z v' : ℂ) (hv : v ≠ 0) :
    X * Polynomial.C v - Polynomial.C (e * (z * v')) = Polynomial.C v * (X - Polynomial.C (z * (e * v' / v))) := by
  rw [mul_sub, ← Polynomial.C_mul, mul_comm (Polynomial.C v) X]
  congr 2
  field_simp

theorem conj_torusEigenvalue_eq (w : Pl k) (α : Fin N → ℂ) (i : Fin N) :
    conj (tf w α i) = ((SymplecticTransfer.qv w : ℝ) : ℂ) ^ (-AutomorphicRepresentationsGL.rhoB N i) * (conj (α i))⁻¹ := by
  have hx : (0 : ℝ) ≤ SymplecticTransfer.qv w := by unfold SymplecticTransfer.qv; positivity
  have e : -AutomorphicRepresentationsGL.rhoB N i = (((i : ℕ) : ℝ) - ((N : ℝ) - 1) / 2 : ℝ) := by
    simp only [AutomorphicRepresentationsGL.rhoB]; push_cast; ring
  rw [tf, map_mul, map_inv₀, e, ← Complex.ofReal_cpow hx, Complex.conj_ofReal]

theorem q_pow (w : Pl k) (hq : ((SymplecticTransfer.qv w : ℝ) : ℂ) ≠ 0) (i : ℕ) (hi : i < N) :
    ((SymplecticTransfer.qv w : ℝ) : ℂ) ^ (N - 1 - i) * ((SymplecticTransfer.qv w : ℝ) : ℂ) ^ (-AutomorphicRepresentationsGL.rhoB N ⟨i, hi⟩) =
      ((SymplecticTransfer.qv w : ℝ) : ℂ) ^ (((N : ℂ) - 1) / 2) := by
  rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ hq]
  congr 1
  simp only [AutomorphicRepresentationsGL.rhoB]
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  ring

theorem poly_main (w : Pl k) (α : Fin N → ℂ) (hq : ((SymplecticTransfer.qv w : ℝ) : ℂ) ≠ 0) (hα : ∀ i, α i ≠ 0) (z : ℂ) :
    ∏ i ∈ Finset.range N, (X * Polynomial.C (conj (NonPolarizableAndCovers.refinementEigenvalue w α (IwahoriDominantCocharacters.tailNegOneExponents N (i + 1)))) -
      Polynomial.C (((SymplecticTransfer.qv w : ℝ) : ℂ) ^ (N - 1 - i) * (z * conj (NonPolarizableAndCovers.refinementEigenvalue w α (IwahoriDominantCocharacters.tailNegOneExponents N i))))) =
    Polynomial.C (∏ i ∈ Finset.range N, conj (NonPolarizableAndCovers.refinementEigenvalue w α (IwahoriDominantCocharacters.tailNegOneExponents N (i + 1)))) *
      ∏ i : Fin N, (X - Polynomial.C (z * (((SymplecticTransfer.qv w : ℝ) : ℂ) ^ (((N : ℂ) - 1) / 2) * (conj (α i))⁻¹))) := by
  have hv : ∀ m, conj (NonPolarizableAndCovers.refinementEigenvalue w α (IwahoriDominantCocharacters.tailNegOneExponents N m)) ≠ 0 := fun m =>
    (_root_.map_ne_zero (starRingEnd ℂ)).2 (uEigenvalue_tailNegOneExponents_ne_zero w α hq hα m)
  rw [Finset.prod_congr rfl fun i _ => fac_term _ _ z _ (hv (i + 1)), Finset.prod_mul_distrib, map_prod]
  congr 1
  rw [← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 3
  rw [heckeUEigenvalue_tail_succ w α hq i i.2, map_mul, ← mul_assoc, mul_div_assoc, div_self (hv _), mul_one]
  simp only [Fin.eta]
  rw [conj_torusEigenvalue_eq, ← mul_assoc, q_pow w hq i i.2]

theorem hp_eq (w : Pl k) (α : Fin N → ℂ) (hU : (ms α).map (starRingEnd ℂ) = (ms α).map (·⁻¹)) :
    ∏ i : Fin N, (X - Polynomial.C (((SymplecticTransfer.qv w : ℝ) : ℂ) ^ (((N : ℂ) - 1) / 2) * (conj (α i))⁻¹)) =
      UnitaryTraceFormula.NormalizedHeckePolynomial N w (ms α) := by
  rw [Finset.prod_eq_multiset_prod, UnitaryTraceFormula.NormalizedHeckePolynomial]
  have e1 : Finset.univ.val.map (fun i => X - Polynomial.C (((SymplecticTransfer.qv w : ℝ) : ℂ) ^ (((N : ℂ) - 1) / 2) * (conj (α i))⁻¹)) =
      ((ms α).map (starRingEnd ℂ)).map (fun b => X - Polynomial.C (((SymplecticTransfer.qv w : ℝ) : ℂ) ^ (((N : ℂ) - 1) / 2) * b⁻¹)) := by
    simp [ms, Function.comp_def]
  rw [e1, hU, Multiset.map_map]
  simp [Function.comp_def, ms]

end RefinementHeckePolynomial
end EichlerShimuraIwahori
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori
namespace IwahoriConstituentComparison
open UnitarySimilitudeShimura

def ConstituentRepIwahoriRefined : Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
  [StarRing B] [StarModule k B] [FiniteDimensional k B] (N : ℕ) [NeZero N] (C : AdConj k) (S : Finset (Pl k))
  (I : Inf k B N) (T : Tower C I) (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (K : Subgroup (UnitarySimilitudeGroupType B C))
  (P : Submodule ℂ (UnitarySimilitudeGroupType B C → ℂ)), Hyp k E₀ B N C S → T.Full E₀ → (∃ X : Pack T E₀ l, V.PIw X) → IsOpen (K : Set (UnitarySimilitudeGroupType B C)) → IsCompact (K : Set (UnitarySimilitudeGroupType B C)) →
  (∃ K', T.sm K' ∧ K' ≤ K) →
  ConstU P → P ⊓ subgroupFixedVectors K (rt _) ≠ ⊥ → HasMultiplicityOneRegular P → HasGenericSplitParameters N P →
  ∃ r : Rep N (Ol l), IsRep (Gal k) r ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r) ∧
    (∀ (w : Pl k) (ψ : Spl B N w) (K' : Subgroup (UnitarySimilitudeGroupType B C)) (_ : Model T E₀ K' ψ) (v : Over k w), T.sm K' → K' ≤ K →
      SplitE E₀ w → GoodAt E₀ K' ψ → (l : Zb) ∉ v.P →
      ∀ a y α c (z : ℂ), IsInc ψ a → y ∈ P → y ≠ 0 → EigV w N ((rt _).comp a) y α → IsOppositeCentral E₀ w ((qw w : ℚ)⁻¹) c →
        rt _ c y = z • y → HasFrobeniusCharpoly ι k v.P r (∏ i, (X - Polynomial.C (z * (qw w : ℂ) ^ (N - 1) / α i)))) ∧
    ∀ (w : Pl k) (ψ : Spl B N w) (v : Over k w) (c : UnitarySimilitudeGroupType B C) (y : UnitarySimilitudeGroupType B C → ℂ) (u : ℕ → Bool → ℂ), SplitE E₀ w →
      V.IsIwahoriLevelAt E₀ K ψ → IsOppositeCentral E₀ w ((qw w : ℚ)⁻¹) c → Nonempty (V.IwahoriLevelModel T E₀ K ψ v c) → (l : Zb) ∉ v.P →
      y ∈ P ⊓ subgroupFixedVectors K (rt _) → y ≠ 0 → (∀ j ≤ N, ∀ b, hk K (rt _) (V.IwahoriHeckeFunction K ψ c j b) y = u j b • y) →
      (∀ j ≤ N, ∀ b, u j b ≠ 0) → (∀ j ≤ N, ∀ b, ∃ c : ℕ, IsIntegral ℤ ((qw w : ℂ) ^ c / u j b)) →
      IwN ι k v.P r (∏ i ∈ Finset.range N, (X * Polynomial.C (u (i + 1) false) - Polynomial.C ((qw w : ℂ) ^ (N - 1 - i) * u i true)))

variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdConj k} {S : Finset (Pl k)} {I : Inf k B N}
  {l : ℕ} [Fact l.Prime]

def IsGoodRepUnramifiedClauses (T : Tower C I) (E₀ : Fld) (ι : Ql l ≃+* ℂ) (K : Subgroup (UnitarySimilitudeGroupType B C)) (P : Submodule ℂ (UnitarySimilitudeGroupType B C → ℂ))
    (r : Rep N (Ol l)) : Prop :=
  IsRep (Gal k) r ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r) ∧ ∀ w (ψ : Spl B N w) (_ : Model T E₀ K ψ) (v : Over k w),
    SplitE E₀ w → GoodAt E₀ K ψ → (l : Zb) ∉ v.P → ∀ a y α, IsInc ψ a → y ∈ P → y ≠ 0 → EigV w N ((rt _).comp a) y α →
      HasFrobeniusCharpoly ι k v.P r (∏ i, (X - Polynomial.C ((qw w : ℂ) ^ (N - 1) / α i)))

open UnitarySimilitudeShimura.E in
theorem iso_generic_of_isGoodRepUnramifiedClauses (hSoft : StSoft) (hEig : SphericalEigenvectorExists) (hHk : EHk) (hIso : IsoOfChebotarevBrauerNesbitt) (T : Tower C I) (ι : Ql l ≃+* ℂ)
    (π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → Fin 1 → ℂ)) (hy : Hyp k E₀ B N C S) (hc : Const (RationalPoints B C) (tr1 _) π)
    (hmo : MultOne C (tr1 _) π) (hg : Gen C N (tr1 _) π) (hfull : T.Full E₀) {K K' : Subgroup (UnitarySimilitudeGroupType B C)}
    (sK : T.sm K) (sK' : T.sm K') {P P' : Submodule ℂ (UnitarySimilitudeGroupType B C → ℂ)} (cu : ConstU P) (cu' : ConstU P')
    (ext : IsExt π P) (ext' : IsExt π P') (hK : P ⊓ subgroupFixedVectors K (rt _) ≠ ⊥) (hK' : P' ⊓ subgroupFixedVectors K' (rt _) ≠ ⊥)
    {r r' : Rep N (Ol l)} (gr : IsGoodRepUnramifiedClauses T E₀ ι K P r) (gr' : IsGoodRepUnramifiedClauses T E₀ ι K' P' r') :
    Iso (Gal k) (gen r) (gen r') := by
  obtain ⟨R1, h1⟩ := (hfull K sK).1
  obtain ⟨R2, h2⟩ := (hfull K' sK').1
  have oc := T.small_isOpen_isCompact K sK
  have oc' := T.small_isOpen_isCompact K' sK'
  have hsoft := hSoft k E₀ B N C S hy
  obtain ⟨R3, h3⟩ := (hsoft.2.2.2.2 K oc.1 oc.2).2.2.1 K' oc'.1 oc'.2
  refine hIso k E₀ N l ι r r' hy.base gr.1 gr'.1 gr.2.1 gr'.2.1 ⟨R1 ∪ R2 ∪ R3, fun w hw hs v hl => ?_⟩
  simp only [Finset.mem_union, not_or] at hw
  obtain ⟨ψ, g1, g2⟩ := h3 w hw.2 hs
  obtain ⟨M1⟩ := h1 w hw.1.1 ψ hs g1
  obtain ⟨M2⟩ := h2 w hw.1.2 ψ hs g2
  have hcw : conjPlace k w ≠ w := (hsoft.2.2.2.1 w 1 hs one_ne_zero).1
  obtain ⟨a, ha, -⟩ := hsoft.2.2.1 w ψ hcw
  obtain ⟨y, α, hy1, hy2, he⟩ := hEig k E₀ B N C S P hy cu w ψ a K hs ha oc.1 oc.2 g1 hK
  obtain ⟨y', α', hy1', hy2', he'⟩ := hEig k E₀ B N C S P' hy cu' w ψ a K' hs ha oc'.1 oc'.2 g2 hK'
  have f1 := gr.2.2 w ψ M1 v hs g1 hl a y α ha hy1 hy2 he
  have f2 := gr'.2.2 w ψ M2 v hs g2 hl a y' α' ha hy1' hy2' he'
  have hk := hHk k E₀ B N C S π hy hc hmo hg
  have p1 := hk.2 P w ψ a y α cu ext hs ha hy1 hy2 he
  have p2 := hk.2 P' w ψ a y' α' cu' ext' hs ha hy1' hy2' he'
  rw [hk.1 w ψ _ _ hs p2 p1] at f2
  exact ⟨_, f1, f2⟩

end IwahoriConstituentComparison
end EichlerShimuraIwahori
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori
namespace IwahoriGoodRepresentation
open UnitarySimilitudeShimura UnitarySimilitudeShimura.E
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdConj k} {S : Finset (Pl k)} {I : Inf k B N}
  {l : ℕ} [Fact l.Prime]

theorem goodI (hSoft : StSoft) (hD : IwahoriConstituentComparison.ConstituentRepIwahoriRefined) (T : Tower C I) (ι : Ql l ≃+* ℂ) (hy : Hyp k E₀ B N C S)
    (hfull : T.Full E₀) (hpk : ∃ X : Pack T E₀ l, V.PIw X)
    (P : Submodule ℂ (UnitarySimilitudeGroupType B C → ℂ)) (cu : ConstU P) (mu : HasMultiplicityOneRegular P) (gu : HasGenericSplitParameters N P) (ω : WeilDeligneTheory.IdeleGroup₄ k →* ℂˣ)
    (hω : ∀ w (K : Subgroup (UnitarySimilitudeGroupType B C)), SplitE E₀ w → CentralUnitsIwahoriExtension.CentralUnitsMemLevel E₀ K w → P ⊓ subgroupFixedVectors K (rt _) ≠ ⊥ →
      ClassFieldsTheory.UnrAt ω w ∧ ∀ c (b : (w.adicCompletion k)ˣ), IsOppositeCentral E₀ w ((qw w : ℚ)⁻¹) c → WeilDeligneTheory.F.od b = 1 →
        ∀ y ∈ P, rt _ c y = ((ω (WeilDeligneTheory.F.atI w b) : ℂˣ) : ℂ) • y)
    (χ : Gal k →* ℂˣ) (art : ClassFieldsTheory.IsArt k χ ω) (m : ℕ) (hm0 : 0 < m) (hm : ∀ g, χ g ^ m = 1) {L : Fld}
    (fdL : FiniteDimensional ℚ L) (hL : ∀ g : Gal k, (g : G) ∈ Gal L → χ g = 1)
    (ram : ∀ (v : Pl k) (P : Ideal Zb), P.IsMaximal → P.under (𝓞 k) = v.asIdeal → ClassFieldsTheory.UnrAt ω v →
      ∀ g : Gal k, (g : G) ∈ Ine P → χ g = 1)
    (K : Subgroup (UnitarySimilitudeGroupType B C)) (oK : IsOpen (K : Set (UnitarySimilitudeGroupType B C))) (cK : IsCompact (K : Set (UnitarySimilitudeGroupType B C)))
    (sK : ∃ K', T.sm K' ∧ K' ≤ K) (hK : P ⊓ subgroupFixedVectors K (rt _) ≠ ⊥) :
    ∃ r : Rep N (Ol l), (∀ K', T.sm K' → K' ≤ K → IwahoriConstituentComparison.IsGoodRepUnramifiedClauses T E₀ ι K' P r) ∧
      ∀ w (ψ : Spl B N w) (v : Over k w) c y (u : ℕ → Bool → ℂ), SplitE E₀ w → V.IsIwahoriLevelAt E₀ K ψ →
        IsOppositeCentral E₀ w ((qw w : ℚ)⁻¹) c → Nonempty (V.IwahoriLevelModel T E₀ K ψ v c) → (l : Zb) ∉ v.P →
        y ∈ P ⊓ subgroupFixedVectors K (rt _) → y ≠ 0 → (∀ j ≤ N, ∀ b, hk K (rt _) (V.IwahoriHeckeFunction K ψ c j b) y = u j b • y) →
        (∀ j ≤ N, ∀ b, u j b ≠ 0) → (∀ j ≤ N, ∀ b, ∃ c : ℕ, IsIntegral ℤ ((qw w : ℂ) ^ c / u j b)) →
        ∀ (β : Fin N → ℂ) (z κ : ℂ), κ ≠ 0 → rt _ c y = z • y →
        ∏ i ∈ Finset.range N, (X * Polynomial.C (u (i + 1) false) -
          Polynomial.C ((qw w : ℂ) ^ (N - 1 - i) * u i true)) = Polynomial.C κ * ∏ i, (X - Polynomial.C (z * β i)) →
        IwN ι k v.P r (∏ i, (X - Polynomial.C (β i))) := by
  obtain ⟨r₀, hr₀, ss₀, hD1, hD2⟩ := hD k E₀ B N C S I T l ι K P hy hfull hpk oK cK sK cu hK mu gu
  set f := chU ι k χ m hm0 hm
  have hrep : IsRep (Gal k) (tw f r₀) := isRep_tw f r₀ hr₀ (isHom_ladicUnitCharacter ι χ m hm0 hm) (continuousOn_ladicUnitCharacter ι χ m hm0 hm fdL hL)
  have twist : ∀ w (K' : Subgroup (UnitarySimilitudeGroupType B C)) (v : Over k w), SplitE E₀ w → CentralUnitsIwahoriExtension.CentralUnitsMemLevel E₀ K' w →
      P ⊓ subgroupFixedVectors K' (rt _) ≠ ⊥ → (∀ g ∈ Ine v.P ⊓ Gal k, f g = 1) ∧ ∀ c, IsOppositeCentral E₀ w ((qw w : ℚ)⁻¹) c →
        ∃ z : ℂ, (∀ y ∈ P, rt _ c y = z • y) ∧ ∀ φ, IsFrob k v.P φ → ι ((f φ⁻¹ : Ol l) : Ql l) * z = 1 := by
    intro w K' v hs hCz hK'
    obtain ⟨hun, descentField1⟩ := hω w K' hs hCz hK'
    have hov : v.P.under (𝓞 k) = w.asIdeal := v.ov.symm
    refine ⟨fun g hg' => ?_, fun c hc => ?_⟩
    · apply Units.ext; apply Subtype.ext
      show chO ι k χ g = 1
      simp [chO, ram w v.P v.max hov hun ⟨g, hg'.2⟩ hg'.1]
    · obtain ⟨b, hb⟩ := WeilDeligneTheory.F.ex_pi w
      refine ⟨(ω (WeilDeligneTheory.F.atI w b) : ℂ), fun y hy => descentField1 c b hc hb y hy, fun φ hφ => ?_⟩
      have hφk : φ ∈ Gal k := hφ.1
      have e := art.2 w v.P v.max hov (fun g hg' => ram w v.P v.max hov hun g hg') ⟨φ, hφk⟩ hφ b
      rw [hb, zpow_one] at e
      show ι (chO ι k χ φ⁻¹) * _ = 1
      rw [chO, dif_pos (inv_mem hφk), RingEquiv.apply_symm_apply, e]
      rw [show (⟨φ⁻¹, inv_mem hφk⟩ : Gal k) = (⟨φ, hφk⟩ : Gal k)⁻¹ from rfl, map_inv, ← Units.val_mul,
        inv_mul_cancel, Units.val_one]
  refine ⟨tw f r₀, fun K' sK' hle => ⟨hrep, semisimple_twist₂ f r₀ ss₀, fun w ψ M v hs hg hl a y α ha hy0 hyne he => ?_⟩,
    fun w ψ v c y u hs hIw hc hM hl hy hyne hU hU0 hUi β z κ hκ hz hQ => ?_⟩
  · have hK' : P ⊓ subgroupFixedVectors K' (rt _) ≠ ⊥ := fun e =>
      hK (le_bot_iff.1 (e ▸ inf_le_inf_left _ (fixedVectors_anti hle _)))
    obtain ⟨hram, hcz⟩ := twist w K' v hs hg.2.2 hK'
    obtain ⟨-, c, hc, -, -⟩ := (hSoft k E₀ B N C S hy).2.2.2.1 w ((qw w : ℚ)⁻¹) hs (inv_ne_zero (residueCard_cast_ne_zero₅ v))
    obtain ⟨z, hzP, hz⟩ := hcz c hc
    have fr := hD1 w ψ K' M v sK' hle hs hg hl a y α c z ha hy0 hyne he hc (hzP y hy0)
    exact frobeniusCharpoly_twist ι f r₀ (fun i => (qw w : ℂ) ^ (N - 1) / α i) z
      (by simpa only [mul_div_assoc] using fr) hram hz
  · obtain ⟨hram, hcz⟩ := twist w K v hs hIw.2.2 hK
    obtain ⟨z', hzP, hz'⟩ := hcz c hc
    have ez : z = z' := smul_left_injective ℂ hyne (hz.symm.trans (hzP y hy.1))
    have iw := hD2 w ψ v c y u hs hIw hc hM hl hy hyne hU hU0 hUi
    rw [hQ] at iw
    exact IwahoriRelationTwist.iwahoriCongruence_twist ι f r₀ β z (IwahoriRelationTwist.iwahoriCongruence_of_C_mul hκ iw) hram (ez ▸ hz')

end IwahoriGoodRepresentation
end EichlerShimuraIwahori
end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology ComplexConjugate
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A WithZero Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori
namespace CentralCharacterExtension
open UnitarySimilitudeShimura UnitarySimilitudeShimura.E

open UnitarySimilitudeShimura.Ex in
theorem eExtC (hS : StSoft) (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
    [StarRing B] [StarModule k B] [FiniteDimensional k B] (N : ℕ) [NeZero N] (C : AdConj k) (S : Finset (Pl k))
    (π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → Fin 1 → ℂ)) (hH : Hyp k E₀ B N C S) (hc : Const (RationalPoints B C) (tr1 _) π)
    (hm : MultOne C (tr1 _) π) (hg : Gen C N (tr1 _) π) (w₀ : Pl k) (ψ₀ : Spl B N w₀) (H₀ : ℂ[X])
    (hs : SplitE E₀ w₀) (hp : HasHeckePolynomialAt C (tr1 _) π ψ₀ H₀) :
    ∃ (P : Submodule ℂ (UnitarySimilitudeGroupType B C → ℂ)) (ω : WeilDeligneTheory.IdeleGroup₄ k →* ℂˣ),
    ConstU P ∧ IsExt π P ∧ HasMultiplicityOneRegular P ∧ HasGenericSplitParameters N P ∧ ClassFieldsTheory.IsOpenKernelHeckeCharacter₃ ω ∧ (∃ m, 0 < m ∧ ∀ y, ω y ^ m = 1) ∧
    (∃ K : Subgroup (UnitarySimilitudeGroupType B C), IsOpen (K : Set (UnitarySimilitudeGroupType B C)) ∧ IsCompact (K : Set (UnitarySimilitudeGroupType B C)) ∧ GoodAt E₀ K ψ₀ ∧
      P ⊓ subgroupFixedVectors K (rt _) ≠ ⊥) ∧
    ∀ w (K : Subgroup (UnitarySimilitudeGroupType B C)), SplitE E₀ w → CentralUnitsIwahoriExtension.CentralUnitsMemLevel E₀ K w → P ⊓ subgroupFixedVectors K (rt _) ≠ ⊥ → ClassFieldsTheory.UnrAt ω w ∧
      ∀ c (b : (w.adicCompletion k)ˣ), IsOppositeCentral E₀ w ((qw w : ℚ)⁻¹) c → WeilDeligneTheory.F.od b = 1 →
        ∀ y ∈ P, rt _ c y = ((ω (WeilDeligneTheory.F.atI w b) : ℂˣ) : ℂ) • y := by
  have hn : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hN := hH.odd
  have hB := hH.base
  have hF : ReducedNormProperties N k B := reducedNormStatement_holds N k B hn hH.dat.central hH.dat.dim
  have fdE : FiniteDimensional ℚ E₀ := FiniteDimensional.of_injective
    (IntermediateField.inclusion hB.le).toLinearMap (IntermediateField.inclusion hB.le).injective
  have : NumberField E₀ := { to_finiteDimensional := fdE }
  obtain ⟨-, -, hsplit, -, hK⟩ := hS k E₀ B N C S hH
  obtain ⟨a, hI, ha, hcw, hcomm⟩ := hsplit w₀ ψ₀ (HeckeEigenvectors.split_ne hs)
  obtain ⟨lam, hl1, hl2, ⟨V₀, hVo, hVc, hVl⟩, m, hm0, hlm⟩ := exists_lam hc
  obtain ⟨M, hM, hW⟩ := exists_M hVo hVl
  have hKo := UnitarySimilitudeShimura.Ex.lev_open hF hN hVo hM
  have hKc := UnitarySimilitudeShimura.Ex.lev_cpt hF hN hVo hVc hM
  obtain ⟨X, hX⟩ := (hK _ hKo hKc).1
  obtain ⟨χ, h1, h2, h3, h4, m', hm', h5⟩ := exists_chi hF hN hB hl2 hW w₀ hm0 hlm
    (fun b hb => (UnitarySimilitudeShimura.Ex.mem_lev.1 hb).2) hX
  have D : UnitarySimilitudeShimura.Ex.Dat hF hN π χ lam := ⟨hc, hl1, h1, fun u => conj_unit hm0 (hlm u), h2⟩
  obtain ⟨f, hf, f0, hKw, -⟩ := hp
  refine ⟨ExtendedFormSpace hF hN π χ, om hB χ, ConstU_Pm D hM h3, IsExt_Pm D, MultU_Pm D hm hVo hVc, regular_of_isExtension (IsExt_Pm D) hg,
    Hk_om hB hM h3 h2, ⟨m', hm', ideleCharacter_pow_eq_one hB h5⟩, ?_, ?_⟩
  · obtain ⟨K, a1, a2, a3, a4⟩ := good_lev D hM h3 h4 ψ₀ hI ha hcw hcomm hf f0 hKw
    exact ⟨K, a1, a2, a3, a4⟩
  · intro w K hsw hG hne
    obtain ⟨y₀, ⟨⟨f₁, hf₁, rfl⟩, hfix⟩, y0⟩ := (Submodule.ne_bot_iff _).1 hne
    have hY : ∀ y ∈ OppositeSimilitudeUnits C E₀ w, χ y = 1 := fun y hy => by
      obtain ⟨b, hb, hcomp⟩ := hy
      have hmem : iZ (B := B) y ∈ K := hG b _ hb ⟨_, coe_iZ y, hcomp⟩
      have e := Hk.mem_subgroupFixedVectors₂.1 hfix _ hmem
      obtain ⟨x, hx⟩ := Function.ne_iff.1 y0
      have e2 := congrFun e x
      rw [rightTranslation_apply_eq, Yf_mul_iZ_eq_char_mul D hf₁] at e2
      refine Units.ext (mul_right_cancel₀ hx ?_)
      rw [e2, Units.val_one, one_mul]
    refine ⟨UnrAt_om hB hsw hM h3 hY, fun c b hcz hb y hy => ?_⟩
    obtain ⟨z, hz1, hz2⟩ := hcz
    obtain ⟨y₁, e1, rfl⟩ := exists_adelicCentre_of_val_eq_tmul_one hz1
    obtain ⟨f₂, hf₂, rfl⟩ := hy
    rw [← ideleCharacter_uniformizer hB hsw hM h3 hY (y₀ := y₁) (by rw [e1]; exact hz2) hb]
    funext x
    rw [rightTranslation_apply_eq, Yf_mul_iZ_eq_char_mul D hf₂]
    rfl

end CentralCharacterExtension
end EichlerShimuraIwahori
end
end
section
open scoped NumberField TensorProduct Matrix Classical ComplexConjugate
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori
namespace HeckeUEigenvalueIntegrality
open UnitarySimilitudeShimura UnitarySimilitudeShimura.E

theorem residueCard_complex_cast_eq {k : Fld} [NumberField k] (w : Pl k) : (qw w : ℂ) = ((SymplecticTransfer.qv w : ℝ) : ℂ) := by
  simp [qw, SymplecticTransfer.qv, Ideal.absNorm_apply, Submodule.cardQuot_apply]

theorem residueCard_complex_ne_zero {k : Fld} [NumberField k] [IsCMField k] (w : Pl k) : ((SymplecticTransfer.qv w : ℝ) : ℂ) ≠ 0 := by
  rw [← residueCard_complex_cast_eq]; exact_mod_cast (HeckeEigenvectors.residueCard_pos₄ w).ne'

def uI {k : Fld} [NumberField k] {N : ℕ} (w : Pl k) (α : Fin N → ℂ) (z : ℂ) (m : ℕ) (b : Bool) : ℂ :=
  z ^ (if b then 1 else 0) * conj (NonPolarizableAndCovers.refinementEigenvalue w α (IwahoriDominantCocharacters.tailNegOneExponents N m))

theorem iwahoriEigenvalue_polynomial_eq_prod {k : Fld} [NumberField k] [IsCMField k] {N : ℕ} (w : Pl k) (α : Fin N → ℂ) (hα : ∀ i, α i ≠ 0)
    (z : ℂ) :
    ∏ i ∈ Finset.range N, (X * Polynomial.C (uI w α z (i + 1) false) -
      Polynomial.C ((qw w : ℂ) ^ (N - 1 - i) * uI w α z i true)) =
    Polynomial.C (∏ i ∈ Finset.range N, conj (NonPolarizableAndCovers.refinementEigenvalue w α (IwahoriDominantCocharacters.tailNegOneExponents N (i + 1)))) *
      ∏ i : Fin N, (X - Polynomial.C (z * (((SymplecticTransfer.qv w : ℝ) : ℂ) ^ (((N : ℂ) - 1) / 2) * (conj (α i))⁻¹))) := by
  rw [← RefinementHeckePolynomial.poly_main w α (residueCard_complex_ne_zero w) hα z, residueCard_complex_cast_eq]
  simp only [uI, if_true, if_false, Bool.false_eq_true, pow_zero, pow_one, one_mul]

theorem isIntegral_residueCard_pow_div_uEigenvalue {k : Fld} [NumberField k] [IsCMField k] {N : ℕ} (w : Pl k) (α : Fin N → ℂ) (z : ℂ) {m' : ℕ}
    (hm' : 0 < m') (hz : z ^ m' = 1) (m : ℕ) (c : ℕ) (h : IsIntegral ℤ ((qw w : ℂ) ^ c / NonPolarizableAndCovers.refinementEigenvalue w α (IwahoriDominantCocharacters.tailNegOneExponents N m)))
    (b : Bool) : IsIntegral ℤ ((qw w : ℂ) ^ c / uI w α z m b) := by
  have hz0 : z ≠ 0 := by rintro rfl; simp [zero_pow hm'.ne'] at hz
  have hzi : IsIntegral ℤ z⁻¹ := IsIntegral.of_pow hm' (by rw [inv_pow, hz, inv_one]; exact isIntegral_one)
  have hc : IsIntegral ℤ (conj ((qw w : ℂ) ^ c / NonPolarizableAndCovers.refinementEigenvalue w α (IwahoriDominantCocharacters.tailNegOneExponents N m))) :=
    h.map (starRingEnd ℂ).toIntAlgHom
  have e : (qw w : ℂ) ^ c / uI w α z m b =
      (z⁻¹) ^ (if b then 1 else 0) * conj ((qw w : ℂ) ^ c / NonPolarizableAndCovers.refinementEigenvalue w α (IwahoriDominantCocharacters.tailNegOneExponents N m)) := by
    rw [uI, map_div₀, map_pow, Complex.conj_natCast, inv_pow, div_mul_eq_div_div, div_eq_mul_inv _ (z ^ _)]
    ring
  rw [e]
  exact (hzi.pow _).mul hc

end HeckeUEigenvalueIntegrality
end EichlerShimuraIwahori
end
end
section
open scoped NumberField TensorProduct Matrix Classical ComplexConjugate
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.J
def UnitaryRefinementIwahoriRelation : Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
  [StarRing B] [StarModule k B] [FiniteDimensional k B] (N : ℕ) (C : AdConj k) (S : Finset (Pl k))
  (π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → Fin 1 → ℂ)) (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ),
  UnitarySimilitudeShimura.Base k E₀ → UnitarySimilitudeShimura.Unr k → Odd N → 1 < N → Datum B N C S → Const (RationalPoints B C) (UnitarySimilitudeShimura.tr1 _) π → UnitarySimilitudeShimura.MultOne C (UnitarySimilitudeShimura.tr1 _) π →
  UnitarySimilitudeShimura.Gen C N (UnitarySimilitudeShimura.tr1 _) π →
  ∃ r : Rep N (Ol l), IsRep (Gal k) r ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r) ∧
    (∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w) (ψ : Spl B N w) (H : Polynomial ℂ), UnitarySimilitudeShimura.SplitE E₀ w → UnitarySimilitudeShimura.HasHeckePolynomialAt C (UnitarySimilitudeShimura.tr1 _) π ψ H →
      (l : Zb) ∉ v.P → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r H) ∧
    ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w) (ψ : Spl B N w) (α : Fin N → ℂ), UnitarySimilitudeShimura.SplitE E₀ w → (l : Zb) ∉ v.P →
      HasIwahoriRefinement C (UnitarySimilitudeShimura.tr1 _) π ψ α → (ms α).map (starRingEnd ℂ) = (ms α).map (·⁻¹) →
      (∀ j ≤ N, ∃ c : ℕ, IsIntegral ℤ ((UnitarySimilitudeShimura.qw w : ℂ) ^ c / NonPolarizableAndCovers.refinementEigenvalue w α (fun i : Fin N => if (i : ℕ) < j then 0 else -1))) →
      IwN ι k v.P r (UnitaryTraceFormula.NormalizedHeckePolynomial N w (ms α))
def UnitaryRefinementRelationOfInputs : Prop := V.IwahoriEichlerShimuraPackage → IwahoriConstituentComparison.ConstituentRepIwahoriRefined → UnitarySimilitudeShimura.HasCoh → ShVarI → UnitaryRefinementIwahoriRelation
end EichlerShimuraIwahori.J
end
end
