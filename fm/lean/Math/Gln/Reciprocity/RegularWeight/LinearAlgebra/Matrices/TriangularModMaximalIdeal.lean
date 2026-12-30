import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.Algebra.Patching.Ultrapatching
import Mathlib.RingTheory.Filtration
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.MvPolynomial.Basic
import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.CuspidalRepresentations
import Gln.Reciprocity.RegularWeight.Families.Classicality.StrictMapsAndIsogenies
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.Topology
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.FiniteDifferences
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.StandardAdditiveCharacter
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.AuxiliaryPrimeChoice
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Defs
section

open scoped Classical Matrix
open IsLocalRing
set_option linter.unusedVariables false
noncomputable section
namespace PhiModuleTheory.ValuationTriangularUnits

section val
variable {K : Type} [Field K] (O : ValuationSubring K) (ϖ : Kˣ)

theorem pi_not_unit (hϖ : (ϖ : K) ∈ O) (hϖ' : ((ϖ⁻¹ : Kˣ) : K) ∉ O) : (⟨ϖ, hϖ⟩ : O) ∈ maximalIdeal O := by
  intro hu
  obtain ⟨u, hu⟩ := hu
  apply hϖ'
  have h1 : ((u⁻¹ : Oˣ) : O) * u = 1 := u.inv_mul
  have h2 : (((u⁻¹ : Oˣ) : O) : K) * (ϖ : K) = 1 := by
    have := congrArg (fun x : O => (x : K)) h1; rw [hu] at this; simpa using this
  have h3 : ((ϖ⁻¹ : Kˣ) : K) = (((u⁻¹ : Oˣ) : O) : K) := by
    rw [Units.val_inv_eq_inv_val]; exact (eq_inv_of_mul_eq_one_left h2).symm
  rw [h3]; exact SetLike.coe_mem _

theorem mem_max_of (hϖ : (ϖ : K) ∈ O) (hϖ' : ((ϖ⁻¹ : Kˣ) : K) ∉ O) (x : K) (hx : x ∈ O)
    (hx' : x * ((ϖ⁻¹ : Kˣ) : K) ∈ O) : (⟨x, hx⟩ : O) ∈ maximalIdeal O := by
  have e : (⟨x, hx⟩ : O) = ⟨x * ((ϖ⁻¹ : Kˣ) : K), hx'⟩ * ⟨ϖ, hϖ⟩ := by
    apply Subtype.ext; simp [mul_assoc]
  rw [e]; exact Ideal.mul_mem_left _ _ (pi_not_unit O ϖ hϖ hϖ')

theorem inv_int {ι : Type} [Fintype ι] [LinearOrder ι] (hϖ : (ϖ : K) ∈ O) (hϖ' : ((ϖ⁻¹ : Kˣ) : K) ∉ O)
    (A : Matrix ι ι K) (ha : ∀ i j, A i j ∈ O) (hb : ∀ i j, j < i → A i j * ((ϖ⁻¹ : Kˣ) : K) ∈ O)
    (hc : ∀ i, IsUnit (⟨A i i, ha i i⟩ : O)) :
    ∃ D : Matrix ι ι K, (∀ i j, D i j ∈ O) ∧ A * D = 1 ∧ D * A = 1 := by
  set A' : Matrix ι ι O := fun i j => ⟨A i j, ha i j⟩ with hA'
  have hAm : A = A'.map O.subtype := by ext i j; rfl
  have htri : (A'.map (residue O)).BlockTriangular id := by
    intro i j hij
    simp only [Matrix.map_apply, hA']
    exact (residue_eq_zero_iff _).2 (mem_max_of O ϖ hϖ hϖ' _ _ (hb i j hij))
  have hdet : IsUnit A'.det := by
    rw [← notMem_maximalIdeal, ← residue_eq_zero_iff, RingHom.map_det, RingHom.mapMatrix_apply, Matrix.det_of_upperTriangular htri]
    refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
    show residue O (A' i i) ≠ 0
    rw [ne_eq, residue_eq_zero_iff]; exact fun h => ((mem_maximalIdeal _).1 h) (hc i)
  refine ⟨(A'⁻¹).map O.subtype, fun i j => by simp, ?_, ?_⟩
  · rw [hAm, ← Matrix.map_mul, Matrix.mul_nonsing_inv _ hdet, Matrix.map_one _ (map_zero _) (map_one _)]
  · rw [hAm, ← Matrix.map_mul, Matrix.nonsing_inv_mul _ hdet, Matrix.map_one _ (map_zero _) (map_one _)]
theorem diag_unit {ι : Type} [Fintype ι] [LinearOrder ι] (hϖ : (ϖ : K) ∈ O) (hϖ' : ((ϖ⁻¹ : Kˣ) : K) ∉ O)
    (A B : Matrix ι ι K) (hAB : A * B = 1) (ha : ∀ i j, A i j ∈ O) (hb : ∀ i j, B i j ∈ O)
    (ha' : ∀ i j, j < i → A i j * ((ϖ⁻¹ : Kˣ) : K) ∈ O) (hb' : ∀ i j, j < i → B i j * ((ϖ⁻¹ : Kˣ) : K) ∈ O) (i : ι) :
    IsUnit (⟨A i i, ha i i⟩ : O) := by
  have h1 : ∑ j, A i j * B j i = 1 := by
    have := congrFun (congrFun hAB i) i; rwa [Matrix.mul_apply, Matrix.one_apply_eq] at this
  have h2 : ∑ j, (⟨A i j, ha i j⟩ : O) * ⟨B j i, hb j i⟩ = 1 := by
    apply O.subtype_injective
    rw [map_sum, map_one]; exact h1
  have h3 := congrArg (residue O) h2
  rw [map_sum, map_one, Finset.sum_eq_single i] at h3
  · rw [map_mul] at h3
    by_contra hn
    have h4 : residue O ⟨A i i, ha i i⟩ = 0 := (residue_eq_zero_iff _).2 ((mem_maximalIdeal _).2 hn)
    rw [h4, zero_mul] at h3; exact zero_ne_one h3
  · intro j _ hji
    rcases lt_or_gt_of_ne hji with h | h
    · rw [map_mul, (residue_eq_zero_iff _).2 (mem_max_of O ϖ hϖ hϖ' _ _ (ha' i j h)), zero_mul]
    · rw [map_mul, (residue_eq_zero_iff _).2 (mem_max_of O ϖ hϖ hϖ' _ _ (hb' j i h)), mul_zero]
  · simp
end val

theorem card_le_of_mul {K ι : Type} [Field K] (R S : Finset ι) (A B : ι → ι → K)
    (h : ∀ r ∈ R, ∀ r' ∈ R, ∑ s ∈ S, A r s * B s r' = if r = r' then 1 else 0) : R.card ≤ S.card := by
  let A' : Matrix R S K := fun r s => A r s
  let B' : Matrix S R K := fun s r => B s r
  have hAB : A' * B' = 1 := by
    ext r r'
    rw [Matrix.mul_apply, Matrix.one_apply]
    show ∑ s : S, A r s * B s r' = _
    rw [Finset.sum_coe_sort S (fun s => A r s * B s r'), h r r.2 r' r'.2]
    by_cases hrr : r = r'
    · rw [if_pos hrr, if_pos (congrArg Subtype.val hrr)]
    · rw [if_neg hrr, if_neg (fun e => hrr (Subtype.ext e))]
  have := (Matrix.rank_mul_le_left A' B').trans (Matrix.rank_le_card_width A')
  rw [hAB, Matrix.rank_one] at this
  simpa using this

end PhiModuleTheory.ValuationTriangularUnits
end
end
section

open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace PhiModuleTheory.TailCardinalitySplitting

def tailCard {n : ℕ} (I : Finset (Fin n)) (x : ℕ) : ℕ := (I.filter (fun b : Fin n => x ≤ (b : ℕ))).card

theorem tailCard_eq_succ_add {n : ℕ} (I : Finset (Fin n)) (a : Fin n) : tailCard I a = tailCard I (a + 1) + (if a ∈ I then 1 else 0) := by
  have h : ∀ b : Fin n, (if (a : ℕ) ≤ b then 1 else 0) = (if (a : ℕ) + 1 ≤ b then 1 else 0) + (if b = a then 1 else 0) := by
    intro b; by_cases h1 : b = a
    · subst h1; simp
    · have h2 : (b : ℕ) ≠ a := fun e => h1 (Fin.ext e)
      rw [if_neg h1, add_zero]; by_cases h3 : (a : ℕ) ≤ b
      · rw [if_pos h3, if_pos (by omega)]
      · rw [if_neg h3, if_neg (by omega)]
  unfold tailCard
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_congr rfl (fun b _ => h b), Finset.sum_add_distrib,
    Finset.sum_ite_eq']

theorem sum_eq_sum_tailCard {n : ℕ} (I : Finset (Fin n)) : ∑ a ∈ I, (a : ℕ) = ∑ x ∈ Finset.range n, tailCard I (x + 1) := by
  have h : ∀ a : Fin n, (a : ℕ) = ∑ x ∈ Finset.range n, if x + 1 ≤ (a : ℕ) then 1 else 0 := by
    intro a
    rw [← Finset.card_filter]
    have e : (Finset.range n).filter (fun x => x + 1 ≤ (a : ℕ)) = Finset.range a := by
      ext x; simp only [Finset.mem_filter, Finset.mem_range]; have := a.2; omega
    rw [e, Finset.card_range]
  rw [Finset.sum_congr rfl (fun a _ => h a), Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold tailCard; rw [Finset.card_filter]

theorem eq_or_sum_lt_of_tailCard_le {n : ℕ} (I I' : Finset (Fin n)) (hc : I.card = I'.card) (h : ∀ x : ℕ, tailCard I' x ≤ tailCard I x) :
    I' = I ∨ ∑ a ∈ I', (a : ℕ) < ∑ a ∈ I, (a : ℕ) := by
  by_cases hs : ∑ a ∈ I', (a : ℕ) < ∑ a ∈ I, (a : ℕ)
  · exact Or.inr hs
  left
  have heq : ∀ x ∈ Finset.range n, tailCard I' (x + 1) = tailCard I (x + 1) := by
    by_contra hne; push Not at hne; obtain ⟨x, hx, hne⟩ := hne
    apply hs; rw [sum_eq_sum_tailCard, sum_eq_sum_tailCard]
    exact Finset.sum_lt_sum (fun y _ => h (y + 1)) ⟨x, hx, lt_of_le_of_ne (h (x + 1)) hne⟩
  have hall : ∀ x : ℕ, tailCard I' x = tailCard I x := by
    intro x; rcases x with _ | x
    · unfold tailCard; simp only [zero_le, Finset.filter_true]; exact hc.symm
    · by_cases hx : x < n
      · exact heq x (Finset.mem_range.2 hx)
      · unfold tailCard
        rw [Finset.filter_false_of_mem (fun b _ => by have := b.2; omega),
          Finset.filter_false_of_mem (fun b _ => by have := b.2; omega)]
  ext a
  have h1 := tailCard_eq_succ_add I a; have h2 := tailCard_eq_succ_add I' a
  rw [hall, hall, h1] at h2
  by_cases ha : a ∈ I <;> by_cases ha' : a ∈ I' <;> simp_all

theorem tailCard_compl_add {n : ℕ} (I : Finset (Fin n)) (x : ℕ) :
    tailCard Iᶜ x + tailCard I x = (Finset.univ.filter (fun b : Fin n => x ≤ (b : ℕ))).card := by
  unfold tailCard; rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Finset.sum_compl_add_sum]

end PhiModuleTheory.TailCardinalitySplitting
end
end
section

open scoped Classical
open IsDedekindDomain NumberField

set_option linter.unusedVariables false
noncomputable section
namespace PhiModuleTheory
namespace DiagonalTwistFactorisation
variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)} {m : ℕ}

theorem diagonalPow_val (t : (TameTaylorWilesSystems.Fv v)ˣ) (n : Fin m → ℤ) :
    (TameTaylorWilesSystems.uniformiserDiagonal₂ t n : TameTaylorWilesSystems.Gv v m).val = Matrix.diagonal fun i => ((t ^ n i : (TameTaylorWilesSystems.Fv v)ˣ) : TameTaylorWilesSystems.Fv v) := rfl

theorem diagonalPower_inv_val (t : (TameTaylorWilesSystems.Fv v)ˣ) (n : Fin m → ℤ) :
    ((TameTaylorWilesSystems.uniformiserDiagonal₂ t n)⁻¹ : TameTaylorWilesSystems.Gv v m).val = Matrix.diagonal fun i => ((t ^ (-n i) : (TameTaylorWilesSystems.Fv v)ˣ) : TameTaylorWilesSystems.Fv v) := rfl

theorem val_zpow_one (t : (TameTaylorWilesSystems.Fv v)ˣ) (ht : Valued.v (t : TameTaylorWilesSystems.Fv v) = 1) (k : ℤ) :
    Valued.v ((t ^ k : (TameTaylorWilesSystems.Fv v)ˣ) : TameTaylorWilesSystems.Fv v) = 1 := by
  rw [Units.val_zpow_eq_zpow_val, map_zpow₀, ht, one_zpow]

theorem dia_unit_mem_iwahori (t : (TameTaylorWilesSystems.Fv v)ˣ) (ht : Valued.v (t : TameTaylorWilesSystems.Fv v) = 1) :
    TameTaylorWilesSystems.uniformiserDiagonal₂ t (fun _ : Fin m => (1 : ℤ)) ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ v m := by
  apply Subgroup.subset_closure
  refine ⟨fun i j => ⟨?_, ?_⟩, fun i j hij => ?_⟩
  · rw [diagonalPow_val]
    by_cases h : i = j
    · subst h; rw [Matrix.diagonal_apply_eq, val_zpow_one t ht]
    · rw [Matrix.diagonal_apply_ne _ h, map_zero]; exact zero_le
  · rw [diagonalPower_inv_val]
    by_cases h : i = j
    · subst h; rw [Matrix.diagonal_apply_eq, val_zpow_one t ht]
    · rw [Matrix.diagonal_apply_ne _ h, map_zero]; exact zero_le
  · have h : i ≠ j := fun h => by subst h; exact lt_irrefl _ hij
    rw [diagonalPow_val, Matrix.diagonal_apply_ne _ h, map_zero]; exact zero_lt_one

theorem dia_unit_mem_Par (b : Fin m → ℕ) (t : (TameTaylorWilesSystems.Fv v)ˣ) (ht : Valued.v (t : TameTaylorWilesSystems.Fv v) = 1) :
    TameTaylorWilesSystems.uniformiserDiagonal₂ t (fun _ : Fin m => (1 : ℤ)) ∈ TameTaylorWilesSystems.Par v b := by
  apply Subgroup.subset_closure
  refine ⟨fun i j => ⟨?_, ?_⟩, fun i j hij => ?_⟩
  · rw [diagonalPow_val]
    by_cases h : i = j
    · subst h; rw [Matrix.diagonal_apply_eq, val_zpow_one t ht]
    · rw [Matrix.diagonal_apply_ne _ h, map_zero]; exact zero_le
  · rw [diagonalPower_inv_val]
    by_cases h : i = j
    · subst h; rw [Matrix.diagonal_apply_eq, val_zpow_one t ht]
    · rw [Matrix.diagonal_apply_ne _ h, map_zero]; exact zero_le
  · have h : i ≠ j := fun h => by subst h; exact lt_irrefl _ hij
    rw [diagonalPow_val, Matrix.diagonal_apply_ne _ h, map_zero]; exact zero_lt_one

theorem diagonalPowerOnSet_univ (t : (TameTaylorWilesSystems.Fv v)ˣ) : TameTaylorWilesSystems.diagonalPowerOnSet t (Finset.univ : Finset (Fin m)) = TameTaylorWilesSystems.uniformiserDiagonal₂ t (fun _ => 1) := by
  unfold TameTaylorWilesSystems.diagonalPowerOnSet; simp

theorem diagonalPower_one_mul_inv (t s : (TameTaylorWilesSystems.Fv v)ˣ) :
    TameTaylorWilesSystems.uniformiserDiagonal₂ t (fun _ : Fin m => (1 : ℤ)) * (TameTaylorWilesSystems.uniformiserDiagonal₂ s (fun _ : Fin m => (1 : ℤ)))⁻¹ = TameTaylorWilesSystems.uniformiserDiagonal₂ (t * s⁻¹) (fun _ => 1) := by
  apply Units.ext
  rw [Units.val_mul, diagonalPow_val, diagonalPower_inv_val, diagonalPow_val, Matrix.diagonal_mul_diagonal]
  congr 1; funext i; simp

theorem dia_mem_iwahoriPowerSubgroup (M : ℕ) (t : (TameTaylorWilesSystems.Fv v)ˣ) (ht : Valued.v (t : TameTaylorWilesSystems.Fv v) = 1)
    (hy : ∃ y : TameTaylorWilesSystems.Fv v, Valued.v y = 1 ∧ Valued.v ((t : TameTaylorWilesSystems.Fv v) - y ^ M) < 1) :
    TameTaylorWilesSystems.uniformiserDiagonal₂ t (fun _ : Fin m => (1 : ℤ)) ∈ NormFunctor.IwahoriPowerSubgroup v m M := by
  refine ⟨dia_unit_mem_iwahori t ht, Subgroup.subset_closure ⟨dia_unit_mem_iwahori t ht, fun i => ?_⟩⟩
  obtain ⟨y, hy1, hy2⟩ := hy
  refine ⟨y, hy1, ?_⟩
  rw [diagonalPow_val, Matrix.diagonal_apply_eq, zpow_one]
  exact hy2

theorem tw_fac {M : ℕ} {ϖ u : (TameTaylorWilesSystems.Fv v)ˣ} (hT : NormFunctor.TaylorWilesLocalData₂ M ϖ u) (y : (TameTaylorWilesSystems.Fv v)ˣ) (hy : Valued.v (y : TameTaylorWilesSystems.Fv v) = 1) :
    ∃ a : ℕ, Valued.v (((y * (u ^ (a : ℤ))⁻¹ : (TameTaylorWilesSystems.Fv v)ˣ)) : TameTaylorWilesSystems.Fv v) = 1 ∧
      ∃ z : TameTaylorWilesSystems.Fv v, Valued.v z = 1 ∧ Valued.v (((y * (u ^ (a : ℤ))⁻¹ : (TameTaylorWilesSystems.Fv v)ˣ) : TameTaylorWilesSystems.Fv v) - z ^ M) < 1 := by
  obtain ⟨a, z, hz, hlt⟩ := hT.gen y hy
  have hu : (u : TameTaylorWilesSystems.Fv v) ^ a ≠ 0 := pow_ne_zero _ u.ne_zero
  have he : (((y * (u ^ (a : ℤ))⁻¹ : (TameTaylorWilesSystems.Fv v)ˣ)) : TameTaylorWilesSystems.Fv v) = ((u : TameTaylorWilesSystems.Fv v) ^ a)⁻¹ * y := by
    rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val, zpow_natCast, mul_comm]
  refine ⟨a, ?_, z, hz, ?_⟩
  · rw [he, map_mul, map_inv₀, map_pow, hT.unit, one_pow, inv_one, one_mul, hy]
  · have h2 : ((u : TameTaylorWilesSystems.Fv v) ^ a)⁻¹ * y - z ^ M = ((u : TameTaylorWilesSystems.Fv v) ^ a)⁻¹ * ((y : TameTaylorWilesSystems.Fv v) - (u : TameTaylorWilesSystems.Fv v) ^ a * z ^ M) := by
      rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hu, one_mul]
    rw [he, h2, map_mul, map_inv₀, map_pow, hT.unit, one_pow, inv_one, one_mul]
    exact hlt

end DiagonalTwistFactorisation
end PhiModuleTheory
end
end
section

namespace PhiModuleTheory.O.ArtinReesStrictness

variable {B : Type} [CommRing B] {S S' : Type} [Fintype S] [DecidableEq S]

theorem coord_mem_smul_top (I : Ideal B) (n : ℕ) (x : S → B) (hx : ∀ j, x j ∈ I ^ n) :
    x ∈ (I ^ n • (⊤ : Submodule B (S → B))) := by
  rw [pi_eq_sum_univ x]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem_smul (hx j) Submodule.mem_top

theorem smul_top_coord (I : Ideal B) (n : ℕ) (x : S' → B)
    (hx : x ∈ (I ^ n • (⊤ : Submodule B (S' → B)))) (j : S') : x j ∈ I ^ n := by
  have hle : (I ^ n • (⊤ : Submodule B (S' → B))) ≤ Submodule.pi Set.univ (fun _ => I ^ n) := by
    rw [Submodule.smul_le]
    intro r hr y _ l _
    simp only [Pi.smul_apply, smul_eq_mul]
    exact Ideal.mul_mem_right _ _ hr
  exact hle hx j (Set.mem_univ _)

omit [Fintype S] [DecidableEq S] in
theorem artin_rees_coord [IsNoetherianRing B] [Fintype S'] [DecidableEq S'] (I : Ideal B)
    (L : (S → B) →ₗ[B] (S' → B)) :
    ∃ c : ℕ, ∀ (m : ℕ) (v : S → B), (∀ j, L v j ∈ I ^ (m + c)) →
      ∃ v' : S → B, (∀ j, v' j ∈ I ^ m) ∧ L v' = L v := by
  obtain ⟨c, hc⟩ := I.exists_pow_inf_eq_pow_smul (LinearMap.range L)
  refine ⟨c, fun m v hv => ?_⟩
  have h1 : L v ∈ (I ^ (m + c) • (⊤ : Submodule B (S' → B))) ⊓ LinearMap.range L :=
    ⟨coord_mem_smul_top I _ _ hv, LinearMap.mem_range_self L v⟩
  rw [hc (m + c) (Nat.le_add_left c m), Nat.add_sub_cancel] at h1
  have h2 : L v ∈ I ^ m • LinearMap.range L := (smul_mono_right _ inf_le_right : I ^ m • ((I ^ c • (⊤ : Submodule B (S' → B))) ⊓ LinearMap.range L) ≤ _) h1
  rw [LinearMap.range_eq_map, ← Submodule.map_smul''] at h2
  obtain ⟨v', hv', he⟩ := h2
  exact ⟨v', fun j => smul_top_coord I m v' hv' j, he⟩

end PhiModuleTheory.O.ArtinReesStrictness
end
section

namespace PhiModuleTheory.O
namespace MonomialIdentityTheorem

theorem solve {R σ β₁ : Type} [CommRing R] [IsDomain R] [Fintype β₁] [DecidableEq β₁]
    (Q : β₁ → MvPolynomial σ R) (hQ : ∀ α : β₁ → R, ∑ b, α b • Q b = 0 → α = 0) (b₁ : β₁) :
    ∃ d : R, d ≠ 0 ∧ ∃ W : (σ →₀ ℕ) → R, ∀ b',
      ∑ m ∈ (Q b').support, (Q b').coeff m * W m = if b' = b₁ then d else 0 := by
  classical
  let K := FractionRing R
  let Mf : Finset (σ →₀ ℕ) := Finset.univ.biUnion fun b => (Q b).support
  have hsub : ∀ b, (Q b).support ⊆ Mf := fun b =>
    Finset.subset_biUnion_of_mem (fun b => (Q b).support) (Finset.mem_univ b)
  let C : Matrix β₁ Mf K := fun b m => algebraMap R K ((Q b).coeff m)
  have hinjK : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  have hinj : Function.Injective C.transpose.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro α hα
    obtain ⟨D, hD⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors R) Finset.univ α
    have hD' : ∀ b, ∃ a : R, algebraMap R K a = (D : R) • α b := fun b => hD b (Finset.mem_univ b)
    choose a ha using hD'
    simp only [Algebra.smul_def] at ha
    have hz : ∑ b, a b • Q b = 0 := by
      ext m
      rw [CompatibilityTheory.MvPolynomial.coeff_sum, CompatibilityTheory.MvPolynomial.coeff_zero]
      simp only [CompatibilityTheory.MvPolynomial.coeff_smul, smul_eq_mul]
      by_cases hm : m ∈ Mf
      · apply hinjK
        have := congrFun hα ⟨m, hm⟩
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          Pi.zero_apply] at this
        rw [map_sum, map_zero]
        simp only [map_mul, ha]
        calc ∑ b, algebraMap R K (D : R) * α b * algebraMap R K ((Q b).coeff m)
            = algebraMap R K (D : R) * ∑ b, C b ⟨m, hm⟩ * α b := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ => ?_
              simp only [C]
              ring
          _ = 0 := by rw [this, mul_zero]
      · refine Finset.sum_eq_zero fun b _ => ?_
        rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.1 (fun h => hm (hsub b h)), mul_zero]
    have ha0 := hQ a hz
    funext b
    have h1 := ha b
    rw [ha0, Pi.zero_apply, map_zero] at h1
    have hDne : algebraMap R K (D : R) ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors D.2
    exact (mul_eq_zero.1 h1.symm).resolve_left hDne
  have hrk : C.rank = Fintype.card β₁ := by
    rw [← Matrix.rank_transpose, Matrix.rank, LinearMap.finrank_range_of_inj hinj,
      Module.finrank_fintype_fun_eq_card]
  have htop : LinearMap.range C.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank, hrk, Module.finrank_fintype_fun_eq_card]
  obtain ⟨v, hv⟩ : Pi.single b₁ (1 : K) ∈ LinearMap.range C.mulVecLin := htop ▸ Submodule.mem_top
  obtain ⟨D', hD'⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors R) (Finset.univ : Finset Mf) v
  have hw : ∀ m : Mf, ∃ a : R, algebraMap R K a = (D' : R) • v m := fun m => hD' m (Finset.mem_univ m)
  choose w hw using hw
  simp only [Algebra.smul_def] at hw
  refine ⟨D', nonZeroDivisors.ne_zero D'.2, fun m => if h : m ∈ Mf then w ⟨m, h⟩ else 0, fun b' => hinjK ?_⟩
  rw [map_sum, Finset.sum_subset (hsub b') (fun m _ hm => by
    rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.1 hm, zero_mul, map_zero]), ← Finset.sum_coe_sort Mf]
  have := congrFun hv b'
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] at this
  calc ∑ m : Mf, algebraMap R K ((Q b').coeff m * (if h : (m : σ →₀ ℕ) ∈ Mf then w ⟨m, h⟩ else 0))
      = algebraMap R K (D' : R) * ∑ m : Mf, C b' m * v m := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [dif_pos m.2, map_mul, hw]
        simp only [C]
        ring
    _ = algebraMap R K (if b' = b₁ then (D' : R) else 0) := by
        rw [this]
        by_cases h : b' = b₁
        · subst h; simp
        · simp [h]

end MonomialIdentityTheorem
end PhiModuleTheory.O
end
section

open NumberField Module

noncomputable section
namespace PhiModuleTheory
namespace FixedSubfieldRank

variable (L : Type) [Field L] [NumberField L] [IsCMField L]

theorem finrank_plus : finrank ℚ (maximalRealSubfield L) = Fintype.card (AutomorphicRepresentationsGL.CP L) := by
  have h1 := Module.finrank_mul_finrank ℚ (maximalRealSubfield L) L
  rw [(IsCMField.isQuadraticExtension L).finrank_eq_two', IsTotallyComplex.finrank (K := L)] at h1
  have h2 : InfinitePlace.nrComplexPlaces L = Fintype.card (AutomorphicRepresentationsGL.CP L) := by
    unfold InfinitePlace.nrComplexPlaces AutomorphicRepresentationsGL.CP; convert rfl
  omega

theorem finrank_eq : finrank ℚ L = 2 * Fintype.card (AutomorphicRepresentationsGL.CP L) := by
  have h2 : InfinitePlace.nrComplexPlaces L = Fintype.card (AutomorphicRepresentationsGL.CP L) := by
    unfold InfinitePlace.nrComplexPlaces AutomorphicRepresentationsGL.CP; convert rfl
  rw [IsTotallyComplex.finrank (K := L), h2]

def conjugationFixedSubmodule : Submodule ℚ L := LinearMap.range (IsScalarTower.toAlgHom ℚ (maximalRealSubfield L) L).toLinearMap

theorem mem_conjugationFixedSubmodule (x : L) : x ∈ conjugationFixedSubmodule L ↔ star x = x := by
  change x ∈ conjugationFixedSubmodule L ↔ IsCMField.complexConj L x = x
  rw [IsCMField.complexConj_eq_self_iff]
  constructor
  · rintro ⟨y, rfl⟩; exact y.2
  · intro h; exact ⟨⟨x, h⟩, rfl⟩

theorem finrank_conjugationFixedSubmodule : finrank ℚ (conjugationFixedSubmodule L) = Fintype.card (AutomorphicRepresentationsGL.CP L) := by
  rw [conjugationFixedSubmodule, LinearMap.finrank_range_of_inj, finrank_plus]
  intro a b h
  exact Subtype.ext h

theorem exists_basis : ∃ b : Fin (Fintype.card (AutomorphicRepresentationsGL.CP L)) → L, (∀ i, star (b i) = b i) ∧
    ∀ x : L, star x = x → ∃! c : Fin (Fintype.card (AutomorphicRepresentationsGL.CP L)) → ℚ, x = ∑ i, c i • b i := by
  let bM := Module.finBasisOfFinrankEq ℚ (conjugationFixedSubmodule L) (finrank_conjugationFixedSubmodule L)
  refine ⟨fun i => (bM i : L), fun i => (mem_conjugationFixedSubmodule L _).1 (bM i).2, fun x hx => ?_⟩
  have hxM : x ∈ conjugationFixedSubmodule L := (mem_conjugationFixedSubmodule L x).2 hx
  refine ⟨fun i => bM.repr ⟨x, hxM⟩ i, ?_, fun c hc => ?_⟩
  · have := congrArg Subtype.val (bM.sum_repr ⟨x, hxM⟩)
    rw [Submodule.coe_sum] at this
    simpa using this.symm
  · have e : (⟨x, hxM⟩ : conjugationFixedSubmodule L) = ∑ i, c i • bM i := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      simpa using hc
    funext i
    rw [e, map_sum]
    simp [Finsupp.single_apply]

end FixedSubfieldRank
end PhiModuleTheory
end
end
section

open NumberField IsDedekindDomain Module
open AdelicSymplecticBasics (Pl Fv toV)

noncomputable section
namespace PhiModuleTheory
namespace ReductionKernelRankBound

variable {l : ℕ} [Fact l.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[l] E]
  {L : Type} [Field L] [NumberField L]

section one
variable {LA : Classicality.LocalDataAtPrime l O E} {v : LA.V} {w : Pl L} (κ : LA.K v ≃+* Fv L w)

theorem mem_iff (hint : ∀ x, x ∈ LA.Ov v ↔ Valued.v (κ x) ≤ 1) (x : LA.K v) :
    x ∈ LA.Ov v ↔ ‖κ x‖ ≤ 1 :=
  (hint x).trans Valued.toNormedField.norm_le_one_iff.symm

theorem kap_smul (c : ℚ_[l]) (x : LA.K v) : κ (c • x) = κ (algebraMap ℚ_[l] _ c) * κ x := by
  rw [Algebra.smul_def, map_mul]

theorem kap_inv_l : κ (algebraMap ℚ_[l] (LA.K v) (l : ℚ_[l])⁻¹) = ((l : Fv L w))⁻¹ := by
  rw [map_inv₀, map_natCast, map_inv₀, map_natCast]

theorem kap_l : κ (algebraMap ℚ_[l] (LA.K v) (l : ℚ_[l])) = (l : Fv L w) := by
  rw [map_natCast, map_natCast]

theorem mem_of_coord (x : LA.K v) (h : ∀ i, ‖(LA.bs v).repr x i‖ ≤ 1) : x ∈ LA.Ov v :=
  (LA.int v x).2 h

theorem coord_of_mem {x : LA.K v} (h : x ∈ LA.Ov v) (i) : ‖(LA.bs v).repr x i‖ ≤ 1 :=
  (LA.int v x).1 h i

end one
section all
variable (LA : Classicality.LocalDataAtPrime l O E) (pa : LA.V → Pl L) (κa : ∀ v, LA.K v ≃+* Fv L (pa v))
  (hint : ∀ v x, x ∈ LA.Ov v ↔ Valued.v (κa v x) ≤ 1)
include hint

theorem ringOfIntegers_mem_localIntegers (x : 𝓞 L) (v : LA.V) : (κa v).symm (toV (pa v) (x : L)) ∈ LA.Ov v :=
  (mem_iff (κa v) (hint v) _).2 (by rw [RingEquiv.apply_symm_apply]; exact SymplecticTransfer.norm_toCompletion_integer_le_one x)

def padicIntCoordinate (x : 𝓞 L) (v : LA.V) (i : Fin (LA.d v)) : ℤ_[l] :=
  ⟨(LA.bs v).repr ((κa v).symm (toV (pa v) (x : L))) i, coord_of_mem (ringOfIntegers_mem_localIntegers LA pa κa hint x v) i⟩

theorem padicIntCoordinate_val (x : 𝓞 L) (v : LA.V) (i : Fin (LA.d v)) :
    (padicIntCoordinate LA pa κa hint x v i : ℚ_[l]) = (LA.bs v).repr ((κa v).symm (toV (pa v) (x : L))) i := rfl

def integerCoordinatesModPrime : 𝓞 L →+ (∀ v, Fin (LA.d v) → ZMod l) where
  toFun x v i := PadicInt.toZMod (padicIntCoordinate LA pa κa hint x v i)
  map_zero' := by
    funext v i
    have : padicIntCoordinate LA pa κa hint 0 v i = 0 := Subtype.ext (by rw [padicIntCoordinate_val]; simp)
    simp [this]
  map_add' x y := by
    funext v i
    have : padicIntCoordinate LA pa κa hint (x + y) v i = padicIntCoordinate LA pa κa hint x v i + padicIntCoordinate LA pa κa hint y v i :=
      Subtype.ext (by rw [PadicInt.coe_add, padicIntCoordinate_val, padicIntCoordinate_val, padicIntCoordinate_val]; simp [map_add])
    simp [this]

end all

section ker
variable (LA : Classicality.LocalDataAtPrime l O E) (pa : LA.V → Pl L) (κa : ∀ v, LA.K v ≃+* Fv L (pa v))
  (hint : ∀ v x, x ∈ LA.Ov v ↔ Valued.v (κa v x) ≤ 1)

theorem symm_mul_l (v : LA.V) (r : L) : (κa v).symm (toV (pa v) ((l : L) * r)) =
    (l : ℚ_[l]) • (κa v).symm (toV (pa v) r) := by
  rw [Algebra.smul_def, map_natCast, map_mul, map_mul, map_natCast, map_natCast]

theorem integerCoordinatesModPrime_prime_mul (r : 𝓞 L) : integerCoordinatesModPrime LA pa κa hint ((l : 𝓞 L) * r) = 0 := by
  funext v i
  have : padicIntCoordinate LA pa κa hint ((l : 𝓞 L) * r) v i = (l : ℤ_[l]) * padicIntCoordinate LA pa κa hint r v i := by
    apply Subtype.ext
    rw [PadicInt.coe_mul, padicIntCoordinate_val, padicIntCoordinate_val]
    push_cast
    rw [symm_mul_l, map_smul]
    simp
  change PadicInt.toZMod (padicIntCoordinate LA pa κa hint ((l : 𝓞 L) * r) v i) = 0
  rw [this, map_mul, map_natCast, ZMod.natCast_self, zero_mul]

theorem norm_div_prime_le_of_integerCoordinatesModPrime_eq_zero (x : 𝓞 L) (h : integerCoordinatesModPrime LA pa κa hint x = 0) (v : LA.V) :
    ‖toV (pa v) ((x : L) / l)‖ ≤ 1 := by
  have hc : ∀ i, ∃ t : ℤ_[l], padicIntCoordinate LA pa κa hint x v i = (l : ℤ_[l]) * t := by
    intro i
    have h1 : PadicInt.toZMod (padicIntCoordinate LA pa κa hint x v i) = 0 := congrFun (congrFun h v) i
    have h2 : padicIntCoordinate LA pa κa hint x v i ∈ IsLocalRing.maximalIdeal ℤ_[l] := by
      rw [← PadicInt.ker_toZMod]; exact h1
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton'] at h2
    obtain ⟨t, ht⟩ := h2
    exact ⟨t, by rw [← ht, mul_comm]⟩
  choose t ht using hc
  have hl : (l : ℚ_[l]) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  have hm : (l : ℚ_[l])⁻¹ • (κa v).symm (toV (pa v) (x : L)) ∈ LA.Ov v := by
    refine mem_of_coord _ fun i => ?_
    rw [map_smul, Finsupp.smul_apply, ← padicIntCoordinate_val LA pa κa hint, ht i, smul_eq_mul, PadicInt.coe_mul,
      PadicInt.coe_natCast, ← mul_assoc, inv_mul_cancel₀ hl, one_mul]
    exact (t i).2
  rw [mem_iff (κa v) (hint v), kap_smul, kap_inv_l, RingEquiv.apply_symm_apply] at hm
  rw [div_eq_mul_inv, map_mul, map_inv₀, map_natCast, mul_comm]
  exact hm

end ker

section count
variable (LA : Classicality.LocalDataAtPrime l O E) (pa : LA.V → Pl L) (κa : ∀ v, LA.K v ≃+* Fv L (pa v))
  (hint : ∀ v x, x ∈ LA.Ov v ↔ Valued.v (κa v x) ≤ 1)
  (hmem : ∀ w : Pl L, (l : 𝓞 L) ∈ w.asIdeal → ∃ v, w = pa v)
include hint hmem

theorem mem_span (x : 𝓞 L) (h : integerCoordinatesModPrime LA pa κa hint x = 0) : x ∈ Ideal.span {(l : 𝓞 L)} := by
  have hv : ∀ w : Pl L, w.valuation L ((x : L) / l) ≤ 1 := by
    intro w
    have e : Valued.v (toV w ((x : L) / l)) = w.valuation L ((x : L) / l) :=
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w _
    rw [← e, ← Valued.toNormedField.norm_le_one_iff]
    by_cases hw : (l : 𝓞 L) ∈ w.asIdeal
    · obtain ⟨v, rfl⟩ := hmem w hw
      exact norm_div_prime_le_of_integerCoordinatesModPrime_eq_zero LA pa κa hint x h v
    · have h1 := SymplecticTransfer.norm_toCompletion_integer_le_one (v := w) (l : 𝓞 L)
      have h2 : ¬ ‖toV w ((l : 𝓞 L) : L)‖ < 1 := fun h' => hw ((SymplecticTransfer.norm_toCompletion_lt_one_iff₂ _).1 h')
      have h3 : ‖toV w ((l : 𝓞 L) : L)‖ = 1 := le_antisymm h1 (not_lt.1 h2)
      push_cast at h3
      rw [map_div₀, norm_div, h3, div_one]
      exact SymplecticTransfer.norm_toCompletion_integer_le_one x
  obtain ⟨r, hr⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 L) L _ hv
  have hl : (l : L) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  have e2 : ((r : 𝓞 L) : L) = (x : L) / l := hr
  refine Ideal.mem_span_singleton'.2 ⟨r, RingOfIntegers.ext ?_⟩
  show ((r : 𝓞 L) : L) * ((l : 𝓞 L) : L) = x
  rw [e2, show ((l : 𝓞 L) : L) = (l : L) by simp, div_mul_cancel₀ _ hl]

theorem ker_integerCoordinatesModPrime : (integerCoordinatesModPrime LA pa κa hint).ker = (Ideal.span {(l : 𝓞 L)}).toAddSubgroup := by
  ext x
  constructor
  · intro h; exact mem_span LA pa κa hint hmem x h
  · intro h
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 h
    change integerCoordinatesModPrime LA pa κa hint (a * l) = 0
    rw [mul_comm]; exact integerCoordinatesModPrime_prime_mul LA pa κa hint a

theorem finrank_le : finrank ℚ L ≤ ∑ v, LA.d v := by
  have hp : 1 < l := (Fact.out : l.Prime).one_lt
  have h1 : Ideal.absNorm (Ideal.span {(l : 𝓞 L)}) = l ^ finrank ℚ L := by
    rw [Ideal.absNorm_span_singleton, show (l : 𝓞 L) = algebraMap ℤ (𝓞 L) (l : ℤ) by simp,
      Algebra.norm_algebraMap, RingOfIntegers.rank]
    simp [Int.natAbs_pow]
  have h2 : Ideal.absNorm (Ideal.span {(l : 𝓞 L)}) = Nat.card (integerCoordinatesModPrime LA pa κa hint).range := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, ← AddSubgroup.index_ker, ker_integerCoordinatesModPrime LA pa κa hint hmem]
    rfl
  have h3 : Nat.card (integerCoordinatesModPrime LA pa κa hint).range ≤ Nat.card (∀ v, Fin (LA.d v) → ZMod l) :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have h4 : Nat.card (∀ v, Fin (LA.d v) → ZMod l) = l ^ ∑ v, LA.d v := by
    rw [Nat.card_pi, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [h4, ← h2, h1] at h3
  exact (Nat.pow_le_pow_iff_right hp).1 h3

end count

end ReductionKernelRankBound
end PhiModuleTheory
end
end
section

open NumberField IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv toV)
open UnitaryLift (cP cL)
open scoped Classical

noncomputable section
namespace PhiModuleTheory
namespace ConjugatePlaceApproximation₂

variable {L : Type} [Field L] [NumberField L] [IsCMField L]

theorem conjugatePlace_injective : Function.Injective (cP : Pl L → Pl L) :=
  Function.LeftInverse.injective (AutomorphyLiftingStatement.cPl_cPl (E := L))

section conjugateHalfAdele
variable {ι : Type} [Fintype ι] (pa : ι → Pl L) (y : ∀ i, Fv L (pa i))

def conjugateHalfAdele (w : Pl L) : Fv L w :=
  if h : ∃ i, pa i = w then h.choose_spec ▸ (y h.choose / 2)
  else if h' : ∃ i, cP (pa i) = w then cL h'.choose_spec (y h'.choose / 2) else 0

variable {pa}

theorem conjugateHalfAdele_apply_place (hinj : Function.Injective pa) (i : ι) : conjugateHalfAdele pa y (pa i) = y i / 2 := by
  have h : ∃ j, pa j = pa i := ⟨i, rfl⟩
  rw [conjugateHalfAdele, dif_pos h]
  have key : ∀ j (e : pa j = pa i), (e ▸ (y j / 2) : Fv L (pa i)) = y i / 2 := by
    intro j e
    obtain rfl := hinj e
    rfl
  exact key _ h.choose_spec

theorem conjugateHalfAdele_apply_conjugatePlace (hinj : Function.Injective pa) (hsep : ∀ i j, cP (pa i) ≠ pa j) (i : ι) :
    conjugateHalfAdele pa y (cP (pa i)) = cL rfl (y i / 2) := by
  have h0 : ¬ ∃ j, pa j = cP (pa i) := fun ⟨j, e⟩ => hsep i j e.symm
  have h : ∃ j, cP (pa j) = cP (pa i) := ⟨i, rfl⟩
  rw [conjugateHalfAdele, dif_neg h0, dif_pos h]
  have key : ∀ j (e : cP (pa j) = cP (pa i)), cL e (y j / 2) = cL rfl (y i / 2) := by
    intro j e
    obtain rfl := hinj (conjugatePlace_injective e)
    rfl
  exact key _ h.choose_spec

theorem eventually_norm_conjugateHalfAdele_le_one : ∀ᶠ w in Filter.cofinite, ‖conjugateHalfAdele pa y w‖ ≤ 1 := by
  refine Filter.eventually_cofinite.2 ((Set.finite_range pa).union (Set.finite_range (fun i => cP (pa i))) |>.subset ?_)
  intro w hw
  by_contra hc
  simp only [Set.mem_union, Set.mem_range, not_or, not_exists] at hc
  apply hw
  rw [conjugateHalfAdele, dif_neg (fun ⟨i, e⟩ => hc.1 i e), dif_neg (fun ⟨i, e⟩ => hc.2 i e), norm_zero]
  exact zero_le_one

end conjugateHalfAdele
theorem approx {ι : Type} [Fintype ι] {pa : ι → Pl L} (hinj : Function.Injective pa)
    (hsep : ∀ i j, cP (pa i) ≠ pa j) (y : ∀ i, Fv L (pa i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ z : L, star z = z ∧ ∀ i, ‖y i - toV (pa i) z‖ ≤ ε := by
  obtain ⟨q, hq, -⟩ := SymplecticTransfer.IteratedFiniteDifferences.strong_approx (conjugateHalfAdele pa y) (eventually_norm_conjugateHalfAdele_le_one y)
    (Finset.univ.image pa ∪ Finset.univ.image (fun i => cP (pa i))) hε
  refine ⟨q + star q, by rw [star_add, star_star, add_comm], fun i => ?_⟩
  have h1 : ‖y i / 2 - toV (pa i) q‖ ≤ ε := by
    have := hq (pa i) (by simp)
    rwa [conjugateHalfAdele_apply_place y hinj] at this
  have h2 : ‖y i / 2 - toV (pa i) (star q)‖ ≤ ε := by
    have := hq (cP (pa i)) (by simp)
    rw [conjugateHalfAdele_apply_conjugatePlace y hinj hsep] at this
    have e : y i / 2 - toV (pa i) (star q) =
        cL (AutomorphyLiftingStatement.cPl_cPl (pa i)) (cL rfl (y i / 2) - toV (cP (pa i)) q) := by
      rw [map_sub, UnitaryLift.cL_cL' rfl, UnitaryLift.completionConj_embedding]
    rw [e, UnitaryLift.norm_cL]
    exact this
  have e : y i - toV (pa i) (q + star q) = (y i / 2 - toV (pa i) q) + (y i / 2 - toV (pa i) (star q)) := by
    rw [map_add]; ring
  rw [e]
  exact SymplecticTransfer.norm_add_le_of_le_local h1 h2

end ConjugatePlaceApproximation₂
end PhiModuleTheory
end
end
section

open NumberField IsDedekindDomain Module
open AdelicSymplecticBasics (Pl Fv toV)
open UnitaryLift (cP)
open scoped Classical

noncomputable section
namespace PhiModuleTheory
namespace LocalCoordinateSurjectivity

theorem exists_delta {ι : Type} [Fintype ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) : ∃ δ > 0, ∀ i, δ ≤ f i := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨1, one_pos, fun i => (IsEmpty.false i).elim⟩
  · refine ⟨Finset.univ.inf' Finset.univ_nonempty f, (Finset.lt_inf'_iff _).2 fun i _ => hf i,
      fun i => Finset.inf'_le _ (Finset.mem_univ i)⟩

variable {l : ℕ} [Fact l.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[l] E]
  {L : Type} [Field L] [NumberField L]

theorem norm_l_pos (w : Pl L) : 0 < ‖(l : Fv L w)‖ := by
  have : (l : Fv L w) = toV w (l : L) := (map_natCast _ _).symm
  rw [this, norm_pos_iff, map_ne_zero]
  exact_mod_cast (Fact.out : l.Prime).ne_zero

theorem coord_small {LA : Classicality.LocalDataAtPrime l O E} {v : LA.V} {w : Pl L} (κ : LA.K v ≃+* Fv L w)
    (hint : ∀ x, x ∈ LA.Ov v ↔ Valued.v (κ x) ≤ 1) (x : LA.K v) (k : ℕ)
    (h : ‖κ x‖ ≤ ‖(l : Fv L w)‖ ^ k) (i : Fin (LA.d v)) : ‖(LA.bs v).repr x i‖ ≤ ‖(l : ℚ_[l])‖ ^ k := by
  have hl : (l : ℚ_[l]) ^ k ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : l.Prime).ne_zero)
  have hm : ((l : ℚ_[l]) ^ k)⁻¹ • x ∈ LA.Ov v := by
    rw [ReductionKernelRankBound.mem_iff κ hint, ReductionKernelRankBound.kap_smul, map_inv₀, map_pow, map_natCast, map_inv₀, map_pow,
      map_natCast, norm_mul, norm_inv, norm_pow]
    exact inv_mul_le_one_of_le₀ h (by positivity)
  have := ReductionKernelRankBound.coord_of_mem hm i
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, norm_mul, norm_inv, norm_pow] at this
  have hp : 0 < ‖(l : ℚ_[l])‖ ^ k := by rw [← norm_pow]; exact norm_pos_iff.2 hl
  rwa [inv_mul_le_iff₀ hp, mul_one] at this

section surj
variable (LA : Classicality.LocalDataAtPrime l O E) (pa : LA.V → Pl L) (κa : ∀ v, LA.K v ≃+* Fv L (pa v))
  (hint : ∀ v x, x ∈ LA.Ov v ↔ Valued.v (κa v x) ≤ 1) (S : Set LA.V) {n : ℕ} (b : Fin n → L)

def localProductEmbedding₂ (z : L) : ∀ v : S, LA.K v := fun v => (κa v).symm (toV (pa v) z)

theorem localProductEmbedding_sum (q : Fin n → ℚ) :
    localProductEmbedding₂ LA pa κa S (∑ i, (q i : L) * b i) = ∑ i, (q i : ℚ_[l]) • localProductEmbedding₂ LA pa κa S (b i) := by
  funext v
  simp [localProductEmbedding₂, map_sum, Algebra.smul_def, map_ratCast]

def localProductCombination : (Fin n → ℚ_[l]) →ₗ[ℚ_[l]] (∀ v : S, LA.K v) :=
  Fintype.linearCombination ℚ_[l] (fun i => localProductEmbedding₂ LA pa κa S (b i))

theorem localProductCombination_apply (c : Fin n → ℚ_[l]) : localProductCombination LA pa κa S b c = ∑ i, c i • localProductEmbedding₂ LA pa κa S (b i) := by
  simp [localProductCombination, Fintype.linearCombination_apply]

def coordE : (∀ v : S, LA.K v) ≃ₗ[ℚ_[l]] (∀ v : S, Fin (LA.d v) → ℚ_[l]) :=
  LinearEquiv.piCongrRight fun v => (LA.bs v).equivFun

theorem coordE_apply (y : ∀ v : S, LA.K v) (v : S) (i : Fin (LA.d v)) : coordE LA S y v i = (LA.bs v).repr (y v) i := rfl

include hint in
theorem surj [IsCMField L] (hinj : Function.Injective pa) (hsep : ∀ u u' : S, cP (pa u) ≠ pa u')
    (hb : ∀ x : L, star x = x → ∃ q : Fin n → ℚ, x = ∑ i, (q i : L) * b i) :
    Function.Surjective (localProductCombination LA pa κa S b) := by
  intro y
  let W := LinearMap.range ((coordE LA S).toLinearMap ∘ₗ localProductCombination LA pa κa S b)
  have hW : IsClosed (W : Set (∀ v : S, Fin (LA.d v) → ℚ_[l])) := Submodule.closed_of_finiteDimensional W
  have hy : coordE LA S y ∈ closure (W : Set (∀ v : S, Fin (LA.d v) → ℚ_[l])) := by
    refine (Metric.mem_closure_iff (α := ∀ v : S, Fin (LA.d v) → ℚ_[l])).2 fun ε hε => ?_
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (Padic.norm_p_lt_one : ‖(l : ℚ_[l])‖ < 1)
    obtain ⟨δ, hδ, hδle⟩ := exists_delta (fun v : S => ‖(l : Fv L (pa v))‖ ^ k)
      (fun v => pow_pos (norm_l_pos _) k)
    obtain ⟨z, hz, hzy⟩ := ConjugatePlaceApproximation₂.approx (ι := S) (pa := fun v => pa v)
      (fun u u' h => Subtype.ext (hinj h)) hsep (fun v => κa v (y v)) hδ
    obtain ⟨q, rfl⟩ := hb z hz
    refine ⟨coordE LA S (localProductEmbedding₂ LA pa κa S (∑ i, (q i : L) * b i)), ⟨fun i => (q i : ℚ_[l]), ?_⟩, ?_⟩
    · simp [localProductCombination_apply, localProductEmbedding_sum]
    · rw [dist_eq_norm, ← map_sub]
      refine (pi_norm_lt_iff hε).2 fun v => (pi_norm_lt_iff hε).2 fun i => lt_of_le_of_lt ?_ hk
      rw [coordE_apply]
      apply coord_small (κa v) (hint v) _ k _ i
      rw [Pi.sub_apply, localProductEmbedding₂, map_sub, RingEquiv.apply_symm_apply]
      exact (hzy v).trans (hδle v)
  rw [hW.closure_eq] at hy
  obtain ⟨c, hc⟩ := hy
  exact ⟨c, (coordE LA S).injective hc⟩

end surj

end LocalCoordinateSurjectivity
end PhiModuleTheory
end
end
section

open NumberField IsDedekindDomain WeilDeligneTheory.F
open scoped Classical

noncomputable section
namespace PhiModuleTheory
namespace PadicCompletionRank
variable (l : ℕ) [hl : Fact l.Prime]

def ratPlaceAt : HeightOneSpectrum (𝓞 ℚ) := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨l, hl.out⟩
section qsec
noncomputable local instance (priority := 5000) adicAlgCl1 {R : Type*} [CommRing R] [IsDedekindDomain R] {K S : Type*} [Field K]
    [CommSemiring S] [Algebra R K] [IsFractionRing R K] (v : HeightOneSpectrum R) [Algebra S K] :
    Algebra S (v.adicCompletion K) :=
  HeightOneSpectrum.instAlgebraAdicCompletion (R := R) (K := K) (S := S) (v := v)
def padicCompletionEquiv : ℚ_[l] ≃+* FinitePlaceCompletion (ratPlaceAt l) := (Padic.adicCompletionEquiv (𝓞 ℚ) ⟨l, hl.out⟩).toAlgEquiv.toRingEquiv
lemma qeIso_apply (x : ℚ_[l]) : padicCompletionEquiv l x = Padic.adicCompletionEquiv (𝓞 ℚ) ⟨l, hl.out⟩ x := rfl
lemma continuous_padicCompletionEquiv : Continuous (padicCompletionEquiv l) := (Padic.adicCompletionEquiv (𝓞 ℚ) ⟨l, hl.out⟩).continuous

lemma ratPlaceAt_asIdeal₂ : (ratPlaceAt l).asIdeal = Ideal.span {(l : 𝓞 ℚ)} := by
  change Ideal.map _ (Ideal.span {((l : ℕ) : ℤ)}) = _
  rw [Ideal.map_span, Set.image_singleton]
  congr 2
  simp

lemma valued_qeIso_le_one_iff (x : ℚ_[l]) : Valued.v (padicCompletionEquiv l x) ≤ 1 ↔ ‖x‖ ≤ 1 := by
  constructor
  · intro h
    have e := PadicInt.coe_adicCompletionIntegersEquiv_symm_apply (𝓞 ℚ) ⟨l, hl.out⟩ ⟨padicCompletionEquiv l x, h⟩
    have e2 : (Padic.adicCompletionEquiv (𝓞 ℚ) ⟨l, hl.out⟩).symm (padicCompletionEquiv l x) = x :=
      (Padic.adicCompletionEquiv (𝓞 ℚ) ⟨l, hl.out⟩).symm_apply_apply x
    have e3 : ((PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) ⟨l, hl.out⟩).symm ⟨padicCompletionEquiv l x, h⟩ : ℚ_[l]) = x :=
      e.trans e2
    rw [← e3]
    exact PadicInt.norm_le_one _
  · intro h
    have e := PadicInt.coe_adicCompletionIntegersEquiv_apply (𝓞 ℚ) ⟨l, hl.out⟩ ⟨x, h⟩
    rw [qeIso_apply, show x = ((⟨x, h⟩ : ℤ_[l]) : ℚ_[l]) from rfl, ← e]
    exact (PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) ⟨l, hl.out⟩ ⟨x, h⟩).2

end qsec
variable {l}
variable {L : Type} [Field L] [NumberField L]

lemma liesOver_ratPlaceAt_iff₂ (w : HeightOneSpectrum (𝓞 L)) : PlaceLiesOverAlong₂ (algebraMap ℚ L) (ratPlaceAt l) w ↔ (l : 𝓞 L) ∈ w.asIdeal := by
  constructor
  · intro h
    have : (l : 𝓞 ℚ) ∈ (ratPlaceAt l).asIdeal := by rw [ratPlaceAt_asIdeal₂]; exact Ideal.mem_span_singleton_self _
    rw [← h, Ideal.mem_comap, map_natCast] at this
    exact this
  · intro h
    have hm := (ratPlaceAt l).isMaximal
    refine (hm.eq_of_le ?_ ?_).symm
    · exact (Ideal.IsPrime.comap _ (hK := w.isPrime)).ne_top
    · rw [ratPlaceAt_asIdeal₂, Ideal.span_le, Set.singleton_subset_iff]
      show _ ∈ w.asIdeal.comap _
      rw [Ideal.mem_comap, map_natCast]; exact h

variable {w : HeightOneSpectrum (𝓞 L)} (h : (l : 𝓞 L) ∈ w.asIdeal)
include h

def completionExtensionHom : FinitePlaceCompletion (ratPlaceAt l) →+* FinitePlaceCompletion w := ((liesOver_ratPlaceAt_iff₂ w).2 h).ex.choose
lemma completionExtensionHom_extends : Ex (algebraMap ℚ L) (completionExtensionHom h) := ((liesOver_ratPlaceAt_iff₂ w).2 h).ex.choose_spec
def padicToCompletion₂ : ℚ_[l] →+* FinitePlaceCompletion w := (completionExtensionHom h).comp (padicCompletionEquiv l).toRingHom
lemma phi_cont : Continuous (padicToCompletion₂ h) := (completionExtensionHom_extends h).1.comp (continuous_padicCompletionEquiv l)
lemma phi_int (x : ℚ_[l]) : Valued.v (padicToCompletion₂ h x) ≤ 1 ↔ ‖x‖ ≤ 1 := by
  obtain ⟨e, he, hv⟩ := (completionExtensionHom_extends h).val ((liesOver_ratPlaceAt_iff₂ w).2 h)
  rw [← valued_qeIso_le_one_iff, padicToCompletion₂, RingHom.comp_apply, hv]
  exact pow_le_one_iff he
lemma phi_l : Valued.v (padicToCompletion₂ h l) < 1 := by
  rw [map_natCast]
  have e : ((l : ℕ) : FinitePlaceCompletion w) = algebraMap L (FinitePlaceCompletion w) (algebraMap (𝓞 L) L (l : 𝓞 L)) := by
    rw [map_natCast, map_natCast]
  rw [e, val_alg, HeightOneSpectrum.valuation_lt_one_iff_mem]
  exact h
abbrev completionPadicAlgebra : Algebra ℚ_[l] (FinitePlaceCompletion w) := (padicToCompletion₂ h).toAlgebra

lemma fin_rank : letI := completionPadicAlgebra h; letI := (completionExtensionHom h).toAlgebra;
    FiniteDimensional ℚ_[l] (FinitePlaceCompletion w) ∧ Module.finrank ℚ_[l] (FinitePlaceCompletion w) = Module.finrank (FinitePlaceCompletion (ratPlaceAt l)) (FinitePlaceCompletion w) := by
  let _ := completionPadicAlgebra h
  let _ : Algebra (FinitePlaceCompletion (ratPlaceAt l)) (FinitePlaceCompletion w) := (completionExtensionHom h).toAlgebra
  let _ : Algebra ℚ_[l] (FinitePlaceCompletion (ratPlaceAt l)) := (padicCompletionEquiv l).toRingHom.toAlgebra
  have : IsScalarTower ℚ_[l] (FinitePlaceCompletion (ratPlaceAt l)) (FinitePlaceCompletion w) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Module.Finite (FinitePlaceCompletion (ratPlaceAt l)) (FinitePlaceCompletion w) := (completionExtensionHom_extends h).fin
  let f := LinearEquiv.ofBijective (Algebra.linearMap ℚ_[l] (FinitePlaceCompletion (ratPlaceAt l))) (padicCompletionEquiv l).bijective
  have : Module.Finite ℚ_[l] (FinitePlaceCompletion (ratPlaceAt l)) := Module.Finite.equiv f
  refine ⟨Module.Finite.trans (FinitePlaceCompletion (ratPlaceAt l)) (FinitePlaceCompletion w), ?_⟩
  rw [← Module.finrank_mul_finrank ℚ_[l] (FinitePlaceCompletion (ratPlaceAt l)) (FinitePlaceCompletion w), ← f.finrank_eq, Module.finrank_self, one_mul]

end PadicCompletionRank
end PhiModuleTheory
end
end
section

open scoped Classical nonZeroDivisors

noncomputable section
namespace PhiModuleTheory
namespace CompletionIntegralBasis
variable (l : ℕ) [Fact l.Prime] {F : Type} [Field F] [Algebra ℚ_[l] F] [FiniteDimensional ℚ_[l] F]
  [Algebra ℤ_[l] F] [IsScalarTower ℤ_[l] ℚ_[l] F]

theorem int_basis : ∃ b : Module.Basis (Fin (Module.finrank ℚ_[l] F)) ℚ_[l] F,
    ∀ x, IsIntegral ℤ_[l] x ↔ ∀ i, ‖b.repr x i‖ ≤ 1 := by
  let C := integralClosure ℤ_[l] F
  have : Module.IsTorsionFree ℤ_[l] F := Module.IsTorsionFree.trans ℚ_[l]
  have : Module.Free ℤ_[l] C := IsIntegralClosure.module_free ℤ_[l] ℚ_[l] F C
  have : Module.Finite ℤ_[l] C := IsIntegralClosure.finite ℤ_[l] ℚ_[l] F C
  have hr : Module.finrank ℤ_[l] C = Module.finrank ℚ_[l] F := IsIntegralClosure.rank ℤ_[l] ℚ_[l] F C
  let bC := Module.finBasisOfFinrankEq ℤ_[l] C hr
  have : IsLocalization (Algebra.algebraMapSubmonoid C ℤ_[l]⁰) F :=
    IsIntegralClosure.isLocalization ℤ_[l] ℚ_[l] F C
  let b := Module.Basis.localizationLocalization ℚ_[l] ℤ_[l]⁰ F bC
  refine ⟨b, fun x => ⟨fun hx i => ?_, fun hx => ?_⟩⟩
  · have e : x = algebraMap C F ⟨x, hx⟩ := rfl
    rw [e, Module.Basis.localizationLocalization_repr_algebraMap]
    exact PadicInt.norm_le_one _
  · let t : Fin _ → ℤ_[l] := fun i => ⟨b.repr x i, hx i⟩
    let c : C := ∑ i, t i • bC i
    have e : algebraMap C F c = x := b.repr.injective <| Finsupp.ext fun i => by
      rw [Module.Basis.localizationLocalization_repr_algebraMap]
      simp only [c, map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
        Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply, mul_one,
        mul_zero, map_zero, apply_ite]
      rw [Finset.sum_ite_eq' Finset.univ i (fun x => algebraMap ℤ_[l] ℚ_[l] (t x)), if_pos (Finset.mem_univ _)]
      rfl
    rw [← e]
    exact c.2

end CompletionIntegralBasis
end PhiModuleTheory
end
end
section

open NumberField IsDedekindDomain WeilDeligneTheory.F PhiModuleTheory.PadicCompletionRank
open scoped Classical

noncomputable section
namespace PhiModuleTheory
namespace CompletionTowerIntegrality
variable {l : ℕ} [Fact l.Prime] {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)}
  (h : (l : 𝓞 L) ∈ w.asIdeal)
include h

abbrev completionPadicIntAlgebra : Algebra ℤ_[l] (FinitePlaceCompletion w) := ((padicToCompletion₂ h).comp (algebraMap ℤ_[l] ℚ_[l])).toAlgebra

lemma tower : letI := completionPadicAlgebra h; letI := completionPadicIntAlgebra h; IsScalarTower ℤ_[l] ℚ_[l] (FinitePlaceCompletion w) :=
  letI := completionPadicAlgebra h; letI := completionPadicIntAlgebra h; IsScalarTower.of_algebraMap_eq fun _ => rfl

lemma continuousSMul_completion : letI := completionPadicAlgebra h; ContinuousSMul ℚ_[l] (FinitePlaceCompletion w) := by
  let _ := completionPadicAlgebra h
  exact ⟨by simp only [Algebra.smul_def]; exact ((phi_cont h).comp continuous_fst).mul continuous_snd⟩

lemma int_of (x : FinitePlaceCompletion w) : letI := completionPadicIntAlgebra h; IsIntegral ℤ_[l] x → Valued.v x ≤ 1 := by
  let _ := completionPadicIntAlgebra h
  intro hx
  let O := w.adicCompletionIntegers L
  let f : ℤ_[l] →+* O := ((padicToCompletion₂ h).comp (algebraMap ℤ_[l] ℚ_[l])).codRestrict O.toSubring fun z => by
    show Valued.v (padicToCompletion₂ h (z : ℚ_[l])) ≤ 1
    rw [phi_int]; exact PadicInt.norm_le_one z
  let _ : Algebra ℤ_[l] O := f.toAlgebra
  have : IsScalarTower ℤ_[l] O (FinitePlaceCompletion w) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Valuation.Integers.mem_of_integral (HeightOneSpectrum.adicCompletionIntegers.integers L w) hx.tower_top

lemma int_iff (x : FinitePlaceCompletion w) : letI := completionPadicIntAlgebra h; Valued.v x ≤ 1 ↔ IsIntegral ℤ_[l] x := by
  let _ := completionPadicAlgebra h
  let _ := completionPadicIntAlgebra h
  have := tower h
  have := continuousSMul_completion h
  have : FiniteDimensional ℚ_[l] (FinitePlaceCompletion w) := (fin_rank h).1
  obtain ⟨b, hb⟩ := CompletionIntegralBasis.int_basis l (F := FinitePlaceCompletion w)
  refine ⟨fun hx => ?_, int_of h x⟩
  have hc : IsClosed {y : FinitePlaceCompletion w | IsIntegral ℤ_[l] y} := by
    have e : {y : FinitePlaceCompletion w | IsIntegral ℤ_[l] y} = ⋂ i, (fun y => b.coord i y) ⁻¹' Metric.closedBall 0 1 := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right,
        Module.Basis.coord_apply]
      exact hb y
    rw [e]
    exact isClosed_iInter fun i => Metric.isClosed_closedBall.preimage (b.coord i).continuous_of_finiteDimensional
  exact int_dense hc (fun a => (a.isIntegral_coe.algebraMap (B := FinitePlaceCompletion w)).tower_top) hx

theorem int_basis_w : letI := completionPadicAlgebra h; ∃ b : Module.Basis (Fin (Module.finrank ℚ_[l] (FinitePlaceCompletion w))) ℚ_[l] (FinitePlaceCompletion w),
    ∀ x, Valued.v x ≤ 1 ↔ ∀ i, ‖b.repr x i‖ ≤ 1 := by
  let _ := completionPadicAlgebra h
  let _ := completionPadicIntAlgebra h
  have := tower h
  have : FiniteDimensional ℚ_[l] (FinitePlaceCompletion w) := (fin_rank h).1
  obtain ⟨b, hb⟩ := CompletionIntegralBasis.int_basis l (F := FinitePlaceCompletion w)
  exact ⟨b, fun x => (int_iff h x).trans (hb x)⟩

end CompletionTowerIntegrality
end PhiModuleTheory
end
end
section

open NumberField IsDedekindDomain WeilDeligneTheory.F PhiModuleTheory.PadicCompletionRank
open scoped Classical

noncomputable section
namespace PhiModuleTheory
namespace LocalDegreeSum
variable {l : ℕ} [Fact l.Prime] {L : Type} [Field L] [NumberField L]

lemma mem_T {w : HeightOneSpectrum (𝓞 L)} : w ∈ PlacesOverHom (algebraMap ℚ L) (ratPlaceAt l) ↔ (l : 𝓞 L) ∈ w.asIdeal :=
  mem_placesOverHom.trans (liesOver_ratPlaceAt_iff₂ w)

lemma map_eq : RingOfIntegers.mapRingHom (algebraMap ℚ L) = algebraMap (𝓞 ℚ) (𝓞 L) :=
  RingHom.ext fun _ => RingOfIntegers.ext rfl

lemma hTv (w : HeightOneSpectrum (𝓞 L)) :
    w ∈ PlacesOverHom (algebraMap ℚ L) (ratPlaceAt l) ↔ w.asIdeal.under (𝓞 ℚ) = (ratPlaceAt l).asIdeal := by
  rw [mem_placesOverHom, PlaceLiesOverAlong₂, map_eq]

theorem span {w : HeightOneSpectrum (𝓞 L)} (h : (l : 𝓞 L) ∈ w.asIdeal) (y : FinitePlaceCompletion w) :
    ∃ c : Fin (Module.finrank ℚ L) → ℚ_[l], y = ∑ i, padicToCompletion₂ h (c i) * algebraMap L (FinitePlaceCompletion w) (Module.finBasis ℚ L i) := by
  let T := PlacesOverHom (algebraMap ℚ L) (ratPlaceAt l)
  let _ : ∀ u : T, Algebra (AdelicSymplecticBasics.Fv ℚ (ratPlaceAt l)) (AdelicSymplecticBasics.Fv L u.1) := fun u => (completionExtensionHom (mem_T.1 u.2)).toAlgebra
  obtain ⟨β, hβ⟩ := AutomorphicRepresentationsGL.exists_basis T (v := ratPlaceAt l) hTv (fun u => (completionExtensionHom_extends (mem_T.1 u.2)).1)
    (fun u a => (completionExtensionHom_extends (mem_T.1 u.2)).2 a) (Module.finBasis ℚ L)
  let u0 : T := ⟨w, mem_T.2 h⟩
  have hy := congrFun (β.sum_repr (Pi.single u0 y)) u0
  rw [Pi.single_eq_same] at hy
  set r := β.repr (Pi.single u0 y) with hr
  refine ⟨fun i => (padicCompletionEquiv l).symm (r i), ?_⟩
  conv_lhs => rw [← hy]
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, hβ, Algebra.smul_def]
  simp only [padicToCompletion₂, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    RingEquiv.apply_symm_apply]
  rfl

lemma phi_uniq {w : HeightOneSpectrum (𝓞 L)} (h : (l : 𝓞 L) ∈ w.asIdeal) (f : ℚ_[l] →+* FinitePlaceCompletion w)
    (hf : Continuous f) : f = padicToCompletion₂ h :=
  RingHom.ext fun x => congrFun (DenseRange.equalizer (Padic.denseRange_ratCast l) hf (phi_cont h)
    (funext fun (q : ℚ) => by simp only [Function.comp_apply, map_ratCast])) x

theorem sum_rank : ∑ u : PlacesOverHom (algebraMap ℚ L) (ratPlaceAt l), (letI := completionPadicAlgebra (mem_T.1 u.2); Module.finrank ℚ_[l] (FinitePlaceCompletion u.1)) =
    Module.finrank ℚ L := by
  have e := finrank_sum (c := algebraMap ℚ L) (ratPlaceAt l)
  have hs : (algebraMap ℚ L).toAlgebra = (inferInstance : Algebra ℚ L) := Subsingleton.elim _ _
  have e2 : @Module.finrank ℚ L _ _ ((algebraMap ℚ L).toAlgebra.toModule) = Module.finrank ℚ L := by rw [hs]
  refine Eq.trans (Finset.sum_congr rfl fun u _ => ?_) (e.trans e2)
  rw [(fin_rank (mem_T.1 u.2)).2, show exT u = completionExtensionHom (mem_T.1 u.2) from (isContinuousExtension_placesOverHom u).uniq (completionExtensionHom_extends _)]

end LocalDegreeSum
end PhiModuleTheory
end
end
section

open NumberField IsDedekindDomain WeilDeligneTheory.F PhiModuleTheory.PadicCompletionRank PhiModuleTheory.CompletionTowerIntegrality AutomorphyLiftingStatement
open scoped Classical

noncomputable section
namespace PhiModuleTheory
namespace CompletionNormExtension
variable {l : ℕ} [Fact l.Prime] {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)}
  (h : (l : 𝓞 L) ∈ w.asIdeal)
include h

lemma expand {A : Type} [CommRing A] [Algebra ℚ_[l] A] (τ : letI := completionPadicAlgebra h; FinitePlaceCompletion w →ₐ[ℚ_[l]] A) (y : FinitePlaceCompletion w) :
    ∃ c : Fin (Module.finrank ℚ L) → ℚ_[l], τ y = ∑ i, algebraMap ℚ_[l] A (c i) *
      τ (algebraMap L (FinitePlaceCompletion w) (Module.finBasis ℚ L i)) := by
  let _ := completionPadicAlgebra h
  obtain ⟨c, hc⟩ := LocalDegreeSum.span h y
  refine ⟨c, ?_⟩
  rw [hc, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, show padicToCompletion₂ h (c i) = algebraMap ℚ_[l] (FinitePlaceCompletion w) (c i) from rfl, AlgHom.commutes]

lemma ext_L {A : Type} [CommRing A] [Algebra ℚ_[l] A] (τ τ' : letI := completionPadicAlgebra h; FinitePlaceCompletion w →ₐ[ℚ_[l]] A)
    (e : ∀ x : L, τ (algebraMap L (FinitePlaceCompletion w) x) = τ' (algebraMap L (FinitePlaceCompletion w) x)) : τ = τ' := by
  let _ := completionPadicAlgebra h
  refine AlgHom.ext fun y => ?_
  obtain ⟨c, hc⟩ := LocalDegreeSum.span h y
  rw [hc, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_mul, show padicToCompletion₂ h (c i) = algebraMap ℚ_[l] (FinitePlaceCompletion w) (c i) from rfl, AlgHom.commutes,
    AlgHom.commutes, e]

lemma mem_E (E : IntermediateField ℚ_[l] (Ql l)) (hE : ∀ (σ : L →+* Ql l) x, σ x ∈ E)
    (τ : letI := completionPadicAlgebra h; FinitePlaceCompletion w →ₐ[ℚ_[l]] Ql l) (y : FinitePlaceCompletion w) : τ y ∈ E := by
  let _ := completionPadicAlgebra h
  obtain ⟨c, hc⟩ := expand h τ y
  rw [hc]
  exact E.sum_mem fun i _ => E.mul_mem (E.algebraMap_mem _)
    (hE ((τ : FinitePlaceCompletion w →+* Ql l).comp (algebraMap L (FinitePlaceCompletion w))) _)

lemma norm_le (τ : letI := completionPadicAlgebra h; FinitePlaceCompletion w →ₐ[ℚ_[l]] Ql l) {y : FinitePlaceCompletion w} (hy : Valued.v y ≤ 1) : ‖τ y‖ ≤ 1 := by
  let _ := completionPadicAlgebra h
  let _ := completionPadicIntAlgebra h
  have := tower h
  have hi := (int_iff h y).1 hy
  have h2 : IsIntegral ℤ_[l] (τ y) := hi.map (τ.restrictScalars ℤ_[l])
  let O := (Valued.v : Valuation (Ql l) NNReal).integer
  let f : ℤ_[l] →+* O := (algebraMap ℤ_[l] (Ql l)).codRestrict O fun z => by
    show _ ∈ Ol l
    rw [mem_padicClosureIntegers_iff_norm_le_one₂]
    rw [IsScalarTower.algebraMap_apply ℤ_[l] ℚ_[l] (Ql l), norm_algebraMap']
    exact PadicInt.norm_le_one z
  let _ : Algebra ℤ_[l] O := f.toAlgebra
  have : IsScalarTower ℤ_[l] O (Ql l) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h3 := Valuation.Integers.mem_of_integral (Valuation.integer.integers (Valued.v : Valuation (Ql l) NNReal))
    (h2.tower_top (A := O))
  rw [← mem_padicClosureIntegers_iff_norm_le_one₂]
  exact h3

omit [Fact l.Prime] h in
lemma one_le_ord_of_valuation_lt_one₂ {y : FinitePlaceCompletion w} (hy0 : y ≠ 0) (hy : Valued.v y < 1) : 1 ≤ od (Units.mk0 y hy0) := by
  have e := completion_valued_eq_exp_neg_ord₂ (Units.mk0 y hy0)
  rw [Units.val_mk0] at e
  rw [e, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hy
  omega

omit [NumberField L] h in
lemma l_norm : ‖((l : ℕ) : Ql l)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[l] (Ql l)), norm_algebraMap']
  exact Padic.norm_p_lt_one

lemma norm_lt (τ : letI := completionPadicAlgebra h; FinitePlaceCompletion w →ₐ[ℚ_[l]] Ql l) {y : FinitePlaceCompletion w} (hy : Valued.v y < 1) : ‖τ y‖ < 1 := by
  let _ := completionPadicAlgebra h
  by_cases hy0 : y = 0
  · simp [hy0]
  have hl0 : padicToCompletion₂ h l ≠ 0 := by
    rw [map_natCast]; exact Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  obtain ⟨ka, hka⟩ : ∃ ka : ℕ, od (Units.mk0 y hy0) = ka := ⟨_, (Int.toNat_of_nonneg (by
    have := one_le_ord_of_valuation_lt_one₂ hy0 hy; omega)).symm⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, od (Units.mk0 _ hl0) = m := ⟨_, (Int.toNat_of_nonneg (by
    have := one_le_ord_of_valuation_lt_one₂ hl0 (phi_l h); omega)).symm⟩
  have hka1 : 1 ≤ ka := by have := one_le_ord_of_valuation_lt_one₂ hy0 hy; omega
  have hm1 : 1 ≤ m := by have := one_le_ord_of_valuation_lt_one₂ hl0 (phi_l h); omega
  have vy := completion_valued_eq_exp_neg_ord₂ (Units.mk0 y hy0)
  have vl := completion_valued_eq_exp_neg_ord₂ (Units.mk0 _ hl0)
  rw [Units.val_mk0] at vy vl
  rw [hka] at vy
  rw [hm] at vl
  set z := y ^ m / padicToCompletion₂ h l ^ ka with hz
  have vz : Valued.v z ≤ 1 := by
    rw [hz, map_div₀, map_pow, map_pow, vy, vl, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul, ← WithZero.exp_sub]
    rw [← WithZero.exp_zero, WithZero.exp_le_exp]
    simp only [nsmul_eq_mul]; ring_nf; exact le_refl _
  have ey : y ^ m = z * padicToCompletion₂ h l ^ ka := by rw [hz, div_mul_cancel₀ _ (pow_ne_zero _ hl0)]
  have eτ : τ y ^ m = τ z * ((l : ℕ) : Ql l) ^ ka := by
    rw [← map_pow, ey, map_mul, map_pow, show padicToCompletion₂ h l = algebraMap ℚ_[l] (FinitePlaceCompletion w) l from rfl, AlgHom.commutes,
      map_natCast]
  have h1 : ‖τ y‖ ^ m < 1 := by
    rw [← norm_pow, eτ, norm_mul, norm_pow]
    calc ‖τ z‖ * ‖((l : ℕ) : Ql l)‖ ^ ka ≤ 1 * ‖((l : ℕ) : Ql l)‖ ^ ka :=
          mul_le_mul_of_nonneg_right (norm_le h τ vz) (by positivity)
      _ < 1 := by rw [one_mul]; exact pow_lt_one₀ (norm_nonneg _) (l_norm (l := l)) (by omega)
  by_contra hc
  push Not at hc
  exact absurd h1 (not_lt.2 (one_le_pow₀ hc))

end CompletionNormExtension
end PhiModuleTheory
end
end
section

open NumberField IsDedekindDomain WeilDeligneTheory.F PhiModuleTheory.PadicCompletionRank PhiModuleTheory.CompletionTowerIntegrality PhiModuleTheory.CompletionNormExtension AutomorphyLiftingStatement
open scoped Classical

noncomputable section
namespace PhiModuleTheory
namespace LocalDatumConstruction
variable {l : ℕ} [Fact l.Prime] {L : Type} [Field L] [NumberField L]

section emb
variable {w : HeightOneSpectrum (𝓞 L)} (h : (l : 𝓞 L) ∈ w.asIdeal) (E : IntermediateField ℚ_[l] (Ql l))
  (hE : ∀ (σ : L →+* Ql l) x, σ x ∈ E)
include h hE

def embE : (letI := completionPadicAlgebra h; FinitePlaceCompletion w →ₐ[ℚ_[l]] E) ≃ (letI := completionPadicAlgebra h; FinitePlaceCompletion w →ₐ[ℚ_[l]] Ql l) :=
  letI := completionPadicAlgebra h
  { toFun := fun τ => E.val.comp τ
    invFun := fun τ => τ.codRestrict E.toSubalgebra fun y => mem_E h E hE τ y
    left_inv := fun _ => AlgHom.ext fun _ => Subtype.ext rfl
    right_inv := fun _ => AlgHom.ext fun _ => rfl }

lemma card_emb : letI := completionPadicAlgebra h; Nat.card (FinitePlaceCompletion w →ₐ[ℚ_[l]] E) = Module.finrank ℚ_[l] (FinitePlaceCompletion w) := by
  let _ := completionPadicAlgebra h
  have := (fin_rank h).1
  rw [Nat.card_congr (embE h E hE), Nat.card_eq_fintype_card, AlgHom.card]

lemma norm_prod (x : FinitePlaceCompletion w) : letI := completionPadicAlgebra h; letI := (fin_rank h).1;
    letI : Fintype (FinitePlaceCompletion w →ₐ[ℚ_[l]] E) := Fintype.ofFinite _;
    algebraMap ℚ_[l] E (Algebra.norm ℚ_[l] x) = ∏ τ : (FinitePlaceCompletion w →ₐ[ℚ_[l]] E), τ x := by
  let _ := completionPadicAlgebra h
  have := (fin_rank h).1
  let _ : Fintype (FinitePlaceCompletion w →ₐ[ℚ_[l]] E) := Fintype.ofFinite _
  apply Subtype.ext
  rw [IntermediateField.coe_prod]
  show algebraMap ℚ_[l] (Ql l) _ = _
  rw [Algebra.norm_eq_prod_embeddings]
  exact (Fintype.prod_equiv (embE h E hE) _ _ fun τ => rfl).symm

end emb

section mkLoc
variable (E : IntermediateField ℚ_[l] (Ql l)) [Algebra (LocalLiftingRing.OE E) E]
  (hc : ∀ o : LocalLiftingRing.OE E, ((algebraMap (LocalLiftingRing.OE E) E o : E) : Ql l) = o) (hE : ∀ (σ : L →+* Ql l) x, σ x ∈ E)
  {V : Type} [Fintype V] (pa : V → HeightOneSpectrum (𝓞 L)) (hpa : ∀ v, (l : 𝓞 L) ∈ (pa v).asIdeal)
  (ϖ : ∀ v, (FinitePlaceCompletion (pa v))ˣ) (hϖ : ∀ v, od (ϖ v) = 1)

omit [Fintype V] in
include hϖ in
lemma v_unif (v : V) : Valued.v ((ϖ v : FinitePlaceCompletion (pa v))) = WithZero.exp (-1) := by
  rw [completion_valued_eq_exp_neg_ord₂, hϖ]

omit [Algebra (LocalLiftingRing.OE E) E] in
lemma one_le_of_unit {y : LocalLiftingRing.OE E} (hy : IsUnit y) : 1 ≤ ‖(y : Ql l)‖ := by
  obtain ⟨z, hz⟩ := hy.exists_right_inv
  have e : (y : Ql l) * (z : Ql l) = 1 := congrArg Subtype.val hz
  have hz1 : ‖(z : Ql l)‖ ≤ 1 := mem_padicClosureIntegers_iff_norm_le_one₂.1 (Subring.mem_inf.1 z.2).2
  have := congrArg norm e
  rw [norm_mul, norm_one] at this
  nlinarith [norm_nonneg (y : Ql l), norm_nonneg (z : Ql l)]

omit [Fintype V] [Algebra (LocalLiftingRing.OE E) E] in
include hpa in
lemma fin_emb (v : V) : Finite (letI := completionPadicAlgebra (hpa v); FinitePlaceCompletion (pa v) →ₐ[ℚ_[l]] E) := by
  let _ := completionPadicAlgebra (hpa v)
  have := (fin_rank (hpa v)).1
  infer_instance

omit [Algebra (LocalLiftingRing.OE E) E] in
lemma prod_fib {β : V → Type} [∀ v, Fintype (β v)] {M : Type} [CommMonoid M] (f : (Σ v, β v) → M) (v : V) :
    ∏ e ∈ Finset.univ.filter (fun e : Σ v, β v => e.1 = v), f e = ∏ t : β v, f ⟨v, t⟩ := by
  rw [Finset.prod_filter, Fintype.prod_sigma, Finset.prod_eq_single v]
  · simp
  · intro b _ hb; simp [hb]
  · intro hv; exact absurd (Finset.mem_univ v) hv

include hc hE hpa hϖ

def mkLoc : Classicality.LocalDataAtPrime l (LocalLiftingRing.OE E) E where
  V := V
  K v := FinitePlaceCompletion (pa v)
  alg v := completionPadicAlgebra (hpa v)
  Ov v := (Valued.v (R := FinitePlaceCompletion (pa v))).valuationSubring
  ϖ := ϖ
  mem v := by
    refine ⟨(Valuation.mem_valuationSubring_iff _ _).2 ?_, fun hm => ?_⟩
    · rw [v_unif pa ϖ hϖ]; exact WithZero.exp_le_exp.2 (by norm_num)
    · rw [Valuation.mem_valuationSubring_iff, Units.val_inv_eq_inv_val, map_inv₀, v_unif pa ϖ hϖ,
        ← WithZero.exp_neg, neg_neg, ← WithZero.exp_zero, WithZero.exp_le_exp] at hm
      norm_num at hm
  fac v x := by
    refine ⟨od x, x * ϖ v ^ (-od x), ?_, ?_, ?_⟩
    · rw [Valuation.mem_valuationSubring_iff, mem_completionUnits_iff_valued.1 (split (hϖ v) x)]
    · rw [Valuation.mem_valuationSubring_iff, Units.val_inv_eq_inv_val, map_inv₀, mem_completionUnits_iff_valued.1 (split (hϖ v) x),
        inv_one]
    · rw [mul_comm x, ← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul]
  d v := letI := completionPadicAlgebra (hpa v); Module.finrank ℚ_[l] (FinitePlaceCompletion (pa v))
  bs v := (int_basis_w (hpa v)).choose
  int v x := (Valuation.mem_valuationSubring_iff _ _).trans ((int_basis_w (hpa v)).choose_spec x)
  Emb := Σ v, (letI := completionPadicAlgebra (hpa v); FinitePlaceCompletion (pa v) →ₐ[ℚ_[l]] E)
  fE := by
    have : ∀ v, Fintype (letI := completionPadicAlgebra (hpa v); FinitePlaceCompletion (pa v) →ₐ[ℚ_[l]] E) := fun v =>
      @Fintype.ofFinite _ (fin_emb E pa hpa v)
    infer_instance
  pl e := e.1
  τ e := e.2
  τint e x hx := by
    let _ := completionPadicAlgebra (hpa e.1)
    have hn : ‖((e.2 x : E) : Ql l)‖ ≤ 1 :=
      norm_le (hpa e.1) (E.val.comp e.2) ((Valuation.mem_valuationSubring_iff _ _).1 hx)
    exact ⟨⟨(e.2 x : Ql l), Subring.mem_inf.2 ⟨(e.2 x).2, mem_padicClosureIntegers_iff_norm_le_one₂.2 hn⟩⟩, Subtype.ext (hc _)⟩
  τϖ e y hy hu := by
    let _ := completionPadicAlgebra (hpa e.1)
    have h1 := one_le_of_unit E hu
    have h2 : ‖((e.2 (ϖ e.1 : FinitePlaceCompletion (pa e.1)) : E) : Ql l)‖ < 1 :=
      norm_lt (hpa e.1) (E.val.comp e.2) (by rw [v_unif pa ϖ hϖ]; exact WithZero.exp_lt_exp.2 (by norm_num))
    rw [← hy, hc] at h2
    linarith
  nrm v x := by
    let _ := completionPadicAlgebra (hpa v)
    have := (fin_rank (hpa v)).1
    let _ : Fintype (FinitePlaceCompletion (pa v) →ₐ[ℚ_[l]] E) := Fintype.ofFinite _
    let hf : ∀ v', Fintype (letI := completionPadicAlgebra (hpa v'); FinitePlaceCompletion (pa v') →ₐ[ℚ_[l]] E) := fun v' =>
      @Fintype.ofFinite _ (fin_emb E pa hpa v')
    rw [norm_prod (hpa v) E hE (x v)]
    exact (prod_fib (β := fun v' => (letI := completionPadicAlgebra (hpa v'); FinitePlaceCompletion (pa v') →ₐ[ℚ_[l]] E))
      (fun e => e.2 (x e.1)) v).symm

lemma mk_card (v : V) : (Finset.univ.filter fun e => (mkLoc E hc hE pa hpa ϖ hϖ).pl e = v).card =
    (mkLoc E hc hE pa hpa ϖ hϖ).d v := by
  let hf : ∀ v', Fintype (letI := completionPadicAlgebra (hpa v'); FinitePlaceCompletion (pa v') →ₐ[ℚ_[l]] E) := fun v' =>
    @Fintype.ofFinite _ (fin_emb E pa hpa v')
  show (Finset.univ.filter fun e : (Σ v, (letI := completionPadicAlgebra (hpa v); FinitePlaceCompletion (pa v) →ₐ[ℚ_[l]] E)) => e.1 = v).card =
    (letI := completionPadicAlgebra (hpa v); Module.finrank ℚ_[l] (FinitePlaceCompletion (pa v)))
  let _ := completionPadicAlgebra (hpa v)
  rw [Finset.card_filter, Fintype.sum_sigma, Finset.sum_eq_single v]
  · simp only [if_true, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
    rw [Fintype.card_eq_nat_card]
    exact card_emb (hpa v) E hE
  · intro b _ hb; simp [hb]
  · intro hv; exact absurd (Finset.mem_univ v) hv

end mkLoc

end LocalDatumConstruction
end PhiModuleTheory
end
end
