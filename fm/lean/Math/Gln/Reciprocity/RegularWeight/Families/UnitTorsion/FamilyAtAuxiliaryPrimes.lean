import Gln.Reciprocity.RegularWeight.ClassFieldTheory.RayClassCharacters.Statements
import Gln.Reciprocity.RegularWeight.Families.UnitTorsion.ProductPointApproximation
section

open scoped Classical
noncomputable section
namespace Classicality
namespace BlockPolynomialFamilyDefs
variable {O : Type} [CommRing O] {q N : ℕ}

def tInv (O : Type) [CommRing O] (z : PlaceRankIndex q N) : LaurentRingAtQ O q N := AddMonoidAlgebra.single (-Pi.single z 1) 1

def blkPol (B : Finset (Fin N)) (τ : PlaceRankIndex q N → Oˣ) (i : Fin q) (b : Bool) : Polynomial O :=
  ∏ a ∈ (if b then B else Bᶜ), (Polynomial.X - Polynomial.C (τ (i, a) : O))

def idempotentApprox (B : Finset (Fin N)) (τ : PlaceRankIndex q N → Oˣ) (g2 : Fin q → Polynomial O) (l n : ℕ) (z : PlaceRankIndex q N) : LaurentRingAtQ O q N :=
  (Polynomial.aeval (laurentVar O z) (g2 z.1 * blkPol B τ z.1 false)) ^ (l ^ n)

def uV (B : Finset (Fin N)) (τ : PlaceRankIndex q N → Oˣ) (g2 : Fin q → Polynomial O) (l n : ℕ) (z : PlaceRankIndex q N) : LaurentRingAtQ O q N :=
  tInv O z * idempotentApprox B τ g2 l n z

def generatingProduct (B : Finset (Fin N)) (τ : PlaceRankIndex q N → Oˣ) (g2 : Fin q → Polynomial O) (l n : ℕ) (i : Fin q) :
    Polynomial (LaurentRingAtQ O q N) :=
  ∏ a : Fin N, (1 + Polynomial.X * Polynomial.C (uV B τ g2 l n (i, a)))

def piD (B : Finset (Fin N)) (τ : PlaceRankIndex q N → Oˣ) (g2 : Fin q → Polynomial O) (l n : ℕ) (η : O) (i : Fin q) :
    LaurentRingAtQ O q N :=
  (generatingProduct B τ g2 l n i).divX.eval (algebraMap O _ η)

def blockProdDivXEval (B : Finset (Fin N)) (τ : PlaceRankIndex q N → Oˣ) (η : O) (i : Fin q) : O :=
  (∏ a ∈ B, (1 + Polynomial.X * Polynomial.C (((τ (i, a))⁻¹ : Oˣ) : O))).divX.eval η

def wD (B : Finset (Fin N)) (τ : PlaceRankIndex q N → Oˣ) (g2 : Fin q → Polynomial O) (l n : ℕ) (η : O) (K : ℕ)
    (i : Fin q) : LaurentRingAtQ O q N :=
  algebraMap O _ (blockProdDivXEval B τ η i) * ∑ k ∈ Finset.range K, (-(algebraMap O _ η * piD B τ g2 l n η i)) ^ k +
    ∑ k ∈ Finset.range K, (-1) ^ (k + 1) * algebraMap O _ η ^ k * piD B τ g2 l n η i ^ (k + 1)

def xD (B : Finset (Fin N)) (τ : PlaceRankIndex q N → Oˣ) (g2 : Fin q → Polynomial O) (l n : ℕ) (η : O) (K : ℕ)
    (b' : ℕ → O) (i : Fin q) : LaurentRingAtQ O q N :=
  ∑ k ∈ Finset.range K, algebraMap O _ (b' k) * wD B τ g2 l n η K i ^ (k + 1)

def cD (B : Finset (Fin N)) (τ : PlaceRankIndex q N → Oˣ) (g2 : Fin q → Polynomial O) (l : ℕ) (ϖ : O) (η' : Fin q → O)
    (b' : Fin q → ℕ → O) (κ : ℕ → ℕ) : ℕ → PlaceRankIndex q N → Fin 1 → LaurentRingAtQ O q N := fun n z _ =>
  algebraMap O _ (η' z.1) * tInv O z * idempotentApprox B τ g2 l n z +
    idempotentApprox B τ g2 l n z * xD B τ g2 l n (ϖ * η' z.1) (κ n) (b' z.1) z.1 +
    algebraMap O _ (η' z.1) * tInv O z * idempotentApprox B τ g2 l n z ^ 2 *
      (algebraMap O _ ϖ * xD B τ g2 l n (ϖ * η' z.1) (κ n) (b' z.1) z.1)

def IsTruncatedBinomialRoot (ϖ η : O) (m : ℕ) (b' : ℕ → O) : Prop :=
  ∀ K : ℕ, ∃ y : Polynomial O, (1 + Polynomial.C ϖ * ∑ k ∈ Finset.range K, Polynomial.C (b' k) * Polynomial.X ^ (k + 1)) ^ m =
    1 + Polynomial.C η * Polynomial.X + Polynomial.C (ϖ ^ (K + 1)) * y

end BlockPolynomialFamilyDefs
end Classicality
end
end
section

open Filter
open scoped Classical
noncomputable section
namespace Classicality
namespace FamilyConstructionStatements
open BlockPolynomialFamilyDefs

def NormEqResultant : Prop := ∀ (A R : Type) [CommRing A] [CommRing R] [Nontrivial R] (φ : A →+* R) (N : ℕ) (S : Finset (Fin N))
  (t : Fin N → R) (f F : Polynomial A) (n : ℕ), f.map φ = ∏ a ∈ S, (Polynomial.X - Polynomial.C (t a)) →
  F.natDegree ≤ n → φ (f.resultant F S.card n) = ∏ a ∈ S, (F.map φ).eval (t a)
def PowCongruenceImproves : Prop := ∀ (A : Type) [CommRing A] (I : Ideal A) (l k : ℕ) (x : A), (l : A) ∈ I → 1 ≤ k → x - 1 ∈ I ^ k →
  x ^ l - 1 ∈ I ^ (k + 1)
def Bin : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : LocalLiftingRing.Cf l) (ϖ η : LocalLiftingRing.OE E) (m : ℕ), FiniteDimensional ℚ_[l] E → FramedDeformation.Unif ϖ →
  0 < m → ‖((η : LocalLiftingRing.OE E) : AutomorphyLiftingStatement.Ql l)‖ < ‖((m * l : ℕ) : AutomorphyLiftingStatement.Ql l)‖ → ∃ b' : ℕ → LocalLiftingRing.OE E, IsTruncatedBinomialRoot ϖ η m b'
def FamilyEquivariant : Prop := ∀ (O : Type) [CommRing O] (q N : ℕ) (B : Finset (Fin N)) (τ : PlaceRankIndex q N → Oˣ) (g2 : Fin q → Polynomial O)
  (l : ℕ) (ϖ : O) (η' : Fin q → O) (b' : Fin q → ℕ → O) (κ : ℕ → ℕ), Eqv (cD B τ g2 l ϖ η' b' κ)
def FamilyAtQMiddleClause : Prop := ∀ (O : Type) [CommRing O] [Nontrivial O] (q m N : ℕ) (B : Finset (Fin N)) (τ : PlaceRankIndex q N → Oˣ)
  (g1 g2 : Fin q → Polynomial O) (l : ℕ) (ϖ : O) (η' : Fin q → O) (b' : Fin q → ℕ → O) (κ : ℕ → ℕ),
  (∀ i, g1 i * blkPol B τ i true + g2 i * blkPol B τ i false = 1) → B.card = m → 0 < l →
  ∀ n, ∃ (Q : Fin q × Bool × Fin (N + 1) → PlaceRankIndex q N → LaurentRingAtQ O q N) (y : PlaceRankIndex q N → LaurentRingAtQ O q N), (∀ x, BlkEqv B (Q x)) ∧
    BlkEqv B y ∧ ∀ z, cD B τ g2 l ϖ η' b' κ n z 0 =
      (if z.2 ∈ B then AddMonoidAlgebra.single (-Pi.single z 1) (η' z.1) else 0) + ∑ x, blockEsymmSub B τ x * Q x z +
        algebraMap O (LaurentRingAtQ O q N) (ϖ ^ κ n) * y z
def ClC : Prop := ∀ (O : Type) [CommRing O] [Nontrivial O] (q m N : ℕ) (B : Finset (Fin N)) (τ : PlaceRankIndex q N → Oˣ)
  (g1 g2 : Fin q → Polynomial O) (l : ℕ) (ϖ : O) (η' : Fin q → O) (b' : Fin q → ℕ → O) (κ : ℕ → ℕ),
  (∀ i, g1 i * blkPol B τ i true + g2 i * blkPol B τ i false = 1) → B.card = m → 2 ≤ l → ϖ ∣ (l : O) →
  (∀ i, IsTruncatedBinomialRoot ϖ (ϖ * η' i) m (b' i)) →
  ∀ j, ∀ᶠ n in atTop, ∀ i (b : Bool), ∃ (r : ℕ) (x : Fin r → LaurentRingAtQ O q N) (g : Fin r → Fin j → LaurentRingAtQ O q N) (y : LaurentRingAtQ O q N),
      (∀ s, BlkInv B (x s)) ∧ BlkInv B y ∧ (∀ s k, g s k = algebraMap _ _ ϖ ∨ ∃ x', g s k = blockEsymmSub B τ x') ∧
      ∏ a ∈ (if b then B else Bᶜ), (1 + algebraMap _ _ ϖ * cD B τ g2 l ϖ η' b' κ n (i, a) 0) =
        algebraMap _ _ (if b then ∏ a ∈ B, (1 + ϖ * η' i * ((τ (i, a))⁻¹ : Oˣ)) else 1) + ∑ s, x s * ∏ k, g s k +
          algebraMap O (LaurentRingAtQ O q N) (ϖ ^ κ n) * y

theorem cop {O : Type} [CommRing O] {q N : ℕ} (B : Finset (Fin N)) (τ : PlaceRankIndex q N → Oˣ)
    (hτ : ∀ i a b, a ∈ B → b ∉ B → IsUnit ((τ (i, a) : O) - τ (i, b))) (i : Fin q) :
    IsCoprime (blkPol B τ i true) (blkPol B τ i false) := by
  simp only [blkPol, if_true, Bool.false_eq_true, if_false]
  refine IsCoprime.prod_left fun a ha => IsCoprime.prod_right fun b hb => ?_
  exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (hτ i a b ha (Finset.mem_compl.1 hb))

theorem dvd_l {l : ℕ} [Fact l.Prime] {E : LocalLiftingRing.Cf l} {ϖ : LocalLiftingRing.OE E} (hϖ : FramedDeformation.Unif ϖ) : ϖ ∣ (l : LocalLiftingRing.OE E) := by
  refine hϖ.2 _ ?_
  have h1 : (((l : LocalLiftingRing.OE E)) : AutomorphyLiftingStatement.Ql l) = algebraMap ℚ_[l] (AutomorphyLiftingStatement.Ql l) (l : ℚ_[l]) := by simp
  rw [h1, PadicAlgCl.norm_extends]
  exact Padic.norm_p_lt_one

theorem familyAtQExists_of_clauses (hB : Bin) (hE : FamilyEquivariant) (hCB : FamilyAtQMiddleClause) (hCC : ClC) : T.FamilyAtQExists := by
  intro l _ E ϖ q m N B τ η' κ hfd hϖ hcard hm hτ hη
  choose g1 g2 hg using fun i => cop B τ hτ i
  choose b' hb' using fun i => hB l E ϖ (ϖ * η' i) m hfd hϖ hm (hη i)
  exact ⟨cD B τ g2 l ϖ η' b' κ, hE _ q N B τ g2 l ϖ η' b' κ, hCB _ q m N B τ g1 g2 l ϖ η' b' κ hg hcard (Fact.out : l.Prime).pos,
    hCC _ q m N B τ g1 g2 l ϖ η' b' κ hg hcard (Fact.out : l.Prime).two_le (dvd_l hϖ) hb'⟩

end FamilyConstructionStatements
end Classicality
end
end
section

open scoped Classical
noncomputable section
namespace Classicality
namespace LaurentWeylShiftAction
open BlockPolynomialFamilyDefs
variable {O : Type} [CommRing O] {q N : ℕ}

def auxiliaryTransform (w : NormFunctor.WQ q N) : (PlaceRankIndex q N → ℤ) →+ (PlaceRankIndex q N → ℤ) where
  toFun e := fun y => e (w⁻¹ • y)
  map_zero' := rfl
  map_add' _ _ := rfl

def act (O : Type) [CommRing O] (w : NormFunctor.WQ q N) : LaurentRingAtQ O q N →ₐ[O] LaurentRingAtQ O q N :=
  AddMonoidAlgebra.mapDomainAlgHom O O (auxiliaryTransform w)

theorem act_apply (w : NormFunctor.WQ q N) (x : LaurentRingAtQ O q N) :
    act O w x = AddMonoidAlgebra.mapDomain (fun e y => e (w⁻¹ • y)) x := rfl

theorem fst_smul (w : NormFunctor.WQ q N) (z : PlaceRankIndex q N) : (w • z).1 = z.1 := by
  obtain ⟨i, a⟩ := z; rfl

theorem act_t (w : NormFunctor.WQ q N) (z : PlaceRankIndex q N) : act O w (laurentVar O z) = laurentVar O (w • z) := by
  rw [act_apply, laurentVar, laurentVar, AddMonoidAlgebra.mapDomain_single]
  congr 1; ext y; simp only [Pi.single_apply, inv_smul_eq_iff]

theorem act_tInv (w : NormFunctor.WQ q N) (z : PlaceRankIndex q N) : act O w (tInv O z) = tInv O (w • z) := by
  rw [act_apply, tInv, tInv, AddMonoidAlgebra.mapDomain_single]
  congr 1; ext y; simp only [Pi.neg_apply, Pi.single_apply, inv_smul_eq_iff]

theorem act_aeval (w : NormFunctor.WQ q N) (z : PlaceRankIndex q N) (p : Polynomial O) :
    act O w (Polynomial.aeval (laurentVar O z) p) = Polynomial.aeval (laurentVar O (w • z)) p := by
  rw [← act_t]; exact (Polynomial.aeval_algHom_apply (act O w) _ p).symm

variable (B : Finset (Fin N)) (τ : PlaceRankIndex q N → Oˣ) (g2 : Fin q → Polynomial O) (l n : ℕ)

theorem act_eps (w : NormFunctor.WQ q N) (z : PlaceRankIndex q N) : act O w (idempotentApprox B τ g2 l n z) = idempotentApprox B τ g2 l n (w • z) := by
  rw [idempotentApprox, idempotentApprox, map_pow, act_aeval, fst_smul]

theorem act_u (w : NormFunctor.WQ q N) (z : PlaceRankIndex q N) : act O w (uV B τ g2 l n z) = uV B τ g2 l n (w • z) := by
  rw [uV, uV, map_mul, act_tInv, act_eps]

theorem generatingProduct_map_act (w : NormFunctor.WQ q N) (i : Fin q) :
    (generatingProduct B τ g2 l n i).map (act O w).toRingHom = generatingProduct B τ g2 l n i := by
  simp only [generatingProduct, Polynomial.map_prod, Polynomial.map_add, Polynomial.map_one, Polynomial.map_mul,
    Polynomial.map_X, Polynomial.map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, act_u]
  exact Equiv.prod_comp (w i) (fun a => 1 + Polynomial.X * Polynomial.C (uV B τ g2 l n (i, a)))

theorem divX_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (p : Polynomial R) :
    p.divX.map f = (p.map f).divX := by
  ext k; simp [Polynomial.coeff_divX, Polynomial.coeff_map]

theorem act_eval (w : NormFunctor.WQ q N) (P : Polynomial (LaurentRingAtQ O q N)) (x : LaurentRingAtQ O q N) :
    act O w (P.eval x) = (P.map (act O w).toRingHom).eval (act O w x) := by
  rw [Polynomial.eval_map]; exact Polynomial.hom_eval₂ P (RingHom.id _) (act O w).toRingHom x

theorem act_piD_eq (w : NormFunctor.WQ q N) (η : O) (i : Fin q) : act O w (piD B τ g2 l n η i) = piD B τ g2 l n η i := by
  rw [piD, act_eval, divX_map, generatingProduct_map_act, AlgHom.commutes]

theorem act_wD_eq (w : NormFunctor.WQ q N) (η : O) (K : ℕ) (i : Fin q) : act O w (wD B τ g2 l n η K i) = wD B τ g2 l n η K i := by
  simp only [wD, map_add, map_mul, map_sum, map_pow, map_neg, map_one, AlgHom.commutes, act_piD_eq]

theorem act_xD_eq (w : NormFunctor.WQ q N) (η : O) (K : ℕ) (b' : ℕ → O) (i : Fin q) :
    act O w (xD B τ g2 l n η K b' i) = xD B τ g2 l n η K b' i := by
  simp only [xD, map_mul, map_sum, map_pow, AlgHom.commutes, act_wD_eq]

theorem familyEquivariant_holds : FamilyConstructionStatements.FamilyEquivariant := by
  intro O _ q N B τ g2 l ϖ η' b' κ n w z a
  rw [← act_apply]
  simp only [cD, map_add, map_mul, map_pow, AlgHom.commutes, act_tInv, act_eps, act_xD_eq, fst_smul]

end LaurentWeylShiftAction
end Classicality
end
end
section

noncomputable section
namespace Classicality
namespace BinomialCoeffNormBound

theorem choose_mul (m k : ℕ) (hm : 0 < m) :
    Ring.choose (1 / m : ℚ) k * (k.factorial : ℚ) * (m : ℚ) ^ k = ((∏ j ∈ Finset.range k, (1 - (j : ℤ) * m) : ℤ) : ℚ) := by
  have h1 := Ring.descPochhammer_eq_factorial_smul_choose (1 / m : ℚ) k
  rw [← Polynomial.aeval_eq_smeval, Polynomial.aeval_def, ← Polynomial.eval_map, descPochhammer_map,
    descPochhammer_eval_eq_prod_range, nsmul_eq_mul] at h1
  rw [mul_comm (Ring.choose _ _), ← h1, show (m : ℚ) ^ k = (m : ℚ) ^ (Finset.range k).card by simp,
    Finset.prod_mul_pow_card]
  push_cast
  refine Finset.prod_congr rfl fun j _ => ?_
  have : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp

theorem fact_norm (l k : ℕ) [Fact l.Prime] : ‖(l : ℚ_[l])‖ ^ k ≤ ‖((k.factorial : ℕ) : ℚ_[l])‖ := by
  have hv := padicValNat_factorial_le (p := l) k
  have e1 : ((k.factorial : ℕ) : ℚ_[l]) = (((k.factorial : ℕ) : ℚ) : ℚ_[l]) := by push_cast; rfl
  rw [e1, Padic.eq_padicNorm, padicNorm.eq_zpow_of_nonzero (by positivity), padicValRat.of_nat, Padic.norm_p]
  push_cast
  rw [inv_pow, ← zpow_natCast, ← zpow_neg]
  exact zpow_le_zpow_right₀ (by exact_mod_cast (Fact.out : l.Prime).one_lt.le) (by have := @padicValRat.of_nat l k.factorial; omega)

theorem norm_x (l m k : ℕ) [Fact l.Prime] (hm : 0 < m) :
    ‖(((Ring.choose (1 / m : ℚ) k * (m : ℚ) ^ k * (l : ℚ) ^ k : ℚ)) : ℚ_[l])‖ ≤ 1 := by
  have h := choose_mul m k hm
  have hint : ‖(((Ring.choose (1 / m : ℚ) k * (k.factorial : ℚ) * (m : ℚ) ^ k : ℚ)) : ℚ_[l])‖ ≤ 1 := by
    rw [h, Rat.cast_intCast]; exact Padic.norm_int_le_one _
  push_cast at hint ⊢
  rw [norm_mul, norm_mul, norm_pow, norm_pow] at *
  calc _ ≤ ‖((Ring.choose (1 / m : ℚ) k : ℚ) : ℚ_[l])‖ * ‖(m : ℚ_[l])‖ ^ k * ‖((k.factorial : ℕ) : ℚ_[l])‖ := by
        gcongr; exact fact_norm l k
    _ = _ := by ring
    _ ≤ 1 := hint

end BinomialCoeffNormBound
end Classicality
end
end
section

noncomputable section
namespace Classicality
namespace BinomialSeriesIntegrality
open Polynomial ScaledBinomialSeriesPower

theorem coeff_sum_range_C_mul_X_pow₂ {R : Type} [CommRing R] (f : ℕ → R) (n d : ℕ) :
    (∑ k ∈ Finset.range n, C (f k) * X ^ k).coeff d = if d < n then f d else 0 := by
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases hd : d < n
  · rw [if_pos hd, Finset.sum_eq_single d (fun b _ hb => if_neg (Ne.symm hb))
      (fun h => absurd (Finset.mem_range.2 hd) h), if_pos rfl]
  · rw [if_neg hd, Finset.sum_eq_zero]
    intro b hb; rw [if_neg]; intro h; subst h; exact hd (Finset.mem_range.1 hb)

theorem coeff_truncatedBinomialSeries (m K d : ℕ) : (bS m K).coeff d = if d < K + 1 then Ring.choose (1 / m : ℚ) d else 0 := by
  rw [bS, coeff_sum_range_C_mul_X_pow₂]

theorem scale_sum_range_C_mul_X_pow {R : Type} [CommRing R] (a : R) (f : ℕ → R) (n : ℕ) :
    scale₃ (RingHom.id R) a (∑ k ∈ Finset.range n, C (f k) * X ^ k) = ∑ k ∈ Finset.range n, C (a ^ k * f k) * X ^ k := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [scale₃, coe_eval₂RingHom, eval₂_mul, eval₂_C, eval₂_X_pow, RingHom.coe_comp, Function.comp,
    RingHom.id_apply, mul_pow, C_mul, C_pow]
  ring

theorem scalePoly_X {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (a : S) : scale₃ f a X = C a * X := by
  simp [scale₃]

theorem scalePoly_sum_monomials {R : Type} [CommRing R] (ϖ : R) (r : ℕ → R) (hr0 : r 0 = 1) (K : ℕ) :
    (1 + C ϖ * ∑ k ∈ Finset.range K, C (ϖ ^ k * r (k + 1)) * X ^ (k + 1)) =
      scale₃ (RingHom.id R) ϖ (∑ k ∈ Finset.range (K + 1), C (r k) * X ^ k) := by
  rw [scale_sum_range_C_mul_X_pow, Finset.sum_range_succ', pow_zero, one_mul, hr0, C_1, pow_zero, mul_one, add_comm, Finset.mul_sum]
  refine congrArg (· + 1) (Finset.sum_congr rfl fun k _ => ?_)
  rw [C_mul, C_mul, pow_succ ϖ k, C_mul, pow_succ X k]; ring

variable {l : ℕ} [Fact l.Prime] {E : LocalLiftingRing.Cf l}

theorem mem_OE_iff_norm_le_one (x : AutomorphyLiftingStatement.Ql l) : x ∈ LocalLiftingRing.OE E ↔ x ∈ E ∧ ‖x‖ ≤ 1 := by
  simp only [LocalLiftingRing.OE]
  simp
  intro _
  rw [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one]

theorem norm_rat (x : ℚ) : ‖((x : ℚ) : AutomorphyLiftingStatement.Ql l)‖ = ‖(x : ℚ_[l])‖ := by
  rw [show ((x : ℚ) : AutomorphyLiftingStatement.Ql l) = algebraMap ℚ_[l] (AutomorphyLiftingStatement.Ql l) (x : ℚ_[l]) by simp]
  exact PadicAlgCl.norm_extends _ _

end BinomialSeriesIntegrality
end Classicality
end
end
section

noncomputable section
namespace Classicality
namespace TruncatedBinomialRoot
open Polynomial ScaledBinomialSeriesPower BinomialSeriesIntegrality

theorem bin : FamilyConstructionStatements.Bin := by
  intro l _ E ϖ η m hfd hϖ hm hη
  have hl0 := (Fact.out : l.Prime).pos
  have hml0 : ((m * l : ℕ) : AutomorphyLiftingStatement.Ql l) ≠ 0 := by exact_mod_cast (Nat.mul_pos hm hl0).ne'
  have hmlE : ((m * l : ℕ) : AutomorphyLiftingStatement.Ql l) ∈ E := natCast_mem E _
  have hlt0 : ‖(η : AutomorphyLiftingStatement.Ql l) / ((m * l : ℕ) : AutomorphyLiftingStatement.Ql l)‖ < 1 := by
    rw [norm_div]; exact (div_lt_one (norm_pos_iff.2 hml0)).2 hη
  have hd : (η : AutomorphyLiftingStatement.Ql l) / ((m * l : ℕ) : AutomorphyLiftingStatement.Ql l) ∈ LocalLiftingRing.OE E :=
    (mem_OE_iff_norm_le_one _).2 ⟨div_mem ((mem_OE_iff_norm_le_one _).1 η.2).1 hmlE, hlt0.le⟩
  obtain ⟨c, hc⟩ := hϖ.2 ⟨_, hd⟩ hlt0
  have hc2 : (η : AutomorphyLiftingStatement.Ql l) / ((m * l : ℕ) : AutomorphyLiftingStatement.Ql l) = (ϖ : AutomorphyLiftingStatement.Ql l) * c := congrArg Subtype.val hc
  have hηc : (η : AutomorphyLiftingStatement.Ql l) = ((m * l : ℕ) : AutomorphyLiftingStatement.Ql l) * ϖ * c := by
    rw [div_eq_iff hml0] at hc2; rw [hc2]; ring
  set x : ℕ → ℚ := fun k => Ring.choose (1 / m : ℚ) k * (m : ℚ) ^ k * (l : ℚ) ^ k with hx
  have hr : ∀ k, ((x k : ℚ) : AutomorphyLiftingStatement.Ql l) * (c : AutomorphyLiftingStatement.Ql l) ^ k ∈ LocalLiftingRing.OE E := fun k => by
    rw [mem_OE_iff_norm_le_one]
    refine ⟨mul_mem (SubfieldClass.ratCast_mem E _) (pow_mem ((mem_OE_iff_norm_le_one _).1 c.2).1 _), ?_⟩
    rw [norm_mul, norm_pow, norm_rat]
    exact mul_le_one₀ (BinomialCoeffNormBound.norm_x l m k hm) (by positivity) (pow_le_one₀ (norm_nonneg _) ((mem_OE_iff_norm_le_one _).1 c.2).2)
  set r : ℕ → LocalLiftingRing.OE E := fun k => ⟨_, hr k⟩ with hrdef
  have hr0 : r 0 = 1 := Subtype.ext (by simp [hrdef, hx])
  have hϖ0 : ϖ ≠ 0 := by
    intro h0
    obtain ⟨u, hu⟩ := FamilyConstructionStatements.dvd_l hϖ
    rw [h0, zero_mul] at hu
    have h5 : ((l : LocalLiftingRing.OE E) : AutomorphyLiftingStatement.Ql l) = 0 := by rw [hu]; rfl
    push_cast at h5; exact (Nat.cast_ne_zero.2 hl0.ne') h5
  refine ⟨fun k => ϖ ^ k * r (k + 1), fun K => ?_⟩
  set RO : Polynomial (LocalLiftingRing.OE E) := ∑ k ∈ Finset.range (K + 1), C (r k) * X ^ k with hRO
  set σ := scale₃ (RingHom.id (LocalLiftingRing.OE E)) ϖ with hσ
  have hP : (1 + C ϖ * ∑ k ∈ Finset.range K, C (ϖ ^ k * r (k + 1)) * X ^ (k + 1)) = σ RO := by
    rw [hσ, hRO]; exact scalePoly_sum_monomials ϖ r hr0 K
  set D := (σ RO) ^ m - 1 - C η * X with hD
  have hmapRO : (σ RO).map (LocalLiftingRing.OE E).subtype = scale₃ (algebraMap ℚ (AutomorphyLiftingStatement.Ql l)) (η : AutomorphyLiftingStatement.Ql l) (bS m K) := by
    ext d
    rw [coeff_map, coeff_scl_eq_pow_mul, coeff_scl_eq_pow_mul, hRO, coeff_sum_range_C_mul_X_pow₂, coeff_truncatedBinomialSeries]
    split_ifs with h
    · show ((ϖ ^ d * r d : LocalLiftingRing.OE E) : AutomorphyLiftingStatement.Ql l) = _
      push_cast [hrdef, hx]
      rw [hηc]; simp; ring
    · simp
  have hD0 : ∀ d ≤ K, D.coeff d = 0 := by
    intro d hdK
    have h1 : D.map (LocalLiftingRing.OE E).subtype = scale₃ (algebraMap ℚ (AutomorphyLiftingStatement.Ql l)) (η : AutomorphyLiftingStatement.Ql l) ((bS m K) ^ m - 1 - X) := by
      rw [hD, Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_pow, hmapRO, Polynomial.map_one,
        Polynomial.map_mul, map_C, map_X, map_sub, map_sub, map_pow, map_one, scalePoly_X]
      rfl
    have h2 := congrArg (fun p => p.coeff d) h1
    simp only [coeff_map, coeff_scl_eq_pow_mul] at h2
    have h3 : ((D.coeff d : LocalLiftingRing.OE E) : AutomorphyLiftingStatement.Ql l) = 0 := by
      rw [show ((D.coeff d : LocalLiftingRing.OE E) : AutomorphyLiftingStatement.Ql l) = (LocalLiftingRing.OE E).subtype (D.coeff d) from rfl, h2, coeff_sub,
        coeff_sub, ScaledBinomialSeriesPower.coeff_bS_pow_eq_coeff_one_add_X m K hm d hdK, coeff_add]
      simp
    exact_mod_cast h3
  set η₁ : LocalLiftingRing.OE E := ((m * l : ℕ) : LocalLiftingRing.OE E) * c with hη₁
  have hη1 : η = ϖ * η₁ := Subtype.ext (by push_cast [hη₁]; rw [hηc]; push_cast; ring)
  set T := RO ^ m - 1 - C η₁ * X with hT
  have hDT : D = σ T := by
    rw [hD, hT, map_sub, map_sub, map_pow, map_one, map_mul, hσ, scalePoly_X, hη1]
    simp [scale₃, C_mul]; ring
  have hTc : ∀ d ≤ K, T.coeff d = 0 := by
    intro d hdK
    have h6 := hD0 d hdK
    rw [hDT, hσ, coeff_scl_eq_pow_mul] at h6
    simpa [hϖ0] using h6
  obtain ⟨T', hT'⟩ := (X_pow_dvd_iff).2 (fun d hd => hTc d (Nat.lt_succ_iff.1 hd))
  refine ⟨X ^ (K + 1) * σ T', ?_⟩
  rw [hP]
  have e : (σ RO) ^ m = 1 + C η * X + D := by rw [hD]; ring
  rw [e, hDT, hT', map_mul, map_pow, hσ, scalePoly_X, mul_pow, ← C_pow]
  simp only [Nat.succ_eq_add_one, pow_succ, C_mul]
  ring

end TruncatedBinomialRoot
end Classicality
end
end
section

namespace Classicality

theorem familyAtQExists_of_clB_of_clC (hCB : FamilyConstructionStatements.FamilyAtQMiddleClause) (hCC : FamilyConstructionStatements.ClC) : T.FamilyAtQExists :=
  FamilyConstructionStatements.familyAtQExists_of_clauses TruncatedBinomialRoot.bin LaurentWeylShiftAction.familyEquivariant_holds hCB hCC

end Classicality

end
section

open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace BlockShiftProductDifference

section
open BlockPolynomialFamilyDefs
variable {O : Type} [CommRing O] {q N : ℕ}

def auxiliaryTransform (w : NormFunctor.WQ q N) : (PlaceRankIndex q N → ℤ) →+ (PlaceRankIndex q N → ℤ) where
  toFun e := fun y => e (w⁻¹ • y)
  map_zero' := rfl
  map_add' _ _ := rfl

def act (O : Type) [CommRing O] (w : NormFunctor.WQ q N) : LaurentRingAtQ O q N →ₐ[O] LaurentRingAtQ O q N :=
  AddMonoidAlgebra.mapDomainAlgHom O O (auxiliaryTransform w)

theorem act_apply (w : NormFunctor.WQ q N) (x : LaurentRingAtQ O q N) :
    act O w x = AddMonoidAlgebra.mapDomain (fun e y => e (w⁻¹ • y)) x := rfl

theorem fst_smul (w : NormFunctor.WQ q N) (z : PlaceRankIndex q N) : (w • z).1 = z.1 := by
  obtain ⟨i, a⟩ := z; rfl

theorem act_t (w : NormFunctor.WQ q N) (z : PlaceRankIndex q N) : act O w (laurentVar O z) = laurentVar O (w • z) := by
  rw [act_apply, laurentVar, laurentVar, AddMonoidAlgebra.mapDomain_single]
  congr 1; ext y; simp only [Pi.single_apply, inv_smul_eq_iff]

theorem act_tInv (w : NormFunctor.WQ q N) (z : PlaceRankIndex q N) : act O w (tInv O z) = tInv O (w • z) := by
  rw [act_apply, tInv, tInv, AddMonoidAlgebra.mapDomain_single]
  congr 1; ext y; simp only [Pi.neg_apply, Pi.single_apply, inv_smul_eq_iff]

theorem act_aeval (w : NormFunctor.WQ q N) (z : PlaceRankIndex q N) (p : Polynomial O) :
    act O w (Polynomial.aeval (laurentVar O z) p) = Polynomial.aeval (laurentVar O (w • z)) p := by
  rw [← act_t]; exact (Polynomial.aeval_algHom_apply (act O w) _ p).symm

variable (B : Finset (Fin N)) (τ : PlaceRankIndex q N → Oˣ) (g2 : Fin q → Polynomial O) (l n : ℕ)

theorem act_eps (w : NormFunctor.WQ q N) (z : PlaceRankIndex q N) : act O w (idempotentApprox B τ g2 l n z) = idempotentApprox B τ g2 l n (w • z) := by
  rw [idempotentApprox, idempotentApprox, map_pow, act_aeval, fst_smul]

theorem act_u (w : NormFunctor.WQ q N) (z : PlaceRankIndex q N) : act O w (uV B τ g2 l n z) = uV B τ g2 l n (w • z) := by
  rw [uV, uV, map_mul, act_tInv, act_eps]

theorem map_act_generatingProduct (w : NormFunctor.WQ q N) (i : Fin q) :
    (generatingProduct B τ g2 l n i).map (act O w).toRingHom = generatingProduct B τ g2 l n i := by
  simp only [generatingProduct, Polynomial.map_prod, Polynomial.map_add, Polynomial.map_one, Polynomial.map_mul,
    Polynomial.map_X, Polynomial.map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, act_u]
  exact Equiv.prod_comp (w i) (fun a => 1 + Polynomial.X * Polynomial.C (uV B τ g2 l n (i, a)))

theorem divX_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (p : Polynomial R) :
    p.divX.map f = (p.map f).divX := by
  ext k; simp [Polynomial.coeff_divX, Polynomial.coeff_map]

theorem act_eval (w : NormFunctor.WQ q N) (P : Polynomial (LaurentRingAtQ O q N)) (x : LaurentRingAtQ O q N) :
    act O w (P.eval x) = (P.map (act O w).toRingHom).eval (act O w x) := by
  rw [Polynomial.eval_map]; exact Polynomial.hom_eval₂ P (RingHom.id _) (act O w).toRingHom x

theorem act_piD (w : NormFunctor.WQ q N) (η : O) (i : Fin q) : act O w (piD B τ g2 l n η i) = piD B τ g2 l n η i := by
  rw [piD, act_eval, divX_map, map_act_generatingProduct, AlgHom.commutes]

theorem act_wD (w : NormFunctor.WQ q N) (η : O) (K : ℕ) (i : Fin q) : act O w (wD B τ g2 l n η K i) = wD B τ g2 l n η K i := by
  simp only [wD, map_add, map_mul, map_sum, map_pow, map_neg, map_one, AlgHom.commutes, act_piD]

theorem act_invariantElement (w : NormFunctor.WQ q N) (η : O) (K : ℕ) (b' : ℕ → O) (i : Fin q) :
    act O w (xD B τ g2 l n η K b' i) = xD B τ g2 l n η K b' i := by
  simp only [xD, map_mul, map_sum, map_pow, AlgHom.commutes, act_wD]

end

section
open BlockPolynomialFamilyDefs BlockShiftProductDifference
variable {O : Type} [CommRing O] {q N : ℕ} (B : Finset (Fin N)) (τ : PlaceRankIndex q N → Oˣ)

def Pres (w : NormFunctor.WQ q N) : Prop := ∀ i l, (w • ((i, l) : PlaceRankIndex q N)).2 ∈ B ↔ l ∈ B

theorem pres_mem {w : NormFunctor.WQ q N} (hw : Pres B w) (z : PlaceRankIndex q N) : (w • z).2 ∈ B ↔ z.2 ∈ B := by
  obtain ⟨i, a⟩ := z; exact hw i a

theorem eqv_mk {x : PlaceRankIndex q N → LaurentRingAtQ O q N} (h : ∀ w, Pres B w → ∀ z, x (w • z) = act O w (x z)) :
    BlkEqv B x := h

theorem eqv_app {x : PlaceRankIndex q N → LaurentRingAtQ O q N} (h : BlkEqv B x) {w : NormFunctor.WQ q N} (hw : Pres B w) (z : PlaceRankIndex q N) :
    x (w • z) = act O w (x z) := h w hw z

theorem eqv_add {f g : PlaceRankIndex q N → LaurentRingAtQ O q N} (hf : BlkEqv B f) (hg : BlkEqv B g) : BlkEqv B (f + g) :=
  eqv_mk B fun w hw z => by simp only [Pi.add_apply, map_add, eqv_app B hf hw, eqv_app B hg hw]

theorem eqv_mul {f g : PlaceRankIndex q N → LaurentRingAtQ O q N} (hf : BlkEqv B f) (hg : BlkEqv B g) : BlkEqv B (f * g) :=
  eqv_mk B fun w hw z => by simp only [Pi.mul_apply, map_mul, eqv_app B hf hw, eqv_app B hg hw]

theorem eqv_neg {f : PlaceRankIndex q N → LaurentRingAtQ O q N} (hf : BlkEqv B f) : BlkEqv B (-f) :=
  eqv_mk B fun w hw z => by simp only [Pi.neg_apply, map_neg, eqv_app B hf hw]

theorem eqv_pow {f : PlaceRankIndex q N → LaurentRingAtQ O q N} (hf : BlkEqv B f) (k : ℕ) : BlkEqv B (f ^ k) :=
  eqv_mk B fun w hw z => by simp only [Pi.pow_apply, map_pow, eqv_app B hf hw]

theorem eqv_zero : BlkEqv B (0 : PlaceRankIndex q N → LaurentRingAtQ O q N) :=
  eqv_mk B fun w _ z => (map_zero (act O w)).symm

theorem eqv_const (c : O) : BlkEqv B (fun _ : PlaceRankIndex q N => algebraMap O (LaurentRingAtQ O q N) c) :=
  eqv_mk B fun w _ z => (AlgHom.commutes (act O w) c).symm

theorem eqv_t : BlkEqv B (fun z : PlaceRankIndex q N => laurentVar O z) :=
  eqv_mk B fun w _ z => (act_t w z).symm

theorem eqv_tInv : BlkEqv B (fun z : PlaceRankIndex q N => tInv O z) :=
  eqv_mk B fun w _ z => (act_tInv w z).symm

theorem eqv_place (c : Fin q → LaurentRingAtQ O q N) (hc : ∀ w : NormFunctor.WQ q N, Pres B w → ∀ i, act O w (c i) = c i) :
    BlkEqv B (fun z : PlaceRankIndex q N => c z.1) :=
  eqv_mk B fun w hw z => by simp only [fst_smul, hc w hw]

theorem eqv_ite (p : PlaceRankIndex q N → Prop) [DecidablePred p] (hp : ∀ w : NormFunctor.WQ q N, Pres B w → ∀ z, p (w • z) ↔ p z) {f : PlaceRankIndex q N → LaurentRingAtQ O q N}
    (hf : BlkEqv B f) : BlkEqv B (fun z => if p z then f z else 0) :=
  eqv_mk B fun w hw z => by
    by_cases h : p z
    · simp only [h, (hp w hw z).2 h, if_true, eqv_app B hf hw]
    · simp only [h, mt (hp w hw z).1 h, if_false, map_zero]

def Gd (f : PlaceRankIndex q N → LaurentRingAtQ O q N) : Prop :=
  ∃ Q : Fin q × Bool × Fin (N + 1) → PlaceRankIndex q N → LaurentRingAtQ O q N, (∀ x, BlkEqv B (Q x)) ∧ ∀ z, f z = ∑ x, blockEsymmSub B τ x * Q x z

theorem isEquivariantCombination_zero : Gd B τ (0 : PlaceRankIndex q N → LaurentRingAtQ O q N) :=
  ⟨fun _ => 0, fun _ => eqv_zero B, fun z => by simp⟩

theorem isEquivariantCombination_add {f g : PlaceRankIndex q N → LaurentRingAtQ O q N} (hf : Gd B τ f) (hg : Gd B τ g) : Gd B τ (f + g) := by
  obtain ⟨Q, hQ, hfQ⟩ := hf; obtain ⟨R, hR, hgR⟩ := hg
  exact ⟨fun x => Q x + R x, fun x => eqv_add B (hQ x) (hR x), fun z => by
    simp only [Pi.add_apply, hfQ, hgR, mul_add, Finset.sum_add_distrib]⟩

theorem isEquivariantCombination_mul {f h : PlaceRankIndex q N → LaurentRingAtQ O q N} (hh : BlkEqv B h) (hf : Gd B τ f) : Gd B τ (h * f) := by
  obtain ⟨Q, hQ, hfQ⟩ := hf
  exact ⟨fun x => h * Q x, fun x => eqv_mul B hh (hQ x), fun z => by
    simp only [Pi.mul_apply, hfQ, Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => mul_left_comm _ _ _⟩

theorem gd_congr₂ {f g : PlaceRankIndex q N → LaurentRingAtQ O q N} (hf : Gd B τ f) (h : ∀ z, f z = g z) : Gd B τ g :=
  (funext h : f = g) ▸ hf

theorem isEquivariantCombination_sum {α : Type} (s : Finset α) (f : α → PlaceRankIndex q N → LaurentRingAtQ O q N) (hf : ∀ a ∈ s, Gd B τ (f a)) :
    Gd B τ (fun z => ∑ a ∈ s, f a z) := by
  induction s using Finset.induction_on with
  | empty => exact gd_congr₂ B τ (isEquivariantCombination_zero B τ) fun z => by simp
  | insert a s ha ih =>
    refine gd_congr₂ B τ (isEquivariantCombination_add B τ (hf a (Finset.mem_insert_self a s)) (ih fun b hb => hf b (Finset.mem_insert_of_mem hb)))
      fun z => ?_
    simp only [Pi.add_apply, Finset.sum_insert ha]

theorem gd_phiL_mul (x0 : PlaceRankIndex q N → Fin q × Bool × Fin (N + 1)) (hx0 : ∀ w : NormFunctor.WQ q N, Pres B w → ∀ z, x0 (w • z) = x0 z)
    {h : PlaceRankIndex q N → LaurentRingAtQ O q N} (hh : BlkEqv B h) : Gd B τ (fun z => blockEsymmSub B τ (x0 z) * h z) := by
  refine ⟨fun x z => if x = x0 z then h z else 0, fun x => eqv_ite B (fun z => x = x0 z) (fun w hw z => by simp only [hx0 w hw]) hh,
    fun z => ?_⟩
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

end

section
open BlockPolynomialFamilyDefs BlockShiftProductDifference BlockShiftProductDifference Polynomial
variable {O : Type} [CommRing O] {q N : ℕ} (B : Finset (Fin N)) (τ : PlaceRankIndex q N → Oˣ)

theorem card_le (b : Bool) : (if b then B else Bᶜ).card ≤ N := by
  simpa using Finset.card_le_univ (if b then B else Bᶜ)

def finIdx (N j : ℕ) : Fin (N + 1) := ⟨j % (N + 1), Nat.mod_lt _ (Nat.succ_pos N)⟩

theorem fin_val {j : ℕ} (h : j ≤ N) : (finIdx N j : ℕ) = j := Nat.mod_eq_of_lt (by omega)

theorem prod_sub (i : Fin q) (b : Bool) :
    (∏ a ∈ (if b then B else Bᶜ), (X - C (laurentVar O (i, a)))) - (blkPol B τ i b).map (algebraMap O (LaurentRingAtQ O q N)) =
      ∑ j ∈ Finset.range ((if b then B else Bᶜ).card + 1),
        (-1) ^ j * (C (blockEsymmSub B τ (i, b, finIdx N j)) * X ^ ((if b then B else Bᶜ).card - j)) := by
  have hN := card_le B b
  set S := (if b then B else Bᶜ) with hS
  have h1 : (∏ a ∈ S, (X - C (laurentVar O (i, a)))) = ((S.val.map fun a => laurentVar O (i, a)).map fun t => X - C t).prod := by
    rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
  have h2 : blkPol B τ i b = ((S.val.map fun a => (τ (i, a) : O)).map fun t => X - C t).prod := by
    rw [blkPol, ← hS, Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
  rw [h1, h2, Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm, Polynomial.map_sum,
    Multiset.card_map, Multiset.card_map, Finset.card_val, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ N := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)).trans hN
  simp only [blockEsymmSub, fin_val hj', Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_neg, Polynomial.map_one,
    Polynomial.map_C, Polynomial.map_X, ← hS, C_sub]
  ring

theorem mem_blk (z : PlaceRankIndex q N) : z.2 ∈ (if decide (z.2 ∈ B) then B else Bᶜ) := by
  by_cases h : z.2 ∈ B <;> simp [h]

theorem eval_blk (z : PlaceRankIndex q N) :
    aeval (laurentVar O z) (blkPol B τ z.1 (decide (z.2 ∈ B))) =
      -∑ j ∈ Finset.range ((if decide (z.2 ∈ B) then B else Bᶜ).card + 1),
        (-1) ^ j * (blockEsymmSub B τ (z.1, decide (z.2 ∈ B), finIdx N j) *
          laurentVar O z ^ ((if decide (z.2 ∈ B) then B else Bᶜ).card - j)) := by
  have h := congrArg (eval (laurentVar O z)) (prod_sub B τ (O := O) z.1 (decide (z.2 ∈ B)))
  have h0 : eval (laurentVar O z) (∏ a ∈ (if decide (z.2 ∈ B) then B else Bᶜ), (X - C (laurentVar O (z.1, a)))) = 0 := by
    rw [eval_prod]; exact Finset.prod_eq_zero (mem_blk B z) (by simp)
  rw [eval_sub, h0, eval_map, ← aeval_def, zero_sub] at h
  rw [← neg_neg (aeval (laurentVar O z) _), h, eval_finsetSum]
  simp only [eval_mul, eval_pow, eval_neg, eval_one, eval_C, eval_X]

theorem gd_aeval_blockPolynomial : Gd B τ (fun z : PlaceRankIndex q N => aeval (laurentVar O z) (blkPol B τ z.1 (decide (z.2 ∈ B)))) := by
  have key := isEquivariantCombination_sum B τ (Finset.range (N + 1))
    (fun j z => blockEsymmSub B τ (z.1, decide (z.2 ∈ B), finIdx N j) *
      (fun z : PlaceRankIndex q N => if j ≤ (if decide (z.2 ∈ B) then B else Bᶜ).card then
        -((-1) ^ j * laurentVar O z ^ ((if decide (z.2 ∈ B) then B else Bᶜ).card - j)) else 0) z)
    fun j _ => gd_phiL_mul B τ _ (fun w hw z => by simp only [fst_smul, pres_mem B hw])
      (eqv_ite B _ (fun w hw z => by simp only [pres_mem B hw])
        (eqv_mk B fun w hw z => by simp only [pres_mem B hw, map_neg, map_mul, map_pow, map_one, act_t]))
  refine gd_congr₂ B τ key fun z => ?_
  have hN := card_le B (decide (z.2 ∈ B))
  rw [eval_blk, ← Finset.sum_neg_distrib]
  simp only [mul_ite, mul_zero]
  rw [← Finset.sum_filter]
  have hf : (Finset.range (N + 1)).filter (fun j => j ≤ (if decide (z.2 ∈ B) then B else Bᶜ).card) =
      Finset.range ((if decide (z.2 ∈ B) then B else Bᶜ).card + 1) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hf]
  exact Finset.sum_congr rfl fun j _ => by ring

end

end BlockShiftProductDifference
end Classicality
end
end
