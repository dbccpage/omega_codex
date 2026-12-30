import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.Families.PatchedFunctor.Defs
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.AdditiveEquivalences
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UniversalProperty
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.Defs
section

set_option linter.unusedVariables false
namespace Classicality
namespace MatrixScalarDivisibility

section
variable {O A : Type} [CommRing O] [Ring A] [Algebra O A]

def IsScalarMultiple (c : O) (x : A) : Prop := ∃ y : A, x = c • y

theorem isScalarMultiple_zero (c : O) : IsScalarMultiple c (0 : A) := ⟨0, by simp⟩

theorem isScalarMultiple_add {c : O} {x y : A} (hx : IsScalarMultiple c x) (hy : IsScalarMultiple c y) : IsScalarMultiple c (x + y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a + b, by simp [smul_add]⟩

theorem isScalarMultiple_neg {c : O} {x : A} (hx : IsScalarMultiple c x) : IsScalarMultiple c (-x) := by
  obtain ⟨a, rfl⟩ := hx; exact ⟨-a, by simp [smul_neg]⟩

theorem isScalarMultiple_sub {c : O} {x y : A} (hx : IsScalarMultiple c x) (hy : IsScalarMultiple c y) : IsScalarMultiple c (x - y) := by
  rw [sub_eq_add_neg]; exact isScalarMultiple_add hx (isScalarMultiple_neg hy)

theorem isScalarMultiple_mul_left {c : O} (x : A) {y : A} (hy : IsScalarMultiple c y) : IsScalarMultiple c (x * y) := by
  obtain ⟨b, rfl⟩ := hy; exact ⟨x * b, by rw [mul_smul_comm]⟩

theorem isScalarMultiple_mul_right {c : O} {x : A} (y : A) (hx : IsScalarMultiple c x) : IsScalarMultiple c (x * y) := by
  obtain ⟨a, rfl⟩ := hx; exact ⟨a * y, by rw [smul_mul_assoc]⟩

theorem isScalarMultiple_mul_mul {c c' : O} {x y : A} (hx : IsScalarMultiple c x) (hy : IsScalarMultiple c' y) : IsScalarMultiple (c * c') (x * y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy
  exact ⟨a * b, by rw [smul_mul_assoc, mul_smul_comm, smul_smul]⟩

theorem isScalarMultiple_smul {c : O} (r : O) {x : A} (hx : IsScalarMultiple c x) : IsScalarMultiple c (r • x) := by
  obtain ⟨a, rfl⟩ := hx; exact ⟨r • a, by rw [smul_smul, smul_smul, mul_comm]⟩

theorem isScalarMultiple_of_mul {c c' : O} {x : A} (hx : IsScalarMultiple (c * c') x) : IsScalarMultiple c x := by
  obtain ⟨a, rfl⟩ := hx; exact ⟨c' • a, by rw [smul_smul]⟩

theorem isScalarMultiple_one (x : A) : IsScalarMultiple (1 : O) x := ⟨x, by simp⟩

theorem isScalarMultiple_of_pow_succ {c : O} {n : ℕ} {x : A} (hx : IsScalarMultiple (c ^ (n + 1)) x) : IsScalarMultiple (c ^ n) x :=
  isScalarMultiple_of_mul (c' := c) (by rwa [← pow_succ])

theorem isScalarMultiple_sum {c : O} {s : Finset ℕ} {f : ℕ → A} (h : ∀ i ∈ s, IsScalarMultiple c (f i)) : IsScalarMultiple c (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using isScalarMultiple_zero (A := A) c
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isScalarMultiple_add (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end
end MatrixScalarDivisibility
end Classicality
end
section

set_option linter.unusedVariables false
namespace Classicality
namespace MatrixAdicSeparation
open Classicality.MatrixScalarDivisibility

theorem memI {O : Type} [CommRing O] (p : O) (m : ℕ) (x : O) :
    x ∈ ((Ideal.span {p}) ^ m • ⊤ : Submodule O O) ↔ p ^ m ∣ x := by
  simp [Ideal.span_singleton_pow, Ideal.mem_span_singleton]

theorem dvM {O ι : Type} [CommRing O] [Fintype ι] [DecidableEq ι] (c : O) (X : Matrix ι ι O) :
    IsScalarMultiple c X ↔ ∀ i j, c ∣ X i j := by
  constructor
  · rintro ⟨Y, rfl⟩ i j; exact ⟨Y i j, by simp⟩
  · intro h
    choose Y hY using h
    exact ⟨Matrix.of Y, by ext i j; simp [hY i j]⟩

theorem exists_limit_of_pow_dvd_sub_succ {O : Type} [CommRing O] (p : O) (hc : IsAdicComplete (Ideal.span {p}) O) (f : ℕ → O)
    (hf : ∀ n, p ^ n ∣ f (n + 1) - f n) : ∃ L, ∀ n, p ^ n ∣ f n - L := by
  have key : ∀ m n, m ≤ n → p ^ m ∣ f n - f m := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
      have : f (n + 1) - f m = (f (n + 1) - f n) + (f n - f m) := by ring
      rw [this]
      exact dvd_add ((pow_dvd_pow p hmn).trans (hf n)) ih
  obtain ⟨L, hL⟩ := hc.toIsPrecomplete.prec (f := f) (fun {m n} hmn => by
    rw [SModEq.sub_mem, memI]
    have := key m n hmn
    rw [← dvd_neg, neg_sub]; exact this)
  refine ⟨L, fun n => ?_⟩
  have := hL n
  rwa [SModEq.sub_mem, memI] at this

theorem eq_zero_of_forall_pow_dvd_of_isAdicComplete₂ {O : Type} [CommRing O] (p : O) (hc : IsAdicComplete (Ideal.span {p}) O) (x : O)
    (h : ∀ n, p ^ n ∣ x) : x = 0 := by
  apply hc.toIsHausdorff.haus x
  intro n
  rw [SModEq.sub_mem, sub_zero, memI]; exact h n

theorem matrix_exists_limit_of_isAdicComplete {O ι : Type} [CommRing O] [Fintype ι] [DecidableEq ι] (p : O) (hc : IsAdicComplete (Ideal.span {p}) O)
    (f : ℕ → Matrix ι ι O) (hf : ∀ n, IsScalarMultiple (p ^ n) (f (n + 1) - f n)) : ∃ L, ∀ n, IsScalarMultiple (p ^ n) (f n - L) := by
  have h1 : ∀ i j, ∃ L : O, ∀ n, p ^ n ∣ f n i j - L := fun i j =>
    exists_limit_of_pow_dvd_sub_succ p hc (fun n => f n i j) (fun n => by have := (dvM _ _).1 (hf n) i j; simpa using this)
  choose L hL using h1
  exact ⟨Matrix.of L, fun n => (dvM _ _).2 fun i j => by simpa using hL i j n⟩

theorem matrix_eq_zero_of_forall_pow_dvd₂ {O ι : Type} [CommRing O] [Fintype ι] [DecidableEq ι] (p : O) (hc : IsAdicComplete (Ideal.span {p}) O)
    (X : Matrix ι ι O) (h : ∀ n, IsScalarMultiple (p ^ n) X) : X = 0 := by
  ext i j
  exact eq_zero_of_forall_pow_dvd_of_isAdicComplete₂ p hc _ (fun n => (dvM _ _).1 (h n) i j)

theorem isUnit_natCast_of_coprime_of_isAdicComplete {O : Type} [CommRing O] (p u : ℕ) (hcop : Nat.Coprime p u)
    (hc : IsAdicComplete (Ideal.span {(p : O)}) O) : IsUnit (u : O) := by
  have hg := Nat.gcd_eq_gcd_ab p u
  rw [hcop.gcd_eq_one] at hg
  have hO : (1 : O) = (p : O) * (Nat.gcdA p u : O) + (u : O) * (Nat.gcdB p u : O) := by
    have := congrArg (fun z : ℤ => (z : O)) hg
    push_cast at this; exact this
  have hj : (p : O) * (-(Nat.gcdA p u : O)) ∈ (⊥ : Ideal O).jacobson :=
    haveI := hc
    IsAdicComplete.le_jacobson_bot (I := Ideal.span {(p : O)}) (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))
  rw [Ideal.mem_jacobson_bot] at hj
  have hu := hj 1
  have : (p : O) * (-(Nat.gcdA p u : O)) * 1 + 1 = (u : O) * (Nat.gcdB p u : O) := by
    linear_combination hO
  rw [this] at hu
  exact isUnit_of_mul_isUnit_left hu

end MatrixAdicSeparation
end Classicality
end
section

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace MatrixPolynomialDivisibility
open Classicality.MatrixScalarDivisibility Polynomial Finset

section
variable {O A : Type} [CommRing O] [Ring A] [Algebra O A]

def coef (O : Type) [CommRing O] (e i : ℕ) : O := ((Nat.choose (e + 1) (i + 2) * (e + 1) ^ i : ℕ) : O)

def HigherOrderSum (O : Type) {A : Type} [CommRing O] [Ring A] [Algebra O A] (e : ℕ) (z : A) : A := ∑ i ∈ range e, coef O e i • z ^ (i + 2)

def HigherOrderPolynomial (O : Type) [CommRing O] (e : ℕ) : O[X] := ∑ i ∈ range e, C (coef O e i) * X ^ (i + 2)

theorem polyId (e : ℕ) :
    (1 + C (((e + 1 : ℕ) : O)) * X) ^ (e + 1) = 1 + C (((e + 1 : ℕ) : O)) ^ 2 * (X + HigherOrderPolynomial O e) := by
  rw [add_comm (1 : O[X]), add_pow, sum_range_succ', sum_range_succ']
  rw [mul_add, HigherOrderPolynomial, Finset.mul_sum]
  have hs : ∀ i ∈ range e, (C (((e + 1 : ℕ) : O)) * X) ^ (i + 1 + 1) * 1 ^ (e + 1 - (i + 1 + 1)) *
      ((Nat.choose (e + 1) (i + 1 + 1) : ℕ) : O[X]) = C (((e + 1 : ℕ) : O)) ^ 2 * (C (coef O e i) * X ^ (i + 2)) := by
    intro i _
    simp only [coef, one_pow, mul_one, map_natCast, mul_pow]
    push_cast; ring
  rw [sum_congr rfl hs]
  simp only [map_natCast, Nat.choose_one_right, Nat.choose_zero_right, pow_zero, one_pow, mul_one, zero_add]
  push_cast; ring

theorem aevalQ (e : ℕ) (z : A) : aeval z (HigherOrderPolynomial O e) = HigherOrderSum O e z := by
  simp [HigherOrderPolynomial, HigherOrderSum, map_sum, Algebra.smul_def]

theorem binomId (e : ℕ) (z : A) :
    (1 + ((e + 1 : ℕ) : O) • z) ^ (e + 1) = 1 + (((e + 1 : ℕ) : O) ^ 2) • (z + HigherOrderSum O e z) := by
  have h := congrArg (aeval z) (polyId (O := O) e)
  rw [← aevalQ (O := O)]
  simp only [map_pow, map_add, map_one, map_mul, aeval_C, aeval_X] at h
  rw [Algebra.smul_def, Algebra.smul_def, map_pow]
  exact h

theorem powDiff {c : O} {a b : A} (h : IsScalarMultiple c (a - b)) (k : ℕ) : IsScalarMultiple c (a ^ k - b ^ k) := by
  induction k with
  | zero => simpa using isScalarMultiple_zero (A := A) c
  | succ k ih =>
    have : a ^ (k + 1) - b ^ (k + 1) = a ^ k * (a - b) + (a ^ k - b ^ k) * b := by
      rw [pow_succ, pow_succ]; noncomm_ring
    rw [this]; exact isScalarMultiple_add (isScalarMultiple_mul_left _ h) (isScalarMultiple_mul_right _ ih)

theorem powDiff2 {p : O} {n : ℕ} {a b : A} (ha : IsScalarMultiple p a) (hb : IsScalarMultiple p b) (h : IsScalarMultiple (p ^ n) (a - b)) (k : ℕ) :
    IsScalarMultiple (p ^ (n + 1)) (a ^ (k + 2) - b ^ (k + 2)) := by
  have : a ^ (k + 2) - b ^ (k + 2) = a ^ (k + 1) * (a - b) + (a ^ (k + 1) - b ^ (k + 1)) * b := by
    rw [pow_succ a (k + 1), pow_succ b (k + 1)]; noncomm_ring
  rw [this]
  have h1 : IsScalarMultiple p (a ^ (k + 1)) := by rw [pow_succ]; exact isScalarMultiple_mul_left _ ha
  refine isScalarMultiple_add ?_ ?_
  · rw [pow_succ']; exact isScalarMultiple_mul_mul h1 h
  · rw [pow_succ]; exact isScalarMultiple_mul_mul (powDiff h (k + 1)) hb

theorem qDiff (e : ℕ) {p : O} {n : ℕ} {a b : A} (ha : IsScalarMultiple p a) (hb : IsScalarMultiple p b) (h : IsScalarMultiple (p ^ n) (a - b)) :
    IsScalarMultiple (p ^ (n + 1)) (HigherOrderSum O e a - HigherOrderSum O e b) := by
  rw [HigherOrderSum, HigherOrderSum, ← sum_sub_distrib]
  refine isScalarMultiple_sum fun i _ => ?_
  rw [← smul_sub]; exact isScalarMultiple_smul _ (powDiff2 ha hb h i)

theorem qDv (e : ℕ) {p : O} {a : A} (ha : IsScalarMultiple p a) : IsScalarMultiple p (HigherOrderSum O e a) := by
  refine isScalarMultiple_sum fun i _ => isScalarMultiple_smul _ ?_
  rw [pow_succ]; exact isScalarMultiple_mul_left _ ha

end
end MatrixPolynomialDivisibility
end Classicality
end
end
section

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace MatrixAdicFixedPoint
open Classicality.MatrixScalarDivisibility Classicality.MatrixAdicSeparation Classicality.MatrixPolynomialDivisibility

section
variable {O ι : Type} [CommRing O] [Fintype ι] [DecidableEq ι]

def matrixFixedPointSeq (e : ℕ) (w : Matrix ι ι O) : ℕ → Matrix ι ι O
  | 0 => 0
  | n + 1 => w - HigherOrderSum O e (matrixFixedPointSeq e w n)

theorem fixPt (p : O) (hc : IsAdicComplete (Ideal.span {p}) O) (e : ℕ) (V : Matrix ι ι O) :
    ∃ L : Matrix ι ι O, IsScalarMultiple p L ∧ L + HigherOrderSum O e L = p • V := by
  have hw : IsScalarMultiple p (p • V) := ⟨V, rfl⟩
  have hp : ∀ n, IsScalarMultiple p (matrixFixedPointSeq e (p • V) n) := by
    intro n; induction n with
    | zero => exact isScalarMultiple_zero p
    | succ n ih => exact isScalarMultiple_sub hw (qDv e ih)
  have hd : ∀ n, IsScalarMultiple (p ^ n) (matrixFixedPointSeq e (p • V) (n + 1) - matrixFixedPointSeq e (p • V) n) := by
    intro n; induction n with
    | zero => rw [pow_zero]; exact isScalarMultiple_one _
    | succ n ih =>
      have : matrixFixedPointSeq e (p • V) (n + 1 + 1) - matrixFixedPointSeq e (p • V) (n + 1) =
          -(HigherOrderSum O e (matrixFixedPointSeq e (p • V) (n + 1)) - HigherOrderSum O e (matrixFixedPointSeq e (p • V) n)) := by
        show (p • V - HigherOrderSum O e (matrixFixedPointSeq e (p • V) (n + 1))) - (p • V - HigherOrderSum O e (matrixFixedPointSeq e (p • V) n)) = _
        abel
      rw [this]; exact isScalarMultiple_neg (qDiff e (hp _) (hp _) ih)
  obtain ⟨L, hL⟩ := matrix_exists_limit_of_isAdicComplete p hc _ hd
  have hLp : IsScalarMultiple p L := by
    have h1 := hL 1
    rw [pow_one] at h1
    have : L = matrixFixedPointSeq e (p • V) 1 - (matrixFixedPointSeq e (p • V) 1 - L) := by abel
    rw [this]; exact isScalarMultiple_sub (hp 1) h1
  refine ⟨L, hLp, ?_⟩
  rw [← sub_eq_zero]
  apply matrix_eq_zero_of_forall_pow_dvd₂ p hc
  intro n
  have hE : L + HigherOrderSum O e L - p • V = -(matrixFixedPointSeq e (p • V) (n + 1) - L) + (HigherOrderSum O e L - HigherOrderSum O e (matrixFixedPointSeq e (p • V) n)) := by
    show _ = -((p • V - HigherOrderSum O e (matrixFixedPointSeq e (p • V) n)) - L) + _
    abel
  rw [hE]
  refine isScalarMultiple_add (isScalarMultiple_neg (isScalarMultiple_of_pow_succ (hL (n + 1)))) (isScalarMultiple_of_pow_succ (qDiff e hLp (hp n) ?_))
  have := isScalarMultiple_neg (hL n)
  rwa [neg_sub] at this

end
end MatrixAdicFixedPoint
end Classicality
end
end
section

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace MatrixRootFiniteness
open Classicality.MatrixScalarDivisibility Classicality.MatrixAdicSeparation Classicality.MatrixPolynomialDivisibility Classicality.MatrixAdicFixedPoint

theorem rootD {O ι : Type} [CommRing O] [Fintype ι] [DecidableEq ι] (p : ℕ)
    (hc : IsAdicComplete (Ideal.span {(p : O)}) O) (a u e : ℕ) (he : p ^ a * u = e + 1) (hu : IsUnit (u : O))
    (W : Matrix ι ι O) : ∃ x : Matrix ι ι O, IsScalarMultiple (p : O) (x - 1) ∧ x ^ (e + 1) = 1 + ((p : O) ^ (2 * a + 1)) • W := by
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  obtain ⟨L, hLp, hL⟩ := fixPt (p : O) hc e (v ^ 2 • W)
  obtain ⟨L', rfl⟩ := hLp
  refine ⟨1 + ((e + 1 : ℕ) : O) • ((p : O) • L'), ⟨((e + 1 : ℕ) : O) • L', ?_⟩, ?_⟩
  · rw [add_sub_cancel_left, smul_smul, smul_smul, mul_comm]
  · rw [binomId, hL, smul_smul, smul_smul]
    congr 2
    have hd : ((e + 1 : ℕ) : O) = (p : O) ^ a * (u : O) := by rw [← he]; push_cast; ring
    rw [hd]
    linear_combination ((p : O) ^ (2 * a + 1) * ((u : O) * v + 1)) * hv

theorem smFin_holds₂ : T.SmFin := by
  intro O ι _ _ _ p K H hp hc hK hH
  haveI : (H.subgroupOf K).FiniteIndex := ⟨hH⟩
  set N := (H.subgroupOf K).normalCore with hN
  have hd : N.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  obtain ⟨e, he⟩ : ∃ e, N.index = e + 1 := Nat.exists_eq_succ_of_ne_zero hd
  set a := (e + 1).factorization p
  set u := (e + 1) / p ^ a
  have hau : p ^ a * u = e + 1 := Nat.ordProj_mul_ordCompl_eq_self (e + 1) p
  have hcop : Nat.Coprime p u := Nat.coprime_ordCompl hp (Nat.succ_ne_zero e)
  have hu : IsUnit (u : O) := isUnit_natCast_of_coprime_of_isAdicComplete p u hcop hc
  refine ⟨2 * a + 1, fun g hg => ?_⟩
  obtain ⟨W, hW⟩ := (dvM ((p : O) ^ (2 * a + 1)) (g.val - 1)).2 hg
  obtain ⟨x, hx1, hxe⟩ := rootD p hc a u e hau hu W
  have hxg : x ^ (e + 1) = g.val := by rw [hxe, ← hW]; abel
  have hr : x * (x ^ e * (g⁻¹ : GL ι O).val) = 1 := by
    rw [← mul_assoc, ← pow_succ', hxg, Units.mul_inv]
  let xu : GL ι O := ⟨x, x ^ e * (g⁻¹ : GL ι O).val, hr, mul_eq_one_comm.1 hr⟩
  have hxK : xu ∈ K := hK xu ((dvM _ _).1 hx1)
  have hmem := N.pow_index_mem (⟨xu, hxK⟩ : K)
  rw [he] at hmem
  have h2 := (H.subgroupOf K).normalCore_le hmem
  rw [Subgroup.mem_subgroupOf] at h2
  have hgx : ((⟨xu, hxK⟩ ^ (e + 1) : K) : GL ι O) = g := by
    ext1
    simp only [SubgroupClass.coe_pow, Units.val_pow_eq_pow_val]
    exact hxg
  rw [hgx] at h2
  exact h2

end MatrixRootFiniteness
end Classicality
end
end
section

namespace Classicality

theorem smFin_holds : Classicality.T.SmFin := MatrixRootFiniteness.smFin_holds₂

theorem brF_holds : Classicality.T.BrF := FiniteModuleComparison.brF_holds₂

end Classicality

end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing MvPowerSeries

noncomputable section
namespace Classicality
namespace IntegerRingPowerSeriesRegularity
section
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem maximalIdeal_isPrincipal_of_finiteDimensional (fd : FiniteDimensional ℚ_[l] E) : (maximalIdeal (OE E)).IsPrincipal := by
  obtain ⟨ϖ, h0, h1, h2⟩ := unif fd
  exact ⟨⟨ϖ, le_antisymm (fun o ho => Ideal.mem_span_singleton.2 (h2 o (mem_lam.1 ho)))
    ((Ideal.span_singleton_le_iff_mem _).2 (mem_lam.2 h1))⟩⟩

theorem lne : (l : OE E) ≠ 0 := fun h => l_ne (by
  have := congrArg (fun x : OE E => (x : Ql l)) h
  simpa using this)

theorem lmax : (l : OE E) ∈ maximalIdeal (OE E) := mem_lam.2 norm_natCast_coefficientRing_lt_one

theorem isDiscreteValuationRing_integers₃ (fd : FiniteDimensional ℚ_[l] E) : IsDiscreteValuationRing (OE E) :=
  have := noethO fd
  have : IsPrincipalIdealRing (OE E) :=
    ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain (R := OE E)).out 5 1).1 (maximalIdeal_isPrincipal_of_finiteDimensional fd)
  { not_a_field' := fun h => lne ((Submodule.mem_bot _).1 (h ▸ lmax)) }

theorem irreducible_mem_maximalIdeal {ϖ : OE E} (hϖ : Irreducible ϖ) : ϖ ∈ maximalIdeal (OE E) :=
  (mem_maximalIdeal _).2 hϖ.not_isUnit

theorem exists_prime_eq_uniformizer_pow_mul_unit (fd : FiniteDimensional ℚ_[l] E) {ϖ : OE E} (hϖ : Irreducible ϖ) :
    ∃ (e : ℕ) (w : (OE E)ˣ), (l : OE E) = ϖ ^ e * w ∧ 0 < e := by
  haveI := isDiscreteValuationRing_integers₃ fd
  obtain ⟨n, u, h⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible lne hϖ
  refine ⟨n, u, by rw [h, mul_comm], Nat.pos_of_ne_zero fun hn => ?_⟩
  have h1 := lmax (E := E)
  rw [h, hn, pow_zero, mul_one] at h1
  exact (mem_maximalIdeal _).1 h1 u.isUnit

theorem dvd_of_max (fd : FiniteDimensional ℚ_[l] E) {ϖ : OE E} (hϖ : Irreducible ϖ) {o : OE E}
    (ho : o ∈ maximalIdeal (OE E)) : ϖ ∣ o := by
  haveI := isDiscreteValuationRing_integers₃ fd
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ] at ho
  exact Ideal.mem_span_singleton.1 ho

theorem irreducible_dvd_prime (fd : FiniteDimensional ℚ_[l] E) {ϖ : OE E} (hϖ : Irreducible ϖ) : ϖ ∣ (l : OE E) :=
  dvd_of_max fd hϖ lmax

theorem finRes (fd : FiniteDimensional ℚ_[l] E) (h : ℕ) [IsLocalRing (PS E h)] : Finite (ResidueField (PS E h)) := by
  have := PolarisedDeformation.ca2.fin_pow fd (LocalLiftingRing.A.mvPowerSeriesCompleteLocal fd (Fin h)) 1
  rw [pow_one] at this
  exact this

theorem isAdicComplete_powerSeries (fd : FiniteDimensional ℚ_[l] E) (h : ℕ) [IsLocalRing (PS E h)] :
    IsAdicComplete (maximalIdeal (PS E h)) (PS E h) :=
  (LocalLiftingRing.A.mvPowerSeriesCompleteLocal fd (Fin h)).complete
end

section
variable {σ O : Type} [CommRing O]

theorem coeffX (i : σ) (m : σ →₀ ℕ) (y : MvPowerSeries σ O) :
    coeff (m + Finsupp.single i 1) (X i * y) = coeff m y := by
  rw [X, add_comm, coeff_add_monomial_mul, one_mul]

theorem divC {a : O} {z : MvPowerSeries σ O} (h : ∀ m, a ∣ coeff m z) : z ∈ Ideal.span {C a} := by
  choose w hw using h
  let W : MvPowerSeries σ O := fun m => w m
  refine Ideal.mem_span_singleton'.2 ⟨W, ?_⟩
  ext m
  rw [coeff_mul_C, hw m, mul_comm]
  rfl

theorem dvd_coeff_of_mem_span_C {a : O} {z : MvPowerSeries σ O} (h : z ∈ Ideal.span {C a}) (m : σ →₀ ℕ) : a ∣ coeff m z := by
  obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton'.1 h
  rw [coeff_mul_C]
  exact dvd_mul_left _ _

theorem C_mem_maximalIdeal_iff [IsLocalRing O] {a : O} : (C a : MvPowerSeries σ O) ∈ maximalIdeal _ ↔ a ∈ maximalIdeal O := by
  rw [LocalLiftingRing.A.mem_max, constantCoeff_C]
end
section
variable {R : Type} [CommRing R]

theorem isSMulRegular_quotient_quotient_iff (J I : Ideal R) (x : R) :
    IsSMulRegular ((R ⧸ J) ⧸ (I • ⊤ : Submodule R (R ⧸ J))) x ↔ ∀ y, x * y ∈ I ⊔ J → y ∈ I ⊔ J := by
  have key : ∀ z, (Submodule.Quotient.mk (Ideal.Quotient.mk J z) : (R ⧸ J) ⧸ (I • ⊤ : Submodule R (R ⧸ J))) = 0 ↔
      z ∈ I ⊔ J := fun z => by
    rw [Submodule.Quotient.mk_eq_zero, Ideal.smul_top_eq_map, Submodule.restrictScalars_mem,
      Ideal.Quotient.algebraMap_eq, Ideal.mem_quotient_iff_mem_sup]
  have hs : ∀ z, x • (Submodule.Quotient.mk (Ideal.Quotient.mk J z) : (R ⧸ J) ⧸ (I • ⊤ : Submodule R (R ⧸ J))) =
      Submodule.Quotient.mk (Ideal.Quotient.mk J (x * z)) := fun z => by
    rw [← Submodule.Quotient.mk_smul, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul]
  rw [isSMulRegular_iff_right_eq_zero_of_smul]
  constructor
  · intro h y hy
    rw [← key] at hy ⊢
    exact h _ (by rw [hs]; exact hy)
  · intro h m hm
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective m
    rw [hs, key] at hm
    rw [key]
    exact h y hm

theorem regR (I : Ideal R) (x : R) :
    IsSMulRegular (R ⧸ (I • ⊤ : Submodule R R)) x ↔ ∀ y, x * y ∈ I → y ∈ I := by
  have hI : (I • ⊤ : Submodule R R) = I := by
    rw [Ideal.smul_eq_mul, Ideal.mul_top]
  have key : ∀ z, (Submodule.Quotient.mk z : R ⧸ (I • ⊤ : Submodule R R)) = 0 ↔ z ∈ I := fun z => by
    rw [Submodule.Quotient.mk_eq_zero, hI]
  have hs : ∀ z, x • (Submodule.Quotient.mk z : R ⧸ (I • ⊤ : Submodule R R)) = Submodule.Quotient.mk (x * z) :=
    fun z => by rw [← Submodule.Quotient.mk_smul]; rfl
  rw [isSMulRegular_iff_right_eq_zero_of_smul]
  constructor
  · intro h y hy
    rw [← key] at hy ⊢
    exact h _ (by rw [hs]; exact hy)
  · intro h m hm
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    rw [hs, key] at hm
    rw [key]
    exact h y hm

theorem psX (a b : R) (y : PowerSeries R)
    (h : PowerSeries.X * y ∈ Ideal.span {PowerSeries.C a} ⊔ Ideal.span {PowerSeries.C b}) :
    y ∈ Ideal.span {PowerSeries.C a} ⊔ Ideal.span {PowerSeries.C b} := by
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 h
  obtain ⟨g₁, rfl⟩ := Ideal.mem_span_singleton'.1 hu
  obtain ⟨g₂, rfl⟩ := Ideal.mem_span_singleton'.1 hv
  have : y = PowerSeries.mk (fun n => PowerSeries.coeff (n + 1) g₁) * PowerSeries.C a +
      PowerSeries.mk (fun n => PowerSeries.coeff (n + 1) g₂) * PowerSeries.C b := by
    ext n
    rw [← PowerSeries.coeff_succ_X_mul, ← huv]
    simp only [map_add, PowerSeries.coeff_mul_C, PowerSeries.coeff_mk]
  rw [this]
  exact add_mem (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)))
    (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)))
end
end IntegerRingPowerSeriesRegularity
end Classicality
end
end
section

open Classicality MvPowerSeries

noncomputable section
namespace Classicality
namespace TwoVariableRenaming
section
variable {O : Type} [CommRing O]

theorem coeff_rename_equiv {σ τ : Type} (e : σ ≃ τ) (p : MvPowerSeries σ O) (d : τ →₀ ℕ) :
    coeff d (rename e p) = coeff (Finsupp.equivMapDomain e.symm d) p := by
  have hd : d = Finsupp.embDomain e.toEmbedding (Finsupp.equivMapDomain e.symm d) := by
    ext t
    obtain ⟨s, rfl⟩ := e.surjective t
    rw [show e s = e.toEmbedding s from rfl, Finsupp.embDomain_apply]
    simp
  conv_lhs => rw [hd]
  exact coeff_embDomain_rename e.toEmbedding p _

def phi (O : Type) [CommRing O] : PowerSeries (MvPowerSeries (Fin 1) O) ≃ₐ[O] MvPowerSeries (Fin 2) O :=
  (finSuccEquiv O 1).symm.trans (renameEquiv O (Equiv.swap 0 1))

theorem phi_X : phi O PowerSeries.X = X 1 := by
  rw [phi, AlgEquiv.trans_apply, (AlgEquiv.symm_apply_eq _).2 (finSuccEquiv_X_zero (R := O) (n := 1)).symm]
  exact rename_X _ _

theorem twoVariableRenaming_C_X : phi O (PowerSeries.C (X 0)) = X 0 := by
  rw [phi, AlgEquiv.trans_apply, (AlgEquiv.symm_apply_eq _).2 (finSuccEquiv_X_succ (R := O) (n := 1) 0).symm]
  exact rename_X _ _

theorem coeff_phi_symm (g : MvPowerSeries (Fin 2) O) (x : Fin 1 →₀ ℕ) (k : ℕ) :
    coeff x (PowerSeries.coeff k ((phi O).symm g)) = coeff (Finsupp.single 0 (x 0) + Finsupp.single 1 k) g := by
  rw [phi, AlgEquiv.symm_trans_apply, AlgEquiv.symm_symm, coeff_coeff_finSuccEquiv, renameEquiv_symm]
  erw [coeff_rename_equiv]
  refine congrArg (fun d => coeff d g) ?_
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Finsupp.equivMapDomain_apply, Equiv.symm_swap, Equiv.swap_apply_left,
      Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, ne_eq, zero_ne_one, not_false_eq_true,
      Finsupp.single_eq_of_ne, add_zero]
    exact Finsupp.cons_succ (0 : Fin 1) k x
  · simp
theorem phi_CC (o : O) : phi O (PowerSeries.C (C o)) = C o := by
  rw [phi, AlgEquiv.trans_apply, (AlgEquiv.symm_apply_eq _).2 (finSuccEquiv_C (R := O) (n := 1) o).symm]
  simpa [MvPowerSeries.algebraMap_apply] using (renameEquiv O (Equiv.swap (0 : Fin 2) 1)).commutes o

theorem fac (f : PowerSeries O →+* MvPowerSeries (Fin 2) O) (hf : IsFirstVariableInclusion (h := 1) f) :
    ((phi O : PowerSeries (MvPowerSeries (Fin 1) O) →+* MvPowerSeries (Fin 2) O).comp
      ((PowerSeries.C (R := MvPowerSeries (Fin 1) O)).comp ((PowerSeries.constantCoeff (R := MvPowerSeries (Fin 1) O)).comp
        (((phi O).symm : MvPowerSeries (Fin 2) O →+* PowerSeries (MvPowerSeries (Fin 1) O)).comp f)))) = f := by
  refine RingHom.ext fun p => ?_
  simp only [RingHom.comp_apply]
  conv_rhs => rw [← (phi O).apply_symm_apply (f p)]
  refine congrArg (phi O) ?_
  refine PowerSeries.ext fun k => ?_
  rcases k with _ | k
  · simp
  · rw [PowerSeries.coeff_C, if_neg (Nat.succ_ne_zero k)]
    ext x
    rw [coeff_phi_symm, hf, if_neg, map_zero]
    intro h
    have := congrArg (fun d : Fin 2 →₀ ℕ => d 1) h
    simp at this

theorem fC (f : PowerSeries O →+* MvPowerSeries (Fin 2) O) (hf : IsFirstVariableInclusion (h := 1) f) (a : O) :
    f (PowerSeries.C a) = C a := by
  ext d
  rw [hf, coeff_C, PowerSeries.coeff_C]
  by_cases h : d = Finsupp.single 0 (d 0)
  · rw [if_pos h]
    by_cases h0 : d 0 = 0
    · rw [if_pos h0, if_pos (by rw [h, h0, Finsupp.single_zero])]
    · rw [if_neg h0, if_neg (fun e => h0 (by rw [e]; rfl))]
  · rw [if_neg h, if_neg (fun e => h (by rw [e]; simp))]
end
section
variable {O : Type} [CommRing O]

theorem mem2 {R S : Type} [CommRing R] [CommRing S] (g : R →+* S) {a b z : R}
    (h : z ∈ Ideal.span {a} ⊔ Ideal.span {b}) : g z ∈ Ideal.span {g a} ⊔ Ideal.span {g b} := by
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 h
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.1 hu
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.1 hv
  rw [map_add, map_mul, map_mul]
  exact add_mem (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)))
    (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)))

theorem mem_span_sup_span_of_X_one_mul_mem (a b : MvPowerSeries (Fin 1) O) (y : MvPowerSeries (Fin 2) O)
    (h : X 1 * y ∈ Ideal.span {TwoVariableRenaming.phi O (PowerSeries.C a)} ⊔ Ideal.span {TwoVariableRenaming.phi O (PowerSeries.C b)}) :
    y ∈ Ideal.span {TwoVariableRenaming.phi O (PowerSeries.C a)} ⊔ Ideal.span {TwoVariableRenaming.phi O (PowerSeries.C b)} := by
  have h1 := mem2 ((TwoVariableRenaming.phi O).symm : MvPowerSeries (Fin 2) O →+* PowerSeries (MvPowerSeries (Fin 1) O)) h
  simp only [RingHom.coe_coe, AlgEquiv.symm_apply_apply, map_mul] at h1
  rw [← TwoVariableRenaming.phi_X, AlgEquiv.symm_apply_apply] at h1
  have h2 := mem2 ((TwoVariableRenaming.phi O) : PowerSeries (MvPowerSeries (Fin 1) O) →+* MvPowerSeries (Fin 2) O)
    (IntegerRingPowerSeriesRegularity.psX a b _ h1)
  simpa using h2

theorem mem_sup_span_of_X_one_mul_mem_of_exists (u v : MvPowerSeries (Fin 2) O) (hu : ∃ a, TwoVariableRenaming.phi O (PowerSeries.C a) = u)
    (hv : ∃ b, TwoVariableRenaming.phi O (PowerSeries.C b) = v) (y : MvPowerSeries (Fin 2) O)
    (h : X 1 * y ∈ Ideal.span {u} ⊔ Ideal.span {v}) : y ∈ Ideal.span {u} ⊔ Ideal.span {v} := by
  obtain ⟨a, rfl⟩ := hu
  obtain ⟨b, rfl⟩ := hv
  exact mem_span_sup_span_of_X_one_mul_mem a b y h

theorem isC (c : O) : ∃ a, TwoVariableRenaming.phi O (PowerSeries.C a) = C c := ⟨C c, TwoVariableRenaming.phi_CC c⟩

theorem exists_phi_C_eq_X_sub_C (c : O) : ∃ a, TwoVariableRenaming.phi O (PowerSeries.C a) = X 0 - C c :=
  ⟨X 0 - C c, by rw [map_sub, map_sub, TwoVariableRenaming.twoVariableRenaming_C_X, TwoVariableRenaming.phi_CC]⟩

theorem exists_renaming_C_eq_X_zero : ∃ a, TwoVariableRenaming.phi O (PowerSeries.C a) = X 0 := ⟨X 0, TwoVariableRenaming.twoVariableRenaming_C_X⟩

theorem mem_span_C_of_X_zero_mul_mem (a : O) (y : MvPowerSeries (Fin 2) O) (h : X 0 * y ∈ Ideal.span {C a}) : y ∈ Ideal.span {C a} :=
  IntegerRingPowerSeriesRegularity.divC fun m => by
    rw [← IntegerRingPowerSeriesRegularity.coeffX 0 m y]
    exact IntegerRingPowerSeriesRegularity.dvd_coeff_of_mem_span_C h _

theorem xx_le_span_X_sup_span_X [IsLocalRing O] : LocalLiftingRing.A.xx (Fin 2) O ≤ Ideal.span {X 0} ⊔ Ideal.span {X 1} := by
  rw [LocalLiftingRing.A.xx, Ideal.map_le_iff_le_comap, MvPolynomial.idealOfVars, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  simp only [SetLike.mem_coe, Ideal.mem_comap]
  rw [LocalLiftingRing.A.alg_eq, MvPolynomial.coe_X]
  fin_cases i
  · exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
  · exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)

theorem mem_span_X_sup_span_X_iff_constantCoeff_eq_zero [IsLocalRing O] {f : MvPowerSeries (Fin 2) O} :
    f ∈ Ideal.span {X 0} ⊔ Ideal.span {X 1} ↔ constantCoeff f = 0 := by
  constructor
  · intro h
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 h
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.1 hu
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.1 hv
    simp
  · intro h
    have := LocalLiftingRing.A.sub_constantCoeff_mem_variableIdeal f
    rw [h, map_zero, sub_zero] at this
    exact xx_le_span_X_sup_span_X this
end
end TwoVariableRenaming
end Classicality
end
end
