import Mathlib.RingTheory.MvPowerSeries.Basic
import Gln.ForMathlib.Compatibility.ShortNames
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.AinfCompleteness
import Mathlib.Algebra.DualNumber
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.Algebra.Hom
section

noncomputable section
namespace PhiModuleTheory.UnitriangularExtension

variable {A : Type} [CommRing A] {ι : Type}

def UpMat (ϖ : A) (s : ℕ) {n : ℕ} (Z : Fin n → Fin n → MvPowerSeries ι A) :
    Matrix (Fin n) (Fin n) (MvPowerSeries ι A) := fun i j =>
  if i = j then 1 else if i < j then MvPowerSeries.C (ϖ ^ (s * ((j : ℕ) - i))) * Z i j else 0

def extendByLastColumn {n : ℕ} (Z : Fin n → Fin n → MvPowerSeries ι A) (c : Fin n → MvPowerSeries ι A) :
    Fin (n + 1) → Fin (n + 1) → MvPowerSeries ι A := fun i j =>
  Fin.snoc (α := fun _ => Fin (n + 1) → MvPowerSeries ι A)
    (fun j' => Fin.snoc (α := fun _ => MvPowerSeries ι A) (fun i' => Z i' j') 0)
    (Fin.snoc (α := fun _ => MvPowerSeries ι A) c 0) j i

def extB {n : ℕ} (b : Matrix (Fin n) (Fin n) (MvPowerSeries ι A)) (r : Fin (n + 1) → MvPowerSeries ι A) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) (MvPowerSeries ι A) := fun i j =>
  Fin.snoc (α := fun _ => Fin (n + 1) → MvPowerSeries ι A)
    (fun i' => Fin.snoc (α := fun _ => MvPowerSeries ι A) (fun j' => b i' j') 0) r i j

variable {n : ℕ}

theorem extZ_castSucc_castSucc (Z : Fin n → Fin n → MvPowerSeries ι A) (c : Fin n → MvPowerSeries ι A) (i j : Fin n) :
    extendByLastColumn Z c i.castSucc j.castSucc = Z i j := by simp [extendByLastColumn]

theorem extZ_castSucc_last (Z : Fin n → Fin n → MvPowerSeries ι A) (c : Fin n → MvPowerSeries ι A) (i : Fin n) :
    extendByLastColumn Z c i.castSucc (Fin.last n) = c i := by simp [extendByLastColumn]

theorem extB_castSucc_castSucc (b : Matrix (Fin n) (Fin n) (MvPowerSeries ι A)) (r : Fin (n + 1) → MvPowerSeries ι A)
    (i j : Fin n) : extB b r i.castSucc j.castSucc = b i j := by simp [extB]

theorem extB_castSucc_last (b : Matrix (Fin n) (Fin n) (MvPowerSeries ι A)) (r : Fin (n + 1) → MvPowerSeries ι A)
    (i : Fin n) : extB b r i.castSucc (Fin.last n) = 0 := by simp [extB]

theorem extB_last (b : Matrix (Fin n) (Fin n) (MvPowerSeries ι A)) (r : Fin (n + 1) → MvPowerSeries ι A)
    (j : Fin (n + 1)) : extB b r (Fin.last n) j = r j := by simp [extB]

theorem unitriangularMatrix_castSucc_castSucc (ϖ : A) (s : ℕ) (Z : Fin (n + 1) → Fin (n + 1) → MvPowerSeries ι A) (i k : Fin n) :
    UpMat ϖ s Z i.castSucc k.castSucc = UpMat ϖ s (fun i k => Z i.castSucc k.castSucc) i k := by
  simp only [UpMat, Fin.castSucc_inj, Fin.castSucc_lt_castSucc_iff, Fin.val_castSucc]

theorem upMat_castSucc_last (ϖ : A) (s : ℕ) (Z : Fin (n + 1) → Fin (n + 1) → MvPowerSeries ι A) (i : Fin n) :
    UpMat ϖ s Z i.castSucc (Fin.last n) =
      MvPowerSeries.C (ϖ ^ (s * (n - (i : ℕ)))) * Z i.castSucc (Fin.last n) := by
  rw [UpMat, if_neg (Fin.castSucc_lt_last i).ne, if_pos (Fin.castSucc_lt_last i)]
  simp [Fin.val_last]

theorem upMat_last_castSucc (ϖ : A) (s : ℕ) (Z : Fin (n + 1) → Fin (n + 1) → MvPowerSeries ι A) (k : Fin n) :
    UpMat ϖ s Z (Fin.last n) k.castSucc = 0 := by
  rw [UpMat, if_neg (Fin.castSucc_lt_last k).ne', if_neg (not_lt.mpr (Fin.castSucc_lt_last k).le)]

theorem upMat_last_last (ϖ : A) (s : ℕ) (Z : Fin (n + 1) → Fin (n + 1) → MvPowerSeries ι A) :
    UpMat ϖ s Z (Fin.last n) (Fin.last n) = 1 := by
  rw [UpMat, if_pos rfl]

theorem prodExt (ϖ : A) (s : ℕ) (X : Matrix (Fin (n + 1)) (Fin (n + 1)) (MvPowerSeries ι A))
    (Z : Fin n → Fin n → MvPowerSeries ι A) (b : Matrix (Fin n) (Fin n) (MvPowerSeries ι A))
    (F : Fin n → MvPowerSeries ι A) (dinv : MvPowerSeries ι A)
    (hF : ∀ i : Fin n, X i.castSucc (Fin.last n) = MvPowerSeries.C (ϖ ^ (s * (n - (i : ℕ)))) * F i)
    (hinv : X (Fin.last n) (Fin.last n) * dinv = 1)
    (hS : (fun i j : Fin n => X i.castSucc j.castSucc - X i.castSucc (Fin.last n) * dinv * X (Fin.last n) j.castSucc)
      = UpMat ϖ s Z * b) :
    X = UpMat ϖ s (extendByLastColumn Z fun i => F i * dinv) * extB b (fun j => X (Fin.last n) j) := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  induction i using Fin.lastCases with
  | last => simp [upMat_last_castSucc, upMat_last_last, extB_last]
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      simp only [extB_castSucc_last, mul_zero, Finset.sum_const_zero, zero_add, upMat_castSucc_last, extZ_castSucc_last, extB_last]
      rw [hF i]
      rw [show MvPowerSeries.C (ϖ ^ (s * (n - (i : ℕ)))) * (F i * dinv) * X (Fin.last n) (Fin.last n) =
        MvPowerSeries.C (ϖ ^ (s * (n - (i : ℕ)))) * F i * (X (Fin.last n) (Fin.last n) * dinv) by ring,
        hinv, mul_one]
    | cast j =>
      have h := congrFun (congrFun hS i) j
      rw [Matrix.mul_apply] at h
      simp only [unitriangularMatrix_castSucc_castSucc, extB_castSucc_castSucc, extZ_castSucc_castSucc, upMat_castSucc_last, extZ_castSucc_last, extB_last]
      rw [← h, hF i]; ring

end PhiModuleTheory.UnitriangularExtension
end
end
section

namespace PhiModuleTheory.D.WeightBoundProducts
open MvPolynomial

variable {σ R : Type*} [CommSemiring R] (w : σ → ℕ)

def MonomialWeightsLe (n : ℕ) (P : MvPolynomial σ R) : Prop := ∀ d ∈ P.support, Finsupp.weight w d ≤ n

variable {w}

theorem monomialWeightsLe_mono {n n' : ℕ} (h : n ≤ n') {P : MvPolynomial σ R} (hP : MonomialWeightsLe w n P) : MonomialWeightsLe w n' P :=
  fun d hd => (hP d hd).trans h

theorem monomialWeightsLe_zero (n : ℕ) : MonomialWeightsLe w n (0 : MvPolynomial σ R) := fun d hd => by simp at hd

theorem monomialWeightsLe_C (a : R) : MonomialWeightsLe w 0 (C a : MvPolynomial σ R) := fun d hd => by
  classical
  rw [mem_support_iff, coeff_C] at hd
  split_ifs at hd with h
  · rw [← h, map_zero]
  · exact absurd rfl hd

theorem monomialWeightsLe_X (i : σ) : MonomialWeightsLe w (w i) (X i : MvPolynomial σ R) := fun d hd => by
  classical
  rw [mem_support_iff, coeff_X'] at hd
  split_ifs at hd with h
  · rw [← h, Finsupp.weight_apply, Finsupp.sum_single_index (by simp), one_smul]
  · exact absurd rfl hd

theorem monomialWeightsLe_add {n : ℕ} {P Q : MvPolynomial σ R} (hP : MonomialWeightsLe w n P) (hQ : MonomialWeightsLe w n Q) : MonomialWeightsLe w n (P + Q) := fun d hd => by
  classical
  rcases Finset.mem_union.1 (support_add hd) with h | h
  · exact hP d h
  · exact hQ d h

theorem monomialWeightsLe_mul {n n' : ℕ} {P Q : MvPolynomial σ R} (hP : MonomialWeightsLe w n P) (hQ : MonomialWeightsLe w n' Q) : MonomialWeightsLe w (n + n') (P * Q) :=
  fun d hd => by
    classical
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul P Q hd)
    rw [map_add]
    exact Nat.add_le_add (hP a ha) (hQ b hb)

theorem monomialWeightsLe_pow {n : ℕ} {P : MvPolynomial σ R} (hP : MonomialWeightsLe w n P) (k : ℕ) : MonomialWeightsLe w (n * k) (P ^ k) := by
  induction k with
  | zero => simpa using (monomialWeightsLe_C (w := w) (1 : R))
  | succ k ih => rw [pow_succ, Nat.mul_succ]; exact monomialWeightsLe_mul ih hP

theorem monomialWeightsLe_sum {ι : Type*} (s : Finset ι) {n : ℕ} {P : ι → MvPolynomial σ R} (hP : ∀ i ∈ s, MonomialWeightsLe w n (P i)) :
    MonomialWeightsLe w n (∑ i ∈ s, P i) := fun d hd => by
  classical
  obtain ⟨i, hi, hd'⟩ := Finset.mem_biUnion.1 (support_sum hd)
  exact hP i hi d hd'

theorem monomialWeightsLe_prod_pow {ι : Type*} [DecidableEq ι] (s : Finset ι) (b : ι → ℕ) (l : ι → ℕ) {P : ι → MvPolynomial σ R}
    (hP : ∀ i, MonomialWeightsLe w (b i) (P i)) : MonomialWeightsLe w (∑ i ∈ s, b i * l i) (∏ i ∈ s, P i ^ l i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (monomialWeightsLe_C (w := w) (1 : R))
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact monomialWeightsLe_mul (monomialWeightsLe_pow (hP i) _) ih

theorem monomialWeightsLe_finsupp_prod {ι : Type*} [DecidableEq ι] (l : ι →₀ ℕ) (b : ι → ℕ) {P : ι → MvPolynomial σ R}
    (hP : ∀ i, MonomialWeightsLe w (b i) (P i)) : MonomialWeightsLe w (l.sum fun i k => b i * k) (l.prod fun i k => P i ^ k) :=
  monomialWeightsLe_prod_pow l.support b l hP

theorem WB_C_mul_X (a : R) (i : σ) : MonomialWeightsLe w (w i) (C a * X i : MvPolynomial σ R) := by
  simpa using monomialWeightsLe_mul (monomialWeightsLe_C (w := w) a) (monomialWeightsLe_X i)

end PhiModuleTheory.D.WeightBoundProducts
end
section

open Ideal
open scoped Classical

namespace PhiModuleTheory.Y
noncomputable section
open PadicHodge
variable {p : ℕ} [Fact p.Prime]

namespace XiPowerQuotient

variable (p) in
abbrev AinfModXiPow (κ : ℕ) : Type := Ainf p ⧸ span {xi p ^ κ}

theorem c0_xi_pow_ne_zero (κ : ℕ) : c0 (xi p ^ κ) ≠ 0 := by
  rw [map_pow]; exact pow_ne_zero _ c0_xi_ne

theorem ainfModXiPow_eq_zero_of_p_mul_eq_zero (κ : ℕ) (x : AinfModXiPow p κ) (h : (p : AinfModXiPow p κ) * x = 0) : x = 0 := by
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← map_natCast (Ideal.Quotient.mk (span {xi p ^ κ})), ← map_mul,
    Ideal.Quotient.eq_zero_iff_mem, mem_span_singleton] at h
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_span_singleton]
  exact A_reg _ _ (c0_xi_pow_ne_zero κ) h

theorem quo_dvd {κ n : ℕ} {b : Ainf p} (h : (p : AinfModXiPow p κ) ^ n ∣ Ideal.Quotient.mk _ b) :
    ∃ c d, b = p ^ n * c + xi p ^ κ * d := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← map_natCast (Ideal.Quotient.mk (span {xi p ^ κ})), ← map_pow, ← map_mul, eq_comm,
    Ideal.Quotient.eq, mem_span_singleton] at hx
  obtain ⟨d, hd⟩ := hx
  exact ⟨c, -d, by linear_combination -hd⟩

theorem quo_haus (κ : ℕ) (x : AinfModXiPow p κ) (h : ∀ n, (p : AinfModXiPow p κ) ^ n ∣ x) : x = 0 := by
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_span_singleton]
  refine A_closed _ _ (c0_xi_pow_ne_zero κ) fun k => ?_
  obtain ⟨c, d, e⟩ := quo_dvd (h k)
  rw [e, add_comm]
  exact Submodule.add_mem_sup (mem_span_singleton.2 (dvd_mul_right _ _))
    (mul_mem_right _ _ (pow_mem_pow p_mem_J k))

theorem quo_prec (κ : ℕ) (x : ℕ → AinfModXiPow p κ) (h : ∀ n, (p : AinfModXiPow p κ) ^ n ∣ x (n + 1) - x n) :
    ∃ L, ∀ n, (p : AinfModXiPow p κ) ^ n ∣ L - x n := by
  choose b hb using fun n => Ideal.Quotient.mk_surjective (x n)
  have H : ∀ n, ∃ u w, b (n + 1) - b n = p ^ n * u + xi p ^ κ * w := fun n =>
    quo_dvd (by rw [map_sub, hb, hb]; exact h n)
  choose u w huw using H
  let b' : ℕ → Ainf p := fun n => b n - xi p ^ κ * ∑ m ∈ Finset.range n, w m
  have := A_complete (p := p)
  have := complete_span (J0 p) (p_mem_J (p := p))
  obtain ⟨L, hL⟩ := prec_dvd (p : Ainf p) b' fun n =>
    ⟨u n, by simp only [b', Finset.sum_range_succ]; linear_combination huw n⟩
  refine ⟨Ideal.Quotient.mk _ L, fun n => ?_⟩
  obtain ⟨c, hc⟩ := hL n
  have e : Ideal.Quotient.mk (span {xi p ^ κ}) (xi p ^ κ * ∑ m ∈ Finset.range n, w m) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (mem_span_singleton.2 (dvd_mul_right _ _))
  refine ⟨Ideal.Quotient.mk _ c, ?_⟩
  rw [← hb, ← map_sub, show L - b n = (L - b' n) - xi p ^ κ * ∑ m ∈ Finset.range n, w m by
    simp only [b']; ring, map_sub, e, sub_zero, hc, map_mul, map_pow, map_natCast]

theorem quo_coef (κ : ℕ) : Coef p (AinfModXiPow p κ) := by
  refine ⟨ainfModXiPow_eq_zero_of_p_mul_eq_zero κ, complete_of _ (fun x hx => quo_haus κ x fun n => mem_span_singleton_pow_iff_pow_dvd.1 (hx n)) fun x hx => ?_⟩
  obtain ⟨L, hL⟩ := quo_prec κ x fun n => dvd_sub_comm.1 (mem_span_singleton_pow_iff_pow_dvd.1 (hx n (n + 1) n.le_succ))
  exact ⟨L, fun n => mem_span_singleton_pow_iff_pow_dvd.2 (dvd_sub_comm.1 (hL n))⟩

section
variable {A : Type} [CommRing A] [Algebra ℤ_[p] A]
theorem detect (hA : Coef p A) {I : Type} {e : I → A} {l : I → A →ₗ[ℤ_[p]] ℤ_[p]}
    (h1 : ∀ i j, l i (e j) = if j = i then 1 else 0)
    (h2 : ∀ k a, ∃ f : I →₀ ℤ_[p], (p : A) ^ k ∣ a - Finsupp.linearCombination ℤ_[p] e f)
    (a : A) (h : ∀ i, l i a = 0) : a = 0 := by
  have := hA.2
  have lL : ∀ i f, l i (Finsupp.linearCombination ℤ_[p] e f) = f i := fun i f => by
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g a b => simp [a, b]
    | single j z => simp [h1, Finsupp.single_apply]
  have lp : ∀ {k a} i, (p : A) ^ k ∣ a → (p : ℤ_[p]) ^ k ∣ l i a := by
    rintro k _ i ⟨c, rfl⟩
    exact ⟨l i c, by rw [← smul_eq_mul ((p : ℤ_[p]) ^ k), ← map_smul]; simp [Algebra.smul_def]⟩
  have Lp : ∀ {k} {f : I →₀ ℤ_[p]}, (∀ i, (p : ℤ_[p]) ^ k ∣ f i) →
      (p : A) ^ k ∣ Finsupp.linearCombination ℤ_[p] e f := fun h => by
    rw [Finsupp.linearCombination_apply]
    exact Finset.dvd_sum fun i _ => by
      simp only [Algebra.smul_def]; exact Dvd.dvd.mul_right (by simpa using map_dvd (algebraMap _ A) (h i)) _
  refine haus_dvd (p : A) fun k => ?_
  obtain ⟨f, hf⟩ := h2 k a
  have hfi : ∀ i, (p : ℤ_[p]) ^ k ∣ f i := fun i => by simpa [lL, h] using lp i hf
  simpa using dvd_add hf (Lp hfi)
end

theorem p_ne_zero_padicInt : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero

theorem lam_ex (κ : ℕ) : ∃ (J : Type) (lam : J → Ainf p →ₗ[ℤ_[p]] ℤ_[p]),
    (∀ j n b, b ∈ J0 p ^ n → (p : ℤ_[p]) ^ n ∣ lam j b) ∧ ∀ b, (∀ j, lam j b = 0) ↔ xi p ^ κ ∣ b := by
  obtain ⟨I, e, l, h1, h2⟩ := ex_coord (quo_coef (p := p) κ)
  let q : Ainf p →ₗ[ℤ_[p]] AinfModXiPow p κ := (Ideal.Quotient.mkₐ ℤ_[p] (span {xi p ^ κ})).toLinearMap
  have hq : ∀ z, q (xi p ^ κ * z) = 0 := fun z => by
    simp [q]
  refine ⟨I, fun i => (p : ℤ_[p]) ^ κ • (l i).comp q, fun i n b hb => ?_, fun b => ⟨fun h => ?_, ?_⟩⟩
  · simp only [LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul]
    rcases le_or_gt n κ with hn | hn
    · exact (pow_dvd_pow _ hn).mul_right _
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn.le
      rw [add_comm] at hb
      obtain ⟨y, z, rfl⟩ := J_pow_xi hb
      have e1 : (p : Ainf p) ^ k * y + xi p ^ κ * z = (p : ℤ_[p]) ^ k • y + xi p ^ κ * z := by
        rw [Algebra.smul_def]; simp
      rw [e1, map_add, map_smul, hq, add_zero, map_smul, smul_eq_mul, pow_add]
      exact mul_dvd_mul_left _ (dvd_mul_right _ _)
  · have : q b = 0 := detect (quo_coef κ) h1 h2 _ fun i => by
      have := h i
      simp only [LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul] at this
      exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ p_ne_zero_padicInt)
    simpa [q, Ideal.Quotient.eq_zero_iff_mem, mem_span_singleton] using this
  · rintro ⟨c, rfl⟩ i
    simp [hq]

end XiPowerQuotient
end
end PhiModuleTheory.Y
end
section

open Ideal
open scoped TensorProduct

namespace PhiModuleTheory.Y
noncomputable section
open PadicHodge
variable {p : ℕ} [Fact p.Prime]

namespace TensorFunctional
variable {X : Type} [CommRing X] [Algebra ℤ_[p] X]

variable (X) in
def tensorContraction (lam : Ainf p →ₗ[ℤ_[p]] ℤ_[p]) : X ⊗[ℤ_[p]] Ainf p →+ X :=
  (TensorProduct.lift ((LinearMap.lsmul ℤ_[p] X).comp lam).flip).toAddMonoidHom

theorem tensorContraction_tmul (lam : Ainf p →ₗ[ℤ_[p]] ℤ_[p]) (a : X) (b : Ainf p) :
    tensorContraction X lam (a ⊗ₜ b) = algebraMap ℤ_[p] X (lam b) * a := by
  simp [tensorContraction, Algebra.smul_def]

theorem tensorContraction_mem_span_pow (lam : Ainf p →ₗ[ℤ_[p]] ℤ_[p])
    (hl : ∀ n b, b ∈ J0 p ^ n → (p : ℤ_[p]) ^ n ∣ lam b) (n : ℕ) (x : X ⊗[ℤ_[p]] Ainf p)
    (hx : x ∈ TensorAinfIdeal p X ^ n) : tensorContraction X lam x ∈ span {(p : X)} ^ n := by
  rw [TensorAinfIdeal, ← Ideal.map_pow] at hx
  suffices ∀ y, tensorContraction X lam (x * y) ∈ span {(p : X)} ^ n by simpa using this 1
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, hb, rfl⟩ := hx
    intro y
    induction y with
    | zero => simp
    | add y z a c => rw [mul_add, map_add]; exact add_mem a c
    | tmul a c =>
      rw [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        tensorContraction_tmul, mem_span_singleton_pow_iff_pow_dvd]
      refine Dvd.dvd.mul_right ?_ _
      simpa using map_dvd (algebraMap ℤ_[p] X) (hl n _ (mul_mem_right _ _ hb))
  | zero => simp
  | add x y _ _ a b => intro z; rw [add_mul, map_add]; exact add_mem (a z) (b z)
  | smul c x _ a => intro z; rw [smul_eq_mul, mul_comm c, mul_assoc]; exact a _

variable (X) in
def IsLam (lam : Ainf p →ₗ[ℤ_[p]] ℤ_[p]) (G : AinfWithCoefficients p X →+ X) : Prop :=
  (∀ x, G (algebraMap _ _ x) = tensorContraction X lam x) ∧ ∀ n r, r ∈ CompletedAinfIdeal p X ^ n → (p : X) ^ n ∣ G r

theorem lam_ext (hX : Coef p X) (lam : Ainf p →ₗ[ℤ_[p]] ℤ_[p])
    (hl : ∀ n b, b ∈ J0 p ^ n → (p : ℤ_[p]) ^ n ∣ lam b) : ∃ G, IsLam X lam G := by
  have := hX.2
  obtain ⟨G, hG⟩ := isCpl_algebraMap_JA_JR.ext_add (span {(p : X)}) (tensorContraction X lam) (tensorContraction_mem_span_pow lam hl)
  refine ⟨G, fun x => sub_eq_zero.1 (haus_eq (span {(p : X)}) fun n => hG n _ x (by simp)),
    fun n r hr => mem_span_singleton_pow_iff_pow_dvd.1 ?_⟩
  simpa using hG n r 0 (by simpa using hr)

theorem uniq {Y : Type} [CommRing Y] (hY : IsHausdorff (span {(p : Y)}) Y) (F G : AinfWithCoefficients p X →+ Y)
    (hF : ∀ n r, r ∈ CompletedAinfIdeal p X ^ n → (p : Y) ^ n ∣ F r) (hG : ∀ n r, r ∈ CompletedAinfIdeal p X ^ n → (p : Y) ^ n ∣ G r)
    (h : ∀ (a : X) (b : Ainf p), F (algebraMap _ _ (a ⊗ₜ[ℤ_[p]] b)) = G (algebraMap _ _ (a ⊗ₜ[ℤ_[p]] b))) : F = G := by
  have h' : ∀ x : X ⊗[ℤ_[p]] Ainf p, F (algebraMap _ (AinfWithCoefficients p X) x) = G (algebraMap _ _ x) := fun x => by
    induction x with
    | zero => simp
    | add x y a b => simp only [map_add, a, b]
    | tmul a b => exact h a b
  ext r
  refine sub_eq_zero.1 (haus_dvd (p : Y) fun n => ?_)
  obtain ⟨x, hx⟩ := isCpl_algebraMap_JA_JR.dense r n
  have := dvd_sub (hF n _ hx) (hG n _ hx)
  rw [map_sub, map_sub, h'] at this
  convert this using 1; ring

theorem lam_lin (hX : Coef p X) {lam : Ainf p →ₗ[ℤ_[p]] ℤ_[p]} {G : AinfWithCoefficients p X →+ X} (hG : IsLam X lam G)
    (v : X) (s : AinfWithCoefficients p X) : G (aR p X v * s) = v * G s := by
  have := hX.2
  refine DFunLike.congr_fun (uniq (X := X) inferInstance (G.comp (AddMonoidHom.mulLeft (aR p X v)))
    ((AddMonoidHom.mulLeft v).comp G) ?_ ?_ ?_) s
  · intro n r hr; exact hG.2 n _ (mul_mem_left _ _ hr)
  · intro n r hr; exact dvd_mul_of_dvd_right (hG.2 n r hr) _
  · intro a b
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft]
    rw [alg_tmul, ← mul_assoc, ← map_mul, ← alg_tmul, ← alg_tmul, hG.1, hG.1, tensorContraction_tmul, tensorContraction_tmul]; ring

theorem lam_val {lam : Ainf p →ₗ[ℤ_[p]] ℤ_[p]} {G : AinfWithCoefficients p X →+ X} (hG : IsLam X lam G) (e : X)
    (b : Ainf p) : G (aR p X e * iR p X b) = algebraMap _ X (lam b) * e := by
  rw [← alg_tmul, hG.1, tensorContraction_tmul]

section
variable {A C : Type} [CommRing A] [Algebra ℤ_[p] A] [CommRing C] [Algebra ℤ_[p] C]
theorem lam_nat (hC : Coef p C) {lam : Ainf p →ₗ[ℤ_[p]] ℤ_[p]} {GA : AinfWithCoefficients p A →+ A} {GC : AinfWithCoefficients p C →+ C}
    (hA' : IsLam A lam GA) (hC' : IsLam C lam GC) (y : A →ₐ[ℤ_[p]] C) (r : AinfWithCoefficients p A) :
    GC ((mx y).R r) = y (GA r) := by
  have := hC.2
  refine DFunLike.congr_fun (uniq (X := A) inferInstance (GC.comp (mx y).R.toAddMonoidHom)
    ((y : A →+* C).toAddMonoidHom.comp GA) ?_ ?_ ?_) r
  · intro n r hr; exact hC'.2 n _ (Mor.R_mem _ hr)
  · intro n r hr; simpa using map_dvd y (hA'.2 n r hr)
  · intro a b
    simp only [AddMonoidHom.comp_apply, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe,
      Mor.R_tmul, hA'.1, hC'.1, tensorContraction_tmul]
    show _ = y (_ * a)
    rw [map_mul, AlgHom.commutes]; rfl
end

end TensorFunctional
end
end PhiModuleTheory.Y
end
section

namespace PhiModuleTheory.T.DualNumberMap
noncomputable section

theorem ex_map {B D O T I : Type} [CommRing B] [CommRing D] [CommRing O] [CommRing T] [Fintype I]
    (j : B →+* D) (a : O →+* D) (e : I → O) (k : B →+* T) (s : O →+* T)
    (h1 : ∀ x, ∃ z : I → B, a x = ∑ i, j (z i) * a (e i) ∧ s x = ∑ i, k (z i) * s (e i))
    (h2 : Function.Bijective fun b : I → B => ∑ i, j (b i) * a (e i)) :
    ∃ π : D →+* T, (∀ x, π (a x) = s x) ∧ ∀ b, π (j b) = k b := by
  classical
  let _ : Algebra B D := j.toAlgebra
  let _ : Algebra B T := k.toAlgebra
  let L₀ : (I → B) →ₗ[B] D := Fintype.linearCombination B fun i => a (e i)
  let L : (I → B) ≃ₗ[B] D := LinearEquiv.ofBijective L₀ h2
  let β := Module.Basis.ofEquivFun L.symm
  have hβ : ∀ i, β i = a (e i) := fun i => by
    rw [Module.Basis.coe_ofEquivFun]
    change L₀ (Pi.single i 1) = _
    simp [L₀]
  let π : D →ₗ[B] T := β.constr ℕ fun i => s (e i)
  have h3 : ∀ (z : I → B), π (∑ i, j (z i) * a (e i)) = ∑ i, k (z i) * s (e i) := fun z => by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => (map_smul π _ _).trans (by simp [π, ← hβ]; exact Algebra.smul_def _ _)
  have h4 : ∀ x, π (a x) = s x := fun x => by
    obtain ⟨z, e1, e2⟩ := h1 x
    rw [e1, e2, h3]
  let π' : D →ₐ[B] T := AlgHom.ofLinearMap π
    (by simpa using h4 1) ((LinearMap.map_mul_iff _).2 (β.ext fun i => β.ext fun j => by
      simpa [hβ, h4] using h4 (e i * e j)))
  exact ⟨π'.toRingHom, h4, π'.commutes⟩

section
variable {R S : Type} [CommRing R] [CommRing S]
def dmap (f : R →+* S) : DualNumber R →+* DualNumber S where
  toFun c := TrivSqZeroExt.inl (f c.fst) + TrivSqZeroExt.inr (f c.snd)
  map_one' := by ext <;> simp
  map_mul' x y := by ext <;> simp [mul_comm]
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

theorem dualNumberMap_fst₂ (f : R →+* S) (c : DualNumber R) : (dmap f c).fst = f c.fst := by simp [dmap]
theorem dualNumberMap_snd₂ (f : R →+* S) (c : DualNumber R) : (dmap f c).snd = f c.snd := by simp [dmap]
theorem dmap_map_inl (f : R →+* S) (a : R) : dmap f (TrivSqZeroExt.inl a) = TrivSqZeroExt.inl (f a) := by
  ext <;> simp [dmap]
end

end
end PhiModuleTheory.T.DualNumberMap
end
