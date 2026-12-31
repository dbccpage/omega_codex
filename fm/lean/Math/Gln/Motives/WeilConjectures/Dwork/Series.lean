import Mathlib

open Finset Module
open scoped Nat

noncomputable section
namespace Weil

abbrev Series (N σ : Type) := (σ → ℤ) → N

variable (K : Type) {N σ : Type} [Field K] [AddCommGroup N] [Module K N]

def mul : MvPolynomial σ K →ₐ[K] End K (Series N σ) :=
  AddMonoidAlgebra.lift K _ _
    { toFun m := .funLeft K N (· - Nat.cast ∘ m.toAdd)
      map_one' := by ext; simp
      map_mul' _ _ := by ext; simp [Pi.sub_def, sub_sub] }

@[simp] theorem mul_monomial (m : σ →₀ ℕ) (c : K) :
    mul K (.monomial m c) = c • LinearMap.funLeft K N (· - Nat.cast ∘ m) :=
  AddMonoidAlgebra.lift_single ..

@[simps!] def euler (v : σ) : End K (Series N σ) := ((· v) : Series K σ) • 1

variable {K} (ϖ : N ≃ₗ[K] N) (g : MvPolynomial σ K)

def nabla (v : σ) : End K (Series N σ) := euler K v - ϖ • mul K (.X v * g.pderiv v)

theorem nabla_apply (v b a) : nabla ϖ g v b a =
    (a v : K) • b a - ϖ (∑ m ∈ g.support, g.coeff m • m v • b (a - Nat.cast ∘ m)) := by
  nth_rw 1 [nabla, g.as_sum, map_sum, mul_sum]
  simp [↓MvPolynomial.X_mul_pderiv_monomial]

theorem commute_nabla (v w : σ) : Commute (nabla ϖ g v) (nabla ϖ g w) := by
  ext b a
  simp [nabla_apply, smul_sum, sub_smul, smul_sub, ← Nat.cast_smul_eq_nsmul K, smul_smul]
  rw [sum_comm]
  simp [sub_right_comm a, mul_comm, mul_left_comm, mul_assoc]
  abel

scoped instance instCoeTCUnitsLinearEquivId : CoeTC Kˣ (K ≃ₗ[K] K) := ⟨.smulOfUnit⟩

@[simp] theorem coe_smul (c : Kˣ) (b : Series K σ) : (c : K ≃ₗ[K] K) • b = c.1 • b := rfl

variable [Fintype σ] (a : σ → ℤ)

def size : ℕ × ℕ := (∑ v, (-a v).toNat, ∑ v, (a v).toNat)

theorem le_size (v : σ) : -a v ≤ (size a).1 ∧ a v ≤ (size a).2 := by
  classical
  grind [size, Fintype.sum_eq_add_sum_compl v]

theorem size_le {m n k : ℕ} {a c u : σ → ℤ} (eq : m • a - n • c = k • u) :
    n * (size c).1 ≤ m * (size a).1 + k * (size u).2 ∧
      m * (size a).2 ≤ n * (size c).2 + k * (size u).2 := by
  zify [size]
  simp [mul_sum, ← sum_add_distrib, mul_max_of_nonneg, funext_iff] at eq ⊢
  constructor <;> gcongr <;> grind

variable (K N) in
abbrev Spaces := ∀ ⦃ι : Type⦄, (ι → ℕ × ℕ) → Submodule K (ι → N)

structure Spaces.HasMoves (ν : Spaces K N) : Prop where
  along {ι κ : Type} {s : ι → ℕ × ℕ} {s' : κ → ℕ × ℕ} {b b'} (hb : b ∈ ν s) (ρ : κ → ι) (M : ℕ := 1)
    (le : ∀ j, b' j ≠ 0 → let i := ρ j; b' j = b i ∧ (s i).1 ≤ M * (1 + (s' j).1) ∧
      (s' j).2 ≤ M * (1 + (s' j).1 + (s i).2) := by simp <;> grind) : b' ∈ ν s'

class Spaces.ConvergesAt (ν : Spaces K N) [TopologicalSpace N] (u : ℕ × ℕ) (t : K) : Prop where
  tsum_mem {ι : Type} {s : ι → ℕ × ℕ} {b : ι × ℕ → N} (hb : b ∈ ν fun (j, n) ↦ s j + n • u) :
    let term j n := t ^ n • b (j, n)
    (∀ j, Summable (term j)) ∧ tsum ∘ term ∈ ν s

variable [CharZero K]

variable (K) in
def dividedPower (a : ℤ) : Kˣ :=
  .mk0 ((-1) ^ (-1 - a).toNat * (-1 - a).toNat ! / a.toNat !) (by simp [Nat.factorial_ne_zero])

@[simp] theorem dividedPower_one : dividedPower K 1 = 1 := by simp [dividedPower]

theorem mul_dividedPower {a : ℤ} (ne : a ≠ 0) :
    (a * dividedPower K a : K) = dividedPower K (a - 1) := by
  induction a with
  | zero => contradiction
  | succ | pred => simp [dividedPower, Nat.factorial, ← sub_sub, ← sub_add, field] <;> ring

structure Growth where
  space : Spaces K N
  move : space.HasMoves
  smul {ι : Type} {s : ι → ℕ × ℕ} {b} (n : ι → ℤ)
    (hb : b ∈ space fun i ↦ s i + (0, (n i).natAbs)) :
    (fun i ↦ (dividedPower K (n i) : K) • ϖ ^ n i • b i) ∈ space s

instance : CoeFun (Growth ϖ) fun _ ↦ Spaces K N := ⟨Growth.space⟩

variable {ϖ} {ν : Growth ϖ} {ι : Type} {s : ι → ℕ × ℕ} {b : ι → N} (n : ι → ℤ) (M : ℕ)

theorem dividedPower_smul_mem (le : ∀ i, |n i| ≤ M * (1 + (s i).1 + (s i).2) := by grind) :
    (fun i ↦ (dividedPower K (n i) : K) • ϖ ^ n i • b i) ∈ ν s ↔ b ∈ ν s := by
  refine ⟨fun hb ↦ ?_, fun hb ↦ ν.smul n (ν.move.along hb id (M + 1))⟩
  have sign (a : ℤ) : (dividedPower K (-1 - a) * dividedPower K a : K) ^ 2 = 1 := by
    simp [dividedPower, mul_pow, div_pow, ← pow_mul, Nat.factorial_ne_zero]
  let D (m : ι → ℤ) (b : ι → N) i := (dividedPower K (m i) : K) • ϖ ^ m i • b i
  have twice : (D 1 ∘ D (-1 - n) ∘ D n)^[2] b = b := by
    ext
    simp [D, zpow_sub, smul_smul, ← mul_assoc, mul_assoc (_ * _), ← sq, sign]
  rw [← twice]
  exact ν.smul 1 <| ν.smul _ <| ν.smul n <| ν.smul 1 <| ν.smul _ <|
    ν.move.along hb id (3 * M + 4) (by simp [D]; grind)

variable {b : Series N σ}

theorem shift_mem (s : σ → ℤ) : LinearMap.funLeft K N (· - s) b ∈ ν size ↔ b ∈ ν size :=
  have shift {b} (s) (hb : b ∈ ν size) : (b <| · - s) ∈ ν size :=
    ν.move.along hb (· - s) (1 + (size s).2) fun a ↦ by
      grind [size_le (by simp : 1 • a - 1 • (a - s) = 1 • s)]
  ⟨fun hb ↦ by simpa using shift (-s) hb, shift s⟩

theorem dotProduct_smul_mem (c : σ → ℤ) (hb : b ∈ ν size) :
    let w a : K := (c ⬝ᵥ a : ℤ)
    w • b ∈ ν size ∧ w⁻¹ • b ∈ ν size := by
  intro w
  let M := ∑ v, (c v).natAbs
  have le (a) : |c ⬝ᵥ a| ≤ M * (1 + (size a).1 + (size a).2) := by
    grw [dotProduct, abs_sum_le_sum_abs]
    simp [M, sum_mul]
    gcongr with v
    grind [le_size a v]
  have power {b} : _ ↔ b ∈ ν size := dividedPower_smul_mem _ M le
  have power' {b} : _ ↔ b ∈ ν size :=
    (dividedPower_smul_mem (c ⬝ᵥ · - 1) (M + 1)).trans (dividedPower_smul_mem (fun _ ↦ 1) 1)
  refine ⟨power.1 (ν.move.along (power'.2 hb) id 1 fun a ↦ ?_),
    power'.1 (ν.move.along (power.2 hb) id 1 fun a ↦ ?_)⟩
  all_goals
    by_cases h : c ⬝ᵥ a = 0 <;> simp [w, h, ← mul_dividedPower, smul_smul, zpow_sub, mul_comm]

theorem nabla_mem (v : σ) (hb : b ∈ ν size) : nabla ϖ g v b ∈ ν size := by
  classical
  have mul_mem f : mul K f b ∈ ν size := by
    induction f using MvPolynomial.induction_on' with
    | monomial m c =>
      rw [mul_monomial]
      exact (ν size).smul_mem c <| (shift_mem _).2 hb
    | add => simp_all [add_mem]
  apply sub_mem
  ·
    simpa using! (dotProduct_smul_mem (Pi.single v 1) hb).1
  ·
    simpa [-map_mul] using! (dividedPower_smul_mem (fun _ ↦ 1) 1).2 (mul_mem _)

end Weil
