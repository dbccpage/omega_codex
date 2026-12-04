import WitnessedDifference.PathSum
import FiniteToContinuum.CharacterOrthogonality

/-! Reindexing, local changes of basis, and quadratic kernels for DER-344. -/
set_option autoImplicit false

namespace WitnessedDifference.PathSumExtensions

open PathAction PathSum

universe u v w

variable {V : Type u} {W : Type v} {A : Type w} (C : AmpCarrier A)

private theorem sum_perm {X : Type u} {xs ys : List X} (h : xs.Perm ys) (f : X → A) :
    sum C xs f = sum C ys f := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [sum, ih]
  | swap x y tail => simp only [sum, ← C.add_assoc, C.add_comm (f x) (f y)]
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

/-- Reorder a list of middle configurations, preserving its multiplicities. -/
theorem amp_perm (K : V → V → A) {xs ys : List V} (h : xs.Perm ys)
    (n : Nat) (a b : V) : amp C K xs n a b = amp C K ys n a b := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [amp]
    rw [sum_congr C xs _ _ (fun x => congrArg (C.mul (K a x)) (ih x))]
    exact sum_perm C h _

/-- Transport the list and kernel together. Injectivity is unnecessary when
the target list retains occurrences and the target kernel agrees on the image. -/
theorem amp_relabel (r : V → W) (K : V → V → A) (L : W → W → A)
    (h : ∀ a b, L (r a) (r b) = K a b) (cfg : List V)
    (n : Nat) (a b : V) : amp C L (cfg.map r) n (r a) (r b) = amp C K cfg n a b := by
  induction n generalizing a with
  | zero => exact h a b
  | succ n ih =>
    simp only [amp, sum_map]
    exact sum_congr C cfg _ _ (fun x => by rw [h, ih])

/-- Gauge changes at interior vertices cancel in order, including in a
noncommutative carrier. The supplied functions satisfy gi(x) * g(x) = 1. -/
theorem amp_gauge_covariant (K : V → V → A) (g gi : V → A)
    (inverse : ∀ x, C.mul (gi x) (g x) = C.one)
    (cfg : List V) (n : Nat) (a b : V) :
    amp C (fun x y => C.mul (g x) (C.mul (K x y) (gi y))) cfg n a b =
      C.mul (g a) (C.mul (amp C K cfg n a b) (gi b)) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [amp]
    rw [sum_mul, mul_sum]
    apply sum_congr
    intro x
    rw [ih, C.mul_assoc, C.mul_assoc, ← C.mul_assoc (gi x) (g x), inverse, C.one_mul]
    simp only [C.mul_assoc]

private theorem sum_filter_zero {X : Type u} (xs : List X) (keep : X → Bool)
    (f : X → A) (h : ∀ x, keep x = false → f x = C.zero) :
    sum C (xs.filter keep) f = sum C xs f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hx : keep x <;> simp only [List.filter_cons, hx, Bool.false_eq_true, ↓reduceIte, sum]
    · rw [ih, h x hx, C.zero_add]
    · rw [ih]

/-- A configuration with zero incoming weights can be removed from the
middle list, even if it occurs repeatedly or is used as a path endpoint. -/
theorem amp_prune_zero_incoming (K : V → V → A) (cfg : List V) (keep : V → Bool)
    (h : ∀ a x, keep x = false → K a x = C.zero) (n : Nat) (a b : V) :
    amp C K (cfg.filter keep) n a b = amp C K cfg n a b := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [amp]
    rw [sum_congr C _ _ _ (fun x => congrArg (C.mul (K a x)) (ih x))]
    exact sum_filter_zero C cfg keep _ (fun x hx => by rw [h a x hx, C.zero_mul])

/-- Integer two-step action, viewed modulo a declared period. -/
def twoStep (a x b : Int) : Int := (x - a) * (x - a) + (b - x) * (b - x)

/-- The discrete first variation is zero when twice the middle coordinate
equals the endpoint sum modulo the period. -/
def IsMidpoint (period a b m : Int) : Prop := period ∣ (2 * m - a - b)

def oddMidpoint (k : Nat) (a b : Int) : Int := (↑k + 1) * (a + b)

theorem odd_midpoint_exists_unique_mod (k : Nat) (a b : Int) :
    let N : Int := 2 * ↑k + 1
    IsMidpoint N a b (oddMidpoint k a b) ∧
      ∀ x, IsMidpoint N a b x ↔ x % N = oddMidpoint k a b % N := by
  dsimp only
  let N : Int := 2 * ↑k + 1
  let m := oddMidpoint k a b
  have hm : 2 * m - a - b = N * (a + b) := by
    have e : 2 * m = N * (a + b) + (a + b) := by
      simp only [m, N, oddMidpoint, Int.add_mul, Int.mul_assoc, Int.one_mul]
      omega
    omega
  change IsMidpoint N a b m ∧ ∀ x, IsMidpoint N a b x ↔ x % N = m % N
  refine ⟨⟨a + b, hm⟩, ?_⟩
  intro x
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero]
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨(↑k + 1) * (j - (a + b)) - (x - m), ?_⟩
    change 2 * x - a - b = N * j at hj
    have hh : 2 * (x - m) = N * (j - (a + b)) := by
      rw [Int.mul_sub N j (a + b), ← hj, ← hm]
      omega
    calc
      x - m = (↑k + 1) * (2 * (x - m)) - N * (x - m) := by
        simp only [N, Int.add_mul, Int.one_mul, ← Int.mul_assoc, Int.mul_comm (↑k : Int) 2]
        omega
      _ = _ := by rw [hh, ← Int.mul_assoc, Int.mul_comm (↑k + 1) N, Int.mul_assoc, ← Int.mul_sub]
  · rintro ⟨j, hj⟩
    refine ⟨2 * j + (a + b), ?_⟩
    calc
      2 * x - a - b = 2 * (x - m) + (2 * m - a - b) := by omega
      _ = _ := by rw [hj, hm, Int.mul_left_comm 2, ← Int.mul_add]

private theorem completed_square {N a x b m : Int} (hm : IsMidpoint N a b m) :
    twoStep a x b % N = (twoStep a m b + 2 * (x - m) * (x - m)) % N := by
  obtain ⟨j, hj⟩ := hm
  have h : twoStep a x b =
      twoStep a m b + 2 * (x - m) * (x - m) + N * (2 * (x - m) * j) := by
    calc
      twoStep a x b =
          twoStep a m b + 2 * (x - m) * (x - m) + 2 * (x - m) * (2 * m - a - b) := by
        have expand (p q : Int) :
            (p-q)*(p-q) = p*p - 2*(p*q) + q*q := by
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm q p]
          omega
        have mix : (x-m)*(2*m-a-b) =
            2*(x*m) - 2*(m*m) - x*a + m*a - x*b + m*b := by
          simp only [Int.sub_mul, Int.mul_sub, Int.mul_left_comm x 2, Int.mul_left_comm m 2]
          omega
        unfold twoStep
        rw [Int.mul_assoc 2 (x-m) (x-m), Int.mul_assoc 2 (x-m) (2*m-a-b), mix]
        simp only [expand]
        rw [Int.mul_comm b x, Int.mul_comm b m]
        omega
      _ = _ := by rw [hj, Int.mul_left_comm (2 * (x - m)) N]
  rw [h, Int.add_mul_emod_self_left]

def phase (z : A) (N : Nat) (s : Int) : A :=
  C.toPhaseCarrier.pow z ((s % (↑N : Int)).toNat)

private theorem phase_add (z : A) {N : Nat} (positive : 0 < N)
    (turn : C.toPhaseCarrier.pow z N = C.one) (s t : Int) :
    phase C z N (s + t) = C.mul (phase C z N s) (phase C z N t) := by
  have nonzero : (↑N : Int) ≠ 0 := by omega
  have hs := Int.emod_nonneg s nonzero
  have ht := Int.emod_nonneg t nonzero
  unfold phase
  rw [Int.add_emod, Int.toNat_emod (Int.add_nonneg hs ht) (Int.natCast_nonneg N), Int.toNat_add hs ht]
  rw [Int.toNat_natCast, ← PhaseCarrier.pow_mod _ z N turn, PhaseCarrier.pow_add]

def residueSum (N : Nat) (f : Int → A) : A :=
  sum C (List.range N) (fun x => f ↑x)

private theorem residueSum_shift_one (f : Int → A) (N : Nat) (h : f ↑N = f 0) :
    residueSum C N (fun x => f (x + 1)) = residueSum C N f := by
  cases N with
  | zero => rfl
  | succ n =>
    unfold residueSum
    calc
      _ = C.add (sum C (List.range n) (fun x => f (↑x + 1))) (f 0) := by
        rw [List.range_succ, sum_append]
        simp only [sum]
        change C.add _ (C.add (f (↑(n+1 : Nat))) C.zero) = _
        rw [h, C.add_comm (f 0), C.zero_add]
      _ = _ := by
        rw [C.add_comm, List.range_succ_eq_map]
        simp only [sum, sum_map, Int.natCast_zero, Int.natCast_succ]

private theorem residueSum_shift (N : Nat) (f : Int → A)
    (periodic : ∀ y, f (y + ↑N) = f y) (shift : Nat) :
    residueSum C N (fun x => f (x + ↑shift)) = residueSum C N f := by
  induction shift with
  | zero => simp only [Int.natCast_zero, Int.add_zero]
  | succ s ih =>
    have h := residueSum_shift_one C (fun y => f (y + ↑s)) N (by
      rw [Int.add_comm (↑N : Int), periodic, Int.zero_add])
    simpa only [Int.natCast_succ, Int.add_assoc, Int.add_comm 1 (↑s : Int)] using h.trans ih

private theorem gauss_periodic (z : A) (N : Nat) (y : Int) :
    phase C z N (2 * (y + ↑N) * (y + ↑N)) = phase C z N (2 * y * y) := by
  have e : 2 * (y + ↑N) * (y + ↑N) = 2 * y * y + (↑N : Int) * (4*y + 2*↑N) := by
    have h : (y + ↑N) * (y + ↑N) = y*y + 2*(↑N*y) + ↑N*↑N := by
      simp only [Int.add_mul, Int.mul_add, Int.mul_comm y (↑N : Int)]
      omega
    rw [Int.mul_assoc, h]
    rw [Int.mul_add (↑N : Int), ← Int.mul_assoc (↑N : Int) 4,
      Int.mul_comm (↑N : Int) 4, Int.mul_assoc 4, ← Int.mul_assoc (↑N : Int) 2,
      Int.mul_comm (↑N : Int) 2, Int.mul_assoc 2]
    simp only [Int.mul_assoc]
    omega
  simp only [phase, e, Int.add_mul_emod_self_left]

def residueKernel (z : A) (N : Nat) (a b : Int) : A :=
  phase C z N ((b - a) * (b - a))

/-- For odd period and the full residue list, the two-step amplitude factors
into the phase at the stationary midpoint and a single endpoint-free sum.
Only a full turn is needed. This theorem does not evaluate the prefactor. -/
theorem odd_quadratic_path_sum (z : A) (k : Nat)
    (turn : C.toPhaseCarrier.pow z (2 * k + 1) = C.one) (a b : Int) :
    let N := 2 * k + 1
    let m : Nat := (oddMidpoint k a b % (↑N : Int)).toNat
    amp C (residueKernel C z N) ((List.range N).map Int.ofNat) 1 a b =
      C.mul (phase C z N (twoStep a ↑m b)) (residueSum C N (fun y => phase C z N (2*y*y))) := by
  dsimp only
  let N := 2*k+1
  let m := (oddMidpoint k a b % (↑N : Int)).toNat
  have hn : 0 < N := by dsimp [N]; omega
  have hm : IsMidpoint (↑N : Int) a b ↑m := by
    have hcast : (↑N : Int) = 2 * ↑k + 1 := by simp [N]
    have hval : (↑m : Int) = oddMidpoint k a b % (↑N : Int) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
    have hx : (↑m : Int) % ↑N = oddMidpoint k a b % (↑N : Int) := by
      rw [hval, Int.emod_emod]
    rw [hcast] at hx ⊢
    exact ((odd_midpoint_exists_unique_mod k a b).2 ↑m).mpr hx
  change amp C (residueKernel C z N) ((List.range N).map Int.ofNat) 1 a b =
    C.mul (phase C z N (twoStep a ↑m b)) (residueSum C N (fun y => phase C z N (2*y*y)))
  simp only [amp, sum_map, residueKernel]
  have hterm (x : Nat) :
      C.mul (phase C z N ((↑x - a) * (↑x - a))) (phase C z N ((b - ↑x) * (b - ↑x))) =
        C.mul (phase C z N (twoStep a ↑m b)) (phase C z N (2 * (↑x - ↑m) * (↑x - ↑m))) := by
    rw [← phase_add C z hn turn, ← phase_add C z hn turn]
    exact congrArg (fun t : Int => C.toPhaseCarrier.pow z t.toNat) (completed_square hm)
  change sum C (List.range N) (fun x => C.mul (phase C z N ((↑x - a) * (↑x - a)))
      (phase C z N ((b - ↑x) * (b - ↑x)))) = _
  rw [sum_congr C _ _ _ hterm, ← mul_sum]
  congr 1
  have hs := residueSum_shift C N (fun y => phase C z N (2 * (y - ↑m) * (y - ↑m)))
    (fun y => by
      rw [show y + (↑N : Int) - ↑m = (y - ↑m) + ↑N by omega]
      exact gauss_periodic C z N (y - ↑m)) m
  change residueSum C N (fun y => phase C z N (2 * (y - ↑m) * (y - ↑m))) = _
  simpa only [Int.add_sub_cancel] using hs.symm

open FiniteToContinuum.CharacterOrthogonality (gmul)

private def gadd (x y : Int × Int) : Int × Int := (x.1 + y.1, x.2 + y.2)

def gaussianAmps : AmpCarrier (Int × Int) where
  one := (1, 0)
  mul := gmul
  mul_assoc := by
    rintro ⟨a,b⟩ ⟨c,d⟩ ⟨e,f⟩
    apply Prod.ext <;>
      simp [gmul, Int.mul_sub, Int.mul_add, Int.mul_left_comm, Int.mul_comm] <;> omega
  one_mul := by rintro ⟨a,b⟩; apply Prod.ext <;> simp [gmul]
  mul_one := by rintro ⟨a,b⟩; apply Prod.ext <;> simp [gmul]
  zero := (0, 0)
  add := gadd
  add_assoc := by rintro ⟨a,b⟩ ⟨c,d⟩ ⟨e,f⟩; apply Prod.ext <;> simp [gadd, Int.add_assoc]
  add_comm := by rintro ⟨a,b⟩ ⟨c,d⟩; apply Prod.ext <;> simp [gadd, Int.add_comm]
  zero_add := by rintro ⟨a,b⟩; apply Prod.ext <;> simp [gadd]
  mul_add := by
    rintro ⟨a,b⟩ ⟨c,d⟩ ⟨e,f⟩
    apply Prod.ext <;> simp [gmul, gadd, Int.mul_add] <;> omega
  add_mul := by
    rintro ⟨a,b⟩ ⟨c,d⟩ ⟨e,f⟩
    apply Prod.ext <;> simp [gmul, gadd, Int.add_mul] <;> omega
  mul_zero := by rintro ⟨a,b⟩; apply Prod.ext <;> simp [gmul]
  zero_mul := by rintro ⟨a,b⟩; apply Prod.ext <;> simp [gmul]

def fourthKernel := residueKernel gaussianAmps (0, 1) 4

def fourthAmplitude (a b : Int) : Int × Int :=
  amp gaussianAmps fourthKernel [0, 1, 2, 3] 1 a b

/-- A missing midpoint and two incompatible magnitudes obstruct the odd-period
formula at period four. Squared norms are exact integer computations. -/
theorem fourth_period_obstruction :
    (¬ ∃ m : Int, IsMidpoint 4 0 1 m) ∧
    fourthAmplitude 0 0 = (0, 0) ∧
    fourthAmplitude 0 1 = (0, 4) ∧
    ¬ ∃ c : Int × Int, ∀ a b : Int, fourthAmplitude a b = gmul c (fourthKernel a b) := by
  refine ⟨?_, by decide, by decide, ?_⟩
  · rintro ⟨m, j, hj⟩
    change 2*m - 0 - 1 = 4*j at hj
    omega
  · rintro ⟨⟨re, im⟩, h⟩
    have h₀ := h 0 0
    have h₁ := h 0 1
    change (0, 0) = (re * 1 - im * 0, re * 0 + im * 1) at h₀
    change (0, 4) = (re * 0 - im * 1, re * 1 + im * 0) at h₁
    have hre := congrArg Prod.fst h₀
    have him := congrArg Prod.snd h₁
    simp at hre him
    omega

end WitnessedDifference.PathSumExtensions
