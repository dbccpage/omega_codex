set_option linter.unusedSimpArgs false
/-!
# The quadratic step cost keeps mass, at every odd prime

Core-only Lean 4.33 (imports only `Init`), standalone: it restates the small `Scalars`,
`sumTo`, `pow` toolkit of `lean4/FiniteToContinuum/CharacterOrthogonality.lean` and
`DyadicCharacterStabilization.lean` (DER-176); the root of exact order `N` is `ExactOrder` here (the DER-176 Lean name for exact order differs).

Terms (what must hold for the result to count):
* `S` is a commutative ring with one (the `Scalars` fields) and `NoZeroDivisors S`;
* `z` has exact order `p`: `z^p = 1` and `z^j ≠ 1` for `0 < j < p`;
* `p` is an odd prime, given only as Euclid's property over `Int`
  (`p ∣ u*v → p ∣ u ∨ p ∣ v`) and `¬ p ∣ 2`;
* the phase of an integer exponent `k` is `zp k = z^(k mod p)`.

Results:
* `row_orth`: for `c(d) = α d² + β d + γ` with `¬ p ∣ α` and `y ≢ y' (mod p)`,
  `Σ_{x<p} z^(c(x−y) − c(x−y')) = 0`.
* `row_diag`: on the diagonal the same sum is `p` ones.
  Read with `conj z = z⁻¹`, these two say `K K† = p·I` for `K(y,x) = z^(c(x−y))`;
  that reading (the conjugate pairing) is a further term, not proved here.
* `plane_wave`: if `p ∣ 4aw − 1` then
  `Σ_{x<p} z^(a(x−y)² + kx) = G(a) · z^(ky − wk²)` with `G(a) = Σ_{x<p} z^(a x²)`;
  this needs only `z^p = 1` and `0 < p`.
-/

namespace MassKeeping

structure Scalars (R : Type) where
  zero : R
  one : R
  add : R → R → R
  mul : R → R → R
  neg : R → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  add_zero : ∀ a, add a zero = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  mul_one : ∀ a, mul a one = a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

variable {R : Type} (S : Scalars R)

def NoZeroDivisors : Prop := ∀ a b, S.mul a b = S.zero → a = S.zero ∨ b = S.zero

def sumTo (f : Nat → R) : Nat → R
  | 0 => S.zero
  | n + 1 => S.add (sumTo f n) (f n)

theorem zero_add (a : R) : S.add S.zero a = a := by rw [S.add_comm, S.add_zero]

theorem add_right_cancel {a b c : R} (h : S.add a c = S.add b c) : a = b := by
  have h' := congrArg (fun z => S.add z (S.neg c)) h
  simp only [S.add_assoc, S.add_neg, S.add_zero] at h'
  exact h'

theorem mul_zero (a : R) : S.mul a S.zero = S.zero := by
  have h : S.add (S.mul a S.zero) (S.mul a S.zero) = S.add S.zero (S.mul a S.zero) := by
    rw [← S.mul_add, S.add_zero, zero_add]
  exact add_right_cancel S h

theorem neg_unique {x a : R} (h : S.add x a = S.zero) : x = S.neg a := by
  have h' : S.add x a = S.add (S.neg a) a := by
    rw [h, S.add_comm, S.add_neg]
  exact add_right_cancel S h'

theorem mul_neg_one (a : R) : S.mul a (S.neg S.one) = S.neg a := by
  apply neg_unique S
  have h : S.add (S.mul a (S.neg S.one)) (S.mul a S.one) = S.zero := by
    rw [← S.mul_add, S.add_comm, S.add_neg, mul_zero]
  rw [S.mul_one] at h
  exact h

theorem shift_sum (f : Nat → R) (N : Nat) :
    S.add (sumTo S (fun x => f (x + 1)) N) (f 0) = S.add (sumTo S f N) (f N) := by
  induction N with
  | zero => rfl
  | succ n ih =>
    simp only [sumTo]
    rw [S.add_assoc, S.add_comm (f (n + 1)) (f 0), ← S.add_assoc, ih, S.add_assoc,
      S.add_comm (f n), ← S.add_assoc]

theorem periodic_shift (f : Nat → R) (N : Nat) (hp : f N = f 0) :
    sumTo S (fun x => f (x + 1)) N = sumTo S f N := by
  have h := shift_sum S f N
  rw [hp] at h
  exact add_right_cancel S h

theorem mul_sum (c : R) (f : Nat → R) (N : Nat) :
    S.mul c (sumTo S f N) = sumTo S (fun x => S.mul c (f x)) N := by
  induction N with
  | zero => simp only [sumTo]; exact mul_zero S c
  | succ n ih => simp only [sumTo]; rw [S.mul_add, ih]

def pow (z : R) : Nat → R
  | 0 => S.one
  | n + 1 => S.mul (pow z n) z

theorem pow_add (z : R) (m n : Nat) : pow S z (m + n) = S.mul (pow S z m) (pow S z n) := by
  induction n with
  | zero => simp only [Nat.add_zero, pow, S.mul_one]
  | succ n ih => rw [← Nat.add_assoc]; simp only [pow]; rw [ih, S.mul_assoc]

theorem one_pow (n : Nat) : pow S S.one n = S.one := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pow, ih, S.mul_one]

theorem pow_mul (z : R) (m n : Nat) : pow S z (m * n) = pow S (pow S z m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ, pow_add, ih]; rfl

/-- `z` is a root of one of exact order `N`. -/
structure ExactOrder (N : Nat) (z : R) : Prop where
  pos : 0 < N
  period : pow S z N = S.one
  exact : ∀ j, 0 < j → j < N → pow S z j ≠ S.one

theorem pow_mod {N : Nat} {z : R} (hper : pow S z N = S.one) (m : Nat) :
    pow S z m = pow S z (m % N) := by
  conv => lhs; rw [← Nat.mod_add_div m N]
  rw [pow_add, pow_mul, hper, one_pow, S.mul_one]

/-- Phase of an integer exponent: `z^(k mod p)`. -/
def zp (p : Nat) (z : R) (k : Int) : R := pow S z (k % (p : Int)).toNat

variable {p : Nat} {z : R}

theorem zp_congr {a b : Int} (h : (p : Int) ∣ (a - b)) : zp S p z a = zp S p z b := by
  unfold zp
  have : a % (p : Int) = b % (p : Int) :=
    (Int.emod_eq_emod_iff_emod_sub_eq_zero).mpr (Int.emod_eq_zero_of_dvd h)
  rw [this]

theorem zp_zero : zp S p z 0 = S.one := by
  unfold zp; simp [Int.zero_emod]; rfl

theorem zp_nat (hper : pow S z p = S.one) (m : Nat) : zp S p z (m : Int) = pow S z m := by
  unfold zp
  rw [← Int.natCast_emod, Int.toNat_natCast, ← pow_mod S hper]

theorem toNat_emod (hp : 0 < p) (a : Int) : (((a % (p : Int)).toNat : Nat) : Int) = a % (p : Int) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

theorem zp_add (hp : 0 < p) (hper : pow S z p = S.one) (a b : Int) :
    zp S p z (a + b) = S.mul (zp S p z a) (zp S p z b) := by
  have hA := toNat_emod (p := p) hp a
  have hB := toNat_emod (p := p) hp b
  have ea := Int.emod_add_mul_ediv a (p : Int)
  have eb := Int.emod_add_mul_ediv b (p : Int)
  show zp S p z (a + b) = S.mul (pow S z _) (pow S z _)
  rw [← pow_add, ← zp_nat S hper]
  apply zp_congr
  refine ⟨a / (p : Int) + b / (p : Int), ?_⟩
  rw [Int.natCast_add, hA, hB, Int.mul_add]
  omega

theorem zp_mul_nat (hp : 0 < p) (hper : pow S z p = S.one) (L : Int) (x : Nat) :
    zp S p z (L * (x : Int)) = pow S (zp S p z L) x := by
  induction x with
  | zero => simp only [Int.natCast_zero, Int.mul_zero]; exact zp_zero S
  | succ n ih =>
    have e : L * ((n + 1 : Nat) : Int) = L * (n : Int) + L := by
      rw [Int.natCast_add, Int.mul_add, Int.natCast_one, Int.mul_one]
    rw [e, zp_add S hp hper, ih]; rfl

/-- A geometric sum of a `p`-periodic ratio different from one is zero. -/
theorem geom_zero (hz : NoZeroDivisors S) (w : R) (hw : w ≠ S.one)
    (hwp : pow S w p = S.one) : sumTo S (pow S w) p = S.zero := by
  have h1 : sumTo S (fun x => pow S w (x + 1)) p = S.mul w (sumTo S (pow S w) p) := by
    rw [mul_sum]
    congr; funext x; show S.mul (pow S w x) w = _; rw [S.mul_comm]
  rw [periodic_shift S (pow S w) p (by rw [hwp]; rfl)] at h1
  have h2 : S.mul (S.add w (S.neg S.one)) (sumTo S (pow S w) p) = S.zero := by
    rw [S.mul_comm, S.mul_add, mul_neg_one, S.mul_comm, ← h1, S.add_neg]
  rcases hz _ _ h2 with h | h
  · exfalso; apply hw
    have := congrArg (fun q => S.add q S.one) h
    simp only [S.add_assoc] at this
    rw [S.add_comm (S.neg S.one), S.add_neg, S.add_zero, zero_add] at this
    exact this
  · exact h

theorem zp_ne_one (hord : ExactOrder S p z) (L : Int) (hL : ¬ (p : Int) ∣ L) :
    zp S p z L ≠ S.one := by
  have hp := hord.pos
  have h0 : 0 ≤ L % (p : Int) := Int.emod_nonneg _ (by omega)
  have h1 : L % (p : Int) < (p : Int) := Int.emod_lt_of_pos _ (by omega)
  apply hord.exact
  · rcases Nat.eq_zero_or_pos (L % (p : Int)).toNat with h | h
    · exfalso; apply hL; apply Int.dvd_of_emod_eq_zero; omega
    · exact h
  · omega

/-- The quadratic step cost. -/
def cost (α β γ d : Int) : Int := α * d * d + β * d + γ

theorem cost_diff (α β γ x y y' : Int) :
    cost α β γ (x - y) - cost α β γ (x - y')
      = (α * (y' - y) + α * (y' - y)) * x + (y' - y) * (β - α * (y + y')) := by
  unfold cost
  simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm,
    Int.mul_left_comm, Int.mul_one, Int.one_mul]
  omega

/-- Off the diagonal the rows pair to zero. -/
theorem row_orth (hz : NoZeroDivisors S) (hord : ExactOrder S p z)
    (euclid : ∀ u v : Int, (p : Int) ∣ u * v → (p : Int) ∣ u ∨ (p : Int) ∣ v)
    (h2 : ¬ (p : Int) ∣ 2) (α β γ : Int) (hα : ¬ (p : Int) ∣ α) (y y' : Int)
    (hy : ¬ (p : Int) ∣ (y - y')) :
    sumTo S (fun x : Nat => zp S p z (cost α β γ ((x : Int) - y) - cost α β γ ((x : Int) - y'))) p
      = S.zero := by
  have hp := hord.pos
  have hper := hord.period
  let L := α * (y' - y) + α * (y' - y)
  let M := (y' - y) * (β - α * (y + y'))
  have hL : ¬ (p : Int) ∣ L := by
    intro hd
    have e : L = 2 * (α * (y' - y)) := by show α * (y' - y) + α * (y' - y) = _; omega
    rw [e] at hd
    rcases euclid _ _ hd with h | h
    · exact h2 h
    · rcases euclid _ _ h with h | h
      · exact hα h
      · apply hy
        obtain ⟨c, hc⟩ := h
        exact ⟨-c, by rw [Int.mul_neg]; omega⟩
  have hterm : (fun x : Nat => zp S p z (cost α β γ ((x : Int) - y) - cost α β γ ((x : Int) - y')))
      = fun x : Nat => S.mul (zp S p z M) (pow S (zp S p z L) x) := by
    funext x
    rw [cost_diff, zp_add S hp hper, zp_mul_nat S hp hper, S.mul_comm]
  rw [hterm, ← mul_sum]
  have hwp : pow S (zp S p z L) p = S.one := by
    rw [← zp_mul_nat S hp hper]
    rw [zp_congr S (b := 0) ⟨L, by rw [Int.sub_zero, Int.mul_comm]⟩, zp_zero]
  rw [geom_zero S hz _ (zp_ne_one S hord L hL) hwp, mul_zero]

/-- On the diagonal the row pairs with itself to `p` ones. -/
theorem row_diag (α β γ y : Int) :
    sumTo S (fun x : Nat => zp S p z (cost α β γ ((x : Int) - y) - cost α β γ ((x : Int) - y))) p
      = sumTo S (fun _ => S.one) p := by
  have : (fun x : Nat => zp S p z (cost α β γ ((x : Int) - y) - cost α β γ ((x : Int) - y)))
      = fun _ => S.one := by
    funext x; rw [Int.sub_self]; exact zp_zero S
  rw [this]

/-- A sum over Z/p of a `p`-periodic function is unchanged by an integer shift. -/
theorem shift_invariant (hp : 0 < p) (f : Int → R)
    (hf : ∀ u v : Int, (p : Int) ∣ (u - v) → f u = f v) (s : Int) :
    sumTo S (fun x : Nat => f ((x : Int) + s)) p = sumTo S (fun x : Nat => f (x : Int)) p := by
  have ht := toNat_emod (p := p) hp s
  have es := Int.emod_add_mul_ediv s (p : Int)
  have e1 : (fun x : Nat => f ((x : Int) + s))
      = fun x : Nat => f ((x : Int) + (((s % (p : Int)).toNat : Nat) : Int)) := by
    funext x; apply hf; exact ⟨s / (p : Int), by rw [ht]; omega⟩
  rw [e1]
  generalize (s % (p : Int)).toNat = t
  induction t with
  | zero => simp only [Int.natCast_zero, Int.add_zero]
  | succ t ih =>
    have hg := periodic_shift S (fun x : Nat => f ((x : Int) + (t : Int))) p
      (hf _ _ ⟨1, by omega⟩)
    have e2 : (fun x : Nat => f ((x : Int) + ((t + 1 : Nat) : Int)))
        = fun x : Nat => f (((x + 1 : Nat) : Int) + (t : Int)) := by
      funext x; congr 1; omega
    rw [e2, hg, ih]

theorem quad_sub (a w k x y : Int) :
    (a * (x - y + w * k + w * k) * (x - y + w * k + w * k) + (k * y - w * k * k))
      - (a * (x - y) * (x - y) + k * x)
      = (a * w + a * w + a * w + a * w - 1) * (k * (x - y) + w * k * k) := by
  simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm,
    Int.mul_left_comm, Int.mul_one, Int.one_mul]
  omega

theorem sq_periodic (a u v : Int) : a * u * u - a * v * v = (u - v) * (a * (u + v)) := by
  simp only [Int.mul_sub, Int.add_mul, Int.mul_add, Int.mul_comm, Int.mul_left_comm]
  omega

/-- Plane-wave law, component form: `(K e_k)(y) = G(a) · z^(ky − wk²)` when `4aw ≡ 1 (mod p)`;
in vector form `K e_k = G(a) · z^(−wk²) · e_k`. -/
theorem plane_wave (hp : 0 < p) (hper : pow S z p = S.one) (a w : Int)
    (hw : (p : Int) ∣ (4 * a * w - 1)) (k y : Int) :
    sumTo S (fun x : Nat => zp S p z (a * ((x : Int) - y) * ((x : Int) - y) + k * x)) p
      = S.mul (sumTo S (fun x : Nat => zp S p z (a * (x : Int) * (x : Int))) p)
          (zp S p z (k * y - w * k * k)) := by
  let s := -y + w * k + w * k
  let f : Int → R := fun u => zp S p z (a * u * u)
  have hf : ∀ u v : Int, (p : Int) ∣ (u - v) → f u = f v := by
    intro u v ⟨c, hc⟩
    apply zp_congr
    rw [sq_periodic, hc]
    exact ⟨c * (a * (u + v)), by rw [Int.mul_assoc]⟩
  have hterm : (fun x : Nat => zp S p z (a * ((x : Int) - y) * ((x : Int) - y) + k * x))
      = fun x : Nat => S.mul (zp S p z (k * y - w * k * k)) (f ((x : Int) + s)) := by
    funext x
    have e : (x : Int) + s = (x : Int) - y + w * k + w * k := by show _ + (-y + w * k + w * k) = _; omega
    rw [S.mul_comm, ← zp_add S hp hper]
    show _ = zp S p z (a * ((x : Int) + s) * ((x : Int) + s) + (k * y - w * k * k))
    rw [e]
    apply zp_congr
    obtain ⟨c, hc⟩ := hw
    have e4 : a * w + a * w + a * w + a * w - 1 = 4 * a * w - 1 := by
      rw [Int.mul_assoc]; omega
    refine ⟨-(c * (k * ((x : Int) - y) + w * k * k)), ?_⟩
    have := quad_sub a w k (x : Int) y
    rw [e4, hc] at this
    rw [Int.mul_neg, ← Int.mul_assoc, ← this]
    omega
  rw [hterm, ← mul_sum, shift_invariant S hp f hf s, S.mul_comm]

end MassKeeping

-- Fixture: the terms are met at p = 3 by S = Z/7, z = 2 (a finite field, so not the
-- conjugate-pairing model). Adapted from the adversary's attack/F.lean.
namespace MassKeepingFixture
open MassKeeping
def Z7 := Fin 7
def S7 : Scalars (Fin 7) where
  zero := 0
  one := 1
  add := (· + ·)
  mul := (· * ·)
  neg := fun a => -a
  add_assoc := by decide
  add_comm := by decide
  add_zero := by decide
  add_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  mul_one := by decide
  mul_add := by decide

theorem nzd : NoZeroDivisors S7 := by unfold NoZeroDivisors; decide

theorem ord3 : ExactOrder S7 3 (2 : Fin 7) where
  pos := by decide
  period := by decide
  exact := by
    intro j h0 h1
    match j, h0, h1 with
    | 1, _, _ => decide
    | 2, _, _ => decide

theorem euclid3 : ∀ u v : Int, ((3:Nat) : Int) ∣ u * v → ((3:Nat):Int) ∣ u ∨ ((3:Nat):Int) ∣ v := by
  intro u v h
  have hm : (u * v) % 3 = 0 := Int.emod_eq_zero_of_dvd h
  rw [Int.mul_emod] at hm
  have hu0 : 0 ≤ u % 3 := Int.emod_nonneg _ (by decide)
  have hu1 : u % 3 < 3 := Int.emod_lt_of_pos _ (by decide)
  have hv0 : 0 ≤ v % 3 := Int.emod_nonneg _ (by decide)
  have hv1 : v % 3 < 3 := Int.emod_lt_of_pos _ (by decide)
  have : u % 3 = 0 ∨ v % 3 = 0 := by
    rcases (by omega : u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2) with a | a | a <;>
    rcases (by omega : v % 3 = 0 ∨ v % 3 = 1 ∨ v % 3 = 2) with b | b | b <;>
    simp [a, b] at hm ⊢
  rcases this with a | a
  · exact Or.inl (Int.dvd_of_emod_eq_zero a)
  · exact Or.inr (Int.dvd_of_emod_eq_zero a)

theorem not2 : ¬ ((3:Nat):Int) ∣ 2 := by decide

-- the terms are met at p = 3 (z = 2 in Z/7): row_orth applies, not vacuous
example : sumTo S7 (fun x : Nat => zp S7 3 (2 : Fin 7) (cost 1 0 0 ((x : Int) - 0) - cost 1 0 0 ((x : Int) - 1))) 3 = 0 :=
  row_orth S7 nzd ord3 euclid3 not2 1 0 0 (by decide) 0 1 (by decide)
-- and the direct value agrees
example : sumTo S7 (fun x : Nat => zp S7 3 (2 : Fin 7) (cost 1 0 0 ((x : Int) - 0) - cost 1 0 0 ((x : Int) - 1))) 3 = 0 := by decide
end MassKeepingFixture

#print axioms MassKeeping.row_orth
#print axioms MassKeeping.row_diag
#print axioms MassKeeping.plane_wave
#print axioms MassKeeping.shift_invariant
#print axioms MassKeepingFixture.euclid3
#print axioms MassKeepingFixture.nzd
#print axioms MassKeepingFixture.ord3
