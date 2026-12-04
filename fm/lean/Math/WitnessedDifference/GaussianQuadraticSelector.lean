import WitnessedDifference.FiniteHermitianization

/-!
# Separable and non-separable Gaussian-integer readout classification under mixing (Milestone 3.6)

Core-only Lean 4.33 formalization (imports `WitnessedDifference.FiniteHermitianization` only;
axioms within `propext` and `Quot.sound`; zero `Classical.choice`).

Setting. Each sector carries a Gaussian integer `z ∈ ℤ[i]` (`GI := Int × Int`).
A separable readout assigns anchored nonnegative rational sector maps `u_j : GI → Rat`
(`u_j(0) = 0`, `0 ≤ u_j(z)`, with at least one positive value `0 < u_{j₀}(z₀)`) whose sum scales
by a constant `c : Rat` under a reversible mixing map.

Main results:
1. **Sylvester Hadamard rigidity (`k ≥ 1`, `N = 2^k`, covering `N = 2, 4, 8`)**:
   * Paired spikes `v_i(z) = u_i(z) + u_i(-z)` force `c = 2^k` (`separable_multiplier_forced`),
     ruling out `c = 2` at `N = 4` (`n4_c_ne_two`).
   * Subtracted spikes `d_i(z) = u_i(z) - u_i(-z)` satisfy `H_N d = c d` and `H_N (H_N d) = N d`,
     forcing `(N^2 - N) d = 0`, so every `u_j` is even and all sector maps coincide: `u_j = q`
     (`separable_even_and_equal`).
   * Two-sector inputs yield the parallelogram identity `q(a + b) + q(a - b) = 2 (q(a) + q(b))`
     (`separable_parallelogram`).
   * Lattice polarization without dividing lattice points by two shows `q(m, n) = A m^2 + 2 B m n + C n^2`
     with rational `A, B, C` satisfying `0 ≤ A`, `0 ≤ C`, and `0 ≤ A C - B^2` (`parallelogram_iff_quadratic`,
     `nonneg_quadratic_iff_psd`, `separable_sylvester_iff_psd`).
2. **Quarter-turn invariance term (`OWE-10310`), finite-test non-forcing, and cyclic `C_4` mixing**:
   * Quarter-turn invariance `q(i z) = q(z)` holds on `A m^2 + 2 B m n + C n^2` iff `A = C` and `B = 0`,
     selecting isotropic multiples `A (m^2 + n^2)` (`quarter_turn_iff_isotropic`).
   * Without quarter-turn invariance, anisotropic forms such as `q(m, n) = m^2` and
     `q(m, n) = 2 m^2 + 2 m n + n^2` keep weight under every `H_{2^k}` (`anisotropic_witnesses_keep_weight`).
   * No finite input-pair test list forces the isotropic square: for any finite list of tested
     pairs, an explicit readout agrees with `m^2 + n^2` on every tested input and output while
     differing outside the tested window (`no_finite_pair_list_forces_square`).
   * Under the four-sector cyclic Fourier transform `C_4` (whose entries `{1, i, -1, -i}` include
     the quarter turn), arbitrary separable weight-keeping forces `c = 4`, equal sector maps,
     AND `q(m, n) = A (m^2 + n^2)` without supplying quarter-turn invariance as a separate term
     (`cyclic_c4_forces_isotropic`).
3. **Non-separable readout classification under `H_2` (decisive negative on deriving separability)**:
   * Constructive `H_2`-orbit peeling on `GI × GI` decomposes every nonzero pair uniquely as
     `H_2^k s` for a seed `s` outside the image of `H_2` (`orbitDecomp_spec`, `orbitDecomp_step`).
   * General anchored nonnegative `H_2` weight-keepers classify by `R(H_2^k s) = c^k f(s)` for
     arbitrary `0 ≤ c` and arbitrary nonnegative seed map `f`, realizing every rational `0 ≤ c`,
     including `c = 0, 1, 2, 3` (`seedReadout_keeps_weight`, `every_nonneg_multiplier_realized`).
   * Even among nonnegative quadratic forms at `c = 2`, `R(a, b) = 3 (Re a)^2 + 2 (Re a)(Re b) + (Re b)^2`
     keeps weight under `H_2` yet fails separability (`positive_quadratic_nonseparable_witness`).
   * Separability of an anchored readout holds iff `R(a, b) = R(a, 0) + R(0, b)` (`separable_iff_axis_sum`);
     swap and independent sign symmetries without quadraticity do not force separability
     (`symmetric_nonseparable_witness`).
-/

namespace WitnessedDifference.GaussianQuadraticSelector

open WitnessedDifference.FiniteHermitianization

set_option linter.unusedSimpArgs false

instance : Std.Associative (· + · : Q → Q → Q) := ⟨Q.add_assoc⟩
instance : Std.Commutative (· + · : Q → Q → Q) := ⟨Q.add_comm⟩
instance : Std.Associative (· * · : Q → Q → Q) := ⟨Q.mul_assoc⟩
instance : Std.Commutative (· * · : Q → Q → Q) := ⟨Q.mul_comm⟩

macro "q_expand" : tactic =>
  `(tactic| simp only [
    Q.sub_eq_add_neg, Q.two_mul, Q.mul_two,
    Q.mul_add, Q.add_mul, Q.mul_sub, Q.sub_mul,
    Q.mul_neg, Q.neg_mul,
    Q.neg_add, Q.neg_neg, Q.neg_zero,
    Q.one_mul, Q.mul_one, Q.zero_mul, Q.mul_zero,
    Q.add_zero, Q.zero_add])

/-! ## 1. Gaussian integer lattice `GI` and rational helper lemmas -/

abbrev GI := Int × Int

def gzero : GI := (0, 0)
def gone : GI := (1, 0)
def gi : GI := (0, 1)
def gadd (x y : GI) : GI := (x.1 + y.1, x.2 + y.2)
def gneg (x : GI) : GI := (-x.1, -x.2)
def gsub (x y : GI) : GI := (x.1 - y.1, x.2 - y.2)
def gturn (x : GI) : GI := (-x.2, x.1)
def gscale (k : Int) (x : GI) : GI := (k * x.1, k * x.2)

theorem gneg_gneg (x : GI) : gneg (gneg x) = x := by
  cases x; simp only [gneg, Prod.mk.injEq]; constructor <;> omega

theorem gturn_gturn (x : GI) : gturn (gturn x) = gneg x := by
  cases x; rfl

theorem gneg_gturn (x : GI) : gneg (gturn x) = gturn (gneg x) := by
  cases x; rfl

theorem gsub_gneg (x y : GI) : gsub (gneg x) (gneg y) = gneg (gsub x y) := by
  cases x; cases y; simp only [gsub, gneg, Prod.mk.injEq]; constructor <;> omega

theorem gadd_gneg (x y : GI) : gadd (gneg x) (gneg y) = gneg (gadd x y) := by
  cases x; cases y; simp only [gadd, gneg, Prod.mk.injEq]; constructor <;> omega

theorem gi_basis_decomp (z : GI) : z = gadd (gscale z.1 gone) (gscale z.2 gi) := by
  cases z; simp only [gadd, gscale, gone, gi, Prod.mk.injEq]; constructor <;> omega

theorem rat_ofInt_add (a b : Int) : Q.ofInt (a + b) = Q.ofInt a + Q.ofInt b := by
  apply Quotient.sound
  change (a + b) * (1 * 1) = (a * 1 + b * 1) * 1
  int_ring

theorem rat_ofInt_neg (a : Int) : Q.ofInt (-a) = -Q.ofInt a := by
  apply Quotient.sound
  change (-a) * 1 = (-a) * 1
  rfl

theorem rat_ofInt_sub (a b : Int) : Q.ofInt (a - b) = Q.ofInt a - Q.ofInt b := by
  apply Quotient.sound
  change (a - b) * (1 * 1) = (a * 1 - b * 1) * 1
  int_ring

theorem rat_ofInt_mul (a b : Int) : Q.ofInt (a * b) = Q.ofInt a * Q.ofInt b := by
  apply Quotient.sound
  change (a * b) * (1 * 1) = (a * b) * 1
  int_ring

theorem rat_ofInt_pos {n : Int} (hn : 0 < n) : (0 : Rat) < Q.ofInt n := by
  change 0 * 1 < n * 1
  omega

theorem rat_ofInt_nonneg {n : Int} (hn : 0 ≤ n) : (0 : Rat) ≤ Q.ofInt n := by
  change 0 * 1 ≤ n * 1
  omega

theorem rat_eq_zero_of_antisymm {a : Rat} (h1 : 0 ≤ a) (h2 : a ≤ 0) : a = 0 := by
  induction a using Quotient.ind with
  | _ a =>
    change 0 * a.den ≤ a.num * 1 at h1
    change a.num * 1 ≤ 0 * a.den at h2
    have h0 : 0 * a.den = 0 := Int.zero_mul _
    exact (Q.mk_eq_zero_iff a).mpr (by omega)

theorem rat_cancel_pos_left {c x y : Rat} (hc : 0 < c) (h : c * x = c * y) : x = y := by
  have h1 : x ≤ y := Q.le_of_mul_le_mul_left (by rw [h]; exact (Q.le_iff_sub_nonneg _ _).mpr (by rw [Q.sub_self]; exact rat_ofInt_nonneg (Int.le_refl 0))) hc
  have h2 : y ≤ x := Q.le_of_mul_le_mul_left (by rw [h]; exact (Q.le_iff_sub_nonneg _ _).mpr (by rw [Q.sub_self]; exact rat_ofInt_nonneg (Int.le_refl 0))) hc
  have hd1 : 0 ≤ y - x := (Q.le_iff_sub_nonneg x y).mp h1
  have hd2 : y - x ≤ 0 := by
    have := (Q.le_iff_sub_nonneg y x).mp h2
    induction x using Quotient.ind with
    | _ rx =>
      induction y using Quotient.ind with
      | _ ry =>
        change 0 * (rx.den * ry.den) ≤ (rx.num * ry.den - ry.num * rx.den) * 1 at this
        change (ry.num * rx.den - rx.num * ry.den) * 1 ≤ 0 * (ry.den * rx.den)
        have z1 : 0 * (rx.den * ry.den) = 0 := Int.zero_mul _
        have z2 : 0 * (ry.den * rx.den) = 0 := Int.zero_mul _
        omega
  exact (Q.eq_of_sub_eq_zero (rat_eq_zero_of_antisymm hd1 hd2)).symm

theorem rat_le_refl (x : Rat) : x ≤ x := by
  rw [Q.le_iff_sub_nonneg, Q.sub_self]
  exact rat_ofInt_nonneg (Int.le_refl 0)

theorem rat_nonneg_of_pos_mul {c x : Rat} (hc : 0 < c) (h : 0 ≤ c * x) : 0 ≤ x := by
  have h0 : c * 0 ≤ c * x := by rw [Q.mul_zero]; exact h
  exact Q.le_of_mul_le_mul_left h0 hc

theorem rat_lt_or_le_zero (x : Rat) : 0 < x ∨ x ≤ 0 := by
  induction x using Quotient.ind with
  | _ rx =>
    change (0 * rx.den < rx.num * 1) ∨ (rx.num * 1 ≤ 0 * rx.den)
    have h0 : 0 * rx.den = 0 := Int.zero_mul _
    omega

theorem rat_le_of_lt {x : Rat} (hx : 0 < x) : 0 ≤ x := by
  induction x using Quotient.ind with
  | _ rx =>
    change 0 * rx.den < rx.num * 1 at hx
    change 0 * rx.den ≤ rx.num * 1
    omega

theorem rat_pos_add_nonneg {x y : Rat} (hx : 0 < x) (hy : 0 ≤ y) : 0 < x + y := by
  induction x using Quotient.ind with
  | _ rx =>
    induction y using Quotient.ind with
    | _ ry =>
      change 0 * rx.den < rx.num * 1 at hx
      change 0 * ry.den ≤ ry.num * 1 at hy
      change 0 * (rx.den * ry.den) < (rx.num * ry.den + ry.num * rx.den) * 1
      have hdx := rx.den_pos
      have hdy := ry.den_pos
      have zx : 0 * rx.den = 0 := Int.zero_mul _
      have zy : 0 * ry.den = 0 := Int.zero_mul _
      have zxy : 0 * (rx.den * ry.den) = 0 := Int.zero_mul _
      have p1 := Int.mul_pos (by omega : 0 < rx.num) hdy
      have p2 := Int.mul_nonneg (by omega : 0 ≤ ry.num) (Int.le_of_lt hdx)
      omega

theorem rat_lt_of_lt_of_le {a b : Rat} (ha : 0 < a) (hab : a ≤ b) : 0 < b := by
  have hd : 0 ≤ b - a := (Q.le_iff_sub_nonneg a b).mp hab
  have heq : a + (b - a) = b := by rat_ring
  rw [← heq]
  exact rat_pos_add_nonneg ha hd

/-! ## 2. Recursive Sylvester Hadamard family `H_{2^k}` -/

abbrev SIdx : Nat → Type
  | 0 => Unit
  | k + 1 => Bool × SIdx k

abbrev sIdxDecEq : (k : Nat) → DecidableEq (SIdx k)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | k + 1 =>
    let _ := sIdxDecEq k
    inferInstanceAs (DecidableEq (Bool × SIdx k))

attribute [local instance] sIdxDecEq

def zeroIdx : (k : Nat) → SIdx k
  | 0 => ()
  | k + 1 => (false, zeroIdx k)

def sSum : (k : Nat) → (SIdx k → Rat) → Rat
  | 0, f => f ()
  | k + 1, f => sSum k (fun i => f (false, i)) + sSum k (fun i => f (true, i))

def pow2 : Nat → Rat
  | 0 => 1
  | k + 1 => 2 * pow2 k

theorem pow2_pos : (k : Nat) → (0 : Rat) < pow2 k
  | 0 => by decide
  | k + 1 => Q.mul_pos (by decide : (0 : Rat) < 2) (pow2_pos k)

theorem pow2_sub_one_pos : (k : Nat) → 1 ≤ k → (0 : Rat) < pow2 k - 1
  | 0, hk => by omega
  | 1, _ => by decide
  | k + 2, _ => by
    have ih := pow2_sub_one_pos (k + 1) (by omega)
    have hp := pow2_pos (k + 1)
    have heq : pow2 (k + 2) - 1 = pow2 (k + 1) + (pow2 (k + 1) - 1) := by
      simp only [pow2]; rat_ring
    rw [heq]
    exact rat_pos_add_nonneg hp (rat_le_of_lt ih)

theorem sSum_add : (k : Nat) → (f g : SIdx k → Rat) →
    sSum k (fun i => f i + g i) = sSum k f + sSum k g
  | 0, _, _ => rfl
  | k + 1, f, g => by
    simp only [sSum, sSum_add k]
    rat_ring

theorem sSum_sub : (k : Nat) → (f g : SIdx k → Rat) →
    sSum k (fun i => f i - g i) = sSum k f - sSum k g
  | 0, _, _ => rfl
  | k + 1, f, g => by
    simp only [sSum, sSum_sub k]
    rat_ring

theorem sSum_smul : (k : Nat) → (c : Rat) → (f : SIdx k → Rat) →
    sSum k (fun i => c * f i) = c * sSum k f
  | 0, _, _ => rfl
  | k + 1, c, f => by
    simp only [sSum, sSum_smul k]
    rat_ring

theorem sSum_const : (k : Nat) → (c : Rat) → sSum k (fun _ => c) = pow2 k * c
  | 0, c => by simp only [sSum, pow2]; rat_ring
  | k + 1, c => by
    simp only [sSum, pow2, sSum_const k]
    rat_ring

theorem sSum_nonneg : (k : Nat) → (f : SIdx k → Rat) → (∀ i, 0 ≤ f i) → 0 ≤ sSum k f
  | 0, _f, hf => hf ()
  | k + 1, _f, hf =>
    Q.add_nonneg (sSum_nonneg k _ (fun i => hf (false, i))) (sSum_nonneg k _ (fun i => hf (true, i)))

theorem term_le_sSum : (k : Nat) → (f : SIdx k → Rat) → (∀ i, 0 ≤ f i) → (j : SIdx k) →
    f j ≤ sSum k f
  | 0, f, _, () => rat_le_refl (f ())
  | k + 1, f, hf, (false, j) => by
    simp only [sSum]
    have h1 := term_le_sSum k (fun i => f (false, i)) (fun i => hf (false, i)) j
    have h2 := sSum_nonneg k (fun i => f (true, i)) (fun i => hf (true, i))
    rw [Q.le_iff_sub_nonneg] at h1 ⊢
    have heq : sSum k (fun i => f (false, i)) + sSum k (fun i => f (true, i)) - f (false, j) =
        (sSum k (fun i => f (false, i)) - f (false, j)) + sSum k (fun i => f (true, i)) := by rat_ring
    rw [heq]
    exact Q.add_nonneg h1 h2
  | k + 1, f, hf, (true, j) => by
    simp only [sSum]
    have h1 := sSum_nonneg k (fun i => f (false, i)) (fun i => hf (false, i))
    have h2 := term_le_sSum k (fun i => f (true, i)) (fun i => hf (true, i)) j
    rw [Q.le_iff_sub_nonneg] at h2 ⊢
    have heq : sSum k (fun i => f (false, i)) + sSum k (fun i => f (true, i)) - f (true, j) =
        sSum k (fun i => f (false, i)) + (sSum k (fun i => f (true, i)) - f (true, j)) := by rat_ring
    rw [heq]
    exact Q.add_nonneg h1 h2

def spike (k : Nat) (j : SIdx k) (z : GI) : SIdx k → GI :=
  fun i => if i = j then z else gzero

theorem sSum_on_spike : (k : Nat) → (u : SIdx k → GI → Rat) → (hu0 : ∀ i, u i gzero = 0) →
    (j : SIdx k) → (z : GI) → sSum k (fun i => u i (spike k j z i)) = u j z
  | 0, u, _, (), z => by unfold sSum spike; dsimp only; rw [if_pos rfl]
  | k + 1, u, hu0, (false, j), z => by
    simp only [sSum]
    have hL : (fun i => u (false, i) (spike (k + 1) (false, j) z (false, i))) =
        (fun i => u (false, i) (spike k j z i)) := by
      funext i; unfold spike
      by_cases hij : i = j
      · subst hij; rw [if_pos rfl, if_pos rfl]
      · have hne : (false, i) ≠ (false, j) := fun e => hij (Prod.mk.inj e).2
        rw [if_neg hne, if_neg hij]
    have hR : (fun i => u (true, i) (spike (k + 1) (false, j) z (true, i))) = fun _ => 0 := by
      funext i; unfold spike
      have hne : (true, i) ≠ (false, j) := fun e => Bool.noConfusion (Prod.mk.inj e).1
      rw [if_neg hne, hu0 (true, i)]
    rw [hL, hR, sSum_on_spike k (fun i => u (false, i)) (fun i => hu0 (false, i)) j z,
      sSum_const k 0, Q.mul_zero, Q.add_zero]
  | k + 1, u, hu0, (true, j), z => by
    simp only [sSum]
    have hL : (fun i => u (false, i) (spike (k + 1) (true, j) z (false, i))) = fun _ => 0 := by
      funext i; unfold spike
      have hne : (false, i) ≠ (true, j) := fun e => Bool.noConfusion (Prod.mk.inj e).1
      rw [if_neg hne, hu0 (false, i)]
    have hR : (fun i => u (true, i) (spike (k + 1) (true, j) z (true, i))) =
        (fun i => u (true, i) (spike k j z i)) := by
      funext i; unfold spike
      by_cases hij : i = j
      · subst hij; rw [if_pos rfl, if_pos rfl]
      · have hne : (true, i) ≠ (true, j) := fun e => hij (Prod.mk.inj e).2
        rw [if_neg hne, if_neg hij]
    rw [hL, hR, sSum_on_spike k (fun i => u (true, i)) (fun i => hu0 (true, i)) j z,
      sSum_const k 0, Q.mul_zero, Q.zero_add]

def sylvester : (k : Nat) → (SIdx k → GI) → (SIdx k → GI)
  | 0, x => x
  | k + 1, x => fun p =>
    let u := sylvester k (fun j => x (false, j)) p.2
    let v := sylvester k (fun j => x (true, j)) p.2
    if p.1 then gsub u v else gadd u v

def sSign : (k : Nat) → SIdx k → SIdx k → Bool
  | 0, (), () => false
  | k + 1, (b1, i1), (b2, i2) => xor (b1 && b2) (sSign k i1 i2)

theorem sSign_symm : (k : Nat) → (i j : SIdx k) → sSign k i j = sSign k j i
  | 0, (), () => rfl
  | k + 1, (b1, i1), (b2, i2) => by
    simp only [sSign, sSign_symm k i1 i2]
    cases b1 <;> cases b2 <;> rfl

theorem sSign_zero_right : (k : Nat) → (i : SIdx k) → sSign k i (zeroIdx k) = false
  | 0, () => rfl
  | k + 1, (b, i) => by simp [sSign, zeroIdx, sSign_zero_right k i]

theorem sylvester_zero : (k : Nat) → sylvester k (fun _ => gzero) = (fun _ => gzero)
  | 0 => rfl
  | k + 1 => by
    funext ⟨b, i⟩
    simp only [sylvester, sylvester_zero k]
    cases b <;> rfl

theorem sylvester_spike : (k : Nat) → (j : SIdx k) → (z : GI) → (i : SIdx k) →
    sylvester k (spike k j z) i = (if sSign k i j then gneg z else z)
  | 0, (), z, () => by unfold sylvester spike sSign; rw [if_pos rfl]; rfl
  | k + 1, (false, j), z, (b, i) => by
    have hL : (fun m => spike (k + 1) (false, j) z (false, m)) = spike k j z := by
      funext m; unfold spike
      by_cases hmj : m = j
      · subst hmj; rw [if_pos rfl, if_pos rfl]
      · have hne : (false, m) ≠ (false, j) := fun e => hmj (Prod.mk.inj e).2
        rw [if_neg hne, if_neg hmj]
    have hR : (fun m => spike (k + 1) (false, j) z (true, m)) = (fun _ => gzero) := by
      funext m; unfold spike
      have hne : (true, m) ≠ (false, j) := fun e => Bool.noConfusion (Prod.mk.inj e).1
      rw [if_neg hne]
    simp only [sylvester, sSign, Bool.and_false, Bool.false_xor, hL, hR, sylvester_zero k,
      sylvester_spike k j z i]
    cases b <;> cases sSign k i j <;> cases z <;> simp [gadd, gsub, gneg, gzero]
  | k + 1, (true, j), z, (b, i) => by
    have hL : (fun m => spike (k + 1) (true, j) z (false, m)) = (fun _ => gzero) := by
      funext m; unfold spike
      have hne : (false, m) ≠ (true, j) := fun e => Bool.noConfusion (Prod.mk.inj e).1
      rw [if_neg hne]
    have hR : (fun m => spike (k + 1) (true, j) z (true, m)) = spike k j z := by
      funext m; unfold spike
      by_cases hmj : m = j
      · subst hmj; rw [if_pos rfl, if_pos rfl]
      · have hne : (true, m) ≠ (true, j) := fun e => hmj (Prod.mk.inj e).2
        rw [if_neg hne, if_neg hmj]
    simp only [sylvester, sSign, Bool.and_true, hL, hR, sylvester_zero k,
      sylvester_spike k j z i]
    cases b <;> cases sSign k i j <;> cases z <;> simp [gadd, gsub, gneg, gzero]

def sylvesterRat : (k : Nat) → (SIdx k → Rat) → (SIdx k → Rat)
  | 0, f => f
  | k + 1, f => fun p =>
    let u := sylvesterRat k (fun j => f (false, j)) p.2
    let v := sylvesterRat k (fun j => f (true, j)) p.2
    if p.1 then u - v else u + v

theorem sylvesterRat_sq : (k : Nat) → (f : SIdx k → Rat) → (i : SIdx k) →
    sylvesterRat k (sylvesterRat k f) i = pow2 k * f i
  | 0, f, () => by simp only [sylvesterRat, pow2]; rat_ring
  | k + 1, f, (b, i) => by
    have lin_add : ∀ (m : Nat) (g1 g2 : SIdx m → Rat) (x : SIdx m),
        sylvesterRat m (fun y => g1 y + g2 y) x = sylvesterRat m g1 x + sylvesterRat m g2 x := by
      intro m
      induction m with
      | zero => intro _ _ (); rfl
      | succ m ih =>
        intro g1 g2 ⟨bb, xx⟩
        simp only [sylvesterRat, ih]
        cases bb <;> dsimp <;> rat_ring
    have lin_sub : ∀ (m : Nat) (g1 g2 : SIdx m → Rat) (x : SIdx m),
        sylvesterRat m (fun y => g1 y - g2 y) x = sylvesterRat m g1 x - sylvesterRat m g2 x := by
      intro m
      induction m with
      | zero => intro _ _ (); rfl
      | succ m ih =>
        intro g1 g2 ⟨bb, xx⟩
        simp only [sylvesterRat, ih]
        cases bb <;> dsimp <;> rat_ring
    simp only [sylvesterRat, pow2, ite_true, Bool.false_eq_true, ite_false]
    rw [lin_add k, lin_sub k, sylvesterRat_sq k, sylvesterRat_sq k]
    cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> rat_ring

theorem sylvesterRat_as_signed_sum : (k : Nat) → (f : SIdx k → Rat) → (j : SIdx k) →
    sSum k (fun i => if sSign k i j then -f i else f i) = sylvesterRat k f j
  | 0, f, () => rfl
  | k + 1, f, (b, j) => by
    simp only [sSum, sylvesterRat, sSign]
    cases b with
    | false =>
      simp only [Bool.and_false, Bool.false_xor]
      rw [sylvesterRat_as_signed_sum k (fun i => f (false, i)) j,
          sylvesterRat_as_signed_sum k (fun i => f (true, i)) j]
      rfl
    | true =>
      simp only [Bool.and_true, Bool.false_xor, ite_true]
      have hneg : (fun i => if xor true (sSign k i j) then -f (true, i) else f (true, i)) =
          (fun i => (-1 : Rat) * (if sSign k i j then -f (true, i) else f (true, i))) := by
        funext i; cases sSign k i j <;> simp <;> rat_ring
      rw [hneg, sSum_smul k (-1),
          sylvesterRat_as_signed_sum k (fun i => f (false, i)) j,
          sylvesterRat_as_signed_sum k (fun i => f (true, i)) j]
      rat_ring

/-! ## 3. Separable rigidity for `H_{2^k}` (`k ≥ 1`) -/

structure SeparableKeep (k : Nat) (u : SIdx k → GI → Rat) (c : Rat) : Prop where
  anchored : ∀ j, u j gzero = 0
  nonneg : ∀ j z, 0 ≤ u j z
  nontrivial : ∃ j0 z0, 0 < u j0 z0
  keeps : ∀ x : SIdx k → GI,
    sSum k (fun i => u i (sylvester k x i)) = c * sSum k (fun j => u j (x j))

theorem paired_spike_identity {k : Nat} {u : SIdx k → GI → Rat} {c : Rat}
    (h : SeparableKeep k u c) (j : SIdx k) (z : GI) :
    sSum k (fun i => u i z + u i (gneg z)) = c * (u j z + u j (gneg z)) := by
  have h1 := h.keeps (spike k j z)
  have h2 := h.keeps (spike k j (gneg z))
  rw [sSum_on_spike k u h.anchored j z] at h1
  rw [sSum_on_spike k u h.anchored j (gneg z)] at h2
  have hsum : sSum k (fun i => u i (sylvester k (spike k j z) i)) +
      sSum k (fun i => u i (sylvester k (spike k j (gneg z)) i)) =
      sSum k (fun i => u i z + u i (gneg z)) := by
    rw [← sSum_add]
    congr 1; funext i
    rw [sylvester_spike k j z i, sylvester_spike k j (gneg z) i, gneg_gneg]
    cases sSign k i j <;> simp [Q.add_comm]
  calc sSum k (fun i => u i z + u i (gneg z))
    _ = sSum k (fun i => u i (sylvester k (spike k j z) i)) +
        sSum k (fun i => u i (sylvester k (spike k j (gneg z)) i)) := hsum.symm
    _ = c * u j z + c * u j (gneg z) := by rw [h1, h2]
    _ = c * (u j z + u j (gneg z)) := by rat_ring

theorem separable_multiplier_forced {k : Nat} {u : SIdx k → GI → Rat} {c : Rat}
    (h : SeparableKeep k u c) : c = pow2 k := by
  obtain ⟨j0, z0, hpos⟩ := h.nontrivial
  let v := fun j => u j z0 + u j (gneg z0)
  let S := sSum k v
  have hS_each : ∀ j, S = c * v j := fun j => paired_spike_identity h j z0
  have hsum : sSum k (fun _ => S) = sSum k (fun j => c * v j) := by
    congr 1; funext j; exact hS_each j
  rw [sSum_const k S, sSum_smul k c v] at hsum
  have hv_nonneg : ∀ j, 0 ≤ v j := fun j => Q.add_nonneg (h.nonneg j z0) (h.nonneg j (gneg z0))
  have hv0_ge : u j0 z0 ≤ v j0 := by
    rw [Q.le_iff_sub_nonneg]
    have heq : v j0 - u j0 z0 = u j0 (gneg z0) := by dsimp [v]; rat_ring
    rw [heq]; exact h.nonneg j0 (gneg z0)
  have hS_ge_v0 : v j0 ≤ S := term_le_sSum k v hv_nonneg j0
  have hS_pos : 0 < S := by
    have hge : u j0 z0 ≤ S := by
      rw [Q.le_iff_sub_nonneg] at hv0_ge hS_ge_v0 ⊢
      have heq : S - u j0 z0 = (S - v j0) + (v j0 - u j0 z0) := by rat_ring
      rw [heq]; exact Q.add_nonneg hS_ge_v0 hv0_ge
    exact rat_lt_of_lt_of_le hpos hge
  have hcomm : S * pow2 k = S * c := by
    calc S * pow2 k = pow2 k * S := Q.mul_comm _ _
      _ = c * S := hsum
      _ = S * c := Q.mul_comm _ _
  exact (rat_cancel_pos_left hS_pos hcomm).symm

/-- At `N = 4` (`k = 2`), no separable weight-keeping readout has multiplier `c = 2`. -/
theorem n4_c_ne_two {u : SIdx 2 → GI → Rat} {c : Rat} (h : SeparableKeep 2 u c) : c ≠ 2 := by
  rw [separable_multiplier_forced h]
  decide

theorem separable_even_and_equal {k : Nat} (hk : 1 ≤ k) {u : SIdx k → GI → Rat} {c : Rat}
    (h : SeparableKeep k u c) :
    (∀ j z, u j (gneg z) = u j z) ∧ (∀ j z, u j z = u (zeroIdx k) z) := by
  have hc : c = pow2 k := separable_multiplier_forced h
  have heven : ∀ z j, u j (gneg z) = u j z := by
    intro z
    let d : SIdx k → Rat := fun i => u i z - u i (gneg z)
    have hd_eig : ∀ j, sylvesterRat k d j = pow2 k * d j := by
      intro j
      have h1 := h.keeps (spike k j z)
      have h2 := h.keeps (spike k j (gneg z))
      rw [sSum_on_spike k u h.anchored j z, hc] at h1
      rw [sSum_on_spike k u h.anchored j (gneg z), hc] at h2
      have hsub : sSum k (fun i => u i (sylvester k (spike k j z) i)) -
          sSum k (fun i => u i (sylvester k (spike k j (gneg z)) i)) =
          sSum k (fun i => if sSign k i j then -d i else d i) := by
        rw [← sSum_sub]
        congr 1; funext i
        rw [sylvester_spike k j z i, sylvester_spike k j (gneg z) i, gneg_gneg]
        cases sSign k i j <;> dsimp [d] <;> rat_ring
      rw [sylvesterRat_as_signed_sum k d j] at hsub
      calc sylvesterRat k d j
        _ = sSum k (fun i => u i (sylvester k (spike k j z) i)) -
            sSum k (fun i => u i (sylvester k (spike k j (gneg z)) i)) := hsub.symm
        _ = pow2 k * u j z - pow2 k * u j (gneg z) := by rw [h1, h2]
        _ = pow2 k * d j := by dsimp [d]; rat_ring
    have hd_fun : sylvesterRat k d = (fun j => pow2 k * d j) := funext hd_eig
    intro j
    have hsq := sylvesterRat_sq k d j
    have hlin : sylvesterRat k (fun m => pow2 k * d m) j = pow2 k * sylvesterRat k d j := by
      have smul_lem : ∀ (m : Nat) (s : Rat) (g : SIdx m → Rat) (x : SIdx m),
          sylvesterRat m (fun y => s * g y) x = s * sylvesterRat m g x := by
        intro m s
        induction m with
        | zero => intro _ (); rfl
        | succ m ih =>
          intro g ⟨b, x⟩
          simp only [sylvesterRat, ih]
          cases b <;> dsimp <;> rat_ring
      exact smul_lem k (pow2 k) d j
    rw [hd_fun, hlin, hd_eig j] at hsq
    have hzero : (pow2 k * (pow2 k - 1)) * d j = (pow2 k * (pow2 k - 1)) * 0 := by
      rw [Q.mul_zero]
      apply Q.eq_of_sub_eq_zero
      calc (pow2 k * (pow2 k - 1)) * d j - 0
        _ = pow2 k * (pow2 k * d j) - pow2 k * d j := by rat_ring
        _ = pow2 k * d j - pow2 k * d j := by rw [hsq]
        _ = 0 := Q.sub_self _
    have hfac_pos : 0 < pow2 k * (pow2 k - 1) :=
      Q.mul_pos (pow2_pos k) (pow2_sub_one_pos k hk)
    have hdj := rat_cancel_pos_left hfac_pos hzero
    exact (Q.eq_of_sub_eq_zero hdj).symm
  refine ⟨fun j z => heven z j, ?_⟩
  intro j z
  have hj := paired_spike_identity h j z
  have h0 := paired_spike_identity h (zeroIdx k) z
  rw [hc, heven z j] at hj
  rw [hc, heven z (zeroIdx k)] at h0
  have heq : (2 * pow2 k) * u j z = (2 * pow2 k) * u (zeroIdx k) z := by
    have p1 : pow2 k * (u j z + u j z) = (2 * pow2 k) * u j z := by rat_ring
    have p2 : pow2 k * (u (zeroIdx k) z + u (zeroIdx k) z) = (2 * pow2 k) * u (zeroIdx k) z := by rat_ring
    rw [← p1, ← hj, h0, p2]
  exact rat_cancel_pos_left (Q.mul_pos (by decide : (0 : Rat) < 2) (pow2_pos k)) heq

def twoSpike (k : Nat) (a b : GI) : SIdx (k + 1) → GI
  | (false, i) => spike k (zeroIdx k) a i
  | (true, i) => spike k (zeroIdx k) b i

theorem sylvester_twoSpike (k : Nat) (a b : GI) (i : SIdx k) :
    sylvester (k + 1) (twoSpike k a b) (false, i) = gadd a b ∧
    sylvester (k + 1) (twoSpike k a b) (true, i) = gsub a b := by
  have hL : (fun j => twoSpike k a b (false, j)) = spike k (zeroIdx k) a := rfl
  have hR : (fun j => twoSpike k a b (true, j)) = spike k (zeroIdx k) b := rfl
  simp only [sylvester, hL, hR, sylvester_spike k (zeroIdx k), sSign_zero_right k i, if_false]
  exact ⟨rfl, rfl⟩

theorem separable_parallelogram {k : Nat} {u : SIdx (k + 1) → GI → Rat} {c : Rat}
    (h : SeparableKeep (k + 1) u c) (a b : GI) :
    let q := u (zeroIdx (k + 1))
    q (gadd a b) + q (gsub a b) = 2 * (q a + q b) := by
  dsimp only
  have hc := separable_multiplier_forced h
  obtain ⟨_, heq_all⟩ := separable_even_and_equal (by omega) h
  let q := u (zeroIdx (k + 1))
  have hkeep := h.keeps (twoSpike k a b)
  have hLHS : sSum (k + 1) (fun p => u p (sylvester (k + 1) (twoSpike k a b) p)) =
      pow2 k * (q (gadd a b) + q (gsub a b)) := by
    simp only [sSum]
    have h0 : (fun i => u (false, i) (sylvester (k + 1) (twoSpike k a b) (false, i))) =
        (fun _ => q (gadd a b)) := by
      funext i
      rw [(sylvester_twoSpike k a b i).1, heq_all (false, i)]
    have h1 : (fun i => u (true, i) (sylvester (k + 1) (twoSpike k a b) (true, i))) =
        (fun _ => q (gsub a b)) := by
      funext i
      rw [(sylvester_twoSpike k a b i).2, heq_all (true, i)]
    rw [h0, h1, sSum_const k, sSum_const k]
    rat_ring
  have hRHS : sSum (k + 1) (fun p => u p (twoSpike k a b p)) = q a + q b := by
    simp only [sSum, twoSpike]
    have h0 : (fun i => u (false, i) (spike k (zeroIdx k) a i)) =
        (fun i => q (spike k (zeroIdx k) a i)) := by
      funext i; exact heq_all (false, i) _
    have h1 : (fun i => u (true, i) (spike k (zeroIdx k) b i)) =
        (fun i => q (spike k (zeroIdx k) b i)) := by
      funext i; exact heq_all (true, i) _
    rw [h0, h1,
        sSum_on_spike k (fun _ => q) (fun _ => h.anchored (zeroIdx (k + 1))) (zeroIdx k) a,
        sSum_on_spike k (fun _ => q) (fun _ => h.anchored (zeroIdx (k + 1))) (zeroIdx k) b]
  rw [hLHS, hRHS, hc] at hkeep
  apply rat_cancel_pos_left (pow2_pos k)
  calc pow2 k * (q (gadd a b) + q (gsub a b))
    _ = pow2 (k + 1) * (q a + q b) := hkeep
    _ = pow2 k * (2 * (q a + q b)) := by simp only [pow2]; rat_ring

/-! ## 4. Lattice polarization and rational PSD binary quadratic forms -/

def evalQ (A B C : Rat) (z : GI) : Rat :=
  A * Q.ofInt z.1 * Q.ofInt z.1 + 2 * B * Q.ofInt z.1 * Q.ofInt z.2 + C * Q.ofInt z.2 * Q.ofInt z.2

def IsPSD (A B C : Rat) : Prop :=
  0 ≤ A ∧ 0 ≤ C ∧ 0 ≤ A * C - B * B

theorem evalQ_zero (A B C : Rat) : evalQ A B C gzero = 0 := by
  dsimp [evalQ, gzero]
  have z0 : Q.ofInt 0 = 0 := rfl
  rw [z0]
  rat_ring

theorem evalQ_parallelogram (A B C : Rat) (x y : GI) :
    evalQ A B C (gadd x y) + evalQ A B C (gsub x y) = 2 * (evalQ A B C x + evalQ A B C y) := by
  rcases x with ⟨x1, x2⟩
  rcases y with ⟨y1, y2⟩
  have p_sq : ∀ u v : Int,
      Q.ofInt (u + v) * Q.ofInt (u + v) + Q.ofInt (u - v) * Q.ofInt (u - v) =
      2 * (Q.ofInt u * Q.ofInt u + Q.ofInt v * Q.ofInt v) := by
    intro u v
    have hi : (u + v) * (u + v) + (u - v) * (u - v) = (u * u + v * v) + (u * u + v * v) := by int_ring
    rw [← rat_ofInt_mul, ← rat_ofInt_mul, ← rat_ofInt_add, hi, rat_ofInt_add, rat_ofInt_add,
      rat_ofInt_mul, rat_ofInt_mul, Q.two_mul]
  have p_bi :
      Q.ofInt (x1 + y1) * Q.ofInt (x2 + y2) + Q.ofInt (x1 - y1) * Q.ofInt (x2 - y2) =
      2 * (Q.ofInt x1 * Q.ofInt x2 + Q.ofInt y1 * Q.ofInt y2) := by
    have hi : (x1 + y1) * (x2 + y2) + (x1 - y1) * (x2 - y2) =
        (x1 * x2 + y1 * y2) + (x1 * x2 + y1 * y2) := by int_ring
    rw [← rat_ofInt_mul, ← rat_ofInt_mul, ← rat_ofInt_add, hi, rat_ofInt_add, rat_ofInt_add,
      rat_ofInt_mul, rat_ofInt_mul, Q.two_mul]
  dsimp [evalQ, gadd, gsub]
  have lhs_grp :
      A * Q.ofInt (x1 + y1) * Q.ofInt (x1 + y1) + 2 * B * Q.ofInt (x1 + y1) * Q.ofInt (x2 + y2) +
        C * Q.ofInt (x2 + y2) * Q.ofInt (x2 + y2) +
      (A * Q.ofInt (x1 - y1) * Q.ofInt (x1 - y1) + 2 * B * Q.ofInt (x1 - y1) * Q.ofInt (x2 - y2) +
        C * Q.ofInt (x2 - y2) * Q.ofInt (x2 - y2)) =
      A * (Q.ofInt (x1 + y1) * Q.ofInt (x1 + y1) + Q.ofInt (x1 - y1) * Q.ofInt (x1 - y1)) +
      (2 * B) * (Q.ofInt (x1 + y1) * Q.ofInt (x2 + y2) + Q.ofInt (x1 - y1) * Q.ofInt (x2 - y2)) +
      C * (Q.ofInt (x2 + y2) * Q.ofInt (x2 + y2) + Q.ofInt (x2 - y2) * Q.ofInt (x2 - y2)) := by
    q_expand; ac_rfl
  rw [lhs_grp, p_sq x1 y1, p_bi, p_sq x2 y2]
  q_expand; ac_rfl

theorem parallelogram_even {q : GI → Rat} (hq0 : q gzero = 0)
    (hp : ∀ x y, q (gadd x y) + q (gsub x y) = 2 * (q x + q y)) (y : GI) :
    q (gneg y) = q y := by
  have h := hp gzero y
  have e1 : gadd gzero y = y := by cases y; simp [gadd, gzero]
  have e2 : gsub gzero y = gneg y := by cases y; simp [gsub, gneg, gzero]
  rw [e1, e2, hq0] at h
  apply Q.eq_of_sub_eq_zero
  calc q (gneg y) - q y
    _ = (q y + q (gneg y)) - 2 * (0 + q y) := by rat_ring
    _ = 2 * (0 + q y) - 2 * (0 + q y) := by rw [h]
    _ = 0 := Q.sub_self _

theorem parallelogram_double {q : GI → Rat} (hq0 : q gzero = 0)
    (hp : ∀ x y, q (gadd x y) + q (gsub x y) = 2 * (q x + q y)) (x : GI) :
    q (gadd x x) = 4 * q x := by
  have h := hp x x
  have e2 : gsub x x = gzero := by cases x; simp [gsub, gzero]
  rw [e2, hq0, Q.add_zero] at h
  have e4 : (2 : Rat) * (q x + q x) = 4 * q x := by
    have h4 : (4 : Rat) = 2 * 2 := rfl
    rw [h4]; rat_ring
  rw [← e4]; exact h

def polarD (q : GI → Rat) (x y : GI) : Rat := q (gadd x y) - q (gsub x y)

theorem polarD_symm {q : GI → Rat} (hq0 : q gzero = 0)
    (hp : ∀ x y, q (gadd x y) + q (gsub x y) = 2 * (q x + q y)) (x y : GI) :
    polarD q x y = polarD q y x := by
  dsimp [polarD]
  have e1 : gadd x y = gadd y x := by cases x; cases y; simp [gadd]; constructor <;> omega
  have e2 : gsub x y = gneg (gsub y x) := by cases x; cases y; simp [gsub, gneg]; constructor <;> omega
  rw [e1, e2, parallelogram_even hq0 hp]

theorem polarD_neg_left {q : GI → Rat} (hq0 : q gzero = 0)
    (hp : ∀ x y, q (gadd x y) + q (gsub x y) = 2 * (q x + q y)) (x y : GI) :
    polarD q (gneg x) y = -polarD q x y := by
  dsimp [polarD]
  have e1 : gadd (gneg x) y = gneg (gsub x y) := by cases x; cases y; simp [gadd, gsub, gneg]; constructor <;> omega
  have e2 : gsub (gneg x) y = gneg (gadd x y) := by cases x; cases y; simp [gadd, gsub, gneg]; constructor <;> omega
  rw [e1, e2, parallelogram_even hq0 hp, parallelogram_even hq0 hp]
  rat_ring

theorem polarD_add_left {q : GI → Rat} (hq0 : q gzero = 0)
    (hp : ∀ x y, q (gadd x y) + q (gsub x y) = 2 * (q x + q y)) (x t y : GI) :
    polarD q (gadd x t) y = polarD q x y + polarD q t y := by
  have mid : ∀ u v : GI, polarD q (gadd u v) y + polarD q (gsub u v) y = 2 * polarD q u y := by
    intro u v
    have h1 := hp (gadd u y) v
    have h2 := hp (gsub u y) v
    have a1 : gadd (gadd u y) v = gadd (gadd u v) y := by cases u; cases v; cases y; simp [gadd]; constructor <;> omega
    have a2 : gsub (gadd u y) v = gadd (gsub u v) y := by cases u; cases v; cases y; simp [gadd, gsub]; constructor <;> omega
    have b1 : gadd (gsub u y) v = gsub (gadd u v) y := by cases u; cases v; cases y; simp [gadd, gsub]; constructor <;> omega
    have b2 : gsub (gsub u y) v = gsub (gsub u v) y := by cases u; cases v; cases y; simp [gsub]; constructor <;> omega
    rw [a1, a2] at h1
    rw [b1, b2] at h2
    dsimp [polarD]
    apply Q.eq_of_sub_eq_zero
    calc (q (gadd (gadd u v) y) - q (gsub (gadd u v) y) +
          (q (gadd (gsub u v) y) - q (gsub (gsub u v) y))) -
          2 * (q (gadd u y) - q (gsub u y))
      _ = (q (gadd (gadd u v) y) + q (gadd (gsub u v) y)) -
          (q (gsub (gadd u v) y) + q (gsub (gsub u v) y)) -
          2 * (q (gadd u y) - q (gsub u y)) := by rat_ring
      _ = 2 * (q (gadd u y) + q v) - 2 * (q (gsub u y) + q v) -
          2 * (q (gadd u y) - q (gsub u y)) := by rw [h1, h2]
      _ = 0 := by rat_ring
  have m1 := mid x t
  have m2 := mid t x
  have eg : gadd t x = gadd x t := by cases x; cases t; simp [gadd]; constructor <;> omega
  have es : gsub t x = gneg (gsub x t) := by cases x; cases t; simp [gsub, gneg]; constructor <;> omega
  rw [eg, es, polarD_neg_left hq0 hp] at m2
  apply rat_cancel_pos_left (by decide : (0 : Rat) < 2)
  calc 2 * polarD q (gadd x t) y
    _ = (polarD q (gadd x t) y + polarD q (gsub x t) y) +
        (polarD q (gadd x t) y + -polarD q (gsub x t) y) := by rat_ring
    _ = 2 * polarD q x y + 2 * polarD q t y := by rw [m1, m2]
    _ = 2 * (polarD q x y + polarD q t y) := by rat_ring

theorem polarD_scale_nat {q : GI → Rat} (hq0 : q gzero = 0)
    (hp : ∀ x y, q (gadd x y) + q (gsub x y) = 2 * (q x + q y)) :
    (n : Nat) → (x y : GI) → polarD q (gscale (Int.ofNat n) x) y = Q.ofInt (Int.ofNat n) * polarD q x y
  | 0, x, y => by
    have e0 : gscale 0 x = gzero := by cases x; simp [gscale, gzero]
    change polarD q (gscale 0 x) y = Q.ofInt 0 * polarD q x y
    rw [e0]
    dsimp [polarD]
    have a1 : gadd gzero y = y := by cases y; simp [gadd, gzero]
    have a2 : gsub gzero y = gneg y := by cases y; simp [gsub, gneg, gzero]
    rw [a1, a2, parallelogram_even hq0 hp, Q.sub_self]
    have z0 : Q.ofInt 0 = 0 := rfl
    rw [z0, Q.zero_mul]
  | n + 1, x, y => by
    have en : Int.ofNat (n + 1) = Int.ofNat n + 1 := rfl
    have es : gscale (Int.ofNat (n + 1)) x = gadd (gscale (Int.ofNat n) x) x := by
      rw [en]; cases x; simp only [gscale, gadd, Prod.mk.injEq]; constructor <;> int_ring
    rw [es, polarD_add_left hq0 hp, polarD_scale_nat hq0 hp n x y, en, rat_ofInt_add]
    have e1 : Q.ofInt 1 = 1 := rfl
    rw [e1]; rat_ring

theorem polarD_scale_int {q : GI → Rat} (hq0 : q gzero = 0)
    (hp : ∀ x y, q (gadd x y) + q (gsub x y) = 2 * (q x + q y)) (m : Int) (x y : GI) :
    polarD q (gscale m x) y = Q.ofInt m * polarD q x y := by
  if hm : 0 ≤ m then
    have hn : m = Int.ofNat m.toNat := (Int.toNat_of_nonneg hm).symm
    rw [hn]; exact polarD_scale_nat hq0 hp m.toNat x y
  else
    have hpos : 0 ≤ -m := by omega
    have hn : -m = Int.ofNat (-m).toNat := (Int.toNat_of_nonneg hpos).symm
    have eg : gscale m x = gneg (gscale (-m) x) := by
      cases x; simp only [gscale, gneg, Prod.mk.injEq]; constructor <;> int_ring
    rw [eg, polarD_neg_left hq0 hp, hn, polarD_scale_nat hq0 hp (-m).toNat x y, ← hn, rat_ofInt_neg]
    rat_ring

theorem parallelogram_iff_quadratic (q : GI → Rat) :
    (q gzero = 0 ∧ ∀ x y, q (gadd x y) + q (gsub x y) = 2 * (q x + q y)) ↔
    ∃ A B C : Rat, ∀ z, q z = evalQ A B C z := by
  constructor
  · rintro ⟨hq0, hp⟩
    let A := q gone
    let C := q gi
    let B := (q (gadd gone gi) - A - C) / 2
    refine ⟨A, B, C, fun z => ?_⟩
    have hdiag : ∀ w, polarD q w w = 4 * q w := by
      intro w
      dsimp [polarD]
      have ew : gsub w w = gzero := by cases w; simp [gsub, gzero]
      rw [ew, hq0, Q.sub_eq_add_neg, Q.neg_zero, Q.add_zero]
      exact parallelogram_double hq0 hp w
    have hD11 : polarD q gone gone = 4 * A := hdiag gone
    have hD22 : polarD q gi gi = 4 * C := hdiag gi
    have hD12 : polarD q gone gi = 4 * B := by
      have hp12 := hp gone gi
      dsimp [polarD, B, A, C]
      have h2ne : (2 : Rat) ≠ 0 := by decide
      have h4 : (4 : Rat) * ((q (gadd gone gi) - q gone - q gi) / 2) =
          2 * (q (gadd gone gi) - q gone - q gi) := by
        have e4 : (4 : Rat) = 2 * 2 := rfl
        rw [e4, Q.mul_assoc, Q.mul_div_cancel h2ne]
      rw [h4]
      apply Q.eq_of_sub_eq_zero
      calc (q (gadd gone gi) - q (gsub gone gi)) - 2 * (q (gadd gone gi) - q gone - q gi)
        _ = 2 * (q gone + q gi) - (q (gadd gone gi) + q (gsub gone gi)) := by rat_ring
        _ = 2 * (q gone + q gi) - 2 * (q gone + q gi) := by rw [hp12]
        _ = 0 := Q.sub_self _
    have hz : polarD q z z = 4 * evalQ A B C z := by
      conv => lhs; arg 2; rw [gi_basis_decomp z]
      rw [polarD_add_left hq0 hp, polarD_scale_int hq0 hp, polarD_scale_int hq0 hp]
      rw [polarD_symm hq0 hp gone z, polarD_symm hq0 hp gi z]
      conv => lhs; arg 1; arg 2; arg 2; rw [gi_basis_decomp z]
      conv => lhs; arg 2; arg 2; arg 2; rw [gi_basis_decomp z]
      rw [polarD_add_left hq0 hp, polarD_add_left hq0 hp]
      rw [polarD_scale_int hq0 hp, polarD_scale_int hq0 hp,
          polarD_scale_int hq0 hp, polarD_scale_int hq0 hp]
      rw [polarD_symm hq0 hp gone gone, polarD_symm hq0 hp gi gone,
          polarD_symm hq0 hp gi gi, hD11, hD12, hD22]
      dsimp [evalQ]
      have e4 : (4 : Rat) = 2 + 2 := rfl
      rw [e4]; q_expand; ac_rfl
    rw [hdiag z] at hz
    exact rat_cancel_pos_left (by decide : (0 : Rat) < 4) hz
  · rintro ⟨A, B, C, hq⟩
    have hfn : q = evalQ A B C := funext hq
    rw [hfn]
    exact ⟨evalQ_zero A B C, evalQ_parallelogram A B C⟩

/-- PSD equivalence over `Rat`, checked on integer lattice points with zero reals or limits. -/
theorem nonneg_quadratic_iff_psd (A B C : Rat) :
    (∀ z : GI, 0 ≤ evalQ A B C z) ↔ IsPSD A B C := by
  constructor
  · intro hnn
    have hA : 0 ≤ A := by
      have h := hnn gone
      have e : evalQ A B C gone = A := by
        dsimp [evalQ, gone]
        have o1 : Q.ofInt 1 = 1 := rfl
        have o0 : Q.ofInt 0 = 0 := rfl
        rw [o1, o0]; rat_ring
      rwa [e] at h
    have hC : 0 ≤ C := by
      have h := hnn gi
      have e : evalQ A B C gi = C := by
        dsimp [evalQ, gi]
        have o1 : Q.ofInt 1 = 1 := rfl
        have o0 : Q.ofInt 0 = 0 := rfl
        rw [o1, o0]; rat_ring
      rwa [e] at h
    refine ⟨hA, hC, ?_⟩
    by_cases hA0 : A = 0
    · by_cases hC0 : C = 0
      · have h1 := hnn (1, 1)
        have h2 := hnn (1, -1)
        have e1 : evalQ A B C (1, 1) = 2 * B := by
          rw [hA0, hC0]; dsimp [evalQ]
          have o1 : Q.ofInt 1 = 1 := rfl
          rw [o1]; rat_ring
        have e2 : evalQ A B C (1, -1) = -(2 * B) := by
          rw [hA0, hC0]; dsimp [evalQ]
          have o1 : Q.ofInt 1 = 1 := rfl
          have om1 : Q.ofInt (-1) = -1 := rat_ofInt_neg 1
          rw [o1, om1]; rat_ring
        rw [e1] at h1
        rw [e2] at h2
        have h2B0 : 2 * B = 0 := by
          apply rat_eq_zero_of_antisymm h1
          rw [Q.le_iff_sub_nonneg, Q.sub_eq_add_neg, Q.zero_add]; exact h2
        have hB0 : B = 0 := rat_cancel_pos_left (by decide : (0 : Rat) < 2) (by rw [h2B0, Q.mul_zero])
        rw [hA0, hC0, hB0]
        have z0 : (0 : Rat) * 0 - 0 * 0 = 0 := by rat_ring
        rw [z0]; exact rat_ofInt_nonneg (Int.le_refl 0)
      · have hCpos : 0 < C := Q.pos_of_nonneg_of_ne_zero hC hC0
        induction B using Quotient.ind with
        | _ rb =>
          induction C using Quotient.ind with
          | _ rc =>
            let d : Int := rb.den * rc.den
            have hd_pos : 0 < d := Int.mul_pos rb.den_pos rc.den_pos
            let mB : Int := rb.num * rc.den
            let mC : Int := rc.num * rb.den
            have hmB : Q.ofInt d * Q.mk rb = Q.ofInt mB := by
              apply Quotient.sound
              change (d * rb.num) * 1 = mB * (1 * rb.den)
              dsimp [mB, d]; int_ring
            have hmC : Q.ofInt d * Q.mk rc = Q.ofInt mC := by
              apply Quotient.sound
              change (d * rc.num) * 1 = mC * (1 * rc.den)
              dsimp [mB, mC, d]; int_ring
            let x0 : Int := -(mC + 1)
            let y0 : Int := 2 * mB
            have hpt2 := hnn (x0, y0)
            have heval : Q.ofInt d * evalQ 0 (Q.mk rb) (Q.mk rc) (x0, y0) =
                Q.ofInt (-4 * (mB * mB)) := by
              dsimp [evalQ]
              have lhs_eq : Q.ofInt d * (0 * Q.ofInt x0 * Q.ofInt x0 +
                  2 * Q.mk rb * Q.ofInt x0 * Q.ofInt y0 +
                  Q.mk rc * Q.ofInt y0 * Q.ofInt y0) =
                  Q.ofInt 2 * (Q.ofInt d * Q.mk rb) * Q.ofInt x0 * Q.ofInt y0 +
                  (Q.ofInt d * Q.mk rc) * Q.ofInt y0 * Q.ofInt y0 := by
                change Q.ofInt d * (0 * Q.ofInt x0 * Q.ofInt x0 +
                  Q.ofInt 2 * Q.mk rb * Q.ofInt x0 * Q.ofInt y0 +
                  Q.mk rc * Q.ofInt y0 * Q.ofInt y0) = _
                q_expand; ac_rfl
              rw [lhs_eq, hmB, hmC, ← rat_ofInt_mul, ← rat_ofInt_mul, ← rat_ofInt_mul,
                ← rat_ofInt_mul, ← rat_ofInt_mul, ← rat_ofInt_add]
              apply congrArg Q.ofInt
              dsimp [x0, y0]
              have h4 : (-4 : Int) * (mB * mB) = -((mB * mB + mB * mB) + (mB * mB + mB * mB)) := by omega
              have h2y : 2 * mB = mB + mB := Int.two_mul _
              have h2t : (2 : Int) * mB * -(mC + 1) = -((mB + mB) * (mC + 1)) := by
                rw [h2y, Int.mul_neg]
              rw [h4, h2t, h2y]
              int_ring
            rw [hA0] at hpt2 ⊢
            have hge0 : (0 : Rat) ≤ Q.ofInt (-4 * (mB * mB)) := by
              rw [← heval]
              exact Q.mul_nonneg (rat_ofInt_nonneg (Int.le_of_lt hd_pos)) hpt2
            change 0 * 1 ≤ (-4 * (mB * mB)) * 1 at hge0
            have hmB_sq := int_sq_nonneg mB
            have hmB0 : mB = 0 := by
              if hz : mB = 0 then exact hz
              else have := int_sq_pos hz; omega
            have hrb0 : rb.num = 0 := by
              have hrc_pos := rc.den_pos
              dsimp [mB] at hmB0
              exact (int_mul_eq_zero hmB0).resolve_right (by omega)
            have hB0 : Q.mk rb = 0 := (Q.mk_eq_zero_iff rb).mpr hrb0
            change 0 ≤ 0 * Q.mk rc - Q.mk rb * Q.mk rb
            rw [hB0]
            have z0 : (0 : Rat) * Q.mk rc - 0 * 0 = 0 := by rat_ring
            rw [z0]; exact rat_ofInt_nonneg (Int.le_refl 0)
    · have hApos : 0 < A := Q.pos_of_nonneg_of_ne_zero hA hA0
      induction A using Quotient.ind with
      | _ ra =>
        induction B using Quotient.ind with
        | _ rb =>
          induction C using Quotient.ind with
          | _ rc =>
            let d : Int := ra.den * rb.den * rc.den
            have hd_pos : 0 < d := Int.mul_pos (Int.mul_pos ra.den_pos rb.den_pos) rc.den_pos
            let mA : Int := ra.num * rb.den * rc.den
            let mB : Int := rb.num * ra.den * rc.den
            have hmA : Q.ofInt mA = Q.ofInt d * Q.mk ra := by
              apply Quotient.sound
              change mA * (1 * ra.den) = (d * ra.num) * 1
              dsimp [mA, d]; int_ring
            have hmB : Q.ofInt mB = Q.ofInt d * Q.mk rb := by
              apply Quotient.sound
              change mB * (1 * rb.den) = (d * rb.num) * 1
              dsimp [mB, d]; int_ring
            have hpt := hnn (-mB, mA)
            have heval : evalQ (Q.mk ra) (Q.mk rb) (Q.mk rc) (-mB, mA) =
                (Q.ofInt d * Q.ofInt d * Q.mk ra) * (Q.mk ra * Q.mk rc - Q.mk rb * Q.mk rb) := by
              dsimp [evalQ]
              rw [rat_ofInt_neg, hmA, hmB]
              generalize Q.ofInt d = qd
              generalize Q.mk ra = qa
              generalize Q.mk rb = qb
              generalize Q.mk rc = qc
              have t1 : qa * -(qd * qb) * -(qd * qb) = (qd * qd * qa) * (qb * qb) := by q_expand; ac_rfl
              have t2 : 2 * qb * -(qd * qb) * (qd * qa) =
                  -((qd * qd * qa) * (qb * qb) + (qd * qd * qa) * (qb * qb)) := by q_expand; ac_rfl
              have t3 : qc * (qd * qa) * (qd * qa) = (qd * qd * qa) * (qa * qc) := by ac_rfl
              rw [t1, t2, t3]
              generalize qd * qd * qa = F
              generalize qb * qb = B2
              generalize qa * qc = AC
              rat_ring
            rw [heval] at hpt
            have hfac : 0 < Q.ofInt d * Q.ofInt d * Q.mk ra :=
              Q.mul_pos (Q.mul_pos (rat_ofInt_pos hd_pos) (rat_ofInt_pos hd_pos)) hApos
            exact rat_nonneg_of_pos_mul hfac hpt
  · rintro ⟨hA, hC, hdet⟩ z
    by_cases hA0 : A = 0
    · have hBsq_le : B * B ≤ 0 := by
        rw [hA0, Q.zero_mul] at hdet
        rw [Q.le_iff_sub_nonneg]
        exact hdet
      have hB0_sq : B * B = 0 := rat_eq_zero_of_antisymm (rat_square_nonnegative B) hBsq_le
      have hB0 : B = 0 := by
        rcases Q.mul_eq_zero.mp hB0_sq with h | h <;> exact h
      rw [hA0, hB0]
      have e : evalQ 0 0 C z = C * (Q.ofInt z.2 * Q.ofInt z.2) := by dsimp [evalQ]; rat_ring
      rw [e]
      exact Q.mul_nonneg hC (rat_square_nonnegative _)
    · have hApos : 0 < A := Q.pos_of_nonneg_of_ne_zero hA hA0
      apply rat_nonneg_of_pos_mul hApos
      have hsos : A * evalQ A B C z =
          (A * Q.ofInt z.1 + B * Q.ofInt z.2) * (A * Q.ofInt z.1 + B * Q.ofInt z.2) +
          (A * C - B * B) * (Q.ofInt z.2 * Q.ofInt z.2) := by
        dsimp [evalQ]; rat_ring
      rw [hsos]
      exact Q.add_nonneg (rat_square_nonnegative _) (Q.mul_nonneg hdet (rat_square_nonnegative _))

theorem sylvester_keeps_common_parallelogram :
    (k : Nat) → (q : GI → Rat) →
    (hp : ∀ x y, q (gadd x y) + q (gsub x y) = 2 * (q x + q y)) →
    (x : SIdx k → GI) →
    sSum k (fun i => q (sylvester k x i)) = pow2 k * sSum k (fun j => q (x j))
  | 0, q, _, x => by simp only [sSum, sylvester, pow2]; rat_ring
  | k + 1, q, hp, x => by
    simp only [sSum, sylvester, pow2]
    let u := sylvester k (fun j => x (false, j))
    let v := sylvester k (fun j => x (true, j))
    have hsum : sSum k (fun i => q (gadd (u i) (v i))) + sSum k (fun i => q (gsub (u i) (v i))) =
        2 * (sSum k (fun i => q (u i)) + sSum k (fun i => q (v i))) := by
      rw [← sSum_add]
      have hpt : (fun i => q (gadd (u i) (v i)) + q (gsub (u i) (v i))) =
          (fun i => 2 * (q (u i) + q (v i))) := funext (fun i => hp (u i) (v i))
      rw [hpt, sSum_smul k 2, sSum_add]
    calc sSum k (fun i => q (gadd (u i) (v i))) + sSum k (fun i => q (gsub (u i) (v i)))
      _ = 2 * (sSum k (fun i => q (u i)) + sSum k (fun i => q (v i))) := hsum
      _ = 2 * (pow2 k * sSum k (fun j => q (x (false, j))) +
               pow2 k * sSum k (fun j => q (x (true, j)))) := by
          rw [sylvester_keeps_common_parallelogram k q hp (fun j => x (false, j)),
              sylvester_keeps_common_parallelogram k q hp (fun j => x (true, j))]
      _ = (2 * pow2 k) * (sSum k (fun j => q (x (false, j))) +
                          sSum k (fun j => q (x (true, j)))) := by rat_ring

/-- Full Sylvester Hadamard classification (`k ≥ 1`, covering `N = 2, 4, 8, ...`):
separable weight-keeping holds iff `c = 2^k` and every sector map equals one nonzero rational PSD
binary quadratic form `A m^2 + 2 B m n + C n^2`. -/
theorem separable_sylvester_iff_psd {k : Nat} (hk : 1 ≤ k) (u : SIdx k → GI → Rat) (c : Rat) :
    SeparableKeep k u c ↔
    (c = pow2 k ∧ ∃ A B C : Rat, IsPSD A B C ∧ (A ≠ 0 ∨ C ≠ 0) ∧ ∀ j z, u j z = evalQ A B C z) := by
  constructor
  · intro h
    cases k with
    | zero => exact False.elim (Nat.not_succ_le_zero 0 hk)
    | succ m =>
      have hc := separable_multiplier_forced h
      obtain ⟨_, heq_all⟩ := separable_even_and_equal (by omega) h
      let q := u (zeroIdx (m + 1))
      have hpar : ∀ a b, q (gadd a b) + q (gsub a b) = 2 * (q a + q b) :=
        separable_parallelogram h
      obtain ⟨A, B, C, hq⟩ := (parallelogram_iff_quadratic q).mp ⟨h.anchored _, hpar⟩
      have hpsd : IsPSD A B C := (nonneg_quadratic_iff_psd A B C).mp (fun z => by
        rw [← hq z]; exact h.nonneg _ z)
      have hnz : A ≠ 0 ∨ C ≠ 0 := by
        by_cases hA : A = 0
        · by_cases hC : C = 0
          · exfalso
            have hdet := hpsd.2.2
            rw [hA, Q.zero_mul] at hdet
            have hB0_sq : B * B = 0 := rat_eq_zero_of_antisymm (rat_square_nonnegative B)
              ((Q.le_iff_sub_nonneg _ _).mpr hdet)
            have hB0 : B = 0 := by rcases Q.mul_eq_zero.mp hB0_sq with hb | hb <;> exact hb
            obtain ⟨j0, z0, hpos⟩ := h.nontrivial
            dsimp only [q] at hq
            rw [heq_all j0 z0, hq z0, hA, hB0, hC] at hpos
            have ez : evalQ 0 0 0 z0 = 0 := by dsimp [evalQ]; rat_ring
            rw [ez] at hpos
            exact Q.ne_of_gt hpos rfl
          · exact Or.inr hC
        · exact Or.inl hA
      exact ⟨hc, A, B, C, hpsd, hnz, fun j z => (heq_all j z).trans (hq z)⟩
  · rintro ⟨rfl, A, B, C, hpsd, hnz, hu⟩
    have hnn := (nonneg_quadratic_iff_psd A B C).mpr hpsd
    have hfn : u = (fun _ z => evalQ A B C z) := funext (fun j => funext (fun z => hu j z))
    rw [hfn]
    refine ⟨fun _ => evalQ_zero A B C, fun _ z => hnn z, ?_,
      sylvester_keeps_common_parallelogram k (evalQ A B C) (evalQ_parallelogram A B C)⟩
    rcases hnz with hA | hC
    · refine ⟨zeroIdx k, gone, ?_⟩
      have e : evalQ A B C gone = A := by
        dsimp [evalQ, gone]
        have o1 : Q.ofInt 1 = 1 := rfl
        have o0 : Q.ofInt 0 = 0 := rfl
        rw [o1, o0]; rat_ring
      rw [e]; exact Q.pos_of_nonneg_of_ne_zero hpsd.1 hA
    · refine ⟨zeroIdx k, gi, ?_⟩
      have e : evalQ A B C gi = C := by
        dsimp [evalQ, gi]
        have o1 : Q.ofInt 1 = 1 := rfl
        have o0 : Q.ofInt 0 = 0 := rfl
        rw [o1, o0]; rat_ring
      rw [e]; exact Q.pos_of_nonneg_of_ne_zero hpsd.2.1 hC

/-! ## 5. Quarter-turn invariance term, finite-test non-forcing, and cyclic `C_4` mixing -/

/-- Quarter-turn invariance `q(i z) = q(z)` holds on `evalQ A B C` iff `A = C` and `B = 0`. -/
theorem quarter_turn_iff_isotropic (A B C : Rat) :
    (∀ z : GI, evalQ A B C (gturn z) = evalQ A B C z) ↔ (A = C ∧ B = 0) := by
  constructor
  · intro h
    have h1 := h gone
    have e1 : evalQ A B C (gturn gone) = C := by
      dsimp [evalQ, gturn, gone]
      have o0 : Q.ofInt 0 = 0 := rfl
      have o1 : Q.ofInt 1 = 1 := rfl
      rw [o0, o1]; rat_ring
    have e2 : evalQ A B C gone = A := by
      dsimp [evalQ, gone]
      have o0 : Q.ofInt 0 = 0 := rfl
      have o1 : Q.ofInt 1 = 1 := rfl
      rw [o0, o1]; rat_ring
    rw [e1, e2] at h1
    have hAC : A = C := h1.symm
    have h2 := h (1, 1)
    have e3 : evalQ A B C (gturn (1, 1)) = A - 2 * B + C := by
      dsimp [evalQ, gturn]
      have om1 : Q.ofInt (-1) = -1 := rat_ofInt_neg 1
      have o1 : Q.ofInt 1 = 1 := rfl
      rw [om1, o1]; rat_ring
    have e4 : evalQ A B C (1, 1) = A + 2 * B + C := by
      dsimp [evalQ]
      have o1 : Q.ofInt 1 = 1 := rfl
      rw [o1]; rat_ring
    rw [e3, e4] at h2
    have h4B : (4 : Rat) * B = 4 * 0 := by
      rw [Q.mul_zero]
      apply Q.eq_of_sub_eq_zero
      have f4 : (4 : Rat) = 2 + 2 := rfl
      calc (4 : Rat) * B - 0
        _ = (A + 2 * B + C) - (A - 2 * B + C) := by rw [f4]; rat_ring
        _ = (A + 2 * B + C) - (A + 2 * B + C) := by rw [h2]
        _ = 0 := Q.sub_self _
    exact ⟨hAC, rat_cancel_pos_left (by decide : (0 : Rat) < 4) h4B⟩
  · rintro ⟨rfl, rfl⟩ z
    rcases z with ⟨m, n⟩
    dsimp [evalQ, gturn]
    rw [rat_ofInt_neg]
    rat_ring

/-- Rank-one `q(m, n) = m^2` and anisotropic `q(m, n) = 2 m^2 + 2 m n + n^2` both keep weight
under `H_{2^k}` for every `k ≥ 1`, while violating quarter-turn invariance. -/
theorem anisotropic_witnesses_keep_weight (k : Nat) (hk : 1 ≤ k) :
    SeparableKeep k (fun _ => evalQ 1 0 0) (pow2 k) ∧
    evalQ 1 0 0 (gturn gone) ≠ evalQ 1 0 0 gone ∧
    SeparableKeep k (fun _ => evalQ 2 1 1) (pow2 k) ∧
    evalQ 2 1 1 (gturn gone) ≠ evalQ 2 1 1 gone := by
  have p1 : IsPSD 1 0 0 := ⟨by decide, by decide, by decide⟩
  have p2 : IsPSD 2 1 1 := ⟨by decide, by decide, by decide⟩
  refine ⟨(separable_sylvester_iff_psd hk _ _).mpr ⟨rfl, 1, 0, 0, p1, Or.inl (by decide), fun _ _ => rfl⟩,
    by decide,
    (separable_sylvester_iff_psd hk _ _).mpr ⟨rfl, 2, 1, 1, p2, Or.inl (by decide), fun _ _ => rfl⟩,
    by decide⟩

/-- Norm-squared integer energy `m^2 + n^2` on `GI`. -/
def gEnergy (z : GI) : Nat := (z.1 * z.1 + z.2 * z.2).toNat

def pairMaxEnergy : List (GI × GI) → Nat
  | [] => 1
  | (a, b) :: rest =>
    let cur := 2 * (gEnergy a + gEnergy b) + 1
    let r := pairMaxEnergy rest
    if cur < r then r else cur

theorem gEnergy_pos_of_coord_ge {z : GI} {B : Nat} (h : B ≤ z.1.natAbs) : B * B ≤ gEnergy z := by
  dsimp [gEnergy]
  have h1 : (B : Int) ≤ z.1.natAbs := Int.ofNat_le.mpr h
  have hsq1 : (B : Int) * (B : Int) ≤ (z.1.natAbs : Int) * (z.1.natAbs : Int) :=
    Int.mul_le_mul h1 h1 (by omega) (by omega)
  have hnat : (z.1.natAbs : Int) * (z.1.natAbs : Int) = z.1 * z.1 := by
    rcases Int.natAbs_eq z.1 with hz | hz
    · rw [← hz]
    · calc (z.1.natAbs : Int) * (z.1.natAbs : Int)
        _ = (-(z.1.natAbs : Int)) * (-(z.1.natAbs : Int)) := by int_ring
        _ = z.1 * z.1 := by rw [← hz]
  rw [hnat] at hsq1
  have h2 := int_sq_nonneg z.2
  have hsum : 0 ≤ z.1 * z.1 + z.2 * z.2 := Int.add_nonneg (int_sq_nonneg z.1) h2
  have hle : (B * B : Int) ≤ z.1 * z.1 + z.2 * z.2 := by omega
  have hto : ((z.1 * z.1 + z.2 * z.2).toNat : Int) = z.1 * z.1 + z.2 * z.2 := Int.toNat_of_nonneg hsum
  omega

theorem pairMaxEnergy_ge (L : List (GI × GI)) (p : GI × GI) (hp : p ∈ L) :
    2 * (gEnergy p.1 + gEnergy p.2) ≤ pairMaxEnergy L := by
  induction L with
  | nil => cases hp
  | cons hd tl ih =>
    unfold pairMaxEnergy
    dsimp only
    rcases List.mem_cons.mp hp with rfl | htl
    · split <;> omega
    · have := ih htl
      split <;> omega

/-- No finite test list of `(a, b)` pairs forces `m^2 + n^2`: for any finite list `T`, an explicit
anchored nonnegative readout `q_T` satisfies `q_T(a + b) + q_T(a - b) = 2 (q_T(a) + q_T(b))` on all
`(a, b) ∈ T` and agrees with `m^2 + n^2` at `(1, 0)` and `(0, 1)`, yet disagrees outside `T`. -/
theorem no_finite_pair_list_forces_square (T : List (GI × GI)) :
    let M := pairMaxEnergy T
    let qSq : GI → Rat := evalQ 1 0 1
    let qPert : GI → Rat := fun z => if gEnergy z ≤ M then qSq z else 2 * qSq z
    qPert gzero = 0 ∧
    (∀ z, 0 ≤ qPert z) ∧
    qPert gone = qSq gone ∧
    qPert gi = qSq gi ∧
    (∀ p ∈ T, qPert (gadd p.1 p.2) + qPert (gsub p.1 p.2) = 2 * (qPert p.1 + qPert p.2)) ∧
    qPert ((M + 1 : Nat), 0) ≠ qSq ((M + 1 : Nat), 0) := by
  intro M qSq qPert
  have hM_ge1 : 1 ≤ M := by
    cases T with
    | nil => decide
    | cons hd tl =>
      dsimp [M]
      unfold pairMaxEnergy
      dsimp only
      split <;> omega
  have hSq_nn : ∀ z, 0 ≤ qSq z := (nonneg_quadratic_iff_psd 1 0 1).mpr ⟨by decide, by decide, by decide⟩
  have hEnergy_add_sub : ∀ a b : GI,
      gEnergy a ≤ 2 * (gEnergy a + gEnergy b) ∧
      gEnergy b ≤ 2 * (gEnergy a + gEnergy b) ∧
      gEnergy (gadd a b) ≤ 2 * (gEnergy a + gEnergy b) ∧
      gEnergy (gsub a b) ≤ 2 * (gEnergy a + gEnergy b) := by
    intro ⟨a1, a2⟩ ⟨b1, b2⟩
    dsimp [gEnergy, gadd, gsub]
    have na : 0 ≤ a1 * a1 + a2 * a2 := Int.add_nonneg (int_sq_nonneg a1) (int_sq_nonneg a2)
    have nb : 0 ≤ b1 * b1 + b2 * b2 := Int.add_nonneg (int_sq_nonneg b1) (int_sq_nonneg b2)
    have np : 0 ≤ (a1 + b1) * (a1 + b1) + (a2 + b2) * (a2 + b2) :=
      Int.add_nonneg (int_sq_nonneg _) (int_sq_nonneg _)
    have nm : 0 ≤ (a1 - b1) * (a1 - b1) + (a2 - b2) * (a2 - b2) :=
      Int.add_nonneg (int_sq_nonneg _) (int_sq_nonneg _)
    have id1 : ((a1 + b1) * (a1 + b1) + (a2 + b2) * (a2 + b2)) +
        ((a1 - b1) * (a1 - b1) + (a2 - b2) * (a2 - b2)) =
        2 * ((a1 * a1 + a2 * a2) + (b1 * b1 + b2 * b2)) := by
      rw [Int.two_mul]; int_ring
    have ta := Int.toNat_of_nonneg na
    have tb := Int.toNat_of_nonneg nb
    have tp := Int.toNat_of_nonneg np
    have tm := Int.toNat_of_nonneg nm
    refine ⟨by omega, by omega, by omega, by omega⟩
  have h_in_T : ∀ p ∈ T, 2 * (gEnergy p.1 + gEnergy p.2) ≤ M :=
    fun p hp => pairMaxEnergy_ge T p hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [qPert, qSq]
    have ez : gEnergy gzero = 0 := rfl
    rw [if_pos (by omega)]; exact evalQ_zero 1 0 1
  · intro z; dsimp [qPert]
    split
    · exact hSq_nn z
    · exact Q.mul_nonneg (by decide : (0 : Rat) ≤ 2) (hSq_nn z)
  · dsimp [qPert]
    have e1 : gEnergy gone = 1 := rfl
    rw [if_pos (by omega)]
  · dsimp [qPert]
    have e1 : gEnergy gi = 1 := rfl
    rw [if_pos (by omega)]
  · intro p hp
    have hbnd := h_in_T p hp
    obtain ⟨ha, hb, hp_ab, hm_ab⟩ := hEnergy_add_sub p.1 p.2
    dsimp [qPert]
    rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega)]
    exact evalQ_parallelogram 1 0 1 p.1 p.2
  · let zBig : GI := (Int.ofNat (M + 1), 0)
    change qPert zBig ≠ qSq zBig
    have hgt : ¬ gEnergy zBig ≤ M := by
      have habs : M + 1 ≤ zBig.1.natAbs := by
        dsimp [zBig]
        omega
      have hge := gEnergy_pos_of_coord_ge (z := zBig) (B := M + 1) habs
      have h1 : M + 1 ≤ (M + 1) * (M + 1) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    dsimp only [qPert]
    rw [if_neg hgt]
    intro heq
    have hpos : 0 < qSq zBig := by
      dsimp [qSq, evalQ, zBig]
      have o0 : Q.ofInt 0 = 0 := rfl
      have ec : (M : Int) + 1 = Int.ofNat (M + 1) := rfl
      rw [o0, ec]
      have es : 1 * Q.ofInt (Int.ofNat (M + 1)) * Q.ofInt (Int.ofNat (M + 1)) +
          2 * 0 * Q.ofInt (Int.ofNat (M + 1)) * 0 + 1 * 0 * 0 =
          Q.ofInt (Int.ofNat (M + 1) * Int.ofNat (M + 1)) := by
        rw [rat_ofInt_mul]; rat_ring
      rw [es]
      exact rat_ofInt_pos (by
        have hm : 0 < Int.ofNat (M + 1) := by omega
        exact Int.mul_pos hm hm)
    have h12 : (2 : Rat) = 1 := rat_cancel_pos_left hpos (by
      calc qSq zBig * 2 = 2 * qSq zBig := Q.mul_comm _ _
        _ = qSq zBig := heq
        _ = qSq zBig * 1 := (Q.mul_one _).symm)
    exact (by decide : (2 : Rat) ≠ 1) h12

private theorem add_congr {a b c d : Rat} (h1 : a = b) (h2 : c = d) : a + c = b + d := by
  rw [h1, h2]

private theorem sub_congr {a b c d : Rat} (h1 : a = b) (h2 : c = d) : a - c = b - d := by
  rw [h1, h2]

private theorem four_sub_two (x : Rat) : 4 * x - 2 * x = 2 * x := by
  have f4 : (4 : Rat) = 2 + 2 := rfl
  rw [f4]; rat_ring

/-- Four-sector cyclic Fourier transform `C_4` on `GI^4`:
`F_k = ∑_{j=0}^3 i^{j k} x_j`. -/
def c4Mix (x0 x1 x2 x3 : GI) : GI × GI × GI × GI :=
  (gadd (gadd x0 x1) (gadd x2 x3),
   gadd (gadd x0 (gturn x1)) (gadd (gneg x2) (gneg (gturn x3))),
   gadd (gsub x0 x1) (gsub x2 x3),
   gadd (gsub x0 (gturn x1)) (gsub (gneg x2) (gneg (gturn x3))))

structure SeparableC4Keep (u0 u1 u2 u3 : GI → Rat) (c : Rat) : Prop where
  anchored : u0 gzero = 0 ∧ u1 gzero = 0 ∧ u2 gzero = 0 ∧ u3 gzero = 0
  nonneg : ∀ z, 0 ≤ u0 z ∧ 0 ≤ u1 z ∧ 0 ≤ u2 z ∧ 0 ≤ u3 z
  nontrivial : ∃ z0, 0 < u0 z0 + u1 z0 + u2 z0 + u3 z0
  keeps : ∀ x0 x1 x2 x3 : GI,
    let y := c4Mix x0 x1 x2 x3
    u0 y.1 + u1 y.2.1 + u2 y.2.2.1 + u3 y.2.2.2 = c * (u0 x0 + u1 x1 + u2 x2 + u3 x3)

/-- Under `C_4` cyclic mixing, arbitrary separable weight-keeping forces `c = 4`, equal sector maps,
and isotropic `A (m^2 + n^2)` WITHOUT an added quarter-turn invariance term. -/
theorem cyclic_c4_forces_isotropic (u0 u1 u2 u3 : GI → Rat) (c : Rat) :
    SeparableC4Keep u0 u1 u2 u3 c ↔
    (c = 4 ∧ ∃ A : Rat, 0 < A ∧
      ∀ z, u0 z = evalQ A 0 A z ∧ u1 z = evalQ A 0 A z ∧ u2 z = evalQ A 0 A z ∧ u3 z = evalQ A 0 A z) := by
  constructor
  · intro h
    obtain ⟨hz0, hz1, hz2, hz3⟩ := h.anchored
    let v0 := fun z => u0 z + u0 (gneg z)
    let v1 := fun z => u1 z + u1 (gneg z)
    let v2 := fun z => u2 z + u2 (gneg z)
    let v3 := fun z => u3 z + u3 (gneg z)
    let E := fun z => v0 z + v2 z
    let O := fun z => v1 z + v3 z
    have hsp0 : ∀ z, E z + O z = c * v0 z := by
      intro z
      have p1 := h.keeps z gzero gzero gzero
      have p2 := h.keeps (gneg z) gzero gzero gzero
      have m1 : c4Mix z gzero gzero gzero = (z, z, z, z) := by
        cases z; simp [c4Mix, gadd, gsub, gturn, gneg, gzero]
      have m2 : c4Mix (gneg z) gzero gzero gzero = (gneg z, gneg z, gneg z, gneg z) := by
        cases z; simp [c4Mix, gadd, gsub, gturn, gneg, gzero]
      rw [m1, hz1, hz2, hz3] at p1
      rw [m2, hz1, hz2, hz3] at p2
      have hsum := add_congr p1 p2
      have hl : (u0 z + u1 z + u2 z + u3 z) + (u0 (gneg z) + u1 (gneg z) + u2 (gneg z) + u3 (gneg z)) =
          E z + O z := by dsimp [E, O, v0, v1, v2, v3]; ac_rfl
      have hr : c * (u0 z + 0 + 0 + 0) + c * (u0 (gneg z) + 0 + 0 + 0) = c * v0 z := by
        dsimp [v0]; q_expand
      rwa [hl, hr] at hsum
    have hsp2 : ∀ z, E z + O z = c * v2 z := by
      intro z
      have p1 := h.keeps gzero gzero z gzero
      have p2 := h.keeps gzero gzero (gneg z) gzero
      have m1 : c4Mix gzero gzero z gzero = (z, gneg z, z, gneg z) := by
        cases z; simp [c4Mix, gadd, gsub, gturn, gneg, gzero]
      have m2 : c4Mix gzero gzero (gneg z) gzero = (gneg z, z, gneg z, z) := by
        cases z; simp [c4Mix, gadd, gsub, gturn, gneg, gzero]
      rw [m1, hz0, hz1, hz3] at p1
      rw [m2, hz0, hz1, hz3] at p2
      have hsum := add_congr p1 p2
      have hl : (u0 z + u1 (gneg z) + u2 z + u3 (gneg z)) + (u0 (gneg z) + u1 z + u2 (gneg z) + u3 z) =
          E z + O z := by dsimp [E, O, v0, v1, v2, v3]; ac_rfl
      have hr : c * (0 + 0 + u2 z + 0) + c * (0 + 0 + u2 (gneg z) + 0) = c * v2 z := by
        dsimp [v2]; q_expand
      rwa [hl, hr] at hsum
    have hsp1 : ∀ z, E z + O (gturn z) = c * v1 z := by
      intro z
      have p1 := h.keeps gzero z gzero gzero
      have p2 := h.keeps gzero (gneg z) gzero gzero
      have m1 : c4Mix gzero z gzero gzero = (z, gturn z, gneg z, gneg (gturn z)) := by
        cases z; simp [c4Mix, gadd, gsub, gturn, gneg, gzero]
      have m2 : c4Mix gzero (gneg z) gzero gzero = (gneg z, gneg (gturn z), z, gturn z) := by
        cases z; simp [c4Mix, gadd, gsub, gturn, gneg, gzero]
      rw [m1, hz0, hz2, hz3] at p1
      rw [m2, hz0, hz2, hz3] at p2
      have hsum := add_congr p1 p2
      have hl : (u0 z + u1 (gturn z) + u2 (gneg z) + u3 (gneg (gturn z))) +
          (u0 (gneg z) + u1 (gneg (gturn z)) + u2 z + u3 (gturn z)) =
          E z + O (gturn z) := by dsimp [E, O, v0, v1, v2, v3]; ac_rfl
      have hr : c * (0 + u1 z + 0 + 0) + c * (0 + u1 (gneg z) + 0 + 0) = c * v1 z := by
        dsimp [v1]; q_expand
      rwa [hl, hr] at hsum
    have hsp3 : ∀ z, E z + O (gturn z) = c * v3 z := by
      intro z
      have p1 := h.keeps gzero gzero gzero z
      have p2 := h.keeps gzero gzero gzero (gneg z)
      have m1 : c4Mix gzero gzero gzero z = (z, gneg (gturn z), gneg z, gturn z) := by
        cases z; simp [c4Mix, gadd, gsub, gturn, gneg, gzero]
      have m2 : c4Mix gzero gzero gzero (gneg z) = (gneg z, gturn z, z, gneg (gturn z)) := by
        cases z; simp [c4Mix, gadd, gsub, gturn, gneg, gzero]
      rw [m1, hz0, hz1, hz2] at p1
      rw [m2, hz0, hz1, hz2] at p2
      have hsum := add_congr p1 p2
      have hl : (u0 z + u1 (gneg (gturn z)) + u2 (gneg z) + u3 (gturn z)) +
          (u0 (gneg z) + u1 (gturn z) + u2 z + u3 (gneg (gturn z))) =
          E z + O (gturn z) := by dsimp [E, O, v0, v1, v2, v3]; ac_rfl
      have hr : c * (0 + 0 + 0 + u3 z) + c * (0 + 0 + 0 + u3 (gneg z)) = c * v3 z := by
        dsimp [v3]; q_expand
      rwa [hl, hr] at hsum
    have hO_neg : ∀ z, O (gneg z) = O z := by
      intro z; dsimp [O, v1, v3]; rw [gneg_gneg]; ac_rfl
    have hc4 : c = 4 := by
      obtain ⟨z0, hpos0⟩ := h.nontrivial
      let T := E z0 + E (gturn z0) + O z0 + O (gturn z0)
      have he1 : 2 * (E z0 + O z0) = c * E z0 := by
        have a := hsp0 z0; have b := hsp2 z0
        calc 2 * (E z0 + O z0)
          _ = (E z0 + O z0) + (E z0 + O z0) := Q.two_mul _
          _ = c * v0 z0 + c * v2 z0 := add_congr a b
          _ = c * E z0 := by dsimp [E]; rw [← Q.mul_add]
      have he2 : 2 * (E (gturn z0) + O (gturn z0)) = c * E (gturn z0) := by
        have a := hsp0 (gturn z0); have b := hsp2 (gturn z0)
        calc 2 * (E (gturn z0) + O (gturn z0))
          _ = (E (gturn z0) + O (gturn z0)) + (E (gturn z0) + O (gturn z0)) := Q.two_mul _
          _ = c * v0 (gturn z0) + c * v2 (gturn z0) := add_congr a b
          _ = c * E (gturn z0) := by dsimp [E]; rw [← Q.mul_add]
      have ho1 : 2 * (E z0 + O (gturn z0)) = c * O z0 := by
        have a := hsp1 z0; have b := hsp3 z0
        calc 2 * (E z0 + O (gturn z0))
          _ = (E z0 + O (gturn z0)) + (E z0 + O (gturn z0)) := Q.two_mul _
          _ = c * v1 z0 + c * v3 z0 := add_congr a b
          _ = c * O z0 := by dsimp [O]; rw [← Q.mul_add]
      have ho2 : 2 * (E (gturn z0) + O z0) = c * O (gturn z0) := by
        have a := hsp1 (gturn z0); have b := hsp3 (gturn z0)
        rw [gturn_gturn, hO_neg] at a b
        calc 2 * (E (gturn z0) + O z0)
          _ = (E (gturn z0) + O z0) + (E (gturn z0) + O z0) := Q.two_mul _
          _ = c * v1 (gturn z0) + c * v3 (gturn z0) := add_congr a b
          _ = c * O (gturn z0) := by dsimp [O]; rw [← Q.mul_add]
      have hT_eq : T * 4 = T * c := by
        have f4 : (4 : Rat) = 2 + 2 := rfl
        calc T * 4
          _ = 2 * (E z0 + O z0) + 2 * (E (gturn z0) + O (gturn z0)) +
              2 * (E z0 + O (gturn z0)) + 2 * (E (gturn z0) + O z0) := by
              dsimp [T]; rw [f4]; q_expand; ac_rfl
          _ = c * E z0 + c * E (gturn z0) + c * O z0 + c * O (gturn z0) := by
              rw [he1, he2, ho1, ho2]
          _ = T * c := by dsimp [T]; q_expand; ac_rfl
      have hT_pos : 0 < T := by
        have nn0 := h.nonneg (gneg z0)
        have nt := h.nonneg (gturn z0)
        have nnt := h.nonneg (gneg (gturn z0))
        let rem := ((u0 (gneg z0) + u1 (gneg z0)) + (u2 (gneg z0) + u3 (gneg z0))) +
            (((u0 (gturn z0) + u0 (gneg (gturn z0))) + (u2 (gturn z0) + u2 (gneg (gturn z0)))) +
             ((u1 (gturn z0) + u1 (gneg (gturn z0))) + (u3 (gturn z0) + u3 (gneg (gturn z0)))))
        have hrem_nn : 0 ≤ rem :=
          Q.add_nonneg
            (Q.add_nonneg (Q.add_nonneg nn0.1 nn0.2.1) (Q.add_nonneg nn0.2.2.1 nn0.2.2.2))
            (Q.add_nonneg
              (Q.add_nonneg (Q.add_nonneg nt.1 nnt.1) (Q.add_nonneg nt.2.2.1 nnt.2.2.1))
              (Q.add_nonneg (Q.add_nonneg nt.2.1 nnt.2.1) (Q.add_nonneg nt.2.2.2 nnt.2.2.2)))
        have hTeq : T = (u0 z0 + u1 z0 + u2 z0 + u3 z0) + rem := by
          dsimp [T, E, O, v0, v1, v2, v3, rem]; ac_rfl
        rw [hTeq]
        exact rat_pos_add_nonneg hpos0 hrem_nn
      exact (rat_cancel_pos_left hT_pos hT_eq).symm
    -- Now prove odd parts vanish: d0 = d1 = d2 = d3 = 0
    let d0 := fun z => u0 z - u0 (gneg z)
    let d1 := fun z => u1 z - u1 (gneg z)
    let d2 := fun z => u2 z - u2 (gneg z)
    let d3 := fun z => u3 z - u3 (gneg z)
    have hd_zero : ∀ z, d0 z = 0 ∧ d1 z = 0 ∧ d2 z = 0 ∧ d3 z = 0 := by
      have eq0 : ∀ z, d0 z + d1 z + d2 z + d3 z = 4 * d0 z := by
        intro z
        have p1 := h.keeps z gzero gzero gzero
        have p2 := h.keeps (gneg z) gzero gzero gzero
        have m1 : c4Mix z gzero gzero gzero = (z, z, z, z) := by
          cases z; simp [c4Mix, gadd, gsub, gturn, gneg, gzero]
        have m2 : c4Mix (gneg z) gzero gzero gzero = (gneg z, gneg z, gneg z, gneg z) := by
          cases z; simp [c4Mix, gadd, gsub, gturn, gneg, gzero]
        rw [m1, hz1, hz2, hz3, hc4] at p1
        rw [m2, hz1, hz2, hz3, hc4] at p2
        have hdiff := sub_congr p1 p2
        have hl : (u0 z + u1 z + u2 z + u3 z) - (u0 (gneg z) + u1 (gneg z) + u2 (gneg z) + u3 (gneg z)) =
            d0 z + d1 z + d2 z + d3 z := by dsimp [d0, d1, d2, d3]; q_expand; ac_rfl
        have hr : 4 * (u0 z + 0 + 0 + 0) - 4 * (u0 (gneg z) + 0 + 0 + 0) = 4 * d0 z := by
          dsimp [d0]; q_expand
        rwa [hl, hr] at hdiff
      have eq2 : ∀ z, d0 z - d1 z + d2 z - d3 z = 4 * d2 z := by
        intro z
        have p1 := h.keeps gzero gzero z gzero
        have p2 := h.keeps gzero gzero (gneg z) gzero
        have m1 : c4Mix gzero gzero z gzero = (z, gneg z, z, gneg z) := by
          cases z; simp [c4Mix, gadd, gsub, gturn, gneg, gzero]
        have m2 : c4Mix gzero gzero (gneg z) gzero = (gneg z, z, gneg z, z) := by
          cases z; simp [c4Mix, gadd, gsub, gturn, gneg, gzero]
        rw [m1, hz0, hz1, hz3, hc4] at p1
        rw [m2, hz0, hz1, hz3, hc4] at p2
        have hdiff := sub_congr p1 p2
        have hl : (u0 z + u1 (gneg z) + u2 z + u3 (gneg z)) - (u0 (gneg z) + u1 z + u2 (gneg z) + u3 z) =
            d0 z - d1 z + d2 z - d3 z := by dsimp [d0, d1, d2, d3]; q_expand; ac_rfl
        have hr : 4 * (0 + 0 + u2 z + 0) - 4 * (0 + 0 + u2 (gneg z) + 0) = 4 * d2 z := by
          dsimp [d2]; q_expand
        rwa [hl, hr] at hdiff
      have eq1 : ∀ z, d0 z + d1 (gturn z) - d2 z - d3 (gturn z) = 4 * d1 z := by
        intro z
        have p1 := h.keeps gzero z gzero gzero
        have p2 := h.keeps gzero (gneg z) gzero gzero
        have m1 : c4Mix gzero z gzero gzero = (z, gturn z, gneg z, gneg (gturn z)) := by
          cases z; simp [c4Mix, gadd, gsub, gturn, gneg, gzero]
        have m2 : c4Mix gzero (gneg z) gzero gzero = (gneg z, gneg (gturn z), z, gturn z) := by
          cases z; simp [c4Mix, gadd, gsub, gturn, gneg, gzero]
        rw [m1, hz0, hz2, hz3, hc4] at p1
        rw [m2, hz0, hz2, hz3, hc4] at p2
        have hdiff := sub_congr p1 p2
        have hl : (u0 z + u1 (gturn z) + u2 (gneg z) + u3 (gneg (gturn z))) -
            (u0 (gneg z) + u1 (gneg (gturn z)) + u2 z + u3 (gturn z)) =
            d0 z + d1 (gturn z) - d2 z - d3 (gturn z) := by dsimp [d0, d1, d2, d3]; q_expand; ac_rfl
        have hr : 4 * (0 + u1 z + 0 + 0) - 4 * (0 + u1 (gneg z) + 0 + 0) = 4 * d1 z := by
          dsimp [d1]; q_expand
        rwa [hl, hr] at hdiff
      have eq3 : ∀ z, d0 z - d1 (gturn z) - d2 z + d3 (gturn z) = 4 * d3 z := by
        intro z
        have p1 := h.keeps gzero gzero gzero z
        have p2 := h.keeps gzero gzero gzero (gneg z)
        have m1 : c4Mix gzero gzero gzero z = (z, gneg (gturn z), gneg z, gturn z) := by
          cases z; simp [c4Mix, gadd, gsub, gturn, gneg, gzero]
        have m2 : c4Mix gzero gzero gzero (gneg z) = (gneg z, gturn z, z, gneg (gturn z)) := by
          cases z; simp [c4Mix, gadd, gsub, gturn, gneg, gzero]
        rw [m1, hz0, hz1, hz2, hc4] at p1
        rw [m2, hz0, hz1, hz2, hc4] at p2
        have hdiff := sub_congr p1 p2
        have hl : (u0 z + u1 (gneg (gturn z)) + u2 (gneg z) + u3 (gturn z)) -
            (u0 (gneg z) + u1 (gturn z) + u2 z + u3 (gneg (gturn z))) =
            d0 z - d1 (gturn z) - d2 z + d3 (gturn z) := by dsimp [d0, d1, d2, d3]; q_expand; ac_rfl
        have hr : 4 * (0 + 0 + 0 + u3 z) - 4 * (0 + 0 + 0 + u3 (gneg z)) = 4 * d3 z := by
          dsimp [d3]; q_expand
        rwa [hl, hr] at hdiff
      have hd02 : ∀ z, d0 z = 0 ∧ d2 z = 0 ∧ d3 z = -d1 z := by
        intro z
        have s02 : 2 * (d0 z + d2 z) = 0 := by
          have hadd := add_congr (eq0 z) (eq2 z)
          have hl : (d0 z + d1 z + d2 z + d3 z) + (d0 z - d1 z + d2 z - d3 z) = 2 * (d0 z + d2 z) := by
            generalize d0 z = a; generalize d1 z = b; generalize d2 z = cc; generalize d3 z = dd
            rat_ring
          have hr : 4 * d0 z + 4 * d2 z = 4 * (d0 z + d2 z) := (Q.mul_add 4 (d0 z) (d2 z)).symm
          rw [hl, hr] at hadd
          apply Q.eq_of_sub_eq_zero
          calc 2 * (d0 z + d2 z) - 0
            _ = 4 * (d0 z + d2 z) - 2 * (d0 z + d2 z) := by rw [four_sub_two, Q.sub_eq_add_neg, Q.neg_zero, Q.add_zero]
            _ = 2 * (d0 z + d2 z) - 2 * (d0 z + d2 z) := by rw [← hadd]
            _ = 0 := Q.sub_self _
        have sum02 : d0 z + d2 z = 0 :=
          rat_cancel_pos_left (by decide : (0 : Rat) < 2) (by rw [s02, Q.mul_zero])
        have hd2_neg : d2 z = -d0 z := by
          apply Q.eq_of_sub_eq_zero
          calc d2 z - -d0 z = d0 z + d2 z := by rat_ring
            _ = 0 := sum02
        have s13 : d1 z + d3 z = 4 * d0 z := by
          have e0 := eq0 z
          have hl : d0 z + d1 z + d2 z + d3 z = (d0 z + d2 z) + (d1 z + d3 z) := by ac_rfl
          rw [hl, sum02, Q.zero_add] at e0
          exact e0
        have s13_alt : 2 * (d0 z - d2 z) = 4 * (d1 z + d3 z) := by
          have hadd := add_congr (eq1 z) (eq3 z)
          have hl : (d0 z + d1 (gturn z) - d2 z - d3 (gturn z)) +
              (d0 z - d1 (gturn z) - d2 z + d3 (gturn z)) = 2 * (d0 z - d2 z) := by
            generalize d0 z = a; generalize d2 z = cc
            generalize d1 (gturn z) = bt; generalize d3 (gturn z) = dt
            rat_ring
          have hr : 4 * d1 z + 4 * d3 z = 4 * (d1 z + d3 z) := (Q.mul_add 4 (d1 z) (d3 z)).symm
          rwa [hl, hr] at hadd
        have h12 : 12 * d0 z = 0 := by
          rw [hd2_neg, s13] at s13_alt
          apply Q.eq_of_sub_eq_zero
          have f12 : (12 : Rat) = 4 * 4 - 2 * 2 := by decide
          calc 12 * d0 z - 0
            _ = 4 * (4 * d0 z) - 2 * (d0 z - -d0 z) := by
                rw [f12]; generalize d0 z = a; rat_ring
            _ = 4 * (4 * d0 z) - 4 * (4 * d0 z) := by rw [s13_alt]
            _ = 0 := Q.sub_self _
        have hd0_z : d0 z = 0 :=
          rat_cancel_pos_left (by decide : (0 : Rat) < 12) (by rw [h12, Q.mul_zero])
        have hd2_z : d2 z = 0 := by rw [hd2_neg, hd0_z]; rat_ring
        have hd3_neg : d3 z = -d1 z := by
          rw [hd0_z] at s13
          apply Q.eq_of_sub_eq_zero
          calc d3 z - -d1 z = (d1 z + d3 z) - 4 * 0 := by rat_ring
            _ = 0 := by rw [s13]; rat_ring
        exact ⟨hd0_z, hd2_z, hd3_neg⟩
      have hd1_step : ∀ z, d1 (gturn z) = 2 * d1 z := by
        intro z
        have h1 := eq1 z
        obtain ⟨hd0_z, hd2_z, _⟩ := hd02 z
        obtain ⟨_, _, hd3_tz⟩ := hd02 (gturn z)
        rw [hd0_z, hd2_z, hd3_tz] at h1
        apply rat_cancel_pos_left (by decide : (0 : Rat) < 2)
        have f4 : (4 : Rat) = 2 * 2 := rfl
        calc 2 * d1 (gturn z)
          _ = 0 + d1 (gturn z) - 0 - -d1 (gturn z) := by rat_ring
          _ = 4 * d1 z := h1
          _ = 2 * (2 * d1 z) := by rw [f4]; rat_ring
      intro z
      obtain ⟨hd0_z, hd2_z, hd3_neg⟩ := hd02 z
      have hd1_two := hd1_step (gturn z)
      rw [gturn_gturn, hd1_step z] at hd1_two
      have hd1_odd : d1 (gneg z) = -d1 z := by
        dsimp [d1]; rw [gneg_gneg]; rat_ring
      rw [hd1_odd] at hd1_two
      have h5 : 5 * d1 z = 0 := by
        apply Q.eq_of_sub_eq_zero
        have f5 : (5 : Rat) = 2 * 2 + 1 := rfl
        calc 5 * d1 z - 0
          _ = 2 * (2 * d1 z) - (-d1 z) := by rw [f5]; rat_ring
          _ = -d1 z - (-d1 z) := by rw [← hd1_two]
          _ = 0 := Q.sub_self _
      have hd1_z : d1 z = 0 :=
        rat_cancel_pos_left (by decide : (0 : Rat) < 5) (by rw [h5, Q.mul_zero])
      have hd3_z : d3 z = 0 := by rw [hd3_neg, hd1_z]; rat_ring
      exact ⟨hd0_z, hd1_z, hd2_z, hd3_z⟩
    have heven : ∀ z, u0 (gneg z) = u0 z ∧ u1 (gneg z) = u1 z ∧ u2 (gneg z) = u2 z ∧ u3 (gneg z) = u3 z := by
      intro z
      obtain ⟨e0, e1, e2, e3⟩ := hd_zero z
      exact ⟨(Q.eq_of_sub_eq_zero e0).symm, (Q.eq_of_sub_eq_zero e1).symm,
             (Q.eq_of_sub_eq_zero e2).symm, (Q.eq_of_sub_eq_zero e3).symm⟩
    have hv_eq : ∀ z, v0 z = 2 * u0 z ∧ v1 z = 2 * u1 z ∧ v2 z = 2 * u2 z ∧ v3 z = 2 * u3 z := by
      intro z
      obtain ⟨e0, e1, e2, e3⟩ := heven z
      refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp [v0]; rw [e0]; rat_ring
      · dsimp [v1]; rw [e1]; rat_ring
      · dsimp [v2]; rw [e2]; rat_ring
      · dsimp [v3]; rw [e3]; rat_ring
    have hu_all : ∀ z, u1 z = u0 z ∧ u2 z = u0 z ∧ u3 z = u0 z ∧ u0 (gturn z) = u0 z := by
      have hOE : ∀ z, O z = E z := by
        intro z
        have a := hsp0 z; have b := hsp2 z
        rw [hc4] at a b
        apply rat_cancel_pos_left (by decide : (0 : Rat) < 2)
        calc 2 * O z
          _ = ((E z + O z) + (E z + O z)) - 2 * E z := by
              generalize E z = ez; generalize O z = oz; rat_ring
          _ = (4 * v0 z + 4 * v2 z) - 2 * E z := sub_congr (add_congr a b) rfl
          _ = 4 * E z - 2 * E z := by dsimp [E]; rw [← Q.mul_add]
          _ = 2 * E z := four_sub_two (E z)
      have hEt : ∀ z, E (gturn z) = E z := by
        intro z
        have a := hsp1 z; have b := hsp3 z
        rw [hc4, hOE (gturn z)] at a b
        apply rat_cancel_pos_left (by decide : (0 : Rat) < 2)
        calc 2 * E (gturn z)
          _ = ((E z + E (gturn z)) + (E z + E (gturn z))) - 2 * E z := by
              generalize E z = ez; generalize E (gturn z) = et; rat_ring
          _ = (4 * v1 z + 4 * v3 z) - 2 * E z := sub_congr (add_congr a b) rfl
          _ = 4 * O z - 2 * E z := by dsimp [O]; rw [← Q.mul_add]
          _ = 4 * E z - 2 * E z := by rw [hOE z]
          _ = 2 * E z := four_sub_two (E z)
      intro z
      have a0 := hsp0 z; have a2 := hsp2 z; have a1 := hsp1 z; have a3 := hsp3 z
      rw [hc4, hOE z] at a0 a2
      rw [hc4, hOE (gturn z), hEt z] at a1 a3
      have hv20 : v2 z = v0 z :=
        rat_cancel_pos_left (by decide : (0 : Rat) < 4) (a2.symm.trans a0)
      have hv10 : v1 z = v0 z :=
        rat_cancel_pos_left (by decide : (0 : Rat) < 4) (a1.symm.trans a0)
      have hv30 : v3 z = v0 z :=
        rat_cancel_pos_left (by decide : (0 : Rat) < 4) (a3.symm.trans a0)
      have hvt : v0 (gturn z) = v0 z := by
        have at0 := hsp0 (gturn z)
        rw [hc4, hOE (gturn z), hEt z] at at0
        exact rat_cancel_pos_left (by decide : (0 : Rat) < 4) (at0.symm.trans a0)
      obtain ⟨w0, w1, w2, w3⟩ := hv_eq z
      have wt0 := (hv_eq (gturn z)).1
      rw [w1, w0] at hv10
      rw [w2, w0] at hv20
      rw [w3, w0] at hv30
      rw [wt0, w0] at hvt
      exact ⟨rat_cancel_pos_left (by decide : (0 : Rat) < 2) hv10,
             rat_cancel_pos_left (by decide : (0 : Rat) < 2) hv20,
             rat_cancel_pos_left (by decide : (0 : Rat) < 2) hv30,
             rat_cancel_pos_left (by decide : (0 : Rat) < 2) hvt⟩
    have hpar : ∀ a b, u0 (gadd a b) + u0 (gsub a b) = 2 * (u0 a + u0 b) := by
      intro a b
      have hk_ab := h.keeps a gzero b gzero
      dsimp only at hk_ab
      have mab : c4Mix a gzero b gzero = (gadd a b, gsub a b, gadd a b, gsub a b) := by
        cases a; cases b; simp only [c4Mix, gadd, gsub, gturn, gneg, gzero, Prod.mk.injEq]
        refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      rw [mab] at hk_ab
      dsimp only at hk_ab
      rw [hc4, hz1, hz3,
          (hu_all (gsub a b)).1, (hu_all (gadd a b)).2.1, (hu_all (gsub a b)).2.2.1,
          (hu_all b).2.1] at hk_ab
      apply rat_cancel_pos_left (by decide : (0 : Rat) < 2)
      have f4 : (4 : Rat) = 2 * 2 := rfl
      calc 2 * (u0 (gadd a b) + u0 (gsub a b))
        _ = u0 (gadd a b) + u0 (gsub a b) + u0 (gadd a b) + u0 (gsub a b) := by rat_ring
        _ = 4 * (u0 a + 0 + u0 b + 0) := hk_ab
        _ = 2 * (2 * (u0 a + u0 b)) := by rw [f4]; rat_ring
    obtain ⟨A, B, C, hq⟩ := (parallelogram_iff_quadratic u0).mp ⟨hz0, hpar⟩
    have hpsd : IsPSD A B C :=
      (nonneg_quadratic_iff_psd A B C).mp (fun z => by rw [← hq z]; exact (h.nonneg z).1)
    have hqt : ∀ z, evalQ A B C (gturn z) = evalQ A B C z := by
      intro z; rw [← hq (gturn z), ← hq z]; exact (hu_all z).2.2.2
    obtain ⟨hAC, hB0⟩ := (quarter_turn_iff_isotropic A B C).mp hqt
    subst hAC; subst hB0
    have hA_pos : 0 < A := by
      if hA0 : A = 0 then
        exfalso
        obtain ⟨z0, hpos0⟩ := h.nontrivial
        rw [(hu_all z0).1, (hu_all z0).2.1, (hu_all z0).2.2.1, hq z0, hA0] at hpos0
        have ez : evalQ 0 0 0 z0 = 0 := by dsimp [evalQ]; rat_ring
        rw [ez] at hpos0
        have z4 : (0 : Rat) + 0 + 0 + 0 = 0 := rfl
        rw [z4] at hpos0
        exact Q.ne_of_gt hpos0 rfl
      else
        exact Q.pos_of_nonneg_of_ne_zero hpsd.1 hA0
    refine ⟨hc4, A, hA_pos, fun z => ?_⟩
    exact ⟨hq z, (hu_all z).1.trans (hq z), (hu_all z).2.1.trans (hq z), (hu_all z).2.2.1.trans (hq z)⟩
  · rintro ⟨rfl, A, hA_pos, hu⟩
    have hA_nn : 0 ≤ A := by
      induction A using Quotient.ind with
      | _ ra =>
        change 0 * ra.den < ra.num * 1 at hA_pos
        change 0 * ra.den ≤ ra.num * 1
        omega
    have hpsd : IsPSD A 0 A := ⟨hA_nn, hA_nn, by
      have e : A * A - 0 * 0 = A * A := by rat_ring
      rw [e]; exact rat_square_nonnegative A⟩
    have hnn := (nonneg_quadratic_iff_psd A 0 A).mpr hpsd
    have hfn0 : u0 = evalQ A 0 A := funext (fun z => (hu z).1)
    have hfn1 : u1 = evalQ A 0 A := funext (fun z => (hu z).2.1)
    have hfn2 : u2 = evalQ A 0 A := funext (fun z => (hu z).2.2.1)
    have hfn3 : u3 = evalQ A 0 A := funext (fun z => (hu z).2.2.2)
    rw [hfn0, hfn1, hfn2, hfn3]
    refine ⟨⟨evalQ_zero A 0 A, evalQ_zero A 0 A, evalQ_zero A 0 A, evalQ_zero A 0 A⟩,
      fun z => ⟨hnn z, hnn z, hnn z, hnn z⟩, ⟨gone, ?_⟩, ?_⟩
    · have e : evalQ A 0 A gone = A := by
        dsimp [evalQ, gone]
        have o1 : Q.ofInt 1 = 1 := rfl
        have o0 : Q.ofInt 0 = 0 := rfl
        rw [o1, o0]; rat_ring
      rw [e]
      have f4 : A + A + A + A = 4 * A := by
        have c4 : (4 : Rat) = 2 + 2 := rfl
        rw [c4]; rat_ring
      rw [f4]
      exact Q.mul_pos (by decide : (0 : Rat) < 4) hA_pos
    · intro x0 x1 x2 x3
      let normZ : GI → Int := fun z => z.1 * z.1 + z.2 * z.2
      have hev : ∀ z : GI, evalQ A 0 A z = A * Q.ofInt (normZ z) := by
        intro ⟨m, n⟩
        dsimp [evalQ, normZ]
        rw [rat_ofInt_add, rat_ofInt_mul, rat_ofInt_mul]
        q_expand; ac_rfl
      have hparZ : ∀ u v : GI, normZ (gadd u v) + normZ (gsub u v) = 2 * (normZ u + normZ v) := by
        intro ⟨u1, u2⟩ ⟨v1, v2⟩
        dsimp [normZ, gadd, gsub]
        rw [Int.two_mul]; int_ring
      have hturnZ : ∀ w : GI, normZ (gturn w) = normZ w := by
        intro ⟨w1, w2⟩
        dsimp [normZ, gturn]; int_ring
      dsimp only
      let y := c4Mix x0 x1 x2 x3
      have hy0 : y.1 = gadd (gadd x0 x2) (gadd x1 x3) := by
        cases x0; cases x1; cases x2; cases x3
        simp only [y, c4Mix, gadd, Prod.mk.injEq]; constructor <;> omega
      have hy2 : y.2.2.1 = gsub (gadd x0 x2) (gadd x1 x3) := by
        cases x0; cases x1; cases x2; cases x3
        simp only [y, c4Mix, gadd, gsub, Prod.mk.injEq]; constructor <;> omega
      have hy1 : y.2.1 = gadd (gsub x0 x2) (gturn (gsub x1 x3)) := by
        cases x0; cases x1; cases x2; cases x3
        simp only [y, c4Mix, gadd, gsub, gturn, gneg, Prod.mk.injEq]; constructor <;> omega
      have hy3 : y.2.2.2 = gsub (gsub x0 x2) (gturn (gsub x1 x3)) := by
        cases x0; cases x1; cases x2; cases x3
        simp only [y, c4Mix, gadd, gsub, gturn, gneg, Prod.mk.injEq]; constructor <;> omega
      rw [hev, hev, hev, hev, hev, hev, hev, hev]
      have hz_id : normZ y.1 + normZ y.2.1 + normZ y.2.2.1 + normZ y.2.2.2 =
          4 * (normZ x0 + normZ x1 + normZ x2 + normZ x3) := by
        rw [hy0, hy2, hy1, hy3]
        have s1 := hparZ (gadd x0 x2) (gadd x1 x3)
        have s2 := hparZ (gsub x0 x2) (gturn (gsub x1 x3))
        rw [hturnZ] at s2
        have s3 := hparZ x0 x2
        have s4 := hparZ x1 x3
        omega
      have hl : A * Q.ofInt (normZ y.1) + A * Q.ofInt (normZ y.2.1) +
          A * Q.ofInt (normZ y.2.2.1) + A * Q.ofInt (normZ y.2.2.2) =
          A * Q.ofInt (normZ y.1 + normZ y.2.1 + normZ y.2.2.1 + normZ y.2.2.2) := by
        generalize normZ y.1 = ny0
        generalize normZ y.2.1 = ny1
        generalize normZ y.2.2.1 = ny2
        generalize normZ y.2.2.2 = ny3
        rw [rat_ofInt_add, rat_ofInt_add, rat_ofInt_add]
        q_expand
      have hr : 4 * (A * Q.ofInt (normZ x0) + A * Q.ofInt (normZ x1) +
          A * Q.ofInt (normZ x2) + A * Q.ofInt (normZ x3)) =
          A * Q.ofInt (4 * (normZ x0 + normZ x1 + normZ x2 + normZ x3)) := by
        generalize normZ x0 = nx0
        generalize normZ x1 = nx1
        generalize normZ x2 = nx2
        generalize normZ x3 = nx3
        rw [rat_ofInt_mul, rat_ofInt_add, rat_ofInt_add, rat_ofInt_add]
        have o4 : Q.ofInt 4 = 4 := rfl
        rw [o4]; q_expand; ac_rfl
      rw [hl, hr, hz_id]

/-! ## 6. Non-separable readouts under `H_2` and exact separability criteria -/

def h2Mix (p : GI × GI) : GI × GI := (gadd p.1 p.2, gsub p.1 p.2)

def pairEnergy (p : GI × GI) : Nat := gEnergy p.1 + gEnergy p.2

theorem pairEnergy_pos {p : GI × GI} (hp : p ≠ (gzero, gzero)) : 0 < pairEnergy p := by
  rcases p with ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
  dsimp [pairEnergy, gEnergy]
  have s1 := int_sq_nonneg a1
  have s2 := int_sq_nonneg a2
  have t1 := int_sq_nonneg b1
  have t2 := int_sq_nonneg b2
  have na : 0 ≤ a1 * a1 + a2 * a2 := Int.add_nonneg s1 s2
  have nb : 0 ≤ b1 * b1 + b2 * b2 := Int.add_nonneg t1 t2
  by_cases ha1 : a1 = 0
  · by_cases ha2 : a2 = 0
    · by_cases hb1 : b1 = 0
      · by_cases hb2 : b2 = 0
        · exfalso; apply hp
          subst ha1; subst ha2; subst hb1; subst hb2; rfl
        · have := int_sq_pos hb2; have := Int.toNat_of_nonneg nb; omega
      · have := int_sq_pos hb1; have := Int.toNat_of_nonneg nb; omega
    · have := int_sq_pos ha2; have := Int.toNat_of_nonneg na; omega
  · have := int_sq_pos ha1; have := Int.toNat_of_nonneg na; omega

theorem pairEnergy_h2 (p : GI × GI) : pairEnergy (h2Mix p) = 2 * pairEnergy p := by
  rcases p with ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
  dsimp [pairEnergy, h2Mix, gEnergy, gadd, gsub]
  have na : 0 ≤ a1 * a1 + a2 * a2 := Int.add_nonneg (int_sq_nonneg a1) (int_sq_nonneg a2)
  have nb : 0 ≤ b1 * b1 + b2 * b2 := Int.add_nonneg (int_sq_nonneg b1) (int_sq_nonneg b2)
  have np : 0 ≤ (a1 + b1) * (a1 + b1) + (a2 + b2) * (a2 + b2) :=
    Int.add_nonneg (int_sq_nonneg _) (int_sq_nonneg _)
  have nm : 0 ≤ (a1 - b1) * (a1 - b1) + (a2 - b2) * (a2 - b2) :=
    Int.add_nonneg (int_sq_nonneg _) (int_sq_nonneg _)
  have id1 : ((a1 + b1) * (a1 + b1) + (a2 + b2) * (a2 + b2)) +
      ((a1 - b1) * (a1 - b1) + (a2 - b2) * (a2 - b2)) =
      2 * ((a1 * a1 + a2 * a2) + (b1 * b1 + b2 * b2)) := by
    rw [Int.two_mul]; int_ring
  have ta := Int.toNat_of_nonneg na
  have tb := Int.toNat_of_nonneg nb
  have tp := Int.toNat_of_nonneg np
  have tm := Int.toNat_of_nonneg nm
  omega

def inH2Image (y : GI × GI) : Bool :=
  ((y.1.1 + y.2.1) % 2 == 0) && ((y.1.2 + y.2.2) % 2 == 0)

def h2Parent (y : GI × GI) : GI × GI :=
  let a : GI := ((y.1.1 + y.2.1) / 2, (y.1.2 + y.2.2) / 2)
  (a, gsub y.1 a)

theorem h2Mix_parent {y : GI × GI} (hy : inH2Image y = true) : h2Mix (h2Parent y) = y := by
  rcases y with ⟨⟨p1, p2⟩, ⟨r1, r2⟩⟩
  simp only [inH2Image, Bool.and_eq_true, beq_iff_eq] at hy
  dsimp [h2Parent, h2Mix, gadd, gsub]
  simp only [Prod.mk.injEq]
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

theorem inH2Image_h2Mix (x : GI × GI) : inH2Image (h2Mix x) = true := by
  rcases x with ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
  simp only [inH2Image, h2Mix, gadd, gsub, Bool.and_eq_true, beq_iff_eq]
  exact ⟨by omega, by omega⟩

theorem h2Parent_h2Mix (x : GI × GI) : h2Parent (h2Mix x) = x := by
  rcases x with ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
  dsimp [h2Parent, h2Mix, gadd, gsub]
  simp only [Prod.mk.injEq]
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

theorem h2Mix_ne_zero {x : GI × GI} (hx : x ≠ (gzero, gzero)) : h2Mix x ≠ (gzero, gzero) := by
  intro hz
  have := congrArg h2Parent hz
  rw [h2Parent_h2Mix] at this
  exact hx this

theorem pairEnergy_parent_lt {y : GI × GI} (hy0 : y ≠ (gzero, gzero)) (him : inH2Image y = true) :
    pairEnergy (h2Parent y) < pairEnergy y := by
  have heq := congrArg pairEnergy (h2Mix_parent him)
  rw [pairEnergy_h2] at heq
  have hpos := pairEnergy_pos hy0
  omega

def orbitDecompAux : Nat → GI × GI → Nat × (GI × GI)
  | 0, y => (0, y)
  | fuel + 1, y =>
    if y = (gzero, gzero) then (0, (gzero, gzero))
    else if inH2Image y then
      let r := orbitDecompAux fuel (h2Parent y)
      (r.1 + 1, r.2)
    else (0, y)

private theorem orbitDecompAux_zero_arg (fuel : Nat) :
    orbitDecompAux fuel (gzero, gzero) = (0, (gzero, gzero)) := by
  cases fuel with
  | zero => rfl
  | succ f => unfold orbitDecompAux; rw [if_pos rfl]

private theorem orbitDecompAux_eq_of_ge (f1 : Nat) : ∀ (f2 : Nat) (y : GI × GI),
    pairEnergy y ≤ f1 → pairEnergy y ≤ f2 →
    orbitDecompAux f1 y = orbitDecompAux f2 y := by
  induction f1 with
  | zero =>
    intro f2 y hf1 _
    by_cases hy0 : y = (gzero, gzero)
    · subst hy0
      rw [orbitDecompAux_zero_arg 0, orbitDecompAux_zero_arg f2]
    · exfalso
      have hpos := pairEnergy_pos hy0
      omega
  | succ f1 ih =>
    intro f2 y hf1 hf2
    by_cases hy0 : y = (gzero, gzero)
    · subst hy0
      rw [orbitDecompAux_zero_arg (f1 + 1), orbitDecompAux_zero_arg f2]
    · have hpos := pairEnergy_pos hy0
      cases f2 with
      | zero => exfalso; omega
      | succ f2 =>
        unfold orbitDecompAux
        rw [if_neg hy0, if_neg hy0]
        cases him : inH2Image y with
        | false => rfl
        | true =>
          dsimp only
          have hlt := pairEnergy_parent_lt hy0 him
          rw [ih f2 (h2Parent y) (by omega) (by omega)]

def orbitDecomp (y : GI × GI) : Nat × (GI × GI) :=
  orbitDecompAux (pairEnergy y) y

theorem orbitDecomp_unfold_image {y : GI × GI} (hy0 : y ≠ (gzero, gzero)) (him : inH2Image y = true) :
    orbitDecomp y = ((orbitDecomp (h2Parent y)).1 + 1, (orbitDecomp (h2Parent y)).2) := by
  conv => lhs; unfold orbitDecomp
  have hpos := pairEnergy_pos hy0
  have hlt := pairEnergy_parent_lt hy0 him
  obtain ⟨f, hf⟩ : ∃ f, pairEnergy y = f + 1 := ⟨pairEnergy y - 1, by omega⟩
  rw [hf]
  unfold orbitDecompAux
  rw [if_neg hy0, him]
  dsimp only
  rw [orbitDecompAux_eq_of_ge f (pairEnergy (h2Parent y)) (h2Parent y) (by omega) (Nat.le_refl _)]
  rfl

theorem orbitDecomp_zero : orbitDecomp (gzero, gzero) = (0, (gzero, gzero)) :=
  orbitDecompAux_zero_arg _

theorem orbitDecomp_seed {s : GI × GI} (hs0 : s ≠ (gzero, gzero)) (hseed : inH2Image s = false) :
    orbitDecomp s = (0, s) := by
  unfold orbitDecomp
  cases hE : pairEnergy s with
  | zero => rfl
  | succ f =>
    unfold orbitDecompAux
    rw [if_neg hs0, hseed]
    rfl

theorem orbitDecomp_step {x : GI × GI} (hx : x ≠ (gzero, gzero)) :
    orbitDecomp (h2Mix x) = ((orbitDecomp x).1 + 1, (orbitDecomp x).2) := by
  rw [orbitDecomp_unfold_image (h2Mix_ne_zero hx) (inH2Image_h2Mix x), h2Parent_h2Mix x]

def h2Iter : Nat → GI × GI → GI × GI
  | 0, s => s
  | k + 1, s => h2Mix (h2Iter k s)

private theorem orbitDecomp_spec_aux (fuel : Nat) : ∀ (y : GI × GI),
    pairEnergy y ≤ fuel → y ≠ (gzero, gzero) →
    inH2Image (orbitDecomp y).2 = false ∧
    (orbitDecomp y).2 ≠ (gzero, gzero) ∧
    h2Iter (orbitDecomp y).1 (orbitDecomp y).2 = y := by
  induction fuel with
  | zero =>
    intro y hf hy0
    exfalso; have := pairEnergy_pos hy0; omega
  | succ fuel ih =>
    intro y hf hy0
    cases him : inH2Image y with
    | false =>
      rw [orbitDecomp_seed hy0 him]
      exact ⟨him, hy0, rfl⟩
    | true =>
      have hlt := pairEnergy_parent_lt hy0 him
      have hpar_ne : h2Parent y ≠ (gzero, gzero) := by
        intro hz
        have := h2Mix_parent him
        rw [hz] at this
        exact hy0 this.symm
      have ih_res := ih (h2Parent y) (by omega) hpar_ne
      rw [orbitDecomp_unfold_image hy0 him]
      refine ⟨ih_res.1, ih_res.2.1, ?_⟩
      dsimp [h2Iter]
      rw [ih_res.2.2]
      exact h2Mix_parent him

/-- Every nonzero point in `GI × GI` equals `H_2^k s` for a unique depth `k` and a seed `s`
outside `Im(H_2)`. -/
theorem orbitDecomp_spec (y : GI × GI) (hy0 : y ≠ (gzero, gzero)) :
    inH2Image (orbitDecomp y).2 = false ∧
    (orbitDecomp y).2 ≠ (gzero, gzero) ∧
    h2Iter (orbitDecomp y).1 (orbitDecomp y).2 = y :=
  orbitDecomp_spec_aux (pairEnergy y) y (Nat.le_refl _) hy0

def powRat (c : Rat) : Nat → Rat
  | 0 => 1
  | k + 1 => c * powRat c k

theorem powRat_nonneg {c : Rat} (hc : 0 ≤ c) (k : Nat) : 0 ≤ powRat c k := by
  induction k with
  | zero => exact rat_ofInt_nonneg (by decide : (0 : Int) ≤ 1)
  | succ k ih => exact Q.mul_nonneg hc ih

def seedReadout (c : Rat) (f : GI × GI → Rat) (x : GI × GI) : Rat :=
  if x = (gzero, gzero) then 0
  else powRat c (orbitDecomp x).1 * f (orbitDecomp x).2

theorem seedReadout_keeps_weight (c : Rat) (hc : 0 ≤ c) (f : GI × GI → Rat)
    (hf : ∀ s, 0 ≤ f s) :
    seedReadout c f (gzero, gzero) = 0 ∧
    (∀ x, 0 ≤ seedReadout c f x) ∧
    (∀ x, seedReadout c f (h2Mix x) = c * seedReadout c f x) := by
  refine ⟨by unfold seedReadout; rw [if_pos rfl], ?_, ?_⟩
  · intro x
    dsimp [seedReadout]
    by_cases hx : x = (gzero, gzero)
    · rw [if_pos hx]; exact rat_ofInt_nonneg (Int.le_refl 0)
    · rw [if_neg hx]; exact Q.mul_nonneg (powRat_nonneg hc _) (hf _)
  · intro x
    by_cases hx : x = (gzero, gzero)
    · subst hx
      have hz : h2Mix (gzero, gzero) = (gzero, gzero) := rfl
      rw [hz]
      unfold seedReadout
      rw [if_pos rfl]
      rat_ring
    · have hmx := h2Mix_ne_zero hx
      unfold seedReadout
      rw [if_neg hmx, if_neg hx, orbitDecomp_step hx]
      dsimp [powRat]
      rat_ring

/-- Every rational multiplier `0 ≤ c` (including `c = 0, 1, 2, 3`) is realized by a nontrivial
anchored nonnegative readout keeping weight under `H_2`. -/
theorem every_nonneg_multiplier_realized (c : Rat) (hc : 0 ≤ c) :
    let f : GI × GI → Rat := fun s => if s = (gone, gzero) then 1 else 0
    let R := seedReadout c f
    R (gzero, gzero) = 0 ∧
    (∀ x, 0 ≤ R x) ∧
    0 < R (gone, gzero) ∧
    R (gneg gone, gzero) = 0 ∧
    (∀ x, R (h2Mix x) = c * R x) := by
  intro f R
  have hf_nn : ∀ s, 0 ≤ f s := by
    intro s; dsimp [f]
    by_cases hs : s = (gone, gzero)
    · rw [if_pos hs]; decide
    · rw [if_neg hs]; decide
  obtain ⟨h0, hnn, hk⟩ := seedReadout_keeps_weight c hc f hf_nn
  have hs1 : (gone, gzero) ≠ (gzero, gzero) := by decide
  have him1 : inH2Image (gone, gzero) = false := by decide
  have hs2 : (gneg gone, gzero) ≠ (gzero, gzero) := by decide
  have him2 : inH2Image (gneg gone, gzero) = false := by decide
  have hne12 : (gneg gone, gzero) ≠ (gone, gzero) := by decide
  refine ⟨h0, hnn, ?_, ?_, hk⟩
  · dsimp [R, seedReadout]
    rw [if_neg hs1, orbitDecomp_seed hs1 him1]
    dsimp [powRat, f]
    decide
  · dsimp [R, seedReadout]
    rw [if_neg hs2, orbitDecomp_seed hs2 him2]
    dsimp [powRat, f]
    rw [if_neg hne12]
    rat_ring

private theorem general_h2_uniqueness_aux (R : GI × GI → Rat) (c : Rat)
    (h0 : R (gzero, gzero) = 0) (hk : ∀ x, R (h2Mix x) = c * R x) (fuel : Nat) :
    ∀ (y : GI × GI), pairEnergy y ≤ fuel → R y = seedReadout c R y := by
  induction fuel with
  | zero =>
    intro y hf
    by_cases hy0 : y = (gzero, gzero)
    · subst hy0; unfold seedReadout; rw [if_pos rfl, h0]
    · exfalso; have := pairEnergy_pos hy0; omega
  | succ fuel ih =>
    intro y hf
    by_cases hy0 : y = (gzero, gzero)
    · subst hy0; unfold seedReadout; rw [if_pos rfl, h0]
    · cases him : inH2Image y with
      | false =>
        unfold seedReadout
        rw [if_neg hy0, orbitDecomp_seed hy0 him]
        dsimp [powRat]
        rat_ring
      | true =>
        have hlt := pairEnergy_parent_lt hy0 him
        have hpar_ne : h2Parent y ≠ (gzero, gzero) := by
          intro hz
          have := h2Mix_parent him
          rw [hz] at this
          exact hy0 this.symm
        have ih_res := ih (h2Parent y) (by omega)
        have hstep : R y = c * R (h2Parent y) := by
          conv => lhs; rw [← h2Mix_parent him]
          exact hk (h2Parent y)
        rw [hstep, ih_res]
        unfold seedReadout
        rw [if_neg hy0, if_neg hpar_ne, orbitDecomp_unfold_image hy0 him]
        dsimp [powRat]
        rat_ring

/-- Every general `H_2` weight-keeper is uniquely determined by its restriction to seeds. -/
theorem general_h2_uniqueness (R : GI × GI → Rat) (c : Rat)
    (h0 : R (gzero, gzero) = 0) (hk : ∀ x, R (h2Mix x) = c * R x) (y : GI × GI) :
    R y = seedReadout c R y :=
  general_h2_uniqueness_aux R c h0 hk (pairEnergy y) y (Nat.le_refl _)

/-- Necessary and sufficient algebraic test for separability of any anchored two-sector readout. -/
theorem separable_iff_axis_sum (R : GI × GI → Rat) (h0 : R (gzero, gzero) = 0) :
    (∃ u v : GI → Rat, u gzero = 0 ∧ v gzero = 0 ∧ ∀ a b, R (a, b) = u a + v b) ↔
    (∀ a b, R (a, b) = R (a, gzero) + R (gzero, b)) := by
  constructor
  · rintro ⟨u, v, hu0, hv0, hR⟩ a b
    rw [hR a b, hR a gzero, hR gzero b, hu0, hv0]
    rat_ring
  · intro hax
    exact ⟨fun a => R (a, gzero), fun b => R (gzero, b), h0, h0, hax⟩

def quadNonSep (p : GI × GI) : Rat :=
  3 * Q.ofInt p.1.1 * Q.ofInt p.1.1 + 2 * Q.ofInt p.1.1 * Q.ofInt p.2.1 + Q.ofInt p.2.1 * Q.ofInt p.2.1

/-- Positive quadratic non-separable witness at `c = 2`:
`R(a, b) = 3 x^2 + 2 x y + y^2` (`x = Re a`, `y = Re b`) is anchored, nonnegative everywhere,
and satisfies `R(H_2 p) = 2 R(p)`, yet fails `R(1, 1) = R(1, 0) + R(0, 1)`. -/
theorem positive_quadratic_nonseparable_witness :
    quadNonSep (gzero, gzero) = 0 ∧
    (∀ p, 0 ≤ quadNonSep p) ∧
    (∀ p, quadNonSep (h2Mix p) = 2 * quadNonSep p) ∧
    quadNonSep (gone, gone) ≠ quadNonSep (gone, gzero) + quadNonSep (gzero, gone) := by
  refine ⟨by decide, ?_, ?_, by decide⟩
  · intro ⟨⟨x, _⟩, ⟨y, _⟩⟩
    have hsos : quadNonSep ((x, 0), (y, 0)) =
        (Q.ofInt x + Q.ofInt y) * (Q.ofInt x + Q.ofInt y) +
        2 * (Q.ofInt x * Q.ofInt x) := by
      dsimp [quadNonSep]
      have f3 : (3 : Rat) = 2 + 1 := rfl
      rw [f3]; rat_ring
    change 0 ≤ quadNonSep ((x, 0), (y, 0))
    rw [hsos]
    exact Q.add_nonneg (rat_square_nonnegative _)
      (Q.mul_nonneg (by decide : (0 : Rat) ≤ 2) (rat_square_nonnegative _))
  · intro ⟨⟨x, x2⟩, ⟨y, y2⟩⟩
    dsimp [quadNonSep, h2Mix, gadd, gsub]
    rw [rat_ofInt_add, rat_ofInt_sub]
    have f3 : (3 : Rat) = 2 + 1 := rfl
    rw [f3]; rat_ring

def symNonSep (p : GI × GI) : Rat :=
  if (p.1.2 == 0) && (p.2.2 == 0) then
    Q.ofInt (p.1.1 * p.1.1 + p.2.1 * p.2.1)
  else 0

/-- Without quadraticity, swap symmetry and independent sector sign symmetries at `c = 2` still
do not force separability: `symNonSep` has all those symmetries and keeps weight under `H_2`,
yet fails `symNonSep(1, i) = symNonSep(1, 0) + symNonSep(0, i)`. -/
theorem symmetric_nonseparable_witness :
    symNonSep (gzero, gzero) = 0 ∧
    (∀ p, 0 ≤ symNonSep p) ∧
    (∀ a b, symNonSep (b, a) = symNonSep (a, b)) ∧
    (∀ a b, symNonSep (gneg a, b) = symNonSep (a, b)) ∧
    (∀ a b, symNonSep (a, gneg b) = symNonSep (a, b)) ∧
    (∀ p, symNonSep (h2Mix p) = 2 * symNonSep p) ∧
    symNonSep (gone, gi) ≠ symNonSep (gone, gzero) + symNonSep (gzero, gi) := by
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, by decide⟩
  · intro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
    dsimp [symNonSep]
    cases (a2 == 0) && (b2 == 0)
    · rw [if_neg Bool.noConfusion]; exact rat_ofInt_nonneg (Int.le_refl 0)
    · rw [if_pos rfl]; exact rat_ofInt_nonneg (Int.add_nonneg (int_sq_nonneg a1) (int_sq_nonneg b1))
  · intro ⟨a1, a2⟩ ⟨b1, b2⟩
    dsimp [symNonSep]
    cases ha : (a2 == 0) <;> cases hb : (b2 == 0)
    · rfl
    · rfl
    · rfl
    · change Q.ofInt (b1 * b1 + a1 * a1) = Q.ofInt (a1 * a1 + b1 * b1)
      rw [Int.add_comm]
  · intro ⟨a1, a2⟩ ⟨b1, b2⟩
    dsimp [symNonSep, gneg]
    have hneg0 : ((-a2) == 0) = (a2 == 0) := by
      by_cases h : a2 = 0
      · subst h; rfl
      · have hn : -a2 ≠ 0 := by omega
        rw [beq_eq_false_iff_ne.mpr hn, beq_eq_false_iff_ne.mpr h]
    rw [hneg0]
    have hsq : (-a1) * (-a1) = a1 * a1 := by int_ring
    rw [hsq]
  · intro ⟨a1, a2⟩ ⟨b1, b2⟩
    dsimp [symNonSep, gneg]
    have hneg0 : ((-b2) == 0) = (b2 == 0) := by
      by_cases h : b2 = 0
      · subst h; rfl
      · have hn : -b2 ≠ 0 := by omega
        rw [beq_eq_false_iff_ne.mpr hn, beq_eq_false_iff_ne.mpr h]
    rw [hneg0]
    have hsq : (-b1) * (-b1) = b1 * b1 := by int_ring
    rw [hsq]
  · intro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
    dsimp [symNonSep, h2Mix, gadd, gsub]
    have heqv : (((a2 + b2 == 0) && (a2 - b2 == 0))) = ((a2 == 0) && (b2 == 0)) := by
      by_cases h1 : a2 = 0 <;> by_cases h2 : b2 = 0
      · subst h1; subst h2; rfl
      · subst h1
        have n1 : 0 + b2 ≠ 0 := by omega
        rw [beq_eq_false_iff_ne.mpr n1, beq_eq_false_iff_ne.mpr h2]; rfl
      · subst h2
        have n1 : a2 + 0 ≠ 0 := by omega
        rw [beq_eq_false_iff_ne.mpr n1, beq_eq_false_iff_ne.mpr h1]; rfl
      · by_cases hs : a2 + b2 = 0
        · have nd : a2 - b2 ≠ 0 := by omega
          rw [beq_iff_eq.mpr hs, beq_eq_false_iff_ne.mpr nd, beq_eq_false_iff_ne.mpr h1]; rfl
        · rw [beq_eq_false_iff_ne.mpr hs, beq_eq_false_iff_ne.mpr h1]; rfl
    rw [heqv]
    cases (a2 == 0) && (b2 == 0)
    · rw [if_neg Bool.noConfusion, if_neg Bool.noConfusion]; rat_ring
    · rw [if_pos rfl, if_pos rfl]
      have id1 : (a1 + b1) * (a1 + b1) + (a1 - b1) * (a1 - b1) =
          2 * (a1 * a1 + b1 * b1) := by
        rw [Int.two_mul]; int_ring
      rw [id1, rat_ofInt_mul]
      rfl

end WitnessedDifference.GaussianQuadraticSelector

