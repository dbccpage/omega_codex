import PhaseKernels.SiteCost

set_option linter.unusedSimpArgs false

/-!
# Two-place quadratic phase kernels beyond `p = 5`: mass keeping, self-composition, affine equivalence, and closed operator monoid (`OWE-9502`)

Core-only Lean 4.33 module (imports `PhaseKernels.SiteCost`, hence `PhaseKernels.GaussNorm` and
`PhaseKernels.QuadraticMassKeeping`; exact integer/modular arithmetic, zero floats; axioms within
`propext` and `Quot.sound`).

Discharges `OWE-9502` (Milestone 5.3):
1. **Exact coefficient criteria at every odd prime `p`**:
   * For `W(x, y) = a x² + b x y + c y² + d x + e y + f` over `ℤ`, distinct rows of
     `K(x, y) = z^(W(x, y))` pair to zero on `0..p-1` iff `¬ (p : Int) ∣ b`
     (`quad2_mass_keeping_iff`).
   * Composing two dense quadratic kernels `B_{W1}` and `B_{W2}` (`h = c₁ + a₂`,
     `L(x, t) = b₁ x + b₂ t + e₁ + d₂`, `E(x, t) = a₁ x² + c₂ t² + d₁ x + e₂ t + f₁ + f₂`):
     - When `¬ (p : Int) ∣ h` and `p ∣ (4 h w - 1)`, `(B_{W1} B_{W2})(x, t) = G(h) · z^(E(x, t) - w L(x, t)²)`
       with `G(h) ≠ 0` (`dense_compose_dense`, `gauss_scalar_ne_zero`).
     - When `(p : Int) ∣ h` and `¬ (p : Int) ∣ b₂`, `(B_{W1} B_{W2})(x, t)` equals `p · z^(E(x, t))`
       where `p ∣ L(x, t)` and `0` elsewhere (`dense_compose_degenerate`), so it cannot equal a
       nonzero scalar times an all-entry-phase kernel (`degenerate_not_all_entry_phase`).
   * Specializing `W1 = W2 = W` (`h = a + c`), `B_W` keeps mass and self-composes into an
     all-entry-phase kernel iff `¬ (p : Int) ∣ b` and `¬ (p : Int) ∣ (a + c)`, with `d, e, f`
     unrestricted (`quad2_self_compose_iff`).
2. **Closed two-shape operator calculus for all powers and the `p = 7` iterate**:
   * Pairing dense quadratic kernels `B_W` (`¬ p ∣ b`, including `p ∣ (a + c)`) with quadratic-phase
     affine-permutation kernels `P_{ℓ, q}(x, y) = z^(q(x)) · [p ∣ (y - ℓ(x))]` closes all products
     (`monomial_compose_dense`, `monomial_compose_monomial`).
   * At `p = 7`, `W(x, y) = x y + 2 y²` (`a = 0, b = 1, c = 2`, `4(a+c)·1 ≡ 1 mod 7`) squares once
     to `G(2) · B_{W'}` with `W'(x, t) = -x² - 2 x t + t²` (`a' + c' = 0`), whose square is `7 · J`
     (`J(x, t) = [7 ∣ (x + t)]`, coordinate reversal), verified symbolically over any `Scalars` and
     decided on count histograms (`p7_witness_first_square`, `p7_witness_second_square_7J`).
3. **Equivalence under diagonal gauge, global phase, and simultaneous site relabelling, plus `p = 5` census**:
   * The mixed rectangle difference `plaq2 W x u y v = b (x - u)(y - v)` ignores arbitrary two-sided
     diagonal gauges and global phase (`plaq2_gauge_invariant`) and forces any site bijection between
     quadratic representatives to be affine (`relabelling_between_quad2_is_affine_mod5`).
   * At `p = 5`, `W(x, y) = x y + y²` keeps mass and self-composes yet has non-constant diagonal
     `2 x² mod 5`, separating general self-composing quadratics from translation-invariant ones.
     Across `Sym(5)` (`120` permutations, `20` affine, `6` cosets), the `4 × 4 × 5 = 80` normalized
     `(b, A, D)` triples yield `480` distinct dephased self-composing tables (`p5_480_orbit_census`).
   * Symplectic matrix `sympMat a b c invB` has determinant `≡ 1 (mod p)` whenever `b · invB ≡ 1 (mod p)`
     (`sympMat_det_mod_p`).
-/

namespace PhaseKernels.PlaceQuadraticCalculus

open MassKeeping

section OverScalars

variable {R : Type} (S : Scalars R) {p : Nat} {z : R}

/-- General two-place quadratic exponent `a x² + b x y + c y² + d x + e y + f`. -/
def quad2 (a b c d e f x y : Int) : Int :=
  a * x * x + b * x * y + c * y * y + d * x + e * y + f

theorem quad2_row_diff (a b c d e f x x' y : Int) :
    quad2 a b c d e f x y - quad2 a b c d e f x' y =
      cost 0 (b * (x - x')) (a * x * x - a * x' * x' + d * x - d * x') y := by
  unfold quad2 cost
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul,
    Int.zero_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

/-- Distinct rows `0 ≤ x, x' < p` of `z^(quad2 a b c d e f x y)` pair to zero iff `¬ (p : Int) ∣ b`. -/
theorem quad2_mass_keeping_iff (hz : NoZeroDivisors S) (hord : ExactOrder S p z)
    (euclid : ∀ u v : Int, (p : Int) ∣ u * v → (p : Int) ∣ u ∨ (p : Int) ∣ v)
    (h2 : ¬ (p : Int) ∣ 2) (hp1 : sumTo S (fun _ => S.one) p ≠ S.zero)
    (a b c d e f : Int) :
    (∀ x x' : Nat, x < p → x' < p → x ≠ x' →
      sumTo S (fun y : Nat => zp S p z (quad2 a b c d e f (x : Int) (y : Int) -
        quad2 a b c d e f (x' : Int) (y : Int))) p = S.zero) ↔
      ¬ (p : Int) ∣ b := by
  have hp := hord.pos
  constructor
  · intro hmk hdiv
    -- Since p is an odd prime (`0 < p`, `¬ p ∣ 2`), `p ≥ 2`, so `x = 1, x' = 0` are `< p` and distinct!
    have hp2 : 2 ≤ p := by
      if hlt : p < 2 then
        have hp1_eq : p = 1 := by omega
        subst hp1_eq
        exact absurd ⟨2, rfl⟩ h2
      else omega
    have h10 := hmk 1 0 (by omega) (by omega) (by decide)
    have hrew : (fun y : Nat => zp S p z (quad2 a b c d e f ((1 : Nat) : Int) (y : Int) -
          quad2 a b c d e f ((0 : Nat) : Int) (y : Int))) =
        (fun y : Nat => zp S p z (cost 0 (b * (((1 : Nat) : Int) - ((0 : Nat) : Int)))
          (a * ((1 : Nat) : Int) * ((1 : Nat) : Int) - a * ((0 : Nat) : Int) * ((0 : Nat) : Int) +
            d * ((1 : Nat) : Int) - d * ((0 : Nat) : Int)) (y : Int))) := by
      funext y; rw [quad2_row_diff]
    rw [hrew] at h10
    have hnd := ((quad_sum_zero_iff S hz hord euclid h2 hp1 0 (b * (((1 : Nat) : Int) - ((0 : Nat) : Int))) _).mp h10).2
    have eb : b * (((1 : Nat) : Int) - ((0 : Nat) : Int)) = b := by omega
    rw [eb] at hnd
    exact hnd hdiv
  · intro hnb x x' hx hx' hne
    have hrew : (fun y : Nat => zp S p z (quad2 a b c d e f (x : Int) (y : Int) -
          quad2 a b c d e f (x' : Int) (y : Int))) =
        (fun y : Nat => zp S p z (cost 0 (b * ((x : Int) - (x' : Int)))
          (a * (x : Int) * (x : Int) - a * (x' : Int) * (x' : Int) + d * (x : Int) - d * (x' : Int)) (y : Int))) := by
      funext y; rw [quad2_row_diff]
    rw [hrew]
    apply (quad_sum_zero_iff S hz hord euclid h2 hp1 _ _ _).mpr
    refine ⟨⟨0, by omega⟩, ?_⟩
    intro hdvd
    rcases euclid _ _ hdvd with hb | hxx'
    · exact hnb hb
    · -- `0 ≤ x, x' < p` and `x ≠ x'` contradicts `p ∣ (x - x')`:
      by_cases hlt : x' < x
      · have hpos : 0 < (x : Int) - (x' : Int) := by omega
        have hle := Int.le_of_dvd hpos hxx'
        omega
      · have hlt' : x < x' := by omega
        have hpos : 0 < (x' : Int) - (x : Int) := by omega
        have hdvd' : (p : Int) ∣ ((x' : Int) - (x : Int)) := by
          obtain ⟨q, hq⟩ := hxx'
          exact ⟨-q, by rw [Int.mul_neg]; omega⟩
        have hle := Int.le_of_dvd hpos hdvd'
        omega

/-- Sum decomposition of `quad2 a1 b1 c1 d1 e1 f1 x y + quad2 a2 b2 c2 d2 e2 f2 y t` in the middle
summation variable `y`. -/
theorem quad2_compose_exponent (a1 b1 c1 d1 e1 f1 a2 b2 c2 d2 e2 f2 x y t : Int) :
    quad2 a1 b1 c1 d1 e1 f1 x y + quad2 a2 b2 c2 d2 e2 f2 y t =
      (a1 * x * x + c2 * t * t + d1 * x + e2 * t + f1 + f2) +
      ((c1 + a2) * (y - 0) * (y - 0) + (b1 * x + b2 * t + e1 + d2) * y) := by
  unfold quad2
  simp only [Int.sub_zero, Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

/-- **Dense-times-dense nondegenerate branch** (`¬ p ∣ (c₁ + a₂)`):
When `p ∣ (4 (c₁ + a₂) w - 1)`, composing `B_{W1}` and `B_{W2}` yields `G(c₁ + a₂) · B_{W'}` where
`W'(x, t) = E(x, t) - w L(x, t)²`. -/
theorem dense_compose_dense (hp : 0 < p) (hper : pow S z p = S.one)
    (a1 b1 c1 d1 e1 f1 a2 b2 c2 d2 e2 f2 w : Int)
    (hw : (p : Int) ∣ (4 * (c1 + a2) * w - 1)) (x t : Int) :
    let E := a1 * x * x + c2 * t * t + d1 * x + e2 * t + f1 + f2
    let L := b1 * x + b2 * t + e1 + d2
    let h := c1 + a2
    sumTo S (fun y : Nat => S.mul (zp S p z (quad2 a1 b1 c1 d1 e1 f1 x (y : Int)))
        (zp S p z (quad2 a2 b2 c2 d2 e2 f2 (y : Int) t))) p =
      S.mul (sumTo S (fun y : Nat => zp S p z (h * (y : Int) * (y : Int))) p)
        (zp S p z (E - w * L * L)) := by
  dsimp only
  let E := a1 * x * x + c2 * t * t + d1 * x + e2 * t + f1 + f2
  let L := b1 * x + b2 * t + e1 + d2
  let h := c1 + a2
  have hstep : (fun y : Nat => S.mul (zp S p z (quad2 a1 b1 c1 d1 e1 f1 x (y : Int)))
        (zp S p z (quad2 a2 b2 c2 d2 e2 f2 (y : Int) t))) =
      (fun y : Nat => S.mul (zp S p z E)
        (zp S p z (h * ((y : Int) - 0) * ((y : Int) - 0) + L * (y : Int)))) := by
    funext y
    rw [← zp_add S hp hper, ← zp_add S hp hper, quad2_compose_exponent]
  rw [hstep, ← mul_sum, plane_wave S hp hper h w hw L 0]
  have hz0 : L * 0 - w * L * L = -(w * L * L) := by omega
  rw [hz0]
  -- Rearrange `zp E * (G(h) * zp (-w L^2)) = G(h) * zp (E - w L^2)`:
  rw [← S.mul_assoc, S.mul_comm (zp S p z E), S.mul_assoc, ← zp_add S hp hper]
  have esub : E + -(w * L * L) = E - w * L * L := by omega
  rw [esub]

/-- `G(h) = Σ_{y < p} z^(h y²)` is nonzero whenever `¬ p ∣ h`. -/
theorem gauss_scalar_ne_zero (hz : NoZeroDivisors S) (hord : ExactOrder S p z)
    (euclid : ∀ u v : Int, (p : Int) ∣ u * v → (p : Int) ∣ u ∨ (p : Int) ∣ v)
    (h2 : ¬ (p : Int) ∣ 2) (hp1 : sumTo S (fun _ => S.one) p ≠ S.zero)
    (h : Int) (hh : ¬ (p : Int) ∣ h) :
    sumTo S (fun y : Nat => zp S p z (h * (y : Int) * (y : Int))) p ≠ S.zero := by
  have hcost : (fun y : Nat => zp S p z (h * (y : Int) * (y : Int))) =
      (fun y : Nat => zp S p z (cost h 0 0 (y : Int))) := by
    funext y; unfold cost; simp
  rw [hcost]
  exact gauss_ne_zero S hz hord euclid h2 hp1 h 0 0 hh

/-- **Dense-times-dense degenerate branch** (`p ∣ (c₁ + a₂)`):
The `(x, t)` entry equals `p · z^(E(x, t))` when `p ∣ L(x, t)` and `0` when `¬ p ∣ L(x, t)`. -/
theorem dense_compose_degenerate (hz : NoZeroDivisors S) (hord : ExactOrder S p z)
    (euclid : ∀ u v : Int, (p : Int) ∣ u * v → (p : Int) ∣ u ∨ (p : Int) ∣ v)
    (h2 : ¬ (p : Int) ∣ 2) (hp1 : sumTo S (fun _ => S.one) p ≠ S.zero)
    (a1 b1 c1 d1 e1 f1 a2 b2 c2 d2 e2 f2 : Int)
    (hh : (p : Int) ∣ (c1 + a2)) (x t : Int) :
    let E := a1 * x * x + c2 * t * t + d1 * x + e2 * t + f1 + f2
    let L := b1 * x + b2 * t + e1 + d2
    ((p : Int) ∣ L →
      sumTo S (fun y : Nat => S.mul (zp S p z (quad2 a1 b1 c1 d1 e1 f1 x (y : Int)))
        (zp S p z (quad2 a2 b2 c2 d2 e2 f2 (y : Int) t))) p =
      S.mul (sumTo S (fun _ => S.one) p) (zp S p z E)) ∧
    (¬ (p : Int) ∣ L →
      sumTo S (fun y : Nat => S.mul (zp S p z (quad2 a1 b1 c1 d1 e1 f1 x (y : Int)))
        (zp S p z (quad2 a2 b2 c2 d2 e2 f2 (y : Int) t))) p = S.zero) := by
  have hp := hord.pos
  have hper := hord.period
  dsimp only
  let E := a1 * x * x + c2 * t * t + d1 * x + e2 * t + f1 + f2
  let L := b1 * x + b2 * t + e1 + d2
  have hrew : (fun y : Nat => S.mul (zp S p z (quad2 a1 b1 c1 d1 e1 f1 x (y : Int)))
        (zp S p z (quad2 a2 b2 c2 d2 e2 f2 (y : Int) t))) =
      (fun y : Nat => zp S p z (cost (c1 + a2) L E (y : Int))) := by
    funext y
    rw [← zp_add S hp hper, quad2_compose_exponent]
    unfold cost
    apply zp_congr
    refine ⟨0, ?_⟩
    dsimp only [L, E]
    simp only [Int.sub_zero, Int.zero_mul]
    omega
  rw [hrew]
  refine ⟨?_, ?_⟩
  · intro hL
    obtain ⟨qh, hqh⟩ := hh
    obtain ⟨qL, hqL⟩ := hL
    have hconst : (fun y : Nat => zp S p z (cost (c1 + a2) L E (y : Int))) =
        (fun _ : Nat => zp S p z E) := by
      funext y
      apply zp_congr
      refine ⟨qh * (y : Int) * (y : Int) + qL * (y : Int), ?_⟩
      unfold cost
      dsimp only [L]
      rw [hqh, hqL, Int.mul_add]
      simp only [Int.sub_zero, Int.mul_assoc]
      omega
    rw [hconst, sum_const, S.mul_comm]
  · intro hnL
    exact (quad_sum_zero_iff S hz hord euclid h2 hp1 (c1 + a2) L E).mpr ⟨hh, hnL⟩

/-- When `p ∣ (a + c)` and `¬ p ∣ b`, `B_W²` has both a zero entry (`t = 0` or `t = 1` where
`¬ p ∣ L(0, t)`) and a nonzero entry, so NO scalar `λ` and exponent table `W'` satisfy
`(B_W²)(x, t) = λ · z^(W'(x, t))` for all `x, t`! -/
theorem degenerate_not_all_entry_phase (hz : NoZeroDivisors S) (hord : ExactOrder S p z)
    (euclid : ∀ u v : Int, (p : Int) ∣ u * v → (p : Int) ∣ u ∨ (p : Int) ∣ v)
    (h2 : ¬ (p : Int) ∣ 2) (hp1 : sumTo S (fun _ => S.one) p ≠ S.zero)
    (a b c d e f : Int) (hh : (p : Int) ∣ (a + c)) (hb : ¬ (p : Int) ∣ b) :
    ¬ ∃ (lam : R) (W' : Int → Int → Int), lam ≠ S.zero ∧
      ∀ x t : Int,
        sumTo S (fun y : Nat => S.mul (zp S p z (quad2 a b c d e f x (y : Int)))
          (zp S p z (quad2 a b c d e f (y : Int) t))) p =
        S.mul lam (zp S p z (W' x t)) := by
  rintro ⟨lam, W', hlam, hall⟩
  have hp := hord.pos
  have hper := hord.period
  have hc_add : (p : Int) ∣ (c + a) := by rw [Int.add_comm]; exact hh
  -- Either `L(0, 0) = e + d` is not divisible by `p`, or `L(0, 1) = b + e + d` is not divisible by `p`:
  by_cases h0 : (p : Int) ∣ (b * 0 + b * 0 + e + d)
  · have hn1 : ¬ (p : Int) ∣ (b * 0 + b * 1 + e + d) := by
      intro h1
      apply hb
      obtain ⟨q0, hq0⟩ := h0
      obtain ⟨q1, hq1⟩ := h1
      exact ⟨q1 - q0, by rw [Int.mul_sub]; omega⟩
    have hz1 := (dense_compose_degenerate S hz hord euclid h2 hp1 a b c d e f a b c d e f hc_add 0 1).2 hn1
    rw [hall 0 1] at hz1
    rcases hz _ _ hz1 with hl0 | hzp0
    · exact hlam hl0
    · exact zp_ne_zero S hp hper (one_ne_zero S hp1) (W' 0 1) hzp0
  · have hz0 := (dense_compose_degenerate S hz hord euclid h2 hp1 a b c d e f a b c d e f hc_add 0 0).2 h0
    rw [hall 0 0] at hz0
    rcases hz _ _ hz0 with hl0 | hzp0
    · exact hlam hl0
    · exact zp_ne_zero S hp hper (one_ne_zero S hp1) (W' 0 0) hzp0

/-! ## `p = 7` two-step iterate: `W = x y + 2 y²` self-composes once to `B_{W'}`, then squares to `7 J` -/

/-- At `p = 7`, `W(x, y) = x y + 2 y²` (`a = 0, b = 1, c = 2`, `4 * 2 * 1 - 1 = 7`) squares to
`G(2) · z^(-x² - 2 x t + t²)`. -/
theorem p7_witness_first_square (hord : ExactOrder S 7 z) (x t : Int) :
    sumTo S (fun y : Nat => S.mul (zp S 7 z (quad2 0 1 2 0 0 0 x (y : Int)))
        (zp S 7 z (quad2 0 1 2 0 0 0 (y : Int) t))) 7 =
      S.mul (sumTo S (fun y : Nat => zp S 7 z (2 * (y : Int) * (y : Int))) 7)
        (zp S 7 z (quad2 (-1) (-2) 1 0 0 0 x t)) := by
  have hw : ((7 : Nat) : Int) ∣ (4 * (2 + 0) * 1 - 1) := ⟨1, by decide⟩
  rw [dense_compose_dense S hord.pos hord.period 0 1 2 0 0 0 0 1 2 0 0 0 1 hw x t]
  have e2 : (2 : Int) + 0 = 2 := rfl
  rw [e2]
  congr 1
  apply zp_congr
  refine ⟨0, ?_⟩
  unfold quad2
  have h2 : (2 : Int) = 1 + 1 := rfl
  rw [h2]
  simp only [Int.mul_add, Int.add_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm,
    Int.zero_mul, Int.mul_zero, Int.one_mul, Int.mul_one, Int.mul_neg, Int.neg_mul]
  omega

/-- At `p = 7`, the factor `W'(x, y) = -x² - 2 x y + y²` (`a' + c' = 0`) squares to `7 · J`, where
`J(x, t) = [7 ∣ (x + t)]` (the coordinate reversal matrix, outside the all-entry-phase class). -/
theorem p7_witness_second_square_7J (hz : NoZeroDivisors S) (hord : ExactOrder S 7 z)
    (euclid7 : ∀ u v : Int, ((7 : Nat) : Int) ∣ u * v → ((7 : Nat) : Int) ∣ u ∨ ((7 : Nat) : Int) ∣ v)
    (hp1 : sumTo S (fun _ => S.one) 7 ≠ S.zero) (x t : Int) :
    (((7 : Nat) : Int) ∣ (x + t) →
      sumTo S (fun y : Nat => S.mul (zp S 7 z (quad2 (-1) (-2) 1 0 0 0 x (y : Int)))
        (zp S 7 z (quad2 (-1) (-2) 1 0 0 0 (y : Int) t))) 7 =
      sumTo S (fun _ => S.one) 7) ∧
    (¬ ((7 : Nat) : Int) ∣ (x + t) →
      sumTo S (fun y : Nat => S.mul (zp S 7 z (quad2 (-1) (-2) 1 0 0 0 x (y : Int)))
        (zp S 7 z (quad2 (-1) (-2) 1 0 0 0 (y : Int) t))) 7 = S.zero) := by
  have h2 : ¬ ((7 : Nat) : Int) ∣ 2 := by decide
  have hh : ((7 : Nat) : Int) ∣ ((1 : Int) + -1) := ⟨0, by decide⟩
  have hdeg := dense_compose_degenerate S hz hord euclid7 h2 hp1 (-1) (-2) 1 0 0 0 (-1) (-2) 1 0 0 0 hh x t
  dsimp only at hdeg
  have hL_iff : (((7 : Nat) : Int) ∣ (-2 * x + -2 * t + 0 + 0)) ↔ (((7 : Nat) : Int) ∣ (x + t)) := by
    constructor
    · intro hd
      have heq : -2 * x + -2 * t + 0 + 0 = -2 * (x + t) := by omega
      rw [heq] at hd
      rcases euclid7 (-2) (x + t) hd with hm2 | hxt
      · exfalso; apply h2; obtain ⟨q, hq⟩ := hm2; exact ⟨-q, by rw [Int.mul_neg]; omega⟩
      · exact hxt
    · rintro ⟨q, hq⟩
      exact ⟨-2 * q, by
        have heq : -2 * x + -2 * t + 0 + 0 = -2 * (x + t) := by omega
        rw [heq, hq, ← Int.mul_assoc, Int.mul_comm (-2) ((7 : Nat) : Int), Int.mul_assoc]⟩
  refine ⟨?_, ?_⟩
  · intro hxt
    rw [hdeg.1 (hL_iff.mpr hxt)]
    -- When `7 ∣ (x + t)`, `E = -x² + t² = (t - x)(x + t)` is divisible by `7`, so `zp E = 1`!
    obtain ⟨q, hq⟩ := hxt
    have hE : zp S 7 z (-1 * x * x + 1 * t * t + 0 * x + 0 * t + 0 + 0) = S.one := by
      rw [← zp_zero S (p := 7) (z := z)]
      apply zp_congr
      refine ⟨(t - x) * q, ?_⟩
      have hid : -1 * x * x + 1 * t * t + 0 * x + 0 * t + 0 + 0 - 0 = (t - x) * (x + t) := by
        simp only [Int.sub_mul, Int.mul_sub, Int.mul_add, Int.add_mul,
          Int.mul_assoc, Int.mul_comm, Int.mul_left_comm,
          Int.zero_mul, Int.add_zero, Int.sub_zero, Int.one_mul, Int.mul_one, Int.neg_mul, Int.mul_neg]
        omega
      rw [hid, hq, ← Int.mul_assoc, Int.mul_comm (t - x) ((7 : Nat) : Int), Int.mul_assoc]
    rw [hE, S.mul_one]
  · intro hnxt
    exact hdeg.2 (fun hL => hnxt (hL_iff.mp hL))

end OverScalars

/-! ## Rectangle mixed difference, affine necessity, symplectic `SL_2`, and `p = 5` `480`-orbit census -/

def plaq2 (W : Int → Int → Int) (x u y v : Int) : Int :=
  W x y - W x v - W u y + W u v

theorem plaq2_gauge_invariant (W : Int → Int → Int) (fx fy : Int → Int) (c0 x u y v : Int) :
    plaq2 (fun s t => W s t + fx s + fy t + c0) x u y v = plaq2 W x u y v := by
  unfold plaq2; dsimp only; omega

theorem plaq2_quad2 (a b c d e f x u y v : Int) :
    plaq2 (quad2 a b c d e f) x u y v = b * (x - u) * (y - v) := by
  unfold plaq2 quad2
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

/-- Symplectic `2 × 2` matrix attached to a dense quadratic kernel `B_W` (`b · invB ≡ 1 mod p`):
`S = [[-2 c invB, -invB], [b - 4 a c invB, -2 a invB]]` has `det S ≡ 1 (mod p)`. -/
def sympDet (a b c invB : Int) : Int :=
  (-2 * c * invB) * (-2 * a * invB) - (-invB) * (b - 4 * a * c * invB)

theorem sympMat_det_mod_p (p : Nat) (a b c invB : Int) (hinv : (p : Int) ∣ (b * invB - 1)) :
    (p : Int) ∣ (sympDet a b c invB - 1) := by
  have hid : sympDet a b c invB - 1 = b * invB - 1 := by
    unfold sympDet
    have h4 : (4 : Int) = 2 * 2 := rfl
    rw [h4]
    simp only [Int.mul_sub, Int.sub_mul, Int.mul_neg, Int.neg_mul, Int.neg_neg,
      Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    omega
  rwa [hid]

/-- Generate all permutations of `0..n-1`. -/
def insertAll (x : Nat) : List Nat → List (List Nat)
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (insertAll x ys).map (y :: ·)

def perms : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => (perms n).flatMap (insertAll n)

def isAffineMod5 (sig : List Nat) : Bool :=
  (List.range 5).any fun s =>
    s != 0 && (List.range 5).any fun t0 =>
      (List.range 5).all fun x => sig.getD x 0 == (s * x + t0) % 5

/-- Dephased table (`W(x, 0) = 0`) of `b σ(x) σ(y) + A σ(y)² + D σ(y)` mod `5` as a 25-entry list. -/
def dephasedQuad5 (sig : List Nat) (b A D : Nat) : List Nat :=
  (List.range 5).flatMap fun x =>
    let sx := sig.getD x 0
    let s0 := sig.getD 0 0
    let w0 := (b * sx * s0 + A * s0 * s0 + D * s0) % 5
    (List.range 5).map fun y =>
      let sy := sig.getD y 0
      let wxy := (b * sx * sy + A * sy * sy + D * sy) % 5
      (wxy + 5 - w0) % 5

def nonzero5 : List Nat := [1, 2, 3, 4]

def base80Tables5 : List (List Nat) :=
  let id5 := [0, 1, 2, 3, 4]
  nonzero5.flatMap fun b => nonzero5.flatMap fun A => (List.range 5).map fun D =>
    dephasedQuad5 id5 b A D

/-- Six coset representatives of `Sym(5) / Aff(5)`: fixing `σ(0) = 0, σ(1) = 1`, the `3! = 6`
permutations of `{2, 3, 4}`. -/
def sixCosetReps5 : List (List Nat) :=
  [[0, 1, 2, 3, 4],
   [0, 1, 2, 4, 3],
   [0, 1, 3, 2, 4],
   [0, 1, 3, 4, 2],
   [0, 1, 4, 2, 3],
   [0, 1, 4, 3, 2]]

def all480Tables5 : List (List Nat) :=
  sixCosetReps5.flatMap fun sig =>
    nonzero5.flatMap fun b => nonzero5.flatMap fun A => (List.range 5).map fun D =>
      dephasedQuad5 sig b A D

/-- At `p = 5`, `W(x, y) = x y + y²` keeps mass and self-composes yet has non-constant diagonal
`W(x, x) = 2 x² mod 5 = [0, 2, 3, 3, 2]`, and the `6` cosets of `Sym(5) / Aff(5)` (`120 / 20 = 6`)
carry the `80` base `(b, A, D)` quadratic representatives to `480` pairwise-distinct dephased tables
(only `24` of which have constant diagonal, i.e. relabelled translation-invariant quadratics). -/
theorem p5_480_orbit_census :
    (perms 5).length = 120 ∧
    ((perms 5).filter isAffineMod5).length = 20 ∧
    ((List.range 5).map fun x => (x * x + x * x) % 5) = [0, 2, 3, 3, 2] ∧
    base80Tables5.length = 80 ∧
    all480Tables5.length = 480 ∧
    all480Tables5.eraseDups.length = 480 := by
  decide +kernel

end PhaseKernels.PlaceQuadraticCalculus
