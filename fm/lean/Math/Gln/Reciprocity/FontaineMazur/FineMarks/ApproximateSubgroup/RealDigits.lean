import Gln.Reciprocity.FontaineMazur.FineMarks.LevelHomomorphisms

noncomputable section

open Function Set Real NumberField

namespace FontaineMazurTheory.Boxes.Base

variable (B : Base) {k m n : ℕ} (a : 𝓞 B.E) (c r : B.Space)

private theorem emb_floor_eq : B.emb (B.floor r) = ZSpan.floor B.basis r :=
  invFun_eq (B.exists_basis.choose_spec.le (ZSpan.floor B.basis r).2)

private theorem floor_add_int : B.floor (r + B.emb a) = B.floor r + a := B.emb_injective <| by
  have := ZSpan.fract_add_ZSpan B.basis r (B.exists_basis.choose_spec.ge ⟨a, rfl⟩)
  simp only [ZSpan.fract_apply, ← emb_floor_eq] at this
  rw [map_add]
  linear_combination -this

private theorem floor_int : B.floor (B.emb a) = a := B.emb_injective <| by
  rw [emb_floor_eq]
  exact ZSpan.floor_eq_self_of_mem _ _ (B.exists_basis.choose_spec.ge ⟨a, rfl⟩)

private theorem toTorus_lift_eq (x : B.Torus) : B.toTorus (B.lift x) = x := by
  rw [lift, ZSpan.fract_apply, ← emb_floor_eq, map_sub, toTorus_emb, sub_zero]
  exact (B.toTorus_surjective x).choose_spec

theorem exists_cell_bound : ∃ C : ℝ, (∀ r, ‖r - B.emb (B.floor r)‖ ≤ C) ∧ ∀ x, ‖B.lift x‖ ≤ C :=
  ⟨_, fun r => by rw [emb_floor_eq]; exact ZSpan.norm_fract_le B.basis r, fun _ => ZSpan.norm_fract_le _ _⟩

def ofInt (n : ℕ) : 𝓞 B.E →+ B.Digits n :=
  .mk' (fun a => Submodule.Quotient.mk (algebraMap _ B.Adic a)) (by simp)

def ofReal (n : ℕ) (r : B.Space) : B.Digits n := B.ofInt n (B.floor r)

def toReal (z : B.Digits n) : B.Space := B.radix ^ n * B.seed z

def toInt (z : B.Digits n) : 𝓞 B.E := B.floor (B.toReal z)

def leading (t : ℕ) (x : B.Torus) : B.Digits t := B.ofReal t (B.radix ^ t * B.lift x)

theorem ofInt_apply : B.ofInt n a = Submodule.Quotient.mk (algebraMap _ B.Adic a) := rfl

theorem mul_eq (z : B.Digits m) : B.mul c m n z = B.ofReal n (c * B.toReal z) := rfl

theorem ofInt_mul (b : 𝓞 B.E) : B.ofInt n (a * b) = algebraMap _ B.Adic a • B.ofInt n b := by
  rw [ofInt_apply, map_mul]; rfl

theorem ofInt_eq_zero : B.ofInt n a = 0 ↔ B.ϖ ^ n ∣ a := by
  rw [ofInt_apply, mk_eq_zero, ← gen_pow_dvd_iff]
  exact exists_congr fun _ => eq_comm

theorem ofInt_surjective (n : ℕ) : Surjective (B.ofInt n) := fun z => by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  obtain ⟨a, y, e⟩ := B.exists_dvd_sub n x
  exact ⟨a, (sub_eq_zero.1 (B.mk_eq_zero.2 ⟨y, e.symm⟩)).symm⟩

theorem shift_ofInt : B.shift m n (B.ofInt m a) = B.ofInt n (B.ϖ ^ (n - m) * a) := by
  simp only [ofInt_apply, shift_mk, map_mul, map_pow, algebraMap_ϖ, smul_eq_mul]

theorem read_ofInt : B.read n .id (B.ofInt n a) = B.toTorus (B.emb a / B.radix ^ n) := B.frac_algebraMap n a

@[simp] theorem ofReal_emb : B.ofReal n (B.emb a) = B.ofInt n a := by rw [ofReal, floor_int]

@[simp] theorem ofReal_zero : B.ofReal n 0 = 0 := by simpa using B.ofReal_emb (n := n) 0

theorem ofReal_add_emb : B.ofReal n (r + B.emb a) = B.ofReal n r + B.ofInt n a := by
  rw [ofReal, floor_add_int, map_add, ofReal]

theorem ofReal_add_radix_mul : B.ofReal n (r + B.radix ^ n * B.emb a) = B.ofReal n r := by
  simpa [(B.ofInt_eq_zero (B.ϖ ^ n * a)).2 (dvd_mul_right ..)] using B.ofReal_add_emb (n := n) (B.ϖ ^ n * a) r

theorem exists_lift_eq_add : ∃ e, B.lift (B.toTorus r) = r + B.emb e :=
  (B.toTorus_eq_zero (z := B.lift (B.toTorus r) - r).1 (by simp [toTorus_lift_eq])).imp fun _ h => by simp [h]

@[simp] theorem radix_pow_mul_div_self : B.radix ^ n * (r / B.radix ^ n) = r := by ext w; simp [mul_div_cancel₀]

@[simp] theorem div_radix_pow_mul_self : r / B.radix ^ n * B.radix ^ n = r := by ext w; simp

@[simp] theorem mul_radix_pow_div_self : r * B.radix ^ n / B.radix ^ n = r := by ext w; simp

theorem toReal_div (z : B.Digits n) : B.toReal z / B.radix ^ n = B.seed z := by
  rw [toReal, mul_comm, mul_radix_pow_div_self]

theorem exists_toReal_ofInt (n : ℕ) : ∃ e, B.toReal (B.ofInt n a) = B.emb a + B.radix ^ n * B.emb e :=
  (B.exists_lift_eq_add (B.emb a / B.radix ^ n)).imp fun _ h => by
    rw [toReal, seed, read_ofInt, h, mul_add, radix_pow_mul_div_self]

@[simp] theorem emb_toInt (z : B.Digits n) : B.emb (B.toInt z) = B.toReal z := by
  obtain ⟨a, rfl⟩ := B.ofInt_surjective n z
  obtain ⟨e, h⟩ := B.exists_toReal_ofInt a n
  rw [toInt, h, radix, ← map_pow, ← map_mul, ← map_add, floor_int]

@[simp] theorem ofReal_toReal (z : B.Digits n) : B.ofReal n (B.toReal z) = z := by
  obtain ⟨a, rfl⟩ := B.ofInt_surjective n z
  obtain ⟨e, h⟩ := B.exists_toReal_ofInt a n
  rw [h, ofReal_add_radix_mul, ofReal_emb]

@[simp] theorem ofInt_toInt (z : B.Digits n) : B.ofInt n (B.toInt z) = z := B.ofReal_toReal z

theorem mul_emb (z : B.Digits m) : B.mul (B.emb a) m n z = B.ofInt n (a * B.toInt z) := by
  rw [mul_eq, ← emb_toInt, ← map_mul, ofReal_emb]

theorem mul_emb_self (z : B.Digits n) : B.mul (B.emb a) n n z = algebraMap _ B.Adic a • z := by
  rw [mul_emb, ofInt_mul, ofInt_toInt]

@[simp] theorem one_mul_digits (z : B.Digits n) : B.mul 1 n n z = z := by simp [mul_eq]

@[simp] theorem zero_mul_digits (z : B.Digits m) : B.mul 0 m n z = 0 := by simp [mul_eq]

theorem shift_eq_mul (z : B.Digits m) : B.shift m n z = B.mul (B.radix ^ (n - m)) m n z := by
  rw [radix, ← map_pow, mul_emb, ← shift_ofInt, ofInt_toInt]

theorem shift_ofReal (le : n ≤ m) : B.shift m n (B.ofReal m r) = B.ofReal n r := by
  simp [ofReal, shift_ofInt, Nat.sub_eq_zero_of_le le]

theorem shift_mul_of_le (le : n ≤ m) (z : B.Digits k) : B.shift m n (B.mul c k m z) = B.mul c k n z :=
  B.shift_ofReal _ le

theorem mul_shift_of_le (le : k ≤ m) (z : B.Digits k) :
    B.mul c m n (B.shift k m z) = B.mul (c * B.radix ^ (m - k)) k n z := by
  rw [mul_eq, mul_eq, toReal, toReal, seed, B.read_shift le, ← pow_sub_mul_pow _ le]
  simp only [seed, mul_assoc]

theorem mul_ofInt {b : 𝓞 B.E} (h : c * B.radix ^ m = B.radix ^ n * B.emb b) :
    B.mul c m n (B.ofInt m a) = B.ofReal n (c * B.emb a) := by
  obtain ⟨e, he⟩ := B.exists_toReal_ofInt a m
  rw [mul_eq, he, mul_add, ← mul_assoc, h, mul_assoc, ← map_mul, ofReal_add_radix_mul]

theorem leading_toTorus (t : ℕ) : B.leading t (B.toTorus r) = B.ofReal t (B.radix ^ t * r) := by
  obtain ⟨e, h⟩ := B.exists_lift_eq_add r
  rw [leading, h, mul_add, ofReal_add_radix_mul]

theorem leading_toTorus_seed (t : ℕ) (z : B.Digits n) :
    B.leading t (B.toTorus (c * B.seed z)) = B.mul (c * B.radix ^ t / B.radix ^ n) n t z := by
  rw [leading_toTorus, mul_eq, toReal, ← mul_assoc (_ / _), div_radix_pow_mul_self]
  congr 1; ring

theorem leading_read {M : Type} [AddCommGroup M] [Module B.Adic M] (t : ℕ) (l : M →ₗ[B.Adic] B.Adic)
    (f : B.Level M n) : B.leading t (B.read n l f) = B.mul (B.radix ^ t / B.radix ^ n) n t (B.atLevel n l f) := by
  rw [leading, mul_eq, toReal, ← mul_assoc, div_radix_pow_mul_self, seed, read_atLevel]

@[simp] theorem leading_read_self {M : Type} [AddCommGroup M] [Module B.Adic M] (l : M →ₗ[B.Adic] B.Adic)
    (f : B.Level M n) : B.leading n (B.read n l f) = B.atLevel n l f := by
  rw [← read_atLevel]
  exact B.ofReal_toReal _

theorem leading_add_read (x : B.Torus) (z : B.Digits n) : B.leading n (x + B.read n .id z) = B.leading n x + z := by
  obtain ⟨a, rfl⟩ := B.ofInt_surjective n z
  obtain ⟨r, rfl⟩ := B.toTorus_surjective x
  rw [read_ofInt, ← map_add, leading_toTorus, leading_toTorus, mul_add, radix_pow_mul_div_self, ofReal_add_emb]

theorem read_leading (t : ℕ) (x : B.Torus) : B.read t .id (B.leading t x) = B.round t x := by
  obtain ⟨r, rfl⟩ := B.toTorus_surjective x
  have lift (r) : B.lift (B.toTorus r) = r - B.emb (B.floor r) := by
    obtain ⟨e, h⟩ := B.exists_lift_eq_add r
    have := congrArg (ZSpan.fract B.basis) h
    rwa [ZSpan.fract_add_ZSpan B.basis _ (B.exists_basis.choose_spec.ge ⟨e, rfl⟩), lift, ZSpan.fract_fract, ← lift,
      ZSpan.fract_apply, ← emb_floor_eq] at this
  rw [leading_toTorus, ofReal, read_ofInt, round, smul_toTorus, lift, ← map_sub]
  congr 1
  ext w
  simp [sub_div]

theorem round_eq_round_iff {t : ℕ} {x y : B.Torus} : B.round t x = B.round t y ↔ B.leading t x = B.leading t y := by
  rw [← read_leading, ← read_leading]
  exact (LeftInverse.injective (g := B.leading t) B.ofReal_toReal).eq_iff

theorem finite_box {R : InfinitePlace B.E → ℝ} (one_le : ∀ w, 1 ≤ R w) :
    {a | ∀ w, ‖B.emb a w‖ ≤ R w}.Finite ∧ log {a | ∀ w, ‖B.emb a w‖ ≤ R w}.ncard ≤ ∑ w, 2 * log (7 * R w) := by
  let f (a : 𝓞 B.E) (w) : ℤ × ℤ := (⌊2 * (B.emb a w).re⌋, ⌊2 * (B.emb a w).im⌋)
  have inj : Injective f := fun a b e => by
    by_contra ne
    have lt (w : InfinitePlace B.E) : w (a - b : 𝓞 B.E) < 1 := by
      have h := Int.abs_sub_lt_one_of_floor_eq_floor (congrArg Prod.fst (congr_fun e w))
      have k := Int.abs_sub_lt_one_of_floor_eq_floor (congrArg Prod.snd (congr_fun e w))
      rw [← B.norm_emb_apply, map_sub]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
      simp only [Pi.sub_apply, Complex.sub_re, Complex.sub_im]
      grind
    exact (lt (Classical.arbitrary _)).not_ge (InfinitePlace.one_le_of_lt_one (sub_ne_zero.2 ne) fun w _ => lt w)
  let side (w) : Finset ℤ := .Icc (-⌈2 * R w⌉₊) ⌈2 * R w⌉₊
  have mem (w) {x : ℝ} (h : |x| ≤ R w) : ⌊2 * x⌋ ∈ side w := by
    have := Nat.le_ceil (2 * R w)
    rw [Finset.mem_Icc, Int.le_floor, Int.floor_le_iff]
    push_cast
    grind
  have maps : MapsTo f {a | ∀ w, ‖B.emb a w‖ ≤ R w} (Fintype.piFinset fun w => side w ×ˢ side w) := fun a h =>
    Fintype.mem_piFinset.2 fun w => Finset.mk_mem_product (mem w ((Complex.abs_re_le_norm _).trans (h w)))
      (mem w ((Complex.abs_im_le_norm _).trans (h w)))
  have finite := Finite.of_injOn maps inj.injOn (Finset.finite_toSet _)
  have pos (w) : 0 < R w := one_pos.trans_le (one_le w)
  refine ⟨finite, (log_le_iff_le_exp (Nat.cast_pos.2 ((ncard_pos finite).2 ⟨0, fun w => by simp [(pos w).le]⟩))).2 ?_⟩
  grw [ncard_le_ncard_of_injOn f maps inj.injOn, ncard_coe_finset, Fintype.card_piFinset, exp_sum, Nat.cast_prod]
  gcongr with w
  have := pos w
  have le : ((side w).card : ℝ) ≤ 7 * R w := by
    rw [show (side w).card = 2 * ⌈2 * R w⌉₊ + 1 by rw [Int.card_Icc]; omega]
    push_cast
    linarith [Nat.ceil_lt_add_one (a := 2 * R w) (by positivity), one_le w]
  rw [two_mul, exp_add, exp_log (by positivity), Finset.card_product, Nat.cast_mul]
  gcongr

end FontaineMazurTheory.Boxes.Base
