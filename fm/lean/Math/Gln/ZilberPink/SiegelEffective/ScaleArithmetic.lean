import Gln.ZilberPink.SiegelEffective.IntermediateStatements

set_option autoImplicit false
namespace SiegelEffective

theorem tw_eq (k x : ℕ) : powerTower k x = KhovanskiiBound.tw k x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [powerTower, KhovanskiiBound.tw, ih]
theorem tw_succ (k x : ℕ) : powerTower (k + 1) x = 2 ^ powerTower k x := rfl
theorem tw_tw (a b x : ℕ) : powerTower a (powerTower b x) = powerTower (a + b) x := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [tw_succ, ih, Nat.add_right_comm, tw_succ]
theorem tw_mono_left {a b : ℕ} (h : a ≤ b) (x : ℕ) : powerTower a x ≤ powerTower b x :=
  monotone_nat_of_le_succ (f := fun k => powerTower k x) (fun _ => Nat.lt_two_pow_self.le) h
theorem le_tw (k x : ℕ) : x ≤ powerTower k x := tw_mono_left (Nat.zero_le k) x
theorem tw_mono (k : ℕ) {x y : ℕ} (h : x ≤ y) : powerTower k x ≤ powerTower k y := by
  induction k with
  | zero => exact h
  | succ k ih => exact Nat.pow_le_pow_right two_pos ih
theorem E_succ (k R : ℕ) : E (k + 1) R = powerTower (E k R) (E k R) := rfl
theorem E_zero (R : ℕ) : E 0 R = R := rfl
theorem E_E (a b R : ℕ) : E a (E b R) = E (a + b) R := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [E_succ, ih, Nat.add_right_comm, E_succ]
theorem E_mono_left {a b : ℕ} (h : a ≤ b) (R : ℕ) : E a R ≤ E b R :=
  monotone_nat_of_le_succ (f := fun k => E k R) (fun _ => le_tw _ _) h
theorem le_E (k R : ℕ) : R ≤ E k R := E_mono_left (Nat.zero_le k) R
theorem E_mono (k : ℕ) {R R' : ℕ} (h : R ≤ R') : E k R ≤ E k R' := by
  induction k with
  | zero => exact h
  | succ k ih => exact (tw_mono_left ih _).trans (tw_mono _ ih)
theorem Big.mono {R R' : ℕ} (h : Big R) (h' : R ≤ R') : Big R' := le_trans h h'
theorem Big.E {R : ℕ} (h : Big R) (k : ℕ) : Big (E k R) := h.mono (le_E k R)
theorem up {a j k R : ℕ} (h : a ≤ E j R) (hjk : j ≤ k := by norm_num) : a ≤ E k R := h.trans (E_mono_left hjk R)
theorem up0 {a R : ℕ} (k : ℕ) (h : a ≤ R) : a ≤ E k R := h.trans (le_E k R)
theorem upR {x : ℝ} {j k R : ℕ} (h : x ≤ E j R) (hjk : j ≤ k := by norm_num) : x ≤ E k R :=
  h.trans (Nat.cast_le.2 (E_mono_left hjk R))
theorem real_le_E_of_le {x : ℝ} {R : ℕ} (k : ℕ) (h : x ≤ R) : x ≤ E k R := h.trans (Nat.cast_le.2 (le_E k R))

def Le (j R a : ℕ) : Prop := Big R → a ≤ powerTower j R
theorem sq_le {x : ℕ} (h : Big x) : x * x ≤ 2 ^ x := by
  have h4 : 4 ≤ x := le_trans (by norm_num) h
  clear h
  induction x, h4 using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; nlinarith
theorem Big.tw {R : ℕ} (h : Big R) (j : ℕ) : Big (powerTower j R) := h.mono (le_tw j R)
namespace Le
variable {j R a b : ℕ}
theorem atom (h : a ≤ R) : Le j R a := fun _ => h.trans (le_tw j R)
theorem num (h : a ≤ 65536 := by norm_num) : Le j R a := fun hR => (h.trans hR).trans (le_tw j R)
theorem lit (h : a ≤ 65536) : Le j R a := num h
theorem of_le (h : a ≤ b) (hb : Le j R b) : Le j R a := fun hR => h.trans (hb hR)
theorem mono {k : ℕ} (h : Le j R a) (hjk : j ≤ k := by norm_num) : Le k R a := fun hR => (h hR).trans (tw_mono_left hjk R)
theorem mul (ha : Le j R a) (hb : Le j R b) : Le (j + 1) R (a * b) := fun hR =>
  (Nat.mul_le_mul (ha hR) (hb hR)).trans (sq_le (hR.tw j))
theorem add (ha : Le j R a) (hb : Le j R b) : Le (j + 1) R (a + b) := fun hR => by
  have h1 := ha hR; have h2 := hb hR; have h3 := sq_le (hR.tw j); have h4 : 65536 ≤ powerTower j R := hR.tw j
  rw [tw_succ]; nlinarith
theorem pow (ha : Le j R a) (hb : Le j R b) : Le (j + 2) R (a ^ b) := fun hR => by
  calc a ^ b ≤ (2 ^ powerTower j R) ^ b := Nat.pow_le_pow_left ((ha hR).trans Nat.lt_two_pow_self.le) b
    _ = 2 ^ (powerTower j R * b) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ powerTower (j + 1) R := Nat.pow_le_pow_right two_pos ((Nat.mul_le_mul_left _ (hb hR)).trans (sq_le (hR.tw j)))
theorem fact (ha : Le j R a) : Le (j + 2) R a.factorial := (ha.pow ha).of_le a.factorial_le_pow
theorem max (ha : Le j R a) (hb : Le j R b) : Le j R (max a b) := fun hR => max_le (ha hR) (hb hR)
theorem sub (ha : Le j R a) : Le j R (a - b) := ha.of_le (Nat.sub_le _ _)
theorem sum {ι : Type} {s : Finset ι} {f : ι → ℕ} (hs : Le j R s.card) (hf : ∀ i ∈ s, Le j R (f i)) :
    Le (j + 1) R (∑ i ∈ s, f i) := fun hR =>
  (Finset.sum_le_card_nsmul s f _ fun i hi => hf i hi hR).trans
    ((Nat.mul_le_mul_right _ (hs hR)).trans (sq_le (hR.tw j)))
end Le
theorem step {k R a : ℕ} (hR : Big R) (h : Le 99 (E k R) a) : a ≤ E (k + 1) R :=
  (h (hR.E k)).trans (tw_mono_left (le_trans (by norm_num) (hR.E k)) _)
theorem step0 {R a : ℕ} (hR : Big R) (h : Le 99 R a) : a ≤ E 1 R := step (k := 0) hR h
theorem iter {R n : ℕ} (hR : Big R) (hn : n ≤ R) : powerTower (99 * n) R ≤ E 2 R :=
  (tw_mono_left (step0 hR ((Le.mul Le.num (Le.atom hn) : Le 1 R _).mono)) R).trans (tw_mono _ (le_E 1 R))

def LeR (j R : ℕ) (x : ℝ) : Prop := ∃ a : ℕ, |x| ≤ a ∧ Le j R a
namespace LeR
variable {j R b : ℕ} {x y : ℝ}
theorem atom (h0 : 0 ≤ x) (h : x ≤ R) : LeR j R x := ⟨R, by rwa [abs_of_nonneg h0], Le.atom le_rfl⟩
theorem num (h : |x| ≤ 65536 := by norm_num) : LeR j R x := ⟨65536, by exact_mod_cast h, Le.num⟩
theorem cast (h : Le j R b) : LeR j R b := ⟨b, (Nat.abs_cast b).le, h⟩
theorem of_le (h : |x| ≤ |y|) (hy : LeR j R y) : LeR j R x := let ⟨a, h1, h2⟩ := hy; ⟨a, h.trans h1, h2⟩
theorem mono {k : ℕ} (h : LeR j R x) (hjk : j ≤ k := by norm_num) : LeR k R x :=
  let ⟨a, h1, h2⟩ := h; ⟨a, h1, h2.mono hjk⟩
theorem add (hx : LeR j R x) (hy : LeR j R y) : LeR (j + 1) R (x + y) :=
  let ⟨a, h1, h2⟩ := hx; let ⟨b, h3, h4⟩ := hy
  ⟨a + b, (abs_add_le _ _).trans (by push_cast; linarith), h2.add h4⟩
theorem mul (hx : LeR j R x) (hy : LeR j R y) : LeR (j + 1) R (x * y) :=
  let ⟨a, h1, h2⟩ := hx; let ⟨b, h3, h4⟩ := hy
  ⟨a * b, by rw [abs_mul]; push_cast; gcongr, h2.mul h4⟩
theorem pow (hx : LeR j R x) (hb : Le j R b) : LeR (j + 2) R (x ^ b) :=
  let ⟨a, h1, h2⟩ := hx
  ⟨a ^ b, by rw [abs_pow]; push_cast; gcongr, h2.pow hb⟩
theorem max (hx : LeR j R x) (hy : LeR j R y) : LeR j R (max x y) := by
  rcases max_choice x y with h | h <;> rwa [h]
theorem abs (hx : LeR j R x) : LeR j R |x| := hx.of_le (abs_abs x).le
theorem exp (hx : LeR j R x) : LeR (j + 2) R (Real.exp x) :=
  let ⟨a, h1, h2⟩ := hx
  ⟨3 ^ a, by
    rw [Real.abs_exp]; push_cast
    calc Real.exp x ≤ Real.exp (a * 1) := Real.exp_le_exp.2 (by rw [mul_one]; exact (le_abs_self x).trans h1)
      _ = Real.exp 1 ^ a := Real.exp_nat_mul 1 a
      _ ≤ 3 ^ a := by gcongr; exact (Real.exp_one_lt_d9.trans (by norm_num)).le, Le.pow Le.num h2⟩
theorem ceil (hx : LeR j R x) : Le j R ⌈x⌉₊ :=
  let ⟨_, h1, h2⟩ := hx; h2.of_le (Nat.ceil_le.2 ((le_abs_self x).trans h1))
end LeR
theorem le_E_succ_of_realScaleLe {k R : ℕ} {x : ℝ} (hR : Big R) (h : LeR 99 (E k R) x) : x ≤ E (k + 1) R :=
  let ⟨_, h1, h2⟩ := h; ((le_abs_self x).trans h1).trans (Nat.cast_le.2 (step hR h2))

example {R a b : ℕ} (hR : Big R) (ha : a ≤ R) (hb : b ≤ E 3 R) : (a + 2) ^ b * b.factorial + 7 ≤ E 5 R := by
  have ha := up0 4 ha
  have hb : b ≤ E 4 R := up hb
  refine step hR ?_
  repeat' first | exact Le.atom ha | exact Le.atom hb | (apply Le.lit; decide) | apply Le.add | apply Le.mul | apply Le.pow | apply Le.fact

theorem Good.big {g M b : ℕ} (h : Good g M b) : Big b :=
  le_trans (le_trans (show 65536 ≤ powerTower 2 4 from le_rfl) ((tw_mono 2 (by omega)).trans (tw_mono_left (by norm_num) _)))
    (h.low.trans h.le.1)
theorem Good.g_le {g M b : ℕ} (h : Good g M b) : g ≤ b :=
  (Nat.le_add_right g 8).trans ((le_tw 3 _).trans (h.low.trans h.le.1))
theorem Good.pos {g M b : ℕ} (h : Good g M b) : 0 < M := h.lvl.1

end SiegelEffective
