import Gln.GaussianModel.Varieties.WeilCohomology.TheoryOfClasses

noncomputable section
namespace GaussianVarieties.Weil
open CategoryTheory MonoidalCategory CartesianMonoidalCategory

def sg (i : Bool) : ℤ := bif i then -1 else 1

structure Super {C : Type*} [Category C] [CartesianMonoidalCategory C] (E : C) extends Theory ℂ C where
  m {W : C} (i j : Bool) (p q : W ⟶ E) : A W
  pull_m {V W : C} (f : V ⟶ W) (i j p q) : pull f (m i j p q) = m i j (f ≫ p) (f ≫ q)
  m_swap {W : C} (i j) (p q : W ⟶ E) : m i j p q = -m j i q p
  m_mul {W : C} (i j k l) (p q r s : W ⟶ E) : m i j p q * m k l r s = -(m i k p r * m j l q s)
  chi_m : chi (m false true (𝟙 E) (𝟙 E)) = -1
  int_m (i j x) : int (m i j (fst E E) (snd ..) * pull (snd ..) x) = 0
  Δ_curve : ∃ o, Δ E = pull (fst ..) o + pull (snd ..) o + m false true (fst ..) (snd ..) - m true false (fst ..) (snd ..)
  Δ_mem (X : C) : Δ X ∈ toTheory.through E X
  conj {X : C} : A X →+* A X
  conj_smul {X : C} (c : ℂ) (x : A X) : conj (c • x) = starRingEnd ℂ c • conj x
  conj_conj {X : C} (x : A X) : conj (conj x) = x
  pull_conj {X Y : C} (f : X ⟶ Y) (y) : pull f (conj y) = conj (pull f y)
  chi_conj {X : C} (x : A X) : chi (conj x) = starRingEnd ℂ (chi x)
  conj_m {W : C} (i j) (p q : W ⟶ E) : conj (m i j p q) = sg i * sg j * m (!i) (!j) p q

namespace Super
attribute [simp] pull_m chi_m conj_smul conj_conj pull_conj chi_conj

variable {C : Type*} [Category C] [CartesianMonoidalCategory C] {E : C} (T : Super E) {V W X Y Z : C}

def odds (X : C) : Submodule ℂ (∀ W, (W ⟶ X) → Bool → (W ⟶ E) → T.A W) where
  carrier := {u | (∀ V W (f : V ⟶ W) x i p, T.pull f (u W x i p) = u V (f ≫ x) i (f ≫ p)) ∧
    ∀ W x i j k p q r, T.m i j p q * u W x k r = T.m j k q r * u W x i p}
  zero_mem' := by simp
  add_mem' a b := ⟨by simp [a.1, b.1], fun W x i j k p q r => by simp [mul_add, a.2 W x i j k, b.2 W x i j k]⟩
  smul_mem' c _ a := ⟨by simp [a.1], fun W x i j k p q r => by simp [a.2 W x i j k]⟩

def H (X : C) := T.A X × T.odds X

theorem int_m_self (x : T.A X) : T.int (T.m false true (snd ..) (snd ..) * T.pull (fst ..) x) = -x := by
  rw [mul_comm, Theory.int_mul, ← Category.comp_id (snd X E), ← pull_m, Theory.int_snd]; simp

theorem m_cancel {a b : T.A X} (h : ∀ W (x : W ⟶ X) i j p q, T.m i j p q * T.pull x a = T.m i j p q * T.pull x b) : a = b := by
  rw [← neg_inj, ← T.int_m_self, h, int_m_self]

namespace H
variable {T} (a b c : T.H X) (x : W ⟶ X) (i j k : Bool) (p q r : W ⟶ E)

instance instAddCommGroup : AddCommGroup (T.H X) := inferInstanceAs (AddCommGroup (_ × _))
instance : Module ℂ (T.H X) := inferInstanceAs (Module ℂ (_ × _))

def even : T.H X →ₗ[ℂ] T.A X := ⟨⟨Prod.fst, fun _ _ => rfl⟩, fun _ _ => rfl⟩
def odd : T.H X →ₗ[ℂ] T.A W := ⟨⟨fun a => a.2.1 W x i p, fun _ _ => rfl⟩, fun _ _ => rfl⟩
def mk (e : T.A X) (u : ∀ W, (W ⟶ X) → Bool → (W ⟶ E) → T.A W) (natural : ∀ V W (f : V ⟶ W) x i p, T.pull f (u W x i p) = u V (f ≫ x) i (f ≫ p))
    (rel : ∀ W x i j k p q r, T.m i j p q * u W x k r = T.m j k q r * u W x i p) : T.H X := (e, ⟨u, natural, rel⟩)

@[simp] theorem even_mk (e : T.A X) (u g h) : (mk e u g h).even = e := rfl
@[simp] theorem odd_mk (e : T.A X) (u g h) : odd x i p (mk e u g h) = u W x i p := rfl
@[simp] theorem pull_odd (f : V ⟶ W) : T.pull f (odd x i p a) = odd (f ≫ x) i (f ≫ p) a := a.2.2.1 ..
theorem m_odd : T.m i j p q * odd x k r a = T.m j k q r * odd x i p a := a.2.2.2 ..

@[ext] theorem ext {a b : T.H X} (e : a.even = b.even) (o : ∀ W (x : W ⟶ X) i p, odd x i p a = odd x i p b) : a = b :=
  Prod.ext e (Subtype.ext (by funext W x i p; exact o ..))

def pair : T.H X →ₗ[ℂ] T.H X →ₗ[ℂ] T.A X :=
  ((LinearMap.mul ℂ _).compl₁₂ (odd (fst X E) false (snd ..)) (odd (fst ..) true (snd ..))).compr₂ (-T.int)

theorem m_pair : T.m i j p q * T.pull x (pair a b) = odd x i p a * odd x j q b := by
  have e {W} (x : W ⟶ X) (k l p q r s) : T.m i j p q * (odd x k r a * odd x l s b) = T.m k l r s * (odd x i p a * odd x j q b) := by
    linear_combination odd x l s b * m_odd a x i j k p q r + odd x i p a * m_odd b x j k l q r s
  rw [← neg_inj, ← T.int_m_self (odd x i p a * _)]
  simp [pair, Theory.pull_int, ← Theory.int_mul, e]

theorem pair_eq {e : T.A X} (h : ∀ W (x : W ⟶ X) i j p q, odd x i p a * odd x j q b = T.m i j p q * T.pull x e) : pair a b = e :=
  T.m_cancel fun _ _ _ _ _ _ => (m_pair ..).trans (h ..)

theorem pair_swap : pair a b = -pair b a := pair_eq _ _ fun W x i j p q => by
  rw [T.m_swap, map_neg, neg_mul_neg, m_pair, mul_comm]

theorem pair_odd : T.pull x (pair a b) * odd x i p c = odd x i p a * T.pull x (pair b c) := T.m_cancel fun V f j k q r => by
  simp only [map_mul, Theory.pull_pull, pull_odd]
  linear_combination odd (f ≫ x) k r c * m_pair a b (f ≫ x) i j (f ≫ p) q - odd (f ≫ x) i (f ≫ p) a * m_pair b c (f ≫ x) j k q r -
    T.pull (f ≫ x) (pair a b) * m_odd c (f ≫ x) i j k (f ≫ p) q r

instance instOne : One (T.H X) := ⟨mk 1 0 (by simp) (by simp)⟩

instance instMul : Mul (T.H X) := ⟨fun a b => mk (a.even * b.even + pair a b) (fun _ x i p => T.pull x a.even * odd x i p b + odd x i p a * T.pull x b.even)
  (by simp) fun W x i j k p q r => by linear_combination T.pull x a.even * m_odd b x i j k p q r + T.pull x b.even * m_odd a x i j k p q r⟩

@[simp] theorem even_one : (1 : T.H X).even = 1 := rfl
@[simp] theorem odd_one : odd x i p (1 : T.H X) = 0 := rfl
theorem even_mul : (a * b).even = a.even * b.even + pair a b := rfl
@[simp] theorem odd_mul : odd x i p (a * b) = T.pull x a.even * odd x i p b + odd x i p a * T.pull x b.even := rfl

theorem pair_mul_left : pair (a * b) c = a.even * pair b c + b.even * pair a c := pair_eq _ _ fun W x i j p q => by
  simp only [odd_mul, map_add, map_mul]
  linear_combination -T.pull x a.even * m_pair b c x i j p q - T.pull x b.even * m_pair a c x i j p q

instance instRing : Ring (T.H X) where
  mul_assoc a b c := by
    ext W x i p <;> simp only [even_mul, odd_mul, map_add, map_mul]
    · rw [pair_swap a (b * c), pair_mul_left, pair_mul_left, pair_swap c a, pair_swap b a]; ring
    · linear_combination pair_odd a b c x i p
  one_mul a := by ext <;> simp [even_mul, pair]
  mul_one a := by ext <;> simp [even_mul, pair]
  zero_mul a := by ext <;> simp [even_mul]
  mul_zero a := by ext <;> simp [even_mul]
  left_distrib a b c := by ext <;> simp [even_mul] <;> ring
  right_distrib a b c := by ext <;> simp [even_mul] <;> ring

instance instAlgebraComplex : Algebra ℂ (T.H X) := .ofModule (fun _ _ _ => by ext <;> simp [even_mul]) fun _ _ _ => by ext <;> simp [even_mul]

def of : T.A X →ₐ[ℂ] T.H X := .ofLinearMap ⟨⟨(mk · 0 (by simp) (by simp)), fun _ _ => by ext <;> simp⟩, fun _ _ => by ext <;> simp⟩ rfl
  fun _ _ => by ext <;> simp [even_mul, pair]

@[simp] theorem even_of (e : T.A X) : (of e).even = e := rfl
@[simp] theorem odd_of (e : T.A X) : odd x i p (of e) = 0 := rfl
@[simp] theorem even_of_mul (e : T.A X) : (of e * a).even = e * a.even := by simp [even_mul, pair]
theorem of_injective : Function.Injective (of : T.A X → _) := Function.LeftInverse.injective even_of
theorem of_comm (e : T.A X) : Commute (of e) a := by ext <;> simp [even_mul, pair, mul_comm]

def pull (f : X ⟶ Y) : T.H Y →ₐ[ℂ] T.H X := .ofLinearMap
  ⟨⟨fun a => mk (T.pull f a.even) (fun _ x i p => odd (x ≫ f) i p a) (by simp) (fun _ _ => m_odd a _), fun _ _ => by ext <;> simp⟩, fun _ _ => by ext <;> simp⟩
  (by ext <;> simp) fun _ _ => by ext <;> simp [even_mul, pair, Theory.pull_int]

@[simp] theorem even_pull : (pull x a).even = T.pull x a.even := rfl
@[simp] theorem odd_pull (f : X ⟶ Y) (a : T.H Y) : odd x i p (pull f a) = odd (x ≫ f) i p a := rfl
@[simp] theorem pull_id : pull (𝟙 X) a = a := by ext <;> simp
@[simp] theorem pull_pull (f : V ⟶ W) : pull f (pull x a) = pull (f ≫ x) a := by ext <;> simp
@[simp] theorem of_pull (e : T.A X) : of (T.pull x e) = pull x (of e) := by ext <;> simp

def par : T.H X →ₐ[ℂ] T.H X := .ofLinearMap (2 • of.toLinearMap ∘ₗ even - .id) (by simp [two_smul]) fun _ _ => by
  ext <;> simp [even_mul, pair, two_smul, add_comm]

@[simp] theorem even_par : a.par.even = a.even := by simp [par, two_smul]
@[simp] theorem odd_par : odd x i p a.par = -odd x i p a := by simp [par, two_smul]
@[simp] theorem par_par : a.par.par = a := by ext <;> simp
@[simp] theorem par_of (e : T.A X) : (of e).par = of e := by ext <;> simp
@[simp] theorem par_pull : (pull x a).par = pull x a.par := by ext <;> simp
theorem of_even : of a.even = (2⁻¹ : ℂ) • (a + a.par) := by ext <;> simp; module

theorem mul_swap : b * a = of a.even * b + (a - of a.even) * b.par := by
  ext
  · rw [even_mul, pair_swap]; simp [even_mul, pair, mul_comm]
  · simp; ring

variable {a b} in
theorem mul_comm_of_par {i j : ℕ} (ha : a.par = (-1 : ℂ) ^ i • a) (hb : b.par = (-1 : ℂ) ^ j • b) : b * a = (-1 : ℂ) ^ (i * j) • (a * b) := by
  rw [mul_swap, of_even, ha, hb, pow_mul]
  obtain h | h := neg_one_pow_eq_or ℂ i <;> simp [h, add_mul, sub_mul] <;> module

def chi : T.H X →ₗ[ℂ] ℂ := T.chi ∘ₗ even

@[simp] theorem chi_of (e : T.A X) : (of e).chi = T.chi e := rfl

theorem chi_swap : (a * b).chi = (b * a.par).chi := by
  simp only [chi, LinearMap.comp_apply, even_mul, pair_swap a]; simp [pair, mul_comm]

def conj : T.H X →ₗ⋆[ℂ] T.H X where
  toFun a := mk (T.conj a.even) (fun _ x i p => sg i * T.conj (odd x (!i) p a)) (by simp) fun W x i j k p q r => by
    have := congr(T.conj $(m_odd a x (!i) (!j) (!k) p q r))
    cases i <;> cases j <;> cases k <;> simpa [T.conj_m, sg, neg_eq_iff_eq_neg] using this
  map_add' _ _ := by ext <;> simp [mul_add]
  map_smul' _ _ := by ext <;> simp

@[simp] theorem even_conj : a.conj.even = T.conj a.even := rfl
@[simp] theorem odd_conj : odd x i p a.conj = sg i * T.conj (odd x (!i) p a) := rfl
@[simp] theorem conj_conj : a.conj.conj = a.par := by ext W x (_ | _) <;> simp [sg]
theorem par_conj : a.conj.par = a.par.conj := by ext <;> simp
@[simp] theorem conj_of (e : T.A X) : (of e).conj = of (T.conj e) := by ext <;> simp
@[simp] theorem conj_pull : (pull x a).conj = pull x a.conj := by ext <;> simp
@[simp] theorem chi_conj : a.conj.chi = starRingEnd ℂ a.chi := T.chi_conj _

theorem conj_mul : (a * b).conj = a.conj * b.conj := by
  have : pair a.conj b.conj = T.conj (pair a b) := pair_eq _ _ fun W x i j p q => by
    have := congr(T.conj $(m_pair a b x (!i) (!j) p q)).symm
    cases i <;> cases j <;> simpa [T.conj_m, sg, neg_eq_iff_eq_neg] using this
  ext <;> simp [even_mul, this]; ring

end H
end Super
end GaussianVarieties.Weil
