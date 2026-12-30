import Gln.GaussianModel.Foundations.Laurent.OperatorsAndLabels.RankComparison

noncomputable section
namespace GaussianFoundations.Laurent
open Set Function

structure Filtered (A : Type*) [Ring A] where
  V : ℤ → AddSubgroup A
  one : 1 ∈ V 0
  mul' {x y m n k} : x ∈ V m → y ∈ V n → k ≤ m + n → x * y ∈ V k
  inv {x} : x ∈ V 1 → ∃ u ∈ V 0, u * (1 + x) = 1 ∧ (1 + x) * u = 1

namespace Filtered
variable {A : Type*} [Ring A] (𝒱 : Filtered A) {x y z d e f : A} {m n k M N : ℤ}

theorem mul (a : x ∈ 𝒱.V m) (b : y ∈ 𝒱.V n) (l : k ≤ m + n := by omega) : x * y ∈ 𝒱.V k := 𝒱.mul' a b l
theorem mono (a : x ∈ 𝒱.V m) (l : k ≤ m := by omega) : x ∈ 𝒱.V k := mul_one x ▸ 𝒱.mul a 𝒱.one
theorem mul_left (a : x ∈ 𝒱.V 0) (b : y ∈ 𝒱.V n) : x * y ∈ 𝒱.V n := 𝒱.mul a b
theorem mul_right (a : x ∈ 𝒱.V n) (b : y ∈ 𝒱.V 0) : x * y ∈ 𝒱.V n := 𝒱.mul a b

theorem eq_zero (i : e * e = e) (h : e ∈ 𝒱.V 1) : e = 0 := by
  obtain ⟨u, -, k, -⟩ := 𝒱.inv (neg_mem h)
  linear_combination (norm := noncomm_ring) -k * e - u * i

theorem exists_conj (i : e * e = e) (j : f * f = f) (a : e ∈ 𝒱.V 0) (h : e - f ∈ 𝒱.V 1) :
    ∃ u v, u - 1 ∈ 𝒱.V 1 ∧ u ∈ 𝒱.V 0 ∧ v ∈ 𝒱.V 0 ∧ u * v = 1 ∧ v * u = 1 ∧ u * f * v = e := by
  have m := 𝒱.mul_left (sub_mem (sub_mem 𝒱.one a) a) h
  obtain ⟨v, b, l, r⟩ := 𝒱.inv m
  refine ⟨_, v, by simpa, add_mem 𝒱.one (𝒱.mono m), b, r, l, ?_⟩
  linear_combination (norm := noncomm_ring) e * r + (i * (e + e + 1 - f - f - f - f) - (1 - e - e) * j) * v

structure Smith (N : ℤ) (x y : A) : Prop where
  outer : y * x * y = y
  image : x * y ∈ 𝒱.V 0
  coimage : y * x ∈ 𝒱.V 0
  inverse : y ∈ 𝒱.V (1 - N)
  rest : x - x * y * x ∈ 𝒱.V N

namespace Smith
variable {𝒱}

theorem idem (s : 𝒱.Smith N x y) : x * y * (x * y) = x * y := by rw [mul_assoc, ← mul_assoc y, s.outer]
theorem zero (h : x ∈ 𝒱.V N) : 𝒱.Smith N x 0 := by constructor <;> simp [h]

theorem perturb (s : 𝒱.Smith N x y) (h : d ∈ 𝒱.V N) : ∃ z, 𝒱.Smith N (x + d) z := by
  have a : y * d ∈ 𝒱.V 1 := 𝒱.mul s.inverse h
  obtain ⟨u, m, l, r⟩ := 𝒱.inv a
  have b := 𝒱.mul_left m s.inverse
  have c : d * (u * y) ∈ 𝒱.V 0 := 𝒱.mul h b
  refine ⟨u * y, ?_, ?_, ?_, b, ?_⟩
  · linear_combination (norm := noncomm_ring) u * s.outer * (1 - d * u * y) + u * y * x * r * y
  · convert add_mem (𝒱.mul_left s.image (sub_mem 𝒱.one c)) c using 1
    linear_combination (norm := noncomm_ring) x * r * y
  · rw [mul_assoc, mul_add]; exact 𝒱.mul_left m (add_mem s.coimage (𝒱.mono a))
  · convert add_mem s.rest (𝒱.mul_right (𝒱.mul_left (sub_mem 𝒱.one s.image) (𝒱.mul_left (sub_mem 𝒱.one c) h)) (sub_mem 𝒱.one s.coimage)) using 1
    linear_combination (norm := noncomm_ring) -x * r * y * (x + d) - (1 - x * y) * d * l * y * x

theorem add (s : 𝒱.Smith N x y) (t : 𝒱.Smith M (x - x * y * x) z) (l : N ≤ M) : 𝒱.Smith M x (y + (1 - y * x) * z * (1 - x * y)) where
  outer := by
    linear_combination (norm := noncomm_ring) (1 - y * x) * t.outer * (1 - x * y) + (1 - (1 - y * x) * z * x) * s.outer * (1 - x * z * (1 - x * y))
  image := by convert add_mem s.image (𝒱.mul_left t.image (sub_mem 𝒱.one s.image)) using 1; noncomm_ring
  coimage := by convert add_mem s.coimage (𝒱.mul_left (sub_mem 𝒱.one s.coimage) t.coimage) using 1; noncomm_ring
  inverse := add_mem (𝒱.mono s.inverse) (𝒱.mul_right (𝒱.mul_left (sub_mem 𝒱.one s.coimage) t.inverse) (sub_mem 𝒱.one s.image))
  rest := by convert t.rest using 1; noncomm_ring

theorem inner (s : 𝒱.Smith N e y) (i : e * e = e) (p : 0 < N) : e * y * e = e := by
  refine (sub_eq_zero.1 (𝒱.eq_zero ?_ (𝒱.mono s.rest))).symm
  linear_combination (norm := noncomm_ring) (1 - e * y) * i * (1 - y * e) + e * s.outer * e

end Smith
end Filtered

namespace Formal
open HahnSeries
variable {A B : Type*} [Ring A] [Ring B] {X Y : LaurentSeries A} {a b n : ℤ}

def V (a : ℤ) : AddSubgroup (LaurentSeries A) where
  carrier := {X | ∀ n < a, X.coeff n = 0}
  zero_mem' := by simp
  add_mem' := by simp +contextual
  neg_mem' := by simp

theorem mem_V : X ∈ V a ↔ ∀ n < a, X.coeff n = 0 := .rfl
theorem mem_order (X : LaurentSeries A) : X ∈ V X.order := fun _ => coeff_eq_zero_of_lt_order
theorem single_mem (x : A) (l : a ≤ n := by omega) : single n x ∈ V a := fun _ _ => coeff_single_of_ne (by omega)

theorem coeff_mul (h : X ∈ V a) (k : Y ∈ V b) (n) : (X * Y).coeff n = ∑ i ∈ .Icc a (n - b), X.coeff i * Y.coeff (n - i) := by
  rw [HahnSeries.coeff_mul, eq_comm]
  refine Finset.sum_bij_ne_zero (fun i _ _ => (i, n - i)) (fun i _ z => ?_) (by simp +contextual) (fun ⟨i, j⟩ m z => ?_) (by simp)
  · simpa using ne_zero_and_ne_zero_of_mul z
  · obtain ⟨p, q, rfl⟩ : X.coeff i ≠ 0 ∧ Y.coeff j ≠ 0 ∧ i + j = n := by simpa using m
    exact ⟨i, by have := h i; have := k j; grind, by simpa, by simp⟩

theorem coeff_lead (h : X ∈ V a) (k : Y ∈ V b) : (X * Y).coeff (a + b) = X.coeff a * Y.coeff b := by simp [coeff_mul h k]
theorem coeff_zero_mul (h : X ∈ V 0) (k : Y ∈ V 0) : (X * Y).coeff 0 = X.coeff 0 * Y.coeff 0 := coeff_lead h k
theorem mem_succ (h : X ∈ V a) (z : X.coeff a = 0) : X ∈ V (a + 1) := fun n _ => by have := h n; grind
theorem sub_single_mem (h : X ∈ V a) : X - single a (X.coeff a) ∈ V (a + 1) := mem_succ (sub_mem h (single_mem _)) (by simp)

variable (A) in
@[reducible] def filtered : Filtered (LaurentSeries A) where
  V := V
  one := single_mem 1
  mul' h k l n m := by rw [coeff_mul h k, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
  inv {X} h := by
    have m (p : PowerSeries A) : ofPowerSeries ℤ A p ∈ V 0 := fun n l => by simp [PowerSeries.coeff_coe, l]
    obtain ⟨u, e⟩ : IsUnit (1 + PowerSeries.mk fun n => X.coeff n) := PowerSeries.isUnit_iff_constantCoeff.2 (by simp [h 0])
    have : 1 + X = ofPowerSeries ℤ A u := by
      rw [e, map_add, _root_.map_one, add_right_inj]; ext n
      rw [PowerSeries.coeff_coe]; split_ifs with l
      · exact h n (by omega)
      · simp [abs_of_nonneg (not_lt.1 l)]
    exact ⟨_, m (u⁻¹).1, by simp only [this, ← _root_.map_mul]; simp⟩

def map (f : A →+* B) : LaurentSeries A →+* LaurentSeries B where
  toFun X := X.map f
  map_one' := by ext; simp [apply_ite f]
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp
  map_mul' _ _ := HahnSeries.map_mul f.toNonUnitalRingHom

@[simp] theorem coeff_map (f : A →+* B) : (map f X).coeff n = f (X.coeff n) := rfl
@[simp] theorem map_single (f : A →+* B) (x : A) : map f (single n x) = single n (f x) := by ext; simp [coeff_single, apply_ite f]
theorem map_mem (f : A →+* B) (h : X ∈ V a) : map f X ∈ V a := fun n l => by simp [h n l]

theorem commute (h : ∀ m n, Commute (X.coeff m) (Y.coeff n)) : Commute X Y := by
  ext n
  rw [coeff_mul (mem_order X) (mem_order Y), coeff_mul (mem_order Y) (mem_order X)]
  exact Finset.sum_equiv (.subLeft n) (by simp; omega) fun i _ => by simpa using (h _ _).eq

variable [MulSemiringAction Sym A]

instance : MulSemiringAction Sym (LaurentSeries A) where
  smul_one g := _root_.map_one (map (MulSemiringAction.toRingHom Sym A g))
  smul_mul g := _root_.map_mul (map (MulSemiringAction.toRingHom Sym A g))

@[simp] theorem smul_single (g : Sym) (x : A) : g • (single n x : LaurentSeries A) = single n (g • x) := map_single (MulSemiringAction.toRingHom Sym A g) x

theorem lies_iff {S} : Lies S X ↔ ∀ n, Lies S (X.coeff n) :=
  ⟨fun l n => l.of fun _ e => congrArg (·.coeff n) e, fun l => (lies_pi.2 l).of fun _ e => HahnSeries.ext e⟩

instance [Nominal A] : Nominal (LaurentSeries A) := ⟨fun _ => lies_iff.2 fun _ => Nominal.lies _⟩

theorem coeff_apart {γ : Type*} [MulAction Sym γ] {z : γ} (h : X ⫫ z) : X.coeff n ⫫ z := h.of fun _ e => congrArg (·.coeff n) e

end Formal
end GaussianFoundations.Laurent
