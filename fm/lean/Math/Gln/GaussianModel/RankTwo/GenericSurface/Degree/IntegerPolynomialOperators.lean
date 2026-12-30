import Gln.GaussianModel.RankTwo.Planes.Matrices.AdmissibleNumbers
import Mathlib.Algebra.Polynomial.Homogenize
import Mathlib.RingTheory.PowerSeries.Trunc

noncomputable section
namespace RankTwoForms.Degree
open GaussianFoundations Maass Planes Polynomial Finset
variable {τ : Scale} {r s c k j q v : ℕ} {f g x y : ℤ[X]} {m n : τ → ℕ} {h h' : τ → ℤ[X]} {S T : τ → ℤ[X] → ℤ[X]}

def major (r : ℕ) (f : ℤ[X]) : ℕ := f.sum fun k a => a.natAbs * r ^ k

@[simp] theorem major_zero : major r 0 = 0 := rfl
@[simp] theorem major_neg : major r (-f) = major r f := by simp [major, sum_def]
@[simp] theorem major_monomial (a) : major r (monomial k a) = a.natAbs * r ^ k := by simp [major]
theorem major_C (a) : major r (C a) = a.natAbs := by simp [← monomial_zero_left, -eq_intCast]
@[simp] theorem major_X_pow : major r (X ^ k) = r ^ k := by simp [X_pow_eq_monomial]
@[simp] theorem major_X : major r X = r := by simpa using major_X_pow (k := 1)
@[simp] theorem major_one : major r 1 = 1 := by simpa using major_X_pow (k := 0)

theorem major_add : major r (f + g) ≤ major r f + major r g := by
  rw [major, major, major, (f + g).sum_eq_of_subset _ (by simp) support_add, f.sum_eq_of_subset _ (by simp) (subset_union_left (s₂ := g.support)),
    g.sum_eq_of_subset _ (by simp) (subset_union_right (s₁ := f.support)), ← sum_add_distrib]
  gcongr; grw [coeff_add, Int.natAbs_add_le, add_mul]

theorem major_sum {α : Type*} (s : Finset α) (f : α → ℤ[X]) : major r (∑ a ∈ s, f a) ≤ ∑ a ∈ s, major r (f a) :=
  le_sum_of_subadditive _ le_rfl (fun _ _ => major_add) ..

theorem major_mul : major r (f * g) ≤ major r f * major r g := by
  simp only [mul_eq_sum_sum, sum_def]
  grw [major_sum, sum_le_sum fun _ _ => major_sum ..]
  simp only [major_monomial]
  simp [major, sum_def, sum_mul_sum, Int.natAbs_mul, pow_add, mul_mul_mul_comm]

theorem major_pow : major r (f ^ k) ≤ major r f ^ k := k.rec (by simp) fun k h => by grw [pow_succ, major_mul, h, pow_succ]

theorem major_line (z : ℤ) : major 1 (X + C z) ≤ 1 + z.natAbs := by grw [major_add, major_X, major_C]

theorem le_major : (f.coeff k).natAbs ≤ major 1 f := by
  by_cases e : f.coeff k = 0
  · simp [e]
  · simpa [major, sum_def] using single_le_sum (f := fun k => (f.coeff k).natAbs) (by simp) (mem_support_iff.2 e)

theorem exists_inverse (m n : ℕ) :
    ∃ h, (∀ r, major r h ≤ 2 ^ (m + n) * (major r x + major r y) ^ n) ∧ y ^ n ∣ (x + y) ^ (m + n) - h * x ^ m := by
  refine ⟨∑ k ∈ range (n + 1), x ^ k * y ^ (n - k) * C ((m + n).choose (m + k) : ℤ), fun r => ?_, ?_⟩
  · grw [major_sum, ← Nat.sum_range_choose, add_assoc, sum_range_add _ m, ← Nat.le_add_left _ (∑ _ ∈ range m, _), sum_mul]
    refine sum_le_sum fun k l => ?_
    grw [major_mul, major_mul, major_pow, major_pow, major_C, mul_comm, ← pow_mul_pow_sub (_ + _) (mem_range_succ_iff.1 l)]
    gcongr <;> simp
  · rw [add_pow, add_assoc, sum_range_add _ m, sum_mul, add_sub_assoc, ← sum_sub_distrib]
    refine (dvd_sum fun k l => ?_).add (dvd_sum fun k _ => ⟨0, by simp [Nat.add_sub_add_left]; ring⟩)
    exact ((pow_dvd_pow _ (by grind)).mul_left _).mul_right _

def IsExponentiallyBounded (n : τ → ℕ) : Prop := ∃ m, Short m ∧ ∀ i, n i ≤ 2 ^ m i

namespace IsExponentiallyBounded

theorem mono (e : IsExponentiallyBounded n) (l : ∀ i, m i ≤ n i) : IsExponentiallyBounded m := e.imp fun _ h => ⟨h.1, fun i => (l i).trans (h.2 i)⟩
theorem pow (c : ℕ) (s : Short n) : IsExponentiallyBounded fun i => c ^ n i := ⟨_, s.mul c, fun _ => by grw [pow_mul, ← c.lt_two_pow_self]⟩
theorem const (c : ℕ) : IsExponentiallyBounded fun _ : τ => c := by simpa using pow (τ := τ) c (.const 1)
theorem mul : IsExponentiallyBounded m → IsExponentiallyBounded n → IsExponentiallyBounded fun i => m i * n i := fun ⟨_, s, l⟩ ⟨_, t, k⟩ => ⟨_, s.add t, fun i => by grw [pow_add, ← l, ← k]⟩
theorem add : IsExponentiallyBounded m → IsExponentiallyBounded n → IsExponentiallyBounded fun i => m i + n i := fun ⟨a, s, l⟩ ⟨b, t, k⟩ =>
  (((pow 2 s).mul (pow 2 t)).mul (const 2)).mono fun i => by nlinarith [l i, k i, (a i).two_pow_pos, (b i).two_pow_pos]

theorem adm {x : τ → ℤ} : (IsExponentiallyBounded fun i => (x i).natAbs) → Adm fun i => (x i : Motives.Qbar) := fun ⟨m, ⟨C, s⟩, l⟩ =>
  .int (C := C) <| s.mono fun i s => by
    grw [← Int.cast_abs, ← Nat.cast_natAbs, show (x i).natAbs ≤ _ from l i, s, Nat.cast_pow, show ((2 : ℕ) : ℝ) ≤ Real.exp 1 by grind [Real.add_one_le_exp 1]]
    simp

end IsExponentiallyBounded

def Small (h : τ → ℤ[X]) : Prop := ∀ r, IsExponentiallyBounded fun i => major r (h i)

theorem Small.pow (x : ℤ[X]) (s : Short n) : Small fun i => x ^ n i := fun _ => (IsExponentiallyBounded.pow _ s).mono fun _ => major_pow
theorem Small.const (x : ℤ[X]) : Small fun _ : τ => x := fun _ => .const _
theorem Small.mul (s : Small h) (t : Small h') : Small fun i => h i * h' i := fun r => ((s r).mul (t r)).mono fun _ => major_mul

theorem exists_small (x y : ℤ[X]) (s : Short m) (t : Short n) : ∃ h, Small h ∧ (∀ i, major 1 (h i) ≤ 2 ^ (m i + n i) * (major 1 x + major 1 y) ^ n i) ∧
    ∀ i, y ^ n i ∣ (x + y) ^ (m i + n i) - h i * x ^ m i := by
  choose h l d using fun i => exists_inverse (x := x) (y := y) (m i) (n i)
  exact ⟨h, fun r => ((IsExponentiallyBounded.pow _ (s.add t)).mul (.pow _ t)).mono (l · r), (l · 1), d⟩

def form (v : ℕ) (x y f : ℤ[X]) : ℤ[X] := MvPolynomial.aeval ![x, y] (f.homogenize v)

theorem form_X_pow (l : k ≤ v) : form v x y (X ^ k) = x ^ k * y ^ (v - k) := by simp [form, homogenize_X_pow l]

def part (q j : ℕ) (f : ℤ[X]) : ℤ[X] := contract q (divX^[j] f)

theorem coeff_part (o : q ≠ 0) : (part q j f).coeff k = f.coeff (k * q + j) := by
  rw [part, coeff_contract o]; induction j generalizing f <;> simp_all [coeff_divX, add_assoc]

theorem part_X_pow (o : q ≠ 0) : part q j (X ^ (k * q + j)) = X ^ k := by ext; simp [coeff_part o, coeff_X_pow, o]
theorem part_eq_zero (o : q ≠ 0) (e : ∀ l, l * q + j ≠ k) : part q j (X ^ k) = 0 := by ext; simp [coeff_part o, coeff_X_pow, e]

def cut (v : ℕ) (f : ℤ[X]) : ℤ[X] := ∑ k ∈ range v, f.coeff k • X ^ k

@[simp] theorem coeff_cut : (cut v f).coeff k = if k < v then f.coeff k else 0 := by simp [cut, -zsmul_eq_mul, coeff_X_pow]

theorem cut_of_degree (l : f.degree < v) : cut v f = f := by
  ext k; simpa using fun h => ((degree_lt_iff_coeff_zero ..).1 l k h).symm

theorem cut_eq (l : f.natDegree < v) : cut v f = f := cut_of_degree (degree_le_natDegree.trans_lt (mod_cast l))

structure Tame (T : τ → ℤ[X] → ℤ[X]) : Prop where
  map_add (i) (f g : ℤ[X]) : T i (f + g) = T i f + T i g
  le (r : ℕ) : ∃ s c, IsExponentiallyBounded c ∧ ∀ i k, major r (T i (X ^ k)) ≤ c i * s ^ k

namespace Tame

theorem map_sub (t : Tame T) (i f g) : T i (f - g) = T i f - T i g := (AddMonoidHom.mk' _ (t.1 i)).map_sub f g

theorem map_cut (t : Tame T) (i) : T i (cut v f) = ∑ k ∈ range v, C (f.coeff k) * T i (X ^ k) :=
  (map_sum (AddMonoidHom.mk' _ (t.1 i)) ..).trans (by simp only [map_zsmul]; simp)

theorem id : Tame fun (_ : τ) f => f := ⟨by simp, fun r => ⟨r, _, .const 1, by simp⟩⟩

theorem comp (s : Tame S) (t : Tame T) : Tame fun i f => S i (T i f) := by
  refine ⟨by simp [s.1, t.1], fun r => ?_⟩
  obtain ⟨u, c, e, l⟩ := s.le r
  obtain ⟨w, c', e', l'⟩ := t.le u
  refine ⟨w, _, e.mul e', fun i k => ?_⟩
  grw [← cut_eq (lt_add_one (T i _).natDegree), s.map_cut, major_sum, mul_assoc, ← l']
  conv_rhs => rw [major, sum_over_range _ (by simp), mul_sum]
  gcongr 1; grw [major_mul, major_C, l, mul_left_comm]

theorem add (s : Tame S) (t : Tame T) : Tame fun i f => S i f + T i f := by
  refine ⟨by simp [s.1, t.1, add_add_add_comm], fun r => ?_⟩
  obtain ⟨u, c, e, l⟩ := s.le r
  obtain ⟨w, c', e', l'⟩ := t.le r
  exact ⟨u + w, _, e.add e', fun i k => by grw [major_add, l, l', add_mul]; gcongr <;> simp⟩

theorem mul (s : Small h) (t : Tame T) : Tame fun i f => h i * T i f :=
  comp (S := fun i f => h i * f) ⟨by simp [mul_add], fun r => ⟨r, _, s r, fun i k => by grw [major_mul, major_X_pow]⟩⟩ t

theorem sub (s : Tame S) (t : Tame T) : Tame fun i f => S i f - T i f := by simpa [sub_eq_add_neg] using s.add (t.mul (.const (-1)))

theorem sum {α : Type*} (s : Finset α) {T : α → τ → ℤ[X] → ℤ[X]} (t : ∀ a, Tame (T a)) : Tame fun i f => ∑ a ∈ s, T a i f := by
  induction s using cons_induction with
  | empty => simpa using id.mul (.const (τ := τ) 0)
  | cons a s _ h => simpa using (t a).add h

theorem subst (x : ℤ[X]) : Tame fun (_ : τ) f => f.comp x := ⟨by simp, fun r => ⟨major r x, _, .const 1, by simp [major_pow]⟩⟩

theorem taylor (z : ℤ) : Tame fun (_ : τ) f => taylor z f := subst _

theorem form (s : Short n) (x y) : Tame fun i => form (n i) x y := by
  refine ⟨by simp [Degree.form], fun r => ⟨major r x, _, .pow (major r y + 1) s, fun i k => ?_⟩⟩
  obtain l | l := le_or_gt k (n i)
  · grw [form_X_pow l, major_mul, major_pow, major_pow, mul_comm]; gcongr <;> simp
  · simp [Degree.form, X_pow_eq_monomial, homogenize_monomial_of_lt l]

theorem part (o : q ≠ 0) (n : τ → ℕ) : Tame fun i => part q (n i) := by
  refine ⟨fun _ _ _ => by ext; simp [coeff_part o], fun r => ⟨r + 1, _, .const 1, fun i k => ?_⟩⟩
  obtain ⟨l, rfl⟩ | e := exists_or_forall_not (· * q + n i = k)
  · rw [part_X_pow o, major_X_pow, one_mul]; gcongr <;> nlinarith [q.pos_of_ne_zero o]
  · simp [part_eq_zero o e]

theorem cut (n : τ → ℕ) : Tame fun i => cut (n i) := by
  refine ⟨by simp [Degree.cut, add_mul, sum_add_distrib], fun r => ⟨r, _, .const 1, fun i k => ?_⟩⟩
  simp [Degree.cut, coeff_X_pow]; split <;> simp

end Tame
end RankTwoForms.Degree
