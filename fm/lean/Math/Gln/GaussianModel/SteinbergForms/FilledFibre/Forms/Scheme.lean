import Gln.GaussianModel.SteinbergForms.Lifting.Defs
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.NNRat.BigOperators

noncomputable section
namespace SteinbergForms.Filling
open Lifting Finset AddMonoidAlgebra
open scoped NNReal NNRat
variable {n : ℕ}

abbrev Poles (n : ℕ) := Fin 2 → Fin n → ℚ

namespace Poles
def deg : Poles n →ₗ[ℚ] Fin 2 → ℚ := .pi fun k => ∑ i, .proj i ∘ₗ .proj (φ := fun _ => Fin n → ℚ) k
theorem deg_apply (D : Poles n) (k) : deg D k = ∑ i, D k i := by simp [deg]
@[simp] theorem deg_single (k i δ) : deg (Pi.single k (Pi.single i δ) : Poles n) = Pi.single k δ := by
  funext j; by_cases h : j = k <;> simp [deg_apply, h]

def ofExp : Exp n →+ Poles n := ⟨⟨fun e k i => e k i, by ext; simp⟩, fun _ _ => by ext; simp⟩
theorem ofExp_apply (e : Exp n) (k i) : ofExp e k i = e k i := rfl
@[simp] theorem deg_ofExp (e : Exp n) (k) : deg (ofExp e) k = e.deg k := by simp [deg_apply, ofExp_apply, Exp.deg, NNRat.cast_sum]
@[simp] theorem ofExp_single (k i δ) : ofExp (Pi.single k (Pi.single i δ) : Exp n) = Pi.single k (Pi.single i (δ : ℚ)) := by
  ext a b; by_cases h : a = k <;> by_cases e : b = i <;> simp [ofExp_apply, h, e]
end Poles
open Poles

variable (n) in
structure Cox where
  R : Type
  [ring : Ring R]
  [algebra : Algebra ℚ R]
  sec : Poles n → Submodule ℚ R
  one_mem : 1 ∈ sec 0
  mul_mem {D E a b} : a ∈ sec D → b ∈ sec E → a * b ∈ sec (D + E)
  generates {D k} {δ : ℚ} : 0 < δ → 0 ≤ deg D → n * δ ≤ deg D k → sec D ≤ ⨆ i, sec (D - Pi.single k (Pi.single i δ))

namespace Cox
attribute [instance] ring algebra
open Exp (order)

def pairing (e : Exp n) : (Fin 2 → Fin n → ℝ) →ₗ[ℝ] ℝ := ∑ k, ∑ i, (e k i : ℝ) • (LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ) ∘ₗ .proj (φ := fun _ => Fin n → ℝ) k
theorem pairing_apply (e : Exp n) (v) : pairing e v = ∑ k, ∑ i, e k i * v k i := by simp [pairing]
theorem pairing_add (e f : Exp n) (v) : pairing (e + f) v = pairing e v + pairing f v := by
  simp only [pairing_apply, Pi.add_apply, NNRat.cast_add, add_mul, sum_add_distrib]
theorem pairing_nonneg (e : Exp n) {v} (p : 0 ≤ v) : 0 ≤ pairing e v :=
  pairing_apply e v ▸ sum_nonneg fun k _ => sum_nonneg fun i _ => mul_nonneg (by positivity) (p k i)
theorem coe_order {ι : Type} (P : ι → Exp n) (v : Val n) : (order P v : ℝ) = ⨅ j, pairing (P j) (v.1 · ·) := by simp [order, pairing_apply, NNReal.coe_iInf]; rfl
theorem order_add (e f : Exp n) : order (fun _ : Unit => e + f) = order (fun _ : Unit => e) + order fun _ : Unit => f := by ext; simp [coe_order, pairing_add]

theorem exists_vertex {α : Type} [Finite α] [Nonempty α] {N : ℕ} (e : Exp n) (P : Fin (N + 1) → Exp n) (Q : α → Exp n)
    (h : ∀ v ≥ 0, ∃ q j, pairing (Q q) v + (N + 2) * pairing (P j) v ≤ pairing e v) :
    ∃ j, ∀ v ≥ 0, ∃ q i, pairing (Q q) v + (N + 1) * pairing (P i) v + pairing (P j) v ≤ pairing e v := by
  by_contra! z
  choose v p z using z
  choose q a using fun j => Finite.exists_min fun q => pairing (Q q) (v j)
  choose i b using fun j => Finite.exists_min fun i => pairing (P i) (v j)
  let c (j) := pairing (P j) (v j) - pairing (P (i j)) (v j)
  have pos (j) : 0 < c j := by
    obtain ⟨x, y, l⟩ := h _ (p j)
    nlinarith [z j (q j) (i j), a j x, b j y, show c j = _ - _ from rfl]
  obtain ⟨x, y, l⟩ := h (∑ j, (c j)⁻¹ • v j) (sum_nonneg fun j _ => smul_nonneg (inv_nonneg.2 (pos j).le) (p j))
  have (j : Fin (N + 1)) : (c j)⁻¹ * (pairing e (v j) - pairing (Q x) (v j) - (N + 2) * pairing (P y) (v j)) ≤ 1 - if j = y then (N + 2 : ℝ) else 0 := by
    rw [inv_mul_le_iff₀ (pos j)]
    split_ifs with e
    · subst e; linarith [z j (q j) (i j), a j x, show c j * (1 - (N + 2)) = (_ - _) * _ from rfl]
    · nlinarith [z j (q j) (i j), a j x, b j y, show c j = _ - _ from rfl]
  have := sum_le_sum (s := univ) fun j _ => this j
  simp [mul_sub, mul_left_comm _ (N + 2 : ℝ), ← mul_sum] at this l; linarith

theorem exists_factor {N M : ℕ} {e : Exp n} {P : Fin (N + 1) → Exp n} {Q : Fin (M + 1) → Exp n} [NeZero n]
    (d : ∀ q j k, (Q q).deg k + (N + 2) * (P j).deg k ≤ e.deg k) (l : order Q + (N + 2) • order P ≤ order fun _ : Unit => e) :
    ∃ j f, e = P j + f ∧ order Q + (N + 1) • order P ≤ order fun _ : Unit => f := by
  obtain ⟨j, h⟩ := exists_vertex e P Q fun v p => by
    choose i m using fun k => Finite.exists_min (v k)
    let u : Val n := ⟨fun k j => NNReal.mk (v k j - v k (i k)) (sub_nonneg.2 (m k j)), fun k => ⟨i k, by simp⟩⟩
    have s (e : Exp n) : pairing e v = pairing e (u.1 · ·) + ∑ k, e.deg k * v k (i k) := by
      simp only [pairing_apply, Exp.deg, NNRat.cast_sum, sum_mul, ← sum_add_distrib, u, NNReal.coe_mk, ← mul_add, sub_add_cancel]
    obtain ⟨q, a⟩ := exists_eq_ciInf_of_finite (f := fun q => pairing (Q q) (u.1 · ·))
    obtain ⟨j, b⟩ := exists_eq_ciInf_of_finite (f := fun q => pairing (P q) (u.1 · ·))
    have l := NNReal.coe_le_coe.2 (l u)
    have d (k) := mul_le_mul_of_nonneg_right (NNRat.cast_le (K := ℝ).2 (d q j k)) (p k (i k))
    simp only [Pi.add_apply, Pi.smul_apply, NNReal.coe_add, NNReal.coe_nsmul, coe_order, ← a, ← b, ciInf_const] at l
    rw [nsmul_eq_mul] at l; push_cast at l d
    exact ⟨q, j, by simp only [s, Fin.sum_univ_two]; linarith [d 0, d 1]⟩
  obtain ⟨f, rfl⟩ : ∃ f, e = P j + f := exists_add_of_le fun k i => by
    have p : (0 : Fin 2 → Fin n → ℝ) ≤ Pi.single k (Pi.single i 1) := by simp
    obtain ⟨q, x, l⟩ := h _ p
    have s (e : Exp n) : pairing e (Pi.single k (Pi.single i 1)) = e k i := by
      rw [pairing_apply, Fintype.sum_eq_single k fun _ h => by simp [h], Fintype.sum_eq_single i fun _ h => by simp [h]]; simp
    rw [← NNRat.cast_le (K := ℝ), ← s, ← s]
    nlinarith [pairing_nonneg (Q q) p, pairing_nonneg (P x) p]
  refine ⟨j, f, rfl, fun v => NNReal.coe_le_coe.1 ?_⟩
  obtain ⟨q, i, l⟩ := h (v.1 · ·) fun _ _ => NNReal.coe_nonneg _
  simp only [Pi.add_apply, Pi.smul_apply, NNReal.coe_add, NNReal.coe_nsmul, coe_order, ciInf_const]
  grw [ciInf_le (Finite.bddBelow_range _) q, ciInf_le (Finite.bddBelow_range _) i]
  rw [pairing_add] at l; rw [nsmul_eq_mul]; push_cast; linarith

variable (A : Cox n) {w : Weight} {φ : Val n → ℝ≥0} {D : Poles n} {a : A.R}

abbrev Sum := AddMonoidAlgebra A.R (Poles n)

def form (w : Weight) (φ : Val n → ℝ≥0) : Submodule ℚ A.Sum := .span ℚ
  {s | ∃ D e, ∃ a ∈ A.sec D, 0 ≤ deg D ∧ (∀ k, deg (D + ofExp e) k = w k) ∧ φ ≤ order (fun _ : Unit => e) ∧ single (D + ofExp e) a = s}

variable {A} in
theorem single_mem_form (e : Exp n) (h : a ∈ A.sec (D - ofExp e)) (l : e.deg ≤ w) (d : ∀ k, deg D k = w k) (o : φ ≤ order fun _ : Unit => e) :
    single D a ∈ A.form w φ := Submodule.subset_span ⟨_, e, a, h, fun k => by simpa [d] using l k, by simpa using d, o, by simp⟩
variable {A} in
theorem single_mem (h : a ∈ A.sec D) (d : ∀ k, deg D k = w k) : single D a ∈ A.form w 0 :=
  single_mem_form 0 (by simpa) (fun _ => by simp [Exp.deg]) d zero_le

theorem form_le {T : Submodule ℚ A.Sum} {δ : ℚ≥0} (p : 0 < δ) [NeZero n] (h : ∀ D e, ∀ a ∈ A.sec D, 0 ≤ deg D → (∀ k, deg (D + ofExp e) k = w k) →
    φ ≤ order (fun _ : Unit => e) → (∀ k, deg D k < n * δ) → single (D + ofExp e) a ∈ T) : A.form w φ ≤ T := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨D, e, a, m, pos, d, o, rfl⟩
  have p : (0 : ℚ) < δ := p
  have one : (δ : ℚ) ≤ n * δ := le_mul_of_one_le_left p.le (Nat.one_le_cast.2 (NeZero.pos n))
  obtain ⟨N, l⟩ := exists_nat_gt ((∑ k, deg D k) / δ)
  rw [div_lt_iff₀ p] at l
  induction N generalizing D e a with
  | zero => exact absurd (sum_nonneg (s := univ) fun k _ => pos k) (by simpa using l)
  | succ N ih =>
    by_cases! small : ∀ k, deg D k < n * δ; · exact h D e a m pos d o small
    obtain ⟨k, big⟩ := small
    refine Submodule.iSup_induction _ (motive := fun a => single (D + ofExp e) a ∈ T) (A.generates p pos big m) (fun i b m => ?_) (by simp)
      fun _ _ => by rw [single_add]; exact T.add_mem
    have s : D - Pi.single k (Pi.single i (δ : ℚ)) + ofExp (e + Pi.single k (Pi.single i δ)) = D + ofExp e := by simp
    refine s ▸ ih _ _ b m (fun j => ?_) (s.symm ▸ d) (order_add e _ ▸ le_add_right o) (by simp [-Fin.sum_univ_two] at l ⊢; linarith)
    obtain rfl | e := eq_or_ne j k
    exacts [by simpa using one.trans big, by simpa [e] using pos j]

abbrev scheme [NeZero n] : Scheme n where
  B := A.Sum
  form := A.form
  form_anti _ _ _ l := Submodule.span_mono fun _ ⟨D, e, a, m, p, d, o, s⟩ => ⟨D, e, a, m, p, d, l.trans o, s⟩
  mul_mem h k := by
    have := Submodule.mul_mem_mul h k
    rw [form, form, Submodule.span_mul_span] at this
    refine Submodule.span_mono ?_ this
    rintro _ ⟨_, ⟨D, e, a, m, p, d, o, rfl⟩, _, ⟨D', e', a', m', p', d', o', rfl⟩, rfl⟩
    have s : D + D' + ofExp (e + e') = D + ofExp e + (D' + ofExp e') := by rw [map_add]; abel
    exact ⟨D + D', e + e', _, A.mul_mem m m', by simpa using add_nonneg p p', fun k => by rw [s, map_add, Pi.add_apply, d, d']; rfl,
      order_add e e' ▸ add_le_add o o', by simp only [s, single_mul_single]⟩
  mono e := single (ofExp e) 1
  mono_zero := by rw [map_zero]; rfl
  mono_add := by simp [single_mul_single]
  mono_comm _ := single_commute (fun _ => .all ..) Commute.one_left
  mono_mem e := single_mem_form e (by simpa using A.one_mem) le_rfl (by simp) le_rfl
  generates {N M} P Q d w hP hQ s m := by
    obtain ⟨⟨q, k⟩, least⟩ := Finite.exists_min fun x : Fin (M + 1) × Fin 2 => (w x.2 - (Q x.1).deg x.2 : ℚ)
    obtain ⟨δ, p, l⟩ := exists_pos_mul_lt (sub_pos.2 (NNRat.coe_lt_coe.2 (hQ q k))) (n : ℚ)
    lift δ to ℚ≥0 using p.le
    suffices h : _ ≤ (Submodule.pi .univ fun _ => A.form (w + (N + 1) • d) (order Q + (N + 1) • order P)).map
        (∑ j, LinearMap.mulLeft ℚ (single (ofExp (P j)) 1 : A.Sum) ∘ₗ .proj j) from
      let ⟨t, a, e⟩ := (h : A.form _ _ ≤ _) m; ⟨t, by simpa using a, by simpa using e.symm⟩
    refine A.form_le (δ := δ) p fun D e a m pos s o small => ?_
    simp only [map_add, Pi.add_apply, deg_ofExp, Pi.smul_apply] at s
    simp only [nsmul_eq_mul] at s; push_cast at s
    obtain ⟨j, f, rfl, le⟩ := exists_factor (fun x j i => NNRat.coe_le_coe.1 (by push_cast [hP]; linarith [s i, small i, least (x, i)])) o
    refine ⟨Pi.single j (single (D + ofExp f) a), fun i _ => ?_, by simp [Pi.single_apply, single_mul_single, add_left_comm]⟩
    obtain rfl | e := eq_or_ne i j
    · refine Submodule.subset_span ⟨D, f, a, m, pos, fun k => ?_, le, by simp⟩
      have := s k
      rw [← deg_ofExp] at this
      simp [hP] at this ⊢; linarith
    · simp [e]

structure Hom (B : Cox n) where
  ring : A.R →+* B.R
  mem {D : Poles n} {a : A.R} : a ∈ A.sec D → ring a ∈ B.sec D

namespace Hom
variable {A} {B : Cox n} (f : A.Hom B)

def sum : A.Sum →+* B.Sum := mapRingHom _ f.ring
@[simp] theorem sum_single (D a) : f.sum (single D a) = single D (f.ring a) := by simp [sum]
theorem sum_mono [NeZero n] (e) : f.sum (A.scheme.mono e) = B.scheme.mono e := by simp
theorem sum_mem {s} (h : s ∈ A.form w φ) : f.sum s ∈ B.form w φ := by
  refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span f.sum.toAddMonoidHom.toRatLinearMap h)
  rintro _ ⟨_, ⟨D, e, a, m, p, d, o, rfl⟩, rfl⟩
  exact ⟨D, e, _, f.mem m, p, d, o, by simp⟩
end Hom
end Cox

end SteinbergForms.Filling
