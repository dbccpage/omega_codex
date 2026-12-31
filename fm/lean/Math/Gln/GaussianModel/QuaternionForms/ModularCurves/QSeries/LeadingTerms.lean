import Mathlib

namespace QuaternionForms.Modular
open HahnSeries Finset

variable {Γ R : Type*} [LinearOrder Γ] [CommRing R] {F G : HahnSeries Γ R} {α β : Γ} {a b : R}

structure Lead (F : HahnSeries Γ R) (α : Γ) (a : R) : Prop where
  lt : ∀ β < α, F.coeff β = 0
  eq : F.coeff α = a

theorem Lead.le (h : Lead F α a) (k : F.coeff β ≠ 0) : α ≤ β := not_lt.1 fun l => k (h.lt _ l)

theorem Lead.add (h : Lead F α a) (k : Lead G α b) : Lead (F + G) α (a + b) :=
  ⟨fun β l => by simp [h.lt β l, k.lt β l], by simp [h.eq, k.eq]⟩

theorem Lead.sub (h : Lead F α a) (k : Lead G α b) : Lead (F - G) α (a - b) :=
  ⟨fun β l => by simp [h.lt β l, k.lt β l], by simp [h.eq, k.eq]⟩

theorem Lead.sum {ι : Type*} {s : Finset ι} {F : ι → HahnSeries Γ R} {a : ι → R} (h : ∀ i ∈ s, Lead (F i) α (a i)) :
    Lead (∑ i ∈ s, F i) α (∑ i ∈ s, a i) :=
  ⟨fun β l => by rw [coeff_sum]; exact sum_eq_zero fun i hi => (h i hi).lt β l, by rw [coeff_sum]; exact sum_congr rfl fun i hi => (h i hi).eq⟩

theorem Lead.mono (h : Lead F α a) (l : β < α) : Lead F β 0 := ⟨fun _ k => h.lt _ (k.trans l), h.lt _ l⟩

theorem lead_single (α : Γ) (a : R) : Lead (single α a) α a := ⟨fun _ l => coeff_single_of_ne l.ne, by simp⟩

theorem Lead.ne_zero (h : Lead F α a) (k : a ≠ 0) : F ≠ 0 := ne_zero_of_coeff_ne_zero (h.eq ▸ k)

theorem Lead.unique (h : Lead F α a) (k : Lead F β b) (ha : a ≠ 0) (hb : b ≠ 0) : α = β ∧ a = b := by
  obtain rfl := (h.le (k.eq ▸ hb)).antisymm (k.le (h.eq ▸ ha))
  exact ⟨rfl, h.eq.symm.trans k.eq⟩

variable [AddCommMonoid Γ]

theorem lead_order (F : HahnSeries Γ R) : Lead F F.order F.leadingCoeff := ⟨fun _ => coeff_eq_zero_of_lt_order, leadingCoeff_eq.symm⟩

variable [IsOrderedCancelAddMonoid Γ]

theorem lead_C (a : R) : Lead (C a : HahnSeries Γ R) 0 a := lead_single 0 a

theorem Lead.mul (h : Lead F α a) (k : Lead G β b) : Lead (F * G) (α + β) (a * b) := by
  refine ⟨fun γ l => ?_, ?_⟩ <;> rw [coeff_mul]
  · refine sum_eq_zero fun x hx => ?_
    obtain ⟨p, q, rfl⟩ := Finset.mem_antidiagonal.1 hx
    exact absurd l (add_le_add (h.le p) (k.le q)).not_gt
  · rw [sum_eq_single (α, β), h.eq, k.eq]
    · intro x hx n
      obtain ⟨p, q, e⟩ := Finset.mem_antidiagonal.1 hx
      have := (add_eq_add_iff_eq_and_eq (h.le p) (k.le q)).1 e.symm
      exact absurd (Prod.ext this.1.symm this.2.symm) n
    · exact fun n => by_contra fun e => n (Finset.mem_antidiagonal.2 ⟨left_ne_zero_of_mul e, right_ne_zero_of_mul e, rfl⟩)

theorem Lead.pow (h : Lead F α a) : ∀ n : ℕ, Lead (F ^ n) (n • α) (a ^ n)
  | 0 => by simpa using lead_single (0 : Γ) (1 : R)
  | n + 1 => by simpa only [pow_succ, succ_nsmul] using (h.pow n).mul h

variable (Γ) in
def within (S : Subring R) : Subring (HahnSeries Γ R) where
  carrier := {F | ∀ α, F.coeff α ∈ S}
  zero_mem' _ := S.zero_mem
  one_mem' α := by rw [coeff_one]; split <;> simp
  add_mem' h k α := S.add_mem (h α) (k α)
  neg_mem' h α := S.neg_mem (h α)
  mul_mem' h k α := by rw [coeff_mul]; exact sum_mem fun _ _ => mul_mem (h _) (k _)

theorem mem_within_of_pow {S : Subring R} {B : HahnSeries Γ R} {m : ℕ} (hF : Lead F α a) (hB : Lead B β b) (ha : a ∈ S)
    (hu : ∃ u ∈ S, b * (m * a ^ (m - 1)) * u = 1) (h : B ∈ within Γ S) (k : B * F ^ m ∈ within Γ S) : F ∈ within Γ S := by
  by_contra n
  have w : {γ | F.coeff γ ∉ S}.IsWF := F.isWF_support.mono fun γ hγ e => hγ (by simp [show F.coeff γ = 0 from e])
  obtain ⟨γ, hγ, least⟩ : ∃ γ, F.coeff γ ∉ S ∧ ∀ δ < γ, F.coeff δ ∈ S :=
    ⟨_, w.min_mem (not_forall.1 n), fun δ l => by_contra fun e => w.not_lt_min _ e l⟩
  have l : α < γ := (hF.le fun e => hγ (by simp [e])).lt_of_ne (by rintro rfl; exact hγ (hF.eq ▸ ha))
  set Z := truncLT γ F
  have hZ : Z ∈ within Γ S := fun δ => by rw [HahnSeries.coeff_truncLT]; split; exacts [least _ ‹_›, S.zero_mem]
  have lZ : Lead Z α a := ⟨fun δ e => by simp [Z, hF.lt δ e], by simp [Z, l, hF.eq]⟩
  have lE : Lead (F - Z) γ (F.coeff γ) := ⟨fun δ e => by simp [Z, e], by simp [Z]⟩
  have lS : Lead (∑ i ∈ range m, F ^ i * Z ^ (m - 1 - i)) ((m - 1) • α) (∑ _ ∈ range m, a ^ (m - 1)) := .sum fun i hi => by
    have e : i + (m - 1 - i) = m - 1 := by have := mem_range.1 hi; omega
    simpa only [← add_nsmul, ← _root_.pow_add, e] using (hF.pow i).mul (lZ.pow (m - 1 - i))
  have e := ((hB.mul lS).mul lE).eq
  rw [mul_assoc, geom_sum₂_mul, mul_sub, sum_const, card_range, nsmul_eq_mul] at e
  obtain ⟨u, hu, e'⟩ := hu
  have := mul_mem (e ▸ sub_mem k (mul_mem h (pow_mem hZ m)) _ : _ * F.coeff γ ∈ S) hu
  rw [mul_right_comm, e', one_mul] at this
  exact hγ this

def mapCoeff {S : Type*} [CommRing S] (σ : R →+* S) : HahnSeries Γ R →+* HahnSeries Γ S where
  toFun F := F.map σ
  map_one' := HahnSeries.map_one σ.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul (σ : R →ₙ+* S)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

@[simp] theorem coeff_mapCoeff {S : Type*} [CommRing S] (σ : R →+* S) : (mapCoeff σ F).coeff α = σ (F.coeff α) := rfl

theorem mapCoeff_C {S : Type*} [CommRing S] (σ : R →+* S) : mapCoeff σ (C a : HahnSeries Γ R) = C (σ a) := map_C a σ

theorem exists_of_pow_eq [IsDomain R] (κ : ℂ →+* R) {m : ℕ} (hm : m ≠ 0) (h : a ^ m = b ^ m) : ∃ ζ : ℂ, ζ ^ m = 1 ∧ a = κ ζ * b := by
  have p := Complex.isPrimitiveRoot_exp m hm
  have := congrArg (Polynomial.eval a) (X_pow_sub_C_eq_prod (p.map_of_injective κ.injective) (Nat.pos_of_ne_zero hm) (rfl : b ^ m = _))
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, h, sub_self] at this
  obtain ⟨i, -, e⟩ := prod_eq_zero_iff.1 this.symm
  exact ⟨_ ^ i, by rw [pow_right_comm, p.pow_eq_one, one_pow], by rw [map_pow]; exact sub_eq_zero.1 e⟩

end QuaternionForms.Modular
