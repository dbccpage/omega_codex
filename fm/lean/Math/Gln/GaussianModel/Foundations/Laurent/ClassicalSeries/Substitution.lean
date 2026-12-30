import Gln.GaussianModel.Foundations.Laurent.ClassicalSeries.PowerSeries

noncomputable section
namespace GaussianFoundations.Laurent
open PowerSeries Function
open scoped LaurentSeries

abbrev Subst (k : Type*) [Field k] := k⸨X⸩ →ₐ[k] k⸨X⸩

namespace Subst
variable {k : Type*} [Field k] {x y : k⸨X⸩} {f : k⟦X⟧} {m n : ℕ}

variable (k) in
def var : k⸨X⸩ := HahnSeries.single 1 1

@[simp high] theorem coe_X : ((X : k⟦X⟧) : k⸨X⸩) = var k := PowerSeries.coe_X
@[simp high] theorem coe_C (c : k) : ((C c : k⟦X⟧) : k⸨X⸩) = algebraMap k _ c := rfl
theorem algebraMap_eq (c : k) : algebraMap k k⸨X⸩ c = HahnSeries.single 0 c := PowerSeries.coe_C c
@[simp] theorem var_ne_zero : var k ≠ 0 := by simp [var]
@[simp] theorem order_var : (var k).order = 1 := HahnSeries.order_single one_ne_zero
theorem coe_inj {g : k⟦X⟧} : (f : k⸨X⸩) = g ↔ f = g := HahnSeries.ofPowerSeries_injective.eq_iff
@[simp] theorem coe_eq_zero : (f : k⸨X⸩) = 0 ↔ f = 0 := by simp [← coe_inj]

theorem order_mul (h : x ≠ 0) (j : y ≠ 0) : (x * y).order = x.order + y.order := HahnSeries.order_mul h j

theorem order_inv : x⁻¹.order = -x.order := by
  obtain rfl | z := eq_or_ne x 0
  · simp
  · have := order_mul z (inv_ne_zero z); simp [z] at this; omega

theorem order_zpow (n : ℤ) : (x ^ n).order = n * x.order := by obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg <;> simp [order_inv]

theorem exists_unit (z : x ≠ 0) : ∃ u : k⟦X⟧, IsUnit u ∧ x = var k ^ x.order * u :=
  ⟨x.powerSeriesPart, by simpa [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply, -coeff_zero_eq_constantCoeff],
    by rw [var, ← RatFunc.single_zpow, x.single_order_mul_powerSeriesPart]⟩

theorem order_nonneg : 0 ≤ x.order ↔ ∃ f : k⟦X⟧, f = x := by
  refine ⟨fun h => ⟨_, x.X_order_mul_powerSeriesPart (Int.toNat_of_nonneg h)⟩, fun ⟨f, e⟩ => not_lt.1 fun l => ?_⟩
  have : x.coeff x.order = 0 := by nth_rw 1 [← e]; simp [coeff_coe, l]
  simp_all

theorem order_unit (u : IsUnit f) : (f : k⸨X⸩).order = 0 := by
  obtain ⟨u, rfl⟩ := u
  have := order_nonneg.2 ⟨(u⁻¹).1, map_units_inv _ u⟩
  exact le_antisymm (by simpa [order_inv] using this) (order_nonneg.2 ⟨_, rfl⟩)

variable (τ : Subst k) {α σ : Subst k}

theorem exists_power : ∃ φ : k⟦X⟧ →ₐ[k] k⟦X⟧, ∀ f : k⟦X⟧, φ f = τ f := by
  have one {f : k⟦X⟧} (h : constantCoeff f = 1) : (τ f).order = 0 := by
    obtain ⟨n, l, z⟩ : ∃ n > (τ f).order.natAbs, (n : k) ≠ 0 := by
      by_contra! h; simpa [h _ (Nat.lt_add_one _), Nat.cast_succ (_ + 1), -Nat.cast_add] using h (_ + 1 + 1) (Nat.lt_succ_of_le (Nat.le_succ _))
    obtain ⟨g, e⟩ := Power.exists_pow_eq (f := f) z one_ne_zero (by simp [h])
    exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d := n) (by simp [← e]) l
  have (f : k⟦X⟧) : ∃ g : k⟦X⟧, g = τ f := by
    obtain ⟨g, e⟩ := order_nonneg.1 (one (f := f + C (1 - constantCoeff f)) (by simp)).ge
    exact ⟨g - C (1 - constantCoeff f), by simp [e]⟩
  choose φ e using this
  refine ⟨⟨.mk' ⟨⟨φ, ?_⟩, ?_⟩ ?_, ?_⟩, e⟩ <;> simp [← coe_inj, e, RingHom.mk']

def power : k⟦X⟧ →ₐ[k] k⟦X⟧ := τ.exists_power.choose

theorem coe_power (f : k⟦X⟧) : τ.power f = τ f := τ.exists_power.choose_spec f

@[ext high] theorem ext (h : α (var k) = σ (var k)) : α = σ :=
  have : α.power = σ.power := Power.hom_ext (by simpa [← coe_inj, coe_power])
  AlgHom.coe_ringHom_injective (IsFractionRing.ringHom_ext (A := k⟦X⟧) (by simp [← coe_power, this]))

def deg : ℕ := (τ (var k)).order.toNat

theorem order_apply_var : (τ (var k)).order = τ.deg := (Int.toNat_of_nonneg (order_nonneg.2 ⟨τ.power X, by simp [coe_power]⟩)).symm

theorem power_X_dvd : τ.power X ∣ X ^ τ.deg := by
  obtain ⟨u, i, e⟩ := exists_unit (x := τ (var k)) (by simp)
  rw [show τ.power X = X ^ τ.deg * u by simpa [← coe_inj, coe_power, order_apply_var] using e, i.mul_right_dvd]

@[simp] theorem deg_ne_zero : τ.deg ≠ 0 := fun z => by simpa [z, X_dvd_iff] using (Power.X_dvd_hom _).trans τ.power_X_dvd
@[simp] theorem deg_pos : 0 < τ.deg := τ.deg_ne_zero.bot_lt

@[simp] theorem order_apply (x : k⸨X⸩) : (τ x).order = τ.deg * x.order := by
  obtain rfl | z := eq_or_ne x 0
  · simp
  obtain ⟨u, i, e⟩ := exists_unit z
  nth_rw 1 [e]
  rw [map_mul, order_mul (by simp [zpow_ne_zero]) (by simp [i.ne_zero]), ← coe_power, order_unit (i.map _)]
  simp [order_zpow, order_apply_var, mul_comm]

@[simp] theorem deg_mul : deg (α * σ) = α.deg * σ.deg := by have := order_apply_var (α * σ); simp at this; exact_mod_cast this.symm

theorem exists_eq (p : 0 < x.order) : ∃ τ : Subst k, τ (var k) = x := by
  have z : x ≠ 0 := by rintro rfl; simp at p
  obtain ⟨f, rfl⟩ := order_nonneg.1 p.le
  have h : HasSubst f := .of_constantCoeff_zero' (by simpa [coeff_coe] using HahnSeries.coeff_eq_zero_of_lt_order p)
  obtain ⟨φ, rfl⟩ : ∃ φ : k⟦X⟧ →ₐ[k] k⟦X⟧, φ X = f := ⟨_, substAlgHom_X h⟩
  have i : Injective φ.toRingHom := (injective_iff_map_eq_zero φ).2 fun g e => by_contra fun n => by
    rw [← X_pow_order_mul_divXPowOrder (f := g), map_mul, ((isUnit_divided_by_X_pow_order n).map φ).mul_left_eq_zero] at e
    simp_all
  have e g : (IsFractionRing.map i : k⸨X⸩ →+* k⸨X⸩) (g : k⟦X⟧) = φ g := IsLocalization.map_eq (S := k⸨X⸩) _ g
  exact ⟨⟨IsFractionRing.map i, fun c => by simpa using e (C c)⟩, by simpa using e X⟩

theorem exists_sum (y : k⸨X⸩) : ∃ x : ℕ → k⸨X⸩, y = ∑ i ∈ .range τ.deg, τ (x i) * var k ^ i := by
  obtain rfl | z := eq_or_ne y 0
  · exact ⟨0, by simp⟩
  obtain ⟨f, e⟩ := (order_nonneg (x := τ (var k ^ y.order.natAbs) * y)).1 <| by
    rw [order_mul (by simp) z]; simp
    nlinarith [neg_abs_le y.order, abs_nonneg y.order, show (1 : ℤ) ≤ τ.deg from mod_cast τ.deg_pos]
  obtain ⟨x, rfl⟩ := Power.exists_sum _ τ.power_X_dvd f
  refine ⟨fun i => (var k ^ y.order.natAbs)⁻¹ * x i, ?_⟩
  simp [coe_power] at e
  simp [mul_assoc, ← Finset.mul_sum, e]

theorem surjective (h : σ.deg = 1) : Surjective σ := fun y => let ⟨x, e⟩ := σ.exists_sum y; ⟨x 0, by simp [e, h]⟩

instance : IsLeftCancelMul (Subst k) := ⟨fun τ _ _ e => ext (τ.injective (DFunLike.congr_fun e _))⟩

theorem dvd_iff : α ∣ σ ↔ σ (var k) ∈ Set.range α := by
  refine ⟨fun ⟨τ, e⟩ => by simp [e], fun ⟨x, e⟩ => ?_⟩
  have : 0 < (α x).order := by simp [e]
  obtain ⟨τ, rfl⟩ := exists_eq (x := x) (by simpa using this)
  exact ⟨τ, ext e.symm⟩

theorem isUnit (h : σ.deg = 1) : IsUnit σ :=
  let ⟨τ, e⟩ := dvd_iff (σ := 1).2 (surjective h _); isUnit_iff_exists.2 ⟨τ, e.symm, mul_left_cancel (a := σ) (by simp [← mul_assoc, ← e])⟩

open Classical in
variable (k) in
def root (n : ℕ) : Subst k := if h : n = 0 then 1 else (exists_eq (x := var k ^ n) (by simp; omega)).choose

@[simp] theorem root_var (z : n ≠ 0) : root k n (var k) = var k ^ n := by rw [root, dif_neg z]; exact Exists.choose_spec (p := fun τ : Subst k => τ _ = _) _
@[simp] theorem deg_root (z : n ≠ 0) : (root k n).deg = n := by simp [deg, z]
theorem root_pow (z : n ≠ 0) : root k (n ^ m) = root k n ^ m := by
  induction m with
  | zero => ext1; simp
  | succ m i => rw [pow_succ (root k n), ← i]; ext1; simp [z, pow_succ, pow_mul]

end Subst
end GaussianFoundations.Laurent
