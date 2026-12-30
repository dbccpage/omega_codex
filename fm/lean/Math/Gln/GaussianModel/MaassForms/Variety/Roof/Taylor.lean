import Gln.GaussianModel.MaassForms.Variety.Roof.Basic

namespace Maass.Roofs
open GaussianFoundations GaussianFoundations.Galois Filter Topology Varieties
open scoped Nat
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι}
  {ξ η ρ ω : 𝓕.Cl} {c : 𝓕.Chow} {s t C : ℝ}

local notation "d" => Fintype.card ι

def power (ξ : 𝓕.Cl) : ℝ := 𝓕.inter ((ξ : 𝓕.Chow) ^ d)

def along (ξ : 𝓕.Cl) : 𝓕.Cl →ₗ[ℝ] ℝ where
  toFun η := 𝓕.inter ((ξ : 𝓕.Chow) ^ (d - 1) * η)
  map_add' := by simp [mul_add]
  map_smul' := by simp

theorem along_apply (ξ η : 𝓕.Cl) : along ξ η = 𝓕.inter ((ξ : 𝓕.Chow) ^ (d - 1) * η) := rfl

theorem power_eq (ξ : 𝓕.Cl) : power ξ = (d)! * 𝓕.vol ξ := by rw [Varieties.vol, power]; field_simp

theorem power_smul (t : ℝ) (ξ : 𝓕.Cl) : power (t • ξ) = t ^ d * power ξ := by simp [power, smul_pow]

theorem along_smul (t : ℝ) (ξ η : 𝓕.Cl) : along (t • ξ) η = t ^ (d - 1) * along ξ η := by simp [along_apply, smul_pow]

theorem continuous_inter (ξ ρ : 𝓕.Cl) (e : ℕ) (c) : Continuous fun t : ℝ => 𝓕.inter (((ξ + t • ρ : 𝓕.Cl) : 𝓕.Chow) ^ e * c) := by
  induction e generalizing c with
  | zero => simp [continuous_const]
  | succ e i =>
    convert (i (ξ * c)).add (continuous_id.mul (i (ρ * c))) using 2
    simp [pow_succ, mul_add, add_mul, mul_assoc]

theorem continuous_along (ξ ρ η : 𝓕.Cl) : Continuous fun t : ℝ => along (ξ + t • ρ) η := continuous_inter ..

theorem continuous_power (ξ ρ : 𝓕.Cl) : Continuous fun t : ℝ => power (ξ + t • ρ) := by simpa only [mul_one, power] using continuous_inter ξ ρ d 1

theorem small_lt {f g : ℝ → ℝ} (h : f 0 < g 0) (a : Continuous f := by fun_prop) (b : Continuous g := by fun_prop) : ∀ᶠ t in 𝓝[>] 0, f t < g t :=
  nhdsWithin_le_nhds (a.continuousAt.eventually_lt b.continuousAt h)

theorem exists_small {P : ℝ → Prop} (h : ∀ᶠ t in 𝓝[>] 0, P t) : ∃ t > 0, P t := (eventually_mem_nhdsWithin.and h).exists

variable [Nonempty ι]

theorem lift_power (ξ : 𝓕.Cl) : ∀ᶠ k in 𝓕.slow, power (𝓕.up k ξ) = power ξ := by simpa [power] using inter_up ((ξ : 𝓕.Chow) ^ d)

theorem lift_along (ξ η : 𝓕.Cl) : ∀ᶠ k in 𝓕.slow, along (𝓕.up k ξ) (𝓕.up k η) = along ξ η := by
  simpa [along_apply] using inter_up ((ξ : 𝓕.Chow) ^ (d - 1) * (η : 𝓕.Chow))

theorem along_self (ξ : 𝓕.Cl) : along ξ ξ = power ξ := by rw [along_apply, pow_sub_one_mul Fintype.card_ne_zero, power]

theorem power_nonneg (x : Nef ξ) : 0 ≤ power ξ := ((Moving.of x).pow _).inter_nonneg

theorem along_nonneg (x : Nef ξ) (y : Nef η) : 0 ≤ along ξ η := (((Moving.of x).pow _).mul (.of y)).inter_nonneg

theorem power_mono (x : Nef ξ) (y : Nef η) (l : ξ ≤ η) : power ξ ≤ power η := by simpa [power] using inter_pow_mul_mono x y l d .one

theorem along_mono (x : Nef ξ) (y : Nef η) (l : ξ ≤ η) (r : Nef ρ) : along ξ ρ ≤ along η ρ := inter_pow_mul_mono x y l _ (.of r)

theorem along_mono_right (x : Nef ξ) (l : η ≤ ρ) : along ξ η ≤ along ξ ρ := by
  simpa only [along_apply, mul_comm] using inter_mul_mono l ((Moving.of x).pow (d - 1))

theorem pow_add_mem (x : Nef ξ) (y : Nef η) (e : ℕ) (m : Moving c) :
    𝓕.inter ((ξ + η : 𝓕.Chow) ^ (e + 1) * c) - 𝓕.inter ((ξ : 𝓕.Chow) ^ (e + 1) * c) ∈
      Set.Icc ((e + 1) * 𝓕.inter ((ξ : 𝓕.Chow) ^ e * η * c)) ((e + 1) * 𝓕.inter ((ξ + η : 𝓕.Chow) ^ e * η * c)) := by
  induction e generalizing c with
  | zero => simp [add_mul]
  | succ e i =>
    have mono := inter_pow_mul_mono x (x.add y) (le_add_of_nonneg_right y.nonneg) (e + 1) ((Moving.of y).mul m)
    have a := (i ((Moving.of x).mul m)).1
    have b := (i ((Moving.of (x.add y)).mul m)).2
    simp only [Cl.coe_add, pow_succ] at a b mono ⊢
    generalize (ξ + η : 𝓕.Chow) ^ e = P at *
    generalize (ξ : 𝓕.Chow) ^ e = Q at *
    simp only [mul_add, add_mul, map_add, mul_assoc, mul_left_comm (η : 𝓕.Chow) ξ, Nat.cast_succ] at a b mono ⊢
    constructor <;> linarith

theorem power_add_mem (x : Nef ξ) (y : Nef η) : power (ξ + η) - power ξ ∈ Set.Icc (d * along ξ η) (d * along (ξ + η) η) := by
  obtain ⟨e, h⟩ := Nat.exists_eq_add_one_of_ne_zero (Fintype.card_ne_zero (α := ι))
  simpa [power, along_apply, h] using pow_add_mem x y e .one

theorem pow_add_le (x : Nef ξ) (y : Nef η) (w : Nef ω) (l : ξ + η ≤ ω) (s0 : 0 ≤ s) (l' : η ≤ s • ω) (e : ℕ) (m : Moving c) :
    𝓕.inter ((ξ + η : 𝓕.Chow) ^ e * c) ≤ 𝓕.inter ((ξ : 𝓕.Chow) ^ e * c) + e * s * 𝓕.inter ((ω : 𝓕.Chow) ^ e * c) := by
  induction e generalizing c with
  | zero => simp
  | succ e i =>
    have a := i ((Moving.of x).mul m)
    have b := inter_pow_mul_mono (x.add y) w l e ((Moving.of y).mul m)
    have u := inter_mul_mono l' (((Moving.of w).pow e).mul m)
    have v := mul_le_mul_of_nonneg_left (inter_mul_mono ((le_add_of_nonneg_right y.nonneg).trans l) (((Moving.of w).pow e).mul m))
      (show 0 ≤ e * s by positivity)
    rw [mul_left_comm, mul_left_comm (↑(s • ω) : 𝓕.Chow)] at u
    rw [mul_left_comm (ξ : 𝓕.Chow), mul_left_comm (ω : 𝓕.Chow)] at v
    simp only [Cl.coe_add, Cl.coe_smul, pow_succ, mul_assoc, add_mul, mul_add, map_add, smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul,
      Nat.cast_succ] at a b u v ⊢
    linarith

variable (ι) in
def bound (C : ℝ) : ℝ := (d)! * (|C| + 2) ^ d

omit [Nonempty ι] in
theorem bound_pos (C) : 0 < bound ι C := by unfold bound; positivity

structure Below (C : ℝ) (ξ : 𝓕.Cl) : Prop where
  nef : Nef ξ
  le (i) : 𝓕.degree i ξ ≤ C

theorem below_cls {X} (x : 𝓕.Rational X) (h : ∀ i, 𝓕.deg X i ≤ C) : Below C (𝓕.cls X) := ⟨.cls X, by simpa only [degree_cls x]⟩

theorem degree_rulings (i) : 𝓕.degree i 𝓕.rulings = 1 := by classical simp [rulings, degree_ruling]

theorem below_rulings : Below 1 𝓕.rulings := ⟨by simp, fun i => (degree_rulings i).le⟩

theorem Below.mono (x : Below s ξ) (l : s ≤ t) : Below t ξ := ⟨x.nef, fun i => (x.le i).trans l⟩

theorem Below.add (x : Below s ξ) (y : Below t η) : Below (s + t) (ξ + η) :=
  ⟨x.nef.add y.nef, fun i => by rw [map_add]; exact add_le_add (x.le i) (y.le i)⟩

theorem Below.smul (x : Below s ξ) (p : 0 ≤ t) : Below (t * s) (t • ξ) :=
  ⟨x.nef.smul p, fun i => by rw [map_smul]; exact mul_le_mul_of_nonneg_left (x.le i) p⟩

theorem Below.inv (x : Below s ξ) (p : 0 < s) : Below 1 (s⁻¹ • ξ) := inv_mul_cancel₀ p.ne' ▸ x.smul (inv_pos.2 p).le

theorem Below.power_le' (x : Below s ξ) (l : s ≤ C + 2) : power ξ ≤ bound ι C := by
  grw [power_eq, bound, x.nef.vol_le, ← Finset.card_univ, ← Finset.prod_const]
  gcongr with i
  exacts [fun i _ => x.nef.degree_nonneg i, by linarith [x.le i, le_abs_self C]]

theorem Below.power_le (x : Below C ξ) : power ξ ≤ bound ι C := x.power_le' (by simp)

theorem Below.along_le (x : Below C ξ) (y : Below s η) (p : 0 < s) : along ξ η ≤ s * bound ι C := by
  have w := x.add (y.inv p)
  grw [← inv_mul_le_iff₀ p, ← smul_eq_mul, ← map_smul, ← w.power_le' (C := C) (by linarith), ← along_self]
  exact (along_mono x.nef w.nef (le_add_of_nonneg_right (y.inv p).nef.nonneg) (y.inv p).nef).trans
    (along_mono_right w.nef (le_add_of_nonneg_left x.nef.nonneg))

theorem Below.along_add_le (x : Below C ξ) (y : Below s η) (r : Below t ρ) (p : 0 < s) (s1 : s ≤ 1) (q : 0 < t) :
    along (ξ + η) ρ ≤ along ξ ρ + d * s * (t * bound ι C) := by
  have w := (x.add (y.inv p)).add (r.inv q)
  have u : along (ξ + s⁻¹ • η + t⁻¹ • ρ) ρ ≤ t * bound ι C := by
    grw [← inv_mul_le_iff₀ q, ← smul_eq_mul, ← map_smul, ← w.power_le' (C := C) (by linarith), ← along_self]
    exact along_mono_right w.nef (le_add_of_nonneg_left (x.add (y.inv p)).nef.nonneg)
  have := pow_add_le x.nef y.nef w.nef
    (le_add_of_le_of_nonneg (add_le_add le_rfl (le_smul_of_one_le_left y.nef.nonneg ((one_le_inv₀ p).2 s1))) (r.inv q).nef.nonneg) p.le
    ((inv_smul_le_iff_of_pos p).1 (le_add_of_le_of_nonneg (le_add_of_nonneg_left x.nef.nonneg) (r.inv q).nef.nonneg)) (d - 1) (.of r.nef)
  rw [← Cl.coe_add] at this
  exact this.trans (add_le_add le_rfl (mul_le_mul (by gcongr; simp) u (along_nonneg w.nef r.nef) (by positivity)))

end
end Maass.Roofs
