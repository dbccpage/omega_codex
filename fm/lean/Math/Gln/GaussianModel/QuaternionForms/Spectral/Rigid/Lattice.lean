import Gln.GaussianModel.QuaternionForms.Spectral.Rigid.DefinableSubmodules
import Gln.GaussianModel.QuaternionForms.Spectral.Rigid.Volume

noncomputable section
namespace QuaternionForms.Rigid
open GaussianFoundations.Laurent Set Function
open scoped NNReal

class Powers (R : Type) [NRing R] where
  pw : ℝ≥0 → R
  smul_pw (g : 𝔖) (s) : g • pw s = pw s

export Powers (pw smul_pw)
attribute [simp] smul_pw

variable {R E : Type} [NRing R] [VField E] {σ τ υ : R →ₙ+* 𝒪 E} {n m e : 𝒪 E} {a : R} {t : ℝ≥0 → R → ℝ}

@[simp] theorem unit_mul : σ 1 * σ a = σ a := by rw [← map_mul, one_mul]
@[simp] theorem mul_unit : σ a * σ 1 = σ a := by rw [← map_mul, mul_one]
@[simp] theorem mk_apply (f : R →ₙ* 𝒪 E) (h k) : (⟨f, h, k⟩ : R →ₙ+* 𝒪 E) a = f a := rfl
theorem assoc {A : Type} [Semigroup A] {x y z : A} (h : x * y = z) (w) : w * x * y = w * z := by rw [mul_assoc, h]

structure Hom (σ τ : R →ₙ+* 𝒪 E) (n : 𝒪 E) : Prop where
  eq (a : R) : τ a * n = n * σ a
  right : n * σ 1 = n

theorem Hom.left (h : Hom σ τ n) : τ 1 * n = n := (h.eq 1).trans h.right
theorem Hom.mul (k : Hom τ υ m) (h : Hom σ τ n) : Hom σ υ (m * n) := ⟨fun a => by rw [← mul_assoc, k.eq, assoc (h.eq a), mul_assoc], assoc h.right _⟩
theorem Hom.add (k : Hom σ τ m) (h : Hom σ τ n) : Hom σ τ (m + n) := ⟨by simp [mul_add, add_mul, h.eq, k.eq], by rw [add_mul, h.right, k.right]⟩

structure IsDissection (σ τ υ : R →ₙ+* 𝒪 E) : Prop where
  add : τ 1 + υ 1 = σ 1
  sub (a : R) : σ a * τ 1 = τ a
  quot (a : R) : υ 1 * σ a = υ a

namespace IsDissection
variable (d : IsDissection σ τ υ)
include d

theorem quot_sub : υ 1 * τ 1 = 0 := by simpa [← d.add, mul_add] using d.quot 1
theorem hom_sub : Hom τ σ (τ 1) := ⟨by simp [d.sub], by simp⟩
theorem hom_quot : Hom σ υ (υ 1) := ⟨by simp [d.quot], d.quot 1⟩
theorem sub_quot : τ 1 * υ 1 = 0 := by simpa [← d.add, mul_add, add_mul, d.quot_sub] using unit_mul (σ := σ) (a := 1)
theorem zero : υ 1 * τ a = 0 := by rw [← unit_mul (σ := τ), ← mul_assoc, d.quot_sub, zero_mul]

theorem rank : ‖(τ 1 : E)‖ + ‖(υ 1 : E)‖ = ‖(σ 1 : E)‖ := by
  rw [← d.add, 𝒪.coe_add, rank_add] <;> simp [← 𝒪.coe_mul, d.sub_quot, d.quot_sub]

theorem vol_le (s a) : vol s (τ a) + vol s (υ a) ≤ vol s (σ a) := by
  rw [← d.sub, ← d.quot]; exact vol_triangular unit_mul (by rw [assoc (d.sub a), d.zero])

end IsDissection

theorem exists_dissection_invariant_kernel (r : n * σ 1 = n) (h : ∀ a, ∃ b, b * n = n * σ a) :
    ∃ τ υ, IsDissection σ τ υ ∧ n * υ 1 = n ∧ ‖(υ 1 : E)‖ = ‖(n : E)‖ ∧ ∀ y, n * y = 0 → υ 1 * y = 0 := by
  obtain ⟨e, i, m, k, z⟩ := exists_coimage n
  have o : e * σ 1 = e := by simpa [mul_sub, sub_eq_zero] using z (σ 1 - 1) (by simp [mul_sub, r])
  have c a : e * σ a * e = e * σ a := by
    obtain ⟨b, p⟩ := h a
    simpa [mul_sub, sub_eq_zero, mul_assoc] using z (σ a * (e - 1)) (by simp [mul_sub, ← mul_assoc, ← p, assoc m])
  have c' x a : x * e * σ a * e = x * e * σ a := by rw [mul_assoc x, assoc (c a)]
  have w : n * (σ 1 * e * σ 1) = n := by simp [← mul_assoc, r, m]
  refine ⟨⟨⟨fun a => σ a * (1 - e), ?_⟩, by simp, by simp [add_mul]⟩, ⟨⟨fun a => σ 1 * e * σ a, ?_⟩, by simp, by simp [mul_add]⟩, ⟨?_, ?_, ?_⟩, w,
    (k ▸ rank_mul_le_mid (σ 1 : E) e (σ 1)).antisymm ?_, fun y p => by simp [mul_assoc, o, z y p]⟩
  rotate_right
  · nth_rw 1 [← w]; exact rank_mul_le_right (n : E) _
  all_goals simp [mul_sub, sub_mul, ← mul_assoc, c', assoc o, fun a => assoc (mul_unit (σ := σ) (a := a))]

def shift (f : Frame) (i : ℕ) (σ : R →ₙ+* 𝒪 E) : R →ₙ+* 𝒪 E := σ.comp (freshHom f i).toNonUnitalRingHom

@[simp] theorem shift_apply {f i} : shift f i σ a = σ (fresh f i a) := rfl
theorem Hom.shift (h : Hom σ τ n) (f i) : Hom (shift f i σ) (shift f i τ) n := ⟨fun _ => h.eq _, by simp [h.right]⟩

structure Good (t : ℝ≥0 → R → ℝ) (σ : R →ₙ+* 𝒪 E) : Prop where
  vol (s) (a : R) : vol s (σ a) = ‖(σ 1 : E)‖ * t s a

namespace Good

theorem zero : Good t (0 : R →ₙ+* 𝒪 E) := ⟨by simp⟩

theorem shift [HasConst R] (h : Good t σ) (f i) : Good t (shift f i σ) := by
  refine ⟨fun s a => ?_⟩
  obtain ⟨g, e⟩ := exists_fresh_eq f i a
  obtain ⟨_, ⟨θ, rfl⟩, -, k⟩ := HasConst.serves R g ∅ (fun _ => a) countable_empty (by simp)
  replace k : θ * a = g • a * θ := k 0
  rw [shift_apply, shift_apply, fresh_one, ← h.vol, e]
  exact vol_eq_of_mul (a := σ θ) (b := σ ↑θ⁻¹) (c := σ ↑θ⁻¹) (d := σ θ) (by simp [← map_mul, k]) (by simp [← map_mul, mul_assoc, ← k])

theorem exists_sum (h : Good t σ) (k : Good t τ) (l : ‖(σ 1 : E)‖ + ‖(τ 1 : E)‖ ≤ 1) : ∃ υ i p j q, Good t υ ∧ Hom σ υ i ∧ Hom υ σ p ∧ Hom τ υ j ∧
    Hom υ τ q ∧ i * p + j * q = υ 1 ∧ ‖(υ 1 : E)‖ = ‖(σ 1 : E)‖ + ‖(τ 1 : E)‖ ∧ p * i = σ 1 ∧ q * j = τ 1 ∧ p * j = 0 ∧ q * i = 0 := by
  have I (σ : R →ₙ+* 𝒪 E) : IsIdempotentElem (σ 1 : E) := congrArg 𝒪.val unit_mul
  obtain ⟨x, y, vx, vy, e⟩ := exists_factor_int (a := (1 - σ 1 : E)) (I τ) (τ 1).v_nonneg (by rw [rks_idem (I σ).one_sub le_rfl, rank_one_sub (I σ)]; linarith)
  lift x to 𝒪 E using vx
  lift y to 𝒪 E using vy
  replace e : x * (1 - σ 1) * y = τ 1 := mod_cast e
  obtain ⟨j, q, qj, pj, qi, jr, ql⟩ : ∃ j q, q * j = τ 1 ∧ (∀ a, σ a * j = 0) ∧ (∀ a, q * σ a = 0) ∧ j * τ 1 = j ∧ τ 1 * q = q :=
    ⟨(1 - σ 1) * y * τ 1, τ 1 * x * (1 - σ 1),
      (by simp only [mul_assoc] : _ = τ 1 * (x * ((1 - σ 1) * (1 - σ 1)) * y) * τ 1).trans (by simp [(IsIdempotentElem.one_sub unit_mul).eq, e]),
      by simp [← mul_assoc, mul_sub], by simp [mul_assoc, sub_mul], by simp [mul_assoc], by simp [← mul_assoc]⟩
  let υ : R →ₙ+* 𝒪 E := ⟨⟨fun a => σ a + j * τ a * q, by simp [mul_add, add_mul, ← mul_assoc, pj, assoc (qi _), assoc qj, assoc (mul_unit (σ := τ))]⟩,
    by simp, fun a b => by simp [mul_add, add_mul]; abel⟩
  have u a : υ a = σ a + j * τ a * q := rfl
  have z a : q * (j * τ a * q) * j = τ a := by simp [← mul_assoc, qj, assoc qj]
  have r : ‖(υ 1 : E)‖ = ‖(σ 1 : E)‖ + ‖(τ 1 : E)‖ := by
    rw [u, 𝒪.coe_add, rank_add_of_blocks (I σ) (by norm_cast; simp [← mul_assoc, pj]) (I σ) (by norm_cast; simp [mul_assoc, qi])]
    exact congrArg _ ((rank_mul_le_mid (j : E) ..).antisymm (by nth_rw 1 [← z]; exact rank_mul_le_mid (q : E) ..))
  refine ⟨υ, σ 1, σ 1, j, q, ⟨fun s a => ?_⟩,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, jr⟩, ⟨?_, ?_⟩, ?_, r, unit_mul, qj, pj 1, qi 1⟩
  · rw [r, u, vol_add unit_mul (by simp [← mul_assoc, pj]) mul_unit (by simp [mul_assoc, qi]), vol_eq_of_mul rfl (z a), h.vol, k.vol, add_mul]
  all_goals simp [u, mul_add, add_mul, ← mul_assoc, pj, qi, assoc (qi _), qj, assoc qj, assoc (mul_unit (σ := τ)), jr, ql]

theorem exists_small (h : Good t σ) {r : ℝ} (p : 0 ≤ r) (l : r ≤ 1) : ∃ τ : R →ₙ+* 𝒪 E, Good t τ ∧ ‖(τ 1 : E)‖ = r * ‖(σ 1 : E)‖ := by
  obtain ⟨c, i, rfl⟩ := exists_idempotent (Const E) p l
  let f : Frame := default
  have N i (x : 𝒪 E) : ‖((fresh f i x : 𝒪 E) : E)‖ = ‖(x : E)‖ := rank_smul _ (x : E)
  obtain ⟨e, i, k, n⟩ : ∃ e : 𝒪 E, e * e = e ∧ (∀ x : 𝒪 E, e ⫫ fresh f 1 x) ∧ ‖(e : E)‖ = ‖c‖ :=
    ⟨fresh f 0 (𝒪.ofConst E c), by rw [← fresh_mul, ← map_mul, i], fun _ => by apart, N ..⟩
  have n : ‖((e * fresh f 1 (σ 1) : 𝒪 E) : E)‖ = ‖c‖ * ‖(σ 1 : E)‖ := by have := k (σ 1); rw [𝒪.coe_mul, Apart.rank_mul (by apart), n, N]
  refine ⟨⟨⟨fun a => e * fresh f 1 (σ a), fun a b => by simp [(k _).comm.symm.mul_mul_mul_comm, i]⟩, by simp, by simp [mul_add]⟩,
    ⟨fun s a => (vol_idem_mul (k _) i).trans ?_⟩, n⟩
  erw [n, vol_smul, h.vol, mul_assoc]; congr

theorem exists_rank (h : Good t σ) (o : 0 < ‖(σ 1 : E)‖) {r : ℝ} (p : 0 ≤ r) (l : r ≤ 1) : ∃ τ : R →ₙ+* 𝒪 E, Good t τ ∧ ‖(τ 1 : E)‖ = r := by
  obtain ⟨n, k⟩ := pow_unbounded_of_one_lt (r / ‖(σ 1 : E)‖) one_lt_two
  induction n generalizing r with
  | zero => simpa only [div_mul_cancel₀ _ o.ne'] using h.exists_small (div_nonneg p o.le) k.le
  | succ n i =>
    obtain ⟨τ, g, e⟩ := i (r := r / 2) (by linarith) (by linarith) (by rw [div_right_comm]; linarith [pow_succ (2 : ℝ) n])
    obtain ⟨υ, _, _, _, _, g, -, -, -, -, -, q, -⟩ := g.exists_sum g (by linarith)
    exact ⟨υ, g, by linarith⟩

theorem mem_one [HasConst R] {E' : Type} [VField E'] {τ : R →ₙ+* 𝒪 E'} (h : Good t σ) (k : Good t τ) (o : 0 < ‖(σ 1 : E)‖)
    {Φ : Formula R} (m : Φ.Mem σ (σ 1)) : Φ.Mem τ (τ 1) := by
  obtain ⟨a, b, e⟩ := Φ.exists_dvd
  obtain ⟨y, m⟩ := (e σ).1 m
  rw [e, map_mul]
  refine dvd_of_vol fun s => ?_
  have := vol_mul_left (s := s) (σ (a * b)) y
  rw [← m, h.vol, h.vol] at this
  grw [← map_mul, k.vol, k.vol, le_of_mul_le_mul_left this o]

end Good

theorem eq_one_of_rank {A : Type} [Ring A] {σ : A →ₙ+* 𝒪 E} (h : ‖(σ 1 : E)‖ = 1) : σ 1 = 1 :=
  𝒪.ext ((isUnit_iff_rank.2 h).mul_left_cancel (by simp [← 𝒪.coe_mul, ← map_mul]))

variable [Powers R]

theorem power_mul_comm (s) (a : R) : pw s * a = a * pw s := (Apart.of_fixed (smul_pw · s)).comm

def Pure (t : ℝ≥0 → R → ℝ) : Prop := ∀ s r, t (s + r) (pw s) = r

structure IsRigid (t : ℝ≥0 → R → ℝ) : Prop where
  pure : Pure t
  good {E : Type} [VField E] {σ τ υ : R →ₙ+* 𝒪 E} : Good t σ → IsDissection σ τ υ → Good t τ ∧ Good t υ

omit [Powers R] in
theorem rank_apply_le (σ : R →ₙ+* 𝒪 E) (a) : ‖(σ a : E)‖ ≤ ‖(σ 1 : E)‖ := by simpa [← 𝒪.coe_mul] using rank_mul_le_left (σ 1 : E) (σ a)

theorem Good.pure (g : Good t σ) (p : Pure t) (s : ℝ≥0) : (s : ℝ) ≤ v (σ (pw s) : E) ∧ ‖(σ 1 : E)‖ ≤ rks s (σ (pw s) : E) :=
  (pure_iff (rank_apply_le ..)).1 fun r => by rw [g.vol, p]

theorem Good.exists_inv (g : Good t σ) (p : Pure t) (s : ℝ≥0) : ∃ y : E, (-s : ℝ) ≤ v y ∧ σ (pw s) * y = σ 1 ∧ ∀ r, Commute (σ r : E) y := by
  have i : IsIdempotentElem (σ 1 : E) := congrArg 𝒪.val unit_mul
  obtain ⟨⟨u, e⟩, l⟩ := (rks_eq_one_iff (s := s) (a := (σ (pw s) + (1 - σ 1) : E))).1 <| (rks_le_one ..).antisymm <| by
    rw [rks_add_of_blocks (σ 1).v_nonneg (σ 1).v_nonneg, rks_idem i.one_sub s.coe_nonneg, rank_one_sub i]
    · linarith [(g.pure p s).2]
    all_goals simp [mul_sub, sub_mul, ← 𝒪.coe_mul]
  refine ⟨↑u⁻¹, by simpa [← e] using l, by simp [Units.mul_inv_eq_iff_eq_mul, e, mul_add, mul_sub, ← 𝒪.coe_mul], fun r => .units_inv_right ?_⟩
  simp only [commute_iff_eq, e, mul_add, add_mul, mul_sub, sub_mul, ← 𝒪.coe_mul, ← map_mul, power_mul_comm, one_mul, mul_one]

end QuaternionForms.Rigid
