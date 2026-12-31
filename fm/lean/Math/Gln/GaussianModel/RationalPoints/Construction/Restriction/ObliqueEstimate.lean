import Gln.GaussianModel.Foundations.Slopes.ConvexAnalysis
import Gln.GaussianModel.RationalPoints.Construction.QuadraticForms.PositiveMixture

noncomputable section
namespace GaussianFoundations.Points.Construction.Cut
open Filter Topology MeasureTheory Set Probe
open HarderNarasimhanLattice (HasSubgradient)

theorem oblique {q n r M : ℝ → ℝ} {κ c θ C b : ℝ} (sub : HasSubgradient n r) (mn : Monotone n) (mM : Monotone M) (k : 0 ≤ κ) (p : 0 ≤ c) (t : θ ∈ Icc 0 1) (l : 0 ≤ b)
    (step : ∀ a, ∀ δ > 0, q (a + δ) - q a ≤ δ * (M a - c * n a) + κ * a * (n (a + θ * δ) - n a - θ * (n (a + δ) - n a)) + C * δ ^ 2) :
    q b - q (-b) ≤ (∫ a in -b..b, M a) - c * ∫ a in -b..b, n a := by
  have bounds {f : ℝ → ℝ} (m : Monotone f) {u v} (l : u ≤ v) : (∫ a in -b..v, f a) - (∫ a in -b..u, f a) ∈ Icc ((v - u) * f u) ((v - u) * f v) := by
    rw [intervalIntegral.integral_interval_sub_left m.intervalIntegrable m.intervalIntegrable]
    exact ⟨by simpa using intervalIntegral.integral_mono_on (μ := volume) l intervalIntegrable_const m.intervalIntegrable fun _ h => m h.1,
      by simpa using intervalIntegral.integral_mono_on (μ := volume) l m.intervalIntegrable intervalIntegrable_const fun _ h => m h.2⟩
  have := HarderNarasimhanLattice.le_of_increments (f := fun u => q u - (∫ a in -b..u, M a) + c * ∫ a in -b..u, n a) (m := fun u => c * n u + κ * b * θ * r u + C * u)
    (neg_le_self l) fun u v l₁ l₂ l₃ => ?_
  · simp at this; linarith
  obtain rfl | lt := l₂.eq_or_lt; simp
  have h := step u _ (sub_pos.2 lt)
  rw [add_sub_cancel] at h
  have d := mul_nonneg t.1 (sub_nonneg.2 l₂)
  have e : |n (u + θ * (v - u)) - n u - θ * (n v - n u)| ≤ θ * (v - u) * (r v - r u) := by
    have := mul_le_mul_of_nonneg_left (sub.monotone (by nlinarith [t.2] : u + θ * (v - u) ≤ v)) d
    rw [abs_le]; constructor
    · linarith [sub u (u + θ * (v - u)), mul_le_mul_of_nonneg_left (sub v u) t.1]
    · linarith [sub (u + θ * (v - u)) u, mul_le_mul_of_nonneg_left (sub u v) t.1]
  have := mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((abs_mul ..).trans_le (mul_le_mul (abs_le.2 ⟨l₁, l₂.trans l₃⟩) e (abs_nonneg _) l))) k
  linarith [(bounds mM l₂).1, mul_le_mul_of_nonneg_left (bounds mn l₂).2 p]

theorem integral_swap_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {G : α → ℝ → ℝ} {g : α → ℝ} {u v : ℝ} (l : u ≤ v) (m : ∀ z, Monotone (G z))
    (i : ∀ a, Integrable (G · a) μ) (j : Integrable g μ) (h : ∀ z, ∫ a in u..v, G z a ≤ g z) : ∫ a in u..v, ∫ z, G z a ∂μ ≤ ∫ z, g z ∂μ := by
  let F (a) := ∫ z, G z a ∂μ
  have T := ((tendsto_const_div_atTop_nhds_zero_nat (v - u)).mul_const (F v - F u)).const_add (∫ z, g z ∂μ)
  rw [zero_mul, add_zero] at T
  refine ge_of_tendsto T ((eventually_gt_atTop 0).mono fun N p => ?_)
  have e : u + N * ((v - u) / N) = v := by field_simp; ring
  have d : 0 ≤ (v - u) / N := div_nonneg (sub_nonneg.2 l) N.cast_nonneg
  generalize (v - u) / N = δ at *
  have key {f : ℝ → ℝ} (m : Monotone f) (N : ℕ) : (∫ a in u..u + N * δ, f a) - ∑ k ∈ .range N, δ * f (u + k * δ) ∈ Icc 0 (δ * (f (u + N * δ) - f u)) := by
    induction N with
    | zero => simp
    | succ N ih =>
      have l : u + N * δ ≤ u + (N + 1) * δ := by linarith
      have a := intervalIntegral.integral_mono_on (μ := volume) l intervalIntegrable_const m.intervalIntegrable fun _ h => m h.1
      have b := intervalIntegral.integral_mono_on (μ := volume) l m.intervalIntegrable intervalIntegrable_const fun _ h => m h.2
      rw [Finset.sum_range_succ, ← intervalIntegral.integral_add_adjacent_intervals (b := u + N * δ) m.intervalIntegrable m.intervalIntegrable]
      simp only [intervalIntegral.integral_const, smul_eq_mul] at a b
      push_cast; constructor <;> linarith [ih.1, ih.2]
  have a := (key (f := F) (fun _ _ l => integral_mono (i _) (i _) fun z => m z l) N).2
  have k (k : ℕ) (_ : k ∈ Finset.range N) := (i (u + k * δ)).const_mul δ
  have b := integral_mono (integrable_finsetSum _ k) j fun z => (sub_nonneg.1 (e ▸ (key (m z) N).1)).trans (h z)
  simp only [e, integral_finsetSum _ k, integral_const_mul] at a b; linarith

variable {Z : Flow} {S : Zeros.Spectrum Z} {E : Type*} [AddCommGroup E] [Module ℝ E] [ShiftRightModule S E] {n : Form E} {ψ : Z → ℝ} {R R' : ℝ} {H H' : E → ℝ → ℝ} {ε ε' : E → ℝ}

def spread (n : Form E) (ψ : Z → ℝ) (x : E) : ℝ := ∫ z, ψ z * n (shift z x - x)

structure Restricts (n : Form E) (ψ : Z → ℝ) (R : ℝ) (H : E → ℝ → ℝ) (ε : E → ℝ) : Prop where
  mono (x) : Monotone (H x)
  anti (x) : Antitone fun a => H x a - R * a
  nonneg (x a) : 0 ≤ H x a
  ge (x a) : R * a ≤ H x a
  scale (z : Z) (x a) : H (shift z x) (Z.exp z * a) = Z.exp z * H x a
  bdd : ∃ B, ∀ x, n x = 1 → H x 0 ≤ B
  integrable (x a) : Integrable fun z => ψ z * H (shift z x - x) (n (shift z x - x) * a)
  pos : 0 ≤ ψ
  posDef : n.PosDef
  le : ∃ K, ∀ x, n x = 1 → ∀ b ≥ 0, ∫ a in -b..b, H x a ≤ (∫ a in -b..b, ∫ z, ψ z * H (shift z x - x) (n (shift z x - x) * a)) +
    (1 - spread n ψ x) * (R * b ^ 2 / 2) + ε x + K * (H x b - R * b + H x (-b))

namespace Restricts

theorem zero (p : 0 ≤ ψ) (d : n.PosDef) : Restricts n ψ 0 0 0 :=
  ⟨fun _ => monotone_const, fun _ => by simpa using antitone_const, by simp, by simp, by simp, ⟨0, by simp⟩, by simp, p, d, 0, by simp⟩

variable (h : Restricts n ψ R H ε)
include h

theorem tails (x b) : 0 ≤ H x b - R * b + H x (-b) := by linarith [h.ge x b, h.nonneg x (-b)]

theorem mono_graph (x z) : Monotone fun a => ψ z * H (shift z x - x) (n (shift z x - x) * a) :=
  ((h.mono _).comp (monotone_mul_left_of_nonneg (h.posDef.nonneg _))).const_mul (h.pos z)

theorem mono_mean (x) : Monotone fun a => ∫ z, ψ z * H (shift z x - x) (n (shift z x - x) * a) :=
  fun _ _ l => integral_mono (h.integrable ..) (h.integrable ..) fun z => h.mono_graph x z l

theorem add (k : Restricts n ψ R' H' ε') : Restricts n ψ (R + R') (H + H') (ε + ε') where
  mono x := (h.mono x).add (k.mono x)
  anti x _ _ l := by dsimp; linarith [h.anti x l, k.anti x l]
  nonneg x a := add_nonneg (h.nonneg x a) (k.nonneg x a)
  ge x a := by dsimp; linarith [h.ge x a, k.ge x a]
  scale := by simp [h.scale, k.scale, mul_add]
  bdd := let ⟨_, a⟩ := h.bdd; let ⟨_, b⟩ := k.bdd; ⟨_, fun x e => add_le_add (a x e) (b x e)⟩
  integrable x a := by simpa only [Pi.add_apply, mul_add] using (h.integrable x a).fun_add (k.integrable x a)
  pos := h.pos
  posDef := h.posDef
  le := let ⟨K, p⟩ := h.le; let ⟨K', q⟩ := k.le; ⟨max K K', fun x e b l => by
    simp only [Pi.add_apply, mul_add (ψ _), integral_add (h.integrable ..) (k.integrable ..)]
    rw [intervalIntegral.integral_add (h.mono x).intervalIntegrable (k.mono x).intervalIntegrable,
      intervalIntegral.integral_add (h.mono_mean x).intervalIntegrable (k.mono_mean x).intervalIntegrable]
    linarith [p x e b l, q x e b l, mul_le_mul_of_nonneg_right (le_max_left K K') (h.tails x b), mul_le_mul_of_nonneg_right (le_max_right K K') (k.tails x b)]⟩

theorem smul {w : ℝ} (p : 0 ≤ w) : Restricts n ψ (w * R) (w • H) (w • ε) where
  mono x := (h.mono x).const_mul p
  anti x _ _ l := by dsimp; linarith [mul_le_mul_of_nonneg_left (h.anti x l) p]
  nonneg x a := mul_nonneg p (h.nonneg x a)
  ge x a := (mul_assoc ..).trans_le (mul_le_mul_of_nonneg_left (h.ge x a) p)
  scale := by simp [h.scale, mul_left_comm]
  bdd := let ⟨_, a⟩ := h.bdd; ⟨_, fun x e => mul_le_mul_of_nonneg_left (a x e) p⟩
  integrable x a := by simpa [mul_left_comm] using (h.integrable x a).const_mul w
  pos := h.pos
  posDef := h.posDef
  le := let ⟨K, q⟩ := h.le; ⟨K, fun x e b l => by
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm (ψ _), integral_const_mul, intervalIntegral.integral_const_mul]
    linarith [mul_le_mul_of_nonneg_left (q x e b l) p]⟩

omit h in
theorem sum {α : Type*} {s : Finset α} {R : α → ℝ} {H ε : α → _} (p : 0 ≤ ψ) (d : n.PosDef) (h : ∀ i ∈ s, Restricts n ψ (R i) (H i) (ε i)) :
    Restricts n ψ (∑ i ∈ s, R i) (∑ i ∈ s, H i) (∑ i ∈ s, ε i) := by
  induction s using Finset.cons_induction with
  | empty => exact zero p d
  | cons i s _ ih => simp only [Finset.sum_cons]; exact (h i (by simp)).add (ih fun j m => h j (by simp [m]))

theorem grows (x) {b b' : ℝ} (l : b ≤ b') :
    (∫ a in -b..b, H x a) - R * b ^ 2 / 2 + (b' - b) * (H x b' - R * b' + H x (-b')) ≤ (∫ a in -b'..b', H x a) - R * b' ^ 2 / 2 := by
  have i {u v} : IntervalIntegrable (H x) volume u v := (h.mono x).intervalIntegrable
  have p := intervalIntegral.integral_mono_on (neg_le_neg l) intervalIntegrable_const i fun _ m => h.mono x m.1
  have q := intervalIntegral.integral_mono_on (μ := volume) l intervalIntegrable_const (h.anti x).intervalIntegrable fun _ m => h.anti x m.2
  rw [intervalIntegral.integral_sub i ((continuous_const_mul R).intervalIntegrable ..), intervalIntegral.integral_const_mul R fun x => x] at q
  simp only [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul, integral_id] at p q
  rw [← intervalIntegral.integral_add_adjacent_intervals (a := -b') (b := -b) i i, ← intervalIntegral.integral_add_adjacent_intervals (b := b) (c := b') i i]
  linarith

theorem integral_le {e : ℝ} (fin : ∀ x, Integrable fun z => ψ z * n (shift z x - x))
    (near : ∀ x, n x = 1 → spread n ψ x ≤ 1 / 4) (small : ∀ x, n x = 1 → ε x ≤ e) {x} (unit : n x = 1) (b : ℝ) :
    ∫ a in -b..b, H x a ≤ R * b ^ 2 / 2 + 2 * e := by
  obtain ⟨K, key⟩ := h.le
  have tails := h.tails
  wlog l : 0 ≤ b ∧ 4 * K ≤ b generalizing b
  · have l := le_max_left b (max 0 (4 * K))
    linarith [this (max b (max 0 (4 * K))) (by simp), h.grows x l, mul_nonneg (sub_nonneg.2 l) (tails x (max b (max 0 (4 * K))))]
  obtain ⟨B, bdd⟩ := h.bdd
  obtain ⟨U, lub⟩ := Real.exists_isLUB (s := (fun x => ∫ a in -b..b, H x a) '' {x | n x = 1}) ⟨_, x, unit, rfl⟩ ⟨_, forall_mem_image.2 fun x m =>
    intervalIntegral.integral_mono_on (g := fun _ => B + R * b) (neg_le_self l.1) (h.mono x).intervalIntegrable intervalIntegrable_const
      fun a k => by linarith [h.mono x k.2, h.anti x l.1, bdd x m]⟩
  have all (v) : ∫ a in -b..b, H v (n v * a) ≤ n v * U := by
    obtain rfl | o := eq_or_ne v 0
    · have : H 0 0 = 0 := by have := h.scale (Z.real (.log 2)) 0 0; simp [Flow.exp, Real.exp_log] at this; linarith
      simp [this]
    obtain ⟨z, e⟩ : ∃ z, Z.exp z = n v := ⟨Z.real (.log (n v)), by simp [Flow.exp, Real.exp_log (h.posDef v o)]⟩
    obtain ⟨v, rfl⟩ : ∃ u, shift z u = v := ⟨shift z⁻¹ v, by simp [shift_shift]⟩
    simp only [← e, h.scale, intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (lub.1 ⟨v, by simpa [(Z.exp_pos z).ne'] using e, rfl⟩) (Z.exp_pos z).le
  have low (x) := h.grows x l.1
  simp only [neg_zero, intervalIntegral.integral_same] at low
  have le : ∫ a in -b..b, H x a ≤ U := lub.1 ⟨x, unit, rfl⟩
  have pos : 0 ≤ U - R * b ^ 2 / 2 := by linarith [low x, mul_nonneg l.1 (tails x b)]
  suffices U ≤ (U + R * b ^ 2 / 2) / 2 + e by linarith
  refine lub.2 (forall_mem_image.2 fun x m => ?_)
  have := integral_swap_le (g := fun z => ψ z * n (shift z x - x) * U) (neg_le_self l.1) (h.mono_graph x) (h.integrable x) ((fin x).mul_const U) fun z => by
    rw [intervalIntegral.integral_const_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (all _) (h.pos z)
  rw [integral_mul_const, ← spread] at this
  have le : ∫ a in -b..b, H x a ≤ U := lub.1 ⟨x, m, rfl⟩
  linarith [key x m b l.1, small x m, low x, mul_le_mul_of_nonneg_right l.2 (tails x b), mul_le_mul_of_nonneg_right (near x m) pos]

omit h in
theorem weaken (h : Restricts n ψ R H ε) (l : ∀ x, n x = 1 → ε x ≤ ε' x) : Restricts n ψ R H ε' :=
  { h with le := h.le.imp fun _ k x e b p => by grw [k x e b p, l x e] }

theorem integral_le' {e : ℝ} (fin : ∀ x, Integrable fun z => ψ z * n (shift z x - x)) (near : ∀ x, n x = 1 → spread n ψ x ≤ 1 / 4)
    (small : ∀ x, n x = 1 → ε x ≤ e) (x) {b : ℝ} (l : 0 ≤ b) : ∫ a in -b..b, H x a ≤ R * b ^ 2 / 2 + 2 * e * n x ^ 2 := by
  obtain rfl | o := eq_or_ne x 0
  · have : H 0 0 = 0 := by have := h.scale (Z.real (.log 2)) 0 0; simp [Flow.exp, Real.exp_log] at this; linarith
    have i {u v} : IntervalIntegrable (H 0) volume u v := (h.mono 0).intervalIntegrable
    grw [← intervalIntegral.integral_add_adjacent_intervals (b := 0) i i,
      intervalIntegral.integral_mono_on (neg_nonpos.2 l) i intervalIntegrable_const fun _ m => h.mono 0 m.2,
      intervalIntegral.integral_mono_on l i ((continuous_const_mul R).intervalIntegrable ..) fun _ m => by linarith [h.anti 0 m.1], intervalIntegral.integral_const_mul R fun x => x]
    simp [this, mul_div_assoc]
  obtain ⟨z, k⟩ : ∃ z, Z.exp z = n x := ⟨Z.real (.log (n x)), by simp [Flow.exp, Real.exp_log (h.posDef x o)]⟩
  obtain ⟨v, rfl⟩ : ∃ u, shift z u = x := ⟨shift z⁻¹ x, by simp [shift_shift]⟩
  have p := Z.exp_pos z
  obtain ⟨b, rfl⟩ := mul_left_surjective₀ p.ne' b
  rw [← k, ← mul_neg, ← intervalIntegral.mul_integral_comp_mul_left]
  simp only [h.scale, intervalIntegral.integral_const_mul]
  grw [h.integral_le fin near small (by simpa [p.ne'] using k)]; linarith

end Restricts
end GaussianFoundations.Points.Construction.Cut
