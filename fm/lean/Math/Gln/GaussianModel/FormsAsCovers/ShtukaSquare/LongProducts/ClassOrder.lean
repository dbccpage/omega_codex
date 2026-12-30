import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.LongProducts.Refinement

noncomputable section

namespace FormsAsCovers.Blur.Long
open Filter Topology HullFunction

variable {S : Type} [CommMonoid S] {α : Type} [Fintype α] {d e e' : ℕ} {s t Λ ε c θ : ℝ} {X Y : S}

structure HullFunction.Mix (h : HullFunction S) (p : α → ℝ) (K : α → S) (Y : S) : Prop where
  nonneg (j) : 0 ≤ p j
  sum : ∑ j, p j = 1
  le (M) ⦃Λ⦄ : 0 ≤ Λ → ∑ j, p j * h (K j * M) Λ ≤ h (Y * M) Λ

variable {p : α → ℝ} {K : α → S}

theorem HullFunction.Mix.pow {h : HullFunction S} (x : h.Mix p K Y) (t0 : 0 < θ) (t1 : θ ≤ 1) (b : α → ℕ) (m : ℕ) (a : α → ℕ) :
    h.Cov (∑ j, θ ^ a j / θ ^ b j * (1 - p j * (1 - θ)) ^ m) (∏ j, K j ^ b j) (Y ^ m * ∏ j, K j ^ a j) := by
  classical
  induction m generalizing a with
  | zero =>
    simp only [pow_zero, mul_one, one_mul]
    by_cases! o : ∀ j, b j ≤ a j
    · exact (HullLe₂.prod fun j _ => .of_dvd (pow_dvd_pow _ (o j))).cov (by positivity)
    obtain ⟨j, o⟩ := o
    refine .mono (ε := 1) (fun M Λ l => by linarith [h.le ((∏ j, K j ^ b j) * M) l, h.nonneg ((∏ j, K j ^ a j) * M) l]) ?_
    exact ((one_le_div (by positivity)).2 (pow_le_pow_of_le_one t0.le t1 o.le)).trans (Finset.single_le_sum (f := fun j => θ ^ a j / θ ^ b j) (fun _ _ => by positivity) (Finset.mem_univ j))
  | succ m next =>
    intro M Λ l
    have q (i) : ∏ j, K j ^ (a j + if j = i then 1 else 0) = K i * ∏ j, K j ^ a j := by simp only [pow_add, Finset.prod_mul_distrib]; simp [mul_comm]
    have r : ∑ i, p i * ∑ j, θ ^ (a j + if j = i then 1 else 0) / θ ^ b j * (1 - p j * (1 - θ)) ^ m = ∑ j, θ ^ a j / θ ^ b j * (1 - p j * (1 - θ)) ^ (m + 1) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ => ?_)
      have : ∑ i, (p i - if j = i then p i * (1 - θ) else 0) = 1 - p j * (1 - θ) := by simp [x.sum]
      rw [pow_succ, ← mul_assoc]; nth_rw 3 [← this]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
    have := Finset.sum_le_sum (s := .univ) fun i _ => mul_le_mul_of_nonneg_left (next (fun j => a j + if j = i then 1 else 0) M l) (x.nonneg i)
    simp only [q, mul_add, Finset.sum_add_distrib, ← mul_assoc (p _), ← Finset.sum_mul, x.sum, one_mul, r] at this
    refine this.trans (add_le_add ?_ le_rfl)
    simpa only [pow_succ', mul_assoc, mul_left_comm (Y ^ m) (K _)] using x.le (Y ^ m * ((∏ j, K j ^ a j) * M)) l

namespace Ruled
variable {R : Ruled S d}

theorem mix_ray (x : R.h.Mix p K Y) (t0 : 0 < θ) (t1 : θ < 1) (q : 0 ≤ t) : R.fine.HullLe₂ (∏ j, ray (K j) (θ * (t * p j))) (ray Y t) := by
  obtain rfl | q := q.eq_or_lt
  · simpa using .rfl
  classical
  refine .of_cov fun ε e => fine_cov_of (R.late ?_)
  have lim (j) : Tendsto (fun m : ℕ => θ ^ (if p j = 0 then m else 0) / θ ^ ⌈θ * (t * p j) * m⌉₊ * (1 - p j * (1 - θ)) ^ ⌈t * m⌉₊) atTop (𝓝 0) := by
    obtain z | z := (x.nonneg j).eq_or_lt
    · simpa [← z] using tendsto_pow_atTop_nhds_zero_of_lt_one t0.le t1
    have o : p j ≤ 1 := x.sum ▸ Finset.single_le_sum (fun j _ => x.nonneg j) (Finset.mem_univ j)
    have r : 0 < 1 - p j * (1 - θ) := by nlinarith
    have lt : t * Real.log (1 - p j * (1 - θ)) - θ * (t * p j) * Real.log θ < 0 := by
      have := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (inv_pos.2 t0) (by simpa using t1.ne)) t0
      rw [Real.log_inv, mul_sub, mul_inv_cancel₀ t0.ne'] at this
      linear_combination t * Real.log_le_sub_one_of_pos r + t * p j * this
    refine (Real.tendsto_exp_atBot.comp ((((tendsto_ceil q.le).mul_const _).sub ((tendsto_ceil (by positivity)).mul_const _)).neg_mul_atTop lt
      tendsto_natCast_atTop_atTop)).congr' ((eventually_gt_atTop 0).mono fun m _ => ?_)
    simp only [Function.comp, div_mul_eq_mul_div, ← sub_div]
    rw [mul_div_cancel_right₀ _ (by positivity), Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log r, Real.exp_log t0]
    simp [z.ne']
  have x' : R.h.Mix p (fun j => if p j = 0 then 1 else K j) Y :=
    ⟨x.nonneg, x.sum, fun M Λ l => (x.le M l).trans' (Finset.sum_le_sum fun j _ => by split_ifs <;> simp [*])⟩
  filter_upwards [(tendsto_finsetSum .univ fun j _ => lim j).eventually_le_const (u := ε) (by simpa)] with m o
  have := (x'.pow t0 t1.le (fun j => ⌈θ * (t * p j) * m⌉₊) ⌈t * m⌉₊ fun j => if p j = 0 then m else 0).mono o
  refine (this.left (.of_eq ?_)).right (.of_eq ?_)
  · rw [Finset.prod_apply]; exact Finset.prod_congr rfl fun j _ => by split_ifs with z <;> simp [ray, z]
  · rw [Finset.prod_eq_one fun j _ => by split_ifs <;> simp, mul_one, ray]

theorem Tame.of_mix (y : R.Tame Y) (x : R.h.Mix p K Y) {j} (z : p j ≠ 0) : R.Tame (K j) := .of_exists fun ε e => by
  obtain ⟨t, q, a⟩ := y.exists_cov e
  have := (x.nonneg j).lt_of_ne' z
  exact ⟨_, by positivity, a.left ((HullLe₂.of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))).trans (mix_ray x one_half_pos one_half_lt_one q.le))⟩

variable (R) in
abbrev TameFormalSums := {X // R.Tame X} →₀ ℝ

variable {ξ η ξ' η' ρ : R.TameFormalSums}

structure Nef (ξ : R.TameFormalSums) : Prop where
  nonneg : 0 ≤ ξ

open Classical in
variable (R) in
def cls (X : S) : R.TameFormalSums := if x : R.Tame X then .single ⟨X, x⟩ 1 else 0

variable (R) in
abbrev ruling (i) := R.cls (R.F i)

variable (R) in
abbrev rulings := R.cls R.W

theorem Nef.zero : Nef (0 : R.TameFormalSums) := ⟨le_rfl⟩
theorem Nef.cls (X) : Nef (R.cls X) := ⟨by unfold Ruled.cls; split_ifs <;> simp⟩
theorem Nef.add (x : Nef ξ) (y : Nef η) : Nef (ξ + η) := ⟨add_nonneg x.1 y.1⟩
theorem Nef.smul (p : 0 ≤ t) (x : Nef ξ) : Nef (t • ξ) := ⟨smul_nonneg p x.1⟩
theorem Nef.sum {β : Type*} {s : Finset β} {ξ : β → R.TameFormalSums} (x : ∀ j, Nef (ξ j)) : Nef (∑ j ∈ s, ξ j) := ⟨Finset.sum_nonneg fun j _ => (x j).1⟩
theorem nef_ruling (R : Ruled S d) (i) : Nef (R.ruling i) := .cls _
theorem nef_rulings (R : Ruled S d) : Nef R.rulings := .cls _
theorem nef_ample (x : Nef ξ) (p : 0 ≤ c) : Nef (ξ + c • R.rulings) := x.add (R.nef_rulings.smul p)

def line (ξ : R.TameFormalSums) : ℕ → S := ξ.prod fun X => ray X.1

@[simp] theorem line_zero : line (0 : R.TameFormalSums) = 1 := rfl
theorem line_cls (x : R.Tame X) (t : ℝ) : line (t • R.cls X) = ray X t := by simp [line, cls, x]
theorem line_one (x : R.Tame X) : line (R.cls X) = ray X 1 := by simpa using line_cls x 1
theorem line_eq {s} (o : ξ.support ⊆ s) : line ξ = ∏ X ∈ s, ray X.1 (ξ X) := Finsupp.prod_of_support_subset _ o _ (by simp)

theorem line_add_le (ξ η : R.TameFormalSums) : R.fine.HullLe₂ (line (ξ + η)) (line ξ * line η) := by
  classical
  rw [line_eq Finsupp.support_add, line_eq (ξ := ξ) (Finset.subset_union_left (s₂ := η.support)), line_eq (ξ := η) (Finset.subset_union_right (s₁ := ξ.support)), ← Finset.prod_mul_distrib]
  exact .prod fun _ _ => .of_dvd (ray_add_dvd ..)

theorem le_line_add (x : Nef ξ) (y : Nef η) : R.fine.HullLe₂ (line ξ * line η) (line (ξ + η)) := by
  classical
  rw [line_eq Finsupp.support_add, line_eq (ξ := ξ) (Finset.subset_union_left (s₂ := η.support)), line_eq (ξ := η) (Finset.subset_union_right (s₁ := ξ.support)), ← Finset.prod_mul_distrib]
  exact .prod fun X _ => X.2.ray_add (x.1 X) (y.1 X)

theorem small_line (ξ : R.TameFormalSums) {β : Type*} {l : Filter β} {f : β → ℝ} (t : Tendsto f l (𝓝 0)) : R.Small l fun a => line (f a • ξ) := by
  simp only [line_eq Finsupp.support_smul]
  exact .prod fun X _ => X.2.small (by simpa using t.mul_const (ξ X))

def Below (e : ℕ) (ξ η : R.TameFormalSums) : Prop := ∃ α β : R.TameFormalSums, Nef α ∧ Nef β ∧ η - ξ = β - α ∧ ∀ t ≥ (0 : ℝ), (R.long e).HullLe₂ (line (t • α)) (line (t • β))

namespace Below

theorem of_line (x : Nef ξ) (y : Nef η) (a : ∀ t ≥ (0 : ℝ), (R.long e).HullLe₂ (line (t • ξ)) (line (t • η))) : Below e ξ η := ⟨ξ, η, x, y, rfl, a⟩
theorem of_le (o : ξ ≤ η) : Below e ξ η := ⟨0, η - ξ, .zero, ⟨sub_nonneg.2 o⟩, by simp, fun _ _ => .of_dvd (by simp)⟩
protected theorem rfl : Below e ξ ξ := of_le le_rfl
theorem mono (b : Below e' ξ η) (o : e ≤ e') : Below e ξ η := let ⟨α, β, x, y, q, a⟩ := b; ⟨α, β, x, y, q, fun t p => (a t p).lower o⟩
theorem congr (b : Below e ξ η) (q : η - ξ = η' - ξ') : Below e ξ' η' := by rwa [Below, ← q]

theorem add (b : Below e ξ η) (b' : Below e ξ' η') : Below e (ξ + ξ') (η + η') := by
  obtain ⟨α, β, x, y, q, a⟩ := b
  obtain ⟨α', β', x', y', q', a'⟩ := b'
  refine ⟨_, _, x.add x', y.add y', by linear_combination (norm := module) q + q', fun t p => ?_⟩
  rw [smul_add, smul_add]
  exact ((line_add_le _ _).level.trans ((a t p).mul (a' t p))).trans (le_line_add (y.smul p) (y'.smul p)).level

theorem trans (b : Below e ξ η) (b' : Below e η ρ) : Below e ξ ρ := (b.add b').congr (by module)

theorem smul (b : Below e ξ η) (p : 0 ≤ c) : Below e (c • ξ) (c • η) :=
  let ⟨_, _, x, y, q, a⟩ := b; ⟨_, _, x.smul p, y.smul p, by simp only [← smul_sub, q], fun t r => by simpa only [mul_smul] using a _ (mul_nonneg r p)⟩

theorem le (b : Below e ξ η) (x : Nef ξ) (y : Nef η) : (R.long e).HullLe₂ (line ξ) (line η) := by
  have {ξ η : R.TameFormalSums} (x : Nef ξ) (y : Nef η) {α β} (a : Nef α) (b : Nef β) (q : η - ξ = β - α) (o : (R.long e).HullLe₂ (line α) (line β)) (j : ℕ) :
      ∀ ρ, Nef ρ → (R.long e).HullLe₂ (line (α + (ρ + (j : ℝ) • ξ))) (line (α + (ρ + (j : ℝ) • η))) := by
    induction j with intro ρ r
    | zero => simpa using .rfl
    | succ j next =>
      have n := (r.add x).add (y.smul j.cast_nonneg)
      convert (next _ (r.add x)).trans (((line_add_le _ _).level.trans (o.mul_right _)).trans (le_line_add b n).level) using 2
      · push_cast; module
      · push_cast; linear_combination (norm := module) q
  obtain ⟨α, β, a, b, q, o⟩ := b
  refine (small_line α tendsto_inv_atTop_nhds_zero_nat).le ((eventually_gt_atTop 0).mono fun j p => ?_)
  have r : (0 : ℝ) ≤ (j : ℝ)⁻¹ := by positivity
  have := this (x.smul r) (y.smul r) (a.smul r) (b.smul r) (by simp only [← smul_sub, q]) (o _ r) j 0 .zero
  simp only [zero_add, smul_inv_smul₀ (show (j : ℝ) ≠ 0 by positivity)] at this
  exact ((((HullLe₂.of_dvd (dvd_mul_left ..)).trans (le_line_add (a.smul r) x)).level).trans this).trans (line_add_le _ _).level

theorem of_ray (x : R.Tame X) (y : R.Tame Y) (a : ∀ t ≥ 0, (R.long e).HullLe₂ (ray X t) (ray Y t)) : Below e (R.cls X) (R.cls Y) :=
  of_line (.cls X) (.cls Y) (by simpa only [line_cls, x, y])

theorem of_covers (y : R.Tame Y) (a : R.h.HullLe₂ X Y) : Below e (R.cls X) (R.cls Y) := of_ray (y.of_le a) y fun _ _ => (fine_le_of (.of_forall fun _ => a.pow _)).level

theorem mul_le (x : R.Tame X) (y : R.Tame Y) : Below e (R.cls (X * Y)) (R.cls X + R.cls Y) := of_line (.cls _) ((Nef.cls X).add (.cls Y)) fun t p =>
  .level (by simpa only [line_cls, x, y, x.mul y, ray_mul, smul_add] using le_line_add ((Nef.cls (R := R) X).smul p) ((Nef.cls Y).smul p))

theorem le_mul (x : R.Tame X) (y : R.Tame Y) : Below e (R.cls X + R.cls Y) (R.cls (X * Y)) := of_line ((Nef.cls X).add (.cls Y)) (.cls _) fun t _ =>
  .level (by simpa only [line_cls, x, y, x.mul y, ray_mul, smul_add] using line_add_le (t • R.cls X) (t • R.cls Y))

theorem one : Below e (R.cls 1) 0 := (le_mul (R := R) .one .one).congr (by simp)

theorem pow_le (x : R.Tame X) (j : ℕ) : Below e (R.cls (X ^ j)) ((j : ℝ) • R.cls X) := by
  induction j with
  | zero => simpa using one
  | succ j b => exact (b.add (mul_le (x.pow j) x)).congr (by rw [pow_succ]; push_cast; module)

theorem le_pow (x : R.Tame X) (j : ℕ) : Below e ((j : ℝ) • R.cls X) (R.cls (X ^ j)) := by
  induction j with
  | zero => simpa using of_le (Nef.cls _).1
  | succ j b => exact (b.add (le_mul (x.pow j) x)).congr (by rw [pow_succ]; push_cast; module)

theorem frozen {i} (o : e ≤ i) (l : i < d) : Below e (R.ruling i) 0 := of_line (.cls _) .zero fun t _ => by
  rw [line_cls (.F i)]
  exact (HullLe₂.of_dvd (ray_dvd _ (Nat.le_ceil t))).trans (by simpa [ray_nat, long] using (HullFunction.frozen (R.concave_ray · 1) o l).pow _)

theorem mix (y : R.Tame Y) (x : R.h.Mix p K Y) : Below e (∑ j, p j • R.cls (K j)) (R.cls Y) := by
  refine of_line (.sum fun j => (Nef.cls _).smul (x.nonneg j)) (.cls Y) fun t q => .level ?_
  have n : Nef (∑ j, p j • R.cls (K j)) := .sum fun j => (Nef.cls _).smul (x.nonneg j)
  refine (small_line (t • ∑ j, p j • R.cls (K j)) (l := 𝓝[>] 0) nhdsWithin_le_nhds).fine_le ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with θ ⟨t0, t1⟩
  refine .trans (.of_eq (congrArg _ (by module))) ((line_add_le (θ • t • ∑ j, p j • R.cls (K j)) ((1 - θ) • t • ∑ j, p j • R.cls (K j))).trans (.mul_left ?_ _))
  rw [line_cls y]
  refine .trans ?_ (mix_ray x (sub_pos.2 t1) (sub_lt_self _ t0) q)
  simp only [Finset.smul_sum, smul_smul]
  induction (Finset.univ : Finset α) using Finset.cons_induction with
  | empty => exact .rfl
  | cons j s _ a =>
    rw [Finset.sum_cons, Finset.prod_cons]
    refine (line_add_le _ _).trans (.mul (.of_eq ?_) a)
    by_cases z : p j = 0
    exacts [by simp [z], line_cls (y.of_mix x z) _]

end Below
end Ruled
end FormsAsCovers.Blur.Long
