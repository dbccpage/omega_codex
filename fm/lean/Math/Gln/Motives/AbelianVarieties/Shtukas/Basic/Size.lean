import Gln.Motives.AbelianVarieties.Shtukas.Fibre.Index

noncomputable section
namespace ShtukaTheory.Index
open Filter Topology Real

variable (I : Index)

theorem U_pos (i : I) : 0 < I.U i := one_pos.trans_le (I.one_le i)
theorem U_nonneg (i : I) : 0 ≤ I.U i := (I.U_pos i).le
theorem U_ne_zero (i : I) : I.U i ≠ 0 := (I.U_pos i).ne'
theorem sqrt_pos (i : I) : 0 < √(I.U i) := Real.sqrt_pos.2 (I.U_pos i)
theorem one_le_sqrt (i : I) : 1 ≤ √(I.U i) := Real.one_le_sqrt.2 (I.one_le i)
theorem sq_sqrt (i : I) : √(I.U i) ^ 2 = I.U i := Real.sq_sqrt (I.U_nonneg i)
theorem eventually_ge (C : ℝ) : ∀ᶠ i in I.𝒰, C ≤ I.U i := I.tendsto.eventually_ge_atTop C
theorem tendsto_sqrt : Tendsto (fun i => √(I.U i)) I.𝒰 atTop := tendsto_sqrt_atTop.comp I.tendsto
theorem tendsto_div (C : ℝ) : Tendsto (fun i => C / I.U i) I.𝒰 (𝓝 0) := tendsto_const_nhds.div_atTop I.tendsto
theorem tendsto_exp {a : ℝ} (h : 0 < a) : Tendsto (fun i => exp (a * I.U i)) I.𝒰 atTop :=
  tendsto_exp_atTop.comp (I.tendsto.const_mul_atTop h)
theorem exp_mono {a b : ℝ} (h : a ≤ b) (i : I) : exp (a * I.U i) ≤ exp (b * I.U i) :=
  exp_le_exp.2 (mul_le_mul_of_nonneg_right h (I.U_nonneg i))
theorem exp_strictMono {a b : ℝ} (h : a < b) (i : I) : exp (a * I.U i) < exp (b * I.U i) :=
  exp_lt_exp.2 (mul_lt_mul_of_pos_right h (I.U_pos i))

instance : Nonempty I := nonempty_of_neBot (I.𝒰 : Filter I)

theorem skolem {α : I → Sort*} [∀ i, Nonempty (α i)] {P : ∀ i, α i → Prop} (h : ∀ᶠ i in I.𝒰, ∃ x, P i x) :
    ∃ x : ∀ i, α i, ∀ᶠ i in I.𝒰, P i (x i) :=
  ⟨fun i => Classical.epsilon (P i), h.mono fun _ => Classical.epsilon_spec⟩

theorem uniform {α : I → Sort*} [∀ i, Nonempty (α i)] {P : ∀ i, α i → Prop}
    (h : ∀ x : ∀ i, α i, ∀ᶠ i in I.𝒰, P i (x i)) : ∀ᶠ i in I.𝒰, ∀ x, P i x :=
  (h fun i => Classical.epsilon fun x => ¬ P i x).mono fun i hi x =>
    by_contra fun n => Classical.epsilon_spec (p := fun x => ¬ P i x) ⟨x, n⟩ hi

theorem uniform_on {α : I → Sort*} [∀ i, Nonempty (α i)] {A P : ∀ i, α i → Prop}
    (h : ∀ x : ∀ i, α i, (∀ᶠ i in I.𝒰, A i (x i)) → ∀ᶠ i in I.𝒰, P i (x i)) : ∀ᶠ i in I.𝒰, ∀ x, A i x → P i x :=
  I.uniform fun x => Ultrafilter.eventually_imp.2 (h x)

theorem uniform_mem {α : I → Sort*} {A P : ∀ i, α i → Prop} (ne : ∀ i, ∃ x, A i x)
    (h : ∀ x : ∀ i, α i, (∀ i, A i (x i)) → ∀ᶠ i in I.𝒰, P i (x i)) : ∀ᶠ i in I.𝒰, ∀ x, A i x → P i x :=
  have (i : I) : Nonempty {x // A i x} := nonempty_subtype.2 (ne i)
  (I.uniform (α := fun i => {x // A i x}) (P := fun i x => P i x.1) fun x => h _ fun i => (x i).2).mono
    fun _ hi x hx => hi ⟨x, hx⟩

theorem exists_eq_const {α : Type*} [Finite α] (x : I → α) : ∃ a, ∀ᶠ i in I.𝒰, x i = a :=
  Ultrafilter.eventually_exists_iff.1 (.of_forall fun i => ⟨x i, rfl⟩)

theorem diagonal {P : ℕ → I → Prop} (h : ∀ n, ∀ᶠ i in I.𝒰, P n i) :
    ∃ n : I → ℕ, Tendsto n I.𝒰 atTop ∧ ∀ᶠ i in I.𝒰, ∀ k ≤ n i, P k i := by
  classical
  have all (n : ℕ) : ∀ᶠ i in I.𝒰, ∀ k ≤ n, P k i := (Set.finite_Iic n).eventually_all.2 fun k _ => h k
  refine ⟨fun i => Nat.findGreatest (fun n => ∀ k ≤ n, P k i) ⌊I.U i⌋₊, tendsto_atTop.2 fun n => ?_, ?_⟩
  · filter_upwards [all n, I.eventually_ge n] with i a b
    exact Nat.le_findGreatest (Nat.le_floor b) a
  · exact (all 0).mono fun i a => Nat.findGreatest_spec (P := fun n => ∀ k ≤ n, P k i) (Nat.zero_le _) a

theorem saturated {α : I → Sort*} {P : ℕ → ∀ i, α i → Prop}
    (h : ∀ n, ∃ x : ∀ i, α i, ∀ k ≤ n, ∀ᶠ i in I.𝒰, P k i (x i)) : ∃ x : ∀ i, α i, ∀ k, ∀ᶠ i in I.𝒰, P k i (x i) := by
  choose x hx using h
  obtain ⟨n, t, e⟩ := I.diagonal (P := fun n i => ∀ k ≤ n, P k i (x n i)) fun n => (Set.finite_Iic n).eventually_all.2 (hx n)
  exact ⟨fun i => x (n i) i, fun k => by filter_upwards [t.eventually_ge_atTop k, e] with i a b using b _ le_rfl k a⟩

theorem saturated' {κ : Type*} [Countable κ] {α : I → Sort*} {P : κ → ∀ i, α i → Prop}
    (h : ∀ s : Finset κ, ∃ x : ∀ i, α i, ∀ k ∈ s, ∀ᶠ i in I.𝒰, P k i (x i)) :
    ∃ x : ∀ i, α i, ∀ k, ∀ᶠ i in I.𝒰, P k i (x i) := by
  obtain ⟨f, hf⟩ := exists_injective_nat κ
  obtain ⟨x, hx⟩ := I.saturated (P := fun n i x => ∀ k, f k = n → P k i x) fun n => by
    obtain ⟨x, hx⟩ := h ((Finset.Iic n).preimage f hf.injOn)
    exact ⟨x, fun m hm => ((eventually_all_finset _).2 hx).mono fun i hi k e => hi k (by simpa [e])⟩
  exact ⟨x, fun k => (hx (f k)).mono fun i hi => hi k rfl⟩

theorem diagonal_pos {P : ℝ → I → Prop} (h : ∀ ε > 0, ∀ᶠ i in I.𝒰, P ε i) :
    ∃ ε : I → ℝ, (∀ i, 0 < ε i) ∧ Tendsto ε I.𝒰 (𝓝 0) ∧ ∀ᶠ i in I.𝒰, P (ε i) i := by
  obtain ⟨n, t, e⟩ := I.diagonal fun n : ℕ => h (1 / (n + 1)) (by positivity)
  exact ⟨fun i => 1 / (n i + 1), fun i => by positivity, tendsto_one_div_add_atTop_nhds_zero_nat.comp t,
    e.mono fun i hi => hi _ le_rfl⟩

theorem saturated_pos {α : I → Sort*} {P : ℝ → ∀ i, α i → Prop} (mono : ∀ ε ε' i x, 0 < ε → ε ≤ ε' → P ε i x → P ε' i x)
    (h : ∀ ε > 0, ∃ x : ∀ i, α i, ∀ᶠ i in I.𝒰, P ε i (x i)) : ∃ x : ∀ i, α i, ∀ ε > 0, ∀ᶠ i in I.𝒰, P ε i (x i) := by
  have (i : I) : Nonempty (α i) := ⟨(h 1 one_pos).choose i⟩
  obtain ⟨δ, p, t, e⟩ := I.diagonal_pos (P := fun ε i => ∃ x, P ε i x) fun ε hε =>
    (h ε hε).elim fun x hx => hx.mono fun i hi => ⟨_, hi⟩
  obtain ⟨x, hx⟩ := I.skolem e
  exact ⟨x, fun ε hε => by filter_upwards [hx, t.eventually_le_const hε] with i a b using mono _ _ _ _ (p i) b a⟩

def Bounded (f : I → ℝ) : Prop := ∃ C, ∀ᶠ i in I.𝒰, |f i| ≤ C

variable {I} {f g m m' : I → ℝ} {a b c : ℝ}

theorem lim_eq (h : Tendsto f I.𝒰 (𝓝 a)) : I.lim f = a := h.limUnder_eq
@[simp] theorem lim_const : I.lim (fun _ => a) = a := lim_eq tendsto_const_nhds
theorem lim_congr (h : ∀ᶠ i in I.𝒰, f i = g i) : I.lim f = I.lim g := congrArg Filter.lim (map_congr h)

namespace Bounded
theorem of_tendsto (h : Tendsto f I.𝒰 (𝓝 a)) : I.Bounded f := ⟨|a| + 1, h.abs.eventually_le_const (lt_add_one _)⟩
theorem tendsto (h : I.Bounded f) : Tendsto f I.𝒰 (𝓝 (I.lim f)) := by
  obtain ⟨C, h⟩ := h
  obtain ⟨a, -, ha⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds' (I.𝒰.map f) (h.mono fun i => abs_le.1)
  exact tendsto_nhds_limUnder ⟨a, ha⟩
theorem const (a : ℝ) : I.Bounded fun _ => a := of_tendsto tendsto_const_nhds
theorem add (h : I.Bounded f) (k : I.Bounded g) : I.Bounded fun i => f i + g i := of_tendsto (h.tendsto.add k.tendsto)
theorem sub (h : I.Bounded f) (k : I.Bounded g) : I.Bounded fun i => f i - g i := of_tendsto (h.tendsto.sub k.tendsto)
theorem mul (h : I.Bounded f) (k : I.Bounded g) : I.Bounded fun i => f i * g i := of_tendsto (h.tendsto.mul k.tendsto)
theorem neg (h : I.Bounded f) : I.Bounded fun i => -f i := of_tendsto h.tendsto.neg
theorem of_le (h : I.Bounded g) (le : ∀ᶠ i in I.𝒰, |f i| ≤ g i) : I.Bounded f :=
  h.imp fun _ h => by filter_upwards [h, le] with i a b using b.trans ((le_abs_self _).trans a)
theorem lim_add (h : I.Bounded f) (k : I.Bounded g) : I.lim (fun i => f i + g i) = I.lim f + I.lim g :=
  lim_eq (h.tendsto.add k.tendsto)
theorem lim_sub (h : I.Bounded f) (k : I.Bounded g) : I.lim (fun i => f i - g i) = I.lim f - I.lim g :=
  lim_eq (h.tendsto.sub k.tendsto)
theorem lim_mul (h : I.Bounded f) (k : I.Bounded g) : I.lim (fun i => f i * g i) = I.lim f * I.lim g :=
  lim_eq (h.tendsto.mul k.tendsto)
theorem lim_const_mul (h : I.Bounded f) (c : ℝ) : I.lim (fun i => c * f i) = c * I.lim f := lim_eq (h.tendsto.const_mul c)
theorem lim_le_lim (h : I.Bounded f) (k : I.Bounded g) (le : ∀ᶠ i in I.𝒰, f i ≤ g i) : I.lim f ≤ I.lim g :=
  le_of_tendsto_of_tendsto h.tendsto k.tendsto le
end Bounded

theorem le_or_tendsto (f : I → ℝ) : (∃ C, ∀ᶠ i in I.𝒰, f i ≤ C) ∨ Tendsto f I.𝒰 atTop :=
  or_iff_not_imp_left.2 fun h => tendsto_atTop.2 fun C =>
    (Ultrafilter.eventually_not.2 fun k => h ⟨C, k⟩).mono fun _ => le_of_not_ge

namespace SizeLE
theorem mono (h : I.SizeLE m a) (le : a ≤ b) : I.SizeLE m b := fun c hc => h c (le.trans_lt hc)
theorem of_abs_le (h : I.SizeLE m' a) (le : ∀ᶠ i in I.𝒰, |m i| ≤ |m' i|) : I.SizeLE m a := fun b hb => by
  filter_upwards [h b hb, le] with i x y using y.trans x
theorem of_le (h : I.SizeLE m' a) (le : ∀ᶠ i in I.𝒰, |m i| ≤ m' i) : I.SizeLE m a :=
  h.of_abs_le (le.mono fun _ e => e.trans (le_abs_self _))
theorem congr (h : I.SizeLE m a) (e : ∀ᶠ i in I.𝒰, m i = m' i) : I.SizeLE m' a := h.of_abs_le (e.mono fun _ e => by rw [e])
theorem cast (h : I.SizeLE m a) (e : ∀ i, m i = m' i) (le : a ≤ b) : I.SizeLE m' b := (h.congr (.of_forall e)).mono le
theorem of_forall_gt (h : ∀ b > a, I.SizeLE m b) : I.SizeLE m a := fun b hb => h ((a + b) / 2) (by linarith) b (by linarith)
theorem abs (h : I.SizeLE m a) : I.SizeLE (fun i => |m i|) a := h.of_abs_le (by simp)
theorem neg (h : I.SizeLE m a) : I.SizeLE (fun i => -m i) a := h.of_abs_le (by simp)
theorem zero (a : ℝ) : I.SizeLE (fun _ => 0) a := fun _ _ => .of_forall fun _ => by simp [exp_nonneg]
theorem exp (a : ℝ) : I.SizeLE (fun i => Real.exp (a * I.U i)) a := fun _ h => .of_forall fun i => by
  simpa using I.exp_mono h.le i
theorem eventually_lt (h : I.SizeLE m a) (lt : a < b) : ∀ᶠ i in I.𝒰, |m i| < Real.exp (b * I.U i) :=
  (h ((a + b) / 2) (by linarith)).mono fun i e => e.trans_lt (I.exp_strictMono (by linarith) i)
theorem mul (h : I.SizeLE m a) (k : I.SizeLE m' b) : I.SizeLE (fun i => m i * m' i) (a + b) := fun c hc => by
  filter_upwards [h (a + (c - a - b) / 2) (by linarith), k (b + (c - a - b) / 2) (by linarith)] with i x y
  rw [abs_mul]
  refine (mul_le_mul x y (abs_nonneg _) (exp_nonneg _)).trans_eq ?_
  rw [← exp_add]; congr 1; ring
theorem const (C : ℝ) : I.SizeLE (fun _ => C) 0 := fun _ h => (I.tendsto_exp h).eventually_ge_atTop _
theorem const_mul (h : I.SizeLE m a) (C : ℝ) : I.SizeLE (fun i => C * m i) a := by simpa using (const C).mul h
theorem add (h : I.SizeLE m a) (k : I.SizeLE m' a) : I.SizeLE (fun i => m i + m' i) a := of_forall_gt fun b hb =>
  ((exp b).const_mul 2).of_le <| by filter_upwards [h b hb, k b hb] with i x y using (abs_add_le _ _).trans (by linarith)
theorem sub (h : I.SizeLE m a) (k : I.SizeLE m' a) : I.SizeLE (fun i => m i - m' i) a := by
  simpa [sub_eq_add_neg] using h.add k.neg
theorem max (h : I.SizeLE m a) (k : I.SizeLE m' a) : I.SizeLE (fun i => Max.max (m i) (m' i)) a := fun b hb => by
  filter_upwards [h b hb, k b hb] with i x y using abs_max_le_max_abs_abs.trans (max_le x y)
theorem pow (h : I.SizeLE m a) (k : ℕ) : I.SizeLE (fun i => m i ^ k) (k * a) := by
  induction k with
  | zero => simpa using const 1
  | succ k ih => exact (ih.mul h).cast (fun i => (pow_succ _ _).symm) (by push_cast; linarith)
theorem sum {κ : Type*} {s : Finset κ} {m : κ → I → ℝ} (h : ∀ k ∈ s, I.SizeLE (m k) a) :
    I.SizeLE (fun i => ∑ k ∈ s, m k i) a := by
  induction s using Finset.cons_induction with
  | empty => simpa using zero a
  | cons k s hk ih => simpa only [Finset.sum_cons] using (h k (by simp)).add (ih fun j hj => h j (by simp [hj]))
theorem prod {κ : Type*} {s : Finset κ} {m : κ → I → ℝ} {a : κ → ℝ} (h : ∀ k ∈ s, I.SizeLE (m k) (a k)) :
    I.SizeLE (fun i => ∏ k ∈ s, m k i) (∑ k ∈ s, a k) := by
  induction s using Finset.cons_induction with
  | empty => simpa using const 1
  | cons k s hk ih =>
    simpa only [Finset.sum_cons, Finset.prod_cons] using (h k (by simp)).mul (ih fun j hj => h j (by simp [hj]))
theorem tendsto_zero (h : I.SizeLE m a) (lt : a < 0) : Tendsto m I.𝒰 (𝓝 0) :=
  squeeze_zero_norm' (h (a / 2) (by linarith)) (tendsto_exp_atBot.comp (I.tendsto.const_mul_atTop_of_neg (by linarith)))
theorem int_eq_zero {m : I → ℤ} (h : I.SizeLE (fun i => m i) a) (lt : a < 0) : ∀ᶠ i in I.𝒰, m i = 0 :=
  (h.eventually_lt lt).mono fun i e => Int.abs_lt_one_iff.1 (by rw [zero_mul, exp_zero] at e; exact_mod_cast e)
theorem moderate (h : I.SizeLE m a) : I.Moderate m := ⟨a, h⟩
theorem mul_negligible (h : I.SizeLE m a) (k : I.Negligible m') : I.SizeLE (fun i => m i * m' i) a := by simpa using h.mul k
theorem negligible_mul (h : I.SizeLE m a) (k : I.Negligible m') : I.SizeLE (fun i => m' i * m i) a := by
  simpa using SizeLE.mul k h
end SizeLE

theorem Negligible.mul (h : I.Negligible m) (k : I.Negligible m') : I.Negligible fun i => m i * m' i := SizeLE.mul_negligible h k
theorem Negligible.pow (h : I.Negligible m) (k : ℕ) : I.Negligible fun i => m i ^ k := by simpa using SizeLE.pow h k
theorem Bounded.negligible (h : I.Bounded m) : I.Negligible m := h.elim fun C h => (SizeLE.const C).of_le h

theorem not_sizeLE : ¬ I.SizeLE m a ↔ ∃ b > a, ∀ᶠ i in I.𝒰, exp (b * I.U i) < |m i| := by
  simp [SizeLE]

namespace HasSize
theorem eventually_lt (h : I.HasSize m a) (lt : a < b) : ∀ᶠ i in I.𝒰, m i < exp (b * I.U i) := by
  filter_upwards [h.pos, h.tendsto.eventually_lt_const lt] with i p e
  rwa [div_lt_iff₀ (I.U_pos i), log_lt_iff_lt_exp p] at e
theorem eventually_gt (h : I.HasSize m a) (lt : b < a) : ∀ᶠ i in I.𝒰, exp (b * I.U i) < m i := by
  filter_upwards [h.pos, h.tendsto.eventually_const_lt lt] with i p e
  rwa [lt_div_iff₀ (I.U_pos i), lt_log_iff_exp_lt p] at e
theorem sizeLE (h : I.HasSize m a) : I.SizeLE m a := fun b hb => by
  filter_upwards [h.pos, h.eventually_lt hb] with i p e using (abs_of_pos p).trans_le e.le
theorem moderate (h : I.HasSize m a) : I.Moderate m := ⟨a, h.sizeLE⟩
theorem unique (h : I.HasSize m a) (k : I.HasSize m b) : a = b := tendsto_nhds_unique h.tendsto k.tendsto
theorem congr (h : I.HasSize m a) (e : ∀ᶠ i in I.𝒰, m i = m' i) : I.HasSize m' a :=
  ⟨by filter_upwards [h.pos, e] with i p e using e ▸ p, h.tendsto.congr' (e.mono fun i e => by simp [e])⟩
theorem cast (h : I.HasSize m a) (e : ∀ i, m i = m' i) (e' : a = b) : I.HasSize m' b := e' ▸ h.congr (.of_forall e)
theorem of_log (h : Tendsto (fun i => f i / I.U i) I.𝒰 (𝓝 a)) : I.HasSize (fun i => exp (f i)) a :=
  ⟨.of_forall fun _ => exp_pos _, by simpa⟩
theorem exp (a : ℝ) : I.HasSize (fun i => Real.exp (a * I.U i)) a := of_log (by simp [I.U_ne_zero])
theorem const (h : 0 < c) : I.HasSize (fun _ => c) 0 := ⟨.of_forall fun _ => h, I.tendsto_div _⟩
theorem one : I.HasSize (fun _ => 1) 0 := const one_pos
theorem mul (h : I.HasSize m a) (k : I.HasSize m' b) : I.HasSize (fun i => m i * m' i) (a + b) :=
  ⟨by filter_upwards [h.pos, k.pos] with i p q using mul_pos p q, (h.tendsto.add k.tendsto).congr' <| by
    filter_upwards [h.pos, k.pos] with i p q using by rw [log_mul p.ne' q.ne', add_div]⟩
theorem inv (h : I.HasSize m a) : I.HasSize (fun i => (m i)⁻¹) (-a) :=
  ⟨h.pos.mono fun _ => inv_pos.2, by simpa [neg_div] using h.tendsto.neg⟩
theorem div (h : I.HasSize m a) (k : I.HasSize m' b) : I.HasSize (fun i => m i / m' i) (a - b) :=
  (h.mul k.inv).cast (fun _ => (div_eq_mul_inv _ _).symm) (sub_eq_add_neg _ _).symm
theorem rpow (h : I.HasSize m a) (r : ℝ) : I.HasSize (fun i => m i ^ r) (r * a) :=
  ⟨h.pos.mono fun _ p => rpow_pos_of_pos p r, (h.tendsto.const_mul r).congr' <|
    h.pos.mono fun i p => by simp [log_rpow p, mul_div_assoc]⟩
theorem pow (h : I.HasSize m a) (k : ℕ) : I.HasSize (fun i => m i ^ k) (k * a) := by simpa using h.rpow k
theorem sqrt (h : I.HasSize m a) : I.HasSize (fun i => √(m i)) (a / 2) :=
  (h.rpow (1 / 2)).cast (fun _ => (sqrt_eq_rpow _).symm) (by ring)
theorem const_mul (h : I.HasSize m a) (p : 0 < c) : I.HasSize (fun i => c * m i) a := by simpa using (const p).mul h
theorem mul₀ (h : I.HasSize m a) (k : I.HasSize m' 0) : I.HasSize (fun i => m i * m' i) a := by simpa using h.mul k
theorem div₀ (h : I.HasSize m a) (k : I.HasSize m' 0) : I.HasSize (fun i => m i / m' i) a := by simpa using h.div k
theorem inv₀ (h : I.HasSize m 0) : I.HasSize (fun i => (m i)⁻¹) 0 := by simpa using h.inv
theorem pow₀ (h : I.HasSize m 0) (k : ℕ) : I.HasSize (fun i => m i ^ k) 0 := by simpa using h.pow k
theorem of_bounds (hi : I.SizeLE m a) (lo : ∀ b < a, ∀ᶠ i in I.𝒰, Real.exp (b * I.U i) ≤ m i) : I.HasSize m a := by
  have p : ∀ᶠ i in I.𝒰, 0 < m i := (lo _ (sub_one_lt a)).mono fun i e => (exp_pos _).trans_le e
  refine ⟨p, tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩⟩
  · filter_upwards [p, lo ((a + b) / 2) (by linarith)] with i p e
    rw [lt_div_iff₀ (I.U_pos i), lt_log_iff_exp_lt p]
    exact (I.exp_strictMono (by linarith) i).trans_le e
  · filter_upwards [p, hi.eventually_lt hb] with i p e
    rw [div_lt_iff₀ (I.U_pos i), log_lt_iff_lt_exp p]
    exact (le_abs_self _).trans_lt e
theorem squeeze (h : I.HasSize m' a) (le : ∀ᶠ i in I.𝒰, m' i ≤ m i) (hi : I.SizeLE m a) : I.HasSize m a :=
  of_bounds hi fun b hb => by filter_upwards [h.eventually_gt hb, le] with i x y using x.le.trans y
theorem add (h : I.HasSize m a) (k : I.HasSize m' a) : I.HasSize (fun i => m i + m' i) a :=
  h.squeeze (k.pos.mono fun _ p => by linarith) (h.sizeLE.add k.sizeLE)
theorem max (h : I.HasSize m a) (k : I.HasSize m' a) : I.HasSize (fun i => Max.max (m i) (m' i)) a :=
  h.squeeze (.of_forall fun _ => le_max_left _ _) (h.sizeLE.max k.sizeLE)
theorem min (h : I.HasSize m a) (k : I.HasSize m' a) : I.HasSize (fun i => Min.min (m i) (m' i)) a :=
  (Ultrafilter.eventually_or.1 (.of_forall fun i => le_total (m i) (m' i))).elim
    (fun e => h.congr (e.mono fun _ e => (min_eq_left e).symm)) fun e => k.congr (e.mono fun _ e => (min_eq_right e).symm)
theorem tendsto_atTop (h : I.HasSize m a) (p : 0 < a) : Tendsto m I.𝒰 atTop :=
  tendsto_atTop_mono' _ ((h.eventually_gt (half_lt_self p)).mono fun _ e => e.le) (I.tendsto_exp (half_pos p))
theorem gt_of_sizeLE (h : I.HasSize m' b) (k : I.SizeLE m a) (lt : a < b) : ∀ᶠ i in I.𝒰, |m i| < m' i := by
  filter_upwards [k ((a + b) / 2) (by linarith), h.eventually_gt (b := (a + b) / 2) (by linarith)] with i x y
  exact x.trans_lt y
theorem sizeLE_iff (h : I.HasSize m a) : I.SizeLE m b ↔ a ≤ b :=
  ⟨fun k => not_lt.1 fun lt => (h.gt_of_sizeLE k lt).exists.elim fun _ e => e.not_ge (le_abs_self _), h.sizeLE.mono⟩
theorem lt (h : I.HasSize m a) (k : I.HasSize m' b) (lt : a < b) : ∀ᶠ i in I.𝒰, m i < m' i :=
  (k.gt_of_sizeLE h.sizeLE lt).mono fun _ => (le_abs_self _).trans_lt
theorem le (h : I.HasSize m a) (k : I.HasSize m' b) (le : ∀ᶠ i in I.𝒰, m i ≤ m' i) : a ≤ b :=
  not_lt.1 fun lt => ((k.lt h lt).and le).exists.elim fun _ e => e.1.not_ge e.2
end HasSize

theorem Negligible.hasSize (h : I.Negligible m) (le : ∀ᶠ i in I.𝒰, 1 ≤ m i) : I.HasSize m 0 := HasSize.one.squeeze le h

variable (I) in
theorem hasSize_U : I.HasSize I.U 0 :=
  ⟨.of_forall I.U_pos, isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp I.tendsto⟩
variable (I) in
theorem hasSize_sqrt : I.HasSize (fun i => √(I.U i)) 0 := by simpa using I.hasSize_U.sqrt
variable (I) in
theorem hasSize_exp_sqrt : I.HasSize (fun i => exp √(I.U i)) 0 :=
  .of_log (by simp only [sqrt_div_self]; exact I.tendsto_sqrt.inv_tendsto_atTop)

namespace Moderate
theorem exists_le (h : I.Moderate m) : ∃ a > 0, ∀ᶠ i in I.𝒰, |m i| ≤ exp (a * I.U i) :=
  h.elim fun a h => ⟨|a| + 1, by positivity, h _ (by linarith [le_abs_self a])⟩
theorem exists_log_le (h : I.Moderate m) : ∃ a > 0, ∀ᶠ i in I.𝒰, log (m i) ≤ a * I.U i := by
  obtain ⟨a, p, h⟩ := h.exists_le
  refine ⟨a, p, h.mono fun i e => ?_⟩
  rcases eq_or_ne (m i) 0 with z | z
  · rw [z, log_zero]; exact (mul_pos p (I.U_pos i)).le
  · rwa [← log_abs, log_le_iff_le_exp (abs_pos.2 z)]
theorem of_le (h : I.Moderate m') (le : ∀ᶠ i in I.𝒰, |m i| ≤ m' i) : I.Moderate m := h.imp fun _ h => h.of_le le
theorem congr (h : I.Moderate m) (e : ∀ᶠ i in I.𝒰, m i = m' i) : I.Moderate m' := h.imp fun _ h => h.congr e
theorem const (C : ℝ) : I.Moderate fun _ => C := ⟨0, .const C⟩
theorem abs (h : I.Moderate m) : I.Moderate fun i => |m i| := h.imp fun _ h => h.abs
theorem neg (h : I.Moderate m) : I.Moderate fun i => -m i := h.imp fun _ h => h.neg
theorem mul : I.Moderate m → I.Moderate m' → I.Moderate fun i => m i * m' i | ⟨_, h⟩, ⟨_, k⟩ => ⟨_, h.mul k⟩
theorem add : I.Moderate m → I.Moderate m' → I.Moderate fun i => m i + m' i
  | ⟨a, h⟩, ⟨b, k⟩ => ⟨_, (h.mono (le_max_left a b)).add (k.mono (le_max_right a b))⟩
theorem sub (h : I.Moderate m) (k : I.Moderate m') : I.Moderate fun i => m i - m' i := by
  simpa [sub_eq_add_neg] using h.add k.neg
theorem pow (h : I.Moderate m) (k : ℕ) : I.Moderate fun i => m i ^ k := h.elim fun _ h => ⟨_, h.pow k⟩
theorem prod {κ : Type*} {s : Finset κ} {m : κ → I → ℝ} (h : ∀ k ∈ s, I.Moderate (m k)) :
    I.Moderate fun i => ∏ k ∈ s, m k i := by
  choose! a h using h
  exact ⟨_, .prod h⟩
theorem sum {κ : Type*} {s : Finset κ} {m : κ → I → ℝ} (h : ∀ k ∈ s, I.Moderate (m k)) :
    I.Moderate fun i => ∑ k ∈ s, m k i := by
  choose! a h using h
  obtain ⟨b, hb⟩ := (s.finite_toSet.image a).bddAbove
  exact ⟨b, .sum fun k hk => (h k hk).mono (hb ⟨k, hk, rfl⟩)⟩
theorem exists_hasSize (h : I.Moderate m) (le : ∀ᶠ i in I.𝒰, 1 ≤ m i) : ∃ a ≥ 0, I.HasSize m a := by
  obtain ⟨a, -, h⟩ := h.exists_log_le
  have : I.Bounded fun i => log (m i) / I.U i := ⟨a, by
    filter_upwards [h, le] with i x y
    rwa [abs_of_nonneg (div_nonneg (log_nonneg y) (I.U_nonneg i)), div_le_iff₀ (I.U_pos i)]⟩
  have k : I.HasSize m _ := ⟨le.mono fun _ => one_pos.trans_le, this.tendsto⟩
  exact ⟨_, HasSize.one.le k le, k⟩
theorem exists_hasSize_int {m : I → ℤ} (h : I.Moderate fun i => m i) (ne : ∀ᶠ i in I.𝒰, m i ≠ 0) :
    ∃ a ≥ 0, I.HasSize (fun i => |(m i : ℝ)|) a :=
  h.abs.exists_hasSize (ne.mono fun _ e => by exact_mod_cast Int.one_le_abs e)
end Moderate

namespace Poly
theorem negligible (h : I.Poly m) : I.Negligible m := h.elim fun k h => (I.hasSize_U.pow₀ k).sizeLE.of_le h
theorem of_le (h : I.Poly m') (le : ∀ᶠ i in I.𝒰, |m i| ≤ m' i) : I.Poly m :=
  h.imp fun _ h => by filter_upwards [h, le] with i a b using b.trans ((le_abs_self _).trans a)
theorem const (C : ℝ) : I.Poly fun _ => C := ⟨1, by simpa using I.eventually_ge _⟩
theorem unit : I.Poly I.U := ⟨1, .of_forall fun i => by simp [abs_of_pos (I.U_pos i)]⟩
theorem mul : I.Poly m → I.Poly m' → I.Poly fun i => m i * m' i
  | ⟨a, h⟩, ⟨b, k⟩ => ⟨a + b, by
    filter_upwards [h, k] with i x y
    rw [abs_mul, pow_add]; exact mul_le_mul x y (abs_nonneg _) ((abs_nonneg _).trans x)⟩
theorem pow (h : I.Poly m) (k : ℕ) : I.Poly fun i => m i ^ k := by
  induction k with
  | zero => simpa using const 1
  | succ k ih => simpa only [pow_succ] using ih.mul h
theorem add : I.Poly m → I.Poly m' → I.Poly fun i => m i + m' i
  | ⟨a, h⟩, ⟨b, k⟩ => ((const 2).mul (unit.pow (a + b))).of_le <| by
    filter_upwards [h, k] with i x y
    linarith [abs_add_le (m i) (m' i), pow_le_pow_right₀ (I.one_le i) (Nat.le_add_right a b),
      pow_le_pow_right₀ (I.one_le i) (Nat.le_add_left b a)]
theorem le_exp_sqrt (h : I.Poly m) : ∀ᶠ i in I.𝒰, |m i| ≤ exp √(I.U i) := by
  obtain ⟨k, h⟩ := h
  filter_upwards [h, I.tendsto_sqrt.eventually (isLittleO_pow_exp_atTop (n := 2 * k)).eventuallyLE] with i x y
  rw [pow_mul, I.sq_sqrt, norm_eq_abs, norm_eq_abs, abs_exp] at y
  exact x.trans ((le_abs_self _).trans y)
end Poly

theorem exists_sizeLE {α : I → Sort*} {P : ∀ i, α i → Prop} {w : ∀ i, α i → ℝ}
    (h : ∀ b > a, ∃ x : ∀ i, α i, (∀ᶠ i in I.𝒰, P i (x i)) ∧ I.SizeLE (fun i => w i (x i)) b) :
    ∃ x : ∀ i, α i, (∀ᶠ i in I.𝒰, P i (x i)) ∧ I.SizeLE (fun i => w i (x i)) a := by
  obtain ⟨x, hx⟩ := I.saturated_pos (P := fun ε i x => P i x ∧ |w i x| ≤ exp ((a + ε) * I.U i))
    (fun ε ε' i x _ le k => ⟨k.1, k.2.trans (I.exp_mono (by linarith) i)⟩) fun ε hε =>
      (h (a + ε / 2) (by linarith)).imp fun x k => k.1.and (k.2 _ (by linarith))
  exact ⟨x, (hx 1 one_pos).mono fun _ k => k.1, fun b hb => (hx (b - a) (by linarith)).mono fun _ k => by simpa using k.2⟩

theorem overspill {α : I → Sort*} [∀ i, Nonempty (α i)] {P : ∀ i, α i → Prop} {w : ∀ i, α i → ℝ}
    (h : ∀ x : ∀ i, α i, I.SizeLE (fun i => w i (x i)) a → ∀ᶠ i in I.𝒰, P i (x i)) :
    ∃ b > a, ∀ᶠ i in I.𝒰, ∀ x, |w i x| ≤ exp (b * I.U i) → P i x := by
  by_contra n
  obtain ⟨x, p, q⟩ := exists_sizeLE (a := a) (P := fun i x => ¬ P i x) (w := w) fun b hb => by
    obtain ⟨x, hx⟩ := I.skolem (P := fun i x => |w i x| ≤ exp (b * I.U i) ∧ ¬ P i x) <|
      (Ultrafilter.eventually_not.2 fun k => n ⟨b, hb, k⟩).mono fun i k => by simpa using k
    exact ⟨x, hx.mono fun _ k => k.2, (SizeLE.exp b).of_le (hx.mono fun _ k => k.1)⟩
  exact (p.and (h x q)).exists.elim fun _ k => k.1 k.2

theorem overspill_zero {P : I → ℝ → Prop} (h : ∀ m, I.HasSize m 0 → ∀ᶠ i in I.𝒰, P i (m i)) :
    ∃ ε > 0, ∀ᶠ i in I.𝒰, ∀ m > 0, |log m| ≤ ε * I.U i → P i m := by
  obtain ⟨ε, p, e⟩ := overspill (I := I) (a := 0) (α := fun _ => ℝ) (P := fun i x => P i (exp x)) (w := fun _ x => exp |x|)
    fun x hx => h _ <| .of_log <| by
      have := (Negligible.hasSize hx (.of_forall fun i => one_le_exp (abs_nonneg _))).tendsto
      rw [tendsto_zero_iff_abs_tendsto_zero]
      simpa [Function.comp_def, abs_div, abs_of_pos (I.U_pos _)] using this
  exact ⟨ε, p, e.mono fun i k m hm le => exp_log hm ▸ k (log m) (by simpa)⟩

namespace Modulus
variable {n n' : I → ℕ} {L : ℝ}
theorem of_eventually_le (h : I.Modulus n') (le : ∀ᶠ i in I.𝒰, n i ≤ n' i) : I.Modulus n :=
  h.imp fun _ h => by filter_upwards [h, le] with i a b using (Nat.cast_le.2 b).trans a
theorem mono (h : I.Modulus n') (le : n ≤ n') : I.Modulus n := h.of_eventually_le (.of_forall le)
theorem const (k : ℕ) : I.Modulus fun _ => k := ⟨1, by simpa using I.eventually_ge _⟩
theorem add : I.Modulus n → I.Modulus n' → I.Modulus fun i => n i + n' i
  | ⟨a, h⟩, ⟨b, k⟩ => ⟨a + b, by filter_upwards [h, k] with i x y; push_cast; linarith⟩
theorem max (h : I.Modulus n) (k : I.Modulus n') : I.Modulus fun i => Max.max (n i) (n' i) :=
  (h.add k).mono fun i => by dsimp; omega
theorem const_mul (h : I.Modulus n) (k : ℕ) : I.Modulus fun i => k * n i :=
  h.elim fun C h => ⟨k * C, h.mono fun i e => by push_cast; rw [mul_assoc]; gcongr⟩
theorem poly (h : I.Modulus n) : I.Poly fun i => n i := h.elim fun C h => ((Poly.const C).mul .unit).of_le (by simpa)
theorem moderate_pow (h : I.Modulus n) (L : ℝ) : I.Moderate fun i => L ^ n i := by
  obtain ⟨C, h⟩ := h
  refine (SizeLE.exp (|L| * C)).moderate.of_le (h.mono fun i e => ?_)
  calc |L ^ n i| ≤ exp |L| ^ n i := by rw [abs_pow]; gcongr; linarith [add_one_le_exp |L|]
    _ ≤ _ := by rw [← exp_nat_mul, mul_assoc, mul_comm]; gcongr
theorem exists_hasSize (h : I.Modulus n) (hL : 1 ≤ L) : ∃ a ≥ 0, I.HasSize (fun i => L ^ n i) a :=
  (h.moderate_pow L).exists_hasSize (.of_forall fun _ => one_le_pow₀ hL)
theorem of_moderate (hL : 1 < L) (h : I.Moderate fun i => L ^ n i) : I.Modulus n := by
  obtain ⟨a, -, h⟩ := h.exists_log_le
  exact ⟨a / log L, h.mono fun i e => by rwa [div_mul_eq_mul_div, le_div_iff₀ (log_pos hL), ← log_pow]⟩
end Modulus

variable (I) in
def digits (L a : ℝ) (i : I) : ℕ := ⌊a * I.U i / log L⌋₊

theorem digits_mono {L : ℝ} (hL : 1 < L) (h : a ≤ b) : I.digits L a ≤ I.digits L b := fun i =>
  Nat.floor_mono (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (I.U_nonneg i)) (log_pos hL).le)
theorem digits_nonpos {L : ℝ} (hL : 1 < L) (h : a ≤ 0) (i : I) : I.digits L a i = 0 := by
  simpa [digits] using digits_mono (I := I) hL h i
theorem pow_digits_le {L : ℝ} (hL : 1 < L) (h : 0 ≤ a) (i : I) : L ^ I.digits L a i ≤ exp (a * I.U i) := by
  have := I.U_pos i; have := log_pos hL
  rw [← log_le_iff_le_exp (by positivity), log_pow, ← le_div_iff₀ this]
  exact Nat.floor_le (by positivity)
theorem lt_pow_digits_succ {L : ℝ} (hL : 1 < L) (a : ℝ) (i : I) : exp (a * I.U i) < L ^ (I.digits L a i + 1) := by
  rw [← lt_log_iff_exp_lt (by positivity), log_pow, ← div_lt_iff₀ (log_pos hL)]
  exact_mod_cast Nat.lt_floor_add_one _
theorem hasSize_digits {L : ℝ} (hL : 1 < L) (h : 0 ≤ a) : I.HasSize (fun i => L ^ I.digits L a i) a :=
  have p := one_pos.trans hL
  ((HasSize.exp a).div₀ (.const p)).squeeze
    (.of_forall fun i => by rw [div_le_iff₀ p, ← pow_succ]; exact (lt_pow_digits_succ hL a i).le)
    ((SizeLE.exp a).of_le (.of_forall fun i => (abs_of_pos (by positivity)).trans_le (pow_digits_le hL h i)))
theorem modulus_digits {L : ℝ} (hL : 1 < L) (a : ℝ) : I.Modulus (I.digits L a) :=
  (Modulus.of_moderate hL (hasSize_digits hL (abs_nonneg a)).moderate).mono (digits_mono hL (le_abs_self a))

theorem exists_gt_moduli {P : I → ℕ → Prop} (h : ∀ n, I.Modulus n → ∀ᶠ i in I.𝒰, P i (n i)) :
    ∃ N : I → ℕ, (∀ n, I.Modulus n → ∀ᶠ i in I.𝒰, n i ≤ N i) ∧ ∀ᶠ i in I.𝒰, P i (N i) := by
  obtain ⟨k, t, e⟩ := I.diagonal fun k : ℕ => h (fun i => ⌊k * I.U i⌋₊)
    ⟨k, .of_forall fun i => Nat.floor_le (mul_nonneg k.cast_nonneg (I.U_nonneg i))⟩
  refine ⟨fun i => ⌊k i * I.U i⌋₊, fun n ⟨C, hn⟩ => ?_, e.mono fun i e => e _ le_rfl⟩
  filter_upwards [hn, t.eventually_ge_atTop ⌈C⌉₊] with i x y
  exact Nat.le_floor (x.trans (mul_le_mul_of_nonneg_right (Nat.ceil_le.1 y) (I.U_nonneg i)))

namespace Sample
variable {Ω Ω' : I → Type}
theorem of_card_le (h : I.Sample Ω') (le : ∀ i, Nat.card (Ω i) ≤ Nat.card (Ω' i)) : I.Sample Ω :=
  Moderate.of_le h (.of_forall fun i => by simpa using le i)
theorem of_equiv (h : I.Sample Ω) (e : ∀ i, Ω i ≃ Ω' i) : I.Sample Ω' := h.of_card_le fun i => (Nat.card_congr (e i)).ge
theorem of_injective [∀ i, Finite (Ω' i)] (h : I.Sample Ω') (f : ∀ i, Ω i → Ω' i) (hf : ∀ i, (f i).Injective) : I.Sample Ω :=
  h.of_card_le fun i => Nat.card_le_card_of_injective _ (hf i)
theorem of_surjective [∀ i, Finite (Ω i)] (h : I.Sample Ω) (f : ∀ i, Ω i → Ω' i) (hf : ∀ i, (f i).Surjective) : I.Sample Ω' :=
  h.of_card_le fun i => Nat.card_le_card_of_surjective _ (hf i)
theorem const (α : Type) : I.Sample fun _ => α := Moderate.const _
theorem prod (h : I.Sample Ω) (k : I.Sample Ω') : I.Sample fun i => Ω i × Ω' i := by
  simpa [Sample] using Moderate.mul h k
theorem pi {κ : Type} [Fintype κ] {Ω : κ → I → Type} (h : ∀ k, I.Sample (Ω k)) : I.Sample fun i => ∀ k, Ω k i := by
  simpa [Sample, Nat.card_pi] using Moderate.prod (s := .univ) fun k _ => h k
theorem exists_hasSize [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] (h : I.Sample Ω) :
    ∃ a ≥ 0, I.HasSize (fun i => Nat.card (Ω i)) a :=
  Moderate.exists_hasSize h (.of_forall fun _ => by exact_mod_cast Nat.card_pos)
end Sample

variable (I) in
def sz (m : I → ℝ) : ℝ := I.lim fun i => log (m i) / I.U i

theorem HasSize.sz_eq (h : I.HasSize m a) : I.sz m = a := lim_eq h.tendsto
theorem Moderate.hasSize (h : I.Moderate m) (le : ∀ᶠ i in I.𝒰, 1 ≤ m i) : I.HasSize m (I.sz m) :=
  (h.exists_hasSize le).elim fun _ k => k.2.sz_eq ▸ k.2

end ShtukaTheory.Index
