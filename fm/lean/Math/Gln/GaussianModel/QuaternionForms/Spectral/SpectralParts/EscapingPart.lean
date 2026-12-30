import Gln.GaussianModel.QuaternionForms.ValuedField.Main
import Gln.GaussianModel.QuaternionForms.Rings.Main

noncomputable section
namespace QuaternionForms.Parts
open GaussianFoundations.Laurent Set Function Filter Topology

variable {E K : Type} [VField E] [OpField K] {ε s r r' : ℝ}

theorem exists_closure {α : Type*} [MetricSpace α] [CompleteSpace α] {A : ℕ → Set α} (a : Antitone A)
    (h : ∀ ε > 0, ∃ k, ∀ x ∈ A k, ∀ l, ∃ y ∈ A l, dist x y ≤ ε) (p : 0 < ε) :
    ∃ k, ∀ x ∈ A k, ∃ y, (∀ l, y ∈ closure (A l)) ∧ dist x y ≤ ε := by
  choose! k F m d using fun n : ℕ => h (ε / 2 / 2 ^ n) (by positivity)
  refine ⟨k 0, fun x o => ?_⟩
  let u (n : ℕ) : α := n.rec x fun n y => F n y (max (k (n + 1)) (n + 1))
  have i (n) : u n ∈ A (max (k n) n) := by
    induction n with
    | zero => simpa [u] using o
    | succ n i => exact m n _ (a (le_max_left ..) i) _
  have j (n) : dist (u n) (u (n + 1)) ≤ ε / 2 / 2 ^ n := d n _ (a (le_max_left ..) (i n)) _
  obtain ⟨y, t⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two j)
  exact ⟨y, fun l => mem_closure_of_tendsto t ((eventually_ge_atTop l).mono fun n g => a (le_max_of_le_right g) (i n)),
    dist_le_of_le_geometric_two_of_tendsto₀ j t⟩

theorem exists_img {I : RIdeal K} (c : IsClosed (I : Set K)) : ∃ e, img e = I := by
  have step {e y} (m : e ∈ I) (i : e * e = e) (n : y ∈ I) :
      ∃ w, (e + w ∈ I ∧ (e + w) * (e + w) = e + w) ∧ ‖e + w‖ = ‖e‖ + ‖w‖ ∧ (e + w) * y = y := by
    obtain ⟨t, q⟩ := OpField.regular ((1 - e) * y)
    set w := (1 - e) * y * t * (1 - e) with d
    have a : w * e = 0 := by simp [d, mul_assoc _ (1 - e), sub_mul _ e e, i]
    have b : (e + w) * y = y := by rw [add_mul, d, mul_assoc _ (1 - e), q]; noncomm_ring
    have f : e + w = e * (1 - y * t * (1 - e)) + y * (t * (1 - e)) := by rw [d]; noncomm_ring
    refine ⟨w, ⟨f ▸ add_mem (I.mul_mem m _) (I.mul_mem n _), ?_⟩, rank_add_of_blocks i (by simp [d, ← mul_assoc, mul_sub e, i]) i a, b⟩
    nth_rw 2 [f]
    rw [mul_add, ← mul_assoc, ← mul_assoc _ y, b, add_mul e w e, a, i, add_zero, f]
  have b : BddAbove (range fun y : I => ‖y.1‖) := ⟨1, forall_mem_range.2 fun _ => rank_le_one _⟩
  set r := ⨆ y : I, ‖y.1‖
  obtain ⟨e, ⟨m, i⟩, k⟩ := exists_of_corrections (r := r) (c.inter (isClosed_eq (f := fun e : K => e * e) (by fun_prop) continuous_id))
    ⟨I.zero_mem, mul_zero 0⟩ (half_pos one_pos) fun e ⟨m, i⟩ => by
      obtain l | l := (show ‖e‖ ≤ r from le_ciSup b ⟨e, m⟩).eq_or_lt
      · exact ⟨0, by simpa using ⟨m, i⟩, by simp, by simp [l]⟩
      obtain ⟨y, h⟩ := exists_lt_of_lt_ciSup (show (‖e‖ + r) / 2 < r by linarith)
      obtain ⟨w, n, s, t⟩ := step m i y.2
      have := t ▸ rank_mul_le_left (e + w) y
      exact ⟨w, n, s, by nlinarith [norm_nonneg e, show r ≤ 1 from ciSup_le fun _ => rank_le_one _]⟩
  refine ⟨e, (img_le.2 m).antisymm fun y n => ?_⟩
  obtain ⟨w, ⟨o, -⟩, s, t⟩ := step m i n
  obtain rfl : w = 0 := norm_le_zero_iff.1 (by linarith [show ‖e + w‖ ≤ r from le_ciSup b ⟨_, o⟩])
  exact (mem_img_idem i).2 (by simpa using t)

theorem rank_le_of_dvd {a b : K} : a ∣ b → ‖b‖ ≤ ‖a‖ := fun ⟨_, e⟩ => e ▸ rank_mul_le_left ..
theorem dvd_of_rank {a b : K} (d : a ∣ b) (l : ‖a‖ ≤ ‖b‖) : b ∣ a := by obtain ⟨c, rfl⟩ := d; exact mul_dvd_of_rank l

variable {w : ℕ → E} {a b e x : E}

theorem tendstoM_of_le {u : ℕ → E} (t : TendstoM w atTop 0) (l : ∀ n s, rks s (u n) ≤ rks s (w n)) : TendstoM u atTop 0 :=
  fun s => squeeze_zero (by simp) (by simpa using (l · s)) (t s)

theorem tendstoM_zero : TendstoM w atTop 0 ↔ ∀ s, ∀ ε > 0, ∀ᶠ n in atTop, rks s (w n) < ε := by
  simp only [TendstoM, Metric.tendsto_nhds, sub_zero, Real.dist_eq, abs_of_nonneg (rks_nonneg ..)]

def escape (w : ℕ → E) : RIdeal E := .mk' {x | TendstoM (w · * x) atTop 0} (by simpa using tendstoM_const)
  (fun _ h _ k => by simpa [mul_add] using TendstoM.add h k) fun _ h b => by simpa [mul_assoc] using TendstoM.mul h (tendstoM_const (a := b))

theorem mem_escape : x ∈ escape w ↔ TendstoM (w · * x) atTop 0 := .rfl

theorem mem_escape_of_near (i : ∀ n, 0 ≤ v (w n)) (h : ∀ s, ∀ ε > 0, ∃ y, rks s (x - y) < ε ∧ ∀ᶠ n in atTop, rks s (w n * y) < ε) :
    x ∈ escape w := tendstoM_zero.2 fun s ε p => by
  obtain ⟨y, l, t⟩ := h s _ (half_pos p)
  filter_upwards [t] with n k
  have := rks_add_le s (w n * y) (w n * (x - y))
  rw [← mul_add, add_sub_cancel] at this
  linarith [rks_int_mul_le (i n) s (x - y)]

theorem exists_escape (i : ∀ n, 0 ≤ v (w n)) : ∃ e, img e = escape w :=
  exists_img <| isClosed_of_closure_subset fun x m => mem_escape_of_near i fun s ε p =>
    let ⟨y, n, d⟩ := Metric.mem_closure_iff.1 m ε p
    ⟨y, (rks_le_rank ..).trans_lt (by rwa [← dist_eq_norm]), tendstoM_zero.1 n s ε p⟩

theorem tendsto_pole (i : ∀ n, 0 ≤ v (w n)) (m : x ∈ escape w) (p : pole x ≠ ⊤) : Tendsto (fun n => pole (w n * x)) atTop (𝓝 0) := by
  simpa [pole_eq_poleAt] using TendstoM.tendstoMean m (fun ε q => ((tendsto_poleAt_atBot p).eventually_le_const q).exists.imp fun s l =>
    .of_forall fun n => (poleAt_le_of_rks fun r _ => rks_int_mul_le (i n) r x).trans l) 0

theorem rks_splits (h : Splits s a b) (l : r + r' < 0) (k : r' ≤ s) : rks r b ≤ rks s a - rks r' a := by
  obtain ⟨c, t⟩ := exists_splits r' (a * b * a)
  have e : b - b * a * c * (a * b) = b * (a * b * a - a * b * a * c * (a * b * a)) * b := by
    simp only [mul_sub, sub_mul, ← mul_assoc, h.quasi]; simp only [mul_assoc, (mul_assoc ..).symm.trans h.quasi]
  have p : (r : EReal) < v (b * a * c * (a * b)) :=
    (EReal.coe_lt_coe (by linarith)).trans_le (t.inv.trans ((v_le_mul_left h.right _).trans (v_le_mul_right h.left _)))
  grw [rks_le p, e, rank_mul_le_mid, t.rank_rest, h.rank_first, h.rks_first, min_eq_left k]

structure Shrinks (w : ℕ → E) : Prop where
  int (n) : 0 ≤ v (w n)
  step {n m} : n ≤ m → ∃ u, 0 ≤ v u ∧ w m = u * w n

namespace Shrinks
variable (h : Shrinks w) {n m : ℕ}
include h

theorem v_le (l : n ≤ m) (x : E) : v (w n * x) ≤ v (w m * x) := let ⟨_, i, e⟩ := h.step l; by rw [e, mul_assoc]; exact v_le_mul_left i _

theorem exists_gap (p : 0 < ε) : ∃ r, ∀ s, ∀ᶠ n in atTop, rks s (w n) ≤ rks r (w n) + ε := by
  have b (s) : BddBelow (range fun n => rks s (w n)) := ⟨0, forall_mem_range.2 (by simp)⟩
  let F s := ⨅ n, rks s (w n)
  have a : BddAbove (range F) := ⟨1, forall_mem_range.2 fun s => (ciInf_le (b s) 0).trans (rks_le_one ..)⟩
  obtain ⟨r, l⟩ := exists_lt_of_lt_ciSup (sub_lt_self (⨆ s, F s) p)
  refine ⟨r, fun s => ?_⟩
  obtain ⟨n, k⟩ := exists_lt_of_ciInf_lt (show F s < F r + ε by linarith [le_ciSup a s])
  filter_upwards [eventually_ge_atTop n] with m g
  obtain ⟨u, i, e⟩ := h.step g
  linarith [show F r ≤ _ from ciInf_le (b r) m, e ▸ rks_int_mul_le i s (w n)]

variable [VComplete E]

theorem exists_le_rks (x : img e = escape w) (p : 0 < ε) : ∃ s, ∀ n, 1 ≤ rks s (w n) + ‖e‖ + ε := by
  let A (k : ℕ) := {x : 𝒪 E | ∃ n, (k : ℝ) ≤ v (w n * x)}
  have o {s a b} (t : Splits s a b) : 0 ≤ v (1 - b * a : E) := le_v_sub v_one.ge t.right
  obtain ⟨k, c⟩ := exists_closure (A := A) (fun k l g x ⟨n, m⟩ => ⟨n, le_v_of_le m (by simpa)⟩) (fun ε p => by
    obtain ⟨r, g⟩ := h.exists_gap (half_pos p)
    obtain ⟨j, u⟩ := exists_pow_lt_of_lt_one (half_pos p) (show (2⁻¹ : ℝ) < 1 by norm_num)
    obtain ⟨k, f⟩ := exists_nat_gt (j + r)
    refine ⟨k, fun x ⟨n, m⟩ l => ?_⟩
    obtain ⟨N, d, q⟩ := ((g (max l r)).and (eventually_ge_atTop n)).exists
    obtain ⟨b, t⟩ := exists_splits (max l r) (w N)
    refine ⟨.mk _ (o t) * x, ⟨N, ?_⟩, ?_⟩
    · simpa [← mul_assoc, mul_sub] using (le_v_of_le t.rest (le_max_left ..)).trans (v_le_mul_right x.v_nonneg _)
    · rw [𝒪.dist_eq, 𝒪.coe_mul, 𝒪.coe_mk, sub_mul, one_mul, sub_sub_cancel, mul_assoc]
      grw [distInMeasureFromZero_le_rks j, rks_mul_le_of_right (m.trans (h.v_le q _)), rks_splits t (by linarith) (le_max_right ..)]
      linarith) p
  refine ⟨k, fun n => ?_⟩
  obtain ⟨b, t⟩ := exists_splits k (w n)
  obtain ⟨y, m, d⟩ := c (.mk _ (o t)) ⟨n, by simpa [← mul_assoc, mul_sub] using t.rest⟩
  have : e ∣ y := mem_img.1 <| x ▸ mem_escape_of_near h.int fun s δ q => by
    obtain ⟨l, g⟩ := exists_nat_gt s
    obtain ⟨u, a, n, i⟩ := mem_closure_iff.1 (m l) {u | rks s ((y - u : 𝒪 E) : E) < δ}
      (isOpen_lt ((𝒪.continuous_rks s).comp (continuous_sub_left y)) continuous_const) (by simpa)
    exact ⟨u, a, (eventually_ge_atTop n).mono fun N f => by rwa [rks_eq_zero_of_le (i.trans (h.v_le f _)) g]⟩
  have a := (abs_le.1 ((abs_rks_sub_le _ (1 - b * w n) y).trans (rks_le_distInMeasureFromZero 0 _))).2
  rw [Nat.cast_zero, rks_idem (IsIdempotentElem.one_sub t.idem_right) le_rfl, rank_one_sub t.idem_right, t.rank_right] at a
  rw [𝒪.dist_eq, 𝒪.coe_mk] at d
  linarith [rank_le_of_dvd this, rks_le_rank 0 (y : E)]

theorem exists_tight (x : img e = escape w) (i : e * e = e) (o : 0 ≤ v e) (p : 0 < ε) :
    ∃ s, ∀ n a, 0 ≤ v (w n * a) → rks s ((1 - e) * a) ≤ ε := by
  obtain ⟨s, l⟩ := h.exists_le_rks x (half_pos p)
  refine ⟨-(s + 1), fun n a m => ?_⟩
  obtain ⟨b, t⟩ := exists_splits (-(s + 1)) ((1 - e) * a)
  have q : 0 ≤ v (1 - e) := le_v_sub v_one.ge o
  obtain ⟨N, d, g⟩ := ((tendstoM_zero.1 (mem_escape.1 (x ▸ mul_mem_img e (1 - a * b * (1 - e)))) s _ (half_pos p)).and (eventually_ge_atTop n)).exists
  have c := rks_mul_int_le t.left 0 ((1 - e) * a * b * (1 - e))
  rw [show (1 - e) * a * b * (1 - e) * ((1 - e) * a * b) = (1 - e) * a * b * ((1 - e) * (1 - e) * a * b) by simp only [mul_assoc],
    (IsIdempotentElem.one_sub i).eq, t.idem_left, rks_idem t.idem_left le_rfl, t.rank_left] at c
  have z : rks s (w N * a * b * (1 - e)) = 0 :=
    rks_eq_zero_of_le (t.inv.trans ((v_le_mul_left (m.trans (h.v_le g a)) _).trans (v_le_mul_right q _))) (by linarith)
  have := rks_sylvester s 0 (w N) (e + (1 - e) * a * b * (1 - e))
  rw [rks_add_of_blocks o o i (by simp [← mul_assoc, mul_sub e, i]) i (by simp [mul_assoc, sub_mul _ e e, i]), rks_idem i le_rfl, add_zero,
    show w N * (e + (1 - e) * a * b * (1 - e)) = w N * (e * (1 - a * b * (1 - e))) + w N * a * b * (1 - e) by noncomm_ring,
    rks_add_of_rks_eq_zero z] at this
  linarith [l N]

end Shrinks
end QuaternionForms.Parts
