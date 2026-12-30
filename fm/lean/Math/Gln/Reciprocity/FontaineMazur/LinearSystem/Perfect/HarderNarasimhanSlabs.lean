import Gln.ForMathlib.ValuedLattice.Basic
import Mathlib

open Filter Topology MetricLattice

namespace FontaineMazurTheory.System

variable {L : Type*} [CompleteMetricLattice L] {fin : L → Prop} {d : L → ℝ}

structure ClosedDegree (fin : L → Prop) (d : L → ℝ) : Prop where
  sup : ∀ {x y}, fin x → fin y → fin (x ⊔ y)
  inf : ∀ {x y}, fin x → fin y → fin (x ⊓ y)
  supermodular : ∀ {x y}, fin x → fin y → d x + d y ≤ d (x ⊓ y) + d (x ⊔ y)
  isClosed : ∀ c, IsClosed {x | fin x ∧ c ≤ d x}
  bounded : ∃ C, ∀ x, fin x → d x ≤ C

def IsStep (fin : L → Prop) (d : L → ℝ) (s : ℝ) (x : L) : Prop :=
  fin x ∧ ∀ y, fin y → d y - s * val y ≤ d x - s * val x

namespace ClosedDegree

variable (h : ClosedDegree fin d)
include h

theorem interval (a b : L) : ClosedDegree (fun x => fin x ∧ a ≤ x ∧ x ≤ b) d where
  sup hx hy := ⟨h.sup hx.1 hy.1, le_sup_of_le_left hx.2.1, sup_le hx.2.2 hy.2.2⟩
  inf hx hy := ⟨h.inf hx.1 hy.1, le_inf hx.2.1 hy.2.1, inf_le_of_left_le hx.2.2⟩
  supermodular hx hy := h.supermodular hx.1 hy.1
  isClosed c := by
    convert (h.isClosed c).inter (isClosed_Icc (a := a) (b := b)) using 1
    ext; simp; tauto
  bounded := h.bounded.imp fun _ H x hx => H x hx.1

theorem add {e : L → ℝ} (cont : Continuous e) {C : ℝ} (le : ∀ x, e x ≤ C)
    (super : ∀ x y, e x + e y ≤ e (x ⊓ y) + e (x ⊔ y)) : ClosedDegree fin fun x => d x + e x where
  sup := h.sup
  inf := h.inf
  supermodular {x y} hx hy := by linarith [h.supermodular hx hy, super x y]
  isClosed c := IsSeqClosed.isClosed fun u x hu lim => by
    have key {ε : ℝ} (hε : 0 < ε) : fin x ∧ c - e x - ε ≤ d x := by
      refine (h.isClosed _).mem_of_tendsto lim ?_
      filter_upwards [((cont.tendsto x).comp lim).eventually_lt_const (lt_add_of_pos_right _ hε)] with n (hn : e (u n) < _)
      exact ⟨(hu n).1, by linarith [(hu n).2]⟩
    exact ⟨(key one_pos).1, le_of_forall_pos_le_add fun ε hε => by linarith [(key hε).2]⟩
  bounded := let ⟨D, H⟩ := h.bounded; ⟨D + C, fun x hx => add_le_add (H x hx) (le x)⟩

theorem sub_val (s : ℝ) : ClosedDegree fin fun x => d x - s * val x :=
  h.add (e := fun x => -(s * val x)) (by fun_prop) (C := |s| * val (⊤ : L))
    (fun x => neg_mul s _ ▸ mul_le_mul (neg_le_abs s) (val_mono le_top) (CompleteMetricLattice.val_nonneg x) (abs_nonneg s))
    fun x y => by linear_combination s * val_sup_add_val_inf x y

theorem eventually_lt {u : ℕ → L} {x : L} (hu : ∀ n, fin (u n)) (lim : Tendsto u atTop (𝓝 x)) {c : ℝ}
    (lt : d x < c) : ∀ᶠ n in atTop, d (u n) < c := by
  filter_upwards [lim.eventually ((h.isClosed c).isOpen_compl.mem_nhds fun H => lt.not_ge H.2)] with n hn
  exact not_le.1 fun le => hn ⟨hu n, le⟩

theorem exists_max {x₀ : L} (h₀ : fin x₀) : ∃ x, fin x ∧ ∀ y, fin y → d y ≤ d x := by
  obtain ⟨C, hC⟩ := h.bounded
  obtain ⟨H, lub⟩ := Real.exists_isLUB (s := d '' {x | fin x}) ⟨_, x₀, h₀, rfl⟩ ⟨C, Set.forall_mem_image.2 hC⟩
  have le {y} (hy : fin y) : d y ≤ H := lub.1 ⟨y, hy, rfl⟩
  have near (n : ℕ) : ∃ x, fin x ∧ H - (1 / 2) ^ n ≤ d x := by
    obtain ⟨_, ⟨x, hx, rfl⟩, lt, _⟩ := lub.exists_between (sub_lt_self H (by positivity : (0 : ℝ) < (1 / 2) ^ n))
    exact ⟨x, hx, lt.le⟩
  choose x hx near using near
  have part (n k : ℕ) : fin (partialSups (fun k => x (n + k)) k) ∧
      H - 2 * (1 / 2) ^ n + (1 / 2) ^ (n + k) ≤ d (partialSups (fun k => x (n + k)) k) := by
    induction k with
    | zero => simp only [partialSups_zero, add_zero]; exact ⟨hx n, by linarith [near n]⟩
    | succ k ih =>
      rw [partialSups_add_one]
      have := near (n + (k + 1))
      rw [← add_assoc, pow_succ] at this ⊢
      exact ⟨h.sup ih.1 (hx _), by linarith [h.supermodular ih.1 (hx (n + k + 1)), le (h.inf ih.1 (hx (n + k + 1)))]⟩
  have tail (n : ℕ) : fin (⨆ k, x (n + k)) ∧ H - 2 * (1 / 2) ^ n ≤ d (⨆ k, x (n + k)) := by
    rw [← iSup_partialSups_eq]
    exact (h.isClosed _).mem_of_tendsto (tendsto_atTop_iSup (partialSups _).monotone) <| .of_forall fun k =>
      ⟨(part n k).1, le_trans (le_add_of_nonneg_right (by positivity)) (part n k).2⟩
  have anti : Antitone fun n => ⨆ k, x (n + k) :=
    antitone_nat_of_succ_le fun n => iSup_le fun k => le_iSup_of_le (1 + k) (by rw [add_assoc])
  have key {ε : ℝ} (hε : 0 < ε) : fin (⨅ n, ⨆ k, x (n + k)) ∧ H - ε ≤ d (⨅ n, ⨆ k, x (n + k)) := by
    refine (h.isClosed _).mem_of_tendsto (tendsto_atTop_iInf anti) ?_
    filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).eventually_lt_const
      (half_pos hε)] with n hn
    exact ⟨(tail n).1, by linarith [(tail n).2]⟩
  exact ⟨_, (key one_pos).1, fun y hy => le_of_forall_pos_le_add fun ε hε => by linarith [le hy, (key hε).2]⟩

theorem exists_isStep {x₀ : L} (h₀ : fin x₀) (s : ℝ) : ∃ x, IsStep fin d s x := (h.sub_val s).exists_max h₀

theorem step_le {s s' : ℝ} {x x' : L} (lt : s < s') (hx : IsStep fin d s x) (hx' : IsStep fin d s' x') : x' ≤ x := by
  refine relVal_nonpos_iff.1 (nonpos_of_mul_nonpos_right (a := s' - s) ?_ (sub_pos.2 lt))
  rw [relVal]
  linear_combination hx.2 _ (h.sup hx'.1 hx.1) + hx'.2 _ (h.inf hx'.1 hx.1) + h.supermodular hx'.1 hx.1 +
    s * val_sup_add_val_inf x' x

theorem tendsto_tail {u : ℕ → L} {x : L} {c : ℕ → ℝ} (hu : ∀ n, fin (u n)) (pos : ∀ n, 0 < c n)
    (hc : Tendsto c atTop atTop) (le : ∀ n, d x + c n * dist (u n) x ≤ d (u n)) :
    Tendsto u atTop (𝓝 x) ∧ Tendsto (fun n => d (u n)) atTop (𝓝 (d x)) ∧
      Tendsto (fun n => c n * dist (u n) x) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := h.bounded
  have nonneg (n) : 0 ≤ c n * dist (u n) x := mul_nonneg (pos n).le dist_nonneg
  have lim : Tendsto u atTop (𝓝 x) := tendsto_iff_dist_tendsto_zero.2 <|
    squeeze_zero (fun _ => dist_nonneg) (fun n => (le_div_iff₀' (pos n)).2 (by linarith [le n, hC _ (hu n)]))
      (hc.const_div_atTop (C - d x))
  have lim' : Tendsto (fun n => d (u n)) atTop (𝓝 (d x)) := tendsto_order.2
    ⟨fun a ha => .of_forall fun n => by linarith [le n, nonneg n], fun a ha => h.eventually_lt hu lim ha⟩
  exact ⟨lim, lim', squeeze_zero nonneg (fun n => by linarith [le n]) (tendsto_sub_nhds_zero_iff.2 lim')⟩

theorem le_of_slabs {a b : L} (ha : fin a) (hb : fin b) (ends : ∀ {x}, fin x → a ≤ x ∧ x ≤ b) {F e : L → ℝ} {K : ℝ}
    (lip : ∀ x y, e y - e x ≤ K * dist x y)
    (slab : ∀ η > 0, ∀ᶠ ε in 𝓝[>] 0, ∀ s x' x, IsStep fin d s x' → IsStep fin d (s - ε) x → x' < x →
      F x - F x' ≤ s * (e x - e x') + η * (val x - val x'))
    (up : ∀ x, fin x → d a < d x → e x ≤ e a) (down : ∀ x, fin x → d b < d x → e x ≤ e b)
    (first : ∀ u : ℕ → L, (∀ n, fin (u n)) → Tendsto u atTop (𝓝 a) → Tendsto (fun n => d (u n)) atTop (𝓝 (d a)) →
      ∀ η > 0, ∀ᶠ n in atTop, F (u n) ≤ F a + η)
    (last : ∀ u : ℕ → L, (∀ n, fin (u n)) → Tendsto u atTop (𝓝 b) → Tendsto (fun n => d (u n)) atTop (𝓝 (d b)) →
      ∀ η > 0, ∀ᶠ n in atTop, F b ≤ F (u n) + η) : F b ≤ F a := by
  choose U hU using h.exists_isStep ha
  have above (s) : d a + s * dist (U s) a ≤ d (U s) := by
    rw [dist_comm, dist_of_le (ends (hU s).1).1]; linarith [(hU s).2 a ha]
  have below (s) : d b + s * dist (U (-s)) b ≤ d (U (-s)) := by
    rw [dist_of_le (ends (hU _).1).2]; linarith [(hU (-s)).2 b hb]
  replace up {s} (pos : 0 < s) : e (U s) ≤ e a := by
    obtain eq | ne := eq_or_ne (U s) a
    · rw [eq]
    · exact up _ (hU s).1 (by linarith [above s, mul_pos pos (dist_pos.2 ne)])
  replace down {s} (pos : 0 < s) : e (U (-s)) ≤ e b := by
    obtain eq | ne := eq_or_ne (U (-s)) b
    · rw [eq]
    · exact down _ (hU _).1 (by linarith [below s, mul_pos pos (dist_pos.2 ne)])
  suffices ∀ η > 0, F b ≤ F a + η * (5 + val b) by
    refine le_of_forall_pos_le_add fun η hη => ?_
    have pos : 0 < 5 + val b := by linarith [CompleteMetricLattice.val_nonneg b]
    simpa [pos.ne'] using this (η / (5 + val b)) (div_pos hη pos)
  intro η hη
  have small : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε * (e (U 0) - e a) < η :=
    nhdsWithin_le_nhds ((tendsto_id.mul_const _).eventually_lt_const (by simpa))
  obtain ⟨ε, slab, small, hε : 0 < ε⟩ := ((slab η hη).and (small.and self_mem_nhdsWithin)).exists
  replace slab (s s') (eq : s' = s - ε) :
      F (U s') - F (U s) ≤ s * (e (U s') - e (U s)) + η * (val (U s') - val (U s)) := by
    subst eq
    obtain eq | lt := (h.step_le (sub_lt_self s hε) (hU _) (hU _)).eq_or_lt
    · simp [eq]
    · exact slab s _ _ (hU _) (hU _) lt
  obtain ⟨c, c₀, succ, pos, hc⟩ : ∃ c : ℕ → ℝ, c 0 = ε ∧ (∀ n, c (n + 1) = c n + ε) ∧ (∀ n, 0 < c n) ∧ Tendsto c atTop atTop :=
    ⟨fun n => (n + 1) * ε, by simp, fun n => by push_cast; ring, fun n => by positivity,
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).atTop_mul_const hε⟩
  have sum (n) : F (U (-c n)) - F (U (c n)) ≤ c n * (e a - e (U (c n))) + c n * (e b - e (U (-c n))) +
      η * (val (U (-c n)) - val (U (c n))) + η := by
    induction n with
    | zero => rw [c₀]; linear_combination slab ε 0 (by ring) + slab 0 (-ε) (by ring) + small.le + ε * down hε
    | succ n ih =>
      rw [succ]
      linear_combination ih + slab (c n + ε) (c n) (by ring) + slab (-c n) (-(c n + ε)) (by ring) + ε * up (pos n) +
        ε * down (add_pos (pos n) hε)
  obtain ⟨l₁, l₂, l₃⟩ := h.tendsto_tail (fun n => (hU _).1) pos hc fun n => above (c n)
  obtain ⟨m₁, m₂, m₃⟩ := h.tendsto_tail (fun n => (hU _).1) pos hc fun n => below (c n)
  refine (eventually_const (f := (atTop : Filter ℕ))).1 ?_
  filter_upwards [first _ (fun n => (hU _).1) l₁ l₂ η hη, last _ (fun n => (hU _).1) m₁ m₂ η hη,
    (l₃.const_mul K).eventually_le_const (by simpa : K * 0 < η),
    (m₃.const_mul K).eventually_le_const (by simpa : K * 0 < η)] with n h₁ h₂ h₃ h₄
  have := pos n
  linear_combination sum n + h₁ + h₂ + h₃ + h₄ + c n * lip (U (c n)) a + c n * lip (U (-c n)) b +
    η * val_mono (ends (hU (-c n)).1).2 + η * CompleteMetricLattice.val_nonneg (U (c n))

end ClosedDegree

end FontaineMazurTheory.System
