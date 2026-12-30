import Gln.Motives.AbelianVarieties.Shtukas.Scaling.HorizontalMarks
import Gln.Motives.AbelianVarieties.Shtukas.Galois.PrimeIntervalSum
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory.Scaling
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Real Finset
open scoped ENNReal BigOperators
set_option linter.unusedSectionVars false

variable {W : HeightedPlaceSystem} {Ω : Type} [Finite Ω] [Nonempty Ω] {K : Level} {ε y η M : ℝ} {p : Nat.Primes}

theorem Level.mem_window {q : ℕ} : q ∈ K.window (exp y) ↔ K.Good q ∧ y ≤ log q ∧ log q ≤ y + 1 / 2 := by
  classical
  rw [Level.window, mem_filter, and_comm, mem_Icc, Nat.ceil_le, Nat.le_floor_iff (by positivity), ← exp_add, add_comm]
  refine and_congr_right fun g => ?_
  have : (0 : ℝ) < q := mod_cast g.1.pos
  rw [le_log_iff_exp_le this, log_le_iff_le_exp this]

theorem sum_log_union (S T : Finset ℕ) : ∑ q ∈ S ∪ T, log q ≤ ∑ q ∈ S, log q + ∑ q ∈ T, log q := by
  rw [← sum_union_inter]; exact le_add_of_nonneg_right (by positivity)

theorem Level.sum_bad (two : 2 ≤ M) (h : K.cost ≤ M) : ∑ q ∈ {2, 3} ∪ K.S, log (q : ℕ) ≤ 3 * M := by
  refine (sum_log_union _ _).trans ?_
  rw [Level.cost] at h
  norm_num
  linarith [log_natCast_nonneg K.H.toSubgroup.index, log_le_sub_one_of_pos two_pos, log_le_sub_one_of_pos three_pos]

theorem Level.good_of {q : ℕ} (h : q.Prime) (n : q ∉ {2, 3} ∪ K.S) : K.Good q := by
  simp only [mem_union, mem_insert, mem_singleton, not_or] at n
  exact ⟨h, h.five_le_of_ne_two_of_ne_three n.1.1 n.1.2, n.2⟩

def Mertens (K : Level) (p : ℕ) (ε y : ℝ) : Prop := ∀ a b (s : Finset ℕ), y ≤ a → a ≤ b → b ≤ a + 2 →
  (∀ q ∈ s, K.Good q ∧ a ≤ log q ∧ log q ≤ b) → (∀ q, K.Good q → q ≠ p → a < log q → log q < b → q ∈ s) →
  |∑ q ∈ s, log q / q - (b - a)| ≤ ε

theorem exists_mertens : ∃ c : ℝ, ∀ (K : Level) (p : ℕ) (ε y M : ℝ), 2 ≤ M → K.cost ≤ M →
    log p ≤ M → 0 < ε → ε ≤ 1 → ε * (c * M) ≤ 1 → exp (-y) ≤ ε ^ 30 → Mertens K p ε y := by
  obtain ⟨c, c0, h⟩ := sum_pWeight
  refine ⟨c + 4, fun K p ε y M two cost lp ε0 ε1 small big a b s ya ab ba sub sup => ?_⟩
  have e : exp (-a) ≤ ε ^ 30 := le_trans (by gcongr) big
  have e5 : exp (-a / 5) ≤ ε ^ 6 := le_of_pow_le_pow_left₀ (n := 5) (by simp) (by positivity) (by
    rw [← exp_nat_mul, ← pow_mul]; convert e using 2; push_cast; ring)
  obtain ⟨pr, mem, sum⟩ : ∃ pr : Finset ℕ → Finset Nat.Primes, (∀ s q, q ∈ pr s ↔ q.val ∈ s) ∧
      ∀ s (φ : ℕ → ℝ), ∑ q ∈ pr s, φ q.val = ∑ q ∈ s with q.Prime, φ q :=
    ⟨Finset.subtype Nat.Prime, fun _ _ => mem_subtype, fun _ φ => sum_subtype_eq_sum_filter φ⟩
  have k := h a b (pr s) (pr ({2, 3} ∪ K.S ∪ {p})) (by simpa using e.trans (pow_le_one₀ ε0.le ε1)) ab ba
    (fun q hq => (sub _ ((mem _ _).1 hq)).2) fun q n l r => (mem _ _).2 (by
      rw [mem, notMem_union] at n
      exact sup _ (K.good_of q.2 n.1) (by simpa using n.2) l r)
  have s1 : ∑ q ∈ pr s, AbelianMotives.pWeight q = ∑ q ∈ s, log q / q :=
    (sum s fun q => log q / q).trans (by rw [filter_true_of_mem fun q hq => (sub q hq).1.1])
  have s2 : ∑ q ∈ pr ({2, 3} ∪ K.S ∪ {p}), logPrime q ≤ 4 * M := (sum _ fun q => log q).trans_le <|
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun q _ _ => log_natCast_nonneg q).trans <|
      (sum_log_union _ _).trans (by rw [sum_singleton]; linarith [K.sum_bad two cost])
  rw [s1] at k
  have : 0 ≤ M := by linarith
  grw [k, s2, e, e5, pow_le_pow_of_le_one ε0.le ε1 (show 2 ≤ 6 by simp), pow_le_pow_of_le_one ε0.le ε1 (show 2 ≤ 30 by simp)]
  nlinarith [mul_pos c0 (pow_pos ε0 2)]

def core (K : Level) (p : ℕ) (y η : ℝ) : Finset ℕ := {q ∈ K.window (exp y) | q ≠ p ∧ y + η ≤ log q}

theorem mem_core {p q : ℕ} : q ∈ core K p y η ↔ (K.Good q ∧ y ≤ log q ∧ log q ≤ y + 1 / 2) ∧ q ≠ p ∧ y + η ≤ log q := by
  rw [core, mem_filter, K.mem_window]

theorem Level.density_nonneg (x : ℝ) (v : AlgebraicPrime) : 0 ≤ K.density x v := by unfold Level.density; split_ifs <;> positivity

theorem Level.simple_density (K : Level) (x : ℝ) : AlgebraicPrime.Simple (K.density x) :=
  simple_over _ fun q => log q / q / ∑ q ∈ K.window x, log q / q

namespace Mertens
variable (m : Mertens K p ε y)
include m

theorem mono {y' : ℝ} (l : y ≤ y') : Mertens K p ε y' := fun a b s h => m a b s (l.trans h)

theorem total : |∑ q ∈ K.window (exp y), log q / q - 1 / 2| ≤ ε := by
  simpa using m y (y + 1 / 2) _ le_rfl (by linarith) (by linarith) (fun _ => K.mem_window.1)
    fun q g _ l r => K.mem_window.2 ⟨g, l.le, r.le⟩

theorem le_core (η0 : 0 ≤ η) (η1 : η ≤ 1 / 2) : 1 / 2 - η - ε ≤ ∑ q ∈ core K p y η, log q / q := by
  linarith [(abs_le.1 (m (y + η) (y + 1 / 2) (core K p y η) (by linarith) (by linarith) (by linarith)
    (fun _ h => by rw [mem_core] at h; tauto) fun q g n l r => mem_core.2 ⟨⟨g, by linarith, r.le⟩, n, l.le⟩)).1]

variable (small : ε ≤ 1 / 4)
include small

theorem integral : ∫ v, K.density (exp y) v = 1 := by
  refine (integral_over (fun q h => (K.mem_window.1 h).1.1) fun q => log q / q / ∑ q ∈ K.window (exp y), log q / q).trans ?_
  rw [← sum_div, div_self (by linarith [(abs_le.1 m.total).1])]

theorem near (η0 : 0 ≤ η) (η1 : η ≤ 1 / 2) : ∫ v, |K.density (exp y) v - K.density (exp (y + η)) v| ≤ 4 * η + 8 * ε := by
  have m' := m.mono (le_add_of_nonneg_right η0)
  have ε0 := (abs_nonneg _).trans m.total
  have low {z} (m : Mertens K p ε z) (sub : core K p y η ⊆ K.window (exp z)) (v : AlgebraicPrime) :
      (if v.p ∈ core K p y η then log v.p / v.p / (1 / 2 + ε) else 0) ≤ K.density (exp z) v := by
    split_ifs with h
    · simp only [Level.density, sub h, ↓reduceIte]
      exact div_le_div_of_nonneg_left (by positivity) (by linarith [(abs_le.1 m.total).1]) (by linarith [(abs_le.1 m.total).2])
    · exact K.density_nonneg ..
  have a := (K.simple_density (exp y)).integrable
  have b := (K.simple_density (exp (y + η))).integrable
  have c := (simple_over (core K p y η) fun q => log q / q / (1 / 2 + ε)).integrable.const_mul 2
  refine (integral_mono (a.sub b).abs ((a.add b).sub c) fun v => ?_).trans ?_
  · have a := low m (filter_subset _ _) v
    have b := low m' (fun q h => by rw [mem_core] at h; exact K.mem_window.2 ⟨h.1.1, h.2.2, by linarith [h.1.2.2]⟩) v
    simp only [Pi.sub_apply, Pi.add_apply]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  rw [integral_sub' (a.add b) c, integral_add' a b, m.integral small, m'.integral small, integral_const_mul,
    integral_over (fun q h => (mem_core.1 h).1.1.1) fun q => log q / q / (1 / 2 + ε), ← sum_div]
  have : 1 - 2 * η - 4 * ε ≤ (∑ q ∈ core K p y η, log q / q) / (1 / 2 + ε) :=
    (le_div_iff₀ (by positivity)).2 (by nlinarith [m.le_core η0 η1])
  linarith

end Mertens

def graphMarks (K : Level) (C : GalQ → W.Flag Ω) (σ : GalQ) (v : AlgebraicPrime) : W.Flag Ω :=
  if v.p.Prime ∧ v.p ∉ K.S then C (v.frob * σ) else 0

variable {C : GalQ → W.Flag Ω} {A : Finset ℕ} {x ξ H : ℝ} (T : K.Staged W Ω A x)

theorem graphMarks_eq (σ : GalQ) (v : AlgebraicPrime) : K.density (exp y) v = 0 ∨ graphMarks K C σ v = C (v.frob * σ) := by
  by_cases h : v.p ∈ K.window (exp y)
  · simp [graphMarks, (K.mem_window.1 h).1.1, (K.mem_window.1 h).1.2.2]
  · simp [Level.density, h]

theorem graph_eq (s : ℝ) (σ : GalQ) : graph W K C (exp y) s σ = mean W (K.density (exp y)) s (graphMarks K C σ) := by
  unfold graph mean
  congr 2; funext v
  rcases graphMarks_eq (K := K) (C := C) (y := y) σ v with h | h <;> simp [h]

theorem graphMarks_of {P : W.Flag Ω → Prop} (z : P 0) (h : ∀ σ, P (C σ)) (σ v) : P (graphMarks K C σ v) := by
  unfold graphMarks; split_ifs; exacts [h _, z]

theorem cap_graphMarks (cap : ∀ σ, (C σ ∈ Set.Icc (GaussianFoundations.Flag.const (-1)) (GaussianFoundations.Flag.const 0))) (σ v) : graphMarks K C σ v ∈ Set.Icc (GaussianFoundations.Flag.const (-1)) (GaussianFoundations.Flag.const 0) :=
  graphMarks_of (P := (· ∈ Set.Icc (GaussianFoundations.Flag.const (-1)) (GaussianFoundations.Flag.const 0))) ⟨anchor_nonpos (by simp), by simp⟩ cap σ v

theorem Mertens.marked (m : Mertens K p ε y) (small : ε ≤ 1 / 4) (col : Coloured T.r C) (σ : GalQ) :
    Marked W (K.density (exp y)) (graphMarks K C σ) :=
  ⟨K.density_nonneg _, K.simple_density _, m.integral small,
    Galois.Unram.locConst (H := K.H.toSubgroup) (fun v n σ => K.unram v σ n) K.H.isOpen (f := fun g => C (g * σ))
      (fun g k hk => col (by simp [(T.ker k).2 hk])) 0⟩

def marked {G : Type} (ξ : ℝ) (τ : G) (u : ℝ) : Strip G := ⟨ξ - 1 / 2, ξ, 2 * max 0 (min u 1), τ⟩

theorem ok_marked_graph {G : Type} (τ : G) (u : ℝ) : (marked ξ τ u).Ok := by constructor <;> simp [marked]

variable (f : Fine A T.cost p ε) (col : Coloured T.r C) (cap : ∀ σ, (C σ ∈ Set.Icc (GaussianFoundations.Flag.const (-1)) (GaussianFoundations.Flag.const 0))) (height : ∀ σ, W.height (C σ) ≤ .ofReal H)
include f cap height

theorem graph_curves (hH : 18 * exp ξ ≤ ε * H) :
    T.S.Curves univ (fun _ => (Fintype.card T.G : ℝ)⁻¹) (fun τ u => T.S.ker (marked ξ τ u)) (fun τ => C (T.col.lift τ)) H := by
  have H0 : 0 < H := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hH) f.pos.le
  have le (u : ℝ) : max 0 (min u 1) ≤ 1 := by simp
  refine ⟨H0.le, fun _ _ => by positivity, by simp, fun _ _ _ => T.S.left_ker (ok_marked_graph ..),
    fun _ _ a b l => T.S.ker_anti (ok_marked_graph ..) (ok_marked_graph ..) rfl le_rfl le_rfl (by simp only [marked]; gcongr),
    fun τ _ u hu => ?_, fun τ _ u _ => ?_, fun _ => cap _, fun _ => height _⟩
  · have e : (marked ξ τ u).mass = (Fintype.card T.G : ℝ)⁻¹ * max 0 (min u 1) := by simp only [marked, Motives.Strip.mass]; ring
    have := T.S.len_ker f.mem (ok_marked_graph τ u) (by grw [e, le, mul_one]; exact Nat.cast_inv_le_one _) le_rfl
    rw [T.S.fil_one f.mem, inf_top_eq, e] at this
    rw [this]; gcongr
    exact max_le hu (min_le_left _ _)
  · refine (T.S.ht_ker (ok_marked_graph τ u) (by simp only [marked]; linarith [le u])).trans (ENNReal.ofReal_le_ofReal ?_)
    have := f.bound_nonneg₂_cost
    have : 0 ≤ log 4 := log_nonneg (by simp)
    simp only [marked, Motives.Strip.comass, show 2 / (ξ - (ξ - 1 / 2)) = 4 by norm_num]
    calc _ ≤ 2 * 1 * exp ξ / Fintype.card T.G * (1 + T.cost * (2 * 1) * 4) := by
          gcongr
          exacts [sub_nonneg.2 (by simp), le u, sub_le_self _ (exp_pos _).le, le u, log_le_self (by simp)]
      _ = (Fintype.card T.G : ℝ)⁻¹ * (exp ξ * (2 + 16 * T.cost)) := by ring
      _ ≤ _ := by gcongr; exact le_of_mul_le_mul_left (by nlinarith [exp_pos ξ, f.cost, f.small]) f.pos

include col in
theorem graph_family {N : T.S.V} (m : Mertens K p ε y) (mem : ∀ q, K.Good q → log q ≤ y + logPrime p + 1 → q ∈ A ∧ ε * log q ≤ 1)
    (hN : T.S.Sections univ (fun _ => (Fintype.card T.G : ℝ)⁻¹) (fun τ u => T.S.ker (marked ξ τ u)) (fun τ => C (T.col.lift τ)) H ε N)
    {t : ℝ} (ht : t = ξ + y) : T.S.Family N p ε t (21 * ε) fun u => graph W K C (exp (y + u)) (exp (t + u)) := by
  have mk {u} (hu : 0 ≤ u) := (m.mono (le_add_of_nonneg_right hu)).marked T f.small col
  have sees (x s) : Coloured T.r (graph W K C x s) := fun σ τ h => congrArg (mean W _ s) (funext fun v => col (by simp [h]))
  refine ⟨fun _ => sees _ _, fun u hu σ => graph_eq (C := C) _ σ ▸ (mk hu σ).cap_mean (cap_graphMarks cap σ) (exp_pos _),
    fun u hu => ?_, fun {h} th k hk σ => ?_⟩
  · rw [T.col.integral fun σ τ h => congrArg GaussianFoundations.Flag.mean (sees _ _ h), expect_eq_sum_div_card]
    simp only [graph_eq, (mk hu _).len_mean (exp_pos _)]
    rw [← integral_finsetSum _ fun τ _ => (simple_left (K.simple_density _) (mk hu _).loc (· * GaussianFoundations.Flag.mean ·) (by simp)).integrable]
    have e (v) : ∑ τ, K.density (exp (y + u)) v * GaussianFoundations.Flag.mean (graphMarks K C (T.col.lift τ) v) =
        K.density (exp (y + u)) v * ∑ τ, GaussianFoundations.Flag.mean (C (T.col.lift τ)) := by
      rw [mul_sum]
      refine Fintype.sum_equiv (.mulLeft (T.r v.frob)) _ _ fun τ => ?_
      rcases graphMarks_eq (K := K) (C := C) (y := y + u) (T.col.lift τ) v with h | h
      · simp [h]
      · rw [h]; congr 2; exact col (by simp)
    have := hN.corank
    rw [← mul_sum, sum_neg_distrib] at this
    simp only [e, integral_mul_const, (mk hu 1).total, card_univ]
    rw [div_eq_mul_inv]; linarith
  have ℓ0 := f.mesh_pos
  have ℓ1 : mesh p ε ≤ ε := by linarith [f.mesh_le, f.pow_le (a := 2) (b := 1)]
  have u0 : 0 ≤ k * mesh p ε := by positivity
  have u1 : k * mesh p ε ≤ logPrime p := f.bands_mul ▸ by gcongr
  have mk := mk u0 σ
  replace m := m.mono (le_add_of_nonneg_right u0)
  rw [graph_eq]
  generalize hz : y + k * mesh p ε = z at m mk
  have win (q) (hq : q ∈ K.window (exp z)) := mem q (K.mem_window.1 hq).1 (by linarith [(K.mem_window.1 hq).2.2])
  obtain ⟨t0, t1⟩ := abs_le.1 m.total
  have tot : 0 < ∑ q ∈ K.window (exp z), log q / q := by linarith [f.small]
  have b1 := simple_map (K.simple_density (exp z)) (· * (7 * ε)) (zero_mul _)
  have b2 := simple_over (K.window (exp z) \ core K p z (mesh p ε)) fun q => log q / q / ∑ q ∈ K.window (exp z), log q / q
  refine Stage.obeys (H := H) f f th (fun q h => (win q h).1) (fun q h => ⟨(K.mem_window.1 h).1.1, (win q h).2⟩) (k, T.r σ) mk
    (cap_graphMarks cap σ) (graphMarks_of (P := fun y => W.height y ≤ _) ?_ height σ) (simple_both b1 b2 (· + ·) (add_zero _)) ?_
    fun ω Δ u hΔ u1 l => ?_
  · have this (t) : W.ht (Ω := Ω) ((0 : W.Flag Ω) t) = 0 := by rw [GaussianFoundations.Flag.zero_apply]; split_ifs; exacts [W.ht_top Ω, W.ht_bot Ω]
    simp only [Preworld.height, this]; simp
  · rw [integral_add b1.integrable b2.integrable, integral_mul_const, mk.total,
      integral_over (fun q h => (K.mem_window.1 (mem_sdiff.1 h).1).1.1) fun q => log q / q / ∑ q ∈ K.window (exp z), log q / q,
      ← sum_div, sum_sdiff_eq_sub (show core K p z (mesh p ε) ⊆ _ from filter_subset _ _), ← add_assoc, ← le_sub_iff_add_le', div_le_iff₀ tot]
    nlinarith [m.le_core ℓ0.le (by linarith [f.small]), f.pos, f.small]
  have l0 := pos_of_mul_pos_left (hΔ.trans_le l) (exp_pos _).le
  have hw : W.char ω ∈ K.window (exp z) := by by_contra n; simp [Level.density, n] at l0
  have d0 : 0 ≤ log (W.char ω) / W.char ω / ∑ q ∈ K.window (exp z), log q / q := by positivity
  have hc : W.char ω ∈ core K p z (mesh p ε) := by
    by_contra n
    simp only [Level.density, place_underlyingPrime_p_eq_char, hw, mem_sdiff, n, not_false_eq_true, and_self, ↓reduceIte] at l0
    nlinarith [f.pos]
  simp only [Level.density, place_underlyingPrime_p_eq_char, hw, mem_sdiff, hc, not_true_eq_false, and_false, ↓reduceIte, add_zero, ← mul_sub] at l l0
  have u7 := pos_of_mul_pos_right l0 d0
  obtain ⟨⟨good, -, hi⟩, ne, lo⟩ := mem_core.1 hc
  have u4 : 0 < u - 4 * ε := by linarith [f.pos]
  have sec := hN.le (T.r ((W.pri ω).frob * σ)) (mem_univ _) _ u4
  have e : graphMarks K C σ (W.pri ω) = C ((W.pri ω).frob * σ) := by simp [graphMarks, good.1, good.2.2]
  rw [sub_add_cancel, col (T.col.r_lift _)] at sec
  have ok := f.ok (t := t) th (k, T.r σ)
  refine ⟨hw, ne, ((T.S.sp ω _).mono sec).trans ?_⟩
  rw [e, T.S.sp_cond_right_eq_cond_rightAt ω hΔ T.S.left_top (T.S.left_ker (ok_marked_graph ..)) le_top, T.S.sp_cond_right_eq_cond_rightAt ω hΔ T.S.left_top (T.S.left_ker ok) le_top]
  let B : Strip T.G := ⟨t + k * mesh p ε - log (W.char ω), t + k * mesh p ε + mesh p ε - log (W.char ω), 2 * (u - 4 * ε),
    T.r ((W.pri ω).frob * σ)⟩
  have hvalidBase : B.Ok := by constructor <;> simp only [B] <;> linarith [f.small]
  refine cond_mono (((T.S.sp ω _).mono (T.S.ker_anti (ok_marked_graph ..) hvalidBase rfl ?_ ?_ ?_)).trans
    (T.S.cross (q := ⟨_, good.1⟩) (win _ hw).1 rfl (AlgebraicPrime.isFrob_frob (by simpa using good.1)) hΔ
      ⟨hvalidBase, ok, ⟨1, by simp [B, probe, logPrime]⟩, hΔ.le, l.trans ?_⟩ ((f.h_mul' th (win _ hw).2).trans (by linarith [f.small])))) le_rfl
  · simp only [marked, B]; linarith
  · simp only [marked, B]; linarith
  · exact mul_le_mul_of_nonneg_left (le_max_of_le_right (le_min le_rfl (by linarith [f.pos]))) zero_le_two
  have key : (u - 7 * ε) / ∑ q ∈ K.window (exp z), log q / q ≤ 2 * (u - 4 * ε) - h := by
    have := f.h_mul' th (Q := 1) (by linarith [f.small])
    refine le_trans (b := 2 * u - 9 * ε) ((div_le_iff₀ tot).2 ?_) (by linarith)
    nlinarith [f.pos]
  simp only [B, probe, logPrime]
  rw [min_eq_left (sub_le_self _ (log_natCast_nonneg _)), exp_sub, exp_log (mod_cast good.1.pos)]
  grw [← key]
  exact le_of_eq (by ring)

omit f cap height

theorem HasStages.eventually_graph_frobenius_dist_le (h : HasStages W) : ∀ᶠ κ : ℕ in Filter.atTop,
    ∀ {Ω : Type} [Finite Ω] [Nonempty Ω] {K : Level} {p j : ℕ} {M x s : ℝ} {C : GalQ → W.Flag Ω},
    2 ≤ M → K.cost ≤ M → K.Good p → log p ≤ M → M ^ κ ≤ x → log (p ^ j * x) ≤ M → 0 < s → K.Sees C →
    (∀ σ, (C σ ∈ Set.Icc (GaussianFoundations.Flag.const (-1)) (GaussianFoundations.Flag.const 0))) → (∀ σ, W.height (C σ) ≤ .ofReal (s / M ^ κ)) → Mostly W p M 1 fun ω => ∀ Δ ≤ s / M ^ κ,
      ∫ σ, distOneAt W ω Δ (graph W K C x s σ) (graph W K C (p ^ j * x) (p ^ j * s) ((W.frob ω ^ j)⁻¹ * σ)) ∂haar ≤ M⁻¹ := by
  classical
  obtain ⟨c, c3, h⟩ := h.staged
  obtain ⟨c', mert⟩ := exists_mertens
  filter_upwards [eventually_prec (max c c')] with κ prec Ω _ _ K p j M x s C two cost good lp big top hs sees cap height
  obtain ⟨η, ε, P'⟩ := prec M two
  have M0 : 0 < M := by linarith
  have P : Precision c M κ η ε := {P' with mul := fun l => P'.mul (l.trans (by gcongr; simp))}
  obtain ⟨p, rfl⟩ : ∃ q : Nat.Primes, q.val = p := ⟨⟨p, good.1⟩, rfl⟩
  obtain ⟨y, rfl⟩ : ∃ y, exp y = x := ⟨_, exp_log (lt_of_lt_of_le (by positivity) big)⟩
  obtain ⟨T⟩ := h Ω {q ∈ Iic ⌊exp (3 * M)⌋₊ | K.Good q} (fun _ h => (mem_filter.1 h).2) two cost
  have mem (q) (g : K.Good q) (l : log q ≤ 3 * M) : q ∈ {q ∈ Iic ⌊exp (3 * M)⌋₊ | K.Good q} ∧ ε * log q ≤ 1 :=
    ⟨mem_filter.2 ⟨mem_Iic.2 (Nat.le_floor (le_exp_of_log_le l)), g⟩, P.mul (by nlinarith)⟩
  have f := P.fine T c3 (mem _ good (by linarith)).1 lp
  have ε0 := P.pos
  have far : exp (-y) ≤ ε ^ 30 := (P.pow zero_le_one (by rw [exp_neg, one_div]; gcongr)).trans_eq (mul_one _)
  have m := mert K p ε y M two cost lp ε0 (by linarith [f.small]) (P'.mul (by gcongr; simp)) far
  have col : Coloured T.r C := fun σ τ e => by simpa using sees (σ * τ⁻¹) ((T.ker _).1 (by simp [e])) τ
  replace height (σ) : W.height (C σ) ≤ .ofReal (ε ^ 23 * s) := by grw [height, P.pow hs.le le_rfl, f.pow_le (a := 30) (b := 23)]
  obtain ⟨N, -, hN, -⟩ := (graph_curves T (ξ := log s + -y) f cap height (by
    grw [exp_add, exp_log hs, far]
    nlinarith [f.pow_lt (a := 30) (b := 29), f.pow_lt (a := 29) (b := 28), f.pow_lt (a := 28) (b := 24), pow_pos ε0 30])).exists_sections
    (M := 1) ε0 P.int.choose_spec
  have j0 : 0 ≤ j * logPrime p := mul_nonneg j.cast_nonneg (logPrime_pos p).le
  have ex := exp_log_add (p := p) (exp_pos y) j
  rw [log_exp] at ex
  rw [← ex, log_exp] at top
  have lp' : logPrime p ≤ M := lp
  have fam {z t} (l : y ≤ z) (r : z ≤ M) (e : t = log s + -y + z) :=
    graph_family T f col cap height (m.mono l) (fun q g l => mem q g (by linarith)) hN e
  have near {z} (l : y ≤ z) (t u) (u0 : 0 ≤ u) (u1 : u ≤ η) (σ) :
      dist₁ (graph W K C (exp (z + 0)) (exp (t + 0)) σ) (graph W K C (exp (z + u)) (exp (t + u)) σ) ≤ 16 * η := by
    rw [graph_eq, graph_eq, add_zero, add_zero]
    refine (((m.mono l).marked T f.small col σ).d1_mean (cap_graphMarks cap σ) ((m.mono (by linarith)).marked T f.small col σ)
      (exp_pos _) (exp_pos _)).trans ?_
    have := abs_exp_sub_one_le (x := u) (abs_le.2 ⟨by linarith, by linarith [P.half]⟩)
    rw [abs_of_nonneg u0] at this
    rw [← exp_sub, add_sub_cancel_left]
    linarith [(m.mono l).near f.small u0 (by linarith [P.half]), P.le]
  have ht := hN.ht.trans (ENNReal.ofReal_le_ofReal (f.height_le hs.le le_rfl le_rfl))
  refine (Stage.mostly_tight (H := 1) (Δ := ε ^ 7 * exp (log s)) f (by positivity) (ht.trans_eq (by rw [exp_log hs]; ring_nf))
    (by simp)).mono M0 (le_inv_of_le_inv₀ P.pos (by linarith [P.le, P.small])) id fun ω hω ti Δ hΔ => ?_
  have := (fam (t := log s) le_rfl (by linarith) (by ring)).scale T.col f (j := j) (fam (le_add_of_nonneg_right j0) top (by ring)) hω
    (by positivity) ti (by grw [ht, exp_log hs, f.pow_le (a := 20) (b := 11)]) (Δ := Δ)
    (by grw [P.pow hs.le hΔ, exp_log hs, f.pow_le (a := 30) (b := 7)]) P.η0 (by linarith [P.half])
    fun u u0 u1 σ => ⟨near le_rfl _ u u0 u1 σ, near (le_add_of_nonneg_right j0) _ u u0 u1 σ⟩
  simp only [add_zero, exp_log_add hs, exp_log hs, ex] at this
  refine this.trans ?_
  rw [show (2 * (21 * ε) + 98 * ε) * logPrime p / η = 140 * (ε * logPrime p / η) by ring]
  linarith [P.div lp', P.small, P.η0]

end ShtukaTheory.Scaling
