import Gln.GaussianModel.TensorProducts.Cycles.Wall.Basis
import Gln.GaussianModel.TensorProducts.Cycles.Wall.OneChart
import Gln.GaussianModel.TensorProducts.CutsAndConvexity.Rules

open Grand Grand.𝔸 Grand.Limit Finset GaussianTensorProducts.Theory
open GaussianTensorProducts.Window (admissibleWindowData₂ IsNear Patch span opens after)
open scoped RealInnerProductSpace
namespace GaussianTensorProducts

variable {I P ι : Type} {r : I → ℕ} [Fintype I] [Setting I r P] {R Q ε : ι → ℝ} {𝒯 : Theory R P} {n j : ℕ} {c : ι → P → Chain n} {x top E V W : ι → P → ℝ}
  {S T : ι → Set P} {X : ι → Loc P} {ψ : ι → Test (Fin n) ℝ}

namespace Cycle.Wall

theorem isLevel (s : 𝒯.Sharp c) {N : ι → ℕ} (l : ∀ i, N i ∣ 2) : 𝒯.IsLevel c N :=
  ⟨.of_le_const 2 fun i => by simpa using Nat.le_of_dvd two_pos (l i), fun i => ⟨ne_zero_of_dvd_ne_zero two_ne_zero (l i), fun p m =>
    let ⟨_, z⟩ := s.pos i p m; ((Ages.off z ⟨by simp, s.six i p m⟩).of_dvd ((l i).trans (by norm_num))).away.2⟩⟩

theorem off_two (s : 𝒯.Sharp c) {i p} (m : p ∈ 𝒯.good i) : Ages.Off (c i p) 2 :=
  let ⟨_, z⟩ := s.pos i p m; (Ages.off z ⟨by simp, s.six i p m⟩).of_dvd (by norm_num)

theorem isBoundedTestFamily_of_decay (s : 𝒯.Sharp c) (wide : ∀ i, big (R i) ≤ Q i) (l : ∀ i, (ψ i).level ∣ 2) (b : ∀ k, Bounded R fun i => (ψ i).gauge k)
    (d : ∀ k : ℕ, ∃ C, ∀ i u, (1 + ‖real u‖) ^ k * |ψ i u| ≤ C) : 𝒯.Probes c Q ψ := by
  refine ⟨isLevel s l, fun k => (b k).of_nonneg (fun _ => Test.seminorm_nonneg ..) fun _ => Test.seminorm_le_gauge .., ?_⟩
  refine (exists_negligible (Q := fun i δ => ∀ u, Q i ≤ (ψ i).level * ‖real u‖ + 1 → |ψ i u| ≤ δ) (fun _ _ _ l h u m => (h u m).trans l) fun k => ?_).imp
    fun _ => .imp_right And.right
  obtain ⟨C, h⟩ := d k
  refine ⟨2 ^ k * C, fun i u far => ?_⟩
  have pos := big_pos (R i)
  have : ((ψ i).level : ℝ) ≤ 2 := mod_cast Nat.le_of_dvd two_pos (l i)
  grw [le_div_iff₀' (by positivity), ← h i u, ← mul_assoc, ← mul_pow]
  gcongr; nlinarith [wide i, norm_nonneg (real u)]

theorem after_nonneg (h : 𝒯.IsCut c Q x) {i p} (m : p ∈ 𝒯.good i) {φ : Test (Fin n) ℝ} (a : ∫ u, φ u = 0) (b : ∀ ξ, 0 ≤ Test.mirror φ ξ) :
    0 ≤ after (c i p) (x i p) φ :=
  let ⟨_, _, _, k⟩ := h.clean; Window.after_nonneg (off_two h.sharp m).sharp (fun s l => (k i p m s l).1) a b

theorem good_after_of_isCut_of_probes (h : 𝒯.IsCut c Q x) (k : 𝒯.Probes c Q ψ) (b : ∀ k, Bounded R fun i => (ψ i).gauge k) : 𝒯.Good fun i p => after (c i p) (x i p) (ψ i) :=
  (Actual.unit (fun i => h.chains.unit i _) (h.chains.size b)).good.sub (h.good_before k)

theorem isAge (h : 𝒯.IsCut c Q x) (wide : ∀ i, 3 * n ≤ Q i) (s : 𝒯.Slim V) {u : Fin n → ℝ} (le : ∀ k, |u k| ≤ 2) {t : ι → P → Fin n → 𝔸}
    (H : ∀ i, ∀ p ∈ 𝒯.good i, 0 < V i p → Window.IsCut (c i p) (x i p) ∧ t i p ∈ (c i p).group 1 (x i p - V i p) ∧ finite (t i p) ∈ lattice (Fin n) 1 ∧
      real (t i p) ≠ 0 ∧ ∀ k, |real (t i p) k - u k| ≤ 1 / 8) : 𝒯.IsAge V x fun i p => opens (c i p) (x i p) (t i p) := by
  let d (v : Fin n → 𝔸) := dist (real v).ofLp u
  let φ (v : Fin n → 𝔸) := max (min 1 (2 - 8 * d v)) 0
  have near {v} (z : φ v ≠ 0) (k : Fin n) : |real v k - u k| ≤ 1 / 4 := (dist_le_pi_dist (real v).ofLp u k).trans (show d v ≤ _ by clear * - z; grind)
  have one {v} (z : ∀ k, |real v k - u k| ≤ 1 / 8) : φ v = 1 := by have : d v ≤ 1 / 8 := (dist_pi_le_iff (by simp)).2 z; clear * - this; grind
  have rough (i : ι) : IsRough 1 (Q i) 8 φ := by
    refine ⟨fun v => by clear * -; grind, fun z => (norm_le fun k => ?_).trans (wide i), fun {ε v w} a => ?_⟩
    · have a := near z k; have b := le k; clear * - a b; grind
    have b : |d v - d w| ≤ ε := (abs_dist_sub_le ..).trans ((dist_pi_le_iff a.nonneg).2 (close_apply a))
    exact le_trans (b := 8 * ε) (by clear * - b; grind) (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp 8]) a.nonneg)
  have k : 𝒯.Rough c Q fun _ => φ := ⟨_, _, isLevel h.sharp fun _ => one_dvd _, .const _, rough⟩
  have only {i p} (m : p ∈ 𝒯.good i) (z : 0 < V i p) : ∀ s < x i p, ∀ v ∈ (c i p).group 1 s, finite v ∈ lattice (Fin n) 1 → real v ≠ 0 → φ v ≠ 0 →
      real v = real (t i p) := fun s early v mem int _ ne => by
    obtain ⟨a, b, e, -, f⟩ := H i p m z
    refine sub_eq_zero.1 (a.clean (max_lt early (sub_lt_self _ z)) (sub_mem (FormsAsCovers.Tube.points_mono _ (le_max_left ..) ⟨_, mem, rfl, int⟩)
      (FormsAsCovers.Tube.points_mono _ (le_max_right ..) ⟨_, b, rfl, e⟩)) fun k => (abs_sub_le (real v k) (u k) (real (t i p) k)).trans ?_)
    rw [abs_sub_comm (u k)]; linarith [near ne k, f k]
  refine ⟨_, h.good_ages k, ?_, fun i p m => ⟨ages_nonneg fun _ => le_max_right .., fun z => ?_⟩⟩
  · simpa using (h.null_age (θ := fun _ _ => 1) k (.const 1) s fun i p m z =>
      let ⟨_, b, e, ne, f⟩ := H i p m z; ⟨_, sub_lt_self _ z, by simp, _, b, e, ne, (one f).symm, only m z⟩).2
  obtain ⟨a, b, e, ne, f⟩ := H i p m z
  obtain ⟨q, pos⟩ := h.sharp.pos i p m
  rw [(rough i).ages_eq pos ((off_two h.sharp m).of_dvd (one_dvd _)).away (a.atomic (sub_lt_self _ z)) b e (only m z), one f, one_mul]
  exact ite_eq_left ⟨ne, FormsAsCovers.Tube.points_mono _ (sub_le_self _ z.le) ⟨_, b, rfl, e⟩⟩

theorem isTailHalfBelow_closes (h : 𝒯.IsCut c Q x) (wide : ∀ i, big (R i) ≤ Q i) (small : ∀ i, ε i * big (R i) ^ 2 ≤ 2 * narrow n) (s : 𝒯.Slim V) {u} (centre : IsCentre u)
    {t : ι → P → Fin n → Fin n → 𝔸} (H : ∀ i, ∀ p ∈ 𝒯.good i, 0 < V i p → (admissibleWindowData₂ n).Deep (c i p) (x i p) (top i p) (ε i) j (t i p) ∧
      V i p ≤ (admissibleWindowData₂ n).depth (c i p) (x i p) (top i p) j ∧
        ∀ l : Fin n, l < j → t i p l ∈ (c i p).group 1 (x i p - V i p) ∧ ∀ k, |real (t i p l) k - u l k| ≤ 3 * narrow n) {a : Fin n} (lt : a < j) :
    𝒯.IsTailHalfBelow V x fun i p => (admissibleWindowData₂ n).closes (c i p) (x i p) j (t i p) a := by
  obtain ⟨ξ, diag, size, dual⟩ := centre.dual a
  obtain ⟨n1, n2, -, -⟩ := narrow_le n
  have n0 := narrow_pos n
  have k0 := (admissibleWindowData₂ n).ε_pos
  let W (i : ι) := skew n * big (R i)
  have large (i : ι) : big (R i) ≤ W i := le_mul_of_one_le_left (big_pos _).le (one_le_skew n)
  have two (i : ι) := (two_le_big _).trans (large i)
  have small (i : ι) : ε i * W i ^ 2 ≤ (admissibleWindowData₂ n).ε := by grw [mul_pow, mul_left_comm, small]; linarith
  have scale (i : ι) (C : ℝ) (k : ℕ) : C / W i ^ k ≤ |C| / big (R i) ^ k := by have := big_pos (R i); gcongr; exacts [le_abs_self _, large i]
  let ψ (i : ι) := (admissibleWindowData₂ n).probe j (W i) ξ
  let θ (i : ι) (p : P) := Window.theta j (t i p) (ψ i)
  have gauge (k : ℕ) : Bounded R fun i => (ψ i).gauge k := let ⟨C, h⟩ := (admissibleWindowData₂ n).gauge_windowTest_le k
    (((Bounded.const (skew n : ℝ)).mul Bounded.self.big).pow C).of_nonneg (fun _ => Test.gauge_nonneg ..) fun i =>
      h j _ ξ (two i) ((norm_le_sum ξ).trans (size.trans (le_mul_of_one_le_right (by simp) (one_le_big _))))
  have k : 𝒯.Probes c Q ψ := isBoundedTestFamily_of_decay h.sharp wide (fun i => ((admissibleWindowData₂ n).windowTest_spec j ξ (two i)).1.trans (one_dvd _)) gauge fun k =>
    ((admissibleWindowData₂ n).windowTest_decay k).imp fun C h i v => le_trans (by have := two i; gcongr ?_ ^ _ * _; exact le_add_of_nonneg_right (by positivity)) (h j _ ξ v a (two i))
  have close {i p} (m : p ∈ 𝒯.good i) (z : 0 < V i p) (l : Fin n) (lt : l < j) : |⟪ξ, real (t i p l)⟫ - if l = a then 1 else 0| ≤ (admissibleWindowData₂ n).ε := by
    rw [← dual, PiLp.inner_apply, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g := fun k => |ξ k| * (3 * narrow n)) fun k _ => ?_).trans (by grw [← sum_mul, size]; linarith))
    grw [← ((H i p m z).2.2 l lt).2 k, ← abs_mul, mul_sub]; simp [mul_comm]
  have one {i p} (m : p ∈ 𝒯.good i) (z : 0 < V i p) : 1 ≤ θ i p := (((admissibleWindowData₂ n).half 0).choose_spec (H i p m z).1 (two i) (small i) lt (close m z)).1
  obtain ⟨δ, d, pos, tiny⟩ := exists_negligible (R := R) (Q := fun i δ => ∀ p ∈ 𝒯.good i, 0 < V i p → ∀ s < x i p, ∀ v, real v ∈ points (c i p) s →
      real v ∉ span j (t i p) → (1 + ‖real v‖) ^ (n + 2) * |ψ i v| ≤ δ) (fun _ _ _ l h p m z s e v a b => (h p m z s e v a b).trans l) fun k =>
    let ⟨C, _, h⟩ := exists_testObject_le n k; ⟨_, fun i p m z s e v a b => (h ξ v (H i p m z).1 (two i) (small i) e a b).trans (scale ..)⟩
  have old : ∀ i, ∀ p ∈ 𝒯.good i, 0 < V i p → ∃ s < x i p, V i p ≤ 1 * (x i p - s) ∧ |θ i p - (c i p).mass 1 s (ψ i)| ≤ δ i * (2 * 5 ^ n) ∧
      ∀ s' < x i p, ∀ v ∈ (c i p).group 1 s', δ i * (2 * 5 ^ n) < |ψ i v| → (ψ i).level • real v ∈ points (c i p) s := fun i p m z => by
    obtain ⟨deep, -, mem⟩ := H i p m z
    have sub := span_le fun l lt => ⟨_, (mem l lt).1, rfl, (deep.patch l lt).1.int⟩
    have level : (ψ i).level = 1 := Nat.dvd_one.1 ((admissibleWindowData₂ n).windowTest_spec j ξ (two i)).1
    have early := sub_lt_self (x i p) z
    refine ⟨_, early, by simp, abs_theta_sub_le (off_two h.sharp m).sharp deep.cut level early sub (pos i).le (tiny i p m z _ early), fun s e v mem lt => ?_⟩
    have lt := (le_mul_of_one_le_right (pos i).le (one_le_mul_of_one_le_of_one_le one_le_two (one_le_pow₀ (by simp)))).trans_lt lt
    rw [level, one_smul]
    refine sub (by_contra fun out => lt.not_ge (le_trans (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (by simp))) (tiny i p m z s e v ⟨_, mem, rfl, ?_⟩ out)))
    simpa [level] using (ψ i).hasLevel.2 (abs_pos.1 ((pos i).trans lt))
  obtain ⟨label, null⟩ := h.null_before k (.const 1) (d.mul_bounded (.const _)) s old
  obtain ⟨η, e, -, half⟩ := exists_negligible (R := R) (Q := fun i δ => ∀ p ∈ 𝒯.good i, 0 < V i p →
      |min (V i p) (after (c i p) (x i p) (ψ i) / θ i p) - min (V i p) ((admissibleWindowData₂ n).closes (c i p) (x i p) j (t i p) a)| ≤ δ * V i p)
    (fun _ _ _ l h p m z => by grw [h p m z, l]) fun k => by
      obtain ⟨C, h⟩ := (admissibleWindowData₂ n).half k
      refine ⟨|C|, fun i p m z => ?_⟩
      have pos := one_pos.trans_le (one m z)
      grw [← scale, ← (h (H i p m z).1 (two i) (small i) lt (close m z)).2 _ ⟨z.le, (H i p m z).2.1⟩]
      refine (le_mul_of_one_le_left (abs_nonneg _) ((one m z).trans (le_abs_self _))).trans_eq ?_
      rw [← abs_mul, mul_sub, mul_min_of_nonneg _ _ pos.le, mul_div_cancel₀ _ pos.ne']
  refine ⟨_, θ, η, good_after_of_isCut_of_probes h k gauge, label, (h.label_inv k (.const 1) (d.mul_bounded (.const _)) s old).congr fun i p m z => by rw [max_eq_right (one m z)],
    (((Null.unit (fun i => h.chains.unit i _) (h.chains.size gauge)).mul (.cut s)).sub null).congr fun i => by simp only [after, divisor_sub₂]; ring, e, fun i p m =>
    ⟨after_nonneg h m ((admissibleWindowData₂ n).integral_testFunction (two i) lt (by norm_num [diag])) ((admissibleWindowData₂ n).windowTest_spec j ξ (two i)).2,
      fun z => ⟨one_pos.trans_le (one m z), (admissibleWindowData₂ n).closes_nonneg .., half i p m z⟩⟩⟩

theorem le_narrow {ε r : ℝ} (h : ε * big r ^ 2 ≤ narrow n) : ε ≤ narrow n :=
  ((le_div_iff₀ (pow_pos (big_pos r) 2)).2 h).trans (div_le_self (narrow_pos n).le (one_le_pow₀ (one_le_big r)))

theorem cover (h : 𝒯.Layer c Q ε x top j E) (w : 𝒯.Slim W) (le : ∀ i p, W i p ≤ E i p) (test : ∀ {ϑ}, 𝒯.Slim ϑ → 𝒯.IsTest ϑ X)
    (H : ∀ (V) (t : ι → P → Fin n → Fin n → 𝔸), 𝒯.Slim V →
      (∀ i, ∀ p ∈ 𝒯.good i, 0 < V i p → V i p ≤ W i p ∧ ∃ ε ≤ 2 * narrow n, (admissibleWindowData₂ n).Deep (c i p) (x i p) (top i p) ε j (t i p)) →
      (∀ l ∈ ({l : Fin n | l < j} : Finset _), 𝒯.IsAge V x fun i p => opens (c i p) (x i p) (t i p l)) →
      (∀ l ∈ ({l : Fin n | l < j} : Finset _), 𝒯.IsTailHalfBelow V x fun i p => (admissibleWindowData₂ n).closes (c i p) (x i p) j (t i p) l) → 𝒯.NullOff T fun i => cut (V i) * X i) :
    𝒯.NullOff T fun i => cut (W i) * X i := by
  obtain ⟨-, -, n1, n2⟩ := narrow_le n
  have n0 := narrow_pos n
  let η (i : ι) := narrow n / big (R i) ^ 2
  have pos (i : ι) : 0 < η i := div_pos n0 (pow_pos (big_pos _) 2)
  have eq (i : ι) : η i * big (R i) ^ 2 = narrow n := div_mul_cancel₀ _ (pow_pos (big_pos _) 2).ne'
  have small (i : ι) := le_narrow (eq i).le
  have blur (i : ι) : Real.exp (-(η i)⁻¹) + 0 ≤ η i := by
    rw [add_zero, Real.exp_neg]; exact inv_le_of_inv_le₀ (pos i) (by linarith [Real.add_one_le_exp (η i)⁻¹])
  let A (u : Fin n → Fin n → ℝ) (i : ι) (l : Fin n) (v : Fin n → 𝔸) :=
    ∃ t, Close 2 0 v t ∧ IsNear (η i) l t ∧ (∀ k < l, |real t k| ≤ 3 / 2) ∧ ∀ k, |real t k - u l k| ≤ 2 * narrow n
  have chart {u} (centre : IsCentre u) : ∃ V, 𝒯.Slim V ∧ (𝒯.NullOff T fun i => cut (V i) * X i) ∧
      ∀ i, ∀ p ∈ 𝒯.good i, (∀ l : Fin n, l < j → ∃ v ∈ (c i p).group 1 (x i p - W i p), A u i l v) → W i p ≤ V i p := by
    let e := (Fintype.equivFin {l : Fin n // l < j}).symm
    obtain ⟨V, s, spec⟩ := h.isCut.exists_detector (fun i => {v | ∀ a, A u i (e a) (v a)}) (isLevel h.isCut.sharp fun _ => dvd_rfl)
      (B := fun i => (η i)⁻¹) (by simp only [η, inv_div]; bounded) w fun i v m a => by
        obtain ⟨t, x, y, z, -⟩ := m a
        have near := near_close y z (by linarith [small i]) (x.mono (pos i).le)
        exact ⟨near.int, (near_spec near (by linarith [small i])).imp_right fun _ => by linarith [h.wide i, one_le_big (R i)]⟩
    have (i : ι) (p : P) (l : Fin n) (m : p ∈ 𝒯.good i) (z : 0 < V i p) (lt : l < j) :
        ∃ v, v ∈ (c i p).group 1 (x i p - V i p) ∧ IsNear (2 * η i) l v ∧ ∀ k, |real v k - u l k| ≤ 3 * narrow n := by
      obtain ⟨v, a, b⟩ := (spec i p m).2.2 z
      obtain ⟨w, mem, close⟩ := b (e.symm ⟨l, lt⟩)
      obtain ⟨t, x, y, z, d⟩ := e.apply_symm_apply _ ▸ a (e.symm ⟨l, lt⟩)
      have close := (close.trans x).mono (blur i)
      exact ⟨w, mem, near_close y z (by linarith [small i]) close, fun k => (abs_sub_le _ (real t k) _).trans (by linarith [close_apply close k, d k, small i])⟩
    choose! t mem near close using this
    have held {i p} (m : p ∈ 𝒯.good i) (z : 0 < V i p) :
        (admissibleWindowData₂ n).Deep (c i p) (x i p) (top i p) (2 * η i) j (t i p) ∧ V i p ≤ (admissibleWindowData₂ n).depth (c i p) (x i p) (top i p) j :=
      have le := (spec i p m).1.trans (le i p)
      let ⟨a, _, d, _⟩ := h.held i p m (z.trans_le le)
      ⟨⟨d.legs, d.cut, fun l lt => ⟨near i p l m z lt, _, sub_lt_self _ z, mem i p l m z lt⟩, d.rank, by linarith [pos i], by linarith [small i], d.pos⟩, le.trans a⟩
    refine ⟨V, s, H V t s (fun i p m z => ⟨(spec i p m).1, _, by linarith [small i], (held m z).1⟩) (fun l lt => ?_) fun l lt => ?_, fun i p m k => ?_⟩
    · replace lt : l < j := by simpa using lt
      exact isAge h.isCut (fun i => by linarith [h.wide i, big_pos (R i)]) s (centre.le l) fun i p m z => ⟨(held m z).1.cut, mem i p l m z lt,
        (near i p l m z lt).int, (near_spec (near i p l m z lt) (by linarith [small i])).1, fun k => (close i p l m z lt k).trans (by linarith)⟩
    · exact isTailHalfBelow_closes (ε := fun i => 2 * η i) h.isCut (fun i => (le_add_of_nonneg_left (by simp)).trans (h.wide i)) (fun i => by rw [mul_assoc, eq]) s centre
        (fun i p m z => ⟨(held m z).1, (held m z).2, fun l lt => ⟨mem i p l m z lt, close i p l m z lt⟩⟩) (by simpa using lt)
    choose v a b using fun a => k _ (e a).2
    simpa using (spec i p m).2.1 _ v b a
  obtain ⟨s, centres, covers⟩ := exists_centres n
  obtain ⟨V, v, off, ge⟩ : ∃ V, 𝒯.Slim V ∧ (𝒯.NullOff T fun i => cut (V i) * X i) ∧
      ∀ u ∈ s, ∀ i, ∀ p ∈ 𝒯.good i, (∀ l : Fin n, l < j → ∃ v ∈ (c i p).group 1 (x i p - W i p), A u i l v) → W i p ≤ V i p := by
    clear covers
    induction s using Finset.cons_induction with
    | empty => exact ⟨_, .zero, by simpa using NullOff.zero, by simp⟩
    | cons u s _ ih =>
      rw [forall_mem_cons] at centres
      obtain ⟨U, a, b, d⟩ := chart centres.1
      obtain ⟨V, a', b', d'⟩ := ih centres.2
      exact ⟨_, a.add a', (test (a.add a')).off_add a a' b b' .refl, (forall_mem_cons ..).2
        ⟨fun i p m k => le_add_of_le_of_nonneg (d i p m k) (a'.nonneg i p m), fun u x i p m k => le_add_of_nonneg_of_le (a.nonneg i p m) (d' u x i p m k)⟩⟩
  refine (test w).off v off (Below.refl.of_le fun i p m => ?_)
  obtain e | z := (w.nonneg i p m).eq_or_lt
  · simpa [← e] using v.nonneg i p m
  obtain ⟨-, t, d, k⟩ := h.held i p m (z.trans_le (le i p))
  obtain ⟨u, mem, close⟩ := covers (le_narrow (h.small i)) fun l lt => (d.patch l lt).1
  refine (abs_of_pos z).trans_le (ge u mem i p m fun l lt => ?_)
  obtain ⟨near, s, early, mem⟩ := d.patch l lt
  have ne := (near_spec near (by linarith [le_narrow (h.small i)])).1
  exact ⟨_, (located_mem ne ((FormsAsCovers.Tube.mem_points_iff ne ⟨_, mem, rfl, near.int⟩).2 (le_sub_comm.1 ((le i p).trans (k l lt).1)))).2, _,
    (off_two h.isCut.sharp m).located (d.cut.atomic early) mem near.int ne, near_mono near ((le_div_iff₀ (pow_pos (big_pos _) 2)).2 (h.small i)), (k l lt).2, close l lt⟩

theorem of_rank (h : 𝒯.Layer c Q ε x top j E) (w : 𝒯.Slim W) (le : ∀ i p, W i p ≤ E i p) (t : 𝒯.Tame X)
    (H : #{l : Fin n | l < j} = j → 𝒯.NullOff T fun i => cut (W i) * X i) : 𝒯.NullOff T fun i => cut (W i) * X i := by
  by_cases k : j ≤ n
  · exact H (by simpa [Fin.card_filter_val_lt])
  exact (((Lives.cut w).null fun i p m z => let ⟨_, _, d, _⟩ := h.held i p m (lt_of_lt_of_le z (le i p)); k d.rank).mul t).off

end Cycle.Wall

namespace Theory
open GaussianTensorProducts.Cycle.Wall

theorem IsCut.isCuttingDivisor_depth (h : 𝒯.IsCut c Q x) (wide : ∀ i, big (R i) ≤ Q i) (s : 𝒯.Slim top) (j) :
    𝒯.Slim fun i p => (admissibleWindowData₂ n).depth (c i p) (x i p) (top i p) j := by
  by_cases lt : j < n
  · have k {φ : Test (Fin n) ℝ} (a : φ.level ∣ 2 ∧ ∫ u, φ u = 0 ∧ ∀ ξ, 0 ≤ Test.mirror φ ξ) := (h.isCuttingDivisor_depth wide s (j + 1)).min_good
      (good_after_of_isCut_of_probes h (isBoundedTestFamily_of_decay h.sharp wide (fun _ => a.1) (fun _ => .const _) fun k => ⟨_, fun _ => φ.le_seminorm k⟩) fun _ => .const _)
      fun _ _ m => after_nonneg h m a.2.1 a.2.2
    have a := k ((admissibleWindowData₂ n).meanZeroTest_spec j)
    have b := k ((admissibleWindowData₂ n).unborn_spec j)
    exact (Slim.posPart (a.good.sub b.good) (a.vertical.sub b.vertical)).congr fun _ _ _ => ((admissibleWindowData₂ n).depth_of_lt lt).symm
  exact s.congr fun _ _ _ => ((admissibleWindowData₂ n).depth_of_le (not_lt.1 lt)).symm
termination_by n - j

theorem Layer.null_stop (h : 𝒯.Layer c Q ε x top j E) : 𝒯.Null fun i => cut (E i) * dv (x i) ^ j :=
  have g := h.isCut.good
  (of_rank (T := fun _ => ∅) h h.slim (fun _ _ => le_rfl) ((Tame.dv g).pow j) fun e => cover h h.slim (fun _ _ => le_rfl) (fun s => (IsTest.dv s g).pow j)
    fun _ _ v deep _ late => (v.off_stop g late fun i p m _ z => let ⟨_, _, _, d⟩ := deep i p m z; by simpa using (admissibleWindowData₂ n).exists_closes d).congr
      fun _ => by rw [e]).null fun _ _ _ => id

theorem Layer.null_wall (h : 𝒯.Layer c Q ε x top j E) (s : 𝒯.Slim V) (l : 𝒯.Lives S X) (exact : ∀ i, ∀ p ∈ 𝒯.good i, p ∈ S i → 0 < E i p → E i p < 2 * V i p →
      2 * V i p ≤ (admissibleWindowData₂ n).depth (c i p) (x i p) (top i p) j ∧
        ∃ t, Patch (c i p) (x i p) (ε i) j t ∧ ∃ l : Fin n, l < j ∧ opens (c i p) (x i p) (t l) ≤ E i p) :
    𝒯.Null fun i => X i * cut (fun p => min (E i p) (max (2 * V i p - E i p) 0)) * Cycle.theta (dv (x i)) (dv (x i) - dv (E i)) j := by
  have g := h.isCut.good
  have se := h.slim
  have w : 𝒯.Slim fun i p => min (E i p) (max (2 * V i p - E i p) 0) := by tame
  refine NullOff.beside (of_rank h w (by simp) (by tame) fun e => cover h w (by simp) (by tame) fun U t u deep age late =>
    (u.off_wall g se age late fun i p m mem z => ?_).congr fun _ => by rw [e]) l
  obtain ⟨le, η, thin, d⟩ := deep i p m z
  obtain ⟨pos, room⟩ : 0 < E i p ∧ E i p + U i p ≤ 2 * V i p := by clear * - le z; grind
  obtain ⟨deep, t', patch, k, lt, young⟩ := exact i p m (not_not.1 mem) pos (by linarith)
  obtain ⟨-, t₀, d₀, old⟩ := h.held i p m pos
  have small : ε i ≤ 2 * Cycle.narrow n := by linarith [le_narrow (h.small i), Cycle.narrow_pos n]
  have ge (l : Fin n) (lt : l < j) : E i p ≤ opens (c i p) (x i p) (t i p l) := let ⟨k, a, b⟩ := exists_opens_le d₀ small d.patch thin lt; (old k a).1.trans b
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨ge, (exists_opens_le d thin patch small lt).imp fun k a => ⟨a.1, (a.2.trans young).antisymm (ge k a.1)⟩, (admissibleWindowData₂ n).exists_closes d,
    fun k a b => (admissibleWindowData₂ n).twice d a (by linarith)⟩

end GaussianTensorProducts.Theory
