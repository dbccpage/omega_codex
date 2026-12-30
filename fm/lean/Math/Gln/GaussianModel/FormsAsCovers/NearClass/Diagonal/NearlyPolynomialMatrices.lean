import Gln.GaussianModel.FormsAsCovers.NearClass.Diagonal.SymmetricCells

noncomputable section
namespace FormsAsCovers.Near.Diagonal
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Filter Grand Grand.Variety
variable {K F G : Type} [OpField K] [OpField F] [Consts K F] {η δ ε : ℝ} {s u y : F}

section General
variable [AddCommGroup G] [PartialOrder G] {C : Cells K F G} {t v w d d' : G}

namespace Into

theorem mono (h : Into C η u t v) (l : η ≤ δ) : Into C δ u t v := h.imp fun _ k => k.mono l

theorem le (h : Into C η u t v) (e : C.V w * C.V v = C.V v) : Into C η u t w :=
  let ⟨γ, k⟩ := h; ⟨C.V v * γ, k.of (by rw [mul_assoc C.e, ← map_mul, ← mul_assoc (C.V w), e]; simp [mul_assoc])⟩

theorem const {a : K} (o : Lies C.Sᶜ a) : Into C 0 (emb K F a) v v :=
  ⟨a, Low.zero.of (by rw [fn_emb, comm (x := pad C v) (T := C.S) (by sited) (lies_cs o), sub_self])⟩

theorem one : Into C 0 1 v v := by simpa using const (C := C) (v := v) lies_one

theorem add (h : Into C η u t v) (k : Into C δ s t v) : Into C (η + δ) (u + s) t v :=
  let ⟨a, h⟩ := h; let ⟨b, k⟩ := k; ⟨a + b, (h.add k).of (by simp only [map_add]; noncomm_ring)⟩

theorem mul (h : Into C η u v w) (k : Into C δ s t v) : Into C (η + δ) (u * s) t w :=
  let ⟨a, h⟩ := h; let ⟨b, k⟩ := k; ⟨a * b, ((h.right b).add (k.left (fn C u))).of (by simp only [map_mul]; noncomm_ring)⟩

theorem of_rank (h : Even C) (o : Lies C.Sᶜ s) : Into C ‖s‖ s t v := ⟨0, ((h.low_fn o).right (C.V t)).of (by simp [mul_assoc])⟩

theorem of_most {a b : K} (k : Low C η (fn C u * pad C t * cs C a - pad C v * cs C b)) : Into C (η + (‖C.V t‖ - ‖C.V t * a‖)) u t v :=
  let ⟨d, f⟩ := exists_fill (C.V t) a
  ⟨b * d, ((k.right d).add (.const (fn C u * C.e) (C.V t - C.V t * a * d))).of (by simp only [map_mul, map_sub, pad]; noncomm_ring)⟩

theorem inv (h : Even C) (k : Into C η s v v) (e : u * s = 1) : Into C (2 * η) u v v := by
  obtain ⟨a, k⟩ := k
  replace k := k.left (fn C u)
  rw [mul_sub, ← mul_assoc, ← map_mul, e, map_one, one_mul] at k
  have := h.le_of_low (a := C.V v) ((k.add (.const (fn C u * C.e) (C.V v * a))).of (by simp [mul_assoc]) le_rfl)
  exact (of_most (a := a) (b := 1) (k.symm.of (by simp [mul_assoc]) le_rfl)).mono (by linarith)

end Into

variable (C) in
def IsPoly (η : ℝ) (s : F) (d : G) : Prop := ∀ w, 0 ≤ w → w + d ≤ C.top → Into C η s w (w + d)

variable [IsOrderedAddMonoid G]

theorem IsPoly.mul (h : IsPoly C η u d) (k : IsPoly C δ s d') (p : 0 ≤ d) (q : 0 ≤ d') : IsPoly C (η + δ) (u * s) (d' + d) := fun w z l => by
  rw [← add_assoc] at l ⊢
  exact (h _ (add_nonneg z q) l).mul (k w z ((le_add_of_nonneg_right p).trans l))

theorem Seed.acts (h : Seed C) (k : IsPoly C η s d) (p : 0 ≤ d) (o : Lies (C.S ∪ C.g '' C.S)ᶜ s) : ∃ γ, C.Acts (2 * η) s γ d := by
  have off := first_off (C := C)
  by_cases l : d ≤ C.top
  swap
  · exact ⟨1, p, o, lies_one, fun z k => (l ((le_add_of_nonneg_left z).trans k)).elim, fun z k => (l ((le_add_of_nonneg_left z).trans k)).elim⟩
  obtain ⟨γ, oγ, m⟩ := (k _ (sub_nonneg.2 l) (by simp)).off (C.countable.image C.g) off (o.mono (by simp))
  have near {w} (l : w + d ≤ C.top) : Low C η (C.e * cs C (C.V C.top * γ * C.V w) - fn C s * pad C w) := (m.symm.right (C.V w)).of <| by
    simp only [sub_mul, pad, mul_assoc, ← map_mul, h.nested (le_sub_iff_add_le.2 l), sub_add_cancel]
  refine ⟨C.V C.top * γ, p, o, by sited, fun {w} z l => ?_, fun _ l => ((near l).of (by ext; simp [sub_mul, mul_assoc]) (by linarith [m.nonneg])).small⟩
  obtain ⟨c, k⟩ := k w z l
  have := h.le_of_low (a := C.V C.top * γ * C.V w - C.V (w + d) * c) (((near l).trans k).of (by simp [mul_sub, mul_assoc]) le_rfl)
  refine le_trans (le_of_eq ?_) (((rank_mul_le_right (1 - C.V (w + d)) _).trans this).trans (by linarith))
  rw [mul_sub]; simp [← mul_assoc, sub_mul, C.idem_V]

end General

variable (C : Cells K F ℝ) {c v w : ℝ}

def Lowers (ε c : ℝ) (y : F) : Prop := ∃ N : K → K → Prop, (∀ ⦃a b⦄ x, N a b → N (a * x) (b * x)) ∧
  (∀ ⦃a b⦄, N a b → Low C ε (fn C y * (C.e * cs C a) - C.e * cs C b)) ∧
  (∀ v ≤ 1, ∃ a b, N a b ∧ C.V v * a = a ∧ C.V v * b = b ∧ v - c - ε ≤ ‖a‖) ∧
  ∀ v ≤ 1, ∀ ⦃a b⦄, N a b → C.V v * a = a → C.V v * b = b → ‖(1 - C.V (v - c)) * b‖ ≤ ε

structure Leg : Prop extends Even C where
  top : C.top = 1 / 2
  rank (v : ℝ) : ‖C.V v‖ = max (min v 1) 0
  nested {v w : ℝ} : v ≤ w → C.V w * C.V v = C.V v
  base {t} : 0 < t → ∀ᶠ i in C.thin, C.V t * C.p i = C.p i
  count {v w η : ℝ} : 0 < v → v ≤ 1 → 0 < w → w ≤ 1 → 0 < η → ∀ᶠ i in C.thin, ∃ q : K, (Lies (C.S ∪ C.g '' C.S) q ∧ ∃ a, C.g • q = a * q) ∧
    (∀ δ > 0, Low C δ (times C i - times C i * cs C q)) ∧ ‖q * C.pairs v w‖ ≤ (v + w + η) * ‖C.p i‖
  units {c : ℚ} {ε : ℝ} : 0 < c → (c : ℝ) ≤ 1 → 0 < ε → ∃ y : Fˣ, Lies C.Sᶜ y.1 ∧ Lowers C ε c y

theorem Lowers.mono {C : Cells K F ℝ} (h : Lowers C ε c y) (l : ε ≤ δ) : Lowers C δ c y := h.imp fun _ k => ⟨k.1, fun _ _ n => (k.2.1 n).mono l,
  fun v m => let ⟨a, b, n, x, y, r⟩ := k.2.2.1 v m; ⟨a, b, n, x, y, by linarith⟩, fun v m _ _ n x y => (k.2.2.2 v m n x y).trans l⟩

theorem lies_inv {T} {y : Fˣ} (h : Lies T y.1) : Lies T (y⁻¹).1 :=
  h.of fun g e => Units.eq_inv_of_mul_eq_one_left (by rw [← e, ← smul_mul']; simp)

namespace Leg
variable {C} (h : Leg C)
include h

theorem rank_eq (p : 0 ≤ v) (l : v ≤ 1) : ‖C.V v‖ = v := by rw [h.rank, min_eq_left l, max_eq_left p]

theorem ne_zero : C.V v ≠ 0 ↔ 0 < v := by simp [← norm_pos_iff, h.rank]

theorem rank_layer (l : v ≤ w) : ‖(1 - C.V v) * C.V w‖ ≤ w - v := by rw [rank_one_sub_mul (C.idem_V v) (h.nested l), h.rank, h.rank]; grind

theorem isPoly (k : Lowers C ε 0 y) : IsPoly C (2 * ε) y 0 := fun w z l => by
  obtain ⟨N, -, low, big, -⟩ := k
  replace l : w ≤ 1 := by linarith [h.top]
  obtain ⟨a, b, n, ea, eb, r⟩ := big w l
  rw [add_zero]
  exact (Into.of_most (a := a) (b := b) ((low n).of (by simp only [pad, mul_assoc, ← map_mul, ea, eb]) le_rfl)).mono (by rw [ea, h.rank_eq z l]; linarith)

theorem raises (k : Lowers C ε c y) (e : u * y = 1) (p : 0 ≤ c) (z : 0 ≤ w) (l : w + c ≤ 1) : Into C (6 * ε) u w (w + c) ∧
    ∃ γ γ', Low C (6 * ε) (pad C (w + c) - pad C (max c w) * cs C γ' - fn C u * pad C w * cs C γ) := by
  obtain ⟨N, mul, low, big, layer⟩ := k
  replace low {a b} (n : N a b) : Low C ε (C.e * cs C a - fn C u * C.e * cs C b) :=
    ((low n).left (fn C u)).of (by rw [mul_sub, ← mul_assoc _ (fn C y), ← map_mul, e]; simp [mul_assoc])
  have le {a b} (n : N a b) : ‖a‖ ≤ ε + ‖b‖ := h.le_of_low (((low n).add (.const (fn C u * C.e) b)).of (by simp))
  have split (x b : K) : ‖b‖ ≤ ‖x * b‖ + ‖(1 - x) * b‖ := le_trans (by simp [sub_mul]) (norm_add_le ..)
  obtain ⟨a, b, n, ea, eb, r⟩ := big _ l
  have near := layer _ l n ea eb
  rw [add_sub_cancel_right] at near r
  have main : Low C (2 * ε) (C.e * cs C a - fn C u * pad C w * cs C b) :=
    ((low n).add (.const (fn C u * C.e) ((1 - C.V w) * b))).of (by simp only [map_mul, map_sub, map_one, pad]; noncomm_ring)
  constructor
  · refine (Into.of_most (a := b) (b := a) (main.symm.of (by simp only [pad, mul_assoc, ← map_mul, ea]) le_rfl)).mono ?_
    linarith [h.rank_eq z (by linarith), split (C.V w) b, le n, (low n).nonneg]
  have top : max c w ≤ w + c := max_le (by linarith) (by linarith)
  have dim := h.rank_eq (v := max c w - c) (by simp) (by linarith)
  have nest := h.nested (le_max_right c w)
  generalize max c w = m at *
  obtain ⟨x, rx, kx⟩ := exists_kernel ((1 - C.V m) * a)
  generalize x * _ = x at *
  obtain ⟨x', rx', kx'⟩ := exists_kernel ((1 - C.V w) * b * (1 - x))
  replace rx' := rx'.trans_le ((rank_mul_le_left ..).trans near)
  generalize x' * _ = x' at *
  have n' := mul (1 - x') (mul (1 - x) n)
  simp only [mul_assoc, one_sub_mul (C.V _), sub_eq_zero] at kx kx'
  have few := layer m (top.trans l) n' (by rw [← mul_assoc]; congr 1; rwa [sub_mul, sub_eq_zero, mul_assoc, eq_comm] at kx) (by
    have : b * (1 - x) * (1 - x') = C.V w * (b * (1 - x) * (1 - x')) := by simpa only [sub_mul b, sub_eq_zero, mul_assoc] using kx'
    rw [this, ← mul_assoc, nest])
  have cut (a x : K) : ‖a‖ ≤ ‖a * (1 - x)‖ + ‖x‖ := by grw [← rank_mul_le_right a x, ← norm_add_le]; simp [mul_sub]
  obtain ⟨d, fill⟩ := exists_fill ((1 - C.V m) * C.V (w + c)) a
  rw [mul_assoc _ _ a, ea] at fill
  refine ⟨b * d, C.V (w + c) - a * d, ((main.right d).add (.const C.e ((1 - C.V m) * C.V (w + c) - (1 - C.V m) * a * d))).of ?_ ?_⟩
  · simp only [map_mul, map_sub, map_one, pad]; noncomm_ring
  · linarith [h.rank_layer top, cut a x, cut (a * (1 - x)) x', le n', (split (C.V (m - c)) _).trans (add_le_add (rank_mul_le_left ..) few)]

theorem isPoly_inv (k : Lowers C ε c y) (e : u * y = 1) (p : 0 ≤ c) : IsPoly C (6 * ε) u c := fun _ z l => (h.raises k e p z (by linarith [h.top])).1

def _root_.FormsAsCovers.Near.Diagonal.HasUnits (C : Cells K F ℝ) (Q : F → Prop) (v : ℝ) : Prop :=
  Q 1 ∧ ∀ ⦃c : ℚ⦄ ⦃ε⦄, 0 < c → c ≤ v → 0 < ε → ∃ y : Fˣ, Lies C.Sᶜ y.1 ∧ Lowers C ε c y ∧ Q (y⁻¹).1

theorem spans {a : ℚ} {Q} (units : HasUnits C Q v) (p : 0 < a) (aw : a ≤ w) (l : v + w ≤ 1) (q : 0 < ε) (n : ℕ) (k : n * a ≤ v) :
    Spans C (n + 1) (n * (6 * ε)) Q (n * a) w := by
  have a0 : (0 : ℝ) < a := mod_cast p
  rw [Spans, add_comm _ w]
  induction n with
  | zero => exact ⟨1, 1, fun _ => ⟨lies_one, units.1⟩, Low.zero.of (by simp) (by simp)⟩
  | succ n ih =>
    obtain ⟨y, o, low, kind⟩ := units.2 (c := (n + 1) * a) (by positivity) (by simpa using k) q
    push_cast at k low ⊢
    obtain ⟨u, γ, into, ih⟩ := ih (by linarith)
    obtain ⟨b, b', step⟩ := (h.raises (w := w) low y.inv_mul (by positivity) (by linarith) (by linarith)).2
    have nest := h.nested (v := max ((n + 1) * a) w) (w := w + n * a) (max_le (by linarith) (by simp; positivity))
    generalize max _ w = m at *
    refine ⟨Fin.cons (y⁻¹).1 u, Fin.cons b (γ · * (C.V m * b')), Fin.cases ⟨lies_inv o, kind⟩ into, (step.add (ih.right (C.V m * b'))).of ?_⟩
    rw [sub_mul, mul_assoc C.e _ (cs C (_ * b')), ← map_mul, ← mul_assoc _ _ b', nest, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Finset.sum_mul, map_mul, mul_assoc]; abel

theorem exists_spans (a : 0 < v) (b : 0 < w) (l : v + w ≤ 1) (p : 0 < η) : ∃ n, ∃ r ∈ Set.Ioo 0 v, ∀ ⦃Q⦄, HasUnits C Q r → Spans C n η Q v w := by
  obtain ⟨r, lo, hi⟩ := exists_rat_btwn (max_lt a (sub_lt_self v (half_pos p)))
  obtain ⟨r0, lo⟩ := max_lt_iff.1 lo
  obtain ⟨n, fine, n0⟩ := (((tendsto_const_div_atTop_nhds_zero_nat (r : ℝ)).eventually_le_const b).and (eventually_gt_atTop 0)).exists
  have total : n * ((r / n : ℚ) : ℝ) = r := by push_cast; field_simp
  obtain ⟨θ, θ0, small⟩ := exists_pos_mul_lt (half_pos p) (n * 6)
  refine ⟨n + 1, r, ⟨r0, hi⟩, fun Q units => ?_⟩
  obtain ⟨u, γ, into, k⟩ := h.spans (a := r / n) (w := w) units (div_pos (mod_cast r0) (by positivity)) (by simpa) (by linarith) θ0 n total.le
  rw [total] at k
  refine ⟨u, (γ · * C.V (v + w)), into,
    ((k.right (C.V (v + w))).add (.const C.e ((1 - C.V (r + w)) * C.V (v + w)))).of ?_ (by linarith [h.rank_layer (show r + w ≤ v + w by linarith)])⟩
  simp only [sub_mul, Finset.sum_mul, map_mul, map_sub, map_one, mul_assoc, mul_sub, one_mul]; abel

theorem seed : Seed C where
  toEven := h.toEven
  nonneg n := (h.ne_zero.1 n).le
  top := h.ne_zero.2 (by simp [h.top])
  nested := h.nested
  base n := h.base (h.ne_zero.1 n)
  narrow {u η} n p := ⟨min u η, u - min u η, by simp, h.ne_zero.2 (lt_min (h.ne_zero.1 n) p), by simp, by simp only [h.rank]; grind⟩
  count {v w η} a a' b b' p := by
    rw [h.top] at a' b'
    by_cases! z : 0 < v ∧ 0 < w
    · rw [h.rank_eq (by linarith) (by linarith)]; exact h.count z.1 (by linarith) z.2 (by linarith) p
    have : C.pairs v w = 0 := by simp only [← not_lt, ← h.ne_zero] at z; by_cases e : C.V v = 0 <;> simp_all [Cells.pairs]
    exact (h.count one_pos le_rfl one_pos le_rfl p).mono fun i => .imp fun q k => ⟨k.1, k.2.1, by simp [this]; positivity⟩
  span {v w η} a a' b b' p := by
    rw [h.ne_zero] at a b; rw [h.top] at a' b' ⊢
    obtain ⟨n, r, ⟨r0, hi⟩, k⟩ := h.exists_spans a b (by linarith) p
    refine ⟨n, fun ε q => ⟨min ε (v - r), by grind, h.ne_zero.2 (by grind), by simp only [h.rank]; grind,
      fun δ d => k ⟨(Into.one.le (h.nested (by grind))).mono d.le, fun c θ z l θ0 => ?_⟩⟩⟩
    obtain ⟨y, o, low⟩ := h.units (ε := min θ (δ / 6)) z (by linarith) (by positivity)
    exact ⟨y, o, low.mono (min_le_left ..), ((h.raises low y.inv_mul (by positivity) (by grind) (by grind)).1.le (h.nested (by grind))).mono (by grind)⟩

end Leg
end FormsAsCovers.Near.Diagonal
