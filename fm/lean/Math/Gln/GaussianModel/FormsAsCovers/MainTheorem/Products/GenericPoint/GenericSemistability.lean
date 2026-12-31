import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.GenericPoint.GenericRegularity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.GenericPoint.GeneratedModule
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FibreFiltration.BigFibreRegularity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FibreFiltration.ShallowSubmodules

noncomputable section

namespace FormsAsCovers.Summit.Products.Generic

open GaussianFoundations.Laurent QuaternionForms Grand.Limit RamanujanBound Filter Topology Products.Lat Products.Lat.Stage Finset Steps

variable {P ι κ : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Lat.Frame ι X H} {W : Lat.Stage F} {g : Lat.Point} {L : Leg ι}
  {q : ℕ} {Z N : W.Sub} {r x : ℝ} {𝒦 : Filter ℕ}

omit [NeZero d] in
theorem regular_coarse {t} (h : Regular (t * q) g N x) (p : 0 < t) : Regular q g N x := fun a k z l u m => by
  have := h (t * a) (t * k) (by positivity) (by nlinarith only [l, p]) (t * u) (by gcongr)
  rwa [← t.mul_zero, grid_mul p, Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ (by positivity)] at this

theorem side_lt {σ} (h : side d σ 0 + σ < q) : letI N := width d σ q; side d σ N + σ < q ∧ start d σ N + N + 1 < q := by
  have k := Nat.findGreatest_spec (P := (side d σ · + σ < q)) q.zero_le h
  have := Nat.le_mul_of_pos_left (n := lead d σ (width d σ q)) (width d σ q + 1) (by have := (Rough.Remote.exists_quotient d).choose_spec.1; rw [lead]; omega)
  exact ⟨k, by rw [← width, side] at k; have := start.eq_1 d σ (width d σ q); omega⟩

theorem side_self {σ} (h : side d σ 0 + σ < q) : side d σ σ + σ < q ∧ start d σ σ + σ < q := by simp only [side] at h ⊢; omega

def Site.quotientTestSlope (S : Site W) (w : Lat.Point) (Z : W.Sub) (K : ℕ) (τ : ι → Transport.Test H) : ℝ := (test τ w (S.g + S.L.up K) (⊤ : W.Sub) - test τ w (S.g + S.L.up K) Z) / K

variable (d) in
theorem exists_model (r₁ : ℕ) (wide : side d (r₁ + 5) 0 + (r₁ + 5) < q) (A : ℝ) : ∃ C ≥ (1 : ℝ), ∀ {P ι : Type} [Divisors P] {X : Summit.Model P d} {H} {F : Lat.Frame ι X H}
    {W : Lat.Stage F} (S : Site W) (M : Margins) {Z : W.Sub} {r : ℝ} {𝒦 : Filter ℕ} [𝒦.NeBot] {𝒯 T}, F.r₁ = r₁ → M.q = q → (∀ τ ∈ 𝒯, F.Bounds (grid q 1 0 1) τ A) → S.g.Pos →
    S.g .slow = 1 → 𝒦 ≤ atTop → 0 < r → (∀ᶠ K in atTop, IsLinear (S.g + S.L.up K) Z) → (∀ᶠ K in 𝒦, Regular q (S.g + S.L.up K) Z (r * K)) →
    (∀ a ≤ q, IsFamily S.L (S.g + tick .one q a) (T a) ∧ Rate atTop (fun K => gap (S.g + tick .one q a + S.L.up K) ↓Z ↓(T a K)) (r / 2)) →
    ∀ᶠ K in 𝒦, S.IsModel M 𝒯 T (S.quotientTestSlope (grid q 1 0 1) Z K) (C * r) := by
  obtain ⟨w₁, w₂⟩ := side_self wide
  obtain ⟨C, one, rounds⟩ := exists_rounds d _ _ ⟨le_rfl, w₂⟩ A
  refine ⟨max C (2 ^ (r₁ + 4)), le_max_of_le_left one, ?_⟩
  rintro P ι _ X H F W S M Z r 𝒦 _ 𝒯 T rfl rfl bounds pos slow top r0 lin reg near
  filter_upwards [rounds S (Z := Z) (o := fun a : Iic M.q => tick .one M.q a) (T := (T ·)) 𝒯 F.span_flat bounds pos slow top r0 ((reg.and (top lin)).mono fun K h u l => by
    refine ⟨(h.2.jump _).trans_le (by positivity), fun j n => ?_⟩
    obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    · rw [show (fun i => _ : Lat.Point) = grid M.q (u .one) 0 (u .slow) by ext1 i; cases i <;> simp [grid, div_eq_mul_inv], show grid M.q 1 0 1 (F.axis 0).i = (1 : ℕ) / M.q by simp [grid, Frame.axis]]
      exact h.1 _ 1 one_pos (by have := l .one; omega) _ (by have := l .slow; omega)
    exacts [(n (by simp [grid, Frame.axis])).elim, (n (by simp [grid, Frame.axis])).elim, ((h.2.add _).fault_slow _).trans_le (by positivity)]) (by omega)
    (fun s l => reg.mono fun K h a _ b m => ⟨fun fit => by
      obtain rfl : b = 0 := by omega
      simpa only [add_right_comm S.g (grid M.q 0 0 s), add_assoc (S.g + S.L.up K), grid_add, zero_add, add_zero] using h a 1 one_pos (by omega) s l, by omega⟩) fun a => by
    have k := near a (mem_Iic.1 a.2)
    refine ⟨⟨a, mem_Iic.1 a.2, 0, by simp, by simp [grid]⟩, k.1, fun s l => (k.2.mul zero_le_two).mono' (lin.mono fun K h =>
      (h.add (tick .one M.q a)).cast.gap_slow_le (isLinear (k.1.1 K)) (le_add_right (le_add_right ((tick_le (by omega)).trans slow.ge)))) (by linarith)⟩] with K h
  have le := le_mul_of_one_le_left r0.le (le_max_of_le_left (c := 2 ^ (F.r₁ + 4)) one)
  refine ⟨fun a t p fit => ((S.row M a).fault_le (Z := Z) top (by simp [slow]) F.first nofun _ r0 (fun k l => ?_) (.of_le (reg.mono fun K h => ?_))).mono (by grw [← le_max_right]),
    h.mono fun n Q h => ⟨h.1.mono (by grw [← le_max_left]), fun τ m => (h.2 τ m).trans (by grw [← le_max_left])⟩, r0.trans_le le, (near · · |>.1)⟩
  · rw [show (S.row M a).g + k • F.first.i.by (t / M.q) = S.g + tick .one M.q (a + k * t) by ext1 i; cases i <;> simp; ring]
    exact (near _ (by grw [l, fit])).imp_right (·.mono (fun _ => le_rfl) (by linarith))
  · simpa [grid, add_right_comm] using h a t p fit 0

omit [NeZero d] in
theorem IsFamily.finsetInf (p : g.Pos) (s : Finset κ) {T : κ → ℕ → W.Sub} (h : ∀ k, IsFamily L g (T k)) : IsFamily L g fun j => s.inf (T · j) := by
  induction s using Finset.cons_induction with
  | empty => exact const (.top p)
  | cons k s _ ih => simp only [inf_cons]; exact (h k).inf ih

omit [NeZero d] in
theorem excess_inf_pull_le {e} (s : Finset (W.Scalar e)) (g) (N A : W.Sub) : exc g ↓(s.inf (·.endo.pull N)) ↓(s.inf (·.endo.pull A)) ≤ #s * exc (g + e) ↓N ↓A := by
  induction s using Finset.cons_induction with
  | empty => simp [excess_eq_zero_of_le]
  | cons z s _ ih => grw [inf_cons, inf_cons, principal_inf, principal_inf, excess_inf_inf_le₂, ih, excess_pull_le, card_cons]; push_cast; linarith

omit [NeZero d] in
theorem Site.le_of_within (S : Site W) {T U} (h : IsFamily S.L S.g T) (k : IsFamily S.L S.g U) (slow : S.g .slow = 1) (l : Within S.L S.g T U r) (p : r < x) :
    S.GenericLengthLe (fun n i => xs (S.space T n i) (S.space U n i)) x := Eventually.mono (S.length h k slow (sub_pos.2 p)) fun n e => e.mono fun i e => by
  linarith [(abs_le.1 e).2, mul_le_mul_of_nonneg_right ((h.2.le_iff k.2).2 l) (S.unit_pos n i).le]

omit [NeZero d] in
theorem Site.Tuple.map_le {S : Site W} {M n i a b} (V : S.Tuple M n i) {z : W.Scalar (tick .one M.q b)} (h : IsSum z) (l : a + b ≤ M.q) :
    (V.Z a).map ((z.endo.u n).app _ _) ≤ V.Z (a + b) := by
  obtain ⟨z, rfl⟩ := h
  rintro _ ⟨v, m, rfl⟩
  suffices ∀ y ∈ sums W (tick .one M.q b) n, (W.M n).act _ _ ((W.Y n).all.of (F.deg (tick .one M.q b) n) y.1) v ∈ V.Z (a + b) from this _ (z n).2
  intro y h
  induction h using AddSubmonoid.closure_induction with
  | mem _ h => obtain ⟨φ, k, e⟩ := h; rw [← e]; exact V.keeps φ l k m
  | zero =>
    have := Tests.Filtration.of_add (zero_mem ((W.Y n).all.sec (F.deg (tick .one M.q b) n))) (zero_mem _)
    rw [add_zero, left_eq_add] at this; simp [this]
  | add x y _ _ p q => rw [AddSubgroup.coe_add, Tests.Filtration.of_add x.2.2 y.2.2, map_add]; exact add_mem p q

omit [NeZero d] in
theorem Site.eventually_tuple (S : Site W) (M : Margins) {Y : W.Sub} {T : ℕ → ℕ → W.Sub} {k : ℕ} {ξ Λ : ℝ} (slow : S.g .slow = 1) (hN : W.plain.Formula S.g S.N)
    (hY : W.plain.Formula S.g Y) (above : S.rel ≤ T M.q) (l0 : 0 ≤ M.l) (ξ0 : 0 < ξ) (first : Within S.L (S.row M 0).g (fun _ => Y) (fun _ => Z) ξ)
    (all : ∀ a ≤ M.q, letI G := (S.row M a).g; IsFamily S.L G (T a) ∧ Within S.L G (T a) (fun _ => Z) ξ ∧ Within S.L G (fun _ => Z) (T a) ξ ∧
      (∃ s : Finset (W.Scalar (tick .one M.q a)), (#s ≤ k ∧ ∀ z ∈ s, IsSum z) ∧ Within S.L G (fun _ => Z) (fun _ => s.sup (·.endo.push Y) ⊔ S.N) 0) ∧
      ∃ e, e = tick .one M.q (M.q - a) ∧ ∃ s : Finset (W.Scalar e), (#s ≤ Λ ∧ ∀ z ∈ s, z.IsMonomial) ∧ Within S.L G (fun _ => s.inf (·.endo.pull Z)) (fun _ => Z) x) :
    letI γ := excess S.L (S.row M M.q).g (fun _ => Z) S.rel - M.l * excess S.L (S.row M 0).g (fun _ => Z) S.rel
    ∀ᶠ n in F.𝒰, ∀ᶠ i in atTop, ∀ V : S.Tuple M n i, (k + 1) * V.gap 0 (fun _ => Y) ≤ ξ * S.unit n i → letI y := S.growth M n i V.Z + ((3 * M.l + 5) * ξ - γ) * S.unit n i
      0 ≤ y ∧ ∀ a ≤ M.q, V.gap a (T a) ≤ Λ * y + (x + (Λ + 5) * ξ) * S.unit n i := by
  have flat a : (S.row M a).g .slow = 1 := by simp [slow]
  have rel a : IsFamily S.L (S.row M a).g S.rel := .const (hN.add _)
  have last := all _ le_rfl
  have rows a (l : a ∈ Iic M.q) : ∀ᶠ n in F.𝒰, ∀ᶠ i in atTop, ∀ V : S.Tuple M n i, xs ((S.row M a).space (T a) n i) (V.Z a) ≤ 2 * ξ * S.unit n i + k * V.gap 0 (fun _ => Y) ∧
      xs (V.Z a) ((S.row M a).space (T a) n i) ≤ Λ * xs (V.Z M.q) ((S.row M M.q).space (T M.q) n i) + (x + (Λ + 2) * ξ) * S.unit n i := by
    replace l := mem_Iic.1 l
    obtain ⟨h, low, high, ⟨s, ⟨card, sum⟩, inside⟩, _, rfl, t, ⟨few, mono⟩, tors⟩ := all a l
    have deg {a b c} (e : a + b = c) n i : F.deg ((S.row M a).far i) n + F.deg (tick .one M.q b) n = F.deg ((S.row M c).far i) n := by
      simp only [← e, far, F.deg_add, F.deg_by]; push_cast; module
    have top : (S.row M M.q).g = (S.row M a).g + tick .one M.q (M.q - a) := by simp only [add_assoc, ← Pi.single_add, ← add_div, ← Nat.cast_add, Nat.add_sub_cancel' l]
    rw [top] at last
    filter_upwards [(S.row M a).le_of_within (x := 2 * ξ) h ((IsFamily.finsetSup h.3.pos s ((IsFamily.const hY).push ·.endo rfl)).sup (rel a)) (flat a) (low.trans inside) (by linarith),
      (S.row M a).le_of_within (x := x + (Λ + 2) * ξ) (.finsetInf h.3.pos t (last.1.pull h.3.pos ·.endo rfl)) h (flat a)
        (Within.trans ((Rate.mul last.2.1 (#t).cast_nonneg).mono (fun j => (excess_inf_pull_le ..).trans_eq (by rw [add_right_comm (S.row M a).g])) le_rfl) (tors.trans high))
        (by grw [few]; linarith)] with n p q
    filter_upwards [p, q] with i p q V
    refine ⟨(relLength_triangle₂ ..).trans (add_le_add p ((relLength_sup_le₂ ..).trans (add_le_of_le_of_nonpos ?_ (relLength_eq_zero_of_le (V.rel l)).le))), (relLength_triangle₂ ..).trans (add_le_add ?_ q)⟩
    · refine le_trans ?_ (mul_le_mul (Nat.cast_le.2 card) (le_add_of_nonneg_left (relLength_nonneg ..)) (relLength_nonneg ..) k.cast_nonneg)
      clear * - l deg sum; induction s using Finset.cons_induction with
      | empty => simp [relLength_eq_zero_of_le]
      | cons z s _ ih =>
        rw [sup_cons, card_cons, Nat.cast_succ, add_one_mul, add_comm]
        exact (relLength_sup_le₂ ..).trans (add_le_add ((relLength_mono₂ (z.push_apply Y (deg a.zero_add n i)).le (by have := V.map_le (a := 0) (sum z (by simp)) (by omega); rwa [zero_add] at this)).trans (relLength_map_le₂ ..))
          (ih fun z m => sum z (by simp [m])))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right few (relLength_nonneg ..))
    clear * - l deg mono; induction t using Finset.cons_induction with
    | empty => simp [space, relLength_eq_zero_of_le]
    | cons z s _ ih =>
      simp only [inf_cons, card_cons, Nat.cast_succ, add_one_mul, space, Pi.inf_apply, GradedSubmodules.inf_apply]; rw [add_comm, pull_apply z _ (deg (Nat.add_sub_cancel' l) n i)]
      exact (relLength_inf_le₂ ..).trans (add_le_add ((relLength_map_left ..).ge.trans (relLength_mono₂ (by have := V.map_le (a := a) (isSum (mono z (by simp))) (by omega); rwa [Nat.add_sub_cancel' l] at this) le_rfl))
        (ih fun z m => mono z (by simp [m])))
  have g₁ := ((Grows.const Z).le_iff (rel 0).2).2 (last.2.2.1.trans ((last.1.2.le_iff (rel 0).2).1 le_rfl))
  filter_upwards [(eventually_all_finset _).2 rows, (S.row M M.q).length last.1 (rel _) (flat _) ξ0,
    (S.row M 0).le_of_within (.const (hY.add _)) (rel 0) (flat 0) (first.trans (((Grows.const Z).le_iff (rel 0).2).1 le_rfl)) (lt_add_of_pos_right _ ξ0)] with n rows a b
  filter_upwards [(eventually_all_finset _).2 rows, a, b] with i rows a b V near
  simp only [mem_Iic] at rows; simp only [show ∀ a, (S.row M a).unit = S.unit from fun _ => rfl] at a b
  have p : 0 ≤ V.gap 0 fun _ => Y := add_nonneg (relLength_nonneg ..) (relLength_nonneg ..)
  have key : xs (V.Z M.q) ((S.row M M.q).space (T M.q) n i) ≤ S.growth M n i V.Z + ((3 * M.l + 5) * ξ -
      (excess S.L (S.row M M.q).g (fun _ => Z) S.rel - M.l * excess S.L (S.row M 0).g (fun _ => Z) S.rel)) * S.unit n i := by
    replace b := mul_le_mul_of_nonneg_left ((relLength_triangle₂ ..).trans (add_le_add ((le_add_of_nonneg_right (relLength_nonneg ..)).trans ((le_mul_of_one_le_left p (by simp)).trans near)) b)) l0
    have c := (rows _ le_rfl V).1; replace a := (abs_le.1 a).1
    rw [growth, relLength_of_le₂ (V.rel le_rfl), excess_eq_sup_bot_sub_bot (V.Z M.q)]; rw [excess_eq_sup_bot_sub_bot, sup_comm] at c; rw [relLength_of_le₂ (show (S.row M M.q).space S.rel n i ≤ (S.row M M.q).space (T M.q) n i from above _ n _)] at a
    linarith only [a, b, c, near, p, mul_le_mul_of_nonneg_right g₁ (S.unit_pos n i).le]
  refine ⟨(relLength_nonneg ..).trans key, fun a l => ?_⟩
  obtain ⟨_, -, s, ⟨few, -⟩, -⟩ := last.2.2.2.2
  rw [Tuple.gap]; linarith only [rows a l V, near, p, mul_le_mul_of_nonneg_left key ((#s).cast_nonneg.trans few)]

end FormsAsCovers.Summit.Products.Generic
