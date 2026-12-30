import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.GenericPoint.RegularRelations
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FibreFiltration.UniformRowBound

noncomputable section

namespace FormsAsCovers.Summit.Products.Generic

open Grand.Limit Filter Topology Products.Lat Products.Lat.Stage Finset Steps

variable {P ι : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Lat.Frame ι X H} {W : Lat.Stage F} {U : Setup F} {q Q s : ℕ} {𝒦 : Filter ℕ}
  {g : Lat.Point} {L : Leg ι} {N Ker : W.Sub} {ξ x : ℝ}

omit [NeZero d] in
theorem Close.size (c : Close L Ker N g Q s 𝒦 ξ) (lt : L.f < g .fast) {a b} (la : a ≤ Q) (lb : b + s ≤ Q)
    (h : ∀ᶠ K in 𝒦, ∑ j ∈ range (K + 1), exc (g + grid Q a b 0) ↓⊤ ↓(L.small Ker j) ≤ x * K) : Rate 𝒦 (co L N (g + L.up 3 + grid Q a b 0)) (x + ξ) :=
  .of_le <| ((c 2).and h).mono fun K h => by
    rw [co, show g + L.up 3 + grid Q a b 0 + L.up K = g + grid Q a b 0 + L.up (K + 3) by rw [L.up_add]; abel, add_mul]
    exact (excess_triangle₃ ..).trans (add_le_add ((((L.over_small lt Ker).add _).excess_top_big_eq_sum K 3).trans_le h.2) ((excess_swap_le_gap ..).trans (h.1 a la b lb).1))

omit [NeZero d] in
theorem Close.large [𝒦.NeBot] (c : Close L Ker N g Q s 𝒦 ξ) (lt : L.f < g .fast) (top : 𝒦 ≤ atTop) {a b} (la : a ≤ Q) (lb : b + s ≤ Q)
    (h : ∀ᶠ K : ℕ in 𝒦, x * K < ∑ j ∈ range (K + 1), exc (g + grid Q a b 0) ↓⊤ ↓(L.small Ker j)) : x - ξ ≤ excess L (g + L.up 3 + grid Q a b 0) (fun _ => ⊤) fun _ => N :=
  ge_of_tendsto (((Grows.const ⊤).tendsto (.const N) _).mono_left top) <| ((c 2).and (h.and (top (eventually_gt_atTop 0)))).mono fun K ⟨c, h, (K0 : 0 < K)⟩ => by
    rw [show g + L.up 3 + grid Q a b 0 + L.up K = g + grid Q a b 0 + L.up (K + 3) by rw [L.up_add]; abel, le_div_iff₀ (by positivity), sub_mul, sub_le_iff_le_add]
    exact h.le.trans ((((L.over_small lt Ker).add _).excess_top_big_eq_sum K 3).ge.trans ((excess_triangle₃ ..).trans (add_le_add le_rfl ((excess_le_gap₂ ..).trans (c a la b lb).1))))

variable (F) in
theorem exists_norm (wide : 2 * F.centre (grid q 1 1 1) + F.span (grid q 1 1 1) < q) (n : ℚ≥0 → ℕ) (A : ℝ) : ∃ C ≥ (0 : ℝ), ∀ {W : Lat.Stage F} {L} {Ker : W.Sub} {g t Q r j x τ},
    Sound L Ker g Q n r → t * q = Q → r j ≤ x → (∀ b < q, exc (g + grid Q Q (t * b) 0) ↓⊤ ↓(L.small Ker j) ≤ x) → F.Bounds (grid q 1 1 1) τ A →
    |test τ (grid q 1 1 1) g (⊤ : W.Sub) - test τ (grid q 1 1 1) g (L.small Ker j)| ≤ C * x := by
  obtain ⟨k, big⟩ := ((eventually_all_finset (Iic q)).2 fun a _ => eventually_ge_atTop (n (a / q))).exists
  obtain ⟨C, C0, le⟩ := exists_ge_ge 0 (F.cost (grid q 1 1 1) * A * (#(F.box (grid q 1 1 1)) * 4 + #(F.wideBox (grid q 1 1 1)) * (2 * (k + 1))))
  refine ⟨C, C0, ?_⟩
  rintro W L Ker g t _ r j x τ h rfl small size b
  have x0 := (h.nonneg j).trans small; have t0 := Nat.pos_of_mul_pos_right h.large.pos
  refine (b.near ..).trans ((mul_le_mul_of_nonneg_left (add_le_add (add_le_add (irregularity_top_eq_zero (h.linear j).pos).le ((h.irregularity_small_fibre_le wide j).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left small zero_le_four) (Nat.cast_nonneg _)))) (sum_le_card_nsmul _ _ (2 * (k * x + x)) fun o m => ?_))
      (mul_nonneg (Nat.cast_nonneg _) b.nonneg)).trans (by rw [nsmul_eq_mul]; linarith only [mul_le_mul_of_nonneg_right le x0]))
  obtain ⟨a, la, b, lb, u, lu, rfl⟩ := mem_box m
  have lin := (h.linear j).add (grid q a b 0)
  rw [mul_one, show grid q a b u = grid q a b 0 + tick .slow q u by simp [grid], ← add_assoc]
  grw [(IsLinear.top lin.pos).gap_slow_le lin (le_add_right ((tick_le (by omega)).trans h.one)), gap, excess_eq_zero_of_le (down_mono le_top), add_zero, ← grid_mul t0, mul_zero,
    h.row_le (by gcongr; omega) (by gcongr; omega), size b (by omega), Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ (by positivity), big a (by simp; omega), small]

omit [NeZero d] in
theorem Site.isSmooth [𝒦.NeBot] (S : Site W) (M : Margins) {m} (hN : W.plain.Formula S.g S.N) (slow : S.g .slow = 1) (top : 𝒦 ≤ atTop) (x0 : 0 < x)
    (even : ∀ᶠ K in 𝒦, Even M.q' 1 (S.g + S.L.up K) S.N (x * K)) (le : 2 ^ (F.r₁ + F.r₂ + 4) * x ≤ M.η * m)
    (size : ∀ a ≤ M.q', ∀ b < M.q', Rate 𝒦 (co S.L S.N (S.g + grid M.q' a b 0)) ξ) (lt : ξ < m)
    (large : ∃ a ≤ M.q', ∃ b < M.q', m / 2 < excess S.L (S.g + grid M.q' a b 0) (fun _ => ⊤) S.rel) : S.IsSmooth M m := by
  have key a b (y : F.Axis) (ne : .slow ≠ y.i) θ (l : y.r ≤ F.r₁ + F.r₂) (h : ∀ᶠ K in 𝒦, Stage.fault (W.vertex y θ) (S.g + S.L.up K + grid M.q' a b 0) S.N ⊤ ≤ x * K) :
      S.GenericLengthLe ((S.add (grid M.q' a b 0)).fault y θ fun _ => S.rel) (M.η * m) := by
    simp only [add_right_comm S.g (S.L.up _)] at h
    exact ((S.add (grid M.q' a b 0)).fault_le (Z := S.N) (T := fun _ => S.rel) top (by simp [grid, slow]) y ne θ x0
      (fun _ _ => ⟨.const ((hN.add _).add _), (Rate.const 0).mono (fun _ => gap_self.le) x0.le⟩) (.of_le h)).mono (le.trans' (by gcongr; norm_num))
  refine ⟨fun a la b l => ?_, large.imp fun a => .imp_right <| .imp fun b => .imp_right fun l => Eventually.mono ((S.add (grid M.q' a b 0)).length (T := fun _ => ⊤) (U := S.rel)
    (.const (.top (hN.isDef.has.pos.add _))) (.const (hN.add _)) (by simp [grid, slow]) (sub_pos.2 l)) fun n h => h.mono fun i h => by
      simp only [unit, space, Pi.top_apply, GradedSubmodules.top_apply, abs_le] at h ⊢; linarith only [h.1], fun b lb a t p l => key a b F.first nofun _ (Nat.le_add_right ..) (even.mono fun K h => ?_),
    fun a la b t p l => key a b F.second nofun _ (Nat.le_add_left ..) (even.mono fun K h => h.2 a la 0 (by simp) b t p l)⟩
  · exact (S.add (grid M.q' a b 0)).le_of_within (T := fun _ => ⊤) (U := S.rel) (.const (.top (hN.isDef.has.pos.add _))) (.const (hN.add _)) (by simp [grid, slow])
      (((Grows.const ⊤).le_iff (.const S.N)).1 ((size a la b l).limit_le top ((Grows.const ⊤).tendsto (.const S.N) _))) lt
  simpa only [add_assoc, grid_add, zero_add, add_zero] using h.1 b lb a t p l 0 (by simp)

variable (F) in
theorem exists_product (wide : side d (F.r₁ + F.r₂ + 5) 0 + (F.r₁ + F.r₂ + 5) < q) (A : ℝ) : ∃ C ≥ (1 : ℝ), ∀ {W : Lat.Stage F} {p : Presented W} {L N g t Q s n r} {ξ x : ℝ}
    {𝒦 : Filter ℕ} [𝒦.NeBot] (𝒯 : Finset _), letI S : Site W := ⟨p, L, N, g + L.up 3⟩; letI w := grid q 1 1 1; Close L p.ker N g Q s 𝒦 ξ → Sound L p.ker g Q n r →
    t * q = Q → s ≤ t → W.plain.Formula g N → g .slow = 1 → 𝒦 ≤ atTop → 0 < x → ξ ≤ x → (∀ᶠ K in 𝒦, ∑ j ∈ range (K + 1), r j ≤ ξ * K) → (∀ᶠ K in 𝒦, Even q 1 (S.g + L.up K) N (x * K)) →
    (∀ τ ∈ 𝒯, F.Bounds w τ A) → ∀ᶠ K in 𝒦, Tamely W fun n B => S.Rounds (fun a : Iic q × Iio q => grid q a.1 a.2 0) (fun _ => S.rel) (C * x) n B ∧
      ∀ τ ∈ 𝒯, |S.label τ n B - (∑ j ∈ range (K + 1), (test τ w g (⊤ : W.Sub) - test τ w g (L.small p.ker j))) / K| ≤ C * x := by
  obtain ⟨w₁, w₂⟩ := side_self wide
  obtain ⟨C, one, rounds⟩ := exists_rounds d _ _ ⟨le_rfl, w₂⟩ A
  have span := F.span_grid (a := 1) (s := 1) wide.pos
  have fit : 2 * F.centre (grid q 1 1 1) + F.span (grid q 1 1 1) ≤ side d (F.r₁ + F.r₂ + 5) (F.r₁ + F.r₂ + 5) := by
    rw [show F.centre (grid q 1 1 1) = centreOf d (F.span (grid q 1 1 1)) from rfl, span, side, start]; omega
  obtain ⟨D, l₁, l₂⟩ := ((eventually_ge_atTop C).and (eventually_ge_atTop (C + F.cost (grid q 1 1 1) * A *
    (5 * #(Iic fun _ : Dir => side d (F.r₁ + F.r₂ + 5) (F.r₁ + F.r₂ + 5)) + 12 * #(F.box (grid q 1 1 1)) + 2 * #(F.wideBox (grid q 1 1 1)))))).exists
  refine ⟨D, one.trans l₁, fun {W p L N g t Q s n r ξ x 𝒦} _ 𝒯 close h eq st hN slow top x0 le sum even bounds => ?_⟩
  subst eq
  have lin := isLinear hN; have t0 := Nat.pos_of_mul_pos_right h.large.pos
  have boxed : ∀ᶠ K in 𝒦, IsBoxed (grid q 1 1 1) (g + L.up 3 + L.up K) N (side d (F.r₁ + F.r₂ + 5) (F.r₁ + F.r₂ + 5)) (x * K) := even.mono fun K h u l => by
    refine ⟨(((lin.add _).add _).jump _).trans_le (by positivity), fun j n => ?_⟩
    rw [show (fun i => _ : Lat.Point) = grid q (u .one) (u .two) (u .slow) by ext1 i; cases i <;> simp [grid, div_eq_mul_inv]]
    have := l .one; have := l .two; have := l .slow
    obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    · rw [show grid q 1 1 1 (F.axis 0).i = (1 : ℕ) / q by simp [grid, Frame.axis]]
      simpa only [add_assoc, grid_add, zero_add, add_zero] using! h.1 (u .two) (by omega) (u .one) 1 one_pos (by omega) (u .slow) (by omega)
    · rw [show grid q 1 1 1 (F.axis 1).i = (1 : ℕ) / (2 * q) by simp [grid, Frame.axis]]; exact h.2 _ (by omega) _ (by omega) _ 1 one_pos (by omega)
    exacts [(n (by simp [grid, Frame.axis])).elim, ((((lin.add _).add _).add _).fault_slow _).trans_le (by positivity)]
  filter_upwards [rounds ⟨p, L, N, g + L.up 3⟩ (o := fun a : Iic q × Iio q => grid q a.1 a.2 0) (T := fun _ _ => N) 𝒯 span bounds (lin.pos.add _)
    (by simpa [Leg.up]) top x0 boxed (by omega) (fun s l => even.mono fun K h a la b lb => by
      rw [add_right_comm _ (grid q 0 0 s), add_assoc _ (grid q 0 0 s), grid_add, zero_add, zero_add, add_zero]
      exact ⟨fun _ => by simpa only [add_assoc, grid_add, zero_add, add_zero] using! h.1 b (by omega) a 1 one_pos (by omega) s l, fun _ => h.2 a la s l b 1 one_pos (by omega)⟩) fun a =>
      ⟨⟨_, mem_Iic.1 a.1.2, a.2, by have := mem_Iio.1 a.2.2; omega, rfl⟩, .const ((hN.add _).add _),
        fun _ _ => (Rate.const 0).mono (fun _ => gap_self.le) x0.le⟩, boxed, close 2, sum, top (eventually_gt_atTop 0)] with K all boxed near sum (K0 : 0 < K)
  refine all.mono fun n Q k => ⟨k.1.mono (by gcongr), fun τ m => ?_⟩
  have b := bounds τ m; have A0 := b.nonneg; have ov := L.over_small h.lt p.ker
  have f : ∑ j ∈ range (K + 1), quotientIrregularity (grid q 1 1 1) g (L.small p.ker j) ≤ #(F.box (grid q 1 1 1)) * (4 * (x * K)) := by
    grw [sum_le_sum fun j _ => h.irregularity_small_fibre_le (by omega) j, ← mul_sum, ← mul_sum, sum, le]
  have row : g + L.up 3 + L.up K = g + L.up (K + 3) := by rw [L.up_add]; abel
  have t₁ := ov.test_big h.linear b K 3; have t₂ := b.near (g + L.up (K + 3)) (L.big K 3 (L.small p.ker)) N
  grw [f] at t₁; rw [row] at boxed
  grw [(ov.defect_bigFibre_le_sum h.linear _ K 3).trans f, boxed.koszulLength_le_of_isBoxed fit (by positivity), apart, sum_le_card_nsmul _ _ (2 * (x * K)) fun o m => by
    obtain ⟨a, la, b, lb, u, lu, rfl⟩ := mem_box m
    rw [mul_one, add_right_comm, show grid q a b u = grid (t * q) (t * a) (t * b) (t * 0) + tick .slow q u by rw [grid_mul t0]; simp [grid], ← add_assoc, add_right_comm, gap_comm]
    grw [((lin.add _).add _).gap_slow_le ((ov.add _).isLinear (h.linear · |>.add _) K 3) (le_add_right (le_add_right ((tick_le (by omega)).trans h.one))), ← le]
    exact mul_le_mul_of_nonneg_left (near _ (by gcongr; omega) _ (by nlinarith only [show b < q by omega, st, t0])).1 zero_le_two, nsmul_eq_mul] at t₂
  refine (abs_sub_le ..).trans ((add_le_add (k.2 τ m) (?_ : _ ≤ (D - C) * x)).trans_eq (by ring))
  rw [← sub_div, abs_div, Nat.abs_cast, div_le_iff₀ (by positivity), row]
  exact (le_of_eq_of_le (congrArg _ (by ring)) ((abs_add_le _ _).trans (add_le_add t₁ t₂))).trans (by linarith only [mul_le_mul_of_nonneg_right l₂ (mul_nonneg x0.le K.cast_nonneg)])

set_option maxHeartbeats 800000 in
theorem exists_promise {n Λ C ε δ} (large : IsLarge U q n Λ) (passes : Passes d F.r₁ q U.A (Λ ^ 30) C) (ε0 : 0 < ε) (tiny : Λ ^ 30 * ε ≤ 1) (δ0 : 0 < δ) :
    ∃ ζ > (0 : ℝ), ∀ c, ∀ η > (0 : ℝ), ∀ᶠ ξ : ℝ in 𝓝[>] 0, ∀ {W : Lat.Stage F} {𝒟 𝒟₀ : Lat.Family W} [U.Fits 𝒟] {p : Presented W} {L N g t Q s r b e q'} {m l θ : ℝ} {𝒦 : Filter ℕ}
      [𝒦.NeBot] {𝒯 : Finset _} {u : ℕ → W.Endo e} {I J : ℕ → W.Part} (pos small), letI o := grid Q 0 b 0; Close L p.ker N g Q s 𝒦 (ξ * m) →
      Sound L p.ker g Q n r → W.plain.Formula g N → g .slow = 1 → 𝒦 ≤ atTop → 0 < m → 0 < θ → b + s ≤ Q → t * q = Q → 𝒟₀.Op = 𝒟.Op →
      (∀ t ≤ 1, 𝒟.Embeds .one (4 * (d + 1))⁻¹ t (n t)) → l ∈ Set.Icc (3 * (d + 1) : ℝ)⁻¹ (3 * (d + 1)) → 𝒯.Nonempty → (∀ᶠ K in 𝒦, ∑ j ∈ range (K + 1), r j ≤ ξ * m * K) →
      (∀ᶠ K in 𝒦, ∑ j ∈ range (K + 1), exc (g + grid Q Q b 0) ↓⊤ ↓(L.small p.ker j) ≤ m * K) →
      (∀ τ ∈ 𝒯, ∃ bounds, ∃ x : ℕ → ℝ, (∀ᶠ K in 𝒦, ∑ j ∈ range (K + 1), x j ≤ ξ * m * K) ∧ ∀ j, FibreNearFirmStep 𝒟 p L q c Q j (g + o) (u j) (I j) (J j) θ (x j) ∧
        Deform.IsTight ⟨U, τ, bounds, ε, pos, small⟩ 𝒟 (l - ε * U.C₀) (g + o + e) (I j) (J j) (x j)) →
      ∃ v, Site.IsStable ⟨p, L, N, g + L.up 3 + o⟩ ⟨q, C, ε, δ, ζ, c, q', η, l⟩ 𝒯 𝒟₀ m v := by
  have ev (a : ℝ) {b : ℝ} (p : 0 < b) : ∀ᶠ x in 𝓝[>] 0, a * x ≤ b :=
    (((continuous_const_mul a).tendsto' 0 0 (mul_zero a)).eventually_le_const p).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ₀, δ0, passes⟩ := passes ε ⟨ε0, (large.small ε0 tiny).1⟩ δ δ0
  obtain ⟨ζ₀, ζ0, stable⟩ := exists_stable large ε ε0 tiny δ₀ δ0
  refine (passes ζ₀ ζ0).imp fun ζ => .imp_right fun passes c η η0 => ?_
  obtain ⟨κ, κ0, passes⟩ := passes η η0
  filter_upwards [ev 2 ζ0, ev 1 one_pos, ev (1 + 2 ^ (F.r₁ + F.r₂ + 1) * 4) κ0, ev (2 * c + 3) κ0, self_mem_nhdsWithin] with ξ ξ₁ ξ₂ ξ₃ ξ₄ (ξ0 : 0 < ξ)
    W 𝒟 𝒟₀ fits p L N g t Q s r b e q' m l θ 𝒦 _ 𝒯 u I J pos small close h hN slow top m0 θ0 lb eq op embeds slope some sum size tight
  subst eq
  rw [one_mul] at ξ₂
  have lin := isLinear hN; have t0 := Nat.pos_of_mul_pos_right h.large.pos; have ov := (L.over_small h.lt p.ker).add; have big := large.scale.big
  have pow : Λ + 1 ≤ Λ ^ 30 := le_trans (by nlinarith only [big]) (pow_le_pow_right₀ (by linarith only [big]) (by simp : 2 ≤ 30))
  have row a : grid (t * q) 0 b 0 + tick .one q a = grid (t * q) (t * a) b 0 := by ext1 i; cases i <;> simp [grid]; field_simp
  have corner K : g + L.up 3 + grid (t * q) 0 b 0 + L.up K = g + grid (t * q) 0 b 0 + L.up (K + 3) := by rw [L.up_add]; abel
  replace embeds a (l : a ≤ q) := embeds _ (tick_le l)
  replace size := (size.and sum).mono fun K k a (l : a ≤ q) => show ∑ j ∈ range (K + 1), exc (g + grid (t * q) (t * a) b 0) ↓⊤ ↓(L.small p.ker j) ≤ Λ * m * K by
    grw [sum_le_sum fun j _ => h.row_le (Nat.mul_le_mul_left t l) (le_of_add_le_left lb) j, sum_add_distrib, ← mul_sum, k.1, k.2, ξ₂, Nat.cast_mul, Nat.cast_mul t,
      mul_div_mul_left _ _ (by positivity), ← large.embeds a l]
    linarith only [show 0 ≤ (n (a / q) + 1) * m * K by positivity]
  refine passes ⟨p, L, N, _⟩ (𝓨 := fun K => .range fun s : Query 𝒟₀ p L q c => s.total K 3) (fun a l => (embeds a l (g + grid (t * q) 0 b 0 + e)).choose) rfl ((hN.add _).add _)
    (by simpa [Leg.up, grid]) top m0 ⟨le_trans (by positivity) slope.1, slope.2⟩ some (fun a l => ⟨⟨?_, (embeds a l _).choose_spec.1.2⟩, ?_⟩)
    ((close.even (x := κ * m) h lin (by positivity) sum (by grw [← mul_assoc, ξ₃])).mono fun K k => add_right_comm (g + _) .. ▸ regular_coarse (k.1 b lb) t0) (fun s => ?_) fun τ k => ?_
  · grw [(embeds a l _).choose_spec.1.1]; linarith only [large.embeds a l, pow, (n (a / q)).cast_nonneg (α := ℝ)]
  · dsimp only; rw [add_assoc (g + _), row]
    exact (close.size h.lt (by gcongr) lb (size.mono fun _ k => k a l)).mono (fun _ => le_rfl) (by grw [ξ₂, ← pow, add_mul])
  · filter_upwards [close 2, close (3 + s.k)] with K x y
    refine ⟨_, ⟨s, rfl⟩, (corner K).symm ▸ (gap_query s (ov _).lt (lin.add _) (h.linear · |>.add _) (x 0 (by simp) b lb).1 fun a l => ?_).trans (by grw [← ξ₄]; linarith only [])⟩
    refine le_of_eq_of_le ?_ (y (t * a) (by gcongr) b lb).2
    rw [← row, show grid q a 0 0 = tick .one q a by simp [grid]]; congr 1; simp only [L.up_add]; abel
  obtain ⟨bounds, x, total, all⟩ := tight τ k
  refine ⟨large.scale.window ▸ bounds, ?_⟩
  filter_upwards [total, size, close 2, top (eventually_gt_atTop 0)] with K total size near (K0 : 0 < K)
  rw [corner]
  refine stable (𝒟 := 𝒟) (u := u) bounds pos small embeds slope (by positivity) θ0 (ov _) (fun j => { (all j).1.shadow with rows := fun a l => ?_ }) (all · |>.1.firm) (all · |>.2)
    (by grw [total, ← ξ₁]; linarith only [show 0 ≤ ξ * m * K by positivity]) (fun a l => ?_) (fun a la u lu => ?_) (Set.forall_mem_range.2 fun s => ?_)
  · simpa only [tick, Nat.cast_mul, mul_div_mul_left _ _ (Nat.cast_ne_zero (R := ℚ≥0) |>.2 t0.ne')] using (all j).1.shadow.rows (t * a) (by gcongr)
  · rw [add_assoc, row, ← mul_assoc]; exact size a l
  · grw [((lin.add _).add _).jump, add_zero, Steps.grid_flat, add_right_comm, ← add_assoc, add_assoc g, row, add_right_comm,
      ((lin.add _).add _).gap_slow_le ((ov _).isLinear (h.linear · |>.add _) K 3) (le_add_right (le_add_right ((tick_le lu).trans h.one))), (near _ (by gcongr) b lb).1, ← ξ₁]
    linarith only []
  let s' : Query 𝒟 p L q c := { s with isSystem := fun l => have k := s.isSystem l; ⟨k.left, k.right, k.zero, op ▸ k.op⟩ }
  exact ⟨_, fun _ => le_sup_right, rfl, (all · |>.1.query s')⟩

end FormsAsCovers.Summit.Products.Generic
