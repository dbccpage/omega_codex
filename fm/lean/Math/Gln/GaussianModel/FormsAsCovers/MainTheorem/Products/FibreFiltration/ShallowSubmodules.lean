import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FibreFiltration.LargeConstant

noncomputable section

namespace FormsAsCovers.Summit.Products.Steps

open Grand.Limit Filter Topology Products.Lat Products.Lat.Stage Finset

variable {P ι : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {W : Stage F} {g e : Point} {Λ ξ m l : ℝ}
  {𝒟 : Family W} {q K k n : ℕ} {L : Leg ι} {N V Q : ℕ → W.Sub} {I J S Y : ℕ → W.Part} {r : ℕ → ℝ} {u : ℕ → W.Endo e} {U : Setup F} {τ : ι → Transport.Test H}

local notation "𝐞" => Dir.by Dir.one 1

theorem Scale.compare (sc : Scale U q Λ) (fine : 𝒟.IsFine) (embeds : ∀ a ≤ q, ∃ n : ℕ, 2 * n + 2 ≤ Λ ∧ 𝒟.Embeds .one (4 * (d + 1))⁻¹ (a / q) n)
    (slope : l ∈ Set.Icc (3 * (d + 1) : ℝ)⁻¹ Λ) (ov : L.Over g N) (h : ∀ j, Shadow 𝒟 q g (u j) (N j) (I j) (J j) (r j))
    (v : ∀ j, Shadow 𝒟 q g (u j) (V j) (S j) (J j) (2 * r j)) (nv : N ≤ V) (is : I ≤ S) (nq : N ≤ Q) (lin : ∀ j, IsLinear g (Q j))
    (near : ∀ j, gap (g + e) ((u j).map ↓(Q j) ⊔ I j) (Y j) ≤ r j) (sum : (n + 11) * ∑ j ∈ range (K + 1), r j ≤ ξ) (loss : ∑ j ∈ range (K + 1), exc (g + e) (Y j) (S j) ≤ ξ)
    (gen : ∀ a ≤ q, letI t := tick .one q a; ∃ s : Finset (W.Scalar t), #s ≤ n ∧ ∑ j ∈ range (K + 1), exc (g + e + t) (𝒟.span t (S j)) (s.sup (·.endo.map (Y j)) ⊔ 𝒟.span t (I j)) ≤
      (if (a / q : ℚ≥0) = 1 then (4 * (d + 1) : ℝ)⁻¹ else Λ) * ∑ j ∈ range (K + 1), exc (g + e) (S j) (Y j) + Λ * ξ)
    {Z : W.Sub} {G} (row : g + L.up (K + k) = G) (first : (n + 1) * gap G ↓Z ↓(L.big K k Q) ≤ ξ) (base : ∀ a ≤ q, exc (G + tick .one q a) ↓(L.big K k N) ↓Z ≤ ξ) :
    letI y := tilt l G Z - tilt l G (L.big K k V) + Λ * (5 * ξ); ξ ≤ y ∧ ∀ a ≤ q, Power Λ y 6 (gap (G + tick .one q a) ↓(L.big K k V) ↓Z) := by
  have r0 : 0 ≤ ∑ j ∈ range (K + 1), r j := sum_nonneg fun j _ => (h j).pos.le
  have ξ0 : 0 ≤ ξ := le_trans (by positivity) sum
  have n₁ := mul_nonneg n.cast_nonneg r0; have n₂ := mul_nonneg n.cast_nonneg (gap_nonneg G ↓Z ↓(L.big K k Q))
  have each j : exc g ↓(Q j) ↓(V j) ≤ exc (g + e) (Y j) (S j) + 11 * r j ∧ exc (g + e) (S j) (Y j) ≤ exc g ↓(V j) ↓(Q j) + 11 * r j := by
    have x := (h j).first fine; have y := (v j).first fine; have z := x.gap_image y (is j)
    constructor
    · linarith [abs_le.1 (x.abs_le (lin j) y.linear (nv j)), abs_le.1 ((abs_excess_sub_le_gap_add_gap ..).trans (add_le_add (near j) z))]
    · linarith [abs_le.1 (x.abs_le y.linear (lin j) (nq j)), abs_le.1 ((abs_excess_sub_le_gap_add_gap ..).trans (add_le_add z (near j)))]
  have a₀ : exc G ↓Z ↓(L.big K k V) ≤ 3 * ξ := by
    have := ((ov.mono nv).excess_bigFibre_eq_sum K k Q).trans_le (sum_le_sum fun j _ => (each j).1)
    rw [row, sum_add_distrib, ← mul_sum] at this
    linarith [excess_triangle₃ G ↓Z ↓(L.big K k Q) ↓(L.big K k V), excess_le_gap₂ G ↓Z ↓(L.big K k Q)]
  have b₀ : ∑ j ∈ range (K + 1), exc (g + e) (S j) (Y j) ≤ exc G ↓(L.big K k V) ↓Z + 2 * ξ := by
    have := sum_le_sum (s := range (K + 1)) fun j _ => (each j).2
    rw [sum_add_distrib, ← mul_sum, ← (ov.mono nq).excess_bigFibre_eq_sum K k V, row] at this
    linarith [excess_triangle₃ G ↓(L.big K k V) ↓Z ↓(L.big K k Q), excess_le_gap₂ G ↓Z ↓(L.big K k Q)]
  have b a (le : a ≤ q) : exc (G + tick .one q a) ↓(L.big K k V) ↓Z ≤
      (if (a / q : ℚ≥0) = 1 then (4 * (d + 1) : ℝ)⁻¹ else Λ) * ∑ j ∈ range (K + 1), exc (g + e) (S j) (Y j) + (Λ * ξ + 3 * ξ) := by
    obtain ⟨s, card, key⟩ := gen a le
    let A j := s.sup (·.endo.push (Q j)) ⊔ N j
    have x := (((ov.add (tick .one q a)).mono (Z := A) fun _ => le_sup_right).excess_bigFibre_eq_sum K k V).trans_le (sum_le_sum fun j _ => (h j).excess_sup_bound (v j) (is j) (lin j) (near j) le s)
    grw [add_right_comm g, row, sum_add_distrib, ← mul_sum, card] at x
    have sub : L.big K k A ≤ s.sup (·.endo.push (L.big K k Q)) ⊔ L.big K k N := (L.big_sup (Z := N)).trans_le (sup_le (by
      rw [L.big_eq]; refine sup_le_sup (Finset.sup_le fun j m => (Endo.gc_push _).l_le (Finset.sup_le fun z mem => (Endo.gc_push _).le_u (le_sup_of_le mem ?_))) (L.big_eq.ge.trans' le_sup_right)
      rw [Scalar.push_comm, L.big_eq]; exact z.endo.gc_push.monotone_l (le_sup_of_le_left (le_sup (f := fun j => (L.embed W K k j).push (Q j)) m))) le_sup_right)
    have y := excess_mono₂ (down_mono sub) (le_refl ↓Z) (G + tick .one q a)
    have := gap_nonneg G ↓Z ↓(L.big K k Q)
    grw [principal_sup, excess_sup_left_le, base a le, down_finsetSup, sup_congr rfl fun z _ => (Endo.map_principal ..).symm, excess_sup_map_le s G _ (span_le _ ↓Z), excess_swap_le_gap G, card] at y
    linarith [excess_triangle₃ (G + tick .one q a) ↓(L.big K k V) ↓(L.big K k A) ↓Z]
  set y := tilt l G Z - tilt l G (L.big K k V) + Λ * (5 * ξ) with eq
  set μ := (4 * (d + 1) : ℝ)⁻¹ with hμ
  have μ0 : 0 < μ := by positivity
  have μ1 : μ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [d.cast_nonneg (α := ℝ)])
  have p₀ := excess_nonneg₃ G ↓(L.big K k V) ↓Z; have p₁ := excess_nonneg₃ (G + 𝐞) ↓Z ↓(L.big K k V); have p₂ := mul_nonneg μ0.le p₀
  have main : ξ + exc (G + 𝐞) ↓Z ↓(L.big K k V) + μ * exc G ↓(L.big K k V) ↓Z / 3 ≤ y := by
    have last := b q le_rfl
    grw [sc.last, ite_eq_left (div_self (mod_cast sc.wide.ne_bot)), b₀] at last
    have s g := size_sub g ↓Z ↓(L.big K k V)
    simp only [Sub.size_principal] at s; rw [eq, tilt, tilt]
    linarith [s (G + 𝐞), congrArg (l * ·) (s G), mul_le_mul slope.2 a₀ (excess_nonneg₃ ..) (by linarith [sc.big]), mul_le_mul_of_nonneg_right μ1 ξ0,
      mul_le_mul_of_nonneg_right sc.big ξ0, mul_le_mul_of_nonneg_right (show 4 / 3 * μ ≤ l from le_of_eq_of_le (by rw [hμ]; field_simp) slope.1) p₀]
  have le : ξ ≤ y := by linarith
  have one := sc.unit (ξ0.trans le); have Λ0 : 0 ≤ Λ := by linarith [sc.big]
  have D : Power Λ y 2 (∑ j ∈ range (K + 1), exc (g + e) (S j) (Y j)) := ((one.mul sc.dim).add (sc.power_one_of_le (x := 2 * ξ) one.nonneg (by linarith))).of_le (b₀.trans (by
    have : μ * exc G ↓(L.big K k V) ↓Z ≤ 5 * y := by linarith
    rw [hμ, inv_mul_le_iff₀ (by positivity)] at this; linarith))
  refine ⟨le, fun a m => ?_⟩
  obtain ⟨c, small, emb⟩ := embeds a m
  have := excess_le_last_row (ov.mono nv) v sc.wide.pos m emb K k Z
  rw [row, ← mul_sum] at this
  exact ((((D.mul (by split <;> linarith [sc.big]) (by split <;> positivity)).add (((one.of_le le).mul le_rfl).add (sc.power_one_of_le one.nonneg (by linarith)))).of_le (b a m)).add
    ((((one.of_le (by linarith)).mul (by linarith [c.cast_nonneg (α := ℝ)])).add ((one.of_le (by linarith)).mul small)).of_le this)).mono

omit [NeZero d] in
theorem abs_tilt_le (p : 0 ≤ l) (g) (A B : W.Sub) : |tilt l g A - tilt l g B| ≤ gap (g + 𝐞) ↓A ↓B + l * gap g ↓A ↓B := by
  have s g : |A.size g - B.size g| ≤ gap g ↓A ↓B := by simpa only [gap_self, add_zero, excess_principal, sup_bot_eq, Sub.size_bot, sub_zero] using abs_excess_sub_le_gap_add_gap g ↓A ↓B ↓⊥ ↓⊥
  grw [tilt, tilt, sub_sub_sub_comm, ← mul_sub, abs_sub, abs_mul, abs_of_nonneg p, s, s]

def HasModels (M : Margins) (𝓨 : Set W.Sub) (Good : W.Sub → Prop) (g : Point) (B : W.Sub) (m : ℝ) : Prop := ∀ ⦃Z⦄, M.IsShallow 𝓨 g B Z m →
  ∃ S, Good S ∧ IsLinear g S ∧ Regular M.q g S (M.ε * m) ∧ ∀ a ≤ M.q, gap (g + tick .one M.q a) ↓S ↓Z ≤ M.C * (M.growth g B Z + M.C * M.ε * m)

theorem Scale.isStable {ε δ ζ c q' η 𝓨} {Good : W.Sub → Prop} {A B : W.Sub} (sc : Scale U q Λ) (b : F.Bounds U.w τ U.A) (slope : l ∈ Set.Icc 0 Λ) (ε0 : 0 ≤ ε) (small : Λ ^ 30 * ε ≤ 1)
    (le : Λ ^ 30 * ξ ≤ ε * m ∧ Λ ^ 30 * ξ ≤ δ * m ∧ ζ * m ≤ ξ) (lin : IsLinear g A) (reg : Regular q g A ξ) (slow : 1 ≤ g .slow)
    (near : ∀ a ≤ q, ∀ s < q, gap (g + grid q a 0 s) ↓A ↓B ≤ ξ ∧ jump (g + grid q a 0 s) B ≤ ξ)
    (mean : Power Λ ξ 18 |tilt l g (⊤ : W.Sub) - tilt l g A + ε * (test τ U.w g (⊤ : W.Sub) - test τ U.w g A)|)
    (model : ∀ ⦃Z⦄, Margins.IsShallow ⟨q, Λ ^ 30, ε, δ, ζ, c, q', η, l⟩ 𝓨 g B Z m → ∃ S, Good S ∧ IsLinear g S ∧ Regular q g S ξ ∧
      Power Λ ξ 18 (-(tilt l g S - tilt l g A + ε * (test τ U.w g S - test τ U.w g A))) ∧ Power Λ ξ 17 (|test τ U.w g S - test τ U.w g A| - Λ * (Λ * m + Λ * m)) ∧
      letI y := tilt l g Z - tilt l g S + Λ * (5 * ξ); ξ ≤ y ∧ ∀ a ≤ q, Power Λ y 6 (gap (g + tick .one q a) ↓S ↓Z)) :
    letI M : Margins := ⟨q, Λ ^ 30, ε, δ, ζ, c, q', η, l⟩; M.IsStable τ 𝓨 g B m ∧ HasModels M 𝓨 Good g B m := by
  have rows a (l : a ≤ q) : gap (g + tick .one q a) ↓A ↓B ≤ ξ := by simpa [grid] using (near a l 0 sc.wide.pos).1
  have ξ0 := (gap_nonneg ..).trans (rows q le_rfl); have one := sc.unit ξ0; have big := sc.big
  have pow : Λ ^ 3 ≤ Λ ^ 30 := pow_le_pow_right₀ (by linarith) (by simp)
  have ε1 : ε ≤ Λ := by nlinarith [mul_le_mul_of_nonneg_right (one_le_pow₀ (by linarith) : 1 ≤ Λ ^ 30) ε0]
  have both (x : ℝ) := abs_le.1 ((abs_mul ε x).trans (congrArg (· * _) (abs_of_nonneg ε0))).le
  have t := (((one.of_le (sc.last .one ▸ rows q le_rfl)).add ((one.of_le (y := gap g ↓A ↓B) (by simpa [grid] using (near 0 q.zero_le 0 sc.wide.pos).1)).mul slope.2 slope.1)).of_le
    (abs_tilt_le slope.1 g A B)).add ((sc.close b lin reg near).2.1.mul ε1)
  have t₁ := abs_le.1 (le_refl |tilt l g A - tilt l g B|); have t₂ := both (test τ U.w g A - test τ U.w g B)
  suffices key : ∀ ⦃Z⦄, Margins.IsShallow ⟨q, Λ ^ 30, ε, δ, ζ, c, q', η, l⟩ 𝓨 g B Z m → ∃ y, y ≤ tilt l g Z - tilt l g B + Λ ^ 30 * ε * m ∧
      -(δ * m) ≤ tilt l g Z - tilt l g B + ε * (test τ U.w g Z - test τ U.w g B) ∧ Power Λ y 30 (Stage.quotientIrregularity U.w g Z) ∧
      (∀ a, ∀ t > 0, a + (F.r₁ + 1) * t ≤ q → Power Λ y 30 (Stage.fault (W.vertex F.first (t / q)) (g + grid q a 0 0) Z ⊤)) ∧
      ∃ S, Good S ∧ IsLinear g S ∧ Regular q g S ξ ∧ ∀ a ≤ q, Power Λ y 6 (gap (g + tick .one q a) ↓S ↓Z) by
    refine ⟨⟨?_, fun Z h => ?_, fun Z h => ?_, fun Z h => ?_⟩, fun Z h => ?_⟩ <;> simp only [Margins.growth, Margins.label, ← sc.window]
    · rw [← tilt_sub le_top, abs_le]
      constructor <;> linarith [((mean.add t).mono (m := 30)).le, le.2.1,
        abs_le.1 (le_refl |tilt l g (⊤ : W.Sub) - tilt l g A + ε * (test τ U.w g (⊤ : W.Sub) - test τ U.w g A)|)]
    all_goals obtain ⟨y, x, v, f, k, S, good, lin, reg, gaps⟩ := key h; rw [← tilt_sub h.le]
    exacts [by linarith [f.nonneg], ⟨by grw [f.le, x], fun a t p l => by grw [(k a t p l).le, x]⟩, v,
      ⟨S, good, lin, fun a t p l s k => (reg a t p l s k).trans (one.mono.le.trans le.1), fun a l => by grw [((gaps a l).mono (m := 30)).le, x]⟩]
  intro Z h
  obtain ⟨S, good, lin, reg, low, label, y₀, gaps⟩ := model h
  set y := tilt l g Z - tilt l g S + Λ * (5 * ξ) with eq
  have unit := sc.unit (ξ0.trans y₀)
  have up : ξ ≤ Λ ^ 8 * y := y₀.trans unit.mono.le
  obtain ⟨f₁, f₂, f₃⟩ := sc.close (N := Z) (r := Λ ^ 8 * y) b lin (fun a t p l s k => (reg a t p l s k).trans up) fun a l s k =>
    ⟨((((gaps a l).mul (c := 2) (by linarith)).add unit).of_le (by
      have z := h.linear a l s k
      have x := ((lin.add (tick .one q a)).sits (s := s / q) (((div_lt_one (mod_cast k.pos)).2 (mod_cast k)).trans_le (le_add_right slow))).eq
      simp only [grid_flat, ← add_assoc, gap] at z ⊢
      linarith [excess_le_pencil (g + tick .one q a) (s / q) S Z, excess_le_pencil (g + tick .one q a) (s / q) Z S, le.2.2])).le, (h.jump a l s k.le).trans (le.2.2.trans up)⟩
  have lift : Power Λ y 8 (Λ ^ 8 * y) := { unit with le := le_rfl }
  have all := (low.add t).add ((sc.power_one_of_le (x := 5 * ξ) ξ0 (by linarith)).mul le_rfl)
  refine ⟨y, ?_, ?_, (f₁.trans lift).mono, fun a t p l => ((f₃ a t p l).trans lift).mono, S, good, lin, reg, gaps⟩
  · linarith [((all.add (label.mul ε1)).mono (m := 30)).le, both (test τ U.w g S - test τ U.w g A), le.1,
      mul_le_mul_of_nonneg_right (show 2 * Λ ^ 2 + 1 ≤ Λ ^ 30 from le_trans (by nlinarith only [big, sq_nonneg Λ]) pow) (le_trans (by positivity) le.1)]
  · linarith [(all.mono (m := 30)).le, both (test τ U.w g S - test τ U.w g Z), le.2.1, mul_le_mul_of_nonneg_left ((f₂.trans lift).mono (m := 30)).le ε0,
      mul_le_mul_of_nonneg_right small unit.nonneg]

set_option maxHeartbeats 400000 in
theorem exists_stable {n} (large : IsLarge U q n Λ) : letI C := Λ ^ 30; ∀ ε > 0, C * ε ≤ 1 → ∀ δ > 0, ∃ ζ > 0,
    ∀ {W : Stage F} {𝒟 : Family W} [U.Fits 𝒟] {τ} (b pos small) {c q' η l} {𝓨 : Set W.Sub} {L : Leg ι} {g e K k m ρ} {B : W.Sub} {N : ℕ → W.Sub} {I J : ℕ → W.Part} {r : ℕ → ℝ}
      {u : ℕ → W.Endo e} (embeds : ∀ a ≤ q, 𝒟.Embeds .one (4 * (d + 1))⁻¹ (a / q) (n (a / q))), l ∈ Set.Icc (3 * (d + 1) : ℝ)⁻¹ (3 * (d + 1)) → 0 < m → 0 < ρ → L.Over g N →
      (∀ j, Shadow 𝒟 q g (u j) (N j) (I j) (J j) (r j)) → (∀ j, ρ ≤ r j ∧ 𝒟.NoLowSlopeAbove (g + e) (I j) ρ ∧ 𝒟.NoLowSlopeAbove (g + e) (J j) ρ) →
      (∀ j, Deform.IsTight ⟨U, τ, b, ε, pos, small⟩ 𝒟 (l - ε * U.C₀) (g + e) (I j) (J j) (r j)) → ∑ j ∈ range (K + 1), r j ≤ ζ * m →
      (∀ a ≤ q, ∑ j ∈ range (K + 1), exc (g + tick .one q a) ↓⊤ ↓(N j) ≤ Λ * m) → letI G := g + L.up (K + k)
      (∀ a ≤ q, ∀ s ≤ q, gap (G + grid q a 0 s) ↓B ↓(L.big K k N) + jump (G + grid q a 0 s) B ≤ ζ * m) →
      (∀ s ∈ 𝓨, ∃ Q ≥ N, L.big K k Q = s ∧
        ∀ j, IsLinear g (Q j) ∧ ∃ Y ∈ Set.Icc (I j) (J j), 𝒟.Def (g + e) Y ∧ gap (g + e) ((u j).map ↓(Q j) ⊔ I j) Y ≤ r j) →
      letI M : Margins := ⟨q, C, ε, δ, ζ, c, q', η, l⟩
      M.IsStable τ 𝓨 G B m ∧ HasModels M 𝓨 (fun S => ∀ a l, torsion (embeds a l (g + e)).choose (G + tick .one q a) S ≤ ε * m) G B m := by
  intro ε ε0 tiny δ δ0
  obtain ⟨sc, cΛ, nΛ⟩ := large
  have trim := exists_trimmed U; have big := sc.big; have d0 := d.cast_nonneg (α := ℝ)
  obtain ⟨ξ, ξ0, le⟩ := exists_pos_mul_lt (lt_min (lt_min ε0 δ0) (by positivity : 0 < Λ ^ 30)) (Λ ^ 30)
  rw [lt_min_iff, lt_min_iff, mul_lt_iff_lt_one_right (by positivity)] at le
  obtain ⟨t, trim⟩ := trim ((Iic q).image fun a : ℕ => a / q) (ξ / (4 * Λ)) (by positivity)
  obtain ⟨ζ, ζ0, zt⟩ := exists_pos_mul_lt ξ0 (2 * t + 11 + 2 * Λ ^ 2)
  refine ⟨ζ, ζ0, fun {W 𝒟} fits τ b pos small c q' η l 𝓨 L g e K k m ρ B N I J r u embeds slope m0 ρ0 ov h firm tight sum size near query => ?_⟩
  have zm := mul_le_mul_of_nonneg_right zt.le m0.le; have z₁ : 0 ≤ t * (ζ * m) := (by positivity); have z₂ := mul_pos ζ0 m0
  have lΛ : l ≤ Λ := by linarith [slope.2, sc.dim]
  have l0 : 0 ≤ l := le_trans (by positivity) slope.1
  have z₃ : 0 ≤ Λ ^ 2 * (ζ * m) := by positivity
  have z₄ := mul_le_mul_of_nonneg_left sum (sq_nonneg Λ)
  let Δ : Deform F := ⟨U, τ, b, ε, pos, small⟩
  have ε1 : ε ≤ Λ := by nlinarith only [big, tiny, mul_le_mul_of_nonneg_right (one_le_pow₀ (by linarith) : 1 ≤ Λ ^ 30) pos]
  have close a (l : a ≤ q) s (lt : s < q) : gap (g + L.up (K + k) + grid q a 0 s) ↓(L.big K k N) ↓B ≤ ξ * m ∧ jump (g + L.up (K + k) + grid q a 0 s) B ≤ ξ * m := by
    rw [gap_comm]; constructor <;> linarith [near a l s lt.le, jump_nonneg (g + L.up (K + k) + grid q a 0 s) B, gap_nonneg (g + L.up (K + k) + grid q a 0 s) ↓B ↓(L.big K k N)]
  have lin j := ((h j).first fits.fine).linear
  refine sc.isStable (ξ := ξ * m) b ⟨l0, lΛ⟩ pos tiny ⟨by grw [← mul_assoc, le.1.1], by grw [← mul_assoc, le.1.2], by linarith⟩ (ov.isLinear lin K k)
    (sc.regular_big ov h (by linarith) k) (le_add_right (h 0).one) close ?_ fun Z z => ?_
  · have v := (Scale.value_big (Δ := Δ) (V := ⊤) (ξ := ξ * m) sc ε1 ⟨l0, lΛ⟩ ov h (h · |>.top) le_top (h · |>.le) (by linarith) size k).1
    have x := abs_tilt_le l0 (g + L.up (K + k)) ⊤ (L.big K k (⊤ : ℕ → W.Sub))
    rw [ov.gap_top, add_right_comm g, (ov.add _).gap_top, mul_zero, add_zero, abs_nonpos_iff, sub_eq_zero] at x
    have y := (ov.mono le_top).test_big (fun j => .top (lin j).pos) b K k
    simp only [Pi.top_apply, irregularity_top_eq_zero (lin 0).pos, sub_self, sum_const_zero, sub_zero, mul_zero, abs_nonpos_iff, sub_eq_zero] at y
    rw [x, y]; refine (v.add (sc.unit v.nonneg)).of_le (sub_le_iff_le_add.1 ((sub_le_sub_left ?_ _).trans (abs_sub_abs_le_abs_sub ..)))
    refine (abs_sum_le_sum_abs ..).trans (le_trans (sum_le_sum (g := r) fun j _ => abs_le.2 ?_) (by linarith))
    constructor <;> linarith [(tight j).top, (tight j).least (h j).right.1 (h j).le le_rfl]
  obtain ⟨s, known, first⟩ := z.near
  obtain ⟨Q, nq, rfl, all⟩ := query s known
  choose linQ Y mem isDef image using all
  obtain ⟨S, is, sj, good, loss, gen⟩ := trim (K := K + 1) ρ ρ0 (2 * Λ * m) (by positivity) (fun j => ⟨(h j).left.1, isDef j, (h j).right.1, (firm j).2⟩)
    (mem · |>.1) (mem · |>.2) (forall_mem_image.2 fun a l => ⟨tick_le (mem_Iic.1 l), by
      have := sum_le_sum (s := range (K + 1)) fun j _ => (abs_sub_le_iff.1 ((h j).rows a (mem_Iic.1 l)).size).2
      rw [sum_sub_distrib, ← mul_sum, add_right_comm g] at this
      linarith [size a (mem_Iic.1 l), mul_le_mul_of_nonneg_right (show ξ ≤ Λ by linarith [le.2]) m0.le]⟩)
  rw [show ξ / (4 * Λ) * (2 * Λ * m) = ξ * m / 2 by field_simp; ring] at loss gen
  choose V nv v using fun j => (h j).exists_pull fits.fine ((good j).imp_right (·.mono (by linarith [(firm j).1]))) (is j) (sj j)
  have two j : r j ≤ 2 * r j := by linarith [(h j).pos]
  obtain ⟨value, label⟩ := Scale.value_big (Δ := Δ) (ξ := ξ * m) (K := K) sc ε1 ⟨l0, lΛ⟩ ov (fun j => (h j).mono (two j)) v nv is (by rw [← mul_sum]; linarith) size k
  have few a (l : a ≤ q) : ∑ j ∈ range (K + 1), (2 * n (a / q) + 2) * (2 * r j) ≤ ε * m := by
    grw [← mul_sum, ← mul_sum, sum, nΛ a l]
    linarith only [mul_le_mul_of_nonneg_right ((le_mul_of_one_le_left ξ0.le (one_le_pow₀ (by linarith only [big]))).trans le.1.1.le) m0.le, zm, z₁, z₂,
      mul_nonneg (sq_nonneg (Λ - 1)) z₂.le, z₃]
  have tors a (l : a ≤ q) := (((ov.mono nv).add (tick .one q a)).fault_big (isIrregularityMeasure_torsion (embeds a l (g + e)).choose) K k).trans
    ((sum_le_sum fun j _ => torsion_choose v sc.wide.pos l (embeds a l) j).trans (few a l))
  refine ⟨L.big K k V, fun a l => (congrArg (torsion _ · _) (add_right_comm g _ _)).trans_le (tors a l), ?_⟩
  refine ⟨(ov.mono nv).isLinear (fun j => ((v j).first fits.fine).linear) K k, sc.regular_big (ov.mono nv) v (by rw [← mul_sum]; linarith) k,
    (value.add (sc.unit value.nonneg)).of_le ?_, label, sc.compare (n := t) fits.fine (fun a l => ⟨_, nΛ a l, embeds a l⟩) ⟨slope.1, lΛ⟩ ov h v nv is nq linQ image
      (by grw [sum]; linarith) (by linarith) (fun a l => (gen _ (mem_image_of_mem _ (mem_Iic.2 l))).imp fun s x => ⟨x.1, x.2.trans ?_⟩) rfl ?_
      fun a l => (excess_mono₂ le_rfl (down_mono z.le) _).trans ((excess_le_gap₂ ..).trans (by simpa [grid] using! (close a l 0 sc.wide.pos).1))⟩
  · have := sum_le_sum (s := range (K + 1)) fun j _ => (tight j).least (good j).1 (is j) (sj j)
    grw [← neg_le_abs, sum_sub_distrib]; rw [sum_add_distrib] at this; linarith
  · grw [first]; linarith
  · have := card_nsmul_le_sum (range (K + 1)) r ρ fun j _ => (firm j).1
    rw [card_range, nsmul_eq_mul] at this
    exact add_le_add (mul_le_mul_of_nonneg_right (by split; exacts [le_rfl, cΛ]) (sum_nonneg fun _ _ => excess_nonneg₃ ..)) (mul_le_mul cΛ (by linarith) (by positivity) (by positivity))

end FormsAsCovers.Summit.Products.Steps
