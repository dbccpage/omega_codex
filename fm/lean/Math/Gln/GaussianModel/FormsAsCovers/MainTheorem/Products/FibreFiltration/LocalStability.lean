import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FibreFiltration.FirmPreimage
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FibreFiltration.BigFibreLengths
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FibreFiltration.FirmHulls

noncomputable section

namespace FormsAsCovers.Summit.Products.Steps

open Grand.Limit Filter Topology Products.Lat Products.Lat.Stage Finset

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {W : Stage F} {g e : Point} {Λ ξ m l : ℝ}
  {𝒟 : Family W} {q K k : ℕ}

local notation "𝐞" => Dir.by Dir.one 1

theorem excess_sup_map_le (s : Finset (W.Scalar e)) (g) (I : W.Part) {J K : W.Part} (l : span e J ≤ K) : exc (g + e) (s.sup (·.endo.map I)) K ≤ #s * exc g I J := by
  grw [excess_finsetSup_le_sum₂, sum_le_card_nsmul _ _ (exc g I J) fun z _ => (excess_mono₂ le_rfl ((map_le_span z J).trans l) _).trans (z.excess_scalar_map_le ..), nsmul_eq_mul]

theorem down_finsetSup {κ : Type} (s : Finset κ) (N : κ → W.Sub) : ↓(s.sup N) = s.sup fun j => ↓(N j) :=
  apply_sup_eq_sup_comp _ principal_sup Order.Ideal.principal_bot

theorem excess_le_pencil (g s) (N V : W.Sub) : exc (g + Dir.slow.by s) ↓N ↓V ≤
    exc (g + Dir.slow.by s) ↓N ↓(univ.sup fun j => (W.vertex F.slowAxis s j).endo.push N) + 2 * exc g ↓N ↓V := by
  refine (excess_triangle₃ ..).trans (add_le_add le_rfl ?_)
  grw [down_finsetSup, excess_finsetSup_le_sum₂, sum_le_card_nsmul _ _ (exc g ↓N ↓V) fun j _ => by
    rw [← Endo.map_principal]; exact (excess_mono₂ le_rfl (Scalar.map_le (W.vertex F.slowAxis s j) _) _).trans (Scalar.excess_scalar_map_le ..)]
  simp

theorem tick_rest {a} (l : a ≤ q) : tick .one q a + Dir.one.by (1 - a / q) = 𝐞 := by rw [← Pi.single_add, add_tsub_cancel_of_le (tick_le l)]

def tilt (l : ℝ) (g : Point) (N : W.Sub) : ℝ := N.size (g + 𝐞) - l * N.size g

theorem tilt_sub {N V : W.Sub} (h : N ≤ V) : tilt l g V - tilt l g N = exc (g + 𝐞) ↓V ↓N - l * exc g ↓V ↓N := by
  simp only [tilt, excess_principal, sup_of_le_left h]; ring

namespace Shadow

variable {I J S : W.Part} {N V : W.Sub} {r : ℝ} {u : W.Endo e} (h : Shadow 𝒟 q g u N I J r)
include h

theorem exists_pull (fine : 𝒟.IsFine) (s : 𝒟.Def (g + e) S ∧ 𝒟.NoLowSlopeAbove (g + e) S (2 * r)) (a : I ≤ S) (b : S ≤ J) : ∃ V, N ≤ V ∧ Shadow 𝒟 q g u V S J (2 * r) := by
  obtain ⟨A, lin, near⟩ := exists_spans fine s.1 ((Iic q).image (tick .one q)) h.pos
  simp only [forall_mem_image, mem_Iic] at near
  have k := h.mono (r' := 2 * r) (by linarith [h.pos])
  exact ⟨u.pull A ⊔ N, le_sup_right, k.pos, k.one, s, k.right, b, fun i l => (h.rows i l).pull (add_right_comm g e _ ▸ fine.plain (s.1.span fine rfl))
    (𝒟.span_mono _ a) (𝒟.span_mono _ b) (lin.add (tick .one q i)).cast (add_right_comm g e _ ▸ (near l).1)⟩

theorem top : Shadow 𝒟 q g u ⊤ J J r := ⟨h.pos, h.one, h.right, h.right, le_rfl, fun i l =>
  have k := h.rows i l
  have t := IsLinear.top (W := W) k.linear.pos
  have a := (excess_mono₂ le_sup_left le_rfl _).trans ((excess_le_gap₂ ..).trans k.onto)
  ⟨k.slow, t, k.right, k.right, by rwa [gap, ← t.part.excess_map_eq_comap_of_isTame k.right.tame t.pos, excess_eq_zero_of_le (J := ↓⊤) (by simp), add_zero],
    by rwa [gap, excess_sup_self₂, excess_eq_zero_of_le (I := 𝒟.span _ J) le_sup_right, add_zero]⟩⟩

theorem abs_excess_sub_le₃ (k : Shadow 𝒟 q g u V S J r) (a : N ≤ V) (b : I ≤ S) {i} (l : i ≤ q) : letI t := tick .one q i
    |exc (g + t) ↓V ↓N - exc (g + e + t) (𝒟.span t S) (𝒟.span t I)| ≤ 4 * r := by
  have x := (h.rows i l).size; have y := (k.rows i l).size
  rw [excess_eq_size_sub_size_of_le (down_mono le_top), add_right_comm] at x y
  rw [excess_eq_size_sub_size_of_le (𝒟.span_mono _ h.le)] at x; rw [excess_eq_size_sub_size_of_le (𝒟.span_mono _ k.le)] at y
  rw [excess_eq_size_sub_size_of_le (down_mono a), excess_eq_size_sub_size_of_le (𝒟.span_mono _ b)]; rw [abs_le] at *; constructor <;> linarith

end Shadow

variable [NeZero d]

theorem Scale.value {Δ : Deform F} [fits : Δ.Fits 𝒟] (sc : Scale Δ.toSetup q Λ) (ε : Δ.ε ≤ Λ) (slope : l ∈ Set.Icc 0 Λ) {I J S N V r} {u : W.Endo e}
    (h : Shadow 𝒟 q g u N I J r) (k : Shadow 𝒟 q g u V S J r) (a : N ≤ V) (b : I ≤ S) : letI t := test Δ.τ Δ.w g V - test Δ.τ Δ.w g N
    Power Λ r 16 |tilt l g V - tilt l g N + Δ.ε * t - (Δ.φ 𝒟 (g + e) S - Δ.φ 𝒟 (g + e) I - (l - Δ.ε * Δ.C₀) * exc (g + e) S I)| ∧
      Power Λ r 16 (|t| - Λ * (exc g ↓⊤ ↓N + exc (g + 𝐞) ↓⊤ ↓N)) := by
  have t := sc.label Δ.bounds h k a b
  have r0 := h.pos.le
  have x := h.abs_excess_sub_le₃ k a b q.zero_le; have y := h.abs_excess_sub_le₃ k a b le_rfl
  rw [sc.last] at y; rw [show tick .one q 0 = 0 by simp, add_zero, add_zero, h.left.1.span_zero fits.fine, k.left.1.span_zero fits.fine] at x
  constructor
  · have f := ((sc.power_one_of_le (x := 5 * r) r0 (by linarith)).mul sc.shift Δ.toSetup.C₀_pos.le).mul ε Δ.pos
    refine (((((sc.power_one_of_le r0 (y.trans (by linarith))).add ((sc.power_one_of_le r0 (x.trans (by linarith))).mul slope.2 slope.1)).add (f.add f)).add (t.mul ε Δ.pos)).of_le ?_).mono
    have p := abs_le.1 (Δ.abs_phi_sub_le_of_firm h.left.1 h.left.2); have s := abs_le.1 (Δ.abs_phi_sub_le_of_firm k.left.1 k.left.2)
    have len : exc (g + e) S 𝒟.bot = exc (g + e) S I + exc (g + e) I 𝒟.bot := by
      rw [excess_eq_size_sub_size_of_le b, excess_eq_size_sub_size_of_le (h.left.1.bot_le fits.fine), excess_eq_size_sub_size_of_le (k.left.1.bot_le fits.fine)]; ring
    have both {c : ℝ} (p : 0 ≤ c) (x : ℝ) := abs_le.1 ((abs_mul c x).trans (congrArg (· * _) (abs_of_nonneg p))).le
    rw [len] at s
    have x := both slope.1 (exc g ↓V ↓N - exc (g + e) S I)
    have y := both zero_le_one (exc (g + 𝐞) ↓V ↓N - exc (g + e + 𝐞) (𝒟.span 𝐞 S) (𝒟.span 𝐞 I))
    have z := both Δ.pos (test Δ.τ Δ.w g V - test Δ.τ Δ.w g N - (Δ.test Δ.τ (g + e) S - Δ.test Δ.τ (g + e) I))
    rw [tilt_sub a, abs_le]; constructor <;> linarith [𝒟.grow_sub b .one (g + e)]
  · refine ((t.add ((sc.power_one_of_le (x := 12 * r) r0 (by linarith)).mul sc.shift Δ.toSetup.C₀_pos.le)).of_le ?_).mono
    have p := (Δ.isTest.pair h.left.1 k.left.1 b).trans (mul_le_mul_of_nonneg_left (c := 12 * r + (exc g ↓⊤ ↓N + exc (g + 𝐞) ↓⊤ ↓N)) (by
      have top g := excess_mono₂ (down_mono (le_top (a := V))) (le_refl ↓N) g
      linarith [h.left.2.lack_le fits.fine h.left.1, k.left.2.lack_le fits.fine k.left.1, abs_le.1 x, abs_le.1 y, top g, top (g + 𝐞)]) Δ.toSetup.C₀_pos.le)
    linarith [abs_sub_abs_le_abs_sub (test Δ.τ Δ.w g V - test Δ.τ Δ.w g N) (Δ.test Δ.τ (g + e) S - Δ.test Δ.τ (g + e) I),
      mul_le_mul_of_nonneg_right sc.shift (add_nonneg (excess_nonneg₃ g ↓⊤ ↓N) (excess_nonneg₃ (g + 𝐞) ↓⊤ ↓N))]

variable {L : Leg ι} {N V Q : ℕ → W.Sub} {I J S Y : ℕ → W.Part} {r : ℕ → ℝ} {u : ℕ → W.Endo e} {U : Setup F}

namespace Scale

theorem regular_big [U.Fits 𝒟] (sc : Scale U q Λ) (ov : L.Over g N) (h : ∀ j, Shadow 𝒟 q g (u j) (N j) (I j) (J j) (r j)) (sum : Λ ^ 2 * ∑ j ∈ range (K + 1), r j ≤ ξ) (k) :
    Regular q (g + L.up (K + k)) (L.big K k N) ξ := fun a t p l s m => by
  grw [add_right_comm, (ov.add _).fault_big (isIrregularityMeasure_koszul F.first _), ← sum, mul_sum]
  exact sum_le_sum fun j _ => sc.regular (h j) a t p l s m

theorem value_big {Δ : Deform F} [fits : Δ.Fits 𝒟] (sc : Scale Δ.toSetup q Λ) (ε : Δ.ε ≤ Λ) (slope : l ∈ Set.Icc 0 Λ) (ov : L.Over g N)
    (h : ∀ j, Shadow 𝒟 q g (u j) (N j) (I j) (J j) (r j)) (v : ∀ j, Shadow 𝒟 q g (u j) (V j) (S j) (J j) (r j)) (a : N ≤ V) (b : I ≤ S)
    (sum : ∑ j ∈ range (K + 1), r j ≤ ξ) (size : ∀ a ≤ q, ∑ j ∈ range (K + 1), exc (g + tick .one q a) ↓⊤ ↓(N j) ≤ m) (k) :
    letI G := g + L.up (K + k); letI t := test Δ.τ Δ.w G (L.big K k V) - test Δ.τ Δ.w G (L.big K k N)
    Power Λ ξ 17 |tilt l G (L.big K k V) - tilt l G (L.big K k N) + Δ.ε * t -
      ∑ j ∈ range (K + 1), (Δ.φ 𝒟 (g + e) (S j) - Δ.φ 𝒟 (g + e) (I j) - (l - Δ.ε * Δ.C₀) * exc (g + e) (S j) (I j))| ∧ Power Λ ξ 17 (|t| - Λ * (m + m)) := by
  have big := sc.big; have := Δ.bounds.nonneg
  have add {n} {f : ℕ → ℝ} (p : ∀ j, Power Λ (r j) n (f j)) : Power Λ ξ n (∑ j ∈ range (K + 1), f j) :=
    ⟨big, (sum_nonneg fun j _ => (p j).nonneg).trans sum, by grw [← sum, mul_sum]; exact sum_le_sum fun j _ => (p j).le⟩
  have one {N I} (ov : L.Over g N) (h : ∀ j, Shadow 𝒟 q g (u j) (N j) ((I : ℕ → _) j) (J j) (r j)) :=
    (((add fun j => (sc.irregularity_power_two_of_regular ((h j).first fits.fine).linear (sc.regular (h j)) (by have := (h j).pos; positivity)).trans ⟨big, (h j).pos.le, le_rfl⟩).mul
      (c := 2) (by linarith)).mul sc.norm).of_le (ov.test_big (fun j => ((h j).first fits.fine).linear) Δ.bounds K k)
  have t : Power Λ ξ 7 |test Δ.τ Δ.w (g + L.up (K + k)) (L.big K k V) - test Δ.τ Δ.w (g + L.up (K + k)) (L.big K k N) -
      ∑ j ∈ range (K + 1), (test Δ.τ Δ.w g (V j) - test Δ.τ Δ.w g (N j))| :=
    ((one ov h).add (one (ov.mono a) v)).of_le (le_of_eq_of_le (congrArg _ (by simp only [sum_sub_distrib]; ring)) (abs_sub _ _))
  have key j := sc.value ε slope (h j) (v j) (a j) (b j)
  constructor
  · refine (((add (key · |>.1)).of_le (abs_sum_le_sum_abs ..)).add (t.mul ((abs_of_nonneg Δ.pos).trans_le ε))).of_le ?_
    rw [← abs_mul]; refine le_of_eq_of_le (congrArg _ ?_) (abs_add_le _ _)
    rw [tilt_sub (L.big_mono a), add_right_comm g _ 𝐞, (ov.add _).excess_bigFibre_eq_sum, ov.excess_bigFibre_eq_sum]
    simp only [tilt_sub (a _)]; simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum]; ring
  · refine ((add (key · |>.2)).add t).of_le ?_
    have x := size q le_rfl; have y := size 0 q.zero_le
    rw [sc.last] at x; rw [show tick .one q 0 = 0 by simp, add_zero] at y
    rw [sum_sub_distrib, ← mul_sum, sum_add_distrib]
    refine le_trans ?_ (add_le_add le_rfl (abs_sub_abs_le_abs_sub ..))
    linarith [abs_sum_le_sum_abs (fun j => test Δ.τ Δ.w g (V j) - test Δ.τ Δ.w g (N j)) (range (K + 1)), mul_le_mul_of_nonneg_left (add_le_add y x) (by linarith : 0 ≤ Λ)]

end Scale

omit [NeZero d] in
theorem Shadow.excess_sup_bound {I J S Y : W.Part} {N V Q : W.Sub} {r : ℝ} {u : W.Endo e} (h : Shadow 𝒟 q g u N I J r) (k : Shadow 𝒟 q g u V S J (2 * r)) (b : I ≤ S)
    (lin : IsLinear g Q) (near : gap (g + e) (u.map ↓Q ⊔ I) Y ≤ r) {i} (l : i ≤ q) (s : Finset (W.Scalar (tick .one q i))) : letI t := tick .one q i
    exc (g + t) ↓V ↓(s.sup (·.endo.push Q) ⊔ N) ≤ exc (g + e + t) (𝒟.span t S) (s.sup (·.endo.map Y) ⊔ 𝒟.span t I) + (#s + 10) * r := by
  have x := h.rows i l
  set A := s.sup (·.endo.push Q) ⊔ N
  have p := (_root_.abs_le.1 (x.abs_le (A := A) (k.rows i l).linear ((IsLinear.finsetSup x.linear.pos s fun z => lin.push z.endo rfl).sup x.linear) le_sup_right)).2
  have c := (excess_le_gap₂ ..).trans (x.gap_image (k.rows i l) (𝒟.span_mono _ b))
  rw [add_right_comm g (tick .one q i)] at p c
  have f : exc (g + e + (tick .one q i)) (s.sup (·.endo.map Y) ⊔ 𝒟.span (tick .one q i) I) (u.map ↓A ⊔ 𝒟.span (tick .one q i) I) ≤ #s * r := by
    grw [excess_sup_left_le, excess_eq_zero_of_le (I := 𝒟.span (tick .one q i) I) le_sup_right, add_zero, excess_finsetSup_le_sum₂, ← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ r fun z m => (excess_mono₂ le_rfl ?_ _).trans ((z.excess_scalar_map_le ..).trans ((excess_swap_le_gap ..).trans near))
    rw [z.endo.gc.l_sup, ← z.map_comm u, z.endo.map_principal]
    exact sup_le_sup (u.gc.monotone_l (down_mono (le_sup_of_le_left (le_sup (f := (·.endo.push Q)) m)))) (le_sup_of_le_left (map_le_span z I))
  linarith [excess_triangle₃ (g + e + (tick .one q i)) (u.map ↓V ⊔ 𝒟.span (tick .one q i) I) (𝒟.span (tick .one q i) S) (u.map ↓A ⊔ 𝒟.span (tick .one q i) I),
    excess_triangle₃ (g + e + (tick .one q i)) (𝒟.span (tick .one q i) S) (s.sup (·.endo.map Y) ⊔ 𝒟.span (tick .one q i) I) (u.map ↓A ⊔ 𝒟.span (tick .one q i) I)]

omit [NeZero d] in
theorem torsion_choose (h : ∀ j, Shadow 𝒟 q g (u j) (N j) (I j) (J j) (r j)) {a n} (p : 0 < q) (l : a ≤ q) (embeds : 𝒟.Embeds .one (4 * (d + 1))⁻¹ (a / q) n) :
    ∀ j, torsion (embeds (g + e)).choose (g + tick .one q a) (N j) ≤ (2 * n + 2) * r j := fun j => by
  obtain ⟨⟨card, -⟩, key⟩ := (embeds (g + e)).choose_spec
  generalize (embeds (g + e)).choose = s at card key
  have last := (h j).rows q le_rfl
  rw [tick, div_self (by positivity)] at last
  have := key (Y := fun i => if i = 0 then I j else ⊤) (e := fun _ => r j) 1 (monotone_nat_of_le_succ (by simp))
    (fun i => by split; exacts [(h j).left.1, .top (h j).left.1.has]) rfl fun i m Z z b _ => by
      obtain rfl := Nat.lt_one_iff.1 m
      rw [inv_mul_le_iff₀ (by positivity)]; refine ((h j).left.2 z b).trans ?_
      simp only [↓reduceIte]; nlinarith [(h j).pos, d.cast_nonneg (α := ℝ)]
  simp only [sum_range_one, zero_add, one_ne_zero, ↓reduceIte] at this
  have r0 := (h j).pos
  grw [((h j).rows a l).torsion_le (I' := 𝒟.span 𝐞 (I j)) (J' := 𝒟.span 𝐞 (J j)) (by rwa [add_assoc, tick_rest l]) s,
    excess_mono₂ (inf_le_inf_right _ (𝒟.span_mono _ le_top)) le_rfl, add_right_comm g, this, card]
  linarith

omit [NeZero d] in
theorem exists_torsion (h : ∀ j, Shadow 𝒟 q g (u j) (N j) (I j) (J j) (r j)) {a n} (p : 0 < q) (l : a ≤ q) (embeds : 𝒟.Embeds .one (4 * (d + 1))⁻¹ (a / q) n) :
    ∃ s : Finset (W.Scalar (Dir.one.by (1 - a / q))), #s ≤ n ∧ ∀ j, torsion s (g + tick .one q a) (N j) ≤ (2 * n + 2) * r j :=
  ⟨_, (embeds (g + e)).choose_spec.1.1, torsion_choose h p l embeds⟩

omit [NeZero d] in
theorem excess_le_last_row (ov : L.Over g N) (h : ∀ j, Shadow 𝒟 q g (u j) (N j) (I j) (J j) (r j)) {a n} (p : 0 < q) (l : a ≤ q)
    (embeds : 𝒟.Embeds .one (4 * (d + 1))⁻¹ (a / q) n) (K k) (Z : W.Sub) : letI G := g + L.up (K + k)
    exc (G + tick .one q a) ↓Z ↓(L.big K k N) ≤ n * exc (G + 𝐞) ↓Z ↓(L.big K k N) + (2 * n + 2) * ∑ j ∈ range (K + 1), r j := by
  obtain ⟨s, card, key⟩ := exists_torsion h p l embeds
  grw [excess_le_card_mul_add_torsion s, add_assoc _ (tick .one q a), tick_rest l, add_right_comm g _ (tick .one q a), (ov.add _).fault_big (isIrregularityMeasure_torsion s), mul_sum]
  gcongr with j; exacts [excess_nonneg₃ .., key j]

end FormsAsCovers.Summit.Products.Steps
