import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FirstSlices.Minimisers
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FirstSlices.DefinableModules
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FirstSlices.TwistPowerGrowth

set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Products.First

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Finset Filter Topology Order.Ideal Products.Lat Products.Lat.Stage

variable {P ι : Type} [Divisors P] {d e k q : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {W : Stage F} {Δ : Deform F} {𝒟 : Family W}
  {g t : Point} {I J T : W.Part} {S N : W.Sub} {u ω τ ε ξ : ℝ} {B : Finset ℚ≥0} {σ b b₀ b₁ : ℚ≥0} {x : Fin (e + 1) → W.Scalar (σ • ray)}
  {Z : ∀ b, Fin q → W.Scalar ((b - b₀) • ray)} {V : ℕ → W.Part}

theorem ray_slow (b : ℚ≥0) : (b • ray) .slow = 0 := by simp [ray]

theorem add_ray (g : Point) (l : b₀ ≤ b) : g + b₀ • ray + (b - b₀) • ray = g + b • ray := by rw [add_assoc, ← add_smul, add_tsub_cancel_of_le l]

theorem span_sweep {κ : Type} [Fintype κ] (z : κ → W.Scalar t) (s) (I : W.Part) : span s (sweep z I) = sweep z (span s I) := by
  simp only [sweep, sup_univ_eq_iSup, span_iSup, Endo.map_span]

theorem def_sweep {κ : Type} [Fintype κ] (fine : 𝒟.IsFine) (h : 𝒟.Def g I) (s : t .slow = 0) (z : κ → W.Scalar t) : 𝒟.Def (g + t) (sweep z I ⊔ 𝒟.bot) :=
  sup_induction (p := fun I => 𝒟.Def (g + t) (I ⊔ 𝒟.bot)) ((bot_sup_eq 𝒟.bot).symm ▸ .bot (h.has.add t))
    (fun I a J b => sup_sup_distrib_right I J _ ▸ a.sup b) fun _ _ => h.map s (fine.scalar _)

variable (Δ 𝒟) in
def whole (g : Point) (u : ℝ) (T : W.Part) : ℝ := penalisedRank Δ 𝒟 g u T - penalisedRank Δ 𝒟 g u 𝒟.bot

variable (𝒟 e g B b₀ Z) in
structure IsSlice (b₁ : ℚ≥0) (T I : W.Part) (N : W.Sub) (ξ : ℝ) : Prop extends IsInner 𝒟 (g + b₀ • ray) I N where
  near : ∀ a ∈ ({0, 1} : Finset ℚ≥0), ∀ b ∈ B, gap (g + Dir.one.by a + b • ray) (principal N) (𝒟.span (Dir.one.by a) (sweep (Z b) I)) ≤ ξ * b ^ e
  length : ∀ b ∈ B, |exc (g + b • ray) T (principal N) / b ^ e - exc (g + b₀ • ray) T I / b₀ ^ e| ≤ ξ
  late : ∀ a ∈ ({0, 1} : Finset ℚ≥0), ∀ b ∈ B,
    exc (g + Dir.one.by a + b • ray) T (principal N) / b ^ e ≤ exc (g + Dir.one.by a + b₁ • ray) T (principal N) / b₁ ^ e + ξ

theorem excess_sup_bot (l : Sits g 𝒟.bot J) (I) : exc g (I ⊔ 𝒟.bot) J = exc g I J := by
  linarith [excess_sup_left_le g I 𝒟.bot J, l.eq, excess_mono₂ (le_sup_left (a := I) (b := 𝒟.bot)) (le_refl J) g]

theorem Densities.sweep_le (D : Densities e ray g S B b₀ b₁ x Z ε) (l : 𝒟.bot ≤ I) (m : b ∈ insert b₁ B) :
    exc (g + b • ray) (principal S ⊔ 𝒟.bot) (sweep (Z b) I ⊔ 𝒟.bot) / b ^ e ≤ exc (g + b₀ • ray) (principal S ⊔ 𝒟.bot) I / b₀ ^ e + ε := by
  rw [excess_sup_bot (.of_le le_sup_right), excess_sup_bot (.of_le l)]
  simpa only [sup_of_le_left l] using D.dense b m I 𝒟.bot

theorem excess_add_of_chain (a : Sits g I J) (b : Sits g J T) : exc g T I = exc g T J + exc g J I := by
  linarith [size_sub g T I, size_sub g T J, size_sub g J I, a.eq, b.eq, (a.trans b).eq]

theorem exists_inner {g'} (fine : 𝒟.IsFine) (plain : 𝒟.Atom = ⊥) (l : 𝒟.low .slow < g' .slow) (half : g' + Dir.slow.by 2⁻¹ = g) (h : 𝒟.Def g I) (s : Finset Point)
    (pos : 0 < ε) : ∃ N, IsInner 𝒟 g I N ∧ ∀ t ∈ s, exc (g + t) (span t I) (principal N) ≤ ε := by
  subst half
  have k := def_lower h plain l
  obtain ⟨g₀, δ, J, N, eq, δp, j, spans, le, near, tame, t, mem, -, gen⟩ := k.exists_module fine plain (s.image (Dir.slow.by 2⁻¹ + ·)) pos
  have mod : IsModule 𝒟 g' (principal N) := eq ▸ (IsModule.of_spans j spans).add fine δ
  replace tame t : N.IsTame (g' + t) := by rw [← eq, add_assoc]; exact tame _
  have same t := Agree.of_gap ((fine.plain k).gap_slow t 2⁻¹)
  refine ⟨N, ⟨mod.add fine _, .gen (δ := δ + Dir.slow.by 2⁻¹) (by rw [← add_assoc, eq]) j.has.pos (δp · |>.trans_le le_self_add) mem gen, fun t => ?_, fun t => ?_,
    fun _ e => (add_right_cancel e).symm ▸ ⟨mod, tame⟩⟩, fun t m => ?_⟩ <;> rw [add_assoc]
  · exact tame _
  · exact (mod.gen _).trans (.trans (.span (eq ▸ (Agree.of_gap (spans δ)).1.mono le_rfl le) _) (same t).1)
  · exact ((same t).exc (.refl _)).ge.trans (near _ (mem_image_of_mem _ m))

variable [fits : Δ.Fits 𝒟]

theorem exists_isSlice (plain : 𝒟.Atom = ⊥ ∧ ∃ g' : Point, 𝒟.low .slow < g' .slow ∧ g' + Dir.slow.by 2⁻¹ = g + b₀ • ray)
    (top : principal S ⊔ 𝒟.bot = T) (h : 𝒟.Def (g + b₀ • ray) I) (l : I ≤ T) (pos : 0 < ε) (z : 0 ≤ ξ) (p₀ : 0 < b₀) (slope : u ≤ steep d)
    (D : ∀ a ∈ ({0, 1} : Finset ℚ≥0), Densities e ray (g + Dir.one.by a) S B b₀ b₁ x Z ε ∧
      ∃ c, ∀ b ∈ insert b₁ B, |exc (g + Dir.one.by a + b • ray) T 𝒟.bot / b ^ e - c| ≤ ε)
    (low : ∀ b ∈ insert b₁ B, b₀ ≤ b ∧ IsLowSubspace Δ 𝒟 (g + b • ray) u (𝒟.span ((b - b₀) • ray) I) (ε * b ^ e) ∧
      exc (g + b₀ • ray) T I / b₀ ^ e + ε ≤ exc (g + b • ray) T (𝒟.span ((b - b₀) • ray) I) / b ^ e + ξ) :
    ∃ N₀, IsInner 𝒟 (g + b₀ • ray) I N₀ ∧ ∀ N ≥ N₀, IsInner 𝒟 (g + b₀ • ray) I N → IsSlice e 𝒟 g B b₀ Z b₁ T I N (2 * steep d * ξ + 6 * ε) := by
  have fine := fits.fine
  have base := h.bot_le fine
  obtain ⟨plain, _, above, half⟩ := plain
  obtain ⟨N₀, inner, near⟩ := exists_inner fine plain above half h (image₂ (fun a b => (b - b₀) • ray + Dir.one.by a) {0, 1} (insert b₁ B)) (ε := ε * b₀ ^ e) (by positivity)
  refine ⟨N₀, inner, fun N large inner => ?_⟩
  have ⟨mod, _, _, sits, _⟩ := inner
  have row a b (m : b ∈ insert b₁ B) : g + b₀ • ray + ((b - b₀) • ray + Dir.one.by a) = g + Dir.one.by a + b • ray := by
    rw [← add_assoc, add_ray g (low b m).1, add_right_comm]
  have big b (m : b ∈ insert b₁ B) : (0 : ℝ) < b ^ e := have := p₀.trans_le (low b m).1; by positivity
  have inside t : 𝒟.span t I ≤ T := (sup_le (span_le ..) base).trans l
  have sub b : sweep (Z b) I ⊔ 𝒟.bot ≤ 𝒟.span _ I := sup_le_sup_right (sweep_le ..) _
  have zero : g + Dir.one.by 0 = g := by simp
  have dense b m := (zero ▸ (D 0 (by simp)).1).sweep_le (b := b) base m
  rw [top] at dense
  have first b (m : b ∈ insert b₁ B) : exc (g + b • ray) (𝒟.span ((b - b₀) • ray) I) (sweep (Z b) I ⊔ 𝒟.bot) / b ^ e ≤ ξ := by
    have := dense b m
    rw [excess_add_of_chain (.of_le (sub b)) (.of_le (inside _)), add_div] at this; linarith [(low b m).2.2]
  have one : ξ ≤ 2 * steep d * ξ := le_mul_of_one_le_left z (by linarith [two_le_steep d])
  have both a (i : a ∈ ({0, 1} : Finset ℚ≥0)) b (m : b ∈ insert b₁ B) :
      exc (g + Dir.one.by a + b • ray) (principal N) (𝒟.span (Dir.one.by a) (sweep (Z b) I)) / b ^ e ≤ 2 * steep d * ξ + 2 * ε ∧
      exc (g + Dir.one.by a + b • ray) (𝒟.span (Dir.one.by a) (sweep (Z b) I)) (principal N) / b ^ e ≤ ε := by
    have f := first b m
    rw [div_le_iff₀ (big b m)] at f ⊢; rw [div_le_iff₀ (big b m)]
    constructor
    · have s := ((sits _).trans ((fine.plain h).sits_span_span ((b - b₀) • ray) (Dir.one.by a))).mono le_rfl (le_sup_left.trans (span_sup_bot (𝒟 := 𝒟) ..).ge)
      rw [row a b m] at s
      refine (s.excess_le_excess₂ (.of_le (span_sup_bot ..).le)).trans ?_
      obtain rfl | rfl : a = 0 ∨ a = 1 := by simpa using i
      · rw [zero, Dir.by, Pi.single_zero, Family.span, Family.span, span_zero, span_zero, sup_right_idem, sup_right_idem]
        exact f.trans (mul_le_mul_of_nonneg_right (by linarith) (big b m).le)
      · rw [add_right_comm]
        exact ((low b m).2.1.grow (add_ray g (low b m).1 ▸ def_sweep fine h (ray_slow _) _) (sub b) slope).trans (by nlinarith [steep_pos d])
    · rw [← row a b m, Family.span, excess_sup_bot ((mod.add fine _).bot fine)]
      exact (excess_mono₂ ((span_mono _ (sweep_le ..)).trans (span_span ..)) (Order.Ideal.principal_le_iff.2 large) _).trans ((near _ (mem_image₂_of_mem i m)).trans (by gcongr; exact (low b m).1))
  have co a b (m : b ∈ insert b₁ B) : exc (g + Dir.one.by a + b • ray) T 𝒟.bot = _ := row a b m ▸ excess_add_of_chain ((mod.add fine _).bot fine) ((sits _).mono le_rfl ((span_le ..).trans l))
  have tri g (I J K : W.Part) (b : ℚ≥0) : exc g I K / b ^ e ≤ exc g I J / b ^ e + exc g J K / b ^ e := by rw [← add_div]; gcongr; exact excess_triangle₃ ..
  refine ⟨inner, fun a i b m => ?_, fun b m => ?_, fun a i b m => ?_⟩ <;>
    have m' := mem_insert_of_mem (b := b₁) m
  · rw [← div_le_iff₀ (big b m'), gap, add_div]; linarith [both a i b m']
  · have := both 0 (by simp) b m'
    rw [zero, Dir.by, Pi.single_zero, Family.span, span_zero] at this
    have s := add_ray g (low b m').1 ▸ (sits ((b - b₀) • ray)).mono le_rfl (le_sup_left (b := 𝒟.bot))
    have k := (low b m').2.2.trans (add_le_add (div_le_div_of_nonneg_right ((Sits.of_le le_rfl).excess_le_excess₂ s) (big b m').le) le_rfl)
    exact abs_le.2 ⟨by linarith, by linarith [dense b m', tri (g + b • ray) T (sweep (Z b) I ⊔ 𝒟.bot) (principal N) b]⟩
  · obtain ⟨D, c, hom⟩ := D a i
    have s := D.sparse b m (span (Dir.one.by a) I) 𝒟.bot (top ▸ (span_le ..).trans l)
    rw [← span_sweep, ← span_sweep, ← excess_sup_self₂, ← excess_sup_self₂ _ (span ..)] at s
    have u := abs_le.1 (hom b m')
    have v := abs_le.1 (hom b₁ (mem_insert_self ..))
    rw [co a _ m', add_div] at u; rw [co a _ (mem_insert_self ..), add_div] at v
    unfold Family.span at both
    linarith [both a i b m', both a i b₁ (mem_insert_self ..), tri (g + Dir.one.by a + b • ray) (span (Dir.one.by a) (sweep (Z b) I) ⊔ 𝒟.bot) (principal N) 𝒟.bot b,
      tri (g + Dir.one.by a + b₁ • ray) (principal N) (span (Dir.one.by a) (sweep (Z b₁) I) ⊔ 𝒟.bot) 𝒟.bot b₁]

theorem exists_slices (plain : 𝒟.Atom = ⊥ ∧ ∃ g' : Point, 𝒟.low .slow < g' .slow ∧ g' + Dir.slow.by 2⁻¹ = g + b₀ • ray)
    (top : principal S ⊔ 𝒟.bot = T) (lows : ∀ t, IsLowSubspace Δ 𝒟 (g + b₀ • ray + t) (steep d) T 0)
    (total : k * ω = steep d - (steep d)⁻¹) (pos : 0 < ε) (p₀ : 0 < b₀) (τp : 0 < τ) (size : ω * exc (g + b₀ • ray) T 𝒟.bot ≤ ε * b₀ ^ e)
    (D : ∀ a ∈ ({0, 1} : Finset ℚ≥0), Densities e ray (g + Dir.one.by a) S B b₀ b₁ x Z ε ∧
      ∃ c, ∀ b ∈ insert b₁ B, |exc (g + Dir.one.by a + b • ray) T 𝒟.bot / b ^ e - c| ≤ ε)
    (mean : ∀ b ∈ insert b₁ B, b₀ ≤ b ∧ whole Δ 𝒟 (g + b₀ • ray) (steep d)⁻¹ T / b₀ ^ e ≤ whole Δ 𝒟 (g + b • ray) (steep d)⁻¹ T / b ^ e + 2 * ε) :
    ∃ (V : ℕ → W.Part) (N : ℕ → W.Sub) (ξ : ℕ → ℝ), Monotone V ∧ Monotone N ∧ V 0 = 𝒟.bot ∧ ω * ∑ j ∈ range k, ξ j ≤ steep d * (2 * (#B + 1) * (steep d + 5) + 6) * ε ∧
      ∀ j < k, Best Δ 𝒟 (g + b₀ • ray) ((steep d)⁻¹ + j * ω) T (V j) τ ∧ V j ≤ T ∧ 0 ≤ ξ j ∧ IsSlice e 𝒟 g B b₀ Z b₁ T (V j) (N j) (ξ j) := by
  have fine := fits.fine
  have t : 𝒟.Def (g + b₀ • ray) T := add_zero (g + b₀ • ray) ▸ (lows 0).1
  have big b (m : b ∈ insert b₁ B) : (b₀ : ℝ) ^ e ≤ b ^ e := by gcongr; exact (mean b m).1
  have z : (0 : ℝ) < b₀ ^ e := by positivity
  obtain ⟨τ', p, small⟩ := exists_pos_mul_lt (mul_pos pos z) (k + 1)
  obtain ⟨V, mono, zero, le, best, low⟩ := exists_lowChain lows total ((insert b₁ B).image fun b => (b - b₀) • ray)
    (forall_mem_image.2 fun _ _ => ray_slow _) (lt_min τp p)
  have chain b (m : b ∈ insert b₁ B) : IsLowChain Δ 𝒟 (g + b • ray) ω k T (𝒟.span ((b - b₀) • ray) <| V ·) τ' := add_ray g (mean b m).1 ▸
    ⟨lows _, .of_le (by rw [zero, 𝒟.span_bot]), fun _ _ l _ => .of_le (𝒟.span_mono _ (mono l)), fun j _ => .of_le (sup_le ((span_le ..).trans (le j)) (t.bot_le fine)),
      fun j l => (low _ (mem_image_of_mem _ m) j l).mono (min_le_right ..)⟩
  let y (j : ℕ) (b : ℚ≥0) := exc (g + b₀ • ray) T (V j) / b₀ ^ e + ε - exc (g + b • ray) T (𝒟.span ((b - b₀) • ray) (V j)) / b ^ e
  have nonneg j b (m : b ∈ insert b₁ B) : 0 ≤ y j b := by
    have := (D 0 (by simp)).1.sweep_le (zero ▸ mono j.zero_le) m
    rw [top, Dir.by, Pi.single_zero, add_zero] at this
    exact sub_nonneg.2 ((div_le_div_of_nonneg_right (excess_mono₂ le_rfl (sup_le_sup_right (sweep_le ..) _) _) (by positivity)).trans this)
  have range : k * ω * ε ≤ steep d * ε := mul_le_mul_of_nonneg_right (by linarith [inv_pos.2 (steep_pos d)]) pos.le
  have sum b (m : b ∈ insert b₁ B) : ω * ∑ j ∈ .range k, y j b ≤ (steep d + 5) * ε := by
    have first : slack Δ 𝒟 (g + b₀ • ray) ω k T V / b₀ ^ e ≤ 2 * ε := (div_le_iff₀ z).2 (by
      linarith [slack_le fine t zero (step_pos total).2 fun j l => (best j l).mono (min_le_right ..)])
    have last : -ε ≤ slack Δ 𝒟 (g + b • ray) ω k T (𝒟.span ((b - b₀) • ray) <| V ·) / b ^ e := (le_div_iff₀ (z.trans_le (big b m))).2 (by
      linarith [(chain b m).nonneg total, mul_le_mul_of_nonneg_left (big b m) pos.le])
    have := (mean b m).2
    simp only [y, sum_sub_distrib, sum_add_distrib, ← sum_div, sum_const, card_range, nsmul_eq_mul]
    simp only [slack, whole, div_eq_mul_inv] at first last this ⊢; linarith
  choose! N inner slice using fun j (l : j < k) => exists_isSlice (Δ := Δ) plain top (best j l).1 (le j) pos (sum_nonneg (nonneg j)) p₀ (slope_mem total l.le).2 D fun b m =>
    ⟨(mean b m).1, ((chain b m).lows j l).mono (by linarith [mul_le_mul_of_nonneg_left (big b m) pos.le, mul_nonneg k.cast_nonneg p.le]),
      sub_le_iff_le_add'.1 (single_le_sum (nonneg j) m)⟩
  refine ⟨V, partialSups N, fun j => 2 * steep d * ∑ b ∈ insert b₁ B, y j b + 6 * ε, mono, (partialSups N).2, zero, ?_, fun j l => ⟨(best j l).mono (min_le_left ..), le j,
    by positivity [sum_nonneg (nonneg j), steep_pos d], slice j l _ (le_partialSups N j) ?_⟩⟩
  · have := (sum_le_card_nsmul _ _ _ sum).trans (nsmul_le_nsmul_left (by positivity [steep_pos d]) (card_insert_le b₁ B))
    rw [← mul_sum, sum_comm, nsmul_eq_mul, Nat.cast_succ] at this
    rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left this (steep_pos d).le]
  · induction j with
    | zero => exact inner 0 l
    | succ j ih => rw [partialSups_add_one]; exact (ih (by omega)).sup (inner _ l) (mono j.le_succ)

end FormsAsCovers.Summit.Products.First
