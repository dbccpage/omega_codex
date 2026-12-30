import Gln.GaussianModel.RankTwo.Congruence.Rows.Bound.OneLine
import Gln.GaussianModel.RankTwo.Congruence.Rows.Bound.PolynomialRoots
import Gln.GaussianModel.RankTwo.Congruence.Rows.Bound.TubePointBound

noncomputable section
namespace RankTwoForms.Congruence.Rows.Bound
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Lattices Finset
open scoped Classical

variable {K : Lin} [Tensor K] [ValuedField K] {Q : Type} {p : RayPrime} {n : ℕ} {𝒱 : Ultrafilter Q} {A I : G × Q → K.Sub Unit} {R : Fld → K.Sub Unit}
  {N : K.Sub Unit} {M : Bool → K.Mod Unit} {S : Set Site} {T : Finset G} {r v ϱ D w η t c d d' δ h B s θ ρ H a a' : ℝ} {W W' β β' bad : G → ℝ}
  {Λ : Lattices.Lat}

theorem min_part_zero (x : ℝ) : min (part true x) (part false x) = 0 := by simp only [part]; grind

theorem abs_clip_sub_le_add_min (h : 0 ≤ H) (x y u : ℝ) :
    |clip H x - (H - u)| ≤ |y - 2 * H| + |min (part true (x - H) + y) (part false (x - H) + 0) - u| := by
  have : |H - clip H x - min (part true (x - H) + y) (part false (x - H) + 0)| ≤ |y - 2 * H| := by simp only [part, clip]; grind (splits := 20)
  grw [← this, ← abs_sub_le, ← abs_neg]; apply le_of_eq; congr 1; ring

theorem abs_clip_sub_add_le {κ : ℝ} (h : |κ| ≤ H) (x u : ℝ) :
    |clip H x - κ| + (κ - clip H x) ≤ 2 * ((decide (u < κ)).toNat * (κ - clip H x) + |clip (H + 1) x - u|) := by
  by_cases l : u < κ <;> simp only [l, decide_true, decide_false, Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, clip] <;>
    grind (splits := 20)

theorem regular_mono (k : Regular p T d β W) (l : d ≤ d') (e : ∀ g, β g + |W' g - W g| ≤ β' g) : Regular p T d' β' W' := by
  obtain ⟨u, a, b⟩ := k
  refine ⟨u, (le_trans (sum_le_sum fun g _ => max_le_max le_rfl ?_) a).trans (by gcongr),
    (le_trans (sum_le_sum fun g _ => max_le_max le_rfl ?_) b).trans (by gcongr)⟩ <;> linarith [e g, le_abs_self (W' g - W g), neg_abs_le (W' g - W g)]

theorem regular_near (k : Regular p T d β W) : ∃ u : Lattices.Lat → ℝ, ∑ g ∈ T, |W g - u (neighbour p g)| ≤ ∑ g ∈ T, β g + 2 * (d * #T / p ^ 2) := by
  obtain ⟨u, a, b⟩ := k
  refine ⟨u, le_trans ?_ (add_le_add le_rfl ((add_le_add a b).trans (two_mul _).ge))⟩
  simp only [← sum_add_distrib]
  exact sum_le_sum fun g _ => by clear a b; grind

variable (p 𝒱 A R c T M W β d δ h B) in
def PairRule : Prop := ∀ θ v (L : Varying K p θ v) s, L.bound = M → 0 ≤ θ → v ≤ p * B → |s| ≤ h →
  (∀ b x, θ + ∑ c ∈ L.roots, L.mass b c * close p x c ≤ B) →
    let F b g := part b (W g + s) + (∑ c ∈ L.roots, L.mass b c * close p (slope g) c + expo 𝒱 A R c (M b) (L.term b (neighbour p g)) g)
    Regular p T (d + (1 + δ) * v + 4 * p * θ) β fun g => min (F true g) (F false g)

theorem PairRule.mono (k : PairRule p 𝒱 A R M T c d δ h B W β) (l : d ≤ d') (e : ∀ g, β g ≤ β' g) : PairRule p 𝒱 A R M T c d' δ h B W β' :=
  fun θ v L s a b c d f => regular_mono (k θ v L s a b c d f) (by gcongr) (by simpa)

theorem PairRule.near (k : PairRule p 𝒱 A R M T c (p * a) δ h B W β) (hp : 0 < p.1) (hθ : θ ∈ Set.Icc 0 B) (hs : |s| ≤ h)
    (L : Bool → Lattices.Lat → K.Mod Unit) (m : ∀ b y, L b y ∈ Set.Icc (twist θ (M b)) (M b)) :
    let F b g := part b (W g + s) + expo 𝒱 A R c (M b) (L b (neighbour p g)) g
    ∃ u : Lattices.Lat → ℝ, ∑ g ∈ T, |min (F true g) (F false g) - u (neighbour p g)| ≤ ∑ g ∈ T, β g + #T * (2 * (a + 4 * B) / p) := by
  have B0 := hθ.1.trans hθ.2
  obtain ⟨u, e⟩ := regular_near (k θ 0 ⟨M, L, fun b y => (m b y).2, fun b y => (m b y).1, ∅, 0, by simp, by simp, by simp⟩ s rfl hθ.1 (by positivity) hs
    (by simpa using hθ.2))
  simp only [sum_empty, zero_add] at e
  exact ⟨u, e.trans (by grw [hθ.2]; apply le_of_eq; field_simp; ring)⟩

variable (p n 𝒱 I R S v ϱ D η t δ ρ bad) in
def GoodRows : Prop := ∀ g ∈ box 0 ρ 1, bad g < 1 → #(line ρ g) ≤ (1 + δ) * p * #(row p ρ g) ∧ ∀ φ : G → ℝ, (∀ h, φ h ∈ Set.Icc 0 1) →
  ∃ J : Inner p 𝒱 I S R t (D / n) (η * (D / n) * v * ϱ) (row p ρ g), #J.F = n ∧ (1 - η) * #(row p ρ g) ≤ #J.outside ∧
    n / p * ∑ h ∈ row p ρ g, (φ h - η) ≤ ∑ h ∈ J.inside, φ h

variable (p n w η δ H a') in
structure Sizes (C : ℝ) : Prop where
  two_le : 2 ≤ n
  margin : δ ∈ Set.Ioc 0 (1 / 2)
  error : η ∈ Set.Icc 0 (δ / 24)
  height : 0 ≤ H
  width : 0 ≤ w
  width_le : 2 * w * η ≤ δ
  eq : C = 4 * w + 4 * (H + 1)
  large_n : C / n ≤ δ / 4
  degree : 0 ≤ a'
  large_p : 3 * (2 * (C * n / δ) + 2) * (2 * (a' + 4 * (9 * (H + 1))) / p) ≤ δ

variable {C : ℝ}

theorem sum_rows_le {rows : Finset Lattices.Lat} {m : Lattices.Lat → ℝ} {μ : ℝ} (s : rows ⊆ T.image (neighbour p)) (hc : 0 ≤ c) (hμ : 0 ≤ μ)
    (hm : ∀ y, 0 ≤ m y) (large : ∀ y ∈ rows, #T ≤ c * #{g ∈ T | neighbour p g = y}) (mean : ∑ g ∈ T, m (neighbour p g) ≤ #T * μ) :
    ∑ y ∈ rows, m y ≤ c * μ := by
  rcases T.eq_empty_or_nonempty with rfl | ne
  · rw [subset_empty.1 s, sum_empty]; positivity
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < #T)
  grw [mul_left_comm, ← mean, sum_comp m (neighbour p), mul_sum, mul_sum]
  refine le_trans (sum_le_sum fun y i => ?_) (sum_le_sum_of_subset_of_nonneg s fun y _ _ => by have := hm y; positivity)
  rw [nsmul_eq_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (large y i) (hm y)

theorem card_lt_sum_close {e ε y g} (J : Inner p 𝒱 I S R t e ε {g ∈ line ρ Λ | neighbour p g = y}) (j : g ∈ J.inside) :
    #J.F < ∑ c ∈ J.F, close p (slope g) c := by
  obtain ⟨c, f, two⟩ := J.close_inside g j
  rw [card_eq_sum_ones]
  refine sum_lt_sum (fun c f => ?_) ⟨c, f, by omega⟩
  obtain ⟨h, u', rfl⟩ := mem_image.1 (J.subset f)
  have u := J.inside_subset j
  have d := J.integral h u'
  simp only [mem_filter, mem_line] at u u'
  exact one_le_close.2 ((neighbour_eq_iff p (u.1.2.trans u'.1.2.symm) d).1 (u.2.trans u'.2.symm)).2

theorem rises {I : Lattices.Lat → G × Q → K.Sub Unit} {v D : Lattices.Lat → ℝ} (z : Sizes p n w η δ H a' C)
    (k : PairRule p 𝒱 A R M (line ρ Λ) (r * ϱ) (p * a) δ h (9 * (H + 1)) W β) (hs : |s| ≤ h)
    (good : ∀ y, GoodRows p n 𝒱 (I y) R S (v y) ϱ (D y) η t δ ρ bad) {χ : Lattices.Lat → Bool} {L₀ : Lattices.Lat → K.Mod Unit} {γ : Lattices.Lat → G → ℝ}
    (gains : ∀ y, Gains p n 𝒱 A (I y) R N S r (v y) ϱ (D y) w η t (M (χ y)) (L₀ y) (γ y)) {err : G → ℝ}
    (rank : ∀ g, err g < 1 → (ultrafilterLimitMean 𝒱 fun q => exc N (A (g, q))) ≤ 2 * r) :
    Rises p n (line ρ Λ) (a + 12 * δ * (H + 1) + δ) H δ η χ (W · + s)
      (fun g => expo 𝒱 A R (r * ϱ) (M (χ (neighbour p g))) (L₀ (neighbour p g)) g) (fun g => γ (neighbour p g) g) β err bad := by
  intro φ m μ hφ hm ⟨μ0, μ1⟩ mean
  have ⟨δ0, δ1⟩ := z.margin
  have ⟨η0, η1⟩ := z.error
  have H0 := z.height
  have n0 : 0 < n := by linarith [z.two_le]
  let rows := {g ∈ line ρ Λ | bad g < 1}.image (neighbour p)
  let U y := {g ∈ line ρ Λ | neighbour p g = y}
  have each y : ∃ F, ∃ L ∈ Set.Icc (twist (3 * η) (M (χ y))) (M (χ y)), y ∈ rows → #F = n ∧ #(line ρ Λ) ≤ (1 + δ) * p * #(U y) ∧
      ∃ J : Inner p 𝒱 (I y) S R t (D y / n) (η * (D y / n) * v y * ϱ) (U y), J.F = F ∧ (1 - η) * #(U y) ≤ #J.outside ∧
        n / p * ∑ h ∈ U y, (φ h - η) ≤ ∑ h ∈ J.inside, φ h ∧ ∀ g, (ultrafilterLimitMean 𝒱 fun q => exc N (A (g, q))) ≤ 2 * r →
          (g ∈ J.inside → expo 𝒱 A R (r * ϱ) (M (χ y)) (L₀ y) g + γ y g / n ≤ expo 𝒱 A R (r * ϱ) (M (χ y)) L g + 2 * w * η / n) ∧
          (g ∈ J.outside → expo 𝒱 A R (r * ϱ) (M (χ y)) L g ≤ expo 𝒱 A R (r * ϱ) (M (χ y)) (L₀ y) g + 2 * w * η / n) := by
    by_cases i : y ∈ rows; swap
    · exact ⟨∅, _, (gains y).mem, fun j => (i j).elim⟩
    simp only [rows, mem_image, mem_filter, mem_line] at i
    obtain ⟨g, ⟨⟨b, rfl⟩, l⟩, rfl⟩ := i
    obtain ⟨J, card, most, fair⟩ := (good (neighbour p g) g b l).2 φ hφ
    obtain ⟨L, mem, rise⟩ := (gains (neighbour p g)).rise J
    exact ⟨J.F, L, mem, fun _ => ⟨card, (good (neighbour p g) g b l).1, J, rfl, most, fair, rise⟩⟩
  choose F L mem each using each
  obtain ⟨roots, mass, integral, nonneg, total, le, ord⟩ := exists_roots (ρ := ρ) (Λ := Λ) (rows := rows) (F := F) n0 (by positivity)
    (fun y i c j => by
      obtain ⟨-, -, J, e, -⟩ := each y i
      obtain ⟨g, u, e⟩ := mem_image.1 (J.subset (e ▸ j))
      exact ⟨g, (mem_filter.1 u).1, (mem_filter.1 u).2, J.integral g u, e⟩) (fun y i => (each y i).1) hm
  have degree b := (total b).trans_le (sum_rows_le (image_subset_image (filter_subset ..)) (by positivity) μ0 (fun y => (hm b y).1)
    (fun y i => (each y i).2.1) (mean b))
  let V : Varying K p (3 * η) ((1 + δ) * p * μ) := ⟨M, fun b y => if χ y = b then L y else M b,
    fun b y => by split_ifs with e; exacts [e ▸ (mem y).2, le_rfl],
    fun b y => by split_ifs with e; exacts [e ▸ (mem y).1, twist_le _ (by positivity)], roots, mass, integral, nonneg, degree⟩
  refine ⟨fun b g => ∑ c ∈ roots, mass b c * close p (slope g) c + expo 𝒱 A R (r * ϱ) (M b) (V.term b (neighbour p g)) g,
    regular_mono (k _ _ V s rfl (by positivity) ?_ hs fun b x => by linarith [le b x]) ?_ (by simp [V]), fun y ⟨g, i, e, l⟩ => ?_⟩
  · grw [δ1, μ1]; linarith [show 0 ≤ p * (H + 1) by positivity]
  · have : (2 + δ) * δ * μ + 12 * η ≤ 12 * δ * (H + 1) + δ := by grw [μ1, show 2 + δ ≤ 3 by linarith]; linarith
    linear_combination (p : ℝ) * this
  have i : y ∈ rows := mem_image.2 ⟨g, mem_filter.2 ⟨i, l⟩, e⟩
  obtain ⟨card, -, J, eq, most, fair, rise⟩ := each y i
  have small : 2 * w * η / n ≤ δ / n := by grw [z.width_le]
  refine ⟨J.inside, J.inside_subset, J.outside, J.outside_subset, by grw [← most, η1, δ1]; linarith [(#(U y)).cast_nonneg (α := ℝ)], fair,
    fun g j l b => ?_, fun g j l b => ?_⟩
  · have u := J.inside_subset j
    obtain ⟨c, f, two⟩ := J.close_inside g j
    have : n + 1 ≤ ∑ c ∈ F y, close p (slope g) c := by rw [← card, ← eq]; exact card_lt_sum_close J j
    have : m b y + m b y / n ≤ ∑ c ∈ roots, mass b c * close p (slope g) c := by
      have _ := (hm b y).1
      grw [ord b _ y i ⟨c, eq ▸ f, one_le_two.trans two.ge⟩, ← this]; apply le_of_eq; push_cast; field_simp
    simp only [V, (mem_filter.1 u).2]
    split_ifs with e
    · subst e; linarith [(rise g (rank g l)).1 j]
    · rw [expo_self_eq_zero]; linarith [show 0 ≤ δ / n by positivity]
  · obtain ⟨c, f⟩ := card_pos.1 (card ▸ n0)
    have one := eq ▸ J.close_outside g j
    simp only [V, (mem_filter.1 (J.outside_subset j)).2]
    rw [ord b _ y i ⟨c, f, (one c f).ge⟩, sum_congr rfl one, ← card_eq_sum_ones, card, div_mul_cancel₀ _ (by positivity)]
    split_ifs with e
    · subst e; linarith [(rise g (rank g l)).2 j]
    · rw [expo_self_eq_zero]; linarith [show 0 ≤ δ / n by positivity]

theorem on_line {ι : Type} (i : ι) {I : ι → G × Q → K.Sub Unit} {v D : ι → ℝ} {W₀ : G → ℝ} {W' : Bool → G → ℝ}
    (z : Sizes p n w η δ H a' C) (ha : a ≤ a') (hs : |s| + H + 1 ≤ h) (hr : 0 < r)
    (main : PairRule p 𝒱 A R M (line ρ Λ) (r * ϱ) (p * a) δ h (9 * (H + 1)) W₀ β)
    (aux : ∀ b, PairRule p 𝒱 A R (fun _ => M b) (line ρ Λ) (r * ϱ) (p * a') δ h (9 * (H + 1)) (W' b) β)
    (good : ∀ i, GoodRows p n 𝒱 (I i) R S (v i) ϱ (D i) η t δ ρ bad) (hb : ∀ g, 0 ≤ bad g)
    (rank : ∀ g, β g < 1 → (ultrafilterLimitMean 𝒱 fun q => exc N (A (g, q))) ≤ 2 * r)
    (shift : ∀ g, |expo 𝒱 A R (r * ϱ) (M true) (twist (2 * (H + 1)) (M true)) g - 2 * (H + 1)| ≤ β g) {κ : ℝ} (hκ : |κ| ≤ H)
    (mean : ∑ g ∈ line ρ Λ, (κ - clip H (W₀ g + s)) = 0) :
    let bound := ∑ g ∈ line ρ Λ, (a + 7 * C * δ + C * bad g + 6 * (2 * (C * n / δ) + 2) * β g)
    ∑ g ∈ line ρ Λ, |clip H (W₀ g + s) - κ| ≤ 2 * bound ∧
    ∀ (χ : Lattices.Lat → Bool) (γ : Lattices.Lat → G → ℝ), (∀ y g, γ y g ∈ Set.Icc 0 (4 * w)) →
      (∀ y, ∃ i L₀, Gains p n 𝒱 A (I i) R N S r (v i) ϱ (D i) w η t (M (χ y)) L₀ (γ y)) →
      ∑ g ∈ line ρ Λ, ((if |W₀ g + s| ≤ H then γ (neighbour p g) g else 0) + (χ (neighbour p g)).toNat * (κ - clip H (W₀ g + s))) ≤ bound := by
  intro bound
  have ⟨δ0, δ1⟩ := z.margin
  have ⟨η0, η1⟩ := z.error
  have H0 := z.height
  have w0 := z.width
  have a0 := z.degree
  have s0 := abs_nonneg s
  have C0 : 0 < C := by rw [z.eq]; positivity
  have β0 g := (abs_nonneg _).trans (shift g)
  have large := z.large_p
  set e := 2 * (a' + 4 * (9 * (H + 1))) / p
  obtain ⟨u, hu⟩ : ∃ u : Lattices.Lat → ℝ, ∑ g ∈ line ρ Λ, |clip (H + 1) (W₀ g + s) - u (neighbour p g)| ≤ 2 * ∑ g ∈ line ρ Λ, β g + #(line ρ Λ) * e := by
    obtain ⟨u, hu⟩ := (main.mono (d' := p * a') (by gcongr) fun _ => le_rfl).near (θ := 2 * (H + 1)) (s := s - (H + 1)) p.2.pos
      ⟨by positivity, by linarith⟩ (by grw [abs_sub, abs_of_pos (by positivity : 0 < H + 1)]; linarith)
      (fun b _ => if b then twist (2 * (H + 1)) (M b) else M b) fun b _ => by cases b <;> simpa using twist_le _ (by positivity)
    refine ⟨fun y => H + 1 - u y, ?_⟩
    grw [two_mul, add_assoc (∑ _ ∈ _, _), ← hu, ← sum_add_distrib]
    refine sum_le_sum fun g _ => ?_
    simp only [ite_true, Bool.false_eq_true, ite_false, expo_self_eq_zero, ← add_sub_assoc]
    exact (abs_clip_sub_le_add_min (by positivity) ..).trans (add_le_add (shift g) le_rfl)
  have key (χ : Lattices.Lat → Bool) (γ : Lattices.Lat → G → ℝ) (hγ : ∀ y g, γ y g ∈ Set.Icc 0 (4 * w))
      (gains : ∀ y, ∃ i L₀, Gains p n 𝒱 A (I i) R N S r (v i) ϱ (D i) w η t (M (χ y)) L₀ (γ y)) :
      ∑ g ∈ line ρ Λ, ((if |W₀ g + s| ≤ H then γ (neighbour p g) g else 0) + (χ (neighbour p g)).toNat * (κ - clip H (W₀ g + s))) +
        ∑ g ∈ line ρ Λ, |clip (H + 1) (W₀ g + s) - u (neighbour p g)| ≤ bound := by
    choose cell L₀ gains using gains
    let X g := expo 𝒱 A R (r * ϱ) (M (χ (neighbour p g))) (L₀ (neighbour p g)) g
    obtain ⟨x, hx⟩ : ∃ x : Lattices.Lat → ℝ, ∑ g ∈ line ρ Λ, |X g - x (neighbour p g)| ≤ 2 * (∑ g ∈ line ρ Λ, β g + #(line ρ Λ) * e) := by
      choose x hx using fun b => (aux b).near (θ := 3 * η) (s := 0) p.2.pos ⟨by positivity, by linarith⟩ (by rw [abs_zero]; linarith)
        (fun _ y => if χ y = b then L₀ y else M b) fun _ y => by split_ifs with e; exacts [e ▸ (gains y).mem, ⟨twist_le _ (by positivity), le_rfl⟩]
      refine ⟨fun y => x true y + x false y, le_trans ?_ ((add_le_add (hx true) (hx false)).trans (two_mul _).ge)⟩
      simp only [← sum_add_distrib, min_add_add_right, min_part_zero, zero_add]
      refine sum_le_sum fun g _ => le_of_eq_of_le (congrArg _ ?_) (abs_add_le ..)
      cases e : χ (neighbour p g) <;> simp [X, e] <;> ring
    let err g := |clip (H + 1) (W₀ g + s) - u (neighbour p g)| + |X g - x (neighbour p g)| + β g
    have rank g (l : err g < 1) := rank g (lt_of_le_of_lt (le_add_of_nonneg_left (by positivity)) l)
    have := rises (s := s - κ) z main (by grw [abs_sub]; linarith) (fun y => good (cell y)) gains rank
    simp only [← add_sub_assoc] at this
    grw [line_le (W := (W₀ · + s)) (C := C) (u := u) (x := x) this p.2.pos z.two_le z.margin η0 hκ mean
      (fun g l => Set.Icc_subset_Icc_right (by linarith) ((gains _).small g (rank g l))) (fun g => by simpa [z.eq] using hγ _ g) β0 hb z.large_n
      (le_trans (by
        rw [mul_div_assoc _ (_ + _)]
        exact mul_le_mul_of_nonneg (by linarith [show 0 ≤ C * n / δ by positivity]) (div_le_div_of_nonneg_right (by grw [δ1]; linarith) p.1.cast_nonneg)
          (by positivity) (by positivity)) large) fun _ => le_rfl]
    simp only [bound, err, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    grw [hu, hx]
    have k0 : 0 ≤ C * n / δ := by positivity
    have e0 : 0 ≤ e := by positivity
    have : 12 * δ * (H + 1) + 10 * δ + C * η + (3 * (2 * (C * n / δ) + 2) + 1) * e ≤ 7 * C * δ := by
      linarith [mul_nonneg k0 e0, mul_le_mul_of_nonneg_left η1 C0.le, congrArg (· * δ) z.eq, mul_nonneg w0 δ0.le, mul_nonneg H0 δ0.le]
    linarith [mul_le_mul_of_nonneg_left this (#(line ρ Λ)).cast_nonneg, mul_nonneg k0 (sum_nonneg fun g (_ : g ∈ line ρ Λ) => β0 g)]
  refine ⟨?_, fun χ γ hγ gains => le_trans (le_add_of_nonneg_right (by positivity)) (key χ γ hγ gains)⟩
  grw [← key (fun y => u y < κ) 0 (by simpa) fun y => ⟨i, _, gains_zero η0 w0⟩, ← add_zero (∑ _ ∈ _, |_ - κ|)]
  conv_lhs => rw [← mean]
  simp only [← sum_add_distrib, mul_sum, Pi.zero_apply, ite_self, zero_add]
  exact sum_le_sum fun g _ => abs_clip_sub_add_le hκ ..

end RankTwoForms.Congruence.Rows.Bound
