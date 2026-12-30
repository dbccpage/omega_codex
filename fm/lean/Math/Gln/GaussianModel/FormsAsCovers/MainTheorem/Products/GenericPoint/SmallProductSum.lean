import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.GenericPoint.OperatorImages
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FibreFiltration.TelescopingTests

noncomputable section

namespace FormsAsCovers.Summit.Products.Generic

open Grand.Limit Filter Topology Products.Lat Products.Lat.Stage Finset Steps

theorem exists_units {R N : ℕ} {p : Fin N → ℝ} {E η : ℝ} (r : Option (Fin N) → ℕ → ℕ → ℝ) (p0 : ∀ i, 0 ≤ p i) (one : ∑ i, p i = 1) (E0 : 0 < E) (η0 : 0 < η)
    (r0 : ∀ i j, ∀ n < R, 0 ≤ r i j n) (sum : ∀ i j, ∑ n ∈ range R, r i j n ≤ E) : ∃ u : ℕ → ℝ, ∑ n ∈ range R, u n ≤ (2 + η⁻¹) * E ∧ ∀ n < R, 0 < u n ∧
      ∃ bad, ∑ i ∈ bad, p i ≤ η ∧ ∀ᶠ K in hyperfilter ℕ, ∀ i, (∀ k ∈ i, k ∉ bad) → ∑ j ∈ range (K + 1), r i j n ≤ (K + 1) * u n := by
  let f i n (K : ℕ) := (∑ j ∈ range (K + 1), r i j n) / (K + 1)
  have f0 i K n (m : n ∈ range R) : 0 ≤ f i n K := div_nonneg (sum_nonneg fun j _ => r0 i j n (mem_range.1 m)) (by positivity)
  have le i K : ∑ n ∈ range R, f i n K ≤ E := by
    rw [← sum_div, sum_comm, div_le_iff₀' (by positivity)]; simpa using sum_le_card_nsmul (range (K + 1)) _ _ fun j _ => sum i j
  let v i n := limUnder (hyperfilter ℕ).1 (f i n)
  have lim i n (m : n ∈ range R) : Tendsto (f i n) (hyperfilter ℕ) (𝓝 (v i n)) :=
    tendsto_limUnder_of_abs (.of_forall fun K => (abs_of_nonneg (f0 i K n m)).trans_le ((single_le_sum (f0 i K) m).trans (le i K)))
  have total i : ∑ n ∈ range R, v i n ≤ E := le_of_tendsto' (tendsto_finsetSum _ (lim i)) (le i)
  obtain ⟨e, e0, small⟩ := exists_pos_mul_lt E0 R
  refine ⟨fun n => v none n + η⁻¹ * ∑ i, p i * v (some i) n + e, ?_, fun n l => ?_⟩
  · rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_comm, sum_const, card_range, nsmul_eq_mul]
    grw [sum_le_sum fun i _ => (mul_sum ..).ge.trans (mul_le_mul_of_nonneg_left (total (some i)) (p0 i)), ← sum_mul, one]; linarith [total none]
  have m := mem_range.2 l
  have v0 i : 0 ≤ v i n := ge_of_tendsto' (lim i n m) (f0 i · n m)
  have mean : 0 ≤ η⁻¹ * ∑ i, p i * v (some i) n := mul_nonneg (by positivity) (sum_nonneg fun i _ => mul_nonneg (p0 i) (v0 _))
  beta_reduce; generalize eq : v none n + η⁻¹ * ∑ i, p i * v (some i) n + e = u
  have u0 : 0 < u := by linarith [v0 none]
  refine ⟨u0, univ.filter fun i => u ≤ v (some i) n, le_of_mul_le_mul_right ?_ u0, eventually_all.2 fun i => eventually_imp_distrib_left.2 fun k =>
    ((lim i n m).eventually_le_const (u := u) ?_).mono fun K h => (div_le_iff₀' (by positivity)).1 h⟩
  · rw [sum_mul]; refine (sum_le_sum fun i m => mul_le_mul_of_nonneg_left (mem_filter.1 m).2 (p0 i)).trans ((sum_le_univ_sum_of_nonneg fun i => mul_nonneg (p0 i) (v0 _)).trans ?_)
    rw [← inv_mul_le_iff₀ η0]; linarith [v0 none]
  · cases i; exacts [by linarith, by simpa using k]

theorem exists_edge {p : ℝ → Prop} (mono : Monotone p) {a b} (pos : 0 < a) (no : ¬p a) (yes : p b) : ∃ m ∈ Set.Icc a b, p m ∧ ¬p (2 / 3 * m) := by
  have le {m} (h : p m) : a ≤ m := le_of_not_ge (no <| mono · h)
  obtain ⟨m, h, l⟩ := exists_lt_of_csInf_lt (s := {m | p m ∧ m ≤ b}) (b := 3 / 2 * sInf {m | p m ∧ m ≤ b}) ⟨b, yes, le_rfl⟩
    (by linarith [le_csInf (s := {m | p m ∧ m ≤ b}) ⟨b, yes, le_rfl⟩ fun _ h => le h.1])
  exact ⟨m, ⟨le h.1, h.2⟩, h.1, fun k => by linarith [csInf_le (s := {m | p m ∧ m ≤ b}) ⟨a, fun _ h => le h.1⟩ ⟨k, by linarith [le h.1, h.2]⟩]⟩

variable {P ι : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Lat.Frame ι X H} {W : Lat.Stage F} {U : Setup F} {q Q R : ℕ}

theorem small_le {𝒟 : Lat.Family W} {p : Presented W} {L : Leg ι} {g j a b m e τ} {S : Stairs 𝒟 (g + p.e none) L.f R} (level : Level (L.point W j) S (grid Q a b 0) τ)
    (h : S.IsRegular (L.point W j) Q m e τ) (has : p.Has g) (la : a ≤ Q) (lb : b ≤ Q) (n) : exc (g + L.up (n + 1) + grid Q a b 0) ↓⊤ ↓(L.small p.ker j) ≤ e + 8 * τ := by
  have x := ((L.over_small (g := g + L.up 1) (by simpa [Leg.up] using has.1 _) p.ker).add (grid Q a b 0)).anti j n.zero_le
  have y := (abs_le.1 (level.fibre (L.point W j) (up_succ L 0 _)).size).2
  rw [← L.fibre_single, add_right_comm] at y; simp only [zero_add, L.up_zero, L.up_one] at y
  refine (le_of_eq_of_le (by congr 1; rw [L.up_add]; abel) x).trans ?_
  simp only [L.up_zero, add_zero, L.up_one, add_assoc g]; exact (sub_le_iff_le_add'.1 y).trans (add_le_add (h.first a la b lb) (by linarith))

theorem wide_of_side {w σ} (h : F.span w = σ) (l : side d σ 0 + σ < q) : 2 * F.centre w + F.span w < q := by
  rw [show F.centre w = centreOf d (F.span w) from rfl, h]; rw [side, start] at l; omega

def combine (F : Lat.Frame ι X H) (t τ : ι → Transport.Test H) (l ε : ℝ) (x : (ι → Transport.Test H) → ℝ) : ℝ := x (fun n => t n ∘ₗ Rough.shift (F.one.deg n)) - l * x t + ε * x τ

omit [NeZero d] in
theorem abs_combine {t τ x} {l ε y : ℝ} (a : |l| ≤ 3 * (d + 1)) (b : |ε| ≤ 1) (h : ∀ u ∈ [t, τ, fun n => t n ∘ₗ Rough.shift (F.one.deg n)], |x u| ≤ y) :
    |combine F t τ l ε x| ≤ (3 * d + 5) * y := by
  grw [combine, abs_add_le, abs_sub, abs_mul, abs_mul, a, b, h _ (.tail _ (.tail _ (.head _))), h _ (.head _), h _ (.tail _ (.head _))]; linarith only []

set_option maxHeartbeats 2400000 in
theorem exists_point {q₁ k Λ C ε δ} {β ω : ℝ} (large : IsLarge U q₁ k Λ) (passes : Passes d F.r₁ q₁ U.A (Λ ^ 30) C ∧ Balances d F.r₁ q₁ U.A (Λ ^ 30) C)
    (ε0 : 0 < ε) (tiny : Λ ^ 30 * ε ≤ 1) (δ0 : 0 < δ) (β0 : 0 < β)
    (ω0 : 0 < ω) (wide : side d (F.r₁ + F.r₂ + 5) 0 + (F.r₁ + F.r₂ + 5) < q) (B : Lat.Bounds d) (A : ℝ) : ∃ ζ > (0 : ℝ), ∀ c, ∀ n > 0, ∀ η > (0 : ℝ),
    letI s := F.r₁ + F.r₂ + 1; ∃ Q > 0, q ∣ Q ∧ ∃ γ > (0 : ℝ), γ ≤ ω ∧ ∀ {W : Lat.Stage F} {𝒟 𝒟₀ : Lat.Family W} [U.Fits 𝒟] {p : Presented W} {L : Leg ι} {g t₂ τ₂} {R N : ℕ} {m l τ τ₀ : ℝ}
      {S : Stairs 𝒟 (g + p.e none) L.f R} {r : ℕ → Presented W} {w : Fin N → ℝ} {τ₁ : Fin N → _} {bad : Finset (Fin N)} (b₁ : ∀ i, F.Bounds U.w (τ₁ i) U.A) (pos small),
      letI M : Margins := ⟨q₁, C, ε, δ, ζ, c, n * q * q₁, η, l + ε * U.C₀⟩; 𝒟.IsGood F.first B → 𝒟.IsReg F.second U.C (U.D F.r₂) →
      (∀ t ≤ 1, 𝒟.Embeds .one (4 * (d + 1))⁻¹ t (k t)) → 𝒟₀.Op = 𝒟.Op → (∀ u ∈ [t₂, τ₂, fun n => t₂ n ∘ₗ Rough.shift (F.one.deg n)], F.Bounds (grid q 1 1 1) u A) →
      M.l ∈ Set.Icc (3 * (d + 1) : ℝ)⁻¹ (3 * (d + 1)) → p.Has g → g .slow = 1 → 0 < m → 0 < τ → (R + 1) * (2 * ((R + 20) * τ)) ≤ γ * m → (8 * c + 12) * τ₀ ≤ τ →
      (∀ a ≤ 2 * Q, ∀ b ≤ 2 * Q, Covering S (grid Q a b 0) τ₀ ∧ Covering S (grid Q a b 0) τ) → (∀ j < R, SingleSlice.Relates (r j) p (g + L.up (j + 1) + grid Q s s 0) τ) →
      (∀ j, S.IsRegular (L.point W j) Q m (γ * m) τ) → (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → ∑ i ∈ bad, w i ≤ γ →
      (∀ i ∉ bad, ∀ j, S.IsTight ⟨U, τ₁ i, b₁ i, ε, pos, small⟩ l (L.point W j) Q (γ * m)) →
      (∀ j < R, Site.Obeys ⟨p, L, relations (r j) (s / Q) (s / (2 * Q)), g + L.up (j + 1) + L.up 3⟩ M q 𝒟₀ w τ₁ t₂ τ₂ β) → ∀ σ : ℝ, |σ| ≤ 1 →
      ∃ j, ∑ n ∈ range R, quotientIrregularity (grid q 1 1 1) (g + L.up (n + 1)) (L.small p.ker j) ≤ ω * m ∧ σ * ∑ n ∈ range R, combine F t₂ τ₂ M.l ε (fun u =>
        test u (grid q 1 1 1) (g + L.up (n + 1)) (⊤ : W.Sub) - test u (grid q 1 1 1) (g + L.up (n + 1)) (L.small p.ker j)) ≤ 7 / 4 * (β * ε) * (twoFactorBound U.C * m) + ω * m := by
  classical
  have ev (a : ℝ) {b : ℝ} (p : 0 < b) : ∀ᶠ x in 𝓝[>] 0, a * x ≤ b :=
    (((continuous_const_mul a).tendsto' 0 0 (mul_zero a)).eventually_le_const p).filter_mono nhdsWithin_le_nhds
  have q0 := wide.pos; have p₁ := large.scale.wide.pos; have one := one_le_twoFactorBound U.C; have box := wide_of_side (F.span_grid (a := 1) (s := 1) q0) wide
  refine (exists_promise large passes.1 ε0 tiny δ0).imp fun ζ => .imp_right fun promise c n n0 η η0 => ?_
  have s0 := (F.r₁ + F.r₂).lt_add_one; generalize F.r₁ + F.r₂ + 1 = s at s0
  obtain ⟨C₀, -, beyond⟩ := exists_beyond F B s0.pos
  obtain ⟨t, st, big, beyond⟩ := ((eventually_ge_atTop s).and ((tendsto_id.atTop_mul_const' (show 0 < n * q * q₁ by positivity)).eventually
    ((eventually_ge_atTop ((s + 1) * s)).and beyond))).exists
  have t0 : 0 < t := by omega
  obtain ⟨C₁, one₁, product⟩ := exists_product F wide A
  obtain ⟨C₂, one₂, sound⟩ := exists_sound (q := q₁) U (show 0 < t * (n * q) by positivity) (by rw [mul_assoc]; dsimp only [id] at big; nlinarith only [big, s0, s0.pos, F.r₁.zero_le]) k
  rw [mul_assoc] at sound; dsimp only [id] at big beyond; generalize hQ : t * (n * q * q₁) = Q at big beyond sound
  have sQ : s ≤ Q := by nlinarith only [big]
  obtain ⟨D, hD, D1⟩ : ∃ D : ℝ, 1 + 2 ^ (F.r₁ + F.r₂ + 1) * 4 = D ∧ 1 ≤ D := ⟨_, rfl, by simp⟩
  obtain ⟨ξ, ⟨promise, images⟩, ξ₁, ξ₂, ξ₃, ξ₄, ξ0 : 0 < ξ⟩ := (((promise c η η0).and (eventually_images large passes.2 ε0 tiny)).and <|
    (ev (2 ^ (F.r₁ + F.r₂ + 4) * D) η0).and <| (ev (C₁ * D) η0).and <|
    (ev (10 * (3 * d + 5) * C₁ * D) (mul_pos β0 ε0)).and <| (ev 40 one_pos).and self_mem_nhdsWithin).exists
  obtain ⟨κ, κ₁, κ₂, κ0 : 0 < κ⟩ := ((ev (F.r₂ + 4 + (F.r₂ + 2) ^ (Q + 1) * (F.r₁ + 2) ^ (Q + 1)) ξ0).and ((ev 2 ξ0).and self_mem_nhdsWithin)).exists
  obtain ⟨C₃, c₁, c₂⟩ := ((eventually_ge_atTop C₂).and (eventually_ge_atTop (2 * C₂ + #(Iic (Q, Q)) * (C₀ + 2)))).exists
  obtain ⟨C₄, C₄0, bound⟩ := exists_norm F box k A
  obtain ⟨C₅, C₅0, c₅⟩ := exists_ge_ge 0 ((3 * d + 5) * C₄ * (q + 1) * 2 * κ⁻¹)
  obtain ⟨θ, θ₁, θ₂, θ0 : 0 < θ⟩ := ((ev 2 η0).and ((ev 4 one_pos).and self_mem_nhdsWithin)).exists
  obtain ⟨γ, γ₁, γ₂, γ₃, γ₄, γ₅, γ₆, γ₇, γ0 : 0 < γ⟩ := ((ev (slack d Q U.C) one_pos).and <| (ev 1 θ0).and <| (ev 1 ω0).and <|
    (ev (20 * κ⁻¹ * ((2 + θ⁻¹) * C₃ + 1)) one_pos).and <| (ev (#(F.box (grid q 1 1 1)) * 4 * C₂) ω0).and <|
    (ev (2 * (3 * d + 5) * C₄ * (C₂ + 2)) ω0).and <| (ev (2 * C₅ * ((2 + θ⁻¹) * C₃ + 1)) ω0).and self_mem_nhdsWithin).exists
  refine ⟨Q, by omega, ⟨t * n * q₁, by rw [← hQ]; ring⟩, γ, γ0, one_mul γ ▸ γ₃, ?_⟩
  intro W 𝒟 𝒟₀ fits p L g t₂ τ₂ R N m l τ τ₀ S rel w τ₁ bad b₁ pos small good reg embeds op b₂ slope has slow m0 τ0 τ₁' deep cover relates regular w0 w1 few tight obeys σ sign
  have scale {a b : ℝ} (h : a ≤ b) := mul_le_mul_of_nonneg_right h m0.le
  have e0 := mul_pos γ0 m0; have z₁ := mul_nonneg R.cast_nonneg τ0.le; have z₂ := mul_nonneg R.cast_nonneg z₁
  have level j a (la : a ≤ Q) b lb := Level.mk fits.fine (by simp [grid]) (cover a (by omega) b lb).2 ((regular j).into · · a la b lb)
  obtain ⟨r, Z, sum, steps, hull⟩ := sound (c := c) reg embeds has slow.ge τ0 τ₁' level regular (fun a _ b lb => (cover a (by omega) b lb).1) deep
  obtain ⟨mid, mass, middle⟩ := exists_longest fits.reg reg (by omega) (level 0) (regular 0) τ0.le τ₁' (by linarith only [scale γ₁])
  have flaws j : ∑ n ∈ range R, quotientIrregularity (grid q 1 1 1) (g + L.up (n + 1)) (L.small p.ker j) ≤ #(F.box (grid q 1 1 1)) * (4 * (C₂ * (γ * m))) := by
    refine (sum_le_sum fun i l => Sound.irregularity_small_fibre_le (t := t * n * q₁) (by rw [show t * n * q₁ * q = Q by rw [← hQ]; ring]; exact (steps i (mem_range.1 l)).1) box j).trans ?_
    rw [← mul_sum, ← mul_sum]; exact mul_le_mul_of_nonneg_left (by linarith only [sum j]) (Nat.cast_nonneg _)
  have norm {x y} := abs_combine (F := F) (t := t₂) (τ := τ₂) (x := x) (y := y) ((abs_of_nonneg (le_trans (by positivity) slope.1)).trans_le slope.2)
    ((abs_of_pos ε0).trans_le (large.small ε0 tiny).1)
  let size n j (a b : ℕ) := exc (g + L.up (n + 1) + grid Q a b 0) ↓⊤ ↓(L.small p.ker j)
  have least n j a la b lb : size n j a b ≤ 2 * (γ * m) := (small_le (level j a la b (le_mul_of_one_le_of_le one_le_two lb)) (regular j) has la lb n).trans (by linarith only [τ₁', z₁, z₂, τ0])
  let x n j := combine F t₂ τ₂ (l + ε * U.C₀) ε fun u => test u (grid q 1 1 1) (g + L.up (n + 1)) (⊤ : W.Sub) - test u (grid q 1 1 1) (g + L.up (n + 1)) (L.small p.ker j)
  suffices ∃ j, σ * ∑ n ∈ range R, x n j ≤ _ from this.imp fun j => And.intro ((flaws j).trans (by linarith only [scale γ₅]))
  obtain _ | R := R; · exact ⟨0, by rw [sum_range_zero, mul_zero]; positivity⟩
  have e₂ : t * (n * q₁) * q = Q := by rw [← hQ]; ring
  have last j : |x R j| ≤ ω * m / 2 := (norm fun u k => bound (x := C₂ * (γ * m) + 2 * (γ * m)) (steps R R.lt_succ_self).1 e₂ (le_add_of_le_of_nonneg
    ((single_le_sum (fun n l => (steps n (mem_range.1 l)).1.nonneg j) (self_mem_range_succ R)).trans (sum j)) (by positivity))
      (fun b l => le_add_of_nonneg_of_le (by positivity) (least R j _ le_rfl _ (e₂ ▸ Nat.mul_le_mul_left _ l.le))) (b₂ u k)).trans (by linarith only [scale γ₆])
  let extra n j (a : ℕ × ℕ) := torsion (vertices W F.first (s / Q)) (g + L.up (n + 1 + 1) + grid Q a.1 a.2 0) (L.small p.ker j) + (size n j a.1 a.2 - size (n + 1) j a.1 a.2)
  have anti n (l : n < R) j a b : 0 ≤ size n j a b - size (n + 1) j a b := sub_nonneg.2 (by
    simpa only [size, L.up_zero, add_zero, L.up_add (n + 1), ← add_assoc, add_right_comm (g + L.up (n + 1)) (grid Q a b 0)] using ((L.over_small (steps n (by omega)).1.lt p.ker).add (grid Q a b 0)).anti j zero_le_one)
  have r0 n (l : n ≤ R) := (steps n (by omega)).1.nonneg
  have x0 n l j a (_ : a ∈ Iic (Q, Q)) : 0 ≤ extra n j a := add_nonneg (excess_nonneg₃ ..) (anti n l ..)
  let y n j := r n j + r (n + 1) j + ∑ a ∈ Iic (Q, Q), extra n j a
  have ly n (l : n < R) j : r n j ≤ y n j ∧ r (n + 1) j ≤ y n j ∧ ∑ a ∈ Iic (Q, Q), extra n j a ≤ y n j := by
    simp only [y]; refine ⟨?_, ?_, ?_⟩ <;> linarith only [r0 n l.le j, r0 (n + 1) l j, sum_nonneg (x0 n l j)]
  have total j : ∑ n ∈ range R, y n j ≤ C₃ * (γ * m) := by
    simp only [y, sum_add_distrib]; rw [sum_comm]
    grw [sum_le_card_nsmul (Iic (Q, Q)) _ (C₀ * (γ * m) + 2 * (γ * m)) fun a k => by
      obtain ⟨la, lb⟩ := Prod.le_def.1 (mem_Iic.1 k)
      have := beyond good (level j _ la a.2 (by omega)) (cover _ (by omega) _ (by omega)).2 (regular j) la lb τ0.le (by linarith only [τ₁', z₁, z₂, τ0])
      rw [← L.fibre_single, sum_range_succ'] at this; simp only [extra]; rw [sum_add_distrib, sum_range_sub' (size · j a.1 a.2)]
      exact add_le_add ((le_add_of_nonneg_right (excess_nonneg₃ ..)).trans this) ((sub_le_self _ (excess_nonneg₃ ..)).trans (least 0 j _ la _ lb)), nsmul_eq_mul, ← c₂]
    linarith only [sum_range_succ (r · j) R, sum_range_succ' (r · j) R, sum j, r0 0 R.zero_le j, r0 R le_rfl j]
  choose! v v₁ v₂ using fun i (h : i ∉ bad) j => hull _ rfl l ⟨by linarith only [slope.1, (large.small ε0 tiny).2.1], by linarith only [slope.2, mul_pos ε0 U.C₀_pos]⟩ j (tight i h j)
  obtain ⟨u, all, units⟩ := exists_units (R := R) (E := C₃ * (γ * m)) (fun i j n => i.elim (y n j) fun i => if i ∈ bad then y n j else v i j n) w0 w1 (mul_pos (by linarith only [c₁, one₂]) e0) θ0
    (fun i j n l => by have := (r0 n l.le j).trans (ly n l j).1; cases i; exact this; dsimp only [Option.elim]; split; exacts [this, (v₂ _ ‹_› j n (by omega)).1]) (by
      rintro (_ | i) j; exact total j; by_cases h : i ∈ bad <;> simp only [Option.elim, h, ↓reduceIte]
      exacts [total j, by grw [← c₁, ← v₁ i h j, sum_range_succ, ← (v₂ i h j R (by omega)).1, add_zero]])
  let most n := 10 / 9 * mid n + 2 * κ⁻¹ * (u n + τ)
  have key i (mem : i ∈ range R) : ∀ᶠ J in hyperfilter ℕ, |∑ j ∈ range (J + 1), x i j| ≤ (J + 1) * (11 / 10 * (β * ε) * most i + C₅ * (u i + τ)) := by
    have lt := mem_range.1 mem; have top := Nat.hyperfilter_le_atTop
    obtain ⟨u0, worse, fewer, often⟩ := units i lt
    obtain ⟨h, hulled⟩ := steps i (by omega); have relates := relates i (by omega)
    have rows a la b (lb : b ≤ Q) j := L.fibre_single p.ker j ▸ ((level j a la b (by omega)).size (n := i) (by omega)).trans (middle i (by omega) a la b lb)
    have within {a} (l : a ≤ n * q * q₁) : t * a ≤ Q := hQ ▸ Nat.mul_le_mul_left t l
    have h0 := (excess_nonneg₃ ..).trans (rows _ le_rfl _ le_rfl 0); have k0 : 0 < 2 * κ⁻¹ * (u i + τ) := by positivity
    have late : ∀ᶠ J : ℕ in hyperfilter ℕ, (20 : ℝ) ≤ J := top (tendsto_natCast_atTop_atTop.eventually_ge_atTop 20)
    let Fits (μ : ℝ) := ∀ a ≤ n * q * q₁, ∀ b < n * q * q₁, ∀ᶠ J in hyperfilter ℕ, ∑ j ∈ range (J + 1), size i j (t * a) (t * b) ≤ 19 / 20 * μ * J
    have full {μ} (h : Fits μ) : ∀ b < n * q * q₁, ∀ᶠ J in hyperfilter ℕ, ∑ j ∈ range (J + 1), size i j Q (t * b) ≤ 19 / 20 * μ * J := by simpa only [hQ] using h _ le_rfl
    by_cases slight : Fits (2 * κ⁻¹ * (u i + τ))
    · filter_upwards [often, (eventually_all_finset (range q)).2 fun b l => full slight (n * q₁ * b) (by rw [mul_right_comm n q]; gcongr; exact mem_range.1 l)] with J a b
      have each j : |x i j| ≤ (3 * d + 5) * (C₄ * (r i j + ∑ b ∈ range q, size i j Q (t * (n * q₁ * b)))) := by
        have z b (_ : b ∈ range q) : 0 ≤ size i j Q (t * (n * q₁ * b)) := excess_nonneg₃ ..
        refine norm fun u k => bound (j := j) h e₂ (le_add_of_nonneg_right (sum_nonneg z)) (fun b l => ?_) (b₂ u k)
        rw [mul_assoc t]; exact (single_le_sum (f := fun b => size i j Q (t * (n * q₁ * b))) z (mem_range.2 l)).trans (le_add_of_nonneg_left (h.nonneg j))
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => each j).trans ?_)
      rw [← mul_sum, ← mul_sum, sum_add_distrib, sum_comm]
      grw [show ∑ j ∈ range (J + 1), r i j ≤ _ from (sum_le_sum fun j _ => (ly i lt j).1).trans (a none nofun), sum_le_card_nsmul _ _ ((J + 1) * (2 * κ⁻¹ * (u i + τ))) fun c l =>
        (b c l).trans (by nlinarith only [k0, J.cast_nonneg (α := ℝ)]), ← c₅, ← show 0 ≤ most i by simp only [most]; linarith only [h0, k0], card_range, nsmul_eq_mul]
      have le : u i ≤ 2 * κ⁻¹ * (u i + τ) := by nlinarith only [(one_le_inv₀ κ0).2 (by linarith only [κ₂, ξ₄]), u0, τ0]
      linarith only [mul_le_mul_of_nonneg_left le (show (0 : ℝ) ≤ (3 * d + 5) * C₄ * (J + 1) by positivity)]
    obtain ⟨μ, ⟨μ₁, μ₂⟩, rows, edge⟩ := exists_edge (p := Fits) (b := most i) (fun _ _ l h a la b k => (h a la b k).mono fun _ h => h.trans (by gcongr)) k0 slight fun a la b l =>
      late.mono fun J h => (sum_le_card_nsmul (range (J + 1)) _ _ fun j _ => rows _ (within la) _ (within l.le) j).trans (by
        rw [card_range, nsmul_eq_mul, Nat.cast_succ]; simp only [most]; nlinarith only [h, h0, k0])
    have μ0 := k0.trans_le μ₁
    have le : 2 * (u i + τ) ≤ κ * μ := (inv_mul_le_iff₀ κ0).1 (by linarith only [μ₁])
    have scale {a b : ℝ} (h : a ≤ b) := mul_le_mul_of_nonneg_right h μ0.le
    replace often := (often.and late).mono fun J h a b => (h.1 a b).trans (show _ ≤ κ * μ * J by grw [← le]; nlinarith only [h.2, u0, τ0])
    have sum := often.mono fun J h => (sum_le_sum fun j _ => (ly i lt j).1).trans ((h none nofun).trans (show _ ≤ ξ * μ * J by gcongr; linarith only [κ₂, κ0]))
    have gp := Point.Pos.add has.1 (L.up (i + 1))
    have hN : W.plain.Formula (g + L.up (i + 1)) (relations (rel i) (s / Q) (s / (2 * Q))) :=
      formula_divide _ _ (formula_divide _ _ (by convert formula_ker relates.has using 1; simp [grid]; abel) (gp.add _)) gp
    have close : Close L p.ker _ _ Q s (hyperfilter ℕ) (ξ * μ) := (close_relations h (by rw [add_assoc, ← L.up_add]; exact (steps (i + 1) (by omega)).1) ⟨s0, big⟩ top relates
      (by linarith only [le, u0, τ0]) (often.mono fun _ h => h none nofun) ⟨(ly i lt · |>.1), (ly i lt · |>.2.1)⟩ fun j a la b lb => by
        have := (single_le_sum (x0 i lt j) (mem_Iic.2 (Prod.mk_le_mk.2 ⟨la, lb⟩))).trans (ly i lt j).2.2
        rw [add_assoc g _ (L.up 1), ← L.up_add]
        exact ⟨(le_add_of_nonneg_right (anti i lt j a b)).trans this, (le_add_of_nonneg_left (excess_nonneg₃ ..)).trans this⟩).mono (by linarith only [scale κ₁])
    have even := close.even (x := D * (ξ * μ)) h (isLinear hN) (by positivity) sum (by rw [hD])
    have s₂ : s ≤ t * (n * q₁) := st.trans (Nat.le_mul_of_pos_right _ (by positivity))
    have mass : ∑ i ∈ bad ∪ worse, w i ≤ 2 * θ := by
      linarith only [few, fewer, γ₂, sum_union_inter (s₁ := bad) (s₂ := worse) (f := w), sum_nonneg (s := bad ∩ worse) fun i _ => w0 i]
    have fine a b : grid (n * q * q₁) a b 0 = grid Q (t * a) (t * b) 0 := hQ ▸ (grid_mul t0 ..).symm
    have fit {b} (l : b < n * q * q₁) : t * b + s ≤ Q := by nlinarith only [l, st, hQ, t0]
    have final := obeys i (by omega) _ μ0 _ (mass.trans θ₁) (Site.isSmooth (x := D * (ξ * μ)) (ξ := 19 / 20 * μ + ξ * μ) _ _ (hN.add _) (by simpa [Leg.up]) top (by positivity)
      (even.mono fun _ h => Even.coarse (hQ ▸ h) t0 st) (by linarith only [scale ξ₁]) (fun a la b l => by
        dsimp only; rw [fine]; exact close.size h.lt (within la) (fit l) (rows a la b l)) (by linarith only [scale ξ₄, μ0]) (by
        simp only [Fits, not_forall, ← Ultrafilter.eventually_not, not_le] at edge; obtain ⟨a, la, b, l, edge⟩ := edge
        refine ⟨a, la, b, l, ?_⟩; dsimp only; rw [fine]; exact (close.large h.lt top (within la) (fit l) edge).trans_lt' (by linarith only [scale ξ₄, μ0]))) fun b lb => by
      have le := le_of_add_le_left (fit lb)
      dsimp only; rw [fine]
      refine promise (𝒟 := 𝒟) (u := fun j => mover (L.point W j) p (R + 1) i) (I := (Z · (t * b) i)) (J := (Z · (t * b) (i + 1))) pos small close h hN (by simpa [Leg.up]) top μ0 τ0 (fit lb)
        ((mul_assoc t _ q₁).trans hQ) op embeds slope (.image (nonempty_iff_ne_empty.2 fun e => by rw [(compl_eq_empty_iff _).1 e] at mass; linarith only [mass, w1, θ₂]) _) sum
        ((full rows b lb).mono fun J h => h.trans (by gcongr; linarith only [μ0])) (forall_mem_image.2 fun a new => ?_)
      rw [mem_compl, notMem_union] at new; have v₂ j := v₂ a new.1 j i (by omega)
      refine ⟨b₁ a, fun j => y i j + v a j i, often.mono fun J h => ?_, fun j => ⟨hulled j _ (le_add_of_le_of_nonneg (ly i lt j).1 (v₂ j).1) _ le, ?_⟩⟩
      · have s := h a (by simpa using new.2)
        simp only [Option.elim, new.1, ↓reduceIte] at s
        rw [sum_add_distrib]; exact (add_le_add (h none nofun) s).trans (by grw [← κ₂]; linarith only [])
      rw [mover_row L (by omega), add_sub_cancel_right]; exact (v₂ j).2 _ (le_add_of_nonneg_left ((h.nonneg j).trans (ly i lt j).1)) _ le
    replace final := final <| by
      refine images (𝒟 := 𝒟) (u := fun j => mover (L.point W j) p (R + 1) i) (I := fun b => (Z · (t * b) i)) (J := fun b => (Z · (t * b) (i + 1))) pos small close h hN (by simpa [Leg.up]) top μ0 τ0
        ⟨st, hQ⟩ ((mul_assoc t _ q₁).trans hQ) op embeds slope (.image (nonempty_iff_ne_empty.2 fun e => by rw [(compl_eq_empty_iff _).1 e] at mass; linarith only [mass, w1, θ₂]) _) sum
        (fun b lb => (full rows b lb).mono fun J h => h.trans (by gcongr; linarith only [μ0])) fun b lb => forall_mem_image.2 fun a new => ?_
      rw [mem_compl, notMem_union] at new; have v₂ j := v₂ a new.1 j i (by omega); have le := le_of_add_le_left (fit lb)
      refine ⟨b₁ a, fun j => y i j + v a j i, often.mono fun J h => ?_, fun j => ⟨hulled j _ (le_add_of_le_of_nonneg (ly i lt j).1 (v₂ j).1) _ le, ?_⟩⟩
      · have s := h a (by simpa using new.2)
        simp only [Option.elim, new.1, ↓reduceIte] at s
        rw [sum_add_distrib]; exact (add_le_add (h none nofun) s).trans (by grw [← κ₂]; linarith only [])
      rw [mover_row L (by omega), add_sub_cancel_right]; exact (v₂ j).2 _ (le_add_of_nonneg_left ((h.nonneg j).trans (ly i lt j).1)) _ le
    filter_upwards [late, product (x := D * (ξ * μ)) (List.toFinset _) close h e₂ s₂ hN (by simpa [Leg.up]) top (by positivity) (le_mul_of_one_le_left (by positivity) D1) sum
      (even.mono fun _ h => Even.coarse (e₂ ▸ h) (by positivity) s₂) fun u k => b₂ u (List.mem_toFinset.1 k)] with J late ⟨_, rate, size', near⟩
    obtain ⟨n, ⟨B, tame, rounds, near⟩, final⟩ := (near.and (final _ rate size')).exists
    have J0 : (0 : ℝ) < J := by linarith only [late]
    have := (abs_sub _ _).trans (add_le_add (final B tame (rounds.mono (show _ ≤ η * μ by linarith only [scale ξ₂]))) (norm fun u k => near u (List.mem_toFinset.2 k)))
    refine (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (this.trans (show _ ≤ 11 / 10 * (β * ε) * μ by linarith only [scale ξ₃])) (abs_nonneg (J : ℝ)))).trans
      (by rw [Nat.abs_cast]; grw [← μ₂, ← C₅0]; linarith only [mul_pos (mul_pos β0 ε0) μ0])
    rw [← abs_mul]; congr 1; simp only [x, combine, sum_sub_distrib, sum_add_distrib, ← mul_sum]; field_simp; ring
  replace all : ∑ n ∈ range R, (u n + τ) ≤ ((2 + θ⁻¹) * C₃ + 1) * (γ * m) := by
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]; push_cast at τ₁' z₁ z₂; linarith only [all, τ₁', z₁, z₂, τ0]
  replace mass : ∑ n ∈ range R, most n ≤ 3 / 2 * (twoFactorBound U.C * m) := by
    have := (excess_nonneg₃ ..).trans (((level 0 _ le_rfl 0 (by simp)).size R.le_succ).trans (middle R (by omega) _ le_rfl 0 (by simp)))
    simp only [most]; grw [sum_add_distrib, ← mul_sum, ← mul_sum, all]
    linarith only [scale γ₄, scale one, m0, this, mass, sum_range_succ mid R]
  obtain ⟨J, key⟩ := ((eventually_all_finset _).2 key).exists
  obtain ⟨j, -, best⟩ := exists_le_of_sum_le (nonempty_range_add_one (n := J)) (f := fun j => σ * ∑ n ∈ range R, x n j) (g := fun _ => 11 / 10 * (β * ε) * (3 / 2 * (twoFactorBound U.C * m)) + ω * m / 2) (by
    rw [← mul_sum, sum_comm, sum_const, card_range, nsmul_eq_mul]
    refine (le_abs_self _).trans ((abs_mul ..).trans_le ((mul_le_of_le_one_left (abs_nonneg _) sign).trans ((abs_sum_le_sum_abs ..).trans ((sum_le_sum key).trans ?_))))
    grw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, mass, all]; push_cast; linear_combination (J + 1 : ℝ) / 2 * scale γ₇)
  use j; rw [sum_range_succ]
  linarith only [best, (le_abs_self _).trans ((abs_mul σ _).trans_le ((mul_le_of_le_one_left (abs_nonneg _) sign).trans (last j))),
    mul_pos (mul_pos β0 ε0) (mul_pos (one_pos.trans_le one) m0)]

end FormsAsCovers.Summit.Products.Generic
