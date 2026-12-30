import Gln.GaussianModel.Ramanujan.HardFields.FarMatrices.Defs
import Gln.GaussianModel.Ramanujan.HardFields.FarMatrices.SumsAndClosures
import Gln.GaussianModel.Ramanujan.HardFields.FarMatrices.ThinRectangles

noncomputable section
namespace RamanujanBound.HardFields.Far
open Finset Kronecker Real

variable {K : Type} [Field K]

section Corners
variable {P A B : Type} [Fintype P] [DecidableEq P] [Nonempty P] [Fintype A] [Fintype B] (a b a' b' : P)

def corners (M : Matrix (B × A) (B × A) K) : Stock K P :=
  st fun x : P → (B × A) × B × A => M ((x b').1.1, (x a').1.2) ((x b).2.1, (x a).2.2)

lemma corners_exchange (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Nonempty A] [Nonempty B] :
    link K a b' B * (link K b a' B * link K a a' A) ≤ corners a b a' b' (exchange K B A) := by
  rw [link, link, link, ← st_tens (link_ne b a') (link_ne a a'), ← st_tens (link_ne a b') (tens_ne (link_ne b a') (link_ne a a'))]
  refine st_pull (fun _ z => (z, z.2.1, z.1, z.2.2)) fun x => ?_
  simp only [tens, ← ind_and]
  simp [exchange, ind_eq, Prod.ext_iff, eq_comm]

lemma corners_words {I : Type} (𝓛 : Finset I) (W : I → Matrix B B K) (α : I → Matrix A A K) :
    corners a b a' b' (∑ w ∈ 𝓛, W w ⊗ₖ α w) ≤ link K a b 𝓛 * (link K b b' B * link K a a' A) := by
  rw [link_comm b, link_comm a a']
  exact st_join a b (fun x (y z : 𝓛) => W z (x b').1.1 (x b).2.1 * α y (x a').1.2 (x a).2.2)
    (fun x => by rw [Matrix.sum_apply, ← sum_coe_sort]; rfl)
    (st_mul (st_pair (α := ((B × A) × B × A) × 𝓛) b' b (·.1.1.1) fun i z => W z.2 i z.1.2.1)
      (st_pair (α := ((B × A) × B × A) × 𝓛) a' a (·.1.1.2) fun i z => α z.2 i z.1.2.2))

lemma corners_rank (c c' : P) (E : Matrix (B × A) (B × A) K) : corners a b a' b' E ≤
    link K c c' (Fin E.rank) * (link K b c B * link K a c A * (link K b' c' B * link K a' c' A)) := by
  obtain ⟨U, -, e, -⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range E.col)
  choose V hV using fun j => (Submodule.mem_span_range_iff_exists_fun K).1 (e.ge (Submodule.subset_span ⟨j, rfl⟩))
  rw [E.rank_eq_finrank_span_cols]
  exact st_join c c' (fun x y z => V ((x b).2.1, (x a).2.2) y * U z ((x b').1.1, (x a').1.2))
    (fun x => by simpa using (congrFun (hV ((x b).2.1, (x a).2.2)) ((x b').1.1, (x a').1.2)).symm)
    (st_mul (st_fork (α := ((B × A) × B × A) × _) b a c (·.1.2.1) (·.1.2.2) fun i j z => V (i, j) z.2)
      (st_fork (α := ((B × A) × B × A) × _) b' a' c' (·.1.1.1) (·.1.1.2) fun i j z => U z.2 (i, j)))

end Corners

theorem Strip.isFar {ρ e ε : ℝ} (h : Strip K ρ e) {ι : Type} [Fintype ι] [DecidableEq ι] {q : ℕ} {𝓛 : Finset (Matrix ι ι ℤ)}
    (hι : Fintype.card ι = 2 ^ q) (hρ : ρ ≤ 1) (lo : 7 ≤ q * e) (hi : q * e ≤ 16) (hL : logb 2 #𝓛 * ρ ≤ 1)
    (hε : ε ≤ 2 ^ (-864 : ℝ)) : IsFar K ε 𝓛 := by
  intro A _ _ _
  have : Nonempty ι := Fintype.card_pos_iff.1 (by simp [hι])
  obtain ⟨X, d, a, b, a', b', c, c', hd, e1, e2, e3, e4, h1, h1', h2, h3⟩ := h
  obtain ⟨p, hp, hw⟩ := hd _ ![a, b, a', b', c, c']
  have lι : logb 2 (Fintype.card ι) = q := by simp [hι, logb_pow]
  have lA (A : Type) [Fintype A] [Nonempty A] : logb 2 (Fintype.card (ι × A)) = q + logb 2 (Fintype.card A) := by
    rw [Fintype.card_prod, Nat.cast_mul, logb_mul (by simp) (by simp), lι]
  have l0 (n : ℕ) : 0 ≤ logb 2 n := by unfold logb; positivity
  obtain ⟨x, ex⟩ : ∃ x, x = q * d b b' + q + logb 2 (Fintype.card A) + 1 := ⟨_, rfl⟩
  have hx : 0 ≤ x := by have := hd.nonneg b b'; have := l0 (Fintype.card A); rw [ex]; positivity
  obtain ⟨F, hF, H⟩ := hp.separate (α := (ι × ι × A) × ι × ι × A) (x := x + 5)
    (fun x => (((x 3).1.1, (x 2).1.2), (x 1).2.1, (x 0).2.2)) (fun z => exchange K ι A z.1 z.2) (by positivity) (by
      refine lt_of_lt_of_le ?_ (hp.mono (corners_exchange 0 1 2 3 A ι))
      rw [hp.mul, hp.mul, hp.link _ _ ι, hp.link _ _ ι, hp.link _ _ A]
      simp only [hw, Matrix.cons_val, lι, e1] at h2 ⊢
      linear_combination ex + lo + (q : ℝ) * h2)
  refine ⟨F, hF, fun α E hE => H _ ?_⟩
  have hX : p (corners 0 1 2 3 (∑ w ∈ 𝓛, w.map (Int.cast : ℤ → K) ⊗ₖ α w)) ≤ x := by
    refine (hp.mono (corners_words ..)).trans ?_
    rw [hp.mul, hp.mul, hp.link _ _ 𝓛, hp.link _ _ ι, hp.link _ _ (ι × A)]
    simp only [hw, Matrix.cons_val, lι, lA, e1, Fintype.card_coe]
    linarith [mul_le_mul_of_nonneg_left h1 (l0 #𝓛)]
  have hY : p (corners 0 1 2 3 E) ≤ x := by
    obtain h0 | h0 := E.rank.eq_zero_or_pos
    · obtain rfl : E = 0 := Matrix.toLin'.map_eq_zero_iff.1 (LinearMap.range_eq_bot.1 (Submodule.finrank_eq_zero.1 h0))
      simpa [corners, hp.one]
    grw [hε] at hE
    replace hE := logb_le_logb_of_le one_lt_two (Nat.cast_pos.2 h0) hE
    rw [logb_mul (by positivity) (by simp), logb_rpow two_pos (by simp), lA, lA] at hE
    refine (hp.mono (corners_rank 0 1 2 3 4 5 E)).trans ?_
    simp only [hp.mul, hp.link _ _ ι, hp.link _ _ (ι × A), hp.link _ _ (Fin _), hw, Matrix.cons_val, lι, lA, e2, e3, e4, Fintype.card_fin]
    linear_combination hE / 3 + (q : ℝ) * h3 + 18 * hi - ex
  refine (hp.add 0 hX hY).trans ?_
  rw [star, hp.prod]
  simp only [Fin.sum_univ_six, hw, Matrix.cons_val]
  linarith [hd.self a, hd.triangle a a' b', hd.triangle a c c']

end Far

theorem shortWords (p : ℕ) [Fact p.Prime] (h : ¬ CrossingBuilt p) : ShortWords (AlgebraicClosure (ZMod p)) := by
  obtain ⟨c, hc, h⟩ := Far.exists_strip (AlgebraicClosure (ZMod p)) p h
  obtain ⟨ε, h0, h1, h2⟩ : ∃ ε > 0, ε ≤ √(c / 8) ∧ ε ≤ 2 ^ (-864 : ℝ) :=
    ⟨_, lt_min (by positivity) (Real.rpow_pos_of_pos two_pos _), min_le_left .., min_le_right ..⟩
  refine ⟨ε, h0, Filter.frequently_atTop.2 fun N => ?_⟩
  obtain ⟨ρ, e, hρ, hN, lo, hi, h⟩ := h (1 / (N + 2)) (by positivity)
  have he : 0 < e := lo.trans_lt' (by positivity)
  rw [lt_div_iff₀ (by positivity)] at hN
  have hN0 : 0 ≤ ρ * N := by positivity
  obtain ⟨n, n1, n2⟩ : ∃ n : ℕ, 7 ≤ n * e ∧ n * e ≤ 8 := ⟨⌈7 / e⌉₊, (div_le_iff₀ he).1 (Nat.le_ceil _), by
    grw [Nat.ceil_lt_add_one (by positivity), add_mul, div_mul_cancel₀ _ he.ne']; linarith⟩
  refine ⟨n, Nat.cast_le.1 (le_of_mul_le_mul_right (by linear_combination n1 + (N : ℝ) * hi + 2 * hN + 4 * hρ) he),
    fun ι _ _ q 𝓛 hι q1 q2 hL => h.isFar hι (by linarith) (by grw [← q1, n1]) (by grw [q2]; push_cast; linarith) ?_ h2⟩
  obtain k | k := 𝓛.card.eq_zero_or_pos
  · simp [k]
  grw [(Real.logb_le_iff_le_rpow one_lt_two (Nat.cast_pos.2 k)).2 hL, h1]
  rw [← sq_le_one_iff₀ (by positivity), mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  linear_combination (n / 8 : ℝ) * lo + n2 / 8

end RamanujanBound.HardFields
