import Gln.GaussianModel.RationalPoints.Construction.Peeling.Basic

noncomputable section
namespace GaussianFoundations.Points.Construction.Peel
open Filter Topology Finset
variable {α β : Type*} [Lattice α] [OrderBot α] [RankLattice α] [Lattice β] [OrderBot β] [RankLattice β] {σ : ℕ → ℝ} {B K : ℝ}

theorem eventually_mul_le (K : ℝ) {ε : ℝ} (p : 0 < ε) : ∀ᶠ δ in 𝓝[>] 0, K * δ ≤ ε :=
  (((continuous_const_mul K).tendsto' 0 0 (mul_zero K)).eventually_le_const p).filter_mono nhdsWithin_le_nhds

theorem exists_pos {P : ℝ → Prop} (h : ∀ᶠ δ in 𝓝[>] 0, P δ) : ∃ δ > 0, P δ := (eventually_mem_nhdsWithin.and h).exists

def Deg.Blocks (Q : Deg β) (Lo Hi : β) (σ h n : ℕ → ℝ) : Prop := ∀ N, ∀ δ > 0, ∃ M : ℕ → β,
  (∀ i < N, Q.Drops Hi (M i) (-σ i) (h i + δ) ∧ exc Lo (M i) ≤ δ) ∧ ∀ i ≤ N, ∀ S ≤ Hi, (∀ j < i, S ≤ M j) → rk S ≤ rk Lo + n i + δ

structure Tail (s e : ℕ → ℝ) : Prop where
  mono : Monotone s
  sum : Summable fun i => (s (i + 1) - s i) * e (i + 1)
  small : Tendsto (fun i => s i * e i) atTop (𝓝 0)

def Deg.Moderate (D : Deg α) (s : ℕ → ℝ) (Y : α) : Prop := ∃ δ : ℕ → ℝ, Summable δ ∧ ∀ i, D.ApproxSlopeBoundPrice Y (δ i) (s i)

theorem Deg.Moderate.mem {D : Deg α} {s Y} (h : D.Moderate s Y) : D.C Y := (h.choose_spec.2 0).mem
theorem Deg.ApproxSlopeBoundPrice.moderate {D : Deg α} {Y} (h : D.ApproxSlopeBoundPrice Y 0 K) : D.Moderate (fun _ => K) Y := ⟨0, summable_zero, fun _ => h⟩

theorem Deg.ApproxSlopeBoundPrice.h0_le {D : Deg α} {Y Y' δ} (p : D.ApproxSlopeBoundPrice Y δ K) (y : D.C Y') (l : Y ≤ Y') : D.h0 Y Y' (-K) ≤ δ :=
  D.h0_le p.mem y l fun X x a _ => by have := p.le x; rw [dist_comm, dist_of_le a] at this; linarith

theorem Deg.ApproxSlopeBoundPrice.h1_le {D : Deg α} {Y Y' δ} (p : D.ApproxSlopeBoundPrice Y' δ K) (y : D.C Y) (l : Y ≤ Y') : D.h1 Y Y' K ≤ δ :=
  D.hn.h1_le ⟨y, p.mem, l⟩ fun X x _ a => by have := p.le x; rw [dist_of_le a] at this; linarith

theorem Tail.const {e : ℕ → ℝ} (h : Tendsto e atTop (𝓝 0)) : Tail (fun _ => K) e := ⟨monotone_const, by simp, by simpa using h.const_mul K⟩

theorem Tail.of_summable {e : ℕ → ℝ} (a : Antitone e) (h : Summable e) : Tail (↑) e := by
  have n := a.le_of_tendsto h.tendsto_atTop_zero
  refine ⟨Nat.mono_cast, by simpa using (summable_nat_add_iff 1).2 h, squeeze_zero (fun i => mul_nonneg i.cast_nonneg (n i)) (fun i => ?_)
    (by simpa using (h.tendsto_sum_tsum_nat.sub (h.tendsto_sum_tsum_nat.comp (Nat.tendsto_div_const_atTop two_ne_zero))).const_mul 2)⟩
  grw [← sum_Ico_eq_sub _ (i.div_le_self 2), ← card_nsmul_le_sum _ _ (e i) fun j m => a (mem_Ico.1 m).2.le, nsmul_eq_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by norm_cast; simp; omega) (n i)

namespace Deg.Blocks
variable {Q : Deg β} {Lo Hi S : β} {h n : ℕ → ℝ}

theorem of_points (k : ∀ N, ∀ δ > (0 : ℝ), ∃ (m : ℕ) (M : ℕ → β), 0 < m ∧
    (∀ k < N * m, Q.Drops Hi (M k) (-σ (k / m)) ((h (k / m) + δ) / m) ∧ exc Lo (M k) ≤ δ / m) ∧
      ∀ i ≤ N, ∀ S ≤ Hi, (∀ k < i * m, S ≤ M k) → rk S ≤ rk Lo + n i + δ) : Q.Blocks Lo Hi σ h n := fun N δ p => by
  obtain ⟨_ | m, M, z, a, b⟩ := k N δ p
  · omega
  have lt {i j} (l : i < N) (l' : j ≤ m) : (m + 1) * i + j < N * (m + 1) := by nlinarith
  choose! P d e l using fun i (l : i < N) => Drops.block (D := Q) (H := Hi) (s := -σ i) (h := (h i + δ) / (m + 1 : ℕ)) m
    (fun j l' => by simpa [Nat.mul_add_div z, Nat.div_eq_of_lt (Nat.lt_succ_of_le l')] using (a _ (lt l l')).1) fun j l' => (a _ (lt l l')).2
  simp only [Nat.cast_succ, mul_div_cancel₀ _ (Nat.cast_add_one_ne_zero (R := ℝ) m)] at d e
  refine ⟨P, fun i l => ⟨d i l, e i l⟩, fun i li S s t => b i li S s fun k lk => ?_⟩
  have c := (Nat.div_lt_iff_lt_mul z).2 lk
  simpa [Nat.div_add_mod] using (l _ (c.trans_le li) S).1 (t _ c) _ (Nat.le_of_lt_succ (Nat.mod_lt k z))

theorem le (k : Q.Blocks Lo Hi σ h n) (mono : Monotone σ) (small : Tendsto n atTop (𝓝 0))
    (sum : ∀ᶠ N in atTop, ∑ i ∈ range N, (h i + (σ (i + 1) - σ i) * n (i + 1)) ≤ B) (s : Q.C S) (lo : Lo ≤ S) (hi : S ≤ Hi) :
    Q.C Lo ∧ Q.d S - Q.d Lo ≤ σ 0 * (rk S - rk Lo) + B := by
  refine (Q.of_near (t := Q.d S - σ 0 * (rk S - rk Lo) - B) fun ε p => ?_).imp_right fun _ => by linarith
  obtain ⟨η, q, e⟩ := exists_pos (eventually_mul_le (3 * |σ 0| + 4) p)
  obtain ⟨N, sum, small⟩ := (sum.and (small.eventually_le_const q)).exists
  obtain ⟨δ, r, e₁, e₂, e₃⟩ := exists_pos ((eventually_mul_le 1 q).and <| (eventually_mul_le N q).and (eventually_mul_le (|σ N| * N + N + σ N - σ 0) q))
  obtain ⟨M, a, b⟩ := k N δ r
  have H (i) (l : i ≤ N) : ∃ X, Q.C X ∧ X ≤ Hi ∧ (∀ j < i, X ≤ M j) ∧ exc Lo X ≤ i * δ ∧ Q.d S - σ 0 * (rk S - rk Lo) ≤
      Q.d X - σ i * (rk X - rk Lo) + ∑ i ∈ range i, (h i + (σ (i + 1) - σ i) * n (i + 1)) + (i + σ i - σ 0) * δ := by
    induction i with
    | zero => exact ⟨S, s, hi, by simp [excess_eq_zero₂.2 lo]⟩
    | succ i H =>
      obtain ⟨X, x, u, m, e, d⟩ := H (by omega)
      have m' : ∀ j < i + 1, X ⊓ M i ≤ M j := Nat.forall_lt_succ_right.2 ⟨fun j l => inf_le_left.trans (m j l), inf_le_right⟩
      refine ⟨_, (a i l).1.mem x, inf_le_left.trans u, m', by grw [excess_inf_le₂, e, (a i l).2]; push_cast; linarith, ?_⟩
      have c := (a i l).1.le x u
      rw [excess_eq_rank_sub_rank_inf₂] at c; rw [sum_range_succ]; push_cast
      linarith [mul_le_mul_of_nonneg_left (b _ l _ (inf_le_left.trans u) m') (sub_nonneg.2 (mono (i.le_add_right 1)))]
  obtain ⟨X, x, u, m, c, d⟩ := H N le_rfl
  have f : exc X Lo ≤ 3 * η := by linarith [b N le_rfl X u m, excess_swap₂ X Lo]
  refine ⟨X, x, ?_, by linarith [dist_eq_excess_add_excess X Lo, mul_nonneg (abs_nonneg (σ 0)) q.le]⟩
  rw [show rk X - rk Lo = exc X Lo - exc Lo X by linarith [excess_swap₂ X Lo]] at d
  linarith [mul_le_mul ((neg_le_neg (mono N.zero_le)).trans (neg_le_abs (σ 0))) f (exc_nonneg ..) (abs_nonneg _), mul_le_mul (le_abs_self (σ N)) c (exc_nonneg ..) (abs_nonneg _)]

end Deg.Blocks

namespace Grids
variable {X : Along α} {D : Deg α} {a : ℕ} {Q : Deg β} {H : α → β} {u : ℝ} {Y Y' : α} (G : Grids X D a Q H u)

theorem small (x : X.C Y) (x' : X.C Y') (l : Y ≤ Y') : Tendsto (fun i : ℕ => u * X.h0 Y Y' (a - i)) atTop (𝓝 0) := by
  simpa using ((X.small x x' l).comp (f := fun i : ℕ => (a - i : ℤ)) (tendsto_atTop_atBot.2 fun b => ⟨(a - b).toNat, by omega⟩)).const_mul u

include G

theorem mono (x : X.C Y) (x' : X.C Y') (l : Y ≤ Y') : H Y ≤ H Y' := by rw [← inf_eq_left, ← G.map_inf x x', inf_eq_left.2 l]

theorem rk_le (x : X.C Y) (x' : X.C Y') (l : Y ≤ Y') : rk (H Y') ≤ rk (H Y) + u * X.h0 Y Y' a := le_of_forall_pos_le_add fun δ p => by
  classical
  obtain ⟨m, φ, -, -, R⟩ := G.out 0 (s := {Y, Y'}) (by simp [x, x']) p
  simpa using R 0 le_rfl Y (by simp) Y' (by simp) l _ le_rfl

theorem blocks_weigh {w : Weights α} (i : w.WeightsInClass D.C) (j : w.WeightsInClass X.C) (y : D.C Y) (y' : D.C Y') (x : X.C Y) (x' : X.C Y') (l : Y ≤ Y') (σ : ℕ → ℝ) :
    (Q.weigh (w.map (Prod.map id H))).Blocks (H Y) (H Y') σ (fun i => u * (D.weigh w).h0 Y Y' (-σ i)) fun i => u * X.h0 Y Y' (a - i) :=
  .of_points fun N δ p => by
    classical
    have z := G.pos
    choose K n b using fun i => Deg.exists_between (D := D.weigh w) y y' l (-σ i) (show 0 < δ / 2 / u by positivity)
    obtain ⟨η, q, e, e'⟩ := exists_pos ((eventually_mul_le 1 p).and ((range N).eventually_all.2 fun i _ => eventually_mul_le (K i + w.total) (half_pos p)))
    obtain ⟨m, φ, m0, P, R⟩ := G.out N (s := {Y, Y'} ∪ (w.map Prod.snd).toFinset) (by simpa [x, x'] using fun F t m => j (t, F) m) q
    refine ⟨m, (φ · Y), m0, fun k lk => ?_, fun i li S s t => (R i li Y (by simp) Y' (by simp) l S s t).trans (by linarith)⟩
    obtain ⟨P, V⟩ := P k lk
    refine ⟨⟨(Q.inf · (P.mem y)), fun {S} s t => ?_⟩, (V Y (by simp)).trans (by gcongr; linarith)⟩
    have A := P.window (s := -σ (k / m)) (h := (D.weigh w).h0 Y Y' (-σ (k / m)) + δ / 2 / u) i y y' (n (k / m))
      (fun S c => le_of_eq_of_le (by simp only [Deg.weigh, Weights.sum_sub]; ring) (b _ S c)) (Q.sup s (P.mem y)) (le_sup_of_le_right (P.mono D.bot y bot_le))
    have := (abs_nonneg _).trans (n (k / m))
    grw [excess_eq_zero₂.2 le_sup_right, excess_sup_le₂, excess_eq_zero₂.2 (P.mono y y' l), excess_mono₃ t le_rfl, V Y' (by simp)] at A
    have C := Weights.WeightsInClass.sum_le (w := w) (C := fun F => exc (H F) (φ k F) ≤ η / m) (f := fun F => rk (S ⊓ H F) - rk (S ⊓ φ k Y ⊓ H F))
      (g := fun F => (rk ((S ⊔ φ k Y) ⊓ φ k F) - rk (φ k Y ⊓ φ k F)) + η / m) (fun p m => V _ (mem_union_right _ (List.mem_toFinset.2 (List.mem_map_of_mem m))))
      fun F v => by
        have c := excess_triangle₄ (S ⊓ H F) ((S ⊔ φ k Y) ⊓ φ k F) (φ k Y)
        grw [excess_inf_inf, excess_eq_zero₂.2 le_sup_left, v, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_right_comm S, inf_right_comm (S ⊔ _), inf_eq_right.2 (le_sup_right (a := S) (b := φ k Y))] at c
        linarith
    rw [Weights.sum_add, Weights.sum_sub, Weights.sum_const] at C
    have E (S) : (Q.weigh (w.map (Prod.map id H))).d S = Q.d S + w.sum fun F => rk (S ⊓ H F) := by simp [Deg.weigh, Weights.sum, Function.comp_def]
    rw [E, E, exc]
    linear_combination A + C + Q.super s (P.mem y) + (m : ℝ)⁻¹ * e' (k / m) (mem_range.2 ((Nat.div_lt_iff_lt_mul m0).2 lk)) +
      δ / 2 / m * mul_inv_cancel₀ z.ne'

theorem blocks (y : D.C Y) (y' : D.C Y') (x : X.C Y) (x' : X.C Y') (l : Y ≤ Y') (σ : ℕ → ℝ) :
    Q.Blocks (H Y) (H Y') σ (fun i => u * D.h0 Y Y' (-σ i)) fun i => u * X.h0 Y Y' (a - i) := by
  simpa [Deg.weigh] using G.blocks_weigh (w := []) (by simp) (by simp) y y' x x' l σ

theorem lower {s δ : ℕ → ℝ} (mono : Monotone s) (y : ∀ i, D.ApproxSlopeBoundPrice Y (δ i) (s i)) (y' : D.ApproxSlopeBoundPrice Y' 0 K) (x : X.C Y) (x' : X.C Y') (l : Y ≤ Y')
    (b : ∀ᶠ N in atTop, (s 0 + K) * |X.h0 Y Y' 0| + ∑ i ∈ range N, (δ i + (s (i + 1) - s i) * X.h0 Y Y' (-(i + 1 : ℕ))) ≤ B) (q : Q.C (H Y')) :
    Q.C (H Y) ∧ Q.d (H Y') / u - Q.d (H Y) / u ≤ a * (D.d Y' - D.d Y) + K * (X.h0 ⊥ Y 0 - X.d Y') + B := by
  have n := y'.nonneg; have z := G.pos; have n' i := (y i).nonneg
  refine ((G.blocks (y 0).mem y'.mem x x' l fun i => if i < a then -K else s (i - a)).le
    (B := u * (a * (D.d Y' - D.d Y + K * (rk Y' - rk Y)) + B - if a = 0 then (s 0 + K) * |X.h0 Y Y' 0| else 0))
    (fun i j l => by have := mono (Nat.sub_le_sub_right l a); have := n' (j - a); grind) (small x x' l) ?_ q (G.mono x x' l) le_rfl).imp_right fun h => ?_
  · rw [← map_add_atTop_eq_nat a, eventually_map]
    filter_upwards [b] with N b
    grw [← b, add_comm N, sum_range_add]
    refine (add_le_add (b := u * (a * (D.d Y' - D.d Y + K * (rk Y' - rk Y)) + if a = 0 then 0 else (s 0 + K) * |X.h0 Y Y' 0|)) ?_
      (sum_le_sum (g := fun i => u * (δ i + (s (i + 1) - s i) * X.h0 Y Y' (-(i + 1 : ℕ)))) fun i _ => ?_)).trans (by rw [← mul_sum]; split <;> linarith)
    · obtain _ | a := a
      · simp
      rw [sum_range_succ, sum_congr rfl (g := fun _ => u * D.h0 Y Y' K) fun i m => by simp [mem_range.1 m, (mem_range.1 m).le]]
      have := n' 0
      simp; linear_combination u * (a + 1) * y'.h0_pos (y 0).mem l le_rfl + u * (s 0 + K) * le_abs_self (X.h0 Y Y' 0)
    · simp [add_assoc, -neg_add_rev]; linear_combination u * (y i).h0_le y'.mem l
  · rw [← sub_div, div_le_iff₀ z]
    have b := X.anti x a.zero_le
    have b' := (X.anti x').le_of_tendsto (X.large x') a
    have e := G.rk_le x x' l
    rw [G.rk_eq x, G.rk_eq x'] at h e
    obtain rfl | a0 := a.eq_zero_or_pos
    · have := n' 0
      simp at h e b' ⊢; linear_combination h + K * u * b' + (s 0 + K) * (e + u * le_abs_self (X.h0 Y Y' 0))
    · simp only [a0, a0.ne', ↓reduceIte, Nat.cast_zero] at h b; linear_combination h + K * u * (b + b')

omit G in
theorem exists_lower {s : ℕ → ℝ} (y : D.Moderate s Y) (t : Tail s fun i => X.h0 Y Y' (-i)) (y' : D.Bounded Y') (x : X.C Y) (x' : X.C Y') (l : Y ≤ Y') :
    ∃ B, ∀ {β : Type} [Lattice β] [OrderBot β] [RankLattice β] {a} {Q : Deg β} {H u}, Grids X D a Q H u → Q.C (H Y') →
      Q.C (H Y) ∧ Q.d (H Y') / u - Q.d (H Y) / u ≤ a * (D.d Y' - D.d Y) + B := by
  obtain ⟨δ, m, y⟩ := y; obtain ⟨K, y'⟩ := y'
  obtain ⟨B, b⟩ := ((m.add t.sum).tendsto_sum_tsum_nat.const_add ((s 0 + K) * |X.h0 Y Y' 0|)).isBoundedUnder_le
  exact ⟨_, fun G q => (G.lower t.mono y y' x x' l b q).imp_right (·.trans_eq (add_assoc ..))⟩

theorem window {w : Weights α} {s : ℝ} (fin : ∀ ⦃Y⦄, D.C Y → X.C Y) (q : Q.C (H Y')) (i : w.WeightsInClass D.C) (y : D.Bounded Y) (y' : D.Bounded Y') (l : Y ≤ Y')
    (k : ∀ S, D.C S → Y ≤ S → S ≤ Y' → D.d S - D.d Y + w.sum (fun F => rk (S ⊓ F) - rk (Y ⊓ F)) ≤ s * (rk S - rk Y)) :
    Q.d (H Y') / u - Q.d (H Y) / u + w.sum (fun F => X.h0 ⊥ (Y' ⊓ F) a - X.h0 ⊥ (Y ⊓ F) a) ≤ s * (X.h0 ⊥ Y' a - X.h0 ⊥ Y a) := by
  have x := fin y.mem; have x' := fin y'.mem; have z := G.pos
  have b : (D.weigh w).h0 Y Y' (-s) ≤ 0 := Deg.h0_le _ y.mem y'.mem l fun S c a b => by
    have := k S c a b; simp only [Deg.weigh, Weights.sum_sub] at *; linarith
  have h := ((G.blocks_weigh i (i.mono fin) y.mem y'.mem x x' l fun _ => s).le (B := 0) monotone_const (small x x' l)
    (.of_forall fun _ => sum_nonpos fun _ _ => by simpa using mul_nonpos_of_nonneg_of_nonpos z.le b) q (G.mono x x' l) le_rfl).2
  have E {Y} (x : X.C Y) : (Q.weigh (w.map (Prod.map id H))).d (H Y) = u * (Q.d (H Y) / u + w.sum fun F => X.h0 ⊥ (Y ⊓ F) a) := by
    rw [mul_add, mul_div_cancel₀ _ z.ne', ← Weights.sum_mul, ← i.sum_eq fun F f => G.map_inf x (fin f) ▸ G.rk_eq (X.inf x (fin f))]
    simp [Deg.weigh, Weights.sum, Function.comp_def]
  rw [E x, E x', G.rk_eq x, G.rk_eq x'] at h
  exact le_of_mul_le_mul_left (by rw [Weights.sum_sub]; linarith) z

theorem windows (fin : ∀ ⦃Y⦄, D.C Y → X.C Y) (q : ∀ ⦃Y⦄, D.Bounded Y → Q.C (H Y)) : Windows D (X.h0 ⊥ · a) fun Y => Q.d (H Y) / u :=
  fun _ _ _ _ i y y' => G.window fin (q y') i y y'

end Grids
end GaussianFoundations.Points.Construction.Peel
