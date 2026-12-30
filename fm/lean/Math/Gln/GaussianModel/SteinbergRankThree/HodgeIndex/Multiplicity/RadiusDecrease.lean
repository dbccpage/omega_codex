import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Multiplicity.CuttingFamilies
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Multiplicity.ImposedPoints

noncomputable section

namespace SteinbergRankThree.Hodge.Letters
open GaussianFoundations GaussianFoundations.Galois Maass

variable {Ω : Lin} [Tensor Ω] {V : Polarised Ω} {P : Points V.const V.field} {B b : Sys Ω → ℝ} {X Y : Sys Ω} {n m r : ℕ}
  {g h C ε η s U M κ Λ l ρ T θ μ β : ℝ}

variable (P) in
structure Scale (g C ε η : ℝ) (n : ℕ) (B : Sys Ω → ℝ) (s U : ℝ) : Prop where
  g_pos : 0 < g
  g_le : g ≤ 1 / 10
  one_le : 1 ≤ C
  ε_nonneg : 0 ≤ ε
  two_le : 2 ≤ n
  s_pos : 0 < s
  U_pos : 0 < U
  long : C ^ 4 / g ^ 2 ≤ η * n
  splits : Splits V.const V.field B
  bound {Y : Sys Ω} {ρ : ℝ} : ρ ^ 2 * B Y ≤ U → ρ ≤ C
  family {Y : Sys Ω} {σ : ℝ} : Y.Over V.const V.field → g ≤ σ → σ ^ 2 * B Y ≤ U → Family P Y (σ * s) (σ ^ 2 * B Y) g ε

theorem Scale.of_weight (w : P.IsWeight b s M κ Λ) (g0 : 0 < g) (g1 : g ≤ 1 / 10) (C1 : 1 ≤ C) (ε0 : 0 < ε) (n2 : 2 ≤ n) (s0 : 0 < s) (U0 : 0 < U)
    (κ0 : 0 < κ) (long : C ^ 4 / g ^ 2 ≤ η * n) (hU : U ≤ g * C ^ 2 * (κ * s ^ 2)) (hM : (C / g) ^ 2 ≤ M) (hΛ : g * (C / g) ^ 2 ≤ ε * Λ) :
    Scale P g C ε η n (fun Y => (b Y + g * κ) * s ^ 2) s U := by
  have bound {Y ρ} (h : ρ ^ 2 * ((b Y + g * κ) * s ^ 2) ≤ U) : ρ ≤ C := by
    have := w.nonneg Y
    exact le_of_sq_le_sq (le_of_mul_le_mul_left (a := g * κ * s ^ 2) (by linarith [show 0 ≤ ρ ^ 2 * b Y * s ^ 2 by positivity]) (by positivity))
      (by linarith)
  refine ⟨g0, g1, C1, ε0.le, n2, s0, U0, long, ⟨fun Y => by have := w.nonneg Y; positivity, fun y q z => by rw [w.const y q z], fun n a c l => ?_⟩,
    bound, fun {Y σ} y lo hi => ?_⟩
  · have := mul_le_mul_of_nonneg_right (w.chain n a c l) (sq_nonneg s)
    rw [Hulls.exc_sup_eq_sub_of_le l] at this ⊢
    linarith
  have σ0 := g0.trans_le lo
  have h₁ : C ≤ C / g := le_div_self (by linarith) g0 (by linarith)
  have h₂ : C / g ≤ M := (le_self_pow₀ (C1.trans h₁) two_ne_zero).trans hM
  have M0 : 0 < M := by linarith
  have Λ0 : 0 < Λ := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hΛ) ε0.le
  have h₃ : b Y * (σ * s) ^ 2 ≤ σ ^ 2 * ((b Y + g * κ) * s ^ 2) := by linarith [show 0 ≤ g * κ * (σ * s) ^ 2 by positivity]
  have h₄ : b Y * (σ * s) ^ 2 ≤ g * (C / g) ^ 2 * (κ * (σ * s) ^ 2) := calc
    _ ≤ _ := h₃.trans (hi.trans hU)
    _ = g * (C / g) ^ 2 * (κ * (g * s) ^ 2) := by field_simp
    _ ≤ _ := by gcongr
  refine .family_of_not_vanishingCodimGe (w.cheap y ⟨?_, ?_⟩) (by positivity) (by positivity) (by positivity) h₃ (by grw [h₄, hM]; linarith) (by grw [h₄, hΛ]; linarith)
  · have : 1 ≤ M * σ := by grw [← lo, C1, ← div_le_iff₀ g0, h₂]
    rw [div_le_iff₀ M0]; linarith [mul_le_mul_of_nonneg_right this s0.le]
  · grw [bound hi, h₁, h₂, mul_comm]

namespace Scale
variable (S : Scale P g C ε η n B s U)

abbrev round (m : ℕ) : Round V.const V.field where
  P := P
  s := s
  C := C
  D := n * (g / C)
  ε := ε
  m := m
  Letter := IsLetter V.const V.field B U
  le := V.le
  s_pos := S.s_pos
  D_pos := by obtain ⟨⟩ := S; positivity
  ε_nonneg := S.ε_nonneg
  source y := y.over.source
  bound := fun ⟨_, p, _, l, b, _⟩ => ⟨p, S.bound (b.trans l)⟩

theorem tail_le : (S.round m).tail n 0 ≤ η := by
  obtain ⟨⟩ := id S
  refine le_trans (le_of_eq ?_) ((div_le_iff₀ (by positivity)).2 S.long)
  simp only [Round.tail, max_self, zero_pow two_ne_zero, zero_add]
  field_simp

variable [Complete Ω]
include S

theorem packs_words {o : ℝ} (w : (S.round m).Words n X o ρ) (order : n * (1 + 2 * g) ≤ o) (radius : n * (T + g / C) ≤ ρ)
    (H : ∀ Y ρ, Prods (IsLetter V.const V.field B U) n Y ρ → n * T ≤ ρ → Packs P Y (n * s) r (3 * η * r) (5 ^ n * ε)) :
    Packs P X (n * s) (r + m) (3 * η * (r + 1)) (5 ^ n * ε) := by
  obtain ⟨⟩ := id S
  have η0 := ((S.round m).tail_nonneg n 0).trans S.tail_le
  rw [mul_add_one]
  refine w.packs (by positivity) (mul_le_mul_of_nonneg_right ?_ S.s_pos.le) S.tail_le (by positivity) le_rfl fun Y ρ' y le => H Y ρ' y ?_
  · dsimp only; linarith [mul_le_mul_of_nonneg_left (div_le_self S.g_pos.le S.one_le) n.cast_nonneg]
  · dsimp only at le; linarith

theorem cuts (l0 : 0 ≤ l) (l1 : l ≤ g) (y : IsLetter V.const V.field B U Y ρ) :
    ∃ o, (S.round 1).Cuts Y o (ρ * (1 - (1 + g) * l ^ 2 / 2)) ∧ (1 - 2 * g) * (l * ρ - g) ≤ o := by
  obtain ⟨⟩ := id S
  have hρ := (S.round 1).bound y
  obtain ⟨y, ρ0, u, uU, b, full⟩ := y
  obtain ⟨u, u0, uU, b, full⟩ : ∃ u > 0, u ≤ U ∧ ρ ^ 2 * B Y ≤ u ∧ u ≤ Y.hull V.const u := by
    obtain p | p := lt_or_ge 0 u
    · exact ⟨u, p, uU, b, by rwa [Sys.hull_eq_div, le_div_iff₀ y.pos]⟩
    · have q : 0 < min 1 U := by positivity
      exact ⟨_, q, min_le_right .., by linarith, (y.hull_of_le_one q.le (min_le_left ..)).ge⟩
  have l2 : l ^ 2 ≤ 1 := pow_le_one₀ l0 (by linarith)
  obtain ⟨σ, hσ, lo, cost, f⟩ : ∃ σ ∈ Set.Icc 0 C, l * ρ - g ≤ σ ∧ σ ^ 2 * B Y ≤ l ^ 2 * u ∧ Family P Y (σ * s) (σ ^ 2 * B Y) g ε := by
    obtain p | p := le_total (l * ρ) g
    · exact ⟨0, ⟨le_rfl, by linarith⟩, by linarith, by simp; positivity, by simpa using .zero y S.g_pos.le S.ε_nonneg⟩
    have c : (l * ρ) ^ 2 * B Y ≤ l ^ 2 * u := by grw [mul_pow, mul_assoc, b]
    have c' := c.trans ((mul_le_of_le_one_left u0.le l2).trans uU)
    exact ⟨l * ρ, ⟨by positivity, S.bound c'⟩, by linarith, c, S.family y p c'⟩
  exact ⟨_, f.cuts (R := S.round 1) (e := 0) (γ := l ^ 2) V.polarised_const_rich V.swaps S.splits rfl y hσ hρ S.g_pos (by linarith) u0 uU b (by simpa)
    (mul_nonneg (sq_nonneg _) (S.splits.nonneg _)) (by simpa) (by rw [zero_add]; gcongr) (by positivity) (by nlinarith) (by linarith),
    mul_le_mul_of_nonneg_left lo (by linarith)⟩

theorem words (l0 : 0 ≤ l) (l1 : l ≤ g) (y : Prods (IsLetter V.const V.field B U) m Y ρ) :
    ∃ o, (S.round 1).Words m Y o (ρ * (1 - (1 + g) * l ^ 2 / 2)) ∧ (1 - 2 * g) * (l * ρ - m * g) ≤ o := by
  induction y with
  | one => exact ⟨0, by simpa using .one, by simp⟩
  | mul y _ ih =>
    obtain ⟨o, w, le⟩ := ih
    obtain ⟨o', c, le'⟩ := S.cuts l0 l1 y
    exact ⟨o' + o, by rw [add_mul]; exact w.mul c, by push_cast; linarith⟩

theorem packs (T0 : 0 ≤ T) (T1 : T ≤ C) (large : (2 / g) ^ 2 + (1 + 24 * g) * r ≤ T ^ 2) (Y ρ) (y : Prods (IsLetter V.const V.field B U) n Y ρ)
    (le : n * T ≤ ρ) : Packs P Y (n * s) r (3 * η * r) (5 ^ n * ε) := by
  have g0 := S.g_pos
  have g1 := S.g_le
  have C1 := S.one_le
  induction r generalizing T Y ρ with
  | zero => simpa [Packs] using Points.saves_zero le_rfl
  | succ r ih =>
    push_cast at large ⊢
    have lo : 2 ≤ T * g := (div_le_iff₀ g0).1 (le_of_sq_le_sq (le_trans (le_add_of_nonneg_right (by positivity)) large) T0)
    have T2 : 2 ≤ T := lo.trans (mul_le_of_le_one_right T0 (by linarith))
    obtain ⟨l, l0, l1, e⟩ : ∃ l, 0 ≤ l ∧ l ≤ g ∧ l * T = 1 + 7 * g :=
      ⟨(1 + 7 * g) / T, by positivity, (div_le_iff₀ (by positivity)).2 (by linarith), by field_simp⟩
    obtain ⟨o, w, order⟩ := S.words l0 l1 y
    have g2 : g ^ 2 ≤ g / 10 := by nlinarith only [g0, g1]
    have g3 : g ^ 3 ≤ g / 100 := by nlinarith only [g0, g2]
    have f0 : 0 ≤ (1 + g) * l ^ 2 / 2 := by positivity
    have f1 : (1 + g) * l ^ 2 / 2 ≤ 1 / 2 := by grw [l1]; linarith
    have d0 : 0 ≤ g / C := by positivity
    have d1 := div_le_self g0.le C1
    have d2 : T * (g / C) ≤ g := by grw [T1, mul_div_cancel₀ _ (by positivity)]
    refine S.packs_words (T := T * (1 - (1 + g) * l ^ 2 / 2) - g / C) w (le_trans ?_ order) ?_ (ih ?_ ?_ ?_)
    · have : n * (1 + 7 * g) ≤ l * ρ := by grw [← le, ← e, mul_left_comm]
      linarith [mul_le_mul_of_nonneg_left this (show 0 ≤ 1 - 2 * g by linarith),
        mul_nonneg n.cast_nonneg (show 0 ≤ 2 * g - 12 * g ^ 2 by linarith)]
    · linarith [mul_le_mul_of_nonneg_right le (show 0 ≤ 1 - (1 + g) * l ^ 2 / 2 by linarith)]
    · linarith [mul_le_mul_of_nonneg_left f1 T0]
    · linarith [mul_nonneg T0 f0]
    · linarith [sq_nonneg (T * ((1 + g) * l ^ 2 / 2) + g / C), congr((1 + g) * $e ^ 2)]

theorem packs_pow (x : X.Over V.const V.field) (b : B X ≤ β) (e : ρ ^ 2 * β = U) (full : (1 - g) * U ≤ X.hull V.const U) (ρ2 : 2 ≤ ρ)
    (h0 : 0 < h) (h1 : h ≤ 1 / 10) (θ0 : 0 ≤ θ) (θ1 : θ ≤ 1) (μ0 : 0 ≤ μ) (small : g + 4 * μ ≤ h ^ 2) (f : Family P X s (θ * β) h ε)
    (few : m ≤ μ * ρ ^ 2) (large : (2 / g) ^ 2 + (1 + 24 * g) * r ≤ ρ ^ 2 * (1 - (1 + h) * (θ + 2 * (1 + 10 * h) ^ 2) / 3 * μ - 7 * g)) :
    Packs P (X ^ n) (n * s) (r + m) (3 * η * (r + 1)) (5 ^ n * ε) := by
  have g0 := S.g_pos
  have b0 := S.splits.nonneg X
  have β0 := b0.trans b
  have h2 : h ^ 2 ≤ h / 10 := by nlinarith only [h0, h1]
  have hb : ρ ^ 2 * B X ≤ U := by grw [b, e]
  have ρC := S.bound hb
  have ρ0 : 0 ≤ ρ := by linarith
  have loss {t} (t0 : 0 ≤ t) (t4 : t ≤ 4) : ((1 + h) * (g + t * μ) + 3 * g) / 2 ≤ 1 / 2 := by grw [t4, h1]; linarith
  have cut {σ c} (t : ℝ) (σ0 : 0 ≤ σ) (σ2 : σ ≤ 2) (t0 : 0 ≤ t) (t4 : t ≤ 4) (f : Family P X (σ * s) c h ε) (c0 : 0 ≤ c) (c1 : c ≤ t * β) :=
    f.cuts (R := S.round m) (γ := t * μ) (f := ((1 + h) * (g + t * μ) + 3 * g) / 2) V.polarised_const_rich V.swaps S.splits rfl x ⟨σ0, (σ2.trans ρ2).trans ρC⟩
      ⟨ρ0, ρC⟩ h0 (by linarith) S.U_pos le_rfl hb full c0 (by dsimp only; grw [few, c1, ← e]; linarith) (by grw [t4, small]) (by positivity)
      (by linarith [loss t0 t4]) (by linarith)
  have a1 : 1 ≤ (1 + 10 * h) ^ 2 := by linarith [sq_nonneg h]
  have a4 : (1 + 10 * h) ^ 2 ≤ 4 := by linarith
  have f' := S.family (σ := 1 + 10 * h) x (by linarith) (le_trans (by gcongr; linarith) hb)
  obtain ⟨i, j, rfl, ij, ji⟩ : ∃ i j, i + j = n ∧ (i : ℝ) ≤ j ∧ (j : ℝ) ≤ 2 * i :=
    ⟨n / 2, n - n / 2, by have := S.two_le; norm_cast; omega⟩
  have w := (Round.Words.one.mul_pow (cut θ zero_le_one one_le_two θ0 (by linarith) (by rwa [one_mul]) (by positivity) le_rfl) i).mul_pow
    (cut (σ := 1 + 10 * h) _ (by positivity) (by linarith) (sq_nonneg _) a4 (f'.mono (by linarith)) (by positivity) (by grw [b])) j
  rw [zero_add, mul_one (X ^ i), ← pow_add, add_comm j] at w
  obtain ⟨t, ht⟩ : ∃ t, t = (θ + 2 * (1 + 10 * h) ^ 2) / 3 := ⟨_, rfl⟩
  have t0 : 0 ≤ t := by linarith
  obtain ⟨f, hf⟩ : ∃ f, f = ((1 + h) * (g + t * μ) + 3 * g) / 2 := ⟨_, rfl⟩
  have f0 : 0 ≤ f := by rw [hf]; positivity
  refine S.packs_words (T := ρ * (1 - f - g)) w ?_ ?_ (S.packs (mul_nonneg ρ0 (by linarith [loss t0 (by linarith)]))
    ((mul_le_of_le_one_right ρ0 (by linarith)).trans ρC) (large.trans ?_))
  · push_cast
    linarith [mul_le_mul_of_nonneg_right ij (show 0 ≤ 2 * h + 2 * g by positivity),
      mul_nonneg j.cast_nonneg (show 0 ≤ 6 * h - 20 * h ^ 2 - 4 * g by linarith)]
  · grw [(div_le_self g0.le S.one_le).trans (le_mul_of_one_le_left g0.le (by linarith : 1 ≤ ρ))]
    subst hf ht
    push_cast
    linarith [mul_nonneg (mul_nonneg (sub_nonneg.2 ji) (sub_nonneg.2 (θ1.trans a1))) (show 0 ≤ ρ * (1 + h) * μ by positivity)]
  · rw [mul_pow, mul_div_assoc, ← ht]
    exact mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (f + g), mul_le_mul_of_nonneg_right h1 g0.le]) (sq_nonneg _)

end Scale
end SteinbergRankThree.Hodge.Letters
