import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Semistability.CovarianceSemistability
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Semistability.HarderNarasimhanChains

noncomputable section

namespace FormsAsCovers.Summit.Products

open Row Finset

section

variable {L L' : Type*} [Row L] [Row L'] {A X : L} {A' : L'}

theorem Map.len_eq (f : Map L L') (X Y) : len (f.map X ⊔ Y) + len (X ⊓ f.comap Y) = len X + len Y := by
  have a := f.le ⟨0, 0, 1, le_rfl, le_rfl⟩ X Y
  have b := f.le ⟨0, 0, -1, le_rfl, le_rfl⟩ X Y
  simp only [Weight.val] at a b; linarith

theorem Map.sub_le (f : Map L L') (w : Weight) (l : A ≤ X) (k : f.map A ≤ A') :
    w.val (f.map X ⊔ A') - w.val A' ≤ w.val X - w.val A + |w.l| * (len (X ⊓ f.comap A') - len A) := by
  linarith [f.le w X A', w.le_sub (le_inf l (f.gc.le_u k))]

@[simps] def Weight.both (θ : Weight) (κ : ℝ) : Weight := ⟨θ.m, θ.s + 1, θ.l + κ, θ.m_nonneg, by linarith [θ.s_nonneg]⟩

@[simp] theorem Weight.val_both (θ : Weight) (κ : ℝ) (X : L) : (θ.both κ).val X = θ.val X + wide X - κ * len X := by
  simp only [val, both]; ring

@[simps] def Weight.second (κ : ℝ) : Weight := ⟨0, 1, κ, le_rfl, zero_le_one⟩

@[simp] theorem Weight.val_second (κ : ℝ) (X : L) : (second κ).val X = wide X - κ * len X := by simp [val]

end

variable {L L' : ℕ → Type*} [∀ n, Row (L n)] [∀ n, Row (L' n)]

variable (L) in
structure Ladder where
  x (n : ℕ) : Map (L n) (L (n + 1))
  (A Z : ∀ n, L n)
  le (n) : A n ≤ Z n
  base (n) : (x n).map (A n) ≤ A (n + 1)
  top (n) : (x n).map (Z n) ≤ Z (n + 1)

namespace Ladder

variable (V : Ladder L) (V' : Ladder L') (R : ℕ)

def lower (n : Fin R) : L (n.1 + 1) := (V.x n).map (V.Z n) ⊔ V.A (n + 1)

def upper (n : Fin R) : L (n.1 + 1) := V.Z (n + 1)

def kernel : ℝ := ∑ n ∈ range R, (len (V.Z n ⊓ (V.x n).comap (V.A (n + 1))) - len (V.A n))

def val (w : Weight) (n : ℕ) : ℝ := w.val (V.Z n) - w.val (V.A n)

theorem lower_le : V.lower R ≤ V.upper R := fun _ => sup_le (V.top _) (V.le _)

theorem kernel_nonneg : 0 ≤ V.kernel R := sum_nonneg fun n _ => sub_nonneg.2 (len_mono (le_inf (V.le n) ((V.x n).gc.le_u (V.base n))))

theorem total (w : Weight) : V.val w R - V.val w 0 ≤ w.val (V.upper R) - w.val (V.lower R) + |w.l| * V.kernel R := by
  rw [← sum_range_sub, w.val_pi, w.val_pi, kernel, sum_range, sum_range, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_le_sum fun n _ => by simp only [val, upper, lower]; linarith [(V.x n).sub_le w (V.le n) (V.base n)]

theorem len_le : len (V.upper R) - len (V.lower R) ≤ len (V.Z R) - len (V.A R) + V.kernel R := by
  have := V.total R ⟨0, 0, 1, le_rfl, le_rfl⟩
  simp only [val, Weight.val, abs_one] at this; linarith [len_mono (V.le 0)]

structure Spans (S : ∀ n, L n → L' n) : Prop where
  span (n) : IsSpan (S n)
  lower (n) : S (n + 1) ((V.x n).map (V.Z n) ⊔ V.A (n + 1)) = (V'.x n).map (V'.Z n) ⊔ V'.A (n + 1)
  upper (n) : S n (V.Z n) = V'.Z n

structure Good (θ : Weight) (κ γ m : ℝ) : Prop where
  low : ∃ τ, R * τ ≤ γ * m ∧ ∀ n ≤ R, Low (θ.both (κ + γ)) (V.A n) (V.Z n) τ
  kernel : (|θ.l| + κ + 1) * V.kernel R ≤ γ * m
  size : len (V.Z R) - len (V.A R) ≤ m
  mean : V.val θ 0 ≤ V.val θ R + γ * m

variable {V V' R} {θ : Weight} {κ γ m C : ℝ} {S : ∀ n, L n → L' n}

abbrev spans (S : ∀ n, L n → L' n) (R : ℕ) (N : ∀ n : Fin R, L (n.1 + 1)) (n : Fin R) := S _ (N n)

theorem Spans.lower_eq (s : V.Spans V' S) : spans S R (V.lower R) = V'.lower R := funext fun _ => s.lower _

theorem Spans.upper_eq (s : V.Spans V' S) : spans S R (V.upper R) = V'.upper R := funext fun _ => s.upper _

theorem Spans.isSpan (s : V.Spans V' S) : IsSpan (spans S R) := .pi fun _ => s.span _

namespace Good

variable (g : V.Good R θ κ γ m) (κp : 0 ≤ κ) (γp : γ ∈ Set.Icc 0 1)

include g

theorem nonneg : 0 ≤ m := (sub_nonneg.2 (len_mono (V.le R))).trans g.size

theorem steps : Low (θ.both (κ + γ)) (V.lower R) (V.upper R) (γ * m) :=
  let ⟨_, t, l⟩ := g.low; (Low.pi fun n : Fin R => (l (n + 1) n.2).mono le_sup_right le_rfl).mono le_rfl (by simpa)

include κp γp

theorem len_le : len (V.upper R) - len (V.lower R) ≤ 2 * m := by
  nlinarith [V.len_le R, g.size, g.kernel, V.kernel_nonneg R, abs_nonneg θ.l, g.nonneg, γp.2]

theorem capped (l : κ + 1 ≤ C) : Capped θ C (V.lower R) (V.upper R) (2 * γ * (2 * m)) := by
  have p := mul_nonneg γp.1 g.nonneg
  exact ⟨(g.steps.weight (w' := θ.add C) le_rfl (by simp) (by simp; linarith [γp.2])).mono le_rfl (by linarith),
    by nlinarith [V.total R θ, g.mean, g.kernel, V.kernel_nonneg R]⟩

theorem balanced (w : ∀ n X, wide X = len (S n X)) (second : V.val (.second κ) 0 ≤ V.val (.second κ) R + γ * m) :
    Balanced θ κ (spans S R) (V.lower R) (V.upper R) (2 * γ * (2 * m)) := by
  have p := mul_nonneg γp.1 g.nonneg
  have e N : len (spans S R N) = wide N := by simp [w]
  refine ⟨V.lower_le R, fun N a b => ?_, (g.capped κp γp le_rfl).mean, ?_⟩ <;> simp only [e]
  · have := g.steps.le a b
    simp only [Weight.val_both] at this; nlinarith [g.len_le κp γp, len_mono a, γp.1]
  · have := V.total R (.second κ)
    simp only [Weight.val_second, Weight.second_l, abs_of_nonneg κp] at this; nlinarith [g.kernel, V.kernel_nonneg R, abs_nonneg θ.l]

end Good

theorem exists_semistable.{a} {δ : ℝ} (Cp : 0 ≤ C) (pos : 0 < δ) : ∃ γ₀ > 0, ∀ γ ∈ Set.Ioc 0 γ₀, ∀ {L L' L'' : ℕ → Type a} [∀ n, Row (L n)] [∀ n, Row (L' n)] [∀ n, Row (L'' n)]
    {V : Ladder L} {V' : Ladder L'} {V'' : Ladder L''} {S T R θ κ m}, 0 < m → 0 ≤ κ → κ + 1 ≤ C → V.Spans V' S → V.Spans V'' T → (∀ n X, wide X = len (S n X)) →
    V.Good R θ κ γ m → V'.Good R θ κ γ m → V''.Good R θ κ γ m → V.val (.second κ) 0 ≤ V.val (.second κ) R + γ * m →
    (∀ ⦃N⦄, V.lower R ≤ N → N ≤ V.upper R →
      len (V''.upper R) - len (spans T R N) ≤ C * (len (V.upper R) - len N + (wide (V.upper R) - wide N) + γ * m)) →
    ∀ ⦃N⦄, V''.lower R ≤ N → N ≤ V''.upper R → θ.val (V''.lower R) ≤ θ.val N + δ * m := by
  obtain ⟨e, ep, h⟩ := exists_balanced.{a, a, a} Cp (half_pos pos)
  refine ⟨min 1 (e / 2), by positivity, fun γ ⟨γp, small⟩ L L' L'' _ _ _ V V' V'' S T R θ κ m mp κp κC s t w g g' g'' second rows N a b => ?_⟩
  obtain ⟨one, small⟩ := le_min_iff.1 small
  have l : 2 * γ * (2 * m) ≤ e * (2 * m) := by nlinarith
  have cap {L : ℕ → Type a} [∀ n, Row (L n)] {V : Ladder L} (g : V.Good R θ κ γ m) : Capped θ C (V.lower R) (V.upper R) (e * (2 * m)) :=
    let c := g.capped κp ⟨γp.le, one⟩ κC; ⟨c.low.mono le_rfl l, by linarith [c.mean]⟩
  have k := g.balanced κp ⟨γp.le, one⟩ w second
  have := h (m := 2 * m) (by positivity) ⟨κp, by linarith⟩ s.isSpan t.isSpan ⟨k.le, fun _ a b => (k.low a b).trans l, by linarith [k.first], by linarith [k.second]⟩
  rw [s.lower_eq, t.lower_eq] at this
  linarith [this (s.upper_eq ▸ cap g') (t.upper_eq ▸ cap g'') (fun N a b => by
    have e N : len (spans S R N) = wide N := by simp [w]
    rw [t.upper_eq, e, e]; exact (rows a b).trans (mul_le_mul_of_nonneg_left (by nlinarith) Cp))
    (g.len_le κp ⟨γp.le, one⟩) (t.upper_eq ▸ g''.len_le κp ⟨γp.le, one⟩) a (t.upper_eq ▸ b)]

end Ladder

end FormsAsCovers.Summit.Products
