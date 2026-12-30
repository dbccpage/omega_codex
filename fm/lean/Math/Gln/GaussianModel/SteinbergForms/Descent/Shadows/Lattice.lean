import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Sublattice
import Mathlib.Tactic

namespace SteinbergForms.Descent.Shadow
variable {α β : Type*} [Lattice α] [BoundedOrder α] [Lattice β] [BoundedOrder β]

theorem small_steps {γ : Type*} {p : ℝ → γ → Prop} {F : ℝ → γ → ℝ} (g : γ → ℝ) {lo hi M δ : ℝ} (l : lo ≤ hi) (d : 0 < δ)
    (b : ∀ x, 0 ≤ g x ∧ g x ≤ M) (step : ∀ a c x, lo ≤ a → a ≤ c → c ≤ hi → p a x → ∃ y, p c y ∧ F a x - (c - a) * (g y - g x) ≤ F c y)
    {x} (h : p lo x) : ∃ y, p hi y ∧ F lo x - δ ≤ F hi y := by
  obtain ⟨N, big⟩ := exists_nat_ge ((hi - lo) * M / δ)
  obtain ⟨η, e⟩ : ∃ η, (N + 1) * η = hi - lo := ⟨_, mul_div_cancel₀ _ (by positivity)⟩
  have N0 := N.cast_nonneg (α := ℝ)
  have z : 0 ≤ η := by nlinarith
  have all (n : ℕ) (m : (n : ℝ) ≤ N + 1) : ∃ y, p (lo + n * η) y ∧ F lo x - η * g y ≤ F (lo + n * η) y := by
    induction n with
    | zero => exact ⟨x, by simpa using ⟨h, mul_nonneg z (b x).1⟩⟩
    | succ n ih =>
      push_cast at m ⊢
      obtain ⟨y, q, u⟩ := ih (by linarith)
      obtain ⟨y', q, v⟩ := step _ (lo + (n + 1) * η) y (le_add_of_nonneg_right (by positivity)) (by linarith) (by nlinarith) q
      exact ⟨y', q, by linarith⟩
  obtain ⟨y, q, u⟩ := all (N + 1) (by simp)
  rw [Nat.cast_succ, e, add_sub_cancel] at q u
  rw [div_le_iff₀ d, ← e] at big
  have : η * M ≤ δ := le_of_mul_le_mul_left (a := (N : ℝ) + 1) (by linarith) (by positivity)
  exact ⟨y, q, by linarith [mul_le_mul_of_nonneg_left (b y).2 z]⟩

structure IsRank (r : α → ℝ) : Prop where
  bot : r ⊥ = 0
  mono {a b} : a ≤ b → r a ≤ r b
  modular (a b) : r (a ⊔ b) + r (a ⊓ b) = r a + r b

structure IsLinear (r : α → ℝ) (r' : β → ℝ) (f : α → β) (g : β → α) : Prop where
  gc : GaloisConnection f g
  exact (a b) : r' (f a ⊔ b) + r (a ⊓ g b) = r a + r' b

variable {r s : α → ℝ} {r' s' : β → ℝ} {f : α → β} {g : β → α} {L : Sublattice α} {L' : Sublattice β} {U C D X Y : α} {U' C' : β} {t u κ : ℝ}

namespace IsRank
variable (h : IsRank r)
include h

theorem nonneg (a) : 0 ≤ r a := h.bot ▸ h.mono bot_le

theorem bounds (a) : 0 ≤ r a ∧ r a ≤ r ⊤ := ⟨h.nonneg a, h.mono le_top⟩

theorem isLinear : IsLinear r r id id := ⟨.id, h.modular⟩

theorem inf_le {a b} (l : a ≤ b) (u) : r (u ⊓ a) ≤ r (u ⊓ b) ∧ r (u ⊓ b) - r (u ⊓ a) ≤ r b - r a := by
  have := h.modular (u ⊓ b) a
  rw [inf_assoc, inf_eq_right.2 l] at this
  exact ⟨h.mono (inf_le_inf_left u l), by linarith [h.mono (sup_le (inf_le_right (a := u)) l)]⟩

end IsRank

variable (r s) in
def score (U : α) (t : ℝ) (C : α) : ℝ := r (U ⊓ C) - t * r C - 2 * (s C - r C)

variable (r s L U t C) in
def IsShadow : Prop := C ∈ L ∧ ∀ X ∈ L, score r s U t X ≤ score r s U t C

variable (r s L) in
def Cuts (δ : ℝ) : Prop := ∀ C ∈ L, ∀ D ∈ L, C ≤ D → ∀ κ ≥ (0 : ℝ), ∃ X ∈ L, r C ≤ r (X ⊓ C) + δ ∧ s (X ⊔ D) ≤ s D + δ ∧
  ∀ U, C ≤ U → U ≤ D → s X - κ * r X ≤ s U - κ * r U + δ

theorem IsShadow.map (hr : IsRank r) (hr' : IsRank r') (l : IsLinear r r' f g) (l' : IsLinear s s' f g) (mf : ∀ a ∈ L, f a ∈ L')
    (mg : ∀ b ∈ L', g b ∈ L) (m : f U ≤ U') (le : t ≤ u) (c : IsShadow r s L U C u) (c' : IsShadow r' s' L' U' C' t) :
    IsShadow r' s' L' U' (f C ⊔ C') t := by
  refine ⟨L'.sup_mem (mf _ c.1) c'.1, fun X x => (c'.2 X x).trans ?_⟩
  have a := c.2 _ (L.inf_mem c.1 (mg _ c'.1))
  have b : r' (f (U ⊓ C) ⊔ U' ⊓ C') ≤ r' (U' ⊓ (f C ⊔ C')) := hr'.mono <|
    sup_le (le_inf ((l.gc.monotone_l inf_le_left).trans m) (le_sup_of_le_left (l.gc.monotone_l inf_le_right))) (inf_le_inf_left _ le_sup_right)
  have d : r (U ⊓ C ⊓ g (U' ⊓ C')) ≤ r (U ⊓ (C ⊓ g C')) := hr.mono (inf_assoc U C _ ▸ inf_le_inf_left _ (l.gc.monotone_u inf_le_right))
  unfold score at a ⊢
  linear_combination a + b + d - l.exact (U ⊓ C) (U' ⊓ C') + (t - 2) * l.exact C C' + 2 * l'.exact C C' +
    mul_le_mul_of_nonneg_left (hr.mono (inf_le_left (a := C) (b := g C'))) (sub_nonneg.2 le)

variable (r s L) in
structure Exact : Prop where
  left : IsRank r
  right : IsRank s
  bot : ⊥ ∈ L
  top : ⊤ ∈ L
  cuts : Cuts r s L 0
  max (U : α) (t : ℝ) : ∃ C, IsShadow r s L U C t

variable (r s L C D X κ) in
def IsLeast : Prop := X ∈ L ∧ C ≤ X ∧ X ≤ D ∧ ∀ U, C ≤ U → U ≤ D → s X - κ * r X ≤ s U - κ * r U

namespace Exact
variable (h : Exact r s L)
include h

theorem exists_sup (c : IsShadow r s L U C u) (l : t ≤ u) : ∃ D, C ≤ D ∧ IsShadow r s L U D t :=
  let ⟨_, d⟩ := h.max U t
  ⟨_, le_sup_left, c.map h.left h.left h.left.isLinear h.right.isLinear (fun _ => id) (fun _ => id) le_rfl l d⟩

theorem ends (c : IsShadow r s L U C t) (l : t ≤ 1) :
    (∀ X ∈ L, r C ≤ r (X ⊓ C) → s C ≤ s (X ⊓ C)) ∧ ∀ X ∈ L, s (X ⊔ C) ≤ s C → r (X ⊔ C) ≤ r C := by
  refine ⟨fun X x a => ?_, fun X x a => ?_⟩
  · have b := c.2 _ (L.inf_mem x c.1)
    rw [score, score, ← a.antisymm (h.left.mono inf_le_right)] at b
    linarith [(h.left.inf_le (inf_le_right (a := X) (b := C)) U).2]
  · have b := c.2 _ (L.sup_mem x c.1)
    unfold score at b
    nlinarith [(h.left.inf_le (le_sup_right (a := X) (b := C)) U).1]

theorem exists_least (c : C ∈ L) (d : D ∈ L) (l : C ≤ D) (gen : ∀ X ∈ L, r C ≤ r (X ⊓ C) → s C ≤ s (X ⊓ C))
    (sat : ∀ X ∈ L, s (X ⊔ D) ≤ s D → r (X ⊔ D) ≤ r D) (k : 0 ≤ κ) : ∃ X, IsLeast r s L C D X κ := by
  obtain ⟨X, x, a, b, m⟩ := h.cuts C c D d l κ k
  simp only [add_zero] at a b m
  refine ⟨X ⊓ D ⊔ C, L.sup_mem (L.inf_mem x d) c, le_sup_right, sup_le inf_le_right l, fun U p q => le_trans ?_ (m U p q)⟩
  have e := h.right.modular (X ⊓ D) C
  rw [inf_assoc, inf_eq_right.2 l] at e
  have : r X ≤ r (X ⊓ D ⊔ C) := by linarith [sat X x b, h.left.modular X D, h.left.mono (le_sup_left (a := X ⊓ D) (b := C))]
  linarith [gen X x a, h.right.mono (inf_le_left (a := X) (b := D)), mul_le_mul_of_nonneg_left this k]

theorem step {κ' : ℝ} (x : IsLeast r s L C D X κ) (y : IsLeast r s L C D Y κ') (l : κ ≤ κ') (t0 : 0 ≤ t) (t1 : t ≤ 1) (U) :
    ∃ Y, IsLeast r s L C D Y κ' ∧ κ * (r (U ⊓ Y) - t * r Y - (r (U ⊓ X) - t * r X)) - (κ' - κ) * (r Y - r X) ≤
      s (U ⊓ Y) - t * s Y - (s (U ⊓ X) - t * s X) := by
  obtain ⟨x, cx, xd, p⟩ := x
  obtain ⟨y, cy, yd, q⟩ := y
  have m : IsLeast r s L C D (X ⊔ Y) κ' := ⟨L.sup_mem x y, le_sup_of_le_left cx, sup_le xd yd, fun U a b => by
    linear_combination q U a b + p (X ⊓ Y) (le_inf cx cy) (inf_le_of_left_le xd) + h.right.modular X Y - κ' * h.left.modular X Y +
      mul_le_mul_of_nonneg_left (h.left.mono (inf_le_left (a := X) (b := Y))) (sub_nonneg.2 l)⟩
  have le : X ≤ X ⊔ Y := le_sup_left
  generalize X ⊔ Y = Y at m le
  refine ⟨Y, m, ?_⟩
  have a := h.left.modular (U ⊓ Y) X
  have b := h.right.modular (U ⊓ Y) X
  rw [inf_assoc, inf_eq_right.2 le] at a b
  linear_combination p (U ⊓ Y ⊔ X) (le_sup_of_le_right cx) (sup_le (inf_le_of_right_le m.2.2.1) xd) + b - κ * a + t * m.2.2.2 X cx xd +
    mul_le_mul_of_nonneg_left t1 (mul_nonneg (sub_nonneg.2 l) (sub_nonneg.2 (h.left.mono le)))

theorem piece (c : IsShadow r s L U C u) (d : IsShadow r s L U D t) (l : C ≤ D) (t0 : 0 ≤ t) (le : t ≤ u) (u1 : u ≤ 1) :
    t * (s D - r D - (s C - r C)) - (u - t) * (r D - r C) ≤ s (U ⊓ D) - r (U ⊓ D) - (s (U ⊓ C) - r (U ⊓ C)) := by
  have t1 := le.trans u1
  have ex {κ} := h.exists_least (κ := κ) c.1 d.1 l (h.ends c u1).1 (h.ends d t1).2
  refine le_of_forall_pos_le_add fun δ p => ?_
  let m X := r (U ⊓ X) - t * r X
  obtain ⟨X, x, a⟩ := small_steps (p := fun κ X => IsLeast r s L C D X κ) (x := C)
    (F := fun κ X => s (U ⊓ X) - t * s X - κ * (m X - m C - (u - t) * (r D - r C))) r zero_le_one (half_pos p) h.left.bounds
    (fun a b X a0 ab b1 x => by
      obtain ⟨Y, y⟩ := ex (a0.trans ab)
      obtain ⟨Y, y, k⟩ := h.step x y ab t0 t1 U
      have e := c.2 Y y.1
      have : m Y ≤ m C + (u - t) * (r D - r C) := by
        unfold score at e
        linear_combination e + 2 * y.2.2.2 C le_rfl l + 2 * mul_le_mul_of_nonneg_left (h.left.mono y.2.1) (sub_nonneg.2 b1) +
          mul_le_mul_of_nonneg_left (h.left.mono y.2.2.1) (sub_nonneg.2 le)
      exact ⟨Y, y, by linear_combination k + mul_le_mul_of_nonneg_left this (sub_nonneg.2 ab)⟩)
    ⟨c.1, le_rfl, l, fun U a _ => by simpa using h.right.mono a⟩
  obtain ⟨Y, y, b⟩ := small_steps (p := fun κ X => IsLeast r s L C D X κ)
    (F := fun κ X => s (U ⊓ X) - t * s X - κ * (m X - m D)) r one_le_two (half_pos p) h.left.bounds
    (fun a b X a1 ab _ x => by
      obtain ⟨Y, y⟩ := ex (κ := b) (by linarith)
      obtain ⟨Y, y, k⟩ := h.step x y ab t0 t1 U
      have e := d.2 Y y.1
      have : m Y ≤ m D := by
        unfold score at e
        linear_combination e + 2 * y.2.2.2 D l le_rfl + 2 * mul_le_mul_of_nonneg_left (h.left.mono y.2.2.1) (sub_nonneg.2 (a1.trans ab))
      exact ⟨Y, y, by linear_combination k + mul_le_mul_of_nonneg_left this (sub_nonneg.2 ab)⟩) x
  have e := d.2 Y y.1
  have k := y.2.2.2 D l le_rfl
  obtain ⟨i, i'⟩ := h.left.inf_le y.2.2.1 U
  obtain ⟨j, j'⟩ := h.right.inf_le y.2.2.1 U
  unfold score at e
  have e₁ : r Y = r D := (h.left.mono y.2.2.1).antisymm (by nlinarith)
  have e₂ : s Y = s D := by rw [e₁] at e; linarith
  simp only [m, e₁, e₂] at a b
  linarith

theorem first (c : IsShadow r s L U C 1) : s C - r C ≤ s (U ⊓ C) - r (U ⊓ C) := by
  obtain ⟨X, x, -, l, m⟩ := h.exists_least h.bot c.1 bot_le (by simp) (h.ends c le_rfl).2 zero_le_one
  have := c.2 X x
  unfold score at this
  linarith [m (U ⊓ C) bot_le inf_le_right, (h.left.inf_le l U).2]

theorem last (c : IsShadow r s L U C 0) : s (U ⊓ C) - r (U ⊓ C) ≤ s U - r U := by
  obtain ⟨X, x, l, -, m⟩ := h.exists_least c.1 h.top le_top (h.ends c zero_le_one).1 (by simp) zero_le_one
  have := c.2 X x
  unfold score at this
  linarith [m (U ⊔ C) le_sup_right le_top, (h.left.inf_le l U).1, h.left.modular U C, h.right.modular U C]

theorem value_le (h' : Exact r' s' L') (l : IsLinear r r' f g) (l' : IsLinear s s' f g) (mf : ∀ a ∈ L, f a ∈ L')
    (mg : ∀ b ∈ L', g b ∈ L) (m : f U ≤ U') {μ v η S : ℝ} (μ0 : 0 ≤ μ) (v0 : 0 ≤ v) (lo : ∀ a, r a ≤ s a + η)
    (lo' : ∀ a, r' a ≤ s' a + η) (hi : s ⊤ ≤ r ⊤ + η) {good : α → Prop}
    (ex : ∀ t, ∃ B, good B ∧ IsShadow r s L U B t) (bound : ∀ B C, good B → f B ≤ C → μ * r B - r' C - v * (s' C - r' C) ≤ S) :
    μ * r U - r' U' - v * (s' U' - r' U') ≤ S + (4 * μ + 2) * η := by
  refine le_of_forall_pos_le_add fun δ d => ?_
  have next {B C t} (b : IsShadow r s L U B t) := b.map (C' := C) h.left h'.left l l' mf mg m le_rfl
  obtain ⟨B, gB, b⟩ := ex 1
  obtain ⟨C, le, c⟩ : ∃ C, f B ≤ C ∧ IsShadow r' s' L' U' C 1 := let ⟨_, c⟩ := h'.max U' 1; ⟨_, le_sup_left, next b c⟩
  obtain ⟨⟨B', C'⟩, ⟨b', c', -⟩, k⟩ := small_steps (γ := α × β) (x := (B, C)) (M := μ * r ⊤ + v * r' ⊤)
    (p := fun a x => IsShadow r s L U x.1 (1 - a) ∧ IsShadow r' s' L' U' x.2 (1 - a) ∧ good x.1 ∧ f x.1 ≤ x.2)
    (F := fun a x => a * S - μ * score r s U (1 - a) x.1 + score r' s' U' (1 - a) x.2 +
      v * (s' (U' ⊓ x.2) - r' (U' ⊓ x.2) - (1 - a) * (s' x.2 - r' x.2))) (fun x => μ * r x.1 + v * r' x.2) zero_le_one d
    (fun x => by
      obtain ⟨_, _⟩ := h.left.bounds x.1; obtain ⟨_, _⟩ := h'.left.bounds x.2
      exact ⟨by positivity, by gcongr⟩)
    (fun a e ⟨B, C⟩ a0 ae e1 ⟨b, c, gB, le⟩ => by
      obtain ⟨B', gB', b'⟩ := ex (1 - e)
      obtain ⟨C', le', cc, c'⟩ : ∃ C', f B' ≤ C' ∧ C ≤ C' ∧ IsShadow r' s' L' U' C' (1 - e) :=
        let ⟨_, k, c⟩ := h'.exists_sup (t := 1 - e) c (by linarith); ⟨_, le_sup_left, le_sup_of_le_right k, next b' c⟩
      refine ⟨(B', C'), ⟨b', c', gB', le'⟩, ?_⟩
      have x := b.2 B' b'.1
      have y := c'.2 C c.1
      simp only [score] at x y ⊢
      linear_combination μ * x + y + v * h'.piece c c' cc (by linarith) (by linarith) (by linarith) +
        mul_le_mul_of_nonneg_left (bound B C gB le) (sub_nonneg.2 ae)) (by simpa using ⟨b, c, gB, le⟩)
  rw [sub_self] at b' c'
  have x := b'.2 ⊤ h.top
  have y := c.2 ⊥ h'.bot
  simp only [score, inf_top_eq, inf_bot_eq, h'.left.bot, h'.right.bot] at x y k
  linear_combination k + μ * (x + 2 * hi + 2 * lo B + h.left.mono (inf_le_right (a := U) (b := B))) + y + 2 * lo' C' +
    h'.left.mono (inf_le_left (a := U') (b := C')) + v * (h'.first c + h'.last c')

end Exact
end SteinbergForms.Descent.Shadow
