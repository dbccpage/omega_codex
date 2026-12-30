import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.RowLattice

noncomputable section
namespace FormsAsCovers.Summit.Products.Lat
open Grand.Limit Stage

variable {P ι : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {W : Stage F} {𝒟 : Family W} {g : Point} {f : ℚ≥0} {R : ℕ}

structure Deform.Ranges (Δ : Deform F) (𝒟 : Family W) (q : ℕ) (C l κ : ℝ) : Prop where
  pos : 0 < q
  reg : 𝒟.IsReg F.second Δ.C (Δ.D F.r₂)
  bound : |Δ.C 1| ≤ C
  embeds : ∀ a ≤ q, ∃ k : ℕ, k ≤ C ∧ 𝒟.Embeds .one (4 * (d + 1))⁻¹ (a / q) k
  first : 1 + Δ.C₁ * Δ.ε ≤ 3 * (d + 1) * l ∧ l ≤ C
  second : 1 ≤ C * κ ∧ κ ≤ C

namespace Flight

@[simps] def θ {M : ℝ} (h : 1 ≤ M) (l : ℝ) : Weight := ⟨M, 0, M * l, zero_le_one.trans h, le_rfl⟩

def value (Δ : Deform F) (𝒟 : Family W) (w : Weight) (g : Point) (I : W.Part) : ℝ := w.m * Δ.φ 𝒟 g I + w.s * 𝒟.grow .two g I - w.l * exc g I 𝒟.bot

def IsLow (Δ : Deform F) (𝒟 : Family W) (w : Weight) (g : Point) (I J : W.Part) (e : ℝ) : Prop :=
  ∀ ⦃N⦄, 𝒟.Def g N → I ≤ N → value Δ 𝒟 w g (J ⊔ N) - value Δ 𝒟 w g N ≤ e

variable {Δ : Deform F} [Δ.Fits 𝒟] {w : Weight} {I J I' J' : W.Part} {e : ℝ}

theorem low_iff {I J : Δ.At 𝒟 g} : Low w I J e ↔ IsLow Δ 𝒟 w g I.1 J.1 e := ⟨fun h N n l => h (N := ⟨N, n⟩) l, fun h N l => h N.2 l⟩

theorem value_congr (a : 𝒟.Def g I) (b : 𝒟.Def g J) (l : Sits g I J) (m : Sits g J I) : value Δ 𝒟 w g I = value Δ 𝒟 w g J :=
  Slices.val_congr (Δ := Δ) (I := ⟨I, a⟩) (J := ⟨J, b⟩) l m w

theorem IsLow.congr (h : IsLow Δ 𝒟 w g I J e) (a : 𝒟.Def g I) (b : 𝒟.Def g J) (c : 𝒟.Def g J') (i : Sits g I I') (j : Sits g J (J' ⊔ I')) (k : Sits g J' (J ⊔ I')) :
    IsLow Δ 𝒟 w g I' J' e := fun N n l => by
  have s := (Sits.of_le le_rfl).sup_le (i.mono le_rfl l)
  rw [← value_congr (n.sup a) n s (.of_le le_sup_left), ← value_congr (b.sup (n.sup a)) (c.sup n) ((j.mono le_rfl (sup_le_sup_left l _)).sup_le (s.mono le_rfl le_sup_right))
    (((k.mono le_rfl (sup_le_sup_left l _)).sup_le (.of_le le_sup_right)).mono le_rfl (sup_le_sup_left le_sup_left _))]
  exact h (n.sup a) le_sup_right

end Flight

structure Family.Still (𝒟 : Family W) (g : Point) (q : ℕ) (A B T : W.Part) (v : ℚ≥0) (τ : ℝ) : Prop where
  isDef : 𝒟.Def g T
  sits : Sits g B T
  top : ∀ i ∈ [Dir.one, .two], ∀ o, o .slow = 0 → 𝒟.Lasts i (3 * (d + 1))⁻¹ (g + o) (𝒟.span o T) ⊤ 0
  steady : ∀ I ∈ [𝒟.bot, A, B, T], ∀ a ≤ q, ∀ b ≤ 2 * q, letI o := grid q a b 0; 𝒟.Steady (g + o) (𝒟.span o I) (𝒟.span o T) v τ

structure Stairs.Climbs (S : Stairs 𝒟 (g + Dir.fast.by (R * f)) f R) (q : ℕ) (A B : W.Part) (ρ τ : ℝ) : Prop where
  base : gap (g + Dir.fast.by (R * f)) S.A (𝒟.span (Dir.fast.by (R * f)) A) = 0
  inside : ∀ n ≤ R + 2, ∀ a ≤ q, ∀ b ≤ 2 * q, letI t := Dir.fast.by (n * f) + grid q a b 0
    exc (g + Dir.fast.by (R * f) + t) (𝒟.span t S.Z) (𝒟.span (Dir.fast.by (R * f) + t) B) ≤ τ
  first : ∀ a ≤ q, ∀ b ≤ q, letI h t := exc (g + Dir.fast.by (R * f) + t) (𝒟.span t S.Z) (𝒟.span t S.A); h (Dir.fast.by f + grid q a b 0) ≤ h (grid q a b 0) + ρ

end FormsAsCovers.Summit.Products.Lat
