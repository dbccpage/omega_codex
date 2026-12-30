import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.NaturalTests

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Strong
open Filter Topology Transport
open Grand.Limit (Divisors IsConvex)
open Robustness.ExactTestTheory (IsLinear)

variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {a b c : ℝ}

section
variable {X : Summit.Model P d} {H : (convex P).Convex} {t s : ℕ → Test H} {D : ℕ → Set (P → ℝ)} {p : ℕ → Deg H}

theorem deep_comb (u : Deep X atTop (H := fun _ => H) t D p a) (v : Deep X atTop (H := fun _ => H) s D p b) (nef : ∀ i, IsConvex (p i).1) (a0 : 0 ≤ a) (b0 : 0 ≤ b) {x y : ℝ}
    (le : |x| * a + |y| * b ≤ c) : Deep X atTop (H := fun _ => H) (x • t + y • s) D p c := by
  refine Far.Short.deep_of_weight (.of_forall nef) (le.trans' (by positivity)) fun ω lim ε pos => ?_
  obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt pos (|x| + |y|)
  filter_upwards [Far.Short.le_of_deep u lim δ0, Far.Short.le_of_deep v lim δ0] with i u v Y E m m0 fine mod
  refine (abs_add_le (x * value (t i) E) (y * value (s i) E)).trans ?_
  grw [abs_mul, abs_mul, u fine mod, v fine mod, mod.size, ← le, ← small.le]; exact le_of_eq (by ring)

theorem deep_times (k : Deep X atTop (H := fun _ => H) t D p a) (nef : ∀ i, IsConvex (p i).1) (a0 : 0 ≤ a) {x : ℝ} (le : |x| * a ≤ c) : Deep X atTop (H := fun _ => H) (x • t) D p c := by
  simpa only [zero_smul, add_zero] using deep_comb k k nef a0 a0 (x := x) (y := 0) (c := c) (by simpa using le)

theorem linear_comb (u : IsLinear X atTop p D t a) (v : IsLinear X atTop p D s b) {x y : ℝ} (le : |x| * a + |y| * b ≤ c) : IsLinear X atTop p D (x • t + y • s) c := by
  obtain ⟨⟨A, A0, u⟩, B, B0, v⟩ := And.intro u v
  refine .mono ⟨|x| * A + |y| * B, by positivity, fun θ o => ((u θ o).and (v θ o)).mono fun i k R _ _ _ E has => (abs_add_le (x * t i E.obj.chi) (y * s i E.obj.chi)).trans ?_⟩ le
  grw [abs_mul, abs_mul, k.1 has, k.2 has]; exact le_of_eq (by ring)

end

theorem deep_le {P I : Type} [Divisors P] {d H m b} {X : Summit.Model P d} {l : Filter I} {p : I → Deg (P := P) H} {t 𝒵} (k : Transport.Deep X l t 𝒵 p m) (le : m ≤ b) : Transport.Deep X l t 𝒵 p b := fun _ w ε z =>
  let ⟨J, _, b, θ, x, y, k⟩ := k w ε z
  ⟨J, _, b, θ, x, y, k.mono fun _ k => k.mono fun _ _ => add_le_add (mul_le_mul_of_nonneg_right (add_le_add le le_rfl) (Transport.size_nonneg ..)) le_rfl⟩

def convexMajorant (G : P → ℝ) : P → ℝ := (-G)⁺ + -G

omit [Divisors P] in
theorem roof_add_posPart (G : P → ℝ) : convexMajorant G + G⁺ = (-G)⁺ + (-G)⁺ ∧ convexMajorant G - G⁺ = -G + -G := by
  rw [convexMajorant, eq_add_of_sub_eq (posPart_sub_negPart G), posPart_neg]; constructor <;> abel

theorem isConvex_roof_and_dominates {G : P → ℝ} (c : IsConvex (-G)) : IsConvex (convexMajorant G) ∧ (convex P).Dominates (convexMajorant G) G⁺ :=
  have k : IsConvex (-G)⁺ := Divisors.sup_mem c IsConvex.zero
  ⟨Divisors.add_mem k c, (roof_add_posPart G).1 ▸ Divisors.add_mem k k, (roof_add_posPart G).2 ▸ Divisors.add_mem c c⟩

variable (X : Summit.Model (P × ℝ) d) (τ : ∀ H : (convex (P × ℝ)).Convex, Test H) (Q : ℕ → P → ℝ) (Z : P × ℝ → ℝ) (G : ℕ → P × ℝ → ℝ)

def Bounds : Prop := ∀ b > (0 : ℝ), ∃ a > 0, ∀ᶠ j in atTop, ∀ᶠ H in Fibres.polars (P × ℝ), X.IsBig H.1 → IsNearly X (τ H) ∧ ∀ κ > (0 : ℝ), ∃ l > 0, ∀ ν > (0 : ℝ), ∀ Δ > 0,
  ∀ᶠ i in atTop, ∀ μ > (0 : ℝ), ∀ᶠ x : ℝ in 𝓝[>] 0, ∀ ⦃N : ℕ → ℝ⦄ ⦃q : ℕ → Deg H⦄, (∀ m, 1 ≤ N m * x) → Tendsto N atTop atTop → (∀ m, IsConvex (q m).1) →
    (∀ m, IsConvex fun y => (q m).1 y - (b * Q j y.1 + κ * H.1 y + N m * (Z (y.1, 0) + |y.2| + (ν * Z y + μ * convexMajorant (G i) y)))) →
      letI D m : Set _ := {N m • x • (G i)⁺}; Deep X atTop (H := fun _ => H) (N · • τ H) D q a ∧ IsLinear X atTop q D (N · • τ H) l ∧
        ∀ ⦃W u : Deg H⦄, IsConvex W.1 → 0 ≤ W.1 → IsConvex (u.1 - a • W.1) → Deep X atTop (H := fun _ => H) (N · • τ H) (insert W.1 <| D ·) (q · + u) Δ

variable {X τ Q Z G}

theorem Bounds.comb {σ} (u : Bounds X τ Q Z G) (v : Bounds X σ Q Z G) (x y : ℝ) : Bounds X (fun H => x • τ H + y • σ H) Q Z G := fun b b0 => by
  obtain ⟨⟨a, a0, u⟩, c, c0, v⟩ := And.intro (u b b0) (v b b0)
  refine ⟨|x| * a + |y| * c + (a + c), by positivity, (u.and v).mono fun j k => (k.1.and k.2).mono fun H k big => ⟨(k.1 big).1.comb (k.2 big).1 x y, fun κ κ0 => ?_⟩⟩
  obtain ⟨⟨l, l0, u⟩, m, m0, v⟩ := And.intro ((k.1 big).2 κ κ0) ((k.2 big).2 κ κ0)
  refine ⟨|x| * l + |y| * m + 1, by positivity, fun ν ν0 Δ Δ0 => ?_⟩
  obtain ⟨δ, δ0, tiny⟩ := exists_pos_mul_lt Δ0 (|x| + |y|)
  refine ((u ν ν0 δ δ0).and (v ν ν0 δ δ0)).mono fun i k μ μ0 => ((k.1 μ μ0).and (k.2 μ μ0)).mono fun _ k N q one lim nef above => ?_
  obtain ⟨u, v⟩ := And.intro (k.1 one lim nef above) (k.2 one lim nef above)
  rw [show (fun m => N m • (x • τ H + y • σ H)) = x • (N · • τ H) + y • (N · • σ H) by ext; simp; ring]
  refine ⟨deep_comb u.1 v.1 nef a0.le c0.le (le_add_of_nonneg_right (by positivity)), linear_comb u.2.1 v.2.1 (by simp), fun W e cv pos more => ?_⟩
  have less {t} (l : t ≤ a + c) : IsConvex (e.1 - t • W.1) :=
    (more.add (cv.const_mul (add_nonneg (show 0 ≤ |x| * a + |y| * c by positivity) (sub_nonneg.2 l)))).congr fun _ => by dsimp; ring
  exact deep_comb (u.2.2 cv pos (less (by linarith only [c0]))) (v.2.2 cv pos (less (by linarith only [a0])))
    (fun m => (nef m).add (by simpa using less (add_pos a0 c0).le)) δ0.le δ0.le ((add_mul ..).ge.trans tiny.le)

end FormsAsCovers.Summit.Prime.Strong
