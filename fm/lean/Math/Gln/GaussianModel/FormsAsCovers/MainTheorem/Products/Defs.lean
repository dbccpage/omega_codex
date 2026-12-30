import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.TestFunctionals.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.FormulaCopies
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Semistability.ConvexMinimiser
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FibreFiltration.FibreFormulas

noncomputable section

namespace FormsAsCovers.Summit.Products.Lat

open Grand.Limit Filter Topology Finset Stage
open Order.Ideal (principal)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {W : Stage F}

variable (ι) in
structure Leg where
  f : ℚ≥0
  pos : 0 < f
  skip : ι → ℕ

namespace Leg

variable (L : Leg ι) (W)

def up (k : ℕ) : Point := Dir.fast.by (k * L.f)

def x (n : ι) : Subring.center ((W.Y n).all.Alg H) := (W.Y n).all.cen (F.deg (Dir.fast.by L.f) n) ((W.vertex F.fastAxis L.f 0).1 n)

def y (n : ι) : Subring.center ((W.Y n).all.Alg H) :=
  Steps.point (L.x W n) ((W.Y n).all.cen (F.deg (Dir.fast.by L.f) n) ((W.vertex F.fastAxis L.f 1).1 n)) (L.skip n)

variable {W}

def fibre (A : W.Sub) (s : Finset ℕ) : W.Sub := fun n => Steps.fibre (F.deg (Dir.fast.by L.f) n) (L.x W n) (L.y W n) (A n) s

abbrev small (Ker : W.Sub) (j : ℕ) : W.Sub := L.fibre Ker {j}

def big (K k : ℕ) (N : ℕ → W.Sub) : W.Sub := fun n => Steps.big (F.deg (Dir.fast.by L.f) n) (L.x W n) (L.y W n) K k (N · n)

structure Extends (Ker rel : W.Sub) (top : Point) : Prop where
  low {n : ι} {a : Deg H} : IsConvex a.1 → IsConvex (F.deg top n - a).1 → (Ker n).1 a ≤ (rel n).1 a
  high {n : ι} {a : Deg H} (k : ℕ) : IsConvex (a - F.deg (top + Dir.fast.by L.f) n).1 → (rel n).1 (a + k • F.deg (Dir.fast.by L.f) n) ≤
    ⨆ i ≤ k, ((Ker n).1 a).map ((W.M n).act _ _ ↑(L.x W n ^ (k - i) * L.y W n ^ i)).hom

end Leg

def grid (q a b s : ℕ) : Point := Dir.one.by (a / q) + Dir.two.by (b / (2 * q)) + Dir.slow.by (s / q)

theorem Frame.span_grid (F : Frame ι X H) {q a s : ℕ} (p : 0 < q) : F.span (grid q a 1 s) = F.r₁ + F.r₂ + 5 := by simp [Frame.span, Frame.others, grid, p.ne']

theorem Frame.span_flat (F : Frame ι X H) {q a s : ℕ} : F.span (grid q a 0 s) = F.r₁ + 5 := by simp [Frame.span, Frame.others, grid]

variable (W) in
structure Presented where
  {k : ℕ}
  e : Option (Fin k) → Point
  u (i : Option (Fin k)) : W.Endo (e i)
  slow (i : Option (Fin k)) : e i .slow = 0

namespace Presented

variable (p : Presented W)

def base : W.Sub := univ.sup fun i => (p.u (some i)).push ⊤

def ker : W.Sub := (p.u none).pull p.base

def Has (g : Point) : Prop := (∀ i, 0 < g i) ∧ ∀ j i, p.e j i < g i + p.e none i

def copy {W' : Stage F} (c : Copy W W') : Presented W' := ⟨p.e, fun i => c.endo (p.u i), p.slow⟩

end Presented

structure Query (𝒟 : Family W) (p : Presented W) (L : Leg ι) (q c : ℕ) where
  (a b : ι → Fin (c + 1) → Deg H)
  k : ℕ
  u (n : ι) (j i : Fin (c + 1)) : Shifted (W.M n) (b n j + k • F.deg (Dir.fast.by L.f) n - a n i)
  small (l : ℕ) (n : ι) (j i : Fin (c + 1)) : Shifted (W.M n) (b n j - a n i)
  (left right : Fin (c + 1) → Fin (q + 1))
  endo (j i : Fin (c + 1)) : (∀ n, (u n j i).app = 0) ∨
    ∃ (e : Point) (v : W.Endo e), ∀ n, v.shift n = b n j + k • F.deg (Dir.fast.by L.f) n - a n i ∧ (v.u n).app = (u n j i).app
  isSystem (l : ℕ) : 𝒟.IsSystem (fun n => ⟨a n, b n, small l n⟩) (fun i => grid q (left i) 0 0) (fun j => grid q (right j) 0 0 + Dir.fast.by L.f) 0
  above (n : ι) (i : Fin (c + 1)) : IsConvex (a n i - F.deg (grid q (left i) 0 0) n).1 ∧ IsConvex (b n i - F.deg (grid q (right i) 0 0 + Dir.fast.by L.f) n).1
  commutes (l : ℕ) (n : ι) (j i : Fin (c + 1)) (t : Option (Fin p.k)) : (small l n j i).Commutes ((p.u t).u n)
  same (l : ℕ) (n : ι) (j i : Fin (c + 1)) {g : Deg H} (v : (W.M n).obj (g + a n i)) : IsConvex (g + a n i).1 →
    (u n j i).app _ (g + (b n j + k • F.deg (Dir.fast.by L.f) n)) v - (W.M n).act (g + b n j) _ ↑(L.x W n ^ k) ((small l n j i).app _ _ v) ∈ (L.fibre ⊥ {l} n).1 _

def Query.solve {𝒟 : Family W} {p L q c} (s : Query 𝒟 p L q c) (B : W.Sub) : W.Sub := fun n => System.solve ⟨s.a n, _, s.u n⟩ ⊤ (fun _ => B n) 0

abbrev Query.part {𝒟 : Family W} {p L q c} (s : Query 𝒟 p L q c) (N : W.Sub) (l : ℕ) : W.Sub := Sub.solve (fun n => ⟨s.a n, s.b n, s.small l n⟩) ⊤ (fun _ => N) 0

def Query.total {𝒟 : Family W} {p L q c} (s : Query 𝒟 p L q c) (K k : ℕ) : W.Sub := L.big K k fun l => s.part (L.small p.ker l) l ⊔ L.small p.ker l

structure Margins where
  q : ℕ
  (C ε δ ζ : ℝ)
  (c q' : ℕ)
  (η l : ℝ)

variable [NeZero d]

namespace Margins

variable (M : Margins)

def growth (g : Point) (B N : W.Sub) : ℝ := exc (g + Dir.one.by 1) (principal N) (principal B) - M.l * exc g (principal N) (principal B)

def label (τ : ι → Transport.Test H) (g : Point) (B N : W.Sub) : ℝ := test τ (grid M.q 1 0 1) g N - test τ (grid M.q 1 0 1) g B

structure IsShallow (𝓨 : Set W.Sub) (g : Point) (B N : W.Sub) (m : ℝ) : Prop where
  le : B ≤ N
  near : ∃ Y ∈ 𝓨, gap g (principal N) (principal Y) ≤ M.ζ * m
  jump : ∀ a ≤ M.q, ∀ s ≤ M.q, jump (g + grid M.q a 0 s) N ≤ M.ζ * m
  linear : ∀ a ≤ M.q, ∀ s < M.q, exc (g + grid M.q a 0 s) (principal N) (principal (univ.sup fun j => (W.vertex F.slowAxis (s / M.q) j).endo.push N)) ≤ M.ζ * m

structure IsStable (τ : ι → Transport.Test H) (𝓨 : Set W.Sub) (g : Point) (B : W.Sub) (m : ℝ) : Prop where
  mean : |M.growth g B ⊤ + M.ε * M.label τ g B ⊤| ≤ M.δ * m
  growth ⦃N : W.Sub⦄ : M.IsShallow 𝓨 g B N m → -(M.C * M.ε * m) ≤ M.growth g B N
  fault ⦃N : W.Sub⦄ : M.IsShallow 𝓨 g B N m → quotientIrregularity (grid M.q 1 0 1) g N ≤ M.C * (M.growth g B N + M.C * M.ε * m) ∧ ∀ a, ∀ t > 0, a + (F.r₁ + 1) * t ≤ M.q →
    fault (W.vertex F.first (t / M.q)) (g + grid M.q a 0 0) N ⊤ ≤ M.C * (M.growth g B N + M.C * M.ε * m)
  le ⦃N : W.Sub⦄ : M.IsShallow 𝓨 g B N m → -(M.δ * m) ≤ M.growth g B N + M.ε * M.label τ g B N

def product (t τ : ι → Transport.Test H) (g : Point) (N : W.Sub) : ℝ := letI T τ := test τ (grid M.q 1 1 1) g N
  T (fun n => t n ∘ₗ Rough.shift (F.one.deg n)) - M.l * T t + M.ε / g .slow * T τ

end Margins

def Stage.natural (E : Stage F) (m m' : Mult ι) : Family ((E.pow m').pow m) := ⟨⊥, 0, fun e u => ∃ v : E.Endo e, (v.pow _).pow _ = u, ⊥⟩

end FormsAsCovers.Summit.Products.Lat
