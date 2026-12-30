import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.SecondLift.Defs

noncomputable section

namespace FormsAsCovers.Summit.Products.First

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Finset Order.Ideal Products.Lat Products.Lat.Stage
open Transport (mapRank)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {E : Stage F}

def ray : Point := Dir.two.by 1 + Dir.round.by 1 + Dir.rest.by 1

def apex (a t : ℚ≥0) : Point := Dir.one.by a + Dir.fast.by 1 + Dir.slow.by t

def IsCone (E : Stage F) (e : ℕ) (C : ℚ≥0 → ℝ) (δ : ℝ) : Prop := ∀ a b : ℚ≥0, Sub.size (⊤ : E.Sub) (apex a 1 + b • ray) ≤ C a * (b ^ e + δ)

def IsProj (π : ∀ n, Shifted (E.M n) 0) : Prop := ∀ n (a : Deg H), IsConvex a.1 → ∀ v, (π n).app a a ((π n).app a a v) = (π n).app a a v

def summand (π : ∀ n, Shifted (E.M n) 0) : E.Sub := fun n => (π n).map ⊤

theorem summand_apply (π : ∀ n, Shifted (E.M n) 0) (n a) : (summand π n).1 a = ((π n).app a a).range := (Shifted.map_apply _ (add_zero a) _).trans (Submodule.map_top _)

variable [NeZero d]

structure Lift (s : Point) (m C : ℕ) (ν : Bool → ι → PolyFun (Deg H) →ₗ[ℝ] ℝ) (E E' : Stage F) where
  copy : Lat.Copy E E'
  twin (n : ι) : Shifted (E'.M n) 0
  isProj : IsProj twin
  up (n : ι) : Shifted (E'.M n) (F.deg (m • s) n)
  bij {n : ι} {a b : Deg H} : IsConvex a.1 → a + F.deg (m • s) n = b → Set.BijOn ((up n).app a b) ((summand twin n).1 a) (copy.lim n b b .id).range
  hom (σ : Bool) {n : ι} {t : Deg H} : Shifted (E.M n) t → Shifted (E'.M n) t
  hom_comp {σ : Bool} {n : ι} {α : Type} [Fintype α] {t a c : Deg H} {t₁ t₂ b : α → Deg H} (u : ∀ i, Shifted (E.M n) (t₁ i)) (v : ∀ i, Shifted (E.M n) (t₂ i))
    (w : Shifted (E.M n) t) : IsConvex a.1 → IsConvex c.1 → a + t = c → (∀ i, IsConvex (b i).1 ∧ a + t₁ i = b i ∧ b i + t₂ i = c) →
    (∀ D : Deg H, IsConvex D.1 → ∑ i, (v i).app (b i + D) (c + D) ∘ₗ (u i).app (a + D) (b i + D) = w.app (a + D) (c + D)) →
      ∑ i, (hom σ (v i)).app (b i) c ∘ₗ (hom σ (u i)).app a (b i) = (hom σ w).app a c
  cover (σ : Bool) (k : Fin m) (n : ι) : Shifted (E'.M n) (F.deg (k.1 • s) n)
  onto {σ : Bool} {n : ι} {a : Deg H} : IsConvex (a - F.deg (m • s) n).1 →
    ⨆ k, ((cover σ k n).map (summand twin n)).1 a = ((hom σ (.central (E.M n) 0 1)).app a a).range
  natural {σ : Bool} {k : Fin m} {n : ι} {t a b : Deg H} (u : Shifted (E.M n) t) : IsConvex a.1 → IsConvex b.1 → a + t = b →
    ∀ v ∈ (summand twin n).1 a, ∀ w ∈ (summand twin n).1 b, (up n).app b (b + F.deg (m • s) n) w = (copy.hom u).app _ _ ((up n).app a (a + F.deg (m • s) n) v) →
      (cover σ k n).app b (b + F.deg (k.1 • s) n) w = (hom σ u).app _ _ ((cover σ k n).app a (a + F.deg (k.1 • s) n) v)
  ρ (σ : Bool) (n : ι) : Hall.Angles.RankFn ((E.Y n).Cx H)
  isHeart (σ : Bool) (n : ι) : Near.Second.IsHeart C (F.deg s n) (ν σ n) (ρ σ n)
  unit : E'.unit = E.unit
  rank {σ : Bool} {n : ι} {α β : Type} [Fintype α] [Fintype β] {a : α → Deg H} {b : β → Deg H} (u : ∀ j i, Shifted (E.M n) (b j - a i)) (p q) :
    (∀ i, IsConvex (a i).1) → (∀ j, IsConvex (b j).1) → (mapRank fun j i => ModuleCat.ofHom ((hom σ (u j i)).app (a i) (b j))) =
      (ρ σ n).r (A := ⟨_, p⟩) (B := ⟨_, q⟩) (ObjectProperty.homMk ((((E.Y n).all.axes H).of _).map (Near.Second.matrix u)))

variable (F) in
structure HasLifts (θ : ℚ≥0) (m C : ℕ) (c : Fin m → ℝ) (ν : Bool → ι → PolyFun (Deg H) →ₗ[ℝ] ℝ) : Prop where
  pos : 0 < θ
  sum (n : ι) {Y : X.Over} (E : Y.Cx H) : ∑ σ, ν σ n (GradedComplexes.hilbert E) = ∑ k, c k * GradedComplexes.hilbert E ((k.1 + 1) • F.deg (θ • ray) n)
  out (E : Stage F) : ∃ E', Nonempty (Lift (θ • ray) m C ν E E')
  exists_isHeart (σ : Bool) (n : ι) (Y : X.Over) : ∃ ρ : Hall.Angles.RankFn (Y.Cx H), Near.Second.IsHeart C (F.deg (θ • ray) n) (ν σ n) ρ

end FormsAsCovers.Summit.Products.First
