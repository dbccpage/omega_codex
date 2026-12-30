import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FirstSlices.Statement
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Spans.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.Product.Defs

noncomputable section
namespace FormsAsCovers.Summit.Products.Second
open Grand Grand.Limit RamanujanBound Filter Topology Finset Products.Lat Products.Lat.Stage First

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} (K : Rounding F.first) (K' : Rounding F.second)

def round {E : Stage F} (J : (K.on E).Part) : (K.on (K'.on E)).Part := Part.inner K'.toMult J ⊔ (K.both K' E).bot

def HasAtoms : Prop := ∀ ⦃E : Stage F⦄ ⦃κ : Type⦄ [Fintype κ] ⦃g⦄ ⦃J : κ → (K.on E).Part⦄, (∀ k, (K.family E).Def g (J k)) → letI t := Dir.two.by K'.ℓ
  ∃ (E' : Stage F) (c : Lat.Copy E E'), ∀ k, ∃ I, (K.both K' E').Def (g + t) I ∧ gap (g + t) I (round K K' ((K.family E').span t ((c.family K).map g (J k)))) = 0

variable [NeZero d]

structure IsEnd {W : Stage F} (Δ : Deform F) (𝒟 : Family W) (g : Point) (q : ℕ) (Λ l : ℝ) (T I : W.Part) (γ : ℝ) : Prop where
  best : ∀ b ≤ 2 * q, letI o := grid q 0 b 0; Best Δ 𝒟 (g + o) l (𝒟.span o T) (𝒟.span o I) γ
  first : ∀ b ≤ 2 * q, letI o := grid q 0 b 0; 𝒟.Lasts .one (3 * (d + 1))⁻¹ (g + o) (𝒟.span o I) ⊤ γ
  second : ∀ a ≤ q, letI o := grid q a 0 0; 𝒟.kernel (g + o) (Dir.two.by 1) (𝒟.span o I) ⊤ ≤ γ
  lasts : 𝒟.Lasts .two Λ⁻¹ g I ⊤ γ
  grows (N : W.Part) : exc (g + Dir.two.by 1) (𝒟.span (Dir.two.by 1) I) (𝒟.span (Dir.two.by 1) N) ≤ Λ * exc g I N + γ

variable (c : Bounds d) (ν : Bool → ι → PolyFun (Deg H) →ₗ[ℝ] ℝ) (D : ι → Deg H)

structure Seconds (E₀ : Stage F) (g : Point) (q k : ℕ) (ω γ : ℝ) where
  E : Stage F
  slope : ℕ → ℝ
  slope_mem : ∀ j ≤ k, slope j ∈ Set.Icc (steep d)⁻¹ (steep d)
  slope_succ : ∀ j < k, slope (j + 1) - slope j ∈ Set.Icc 0 (2 * ω)
  J : Bool → ℕ → (K.on (K'.on E)).Part
  isDef (σ : Bool) (j : ℕ) : (K.both K' E).Def g (J σ j)
  mono (σ : Bool) : Monotone (J σ)
  zero (σ : Bool) : J σ 0 = (K.both K' E).bot
  last (σ : Bool) : ∀ j ≥ k, J σ j = J σ k
  test {τ : ι → Transport.Test H} {A : ℝ} : F.Bounds (grid q 0 1 1) τ A → Cancels F ν D τ → ∀ t ∈ [τ, fun n => τ n ∘ₗ Rough.shift (F.one.deg n)],
    F.Bounds (grid q 1 1 1) t A → ∀ j ≤ k, |(J true j).test t q g - (J false j).test t q g| ≤ A * γ
  top {τ : ι → Transport.Test H} {A : ℝ} (σ : Bool) : F.Bounds (grid q 1 1 1) τ A → ∃ S : Fin (d + 1) → Fin (d + 1) → ℝ,
    (∀ i j, Tendsto (fun n => τ n (Rough.shift (F.deg (g + Dir.one.by i.1 + Dir.two.by j.1) n) (lifted (ν σ n) (E₀.sheaf n).cx)) / E₀.unit n) F.𝒰 (𝓝 (S i j))) ∧
      (J σ k).test τ q g - (K.both K' E).bot.test τ q g = ∑ i, ∑ j, c.f i * c.f j * S i j
  size (σ : Bool) (t : ℚ≥0) {m : ℝ} : letI o := Dir.two.by t; (∀ᶠ n in F.𝒰, lifted (ν σ n) (E₀.sheaf n).cx (F.deg (g + o) n) / E₀.unit n ≤ m) →
    exc (g + o) ((K.both K' E).span o (J σ k)) (K.both K' E).bot ≤ c.size ^ 2 * m

variable {K K' c ν D} in
def Seconds.Stay {E₀ g q k ω γ} (S : Seconds K K' c ν D E₀ g q k ω γ) (q' : ℕ) (Λ : ℝ) (Δ : Deform F) : Prop := ∀ ⦃E'⦄ (f : Lat.Copy S.E E') σ, ∀ j ≤ k,
  IsEnd Δ (K.both K' E') g q' Λ (S.slope j) ((f.both K K').map g (S.J σ k)) ((f.both K K').map g (S.J σ j)) γ

end FormsAsCovers.Summit.Products.Second
