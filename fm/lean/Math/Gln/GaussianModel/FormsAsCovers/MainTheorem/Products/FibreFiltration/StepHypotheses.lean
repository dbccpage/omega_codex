import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.SubspaceTransfer

noncomputable section

namespace FormsAsCovers.Summit.Products.Lat

open Grand.Limit Finset Stage

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {W : Stage F}

def Family.Lasts (𝒟 : Family W) (i : Dir) (μ : ℝ) (g : Point) (I J : W.Part) (e : ℝ) : Prop :=
  ∀ ⦃N⦄, 𝒟.Def g N → I ≤ N → N ≤ J → μ * exc g N I ≤ exc (g + i.by 1) (𝒟.span (i.by 1) N) (𝒟.span (i.by 1) I) + e

def Stage.Scalar.IsMonomial {e} (z : W.Scalar e) : Prop := ∀ n, ∃ φ : X.E F.n₀, (∀ p, X.val _ p φ ≤ (F.deg e n).1 p) ∧ Lat.unit _ φ = z.1 n

def Family.Embeds (𝒟 : Family W) (i : Dir) (μ : ℝ) (t : ℚ≥0) (k : ℕ) : Prop := ∀ g, ∃ s : Finset (W.Scalar (i.by (1 - t))), (#s ≤ k ∧ ∀ z ∈ s, z.IsMonomial) ∧
  ∀ ⦃Y : ℕ → W.Part⦄ ⦃e : ℕ → ℝ⦄ (R : ℕ), Monotone Y → (∀ j, 𝒟.Def g (Y j)) → Y R = ⊤ → (∀ j < R, 𝒟.Lasts i μ g (Y j) (Y (j + 1)) (e j)) →
    ∑ j ∈ range R, exc (g + i.by t) (𝒟.span (i.by t) (Y (j + 1)) ⊓ s.inf (·.endo.comap (𝒟.span (i.by 1) (Y j)))) (𝒟.span (i.by t) (Y j)) ≤ k * ∑ j ∈ range R, e j

def HasCovers (K : Rounding F.first) (K' : Rounding F.second) : Prop := ∀ ⦃E g I⦄, (K.both K' E).Def g I → ∀ s : Finset Point, ∀ η > 0,
  ∃ (E' : Stage F) (c : Copy E E') (e : Point) (π : (K.on (K'.on E')).Endo e), e .slow = 0 ∧ (∀ i, e i < g i) ∧ ∀ t ∈ s, t .slow = 0 → t .round = 0 → t .rest = 0 →
    gap (g + t) (.principal (π.push ⊤) ⊔ (K.both K' E').bot) ((K.both K' E').span t ((c.both K K').map g I)) ≤ η

end FormsAsCovers.Summit.Products.Lat
