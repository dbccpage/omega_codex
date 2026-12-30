import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.Rounding.Defs

noncomputable section
namespace FormsAsCovers.Summit.Products.Second
open Grand Grand.Limit RamanujanBound Filter Topology Finset Products.Lat Products.Lat.Stage First
open Order.Ideal (principal)

variable {P ι : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} (K : Rounding F.first) (K' : Rounding F.second)

def Narrows (q : ℕ) : Prop := ∀ m, ∀ η > 0, ∃ q' > 0, ∃ γ > 0, ∀ ⦃E E' : Stage F⦄ (c : Lat.Copy E E') ⦃g J I⦄ ⦃Z : (K.on (K'.on E)).Sub⦄, c.IsPrepared → g .slow = 1 →
  (K.family (K'.on E)).Def g J → Agree g I (((c.pow K'.toMult).family K).map g J ⊔ (K.both K' E').bot) → (K.both K' E').HasSmallQuotientKernels g q' I γ γ →
  (∀ a ≤ 1, ∀ b ≤ 1, letI o := Dir.one.by a + Dir.two.by b; exc (g + o) ((K.both K' E').span o I) (K.both K' E').bot ≤ m) → (K.both K' E).base ≤ Z →
  (∀ e : Point, e .round = 0 → e .rest = 0 → Agree (g + e) (principal Z) ((K.both K' E).span e J)) →
  ∀ ⦃τ A⦄, F.Bounds (grid q 0 1 1) τ A → ∀ a ∈ ({0, 1} : Finset ℚ≥0), letI t n := τ n ∘ₗ Rough.shift (F.deg (Dir.one.by a) n)
    F.Bounds (grid q 1 1 1) t A → quotientIrregularity (grid q 0 1 1) (g + Dir.one.by a) Z ≤ γ → letI T := test τ (grid q 0 1 1) (g + Dir.one.by a)
      |I.test t q g - (K.both K' E').bot.test t q g - (T Z - T (K.both K' E).base)| ≤ A * η

end FormsAsCovers.Summit.Products.Second
