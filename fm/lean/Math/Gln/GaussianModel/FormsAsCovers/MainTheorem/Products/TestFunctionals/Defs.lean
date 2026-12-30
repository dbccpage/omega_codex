import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.PowerFamilies
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.Main

noncomputable section

namespace FormsAsCovers.Summit.Products

open CategoryTheory Grand.Limit RamanujanBound Filter Topology Finset

def GradedSubmodules.twist {G B S R : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [Ring R]
    {M : GrMod 𝒜 (ModuleCat.{0} R)} (N : GradedSubmodules M) (g : G) : GradedSubmodules (M.twist g) := ⟨fun a => N.1 (a + g), fun _ _ => N.2 _ _⟩

namespace Lat

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} (F : Frame ι X H)

def reciprocalStep (k : ℕ) : Point := fun _ => (k + 1 : ℚ≥0)⁻¹

namespace Frame

def 𝒱 : Ultrafilter (ℕ × ι) := (hyperfilter ℕ).bind fun k => F.𝒰.map (k, ·)

def axis : Fin 4 → F.Axis := ![F.first, F.second, F.fastAxis, F.slowAxis]

def others (w : Point) : ℕ := if w .two = 0 then 0 else F.r₂

def span (w : Point) : ℕ := F.r₁ + F.others w + 5

def margin (w : Point) : ℕ := (Rough.eventually_isNear d (F.span w)).exists.choose

variable [NeZero d]

variable (d) in
def _root_.FormsAsCovers.Summit.Products.Lat.half : ℕ := ((Rough.eventually_rules d).and (eventually_gt_atTop (Rough.exists_move d).choose)).exists.choose

theorem _root_.FormsAsCovers.Summit.Products.Lat.move_lt_half : (Rough.exists_move d).choose < half d :=
  ((Rough.eventually_rules d).and (eventually_gt_atTop (Rough.exists_move d).choose)).exists.choose_spec.2

def centre (w : Point) : ℕ := half d + 2 * F.margin w + 1

def box (w : Point) : Finset Point := Fintype.piFinset fun i => (range (2 * F.centre w + 1)).image fun j : ℕ => j * w i

def wideBox (w : Point) : Finset Point := Fintype.piFinset fun i => (range (2 * F.centre w + F.span w + 1)).image fun j : ℕ => j * w i

structure Bounds (w : Point) (τ : ι → Transport.Test H) (A : ℝ) : Prop where
  plain : w .round = 0 ∧ w .rest = 0
  nonneg : 0 ≤ A
  le : ∀ᶠ k in atTop, ∀ κ > (0 : ℝ), ∀ ε > 0, ∀ᶠ n in F.𝒰, letI h := F.deg (w + reciprocalStep k) n
    ∀ ⦃Y : X.Over⦄ ⦃E : Y.Cx H⦄ ⦃m⦄, Transport.IsFine ∅ h E → (∀ x ∈ Set.Ioc (0 : ℝ) 1, Transport.gauge h x E ≤ m * x ^ (κ : ℝ)) → |Transport.value (τ n) E| ≤ A * Transport.size h E + ε * m

end Frame

namespace Stage

variable {F} {E : Stage F} (w g : Point) (Z : E.Sub)

def jump : ℝ := limsup (fun c : ℚ≥0 => Z.size (g + fun _ => c)) (𝓝[>] 0) - Z.size g

variable [NeZero d]

def quotientIrregularity : ℝ := ∑ o ∈ F.wideBox w, jump (g + o) Z + ∑ o ∈ F.box w, ∑ j with w (F.axis j).i ≠ 0, fault (E.vertex (F.axis j) (w (F.axis j).i)) (g + o) Z ⊤

def apart (Z' : E.Sub) : ℝ := ∑ o ∈ F.wideBox w, gap (g + o) (.principal Z) (.principal Z')

def poly (k : ℕ) (n : ι) : Deg H → ℝ := letI h := F.deg (w + reciprocalStep k) n; (E.unit n)⁻¹ • Rough.hilbert h (F.centre w • h) (GradedSubmodules.twist (Z n) (F.deg g n))

def test (τ : ι → Transport.Test H) (w g : Point) (Z : E.Sub) : ℝ := limUnder F.𝒱.1 fun x => τ x.2 (poly w g Z x.1 x.2)

end Stage

end Lat

end FormsAsCovers.Summit.Products
