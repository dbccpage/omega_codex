import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.ExactRegularisation.AlmostIsomorphisms
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.HilbertFunctional.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.AmbientFunctor
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.FreeAction.TwistedBaseChange
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.FineComplexes

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Robustness.Covers
open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Set
open Summit.Model (dim reach)
open Summit.Model.Over (mul Kernels AreUniformlyThick IsPlain)
open Transport (Dom ground)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex}

abbrev total (M : ι → Y.Mod H) : Y.Mod H := .mk' (fun a => .of _ (∀ j, (M j).obj a)) (fun a b x _ => ModuleCat.ofHom (.piMap fun j => ((M j).act a b x).hom))
  (fun _ _ _ _ _ _ => by ext; simp) (fun _ _ => by ext; simp) fun a b c x y m n _ => by
    ext v j; simp only [ModuleCat.hom_ofHom, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.coe_piMap, Pi.map_apply]
    obtain ⟨⟨s, k, rfl⟩, t, l, rfl⟩ := And.intro (Tests.Filtration.exists_of m) (Tests.Filtration.exists_of n)
    rw [← Tests.Filtration.of_mul l k (sub_add_sub_cancel c b a)]; exact (Summit.Model.Over.mul_mul k l _).symm

variable (p : Deg H)

structure IsDeep (K : ℝ) (ω : ℝ → ℝ) (𝒵 : Set (P → ℝ)) (M : Y.Mod H) (s : ℝ := 1) : Prop where
  plain : IsPlain M
  thick : AreUniformlyThick tripleUltrafilter.1 fun _ => M
  firm (a : Deg H) : ∀ ε > 0, ∀ᶠ δ : ℝ in 𝓝[>] 0, Kernels M a (δ • (convex P).polar H) ε
  exact : Transport.IsExact (Y.all.rich H) (K • p) M
  size : ∑ n ∈ .range (d + 1), dim M (n • p) ≤ s
  kernels : ∀ n ≤ d, ∀ θ ∈ Ioc (0 : ℝ) 1, Kernels M (n • p) (θ • p) (ω θ)
  kills : ∀ z ∈ 𝒵, 0 ≤ z → ∀ a b, Dom (Y.all.rich H) (K • p) a → Dom (Y.all.rich H) (K • p) b → a.1 + z = b.1 → reach M a b 1 = 0

structure IsRatio (θ : ℝ) (D e : Deg H) (f : Y.Fn) (σ q : Y.Ring) : Prop where
  convex : IsConvex e.1
  narrow : IsConvex (θ • p - e).1
  den : σ ∈ Y.all.sec e
  num : q ∈ Y.all.sec ↑(D + e)
  rank : 1 - θ ≤ ‖Y.fn σ‖
  near : ‖f * Y.fn σ - Y.fn q‖ ≤ θ

def Respects {N : Y.Mod H} (R : ∀ a, Submodule Y.Cᵐᵒᵖ (N.obj a)) (θ δ : ℝ) (a b : Deg H) (f : X.F) : Prop := ∀ ⦃e σ q⦄, IsRatio p θ (b - a) e (ground Y f) σ q →
  Rk (((R a).comap (mul N (a - e) a σ).hom).map (mul N (a - e) b q).hom) (R b) ≤ .ofReal δ

structure Alike (Q Z : Deg H) (𝓕 : ℝ → Filter X.F) (J : Site ↪ Site) (𝓣 𝓑 : Set ℝ) (ε : ℝ) (M : Bool → Y.Mod H) (R : ∀ a, Submodule Y.Cᵐᵒᵖ ((total M).obj a)) : Prop where
  graph : ∀ t ∈ 𝓣, ∀ b ∈ 𝓑, ∀ j, Exact.projectionDefect (V := fun j => (M j).obj (t • Q + b • Z)) Rk j (R (t • Q + b • Z)) ≤ .ofReal ε
  base : ∀ t ∈ 𝓣, ∀ b ∈ 𝓑, ∀ b' ∈ 𝓑, b ≤ b' → ∀ δ > 0, ∃ θ > 0, ∀ᶠ f in 𝓕 (b' - b), Respects p R θ δ (t • Q + b • Z) (t • Q + b' • Z) (move J f)

end FormsAsCovers.Summit.Robustness.Covers
