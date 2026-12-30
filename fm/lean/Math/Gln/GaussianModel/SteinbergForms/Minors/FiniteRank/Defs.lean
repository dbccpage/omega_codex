import Gln.GaussianModel.SteinbergForms.Minors.StandardChamber
import Gln.GaussianModel.SteinbergForms.Lamination.CanonicalBundles

noncomputable section
namespace SteinbergForms.Minors
open SteinbergRankThree.Half Filter Topology MeasureTheory
open scoped BoundedContinuousFunction

variable [Datum]

def deep : OpenSubgroup LocalSL :=
  ⟨.pi .univ fun _ => Hs.normStabiliser (region _ 1), isOpen_set_pi Set.finite_univ fun _ _ => Hs.isOpen_fixer le_rfl⟩

theorem isCompact_deep : IsCompact (deep : Set LocalSL) :=
  (isCompact_univ_pi fun _ => Hs.isCompact_stab 0).of_isClosed_subset deep.isClosed fun _ h i m => Hs.normStabiliser_le_stab 0 (h i m)

def lattice : Subgroup LeafGroup := (deep.1.comap Γ.toSL).map Γ.toGc

def kernel (ψ : LeafGroup → ℝ) (g g' : LeafGroup) : ℝ := ∑ᶠ γ : lattice, ψ (g'⁻¹ * γ * g)

def finiteRank : Submodule ℝ (LeafGroup × LeafGroup → ℝ) := .span ℝ (.range fun (w : (LeafGroup →ᵇ ℝ) × (LeafGroup →ᵇ ℝ)) g => w.1 g.1 * w.2 g.2)

structure IsFinite (e : LeafGroup → ℝ) : Prop where
  integrable : Integrable e
  out : ∃ (f : ℕ → LeafGroup → ℝ), ∃ K ∈ finiteRank, (∀ i, Continuous (f i) ∧ HasCompactSupport (f i)) ∧
    Tendsto (fun i => ∫ u, |f i u - e u|) atTop (𝓝 0) ∧ TendstoUniformly (fun i g => kernel (f i) g.1 g.2) K atTop

end SteinbergForms.Minors
