import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.Basic
import Gln.GaussianModel.Foundations.Galois.Roots.MostDegenerateFamily

noncomputable section
namespace FormsAsCovers.Labels
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Lin.Sub Filter Topology
open GaussianFoundations.Galois (SitedFieldEmbedding)

variable {k N : Lin} [Tensor k] [Complete k] [Products k] [Sited N]

def Acts (j : SitedFieldEmbedding k N) : Prop := ∀ ⦃ι : Type⦄ [Finite ι] (X : k.Sub ι), Galois.Free (j X)

structure IsGain (R : Set Site) (b : N.Sub Unit → N.Sub Unit → ℝ) : Prop where
  bounded : ∃ C, ∀ {Z Z'}, On Rᶜ Z → On Rᶜ Z' → Z ≤ Z' → |b Z Z'| ≤ C * (rk Z' - rk Z)
  le_add {Z Z' Z''} : On Rᶜ Z → On Rᶜ Z' → On Rᶜ Z'' → Z ≤ Z' → Z' ≤ Z'' → b Z Z'' ≤ b Z Z' + b Z' Z''

structure Degeneration (j : SitedFieldEmbedding k N) (R : Set Site) (b : N.Sub Unit → N.Sub Unit → ℝ) where
  sites : Set Site
  countable : sites.Countable
  disjoint : Disjoint R sites
  I : Type
  𝒰 : Ultrafilter I
  Q : I → Subquot N Unit
  on_bot (i) : On sites (Q i).bot
  on_top (i) : On sites (Q i).top
  ground (i) : Emb k (Q i).lin
  ground_eq {ι : Type} [Finite ι] {X : k.Sub ι} (i) : On sitesᶜ X → ground i X = (Q i).lax (j X)
  K : Lin
  [ranked : Ranked K]
  Λ : Ultra 𝒰 (fun i => (Q i).lin) K
  L : Lin
  [tensor : Tensor L]
  [complete : Complete L]
  [products : Products L]
  emb : SitedFieldEmbedding k L
  e : Emb L K
  e_emb {ι : Type} [Finite ι] (X : k.Sub ι) : e (emb X) = Λ.lim fun i => ground i X
  φ : Lax N L
  e_φ {ι : Type} [Finite ι] {X : N.Sub ι} : On sitesᶜ X → e (φ X) = Λ.lim fun i => (Q i).lax X
  φ_on {ι : Type} [Finite ι] {X : N.Sub ι} {S} : On S X → On S (φ X)
  φ_emb {ι : Type} [Finite ι] (X : k.Sub ι) : φ (j X) = emb X
  img_φ (a : Op k) (X) : img (up emb a) (φ X) ≤ φ (img (a.map j.toHom) X)
  lift {S : Set Site} {Z : L.Sub Unit} : S.Countable → Disjoint S sites → On Sᶜ Z → ∃ V : ∀ i, (Q i).lin.Sub Unit,
    (∀ i, On Sᶜ ((Q i).raise (V i))) ∧ Λ.lim V = e Z
  large {V : ∀ i, (Q i).lin.Sub Unit} {c : ℝ} : (∀ i, On Rᶜ ((Q i).raise (V i))) → Λ.lim V ≠ ⊥ → c < b ⊥ ⊤ →
    ∀ᶠ i in 𝒰, ∃ g : Equiv.Perm Site, (∀ s ∈ R, g s = s) ∧ c * ((Q i).size * rk (V i)) < b (perm g (Q i).bot) (perm g ((Q i).raise (V i)))

attribute [instance] Degeneration.ranked Degeneration.tensor Degeneration.complete Degeneration.products

end FormsAsCovers.Labels
