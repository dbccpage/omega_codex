import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.GradedModuleOfWeight
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Odometer.Main
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Permutation.Defs
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Kunneth.Bipartitions
import Gln.GaussianModel.SteinbergRankThree.Lamination.Diagonals.Defs
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Exactness

noncomputable section
namespace SteinbergRankThree.Bundles
open GaussianFoundations Maass RankTwoForms Half Lam Filter MeasureTheory Equiv
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {I A B : Type}

variable (σ A) in
abbrev Sheaf : Type := σ → (A → G) → (A → Hs) → ℝ≥0

def Sheaf.along (r : Sheaf σ B) (e : B → A) : Sheaf σ A := fun i g z => r i (fun b => g (e b)) fun b => z (e b)

def Sheaf.Wide [Fintype A] (r : Sheaf σ A) (w : A → ℝ) : Prop := ∃ v : A → ℝ, (∀ a, v a < w a) ∧ Needs v r

variable [TatePeriod]

variable (B) in
def Sheaf.cocycle [Fintype A] [Fintype B] (w : A → ℝ) : Cocycle σ (Pt A B) (ProductGroup A B) :=
  (Pt.kinds A B).cocycle (.pi fun a => canonical (w a)) (.pi fun _ => Torus.polarisation.cocycle 1)

variable (B) in
def Sheaf.weight [Fintype A] [Fintype B] (w : A → ℝ) (r : Sheaf σ A) : σ → Tr A B → Pt A B → ℝ≥0 :=
  (Pt.kinds A B).weight (piWeight (fun a => metric (w a)) * r) (piWeight fun _ => Torus.polarisation.weight 1)

namespace Twist

variable (τ : Twist K)

class Sound : Prop where
  regular : τ.Regular
  exact : τ.Exact

theorem exists_tori : ∃ Y : Fin 2 → Label K Clˣ Period Odometer, Apart Y ∧ ∀ k, Disjoint τ.sites (Y k).allSites := by
  obtain ⟨Y, h⟩ := Torus.exists_label K τ.countable
  obtain ⟨Z, k⟩ := Torus.exists_label K (S := τ.sites ∪ Y.allSites) (τ.countable.union (Y.countable.union (Finset.countable_toSet _)))
  rw [Set.disjoint_union_left] at k
  exact ⟨![Y, Z], by simp [Lam.Apart, Pairwise, k, k.2.1.2.symm], by simp [h, k]⟩

def torus : Fin 2 → Label K Clˣ Period Odometer := τ.exists_tori.choose

def sitesWithIsogeny : Set Site := τ.sites ∪ ⋃ k, (τ.torus k).allSites

theorem countable_siteSet : τ.sitesWithIsogeny.Countable := τ.countable.union (Set.countable_iUnion fun k => (τ.torus k).countable.union (Finset.countable_toSet _))
theorem sites_subset : τ.sites ⊆ τ.sitesWithIsogeny := Set.subset_union_left
theorem torus_subset (k) : (τ.torus k).allSites ⊆ τ.sitesWithIsogeny := fun _ m => .inr (Set.mem_iUnion.2 ⟨k, m⟩)

structure Stage (I : Type) where
  copy : I → Perm Site
  apart : Pairwise fun a b => Disjoint (copy a '' τ.sitesWithIsogeny) (copy b '' τ.sitesWithIsogeny)

namespace Stage

variable {τ} (Z : τ.Stage I)

def sites : Set Site := ⋃ a, Z.copy a '' τ.sitesWithIsogeny

theorem countable [Countable I] : Z.sites.Countable := Set.countable_iUnion fun _ => τ.countable_siteSet.image _
theorem image_copy_siteSet_subset_sites (a) : Z.copy a '' τ.sitesWithIsogeny ⊆ Z.sites := Set.subset_iUnion (fun a => Z.copy a '' τ.sitesWithIsogeny) a

def torus (b : I × Fin 2) : Label K Clˣ Period Odometer := (τ.torus b.2).copy (Z.copy b.1)

theorem torus_subset (b) : (Z.torus b).allSites ⊆ Z.copy b.1 '' τ.sitesWithIsogeny := (Label.allSites_copy ..).trans_subset (Set.image_mono (τ.torus_subset _))

structure Row (A : Type) where
  label : A → Label K Hs Γ G
  active : I → A
  apart : Apart label
  avoid (a) : Disjoint Z.sites (label a).allSites

namespace Row

variable {Z} (R : Z.Row A)

theorem apart_all : Apart (labelOf R.label Z.torus) := by
  have h (a b) := (R.avoid a).mono_left ((Z.torus_subset b).trans (Z.image_copy_siteSet_subset_sites _))
  rintro (a | ⟨a, k⟩) (b | ⟨b, l⟩) n
  · exact R.apart (ne_of_apply_ne Sum.inl n)
  · exact (h ..).symm
  · exact h ..
  · obtain rfl | d := eq_or_ne a b
    · change Disjoint ((τ.torus k).copy _).allSites ((τ.torus l).copy _).allSites
      rw [Label.allSites_copy, Label.allSites_copy]
      exact Set.disjoint_image_of_injective (Equiv.injective _) (τ.exists_tori.choose_spec.1 (by simpa using n))
    · exact (Z.apart d).mono (Z.torus_subset (a, k)) (Z.torus_subset (b, l))

variable [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

abbrev pi : Label K (Pt A (I × Fin 2)) (ProductGroup A (I × Fin 2)) (Tr A (I × Fin 2)) := .pi _ R.apart_all

@[simps] def toOver [τ.Sound] : τ.Over R.pi I where
  regular := Sound.regular
  map := .pull R.active id
  copy := Z.copy
  apart _ _ n := (Z.apart n).mono (Set.image_mono τ.sites_subset) (Set.image_mono τ.sites_subset)
  avoid a := by
    have s := Set.image_mono (f := Z.copy a) τ.sites_subset
    rw [R.apart_all.allSites_pi, Set.disjoint_iUnion_right]
    rintro (b | ⟨b, k⟩)
    · exact (R.avoid b).mono_left (s.trans (Z.image_copy_siteSet_subset_sites a))
    · obtain rfl | d := eq_or_ne a b
      · exact (Set.disjoint_image_of_injective (Equiv.injective _) (τ.exists_tori.choose_spec.2 k)).mono_right ((τ.torus k).allSites_copy _).subset
      · exact (Z.apart d).mono s (Z.torus_subset (b, k))

end Row
end Stage
end Twist
end SteinbergRankThree.Bundles
