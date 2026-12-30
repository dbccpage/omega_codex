import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.Defs

namespace SteinbergRankThree.Picard.Modules

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Function

noncomputable section

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} (v : S.Var) (ι Λ : Type) {h : ℕ}

structure Sheaves where
  frame : Λ → ι → Frame Ω G P
  space : Λ → Ω.Sub Unit
  unit : ι → ℝ
  sites : Set Site
  countable : sites.Countable
  mem (a i) : frame a i ∈ v.frames
  unit_eq (a i) : (frame a i).unit = unit i
  sites_le (a i) : (frame a i).sites ⊆ sites
  disjoint (a) : Pairwise fun i j => Disjoint (frame a i).sites (frame a j).sites
  const (a) : v.const (space a)
  «on» (a) : On sites (space a)
  le (a i) : space a ≤ (frame a i).space

namespace Sheaves

variable {v ι Λ} (M : Sheaves v ι Λ) {𝓛 : LeafFamily v} {J : ι → ℕ}

structure IsSection (a b : Λ) (f : Ω.Map Unit Unit) : Prop where
  const : v.const f.graph
  «on» : On M.sites f.graph
  isLocal (i) : IsLocal v f (M.frame a i) (M.frame b i)
  mem {x} : x ∈ M.space a → f x ∈ M.space b

structure IsComplex (d : ℕ → Λ) (t : ℕ → Fin h → Ω.Map Unit Unit) : Prop where
  isSection {a} (c) : a < h → M.IsSection (d a) (d (a + 1)) (t a c)
  comm {a x} (c e) : a + 1 < h → x ∈ M.space (d a) → t (a + 1) c (t a e x) = t (a + 1) e (t a c x)

variable (β : Profile G) (b : ∀ i, Branch 𝓛 (J i)) (k : ∀ i, Fin (J i) → ℕ)

def forest (a : Λ) : Ω.Sub Unit := M.space a ⊓ ⨅ i, (b i).space (k i)

def sheafRelations (a : Λ) : Ω.Sub Unit := ⨆ i, (b i).branchRelations (k i) (M.frame a i) β

structure Suits (s C : ℝ) (N : Set (Profile G)) : Prop where
  root (i) : (b i).root.width = s
  thin (i j) : (b i).α j ∈ N
  wide (i j) : C * ((b i).α j).peak ≤ (((b i).leaf j).frame 0).width
  apart (i) : Disjoint (b i).sites M.sites
  disjoint : Pairwise fun i j => Disjoint (b i).sites (b j).sites

variable [DecidableEq ι]

structure ExactOn (d : ℕ → Λ) (t : ℕ → Fin h → Ω.Map Unit Unit) : Prop where
  own : Exact t (fun a => M.forest b k (d a)) (fun a => M.sheafRelations β b k (d a)) 0
  leaf {a} (i j) : a ≤ h → Exact (fun e => ((b i).leaf j).op (k i j + e)) (fun e => M.forest b (update k i (k i + Pi.single j e)) (d a))
    (fun e => M.sheafRelations β b (update k i (k i + Pi.single j e)) (d a)) 0

end Sheaves

variable {v ι Λ} [DecidableEq ι]

structure IsRegular (𝓛 : LeafFamily v) (β : Profile G) (M : ℝ → Sheaves v ι Λ) (d : ℕ → Λ) (t : ℝ → ℕ → Fin h → Ω.Map Unit Unit) : Prop where
  isComplex {s} : 1 ≤ s → (M s).IsComplex d (t s)
  exact (J : ι → ℕ) : ∃ C, ∃ N ∈ thin G, ∀ᶠ s in atTop, ∀ b : ∀ i, Branch 𝓛 (J i), (M s).Suits b s C N →
    ∀ k, (∀ i j, k i j + 𝓛.h ≤ ((b i).leaf j).length) → (M s).ExactOn (s • β) b k d (t s)

variable (v ι Λ) in
structure Windows where
  sheaves : Finset Λ → ℝ → Sheaves v ι Λ
  width : Λ → ι → ℝ
  good : Set Λ := .univ
  one_le (a i) : 1 ≤ width a i
  width_eq {D s a} (i) : 1 ≤ s → a ∈ D → ((sheaves D s).frame a i).width = s * width a i

end

end SteinbergRankThree.Picard.Modules
