import Gln.GaussianModel.SteinbergForms.Variety.Copies.Basic
import Gln.GaussianModel.SteinbergRankThree.Surface.Copies.ProductIsomorphism
noncomputable section
namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Maass.Copying Filter Topology Finset

variable {Ω : Lin} [Tensor Ω] {G : DimGroup} {P I J ι : Type} [MulAction G P] [Finite ι] {δ : ℝ} {R S A : Set Site} {N N' Q : Ω.Sub Unit}
  {X Y : Ω.Sub ι}

open SteinbergRankThree.Copying

namespace Frame
variable [Fintype I] {T U : I → Frame Ω G P} {E : Set (Key G P)}

abbrev joint (T : I → Frame Ω G P) : Ω.Sub Unit := univ.inf fun i => (T i).space

structure AreCopies (T U : I → Frame Ω G P) (R : Set Site) : Prop where
  copy (i) : (T i).IsCopy (U i)
  left : Pairwise fun i j => Disjoint (T i).sites (T j).sites
  right : Pairwise fun i j => Disjoint (U i).sites (U j).sites
  countable : R.Countable := by exact Set.countable_empty
  off : ∀ i, Disjoint R (T i).sites ∧ Disjoint R (U i).sites := by simp

def Separate (T U : I → Frame Ω G P) : Prop := Pairwise fun i j => Disjoint (T i).sites (U j).sites

structure Matching (T U : I → Frame Ω G P) (R : Set Site) where
  new : I → Set Site
  factor (i) : Bridge ((T i).sites ∪ (U i).sites) (new i) (T i).space (U i).space
  all : Bridge (⋃ i, (T i).sites ∪ (U i).sites) (⋃ i, new i) (joint T) (joint U)
  countable (i) : (new i).Countable
  pairwise : Pairwise fun i j => Disjoint (new i) (new j)
  disjoint : Disjoint (R ∪ ⋃ i, (T i).sites ∪ (U i).sites) (⋃ i, new i)
  prod : all.IsProd factor

def Matching.Near (m : Matching T U R) (E : Set (Key G P)) (δ : ℝ) : Prop := ∀ i, ∀ k ∈ E, miss m.all.Θ ((T i).term k) ((U i).term k) ≤ δ

theorem Matching.Near.mono {m : Matching T U R} {E' δ'} (h : m.Near E δ) (s : E' ⊆ E) (l : δ ≤ δ') : m.Near E' δ' :=
  fun i k e => (h i k (s e)).trans l

theorem AreCopies.exists_near (h : AreCopies T U R) (a : Separate T U)
    (n : ∀ i, NearIso ⊤ δ (T i).space (fun k : E => (T i).term k) (U i).space fun k => (U i).term k) : ∃ m : Matching T U R, m.Near E δ := by
  have c (i) := (T i).countable.union (U i).countable
  obtain ⟨u, v, w⟩ := Site.exists_new (I × ℕ) (h.countable.union (Set.countable_iUnion c))
  obtain ⟨A, s, t, p, d⟩ : ∃ A : I → Set Site, (∀ i, (A i).Countable) ∧ (∀ i, (A i).Infinite) ∧ (Pairwise fun i j => Disjoint (A i) (A j)) ∧
      Disjoint (R ∪ ⋃ i, (T i).sites ∪ (U i).sites) (⋃ i, A i) :=
    ⟨fun i => Set.range fun n => u (i, n), fun _ => Set.countable_range _, fun i => Set.infinite_range_of_injective (v.comp (Prod.mk_right_injective i)),
      fun i j n => Set.disjoint_range_iff.2 (by simp [v.eq_iff, n]),
      Set.disjoint_iUnion_right.2 fun _ => Set.disjoint_right.2 (Set.forall_mem_range.2 fun _ => w _)⟩
  have e (i j) : Disjoint ((T i).sites ∪ (U i).sites) (A j) :=
    Set.disjoint_iUnion_left.1 (Set.disjoint_iUnion_right.1 (Set.disjoint_union_left.1 d).2 j) i
  have k {i j} (n : i ≠ j) : Disjoint ((T i).sites ∪ (U i).sites ∪ A i) ((T j).sites ∪ (U j).sites ∪ A j) := by
    sites [e i j, e j i, p n, a n, a n.symm, h.left n, h.right n]
  choose b near using fun i => exists_bridge (n i) (c i) ⟨On.inl (on_space _), fun _ => On.inl (on_term ..)⟩
    ⟨On.inr (on_space _), fun _ => On.inr (on_term ..)⟩ (t i) (e i i) (space_ne_bot _) (by simp)
  obtain ⟨c, r⟩ := Bridge.exists_prod b fun i j n => On.indep (b i).on_Θ (b j).on_Θ (k n)
  exact ⟨⟨A, b, c, s, p, d, r⟩, fun i x m => (r.miss_eq i (fun j n => On.indep (b j).on_Θ (On.inl (On.inl (on_term ..))) (k n))
    fun j n => On.indep (b j).on_Θ (On.inl (On.inr (on_term ..))) (k n)).trans_le (near i ⟨x, m⟩)⟩

def Matching.good (T U : I → Frame Ω G P) (R : Set Site) : Filter (Matching T U R) where
  sets := {s | ∃ E : Set (Key G P), E.Finite ∧ ∃ δ > 0, ∀ m : Matching T U R, m.Near E δ → m ∈ s}
  univ_sets := ⟨∅, by simp, 1, by simp⟩
  sets_of_superset := fun ⟨E, f, δ, p, h⟩ s => ⟨E, f, δ, p, fun m n => s (h m n)⟩
  inter_sets := fun ⟨_, f, _, p, h⟩ ⟨_, f', _, p', h'⟩ => ⟨_, f.union f', _, lt_min p p', fun m n =>
    ⟨h m (n.mono Set.subset_union_left (min_le_left ..)), h' m (n.mono Set.subset_union_right (min_le_right ..))⟩⟩

theorem AreCopies.neBot (h : AreCopies T U R) (a : Separate T U) : (Matching.good T U R).NeBot :=
  forall_mem_nonempty_iff_neBot.1 fun _ ⟨E, f, _, p, s⟩ =>
    have := f.to_subtype
    (h.exists_near (E := E) a fun i => (h.copy i).nearIso _ p).imp s

end Frame
end SteinbergForms
