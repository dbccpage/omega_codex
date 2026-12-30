import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.Flat.LineBundleExactness.CountableRealisation

namespace SteinbergRankThree.Picard.Modules

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hodge Filter Topology Finset Flat

noncomputable section

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} [v.Pointed]
  {𝓕 : Family v.variety} {𝓛 : LeafFamily v} {Q R : ℕ → Set Site} {h J : ℕ} {φ : ℕ → Profile G} {κ : ℕ → ℝ} {Y Y' L L' : ℕ → Sys Ω}
  {B : Fin J → LeafSequence 𝓕 𝓛} {C : LeafSequence 𝓕 𝓛} {c : Fin J} {s : Finset (Fin J)} {k k' : Fin J → ℕ}

variable (φ B s k) in
def partialTwigProduct : Copy v.variety := ∏ j ∈ s, (B j).copy φ (k j)

theorem partialTwigProduct_eq : partialTwigProduct φ B s k = leafSequenceProduct φ (fun j => B (s.orderEmbOfFin rfl j)) fun j => k (s.orderEmbOfFin rfl j) := by
  conv_lhs => rw [partialTwigProduct, ← s.map_orderEmbOfFin_univ rfl, Finset.prod_map]
  rfl

theorem partialTwigProduct_sites (n) : (partialTwigProduct φ B s k).sites n = ⋃ j ∈ s, (B j).sites n := by simp [partialTwigProduct, Copy.prod_sites]

theorem mul_partialTwigProduct (X : Sheaf v.variety) (m : c ∈ s) (k d) :
    X.mul (partialTwigProduct φ B s (k + Pi.single c d)) = (X.mul (partialTwigProduct φ B (s.erase c) k)).mul ((B c).copy φ (k c + d)) := by
  rw [X.mul_mul, partialTwigProduct, ← prod_erase_mul _ _ m, Copy.mul_def, prod_congr rfl fun j m => by rw [Pi.add_apply, Pi.single_eq_of_ne (ne_of_mem_erase m)]]
  simp [partialTwigProduct]

theorem mul_partialTwigProduct_erase (X : Sheaf v.variety) (m : c ∈ s) (k) : X.mul (partialTwigProduct φ B s k) = (X.mul (partialTwigProduct φ B (s.erase c) k)).mul ((B c).copy φ (k c)) := by
  simpa using mul_partialTwigProduct X m k 0

namespace Fresh

variable (f : Fresh B Q)
include f

theorem restrict (d : ∀ n, ∀ j ∈ s, Disjoint ((B j).sites n) (R n)) : Fresh (fun j => B (s.orderEmbOfFin rfl j)) R :=
  ⟨fun n _ => d n _ (by simp), fun n => (f.pairwise n).comp_of_injective (RelEmbedding.injective _)⟩

theorem off_erase (s k c n) : Disjoint ((B c).sites n) (Q n ∪ (partialTwigProduct φ B (.erase s c) k).sites n) := by
  simpa [partialTwigProduct_sites, f.off] using fun j h _ => (f.pairwise n h).symm

variable (t : IsThin S φ)
include t

theorem off_partialTwigProduct (s k) : (partialTwigProduct φ B s k).Off Q := partialTwigProduct_eq (B := B) ▸ (f.restrict fun n j _ => f.off n j).leafSequenceProduct_off _ t

theorem mild_partialTwigProduct (s k) : 𝓕.Mild (partialTwigProduct φ B s k).sys := partialTwigProduct_eq (B := B) ▸ (f.restrict fun n j _ => f.off n j).mild _ t

theorem rank_partialTwigProduct (s k) : (partialTwigProduct φ B s k).rank = ∏ j ∈ s, ((B j).copy φ 0).rank := by
  induction s using Finset.induction with
  | empty => ext; simp [partialTwigProduct, Copy.rank, show (1 : Copy v.variety).source = ⊤ from rfl, show (1 : Copy v.variety).kernel = ⊥ from rfl]
  | insert c s m e =>
    have o := (B c).off (k c) t fun n => (f.off_erase (φ := φ) s k c n).mono_right Set.subset_union_right
    rw [erase_eq_of_notMem m] at o
    rw [partialTwigProduct, prod_insert m, prod_insert m, mul_comm, ← partialTwigProduct, Copy.mul_def, o.rank_mul, e, mul_comm, (B c).rank_copy _ t, (B c).rank_copy _ t]

theorem tempered {X : Sheaf v.variety} (x : 𝓕.Tempered κ X.source X.kernel) (e : X.sites = Q) (s k) :
    𝓕.Tempered (κ * ∏ j ∈ s, ((B j).copy φ 0).rank) (X.mul (partialTwigProduct φ B s k)).source (X.mul (partialTwigProduct φ B s k)).kernel :=
  f.rank_partialTwigProduct t s k ▸ x.mul (e ▸ f.off_partialTwigProduct t s k) (f.mild_partialTwigProduct t s k)

end Fresh

theorem LeafSequence.rank_copy_eq (C : LeafSequence 𝓕 𝓛) (t : IsThin S φ) (a) : (C.copy φ a).rank = (C.copy φ 0).rank := by simp only [C.rank_copy _ t]

theorem LeafSequence.tempered (t : IsThin S φ) {X : Sheaf v.variety} (x : 𝓕.Tempered κ X.source X.kernel) (d a) :
    (C.graded φ X d a).Tempered 𝓕 (κ * (C.copy φ 0).rank) := fun b _ => C.rank_copy_eq t (a + b) ▸ x.mul (C.off _ t d) (C.mild _ t)

theorem LeafSequence.acyclic_mul {X : Sheaf v.variety} {f : Copy v.variety} (o : f.Off X.sites) (d d' a) :
    (C.graded φ (X.mul f) d a).spot.Acyclic 𝓕 (κ * f.rank) Y ↔ (C.graded φ X d' a).spot.Acyclic 𝓕 κ (f.sys * Y) := by
  rw [← Graded.acyclic_mul _ (o.union fun n => (d n).mono_right Set.subset_union_right)]
  congr! 2
  exact Graded.ext (funext fun _ => X.mul_right_comm ..) rfl (funext fun _ => Set.union_right_comm ..)

section

variable {X : Graded v.variety h}

theorem Stays.acyclic (x : Stays 𝓕 𝓛 φ κ X Y) (f : Fresh B Q) (d : ∀ n, ∀ j ∈ s, Disjoint ((B j).sites n) (X.sites n)) (k) :
    X.spot.Acyclic 𝓕 κ ((partialTwigProduct φ B s k).sys * Y) := partialTwigProduct_eq (B := B) ▸ x (f.restrict d) _

theorem Stays.congr (x : Stays 𝓕 𝓛 φ κ X Y) (t : IsThin S φ) (m : X.Tempered 𝓕 κ) (e : 𝓕.Equivalent Y Y') : Stays 𝓕 𝓛 φ κ X Y' :=
  fun _ _ f k => (m.acyclic_congr (e.mul_left (f.mild k t))).1 (x f k)

theorem Fresh.sys_cons (f : Fresh B C.sites) (t : IsThin S φ) (a k) : (leafSequenceProduct φ (Fin.cons C B) (Fin.cons a k)).sys = (C.copy φ a).sys * (leafSequenceProduct φ B k).sys := by
  rw [leafProduct_cons, Copy.Off.sys_mul (f.leafSequenceProduct_off k t)]

theorem Fresh.anti (f : Fresh B Q) (l : ∀ n, R n ⊆ Q n) : Fresh B R := ⟨fun n j => (f.off n j).mono_right (l n), f.pairwise⟩

theorem Stays.mul_leafSequence (x : Stays 𝓕 𝓛 φ κ X Y) (t : IsThin S φ) {a} (o : (C.copy φ a).Off X.sites) : Stays 𝓕 𝓛 φ (κ * (C.copy φ a).rank) (X.mul _ o) Y := by
  intro J B f k
  rw [X.acyclic_mul, ← mul_assoc, ← (f.anti fun _ => Set.subset_union_right).sys_cons t]
  exact x ((f.anti fun _ => Set.subset_union_left).cons (fun n => (o.disjoint n).symm) fun n j => (f.off n j).symm.mono_left Set.subset_union_right) _

end

variable {X : Sheaf v.variety}

theorem HasExactLeafNets.congr (x : HasExactLeafNets 𝓕 𝓛 φ κ X Y) (t : IsThin S φ) (m : 𝓕.Tempered κ X.source X.kernel) (e : 𝓕.Equivalent Y Y') : HasExactLeafNets 𝓕 𝓛 φ κ X Y' :=
  fun C d a => (x C d a).congr t (C.tempered t m d a) e

theorem HasExactLeafNets.mul_leafSequence_copy (x : HasExactLeafNets 𝓕 𝓛 φ κ X Y) (t : IsThin S φ) {a} (o : (C.copy φ a).Off X.sites) :
    HasExactLeafNets 𝓕 𝓛 φ (κ * (C.copy φ a).rank) (X.mul (C.copy φ a)) Y := fun D d b J B f k => by
  have e (n) := (d n).mono_right Set.subset_union_left
  have p : (C.copy φ a).Off (D.graded φ X e b).sites := o.union fun n => (d n).mono_right Set.subset_union_right
  rw [mul_right_comm, D.acyclic_mul o d e, ← Graded.acyclic_mul _ p]
  exact (x D e b).mul_leafSequence t p (f.anti fun _ => (Set.union_right_comm ..).le) k

end

end SteinbergRankThree.Picard.Modules
