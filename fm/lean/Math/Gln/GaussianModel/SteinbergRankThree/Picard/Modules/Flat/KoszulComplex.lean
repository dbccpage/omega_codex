import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.Flat.StableDimension.Annihilation
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.Flat.Algebra.KoszulMcCoy
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.Flat.Algebra.LinearSections
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.BranchesRoots

namespace SteinbergRankThree.Picard.Modules

open GaussianFoundations Finset

variable {Ω : Lin} {h : ℕ} {t : ℕ → Fin h → Ω.Map Unit Unit} {N Z Z' : ℕ → Ω.Sub Unit}

theorem Acts.koszul_mem (a : Acts t N) {f : Finset (Fin h) → Unit → Ω.M} (m : ∀ I, f I ∈ N #I) (I) : koszul t f I ∈ N #I :=
  sum_mem fun c i => zsmul_mem (card_erase_add_one i ▸ a.mem c (m _)) _

theorem Acts.defect_congr [Tensor Ω] (a : Acts t N) (e : ∀ a ≤ h, ∀ x ∈ N a, x ∈ Z a ↔ x ∈ Z' a) : defect t N Z = defect t N Z' := by
  have m {x} (m : x ∈ chains h N) : koszulMap t x ∈ chains h N := by
    simp only [chains, Lin.Sub.mem_pi, koszulMap_apply] at *; exact a.koszul_mem m
  have k {x} (m : x ∈ chains h N) : x ∈ chains h Z ↔ x ∈ chains h Z' := by
    simp only [chains, Lin.Sub.mem_pi] at *; exact forall_congr' fun I => e _ (card_finset_fin_le I) _ (m I)
  have q (Z) : defect t N Z = exc (chains h N ⊓ (koszulMap t).preimage (chains h Z)) ((koszulMap t).image (chains h N) ⊔ chains h Z ⊓ chains h N) := by
    rw [← sup_inf_assoc_of_le _ (Lin.Map.image_le_iff.2 fun _ x => by simpa using m x), defect, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, ← inf_assoc,
      inf_of_le_left (b := chains h N) (inf_le_left.trans inf_le_left)]
  rw [q, q]
  congr 1
  · ext; simpa using fun x => k (m x)
  · congr 1; ext; simpa using k

end SteinbergRankThree.Picard.Modules

namespace SteinbergRankThree.Hodge

open GaussianFoundations GaussianFoundations.Galois Maass Filter Finset Picard.Modules Picard.Modules.Flat

variable {Ω : Lin} [Tensor Ω] {V : Variety Ω} {𝓕 : Family V} {h : ℕ} {κ ω : ℕ → ℝ} {s t : Ω.Map Unit Unit}

namespace Sheaf

variable (X X' : Sheaf V) {X'' : Sheaf V} {n : ℕ}

noncomputable def homs (n : ℕ) : AddSubgroup (Ω.Map Unit Unit) := (V.const.toClass.subring Unit).toAddSubgroup ⊓
  ⨅ F ∈ ([(·.source), (·.kernel), top, bot] : List (Sheaf V → _)), ⨅ x ∈ F X n, .comap (.mk' (· x) fun _ _ => rfl) (.ofClass (F X' n))

variable {X X'}

theorem mem_homs : t ∈ X.homs X' n ↔ V.const t.graph ∧ t.image (X.source n) ≤ X'.source n ∧ t.image (X.kernel n) ≤ X'.kernel n ∧
    t.image (X.top n) ≤ X'.top n ∧ t.image (X.bot n) ≤ X'.bot n := and_congr .rfl (by simp [SetLike.le_def]; rfl)

theorem one_mem_homs : 1 ∈ X.homs X n := mem_homs.2 ⟨(V.const.toClass.subring Unit).one_mem, by simp⟩

theorem mul_mem_homs (a : s ∈ X'.homs X'' n) (b : t ∈ X.homs X' n) : s * t ∈ X.homs X'' n := by
  simp only [homs, AddSubgroup.mem_inf, AddSubgroup.mem_iInf] at *
  exact ⟨Subring.mul_mem _ a.1 b.1, fun F m x k => a.2 F m _ (b.2 F m x k)⟩

theorem mem_homs_mul {R} {f : Copy V} (m : t ∈ X.homs X' n) (o : On R t.graph) (d : Disjoint R (f.sites n)) : t ∈ (X.mul f).homs (X'.mul f) n :=
  have ⟨c, a, k, b, z⟩ := mem_homs.1 m
  have l := image_le_of_off o (f.on_source n) d
  mem_homs.2 ⟨c, image_inf_le a l, (Lin.Map.image_sup ..).trans_le (sup_le_sup k (image_le_of_off o (f.on_kernel n) d)), image_inf_le b l, z⟩

theorem Maps.mem {R t} (m : X.Maps X' R t) (n) : t n ∈ X.homs X' n := mem_homs.2 ⟨m.const n, m.source n, m.kernel n, m.top n, m.bot n⟩

theorem Maps.of_mem {R t} (m : ∀ n, t n ∈ X.homs X' n ∧ On (R n) (t n).graph) : X.Maps X' R t := by
  simp only [mem_homs, forall_and] at m; constructor <;> tauto

variable (𝓕 κ ω X) in
structure Gives (N Z : ℕ → Ω.Sub Unit) : Prop where
  top (n : ℕ) : X.top n = N n
  out : ∃ M, X.Realised 𝓕 κ ω M ∧ ∀ n, X.source n ⊓ Z n = X.source n ⊓ (X.low n ⊔ M n)

end Sheaf

variable (V h) in
@[ext] structure Graded where
  term : ℕ → Sheaf V
  op : ℕ → ℕ → Fin h → Ω.Map Unit Unit
  sites : ℕ → Set Site
  sites_eq (a) : (term a).sites = sites
  const (n a c) : V.const (op n a c).graph
  on_op (n a c) : On (sites n) (op n a c).graph
  maps {a} (c) : a < h → (term a).Maps (term (a + 1)) sites (op · a c)
  acts (n) : Acts (op n) fun a => (term a).top n

namespace Graded

variable (X : Graded V h)

theorem countable (n) : (X.sites n).Countable := X.sites_eq 0 ▸ (X.term 0).countable n

theorem maps_kosMatrix (I J : Finset (Fin h)) : (X.term #J).Maps (X.term #I) X.sites fun n => kosMatrix (X.op n) I J := .of_mem fun n =>
  AddSubgroup.sum_mem (Sheaf.homs .. ⊓ ((On (X.sites n)).subring Unit).toAddSubgroup) fun c i => by
    split_ifs with e
    · subst e
      exact zsmul_mem (AddSubgroup.mem_inf.2 ⟨card_erase_add_one i ▸ (X.maps c ((card_erase_lt_of_mem i).trans_le (card_finset_fin_le I))).mem n, X.on_op ..⟩) _
    · exact zero_mem _

noncomputable def spot : Spot V (Finset (Fin h)) (Finset (Fin h)) (Finset (Fin h)) :=
  have l (I : Finset (Fin h)) := (X.sites_eq #I).le
  ⟨_, _, _, fun n => kosMatrix (X.op n), fun n => kosMatrix (X.op n), X.sites, l, l, l, X.maps_kosMatrix, X.maps_kosMatrix⟩

@[simps] def mul (f : Copy V) (o : f.Off X.sites) : Graded V h where
  term a := (X.term a).mul f
  op := X.op
  sites n := X.sites n ∪ f.sites n
  sites_eq a := funext fun n => by simp [X.sites_eq]
  const := X.const
  on_op n a c := On.mono (X.on_op n a c) Set.subset_union_left
  maps c l := (X.maps c l).mul o
  acts n := ⟨fun c m => ⟨(X.acts n).mem c m.1, image_le_of_off (X.on_op n _ c) (f.on_source n) (o.disjoint n) (Lin.Map.mem_image.2 ⟨_, m.2, rfl⟩)⟩,
    fun c d m => (X.acts n).comm c d m.1⟩

theorem spot_mul (f : Copy V) (o) : (X.mul f o).spot = X.spot.mul f o := rfl

variable (𝓕 κ) in
def Tempered : Prop := ∀ a ≤ h, 𝓕.Tempered κ (X.term a).source (X.term a).kernel

variable [Complete Ω] {Y Y' : ℕ → Sys Ω}

theorem acyclic_mul {f : Copy V} (o) : (X.mul f o).spot.Acyclic 𝓕 (κ * f.rank) Y ↔ X.spot.Acyclic 𝓕 κ (f.sys * Y) := Spot.acyclic_mul (s := X.spot) o

variable {X} in
theorem Tempered.acyclic_congr (t : X.Tempered 𝓕 κ) (e : 𝓕.Equivalent Y Y') : X.spot.Acyclic 𝓕 κ Y ↔ X.spot.Acyclic 𝓕 κ Y' :=
  Spot.acyclic_congr (by rintro (I | I | I) <;> exact t _ (card_finset_fin_le I)) e

theorem acyclic_iff [IsRich Ω] {N Z : ℕ → ℕ → Ω.Sub Unit} (g : ∀ a ≤ h, (X.term a).Gives 𝓕 κ ω (N · a) (Z · a)) (p : ∀ n, 0 < ω n) :
    X.spot.Acyclic 𝓕 κ ↔ ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, Exact (X.op n) (N n) (Z n) (ε * (ω n * κ n)) := by
  choose! M r e using fun a l => (g a l).out
  have k (I : Finset (Fin h)) := r _ (card_finset_fin_le I)
  refine (Spot.Real.acyclic_iff (s := X.spot) ⟨_, _, fun I => ⟨_, k I⟩, k, k⟩ (k ∅).tempered.pos p).trans <|
    forall₂_congr fun ε _ => eventually_congr <| .of_forall fun n => ?_
  have t (a l) := (g a l).top n
  refine .trans ?_ (⟨(·.of_eq le_rfl (fun _ _ => rfl) t fun _ _ => rfl), (·.of_eq le_rfl (fun _ _ => rfl) (t · · |>.symm) fun _ _ => rfl)⟩ :
    Exact (X.op n) (fun a => (X.term a).top n) (Z n) _ ↔ _)
  rw [exact_iff, (X.acts n).defect_congr (Z' := fun a => (X.term a).low n ⊔ M a n) fun a l x m => by
    simpa only [Lin.Sub.mem_inf, (X.term a).le n m, true_and] using SetLike.ext_iff.1 (e a l n) x,
    Spot.Real.kernelImageRank, kernelImageRank, show Lin.Map.right _ ((1 : ℕ → Ω.Map Unit Unit) n) = 1 by ext; simp, Lin.Map.image_one]
  rfl

end Graded

end SteinbergRankThree.Hodge
