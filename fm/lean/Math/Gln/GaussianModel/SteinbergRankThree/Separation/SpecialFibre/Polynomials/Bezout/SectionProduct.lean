import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Polynomials.Bezout.IndependentSubspaces

noncomputable section
namespace SteinbergRankThree.Separation.Polynomials
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Finset

variable [Datum] {K : Lin} [Tensor K] {ι I : Type}

variable (K ι I) in
structure Product where
  jets : ι → Jets K
  side : I → ι
  sites : I → Set Site
  M : I → K.Map Unit Unit
  X : I → K.Sub Unit
  degree : I → ℝ
  nonneg (i) : 0 ≤ degree i
  apart_jets : Pairwise fun k l => Disjoint (jets k).sites (jets l).sites
  apart : Pairwise fun i j => Disjoint (sites i) (sites j)
  off (i k) : Disjoint (sites i) (jets k).sites
  on_M (i) : (On (sites i ∪ (jets (side i)).sites)).HasMap (M i)
  on_X (i) : On (sites i) (X i)
  poly (i) : (jets (side i)).IsPoly (degree i) (M i)

namespace Product
variable (P : Product K ι I) {J : Finset I} {i : I} {S : Set Site} {Z : K.Sub Unit} {w t : ℝ}

def base : Set Site := ⋃ k, (P.jets k).sites

theorem subset_base (k) : (P.jets k).sites ⊆ P.base := Set.subset_iUnion (fun k => (P.jets k).sites) k

theorem base_subset (i) : P.base ⊆ (P.sites i)ᶜ := Set.iUnion_subset fun k => (P.off i k).subset_compl_left

theorem sites_subset (n : i ∉ J) : ∀ j ∈ J, P.sites j ⊆ (P.sites i)ᶜ := fun _ m => (P.apart (ne_of_mem_of_not_mem m n)).subset_compl_right

theorem isPoly (i k) : (P.jets k).IsPoly (P.degree i) (P.M i) := by
  obtain rfl | n := eq_or_ne (P.side i) k
  · exact P.poly i
  · exact (Jets.isPoly_const (On.compl (P.on_M i) ((P.off i k).union_left (P.apart_jets n)).symm)).mono (P.nonneg i)

theorem commute : Pairwise fun i j => Commute (P.M i) (P.M j) := fun i j n =>
  (P.poly i).commute (P.isPoly j _) (On.indepOver (P.on_M i) (P.on_M j) fun _ ⟨a, b⟩ =>
    a.resolve_left (Set.disjoint_right.1 ((P.apart n).union_right (P.off i _)) b))

def prod (J : Finset I) : K.Map Unit Unit := J.noncommProd P.M (P.commute.set_pairwise _)

def out (J : Finset I) (Z : K.Sub Unit) : K.Sub Unit := (P.prod J).image (J.inf P.X ⊓ Z)

@[simp] theorem out_empty : P.out ∅ Z = Z := by simp [out, prod]

theorem on_prod (b : P.base ⊆ S) (h : ∀ i ∈ J, P.sites i ⊆ S) : (On S).HasMap (P.prod J) :=
  noncommProd_induction _ _ _ (On S).HasMap (fun _ _ => .comp) .one fun i m => On.mono (P.on_M i) (Set.union_subset (h i m) ((P.subset_base _).trans b))

theorem on_source (z : On P.base Z) (b : P.base ⊆ S) (h : ∀ i ∈ J, P.sites i ⊆ S) : On S (J.inf P.X ⊓ Z) :=
  (On S).inf ((On S).finsetInf fun i m => On.mono (P.on_X i) (h i m)) (On.mono z b)

theorem on_out (z : On P.base Z) (b : P.base ⊆ S) (h : ∀ i ∈ J, P.sites i ⊆ S) : On S (P.out J Z) := (P.on_prod b h).image (P.on_source z b h)

theorem indep_out (z : On P.base Z) (n : i ∉ J) : Indep (P.X i) (P.out J Z) := On.indep_compl (P.on_X i) (P.on_out z (P.base_subset i) (P.sites_subset n))

variable [DecidableEq I]

theorem out_insert (z : On P.base Z) (n : i ∉ J) : P.out (insert i J) Z = (P.M i).image (P.X i ⊓ P.out J Z) := by
  have b := P.base_subset i; have s := P.sites_subset n
  rw [out, prod, noncommProd_insert_of_notMem _ _ _ _ n, Lin.Map.mul_eq_comp, Lin.Map.image_comp, inf_insert, inf_assoc, inf_comm, inf_comm (P.X i)]
  exact congrArg _ (image_inf_of_indep (On.indep_compl (P.on_X i) (P.on_prod b s)).symm (On.indep_compl (P.on_X i) (P.on_source z b s)).symm)

variable [Fintype ι]

def box (c : ι → Set Addr) (t : ℝ) : K.Sub Unit := univ.inf fun k => (P.jets k).sub (c k) t

def null (w : ℝ) : K.Sub Unit := univ.sup fun k => (P.jets k).null w

omit [DecidableEq I] in
theorem on_box (c t) : On P.base (P.box c t) := (On _).finsetInf fun k _ => On.mono ((P.jets k).on_sub ..) (P.subset_base k)

omit [DecidableEq I] in
theorem on_null (w) : On P.base (P.null w) := (On _).finsetSup fun k _ => On.mono ((P.jets k).on_null _) (P.subset_base k)

theorem out_anti (c t) : Antitone fun J => P.out J (P.box c t) := antitone_iff_forall_insert_le.2 fun J i n => by
  rw [out, prod, noncommProd_insert_of_notMem' _ _ _ _ n, Lin.Map.mul_eq_comp, Lin.Map.image_comp]
  refine Lin.Map.image_mono _ (Lin.Map.image_le_iff.2 fun x m => ?_)
  simp only [box, Lin.Sub.mem_inf, mem_finsetInf, Lin.Map.mem_preimage] at m ⊢
  exact ⟨fun j h => apply_mem_of_indep (On.indep (P.on_M i) (P.on_X j) ((P.apart (by grind)).union_left (P.off j _).symm)) (m.1 j (mem_insert_of_mem h)),
    fun k h => (P.isPoly i k).sub (m.2 k h)⟩

theorem out_le (J c t) : P.out J (P.box c t) ≤ P.box c t := by simpa using P.out_anti c t J.empty_subset

theorem rk_out {c : ι → Set Addr} (inj : ∀ i, ∀ x ∈ P.X i, x ∈ P.box c t → P.M i x = 0 → x = 0) (J) :
    rk (P.out J (P.box c t)) = (∏ i ∈ J, rk (P.X i)) * rk (P.box c t) := by
  induction J using Finset.induction with
  | empty => simp
  | insert i J n ih =>
    have : P.X i ⊓ P.out J (P.box c t) ⊓ (P.M i).ker = ⊥ := le_bot_iff.1 fun x ⟨⟨a, b⟩, z⟩ => inj i x a (P.out_le _ _ _ b) (Lin.Map.mem_preimage.1 z)
    rw [P.out_insert (P.on_box ..) n, Lin.Map.rk_image, excess_eq_rank_sub_rank_inf₂, this, (P.indep_out (P.on_box ..) n).rk_inf, ih, prod_insert n]
    simp [mul_assoc]

theorem excess_out_null_le_prod_mul (p : 0 < w) (J) : exc (P.out J ⊤) (P.null w) ≤ (∏ i ∈ J, rk (P.X i)) * exc ⊤ (P.null (w + ∑ i ∈ J, P.degree i)) := by
  induction J using Finset.induction generalizing w with
  | empty => simp
  | insert i J n ih =>
    have a : (P.M i).image (P.X i ⊓ P.null (w + P.degree i)) ≤ P.null w := Lin.Map.image_le_iff.2 <| inf_le_right.trans <| Finset.sup_le fun k m x h =>
      Lin.Map.mem_preimage.2 (le_sup (f := fun k => (P.jets k).null w) m ((P.isPoly i k).null p h))
    have b := exc_inf_pow_eq_rk_mul (P.indep_out (On _).top n) (On.indep_compl (P.on_X i) (On.mono (P.on_null (w + P.degree i)) (P.base_subset i)))
    simp only [pow_unit] at b
    have : 0 ≤ rk (P.X i) := by simp
    grw [P.out_insert (On _).top n, ← a, Lin.Map.excess_image_le₄, b, ih (add_pos_of_pos_of_nonneg p (P.nonneg i)), prod_insert n, sum_insert n, mul_assoc, add_assoc]

theorem out_le_sup {c : ι → Set Addr} {k} {s : I → ℝ} {A : I → K.Sub Unit} (a : ∀ i, On (P.sites i) (A i))
    (h : ∀ i ∈ J, (P.jets k).Takes (P.M i) (c k) (s i) ⊤ (A i)) : P.out J (P.box c t) ≤ J.sup A ⊔ (P.jets k).sub (c k) (t - ∑ i ∈ J, s i) := by
  induction J using Finset.induction with
  | empty => simpa [box] using inf_le (f := fun k => (P.jets k).sub (c k) t) (mem_univ k)
  | insert i J n ih =>
    rw [forall_mem_insert] at h
    grw [P.out_insert (P.on_box ..) n, Lin.Map.image_le_iff, inf_le_right, ih h.2, sup_insert, sum_insert n]
    refine sup_le (fun x m => Lin.Map.mem_preimage.2 ?_) fun x m => Lin.Map.mem_preimage.2 ?_
    · exact (le_sup_of_le_left le_sup_right : J.sup A ≤ _) <| apply_mem_of_indep (Indep.finsetSup fun j m =>
        On.indep (a j) (P.on_M i) ((P.apart (by grind)).union_right (P.off j _))).symm m
    · exact sup_le_sup (inf_le_left.trans le_sup_left) ((P.jets k).sub_mono subset_rfl (by linarith)) (h.1 _ subset_rfl _ x trivial m)

theorem out_le_of_small [Nonempty ι] {c W : Set Addr} (cpt : IsCompact (closure c)) (w : W ∈ nhds 0) {u : ι → Addr} {O : K.Sub Unit}
    (h : ∀ v : ι → Addr, (∀ k, v k ∈ c) → P.out J (P.box (fun k => about W (u k + v k)) t) ≤ O) : P.out J (P.box (fun k => about c (u k)) t) ≤ O := by
  classical
  obtain ⟨n, d, v, rfl, -, near⟩ := exists_pieces cpt w
  have e k : (P.jets k).sub (about (⋃ p, d p) (u k)) t = univ.sup fun p => (P.jets k).sub (about (d p) (u k)) t := by
    rw [← Jets.sub_biUnion]; congr; ext; simp
  have l : P.box (fun k => about (⋃ p, d p) (u k)) t ≤ univ.sup fun p : ι → Fin n => P.box (fun k => about (d (p k)) (u k)) t := by
    simp only [box, e]
    cases isEmpty_or_nonempty (Fin n)
    · simp [inf_const univ_nonempty]
    · exact finsetInf_sup_le P.apart_jets (fun k _ => (P.jets k).on_sub ..) _
  have := inf_pow_finsetSup (X := J.inf P.X) (s := univ) (Q := fun p : ι → Fin n => P.box (fun k => about (d (p k)) (u k)) t) fun _ _ =>
    Indep.finsetInf fun i _ => On.indep_compl (P.on_X i) (On.mono (P.on_box ..) (P.base_subset i))
  simp only [pow_unit] at this
  grw [out, l, this, Lin.Map.image_le_iff]
  refine Finset.sup_le fun p _ => le_trans (inf_le_inf_left _ (inf_mono_fun fun k _ => (P.jets k).sub_mono (fun x m => ?_) le_rfl))
    (Lin.Map.image_le_iff.1 (h (fun k => v (p k)) fun k => Set.mem_iUnion.2 ⟨_, (near _).1⟩))
  simpa [sub_sub] using (near (p k)).2 _ (near _).1 m

end Product
end SteinbergRankThree.Separation.Polynomials
