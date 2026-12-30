import Gln.GaussianModel.RankTwo.FatPointMass.Hamming
import Gln.GaussianModel.RankTwo.GenericSurface.Basic

noncomputable section
namespace RankTwoForms.Mass
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Equiv Finset

structure Layout (T : Set Site) (α : Type) where
  p : α → Perm Site
  disjoint : Pairwise fun a b => Disjoint (p a '' T) (p b '' T)

variable {L : Lin} {T : Set Site} {α σ : Type}

namespace Layout
variable (P : Layout T α) {t u : Finset α} {Y : α → L.Sub Unit}

def support (t : Finset α) : Set Site := ⋃ a ∈ t, P.p a '' T

def ker [Sited L] (t : Finset α) (Y : α → L.Sub Unit) : L.Sub Unit := t.sup fun a => perm (P.p a) (Y a)

theorem countable (c : T.Countable) (t) : (P.support t).Countable := t.countable_toSet.biUnion fun _ _ => c.image _

theorem disjoint_support (d : Disjoint t u) : Disjoint (P.support t) (P.support u) := by
  simp only [support, Set.disjoint_iUnion_left, Set.disjoint_iUnion_right]
  exact fun a m b n => P.disjoint (d.forall_ne_finset n m)

theorem on_ker [Sited L] (o : ∀ a, On T (Y a)) (t) : On (P.support t) (P.ker t Y) :=
  Class.finsetSup _ fun a m => On.mono (On.image (o a) _) (Set.subset_biUnion_of_mem (u := fun a => P.p a '' T) m)

theorem ker_union [Sited L] [DecidableEq α] : P.ker (t ∪ u) Y = P.ker t Y ⊔ P.ker u Y := sup_union

theorem rk_ker [Tensor L] (o : ∀ a, On T (Y a)) (r : ∀ a, rk (Y a) = 1 / 2) (t) : rk (P.ker t Y) = 1 - (1 / 2) ^ #t := by
  rw [ker, rk_finsetSup_indep fun a _ b _ n => On.indep (On.image (o a) _) (On.image (o b) _) (P.disjoint n)]
  simp only [Emb.rk_eq, r, prod_const, sub_half]

theorem subbundle_ker₂ [World L] (b : ∀ a, Bdl (Y a)) (t) : Bdl (P.ker t Y) := Class.finsetSup _ (by simp [b])

theorem ht_ker [World L] (b : ∀ a, Bdl (Y a)) (o : ∀ a, On T (Y a)) (r : ∀ a, rk (Y a) = 1 / 2) (t) :
    ht (P.ker t Y) = 2 * (1 / 2) ^ #t * ∑ a ∈ t, ht (Y a) := by
  classical
  induction t using Finset.induction with
  | empty => simp [ker]
  | insert a t n ih =>
    rw [sum_insert n, card_insert_of_notMem n, insert_eq, ker_union, (On.indep (P.on_ker o _) (P.on_ker o _)
      (P.disjoint_support (by simpa))).ht_sup (P.subbundle_ker₂ b _) (P.subbundle_ker₂ b _), ih, P.rk_ker o r, P.rk_ker o r]
    simp only [ker, sup_singleton, ht_perm _ (b a), card_singleton]; ring

theorem sys_ker [Tensor L] {S : Members L} (P : Layout S.sites α) (m : α → Member) (t) : sys ⊤ (P.ker t fun a => S.member (m a)) = S.prod (t.val.map m) := by
  have := prod_sys (N := fun a => perm (P.p a) ⊤) P.disjoint (fun _ => by sites) (fun a => On.image (S.on_member (m a)) _) t
  simp only [sys_perm] at this
  simpa [Members.prod, Members.sys, ker] using this.symm

end Layout

theorem exists_layout [Finite σ] (c : T.Countable) (s : σ → Multiset Member) : ∃ (α : Type) (_ : Fintype α) (_ : Layout T α) (m : α → Member)
    (u : σ → Finset α), (Pairwise fun i j => Disjoint (u i) (u j)) ∧ ∀ i, (u i).val.map m = s i := by
  classical
  have := Fintype.ofFinite σ
  obtain ⟨p, h, -⟩ := exists_copies (Σ i, s i) Set.countable_empty c c (Set.empty_disjoint _)
  refine ⟨_, inferInstance, ⟨p, h.pairwise⟩, (·.2), fun i => univ.map (.sigmaMk i), fun i j n => ?_, fun i => ?_⟩
  · simp only [disjoint_left, Finset.mem_map]
    rintro _ ⟨a, -, rfl⟩ ⟨b, -, e⟩; exact n (congrArg Sigma.fst e).symm
  · rw [map_val, Multiset.map_map]; exact Multiset.map_univ_coe _

theorem exists_perm_factors [Sited L] [Countable σ] {X Y : σ → L.Sub Unit} {S T : σ → Set Site} (d : Pairwise fun i j => Disjoint (S i) (S j))
    (d' : Pairwise fun i j => Disjoint (T i) (T j)) (x : ∀ i, On (S i) (X i)) (y : ∀ i, On (T i) (Y i)) (e : ∀ i, sys ⊤ (X i) = sys ⊤ (Y i)) :
    ∃ k, ∀ i, perm k (X i) = Y i := by
  choose g _ e using fun i => sys_eq_iff.1 (e i)
  choose U l c o using fun i => On.exists_countable (On.inter (x i) (on_perm.1 (e i ▸ y i)))
  simp only [Set.subset_inter_iff, ← Set.image_subset_iff] at l
  obtain ⟨k, h⟩ := Site.exists_glue c g (fun i j n => (d n).mono (l i).1 (l j).1) fun i j n => (d' n).mono (l i).2 (l j).2
  exact ⟨k, fun i => (On.congr (o i) (h i)).trans (e i)⟩

end RankTwoForms.Mass
