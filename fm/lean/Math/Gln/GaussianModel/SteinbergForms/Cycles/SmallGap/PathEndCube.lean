import Gln.GaussianModel.SteinbergForms.Cycles.DistributiveDiagonals
import Gln.GaussianModel.SteinbergForms.Cycles.Splitting.SmallCokernel
import Gln.GaussianModel.SteinbergForms.Cycles.Splitting.LeafAxioms

noncomputable section
namespace SteinbergForms.Cycle.Small.Far
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset Split
open Minors.Modules (hang on_hang on_D Plain Cuts Factors)

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P ι J : Type} [MulAction G P] [Fintype ι] [Fintype J] [DecidableEq J] {S : Variety Ω G P}
  [S.Smooth] {F : S.Ground} {R U : Set Site} {v ε : ℝ} {T M : Stop Ω G P ι} {l : List (Stop Ω G P ι)} {X : Ω.Sub Unit} {L : Leaves Ω G P J ι}

set_option linter.unusedSectionVars false

@[simp] def chain : Stop Ω G P ι → List (Stop Ω G P ι) → Ω.Sub Unit
  | _, [] => ⊥
  | T, M :: l => hang M.toTuple T.toTuple T.cell ⊔ chain M l

theorem chain_snoc : chain T (l ++ [M]) = chain T l ⊔ hang M.toTuple (l.getLastD T).toTuple (l.getLastD T).cell := by
  induction l generalizing T with
  | nil => simp
  | cons N l i => rw [List.cons_append, chain, i, List.getLastD_cons, chain, sup_assoc]

theorem on_chain : On (sitesOf (T :: l)) (chain T l) := by
  induction l generalizing T with
  | nil => exact Class.bot _
  | cons N l i => exact Class.sup _ (on_hang (fun _ m => .inr (.inl m)) fun _ => .inl) (On.inr i)

theorem rel_le_chain (Z : Term Ω G P ι Unit) : (Z.along l).rel ≤ Z.rel ⊔ chain Z.toStop l := by
  induction l generalizing Z with
  | nil => simp
  | cons N l i =>
    rw [chain, ← sup_assoc]
    exact (i _).trans (sup_le_sup_right (sup_le_sup inf_le_left (inf_le_of_right_le (by rw [pow_unit]; exact sup_mono_fun (by simp)))) _)

theorem chain_le : chain T l ≤ X ↔ ∀ (j : Fin l.length) i,
    (((T :: l).get j.succ).frame i).D (((T :: l).get j.castSucc).frame i) (((T :: l).get j.castSucc).cell i) ≤ X := by
  induction l generalizing T with
  | nil => simp
  | cons N l i => rw [chain, _root_.sup_le_iff, i]; exact .trans (by simp [hang]) (Fin.forall_fin_succ (n := l.length)).symm

def tuple (p : IsPath F v U (T :: l)) : Tuple Ω G P (Fin (l.length + 1) × ι) := ⟨fun x => ((T :: l).get x.1).frame x.2, fun ⟨j, a⟩ ⟨k, b⟩ n => by
  obtain rfl | e := eq_or_ne j k
  · exact Tuple.disjoint _ (by simpa using n)
  exact Disjoint.mono (Tuple.subset_sites ..) (Tuple.subset_sites ..)
    (e.lt_or_gt.elim (List.pairwise_iff_get.1 p.pairwise.2 _ _) fun h => (List.pairwise_iff_get.1 p.pairwise.2 _ _ h).symm)⟩

theorem space_tuple (p : IsPath F v U (T :: l)) : (tuple p).space = spaces (T :: l) := eq_of_forall_le_iff fun X => by
  rw [le_spaces, List.forall_mem_iff_get]; simp only [Prod.forall, Tuple.le_space]; rfl

theorem sites_tuple (p : IsPath F v U (T :: l)) (x) : ((tuple p).frame x).sites ⊆ sitesOf (T :: l) :=
  have {M : Stop Ω G P ι} {l} (m : M ∈ l) : M.sites ⊆ sitesOf l := by induction m with | head => simp | tail _ _ i => exact fun _ m => .inr (i m)
  (((T :: l).get x.1).subset_sites x.2).trans (this (List.get_mem ..))

theorem inf_chain (p : IsPath F v U (T :: l)) (x : On R X) (d : Disjoint R (sitesOf (T :: l))) (m : M ∈ T :: l) {B : J → Tuple Ω G P ι} {s : Finset J}
    (off : ∀ j ∈ s, Disjoint (R ∪ sitesOf (T :: l)) (B j).sites) (α : J → ι → Cell G) : letI W := s.sup fun j => hang M.toTuple (B j) (α j)
    X ⊓ spaces (T :: l) ⊓ (chain T l ⊔ W) ≤ ((Term.mk T X ⊥).along l).rel ⊔ W := by
  let K : Factors Ω (Option _) := ⟨Option.elim' X fun x => ((tuple p).frame x).space, Option.elim' R fun x => ((tuple p).frame x).sites,
    Option.rec x fun _ => Frame.on_space _, by
      rintro (_ | a) (_ | b) n
      exacts [(n rfl).elim, d.mono_right (sites_tuple p b), d.symm.mono_left (sites_tuple p a), (tuple p).disjoint (by simpa using n)]⟩
  let ok (A : Frame Ω G P) := ∀ k, K.space k = A.space ∨ Disjoint (K.sites k) A.sites
  have plain {A B} (a : ok A) (b : ok B) (ψ) : Plain K (A.D B ψ) := .of fun k => (a k).elim (fun e => .inl (e ▸ Frame.D_le_left ..)) fun a =>
    (b k).imp (fun e : K.space k = B.space => e ▸ Frame.D_le_right ..) fun b => on_D a.subset_compl_left b.subset_compl_left
  have all : ∀ M ∈ T :: l, ∀ i, ok (M.frame i) := List.forall_mem_iff_get.2 fun j i => Option.rec (.inr (d.mono_right (sites_tuple p (j, i)))) fun k =>
    (eq_or_ne k (j, i)).imp (by rintro rfl; rfl) fun n => (tuple p).disjoint (i := k) (j := (j, i)) n
  have cuts : Cuts K (X ⊓ spaces (T :: l)) := space_tuple p ▸ (Cuts.frame K none).inf (.finsetInf fun k _ => .frame K (some k))
  have key {N} (c : Cuts K N) (l) (Z : Term Ω G P ι Unit) (all : ∀ M ∈ Z.toStop :: l, ∀ i, ok (M.frame i)) (le : N ≤ Z.top ⊓ spaces l) :
      Plain K (chain Z.toStop l) ∧ N ⊓ Z.rel ≤ (Z.along l).rel ∧ N ⊓ chain Z.toStop l ≤ (Z.along l).rel := by
    induction l generalizing Z with
    | nil => exact ⟨.of fun _ => .inl bot_le, by simp⟩
    | cons M l i =>
      rw [spaces_cons, ← inf_assoc] at le
      obtain ⟨q, a, b⟩ := i (Z.hang M) (fun _ m => all _ (.tail _ m)) (by rwa [Term.hang_top, pow_unit])
      replace le := le.trans inf_le_left
      have h : Plain K (hang M.toTuple Z.toTuple Z.cell) ∧ N ⊓ hang M.toTuple Z.toTuple Z.cell ≤ Z.edgeDiagonal M.toTuple id 1 :=
        sup_induction (p := fun D => Plain K D ∧ N ⊓ D ≤ _) ⟨.of fun _ => .inl bot_le, by simp⟩
          (fun _ x _ y => ⟨x.1.sup y.1, ((c x.1).2 y.1).trans_le (sup_le x.2 y.2)⟩) fun k m => ⟨plain (all M (by simp) k) (all _ (by simp) k) _,
            le_sup_of_le m (inf_le_inf (le.trans (inf_le_inf_right _ (by simp [Term.top]))) (by simp))⟩
      rw [Term.hang_rel, Term.null, pow_unit, pow_unit] at a
      exact ⟨h.1.sup q, a.trans' (le_inf inf_le_left (le_sup_of_le_left fun _ m => ⟨m.2, (le m.1).2⟩)),
        ((c h.1).2 q).trans_le (sup_le (a.trans' (le_inf inf_le_left (le_sup_of_le_right fun _ m => ⟨(le m.1).1, h.2 m⟩))) b)⟩
  obtain ⟨q, -, b⟩ := key cuts l ⟨T, X, ⊥⟩ all (by simp [Term.top, inf_assoc])
  refine ((cuts q).2 (.finsetSup fun j n => .finsetSup fun i _ => plain (all M m i) (fun k => .inr ((off j n).mono ?_ (Tuple.subset_sites ..))) _)).trans_le
    (sup_le_sup b inf_le_right)
  cases k; exacts [fun _ => .inl, fun _ m => .inr (sites_tuple p _ m)]

theorem isForest (p : IsPath F v U (T :: l)) (r : sitesOf (T :: l) ⊆ R) :
    IsForest S S.ground (l.getLastD T).frame (spaces (T :: l)) (chain T l) R (Fintype.card (Fin (l.length + 1) × ι)) v := by
  classical
  have s (j) := (p.pairwise.1 _ ((T :: l).get_mem j)).1
  let W : Forest G (Fin (l.length + 1) × ι) (Fin l.length × ι) := ⟨Prod.map .succ id, Prod.map .castSucc id, fun e => ((T :: l).get e.1.castSucc).cell e.2,
    (Fin.castSucc_injective _).prodMap Function.injective_id, fun x => l.length - x.1, fun e => by simp; omega⟩
  have load (x a) {k : ℕ} (h : #{e | W.tip e = x} ≤ k) : S.bound * W.load x a ≤ (1 + k) • (1 / 2) := by
    have c : #{e | W.src e = x ∨ W.tip e = x} ≤ 1 + k := by
      rw [filter_or]; exact (card_union_le ..).trans (add_le_add (card_le_one.2 fun e m f k =>
        ((Fin.succ_injective _).prodMap Function.injective_id) ((mem_filter.1 m).2.trans (mem_filter.1 k).2.symm)) h)
    simp only [Forest.load, Finset.sum_apply, mul_sum]
    exact (sum_le_card_nsmul _ _ (1 / 2) fun e _ => by linarith [(s e.1.castSucc).peak e.2 a]).trans (nsmul_le_nsmul_left (by simp) (by convert c))
  refine ⟨_, _, inferInstance, inferInstance, W, (tuple p).frame, ⟨⟨fun x => F.subset ((s _).mem _), (tuple p).disjoint⟩,
    fun e => ⟨1, 1, .inl fun _ m => by simpa using (s _).small _ m⟩, fun x a => le_trans ?_ ((s x.1).width x.2 a).1⟩, le_rfl,
    fun x => ⟨F.subset ((s _).mem _), (sites_tuple p x).trans r, fun a => ((s _).width _ a).2⟩,
    fun i => ⟨(.last _, i), ?_, fun a => lt_of_lt_of_le ?_ ((s _).width i a).1⟩, (space_tuple p).symm, eq_of_forall_ge_iff fun X => ?_⟩
  · exact (load x a (card_le_one.2 fun e m f k => W.injective ((mem_filter.1 m).2.trans (mem_filter.1 k).2.symm))).trans (by norm_num)
  · rw [← List.getLast_eq_getLastD (by simp), List.getLast_eq_getElem]; rfl
  · exact (load _ a (k := 0) (by simp [W])).trans_lt (by norm_num)
  · simp only [chain_le, Finset.sup_le_iff, mem_univ, true_imp_iff, Prod.forall]; rfl

theorem picks_neBot (o : L.Off F U) : (L.picks F.const).NeBot := by
  have small (i) : ∀ᶠ α in thins G J ι, 2 * L.jets α i ≤ rk (L.range i) :=
    ((tendsto_finsetProd (L.marks i) fun k _ => (Cell.tendsto_area_thin.comp (tendsto_thins i k)).const_mul (L.frame i k).unit).const_mul 2).eventually_le_const
      (by simpa [(o.nonempty i).ne_empty] using (rk_nonneg _).lt_of_ne' (by simpa using (o.range i).2.2.2))
  refine ⟨fun h => ?_⟩
  simp only [← eventually_false_iff_eq_bot] at h
  rw [Leaves.picks, eventually_bind] at h
  obtain ⟨α, h, small⟩ := (h.and (eventually_all.2 small)).exists
  obtain ⟨p, a, q, b, h⟩ := eventually_prod_iff.1 (eventually_inf_principal.1 (eventually_map.1 h))
  have pos (i) : 0 ≤ L.jets α i := prod_nonneg fun _ _ => mul_nonneg (Frame.unit_pos _).le (Cell.area_nonneg _)
  obtain ⟨x, y, i, j, k⟩ := exists_flags F.rich (U := L.sites) (fun _ => (Finset.countable_toSet _).biUnion fun _ _ => Frame.countable _)
    (fun _ _ => o.pairwise) (fun i => (o.range i).imp_right (·.1)) (fun i => ⟨pos i, by linarith [pos i], small i⟩) a b
  exact h i j k

end SteinbergForms.Cycle.Small.Far
