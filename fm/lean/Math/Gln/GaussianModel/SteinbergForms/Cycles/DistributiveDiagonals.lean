import Gln.GaussianModel.SteinbergForms.Cycles.BundleApproximation.PathResolution
import Gln.GaussianModel.SteinbergForms.Cycles.ScalarProperties

noncomputable section
namespace SteinbergForms.Cycle
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Finset SteinbergForms.Frame
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P ι n V E : Type} [MulAction G P] [Fintype ι] [Finite n] [Fintype V] [Fintype E]
  {S : Variety Ω G P} {F : S.Ground} {U : Set Site} {T : Stop Ω G P ι} {l : List (Stop Ω G P ι)} {v : ℝ}
set_option linter.unusedSectionVars false

theorem Distributes.mono {α : Type} [Lattice α] {s t : Set α} (h : Distributes t) (l : s ⊆ t) : Distributes s := h.imp fun _ => And.imp_left l.trans

theorem Distributes.inf {s : Set (Ω.Sub Unit)} (h : Distributes s) (o : ∀ Q ∈ s, On U Q) {X : Ω.Sub n} (x : On Uᶜ X) :
    Distributes ((X ⊓ ·.pow n) '' s) := by
  obtain ⟨L, m, d⟩ := h
  have e {a b} (p : On U a) (q : On U b) := inf_pow_sup (On.indep_compl p x).symm (On.indep_compl q x).symm
  have f (a b : Ω.Sub Unit) : X ⊓ (a ⊓ b).pow n = X ⊓ a.pow n ⊓ (X ⊓ b.pow n) := by rw [pow_inf', inf_inf_distrib_left]
  refine ⟨⟨(X ⊓ ·.pow n) '' {Q | Q ∈ L ∧ On U Q}, ?_, ?_⟩, Set.image_mono fun Q k => ⟨m k, o Q k⟩, ?_⟩
  · rintro _ ⟨a, p, rfl⟩ _ ⟨b, q, rfl⟩; exact ⟨_, ⟨L.sup_mem p.1 q.1, Class.sup _ p.2 q.2⟩, e p.2 q.2⟩
  · rintro _ ⟨a, p, rfl⟩ _ ⟨b, q, rfl⟩; exact ⟨_, ⟨L.inf_mem p.1 q.1, Class.inf _ p.2 q.2⟩, f a b⟩
  · rintro _ ⟨a, p, rfl⟩ _ ⟨b, q, rfl⟩ _ ⟨c, r, rfl⟩
    dsimp only; rw [← e q.2 r.2, ← f, d a p.1 b q.1 c r.1, e (Class.inf _ p.2 q.2) (Class.inf _ p.2 r.2), f, f]

theorem IsPath.pairwise (p : IsPath F v U l) : (∀ T ∈ l, T.IsSlim F v ∧ Disjoint U T.sites) ∧ l.Pairwise fun T T' => Disjoint T.sites T'.sites := by
  induction l generalizing U with
  | nil => simp
  | cons T l i => have h := i p.2.2; simp_all [p.1, p.2.1]

theorem le_spaces {X} : X ≤ spaces l ↔ ∀ T ∈ l, X ≤ T.space := by induction l <;> simp [*]

theorem exists_of_mem_edges {D} (m : D ∈ edges T l) : ∃ j : Fin l.length, D = ((T :: l).get j.castSucc).edgeDiagonal ((T :: l).get j.succ).toTuple id 1 := by
  induction l generalizing T with
  | nil => simp at m
  | cons T' l i => exact (List.mem_cons.1 m).elim (⟨0, ·⟩) fun m => have ⟨j, e⟩ := i m; ⟨j.succ, e⟩

variable [IsRich Ω] [S.Smooth]

theorem _root_.SteinbergForms.Forest.Wide.distributes {W : Forest G V E} {T : V → Frame Ω G P} (w : W.Wide S.toFrames T) :
    Distributes (insert ⊥ (insert (joint T) (Set.range fun e => joint T ⊓ W.diag T e (W.cell e)))) := by
  classical
  let f (s : Finset {c // c ≤ W.cell}) := s.sup fun c => W.monomial T c.1
  let j (p : {c // c ≤ W.cell} × {c // c ≤ W.cell}) : {c // c ≤ W.cell} := ⟨p.1 ⊔ p.2, sup_le p.1.2 p.2.2⟩
  have anti {c c'} (l : c ≤ c') : W.monomial T c' ≤ W.monomial T c := inf_le_inf_left _ (inf_mono_fun fun e _ => D_anti _ _ (l e))
  have m (s t) : f s ⊓ f t = f ((s ×ˢ t).image j) := by
    simp only [f, sup_image]
    refine le_antisymm ?_ (Finset.sup_le fun p m => le_inf (le_sup_of_le (mem_product.1 m).1 (anti le_sup_left)) (le_sup_of_le (mem_product.1 m).2 (anti le_sup_right)))
    rw [← sup_attach s, ← sup_attach t]
    exact (S.scalars.distrib (c := fun c : s => c.1.1) (c' := fun c : t => c.1.1) w (·.1.2) (·.1.2)).trans
      (Finset.sup_le fun p _ => le_sup_of_le (mk_mem_product p.1.2 p.2.2) le_rfl)
  have u (s t) : f s ⊔ f t = f (s ∪ t) := sup_union.symm
  have z (e) : joint T ≤ W.diag T e 0 := (le_inf (inf_le (mem_univ _)) (inf_le (mem_univ _))).trans (D_zero ..).ge
  refine ⟨⟨Set.range f, ?_, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩; exact ⟨_, (u s t).symm⟩
  · rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩; exact ⟨_, (m s t).symm⟩
  · rintro _ (rfl | rfl | ⟨e, rfl⟩)
    · exact ⟨∅, rfl⟩
    · exact ⟨{⟨0, fun _ => Cell.zero_le _⟩}, by simp only [f, sup_singleton, Forest.monomial]; exact inf_eq_left.2 (Finset.le_inf fun e _ => z e)⟩
    refine ⟨{⟨Pi.single e (W.cell e), update_le_iff.2 (by simp)⟩}, ?_⟩
    simp only [f, sup_singleton, Forest.monomial]
    refine le_antisymm (inf_le_inf_left _ (inf_le_of_le (mem_univ e) (by simp))) (le_inf inf_le_left (Finset.le_inf fun k _ => ?_))
    obtain rfl | n := eq_or_ne k e
    exacts [by simp, inf_le_of_left_le (by simpa only [Pi.single_eq_of_ne n] using z k)]
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _ ⟨c, rfl⟩; simp only [m, u, product_union, image_union]

theorem IsPath.distributes (p : IsPath F v U (T :: l)) : Distributes ((spaces (T :: l) ⊓ ·) '' {D | D ∈ ⊥ :: edges T l}) := by
  have s (j) := (p.pairwise.1 _ ((T :: l).get_mem j)).1
  have d {j k} (n : j ≠ k) : Disjoint ((T :: l).get j).sites ((T :: l).get k).sites :=
    n.lt_or_gt.elim (List.pairwise_iff_get.1 p.pairwise.2 _ _) fun h => (List.pairwise_iff_get.1 p.pairwise.2 _ _ h).symm
  let A (x : Fin (l.length + 1) × ι) := ((T :: l).get x.1).frame x.2
  let W : Forest G (Fin (l.length + 1) × ι) (Fin l.length × ι) := ⟨Prod.map .succ id, Prod.map .castSucc id, fun e => ((T :: l).get e.1.castSucc).cell e.2,
    (Fin.castSucc_injective _).prodMap Function.injective_id, fun x => l.length - x.1, fun e => by simp; omega⟩
  have fam : S.IsFamily A := ⟨fun x => F.subset ((s _).mem _), fun ⟨j, a⟩ ⟨k, b⟩ n => by
    obtain rfl | e := eq_or_ne j k
    exacts [Tuple.disjoint _ (by simpa using n), (d e).mono (Tuple.subset_sites ..) (Tuple.subset_sites ..)]⟩
  have w : W.Wide S.toFrames A := ⟨fam, fun e => ⟨1, 1, .inl fun _ m => by simpa using (s _).small _ m⟩, fun x a => by
    classical
    have c : #{e | W.src e = x ∨ W.tip e = x} ≤ 1 + 1 := by
      rw [filter_or]; refine (card_union_le ..).trans (add_le_add ?_ ?_) <;> refine card_le_one.2 fun e m f k => ?_
      exacts [((Fin.succ_injective _).prodMap Function.injective_id) ((mem_filter.1 m).2.trans (mem_filter.1 k).2.symm),
        W.injective ((mem_filter.1 m).2.trans (mem_filter.1 k).2.symm)]
    refine le_trans ?_ ((s x.1).width x.2 a).1
    simp only [Forest.load, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, mul_sum]
    refine (sum_le_card_nsmul _ _ (1 / 2) fun e _ => by linarith [(s e.1.castSucc).peak e.2 a]).trans ((nsmul_le_nsmul_left (by simp) (by convert c)).trans (by norm_num))⟩
  have e : joint A = spaces (T :: l) := eq_of_forall_le_iff fun X => by
    rw [le_spaces, List.forall_mem_iff_get]; simp only [joint, Finset.le_inf_iff, mem_univ, true_imp_iff, Prod.forall, Tuple.le_space]; rfl
  obtain ⟨L, m, h⟩ := w.distributes
  refine ⟨L, Set.image_subset_iff.2 fun D k => ?_, h⟩
  obtain rfl | k := List.mem_cons.1 k
  · simpa using m (.inl rfl)
  obtain ⟨j, rfl⟩ := exists_of_mem_edges k
  set B := (T :: l).get j.castSucc; set C := (T :: l).get j.succ
  obtain ⟨R, o, r⟩ : ∃ R, On (B.sites ∪ C.sites)ᶜ R ∧ spaces (T :: l) = R ⊓ (B.space ⊓ C.space) := by
    refine ⟨({j.castSucc, j.succ}ᶜ : Finset (Fin (l.length + 1))).inf fun k => ((T :: l).get k).space, Class.finsetInf _ fun k m => ?_, ?_⟩
    · simp only [mem_compl, mem_insert, mem_singleton, not_or] at m
      exact On.mono (Tuple.on_space _) ((d m.1).union_right (d m.2)).subset_compl_right
    · refine eq_of_forall_le_iff fun X => ?_
      rw [le_spaces, List.forall_mem_iff_get]; simp only [_root_.le_inf_iff, Finset.le_inf_iff, mem_compl, mem_insert, mem_singleton, B, C]; grind
  change _ ⊓ _ ∈ L
  rw [r, inf_assoc, inf_eq_right.2 (B.diagonalSum_le_inf ..), inf_comm, Stop.edgeDiagonal]; simp only [Pi.one_apply, inv_one, translate_one, id]
  rw [finsetSup_inf fun i => On.indep_compl (Class.inf _
    (Class.inf _ (On.inl B.on_space) (On.inr C.on_space)) (On.mono (on_D ..) (Set.union_subset ((C.subset_sites _).trans Set.subset_union_right)
      ((B.subset_sites _).trans Set.subset_union_left)))) o]
  refine sup_induction (m (.inl rfl)) (fun _ a _ => L.sup_mem a) fun i _ => m (.inr (.inr ⟨(j, i), ?_⟩))
  simp only [e, r]; rw [inf_comm _ R, inf_assoc R]; rfl

theorem pathsAreFlat : PathsAreFlat ι F := fun Y U v y s e v' l p => by
  have q := (p.anti (V := ∅ ∪ Y.sites) (by simpa using y.sites)).cons s (by simp)
  refine (q.distributes.inf (U := Y.sites ∪ sitesOf l) (X := Y.source) ?_ (by sites [y.on_source, p.disjoint])).mono ?_
  · rintro _ ⟨D, m, rfl⟩; exact Class.inf _ (on_spaces (_ :: l)) ((List.mem_cons.1 m).elim (· ▸ Class.bot _) on_edges)
  rw [Set.image_image]; rintro _ (rfl | ⟨D, m, rfl⟩)
  exacts [⟨⊥, by simp [e]⟩, ⟨D, m, by simp [Term.top, inf_assoc]⟩]

end SteinbergForms.Cycle
