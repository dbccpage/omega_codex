import Gln.GaussianModel.SteinbergForms.Cycles.Flatness.Main
import Gln.GaussianModel.SteinbergForms.Cycles.TermBundle

noncomputable section
namespace SteinbergForms.Cycle.Flat
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Finset Function
open SteinbergForms.Minors.Modules (Fresh exists_fresh)
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P ι κ B : Type} [MulAction G P] {S : Variety Ω G P} [Fintype ι] [Fintype κ] [Fintype B]

theorem null_le_marked (Y : Sheaf Ω G P ι) (M : Tuple Ω G P κ) (π g) : Y.null M π g ≤ marked Y g (M.frame ∘ π) :=
  sup_le_sup (inf_le_inf_right _ inf_le_left) (sup_mono_fun fun _ _ => by simp [Frame.D_translate_left])

open Minors.Modules in
theorem inf_marked_le {Y : Sheaf Ω G P ι} {M : Tuple Ω G P κ} (o : Y.LiesOn M.sitesᶜ) (π g) : Y.space ⊓ M.space ⊓ marked Y g (M.frame ∘ π) ≤ Y.null M π g := by
  let T := Y.sum M (disjoint_compl_left.mono_left o.sites)
  have c : Cuts (factors T) (Y.space ⊓ M.space) := (show T.space = _ from Y.toTuple.sum_space M _) ▸ .finsetInf fun i _ => .frame (factors T) i
  have a : Plain (factors T) (Y.space ⊓ Y.rel) := .of <| Sum.rec (fun i => .inl (inf_le_of_left_le (Y.space_le i))) fun i =>
    .inr (On.mono (Class.inf _ o.space o.rel) (Set.compl_subset_compl.2 (M.subset_sites i)))
  have b (i) := Plain.D (T := T) (A := M.frame (π i)) (B := Y.frame i) (.inl ⟨.inr _, rfl⟩) (.inl ⟨.inl i, rfl⟩) ((Y.cell i).about (g i))
  exact excess_eq_zero₂.1 ((exc_nonneg ..).antisymm' ((c.excess_inf_sup_le a (.finsetSup fun i _ => b i) _).trans (add_nonpos
    (excess_eq_zero₂.2 (le_sup_of_le_left (inf_le_inf_left _ inf_le_right))).le ((c.excess_inf_finsetSup_le b _).trans (sum_nonpos fun i m =>
      (excess_eq_zero₂.2 (le_sup_of_le_right (le_sup_of_le m (by simp [Frame.D_translate_left])))).le)))))

variable (G ι) in
theorem exists_splitsAt (v : ℝ) : ∃ w ≥ 1, ∀ {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {P : Type} [MulAction G P] {S : Variety Ω G P} [S.Smooth] {F : S.Ground}
    {Y : Sheaf Ω G P ι}, Y.IsBundle F v → SplitsAt S Y w := by
  obtain ⟨w₀, h⟩ := Sheaf.exists_splitting G ι v
  obtain ⟨w, one, a, b⟩ : ∃ w, 1 ≤ w ∧ v ≤ w ∧ w₀ ≤ w := ⟨max 1 (max v w₀), by simp⟩
  obtain ⟨u, h⟩ := h (w + w)
  exact ⟨w, one, fun y => ⟨fun i => ⟨y.fits i, fun x => ((y.fits i).wide x).trans ((y.within.width i x).2.trans a)⟩, fun o m n d => ⟨u, fun ε e cells =>
    (h (y.mono (Variety.Ground.le_ground _) le_rfl) _ _ d (o.mono (m.off.union_right n.off).subset_compl_right)
      (fun i => ⟨m.mem i, n.mem i, by simp [m.width, n.width, b]⟩) ε e cells).imp fun _ h => ⟨h.1, h.2.1⟩⟩⟩⟩

theorem exists_of_mem_marks {T : Stop Ω G P ι} {l} {N : Tuple Ω G P κ} {π g D} (m : D ∈ edges T l ++ [(l.getLastD T).edgeDiagonal N π g]) :
    D = ((T :: l).get (.last _)).edgeDiagonal N π g ∨ ∃ j : Fin l.length, D = ((T :: l).get j.castSucc).edgeDiagonal ((T :: l).get j.succ).toTuple id 1 :=
  (List.mem_append.1 m).symm.imp (fun m => by rw [List.mem_singleton.1 m, ← List.getLast_eq_getLastD (by simp), List.getLast_eq_getElem]; rfl) exists_of_mem_edges

set_option maxHeartbeats 800000 in
variable (G ι κ B) in
theorem exists_distributes [Nonempty ι] (u : ℝ) (L : ℕ) : ∃ w : ℝ, ∀ {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {P : Type} [MulAction G P] {S : Variety Ω G P} [S.Smooth]
    {F : S.Ground} {Y : B → Sheaf Ω G P ι} {U : B → _} {v} {M : B → _} {l : B → _} {N : Tuple Ω G P κ},
    (∀ b, (Y b).IsBundle F u ∧ (Y b).LiesOn (U b) ∧ IsPath F v (U b) (M b :: l b) ∧ (l b).length ≤ L ∧ Disjoint (U b ∪ sitesOf (M b :: l b)) N.sites ∧
      ∀ i a, w ≤ ((M b).frame i).width a) → Pairwise (Disjoint on fun b => U b ∪ sitesOf (M b :: l b)) → (∀ k, N.frame k ∈ F.frames ∧ ∀ a, w ≤ (N.frame k).width a) →
      ∀ (π : B → ι → κ) (g : B → ι → G), Distributes ((N.space ⊓ (univ.inf fun b => ((Y b).term.along (M b :: l b)).top) ⊓ ·) ''
        {x | ∃ b, x ∈ ((Y b).term.hang (M b)).marks (l b) N (π b) (g b)}) := by
  classical
  obtain ⟨w, one, split⟩ := exists_splitsAt G ι u
  let n := Fintype.card B * ((L + 1) * Fintype.card ι); let m : ℝ := (2 * G.m * (n + Fintype.card κ : ℕ) + 1) * Fintype.card (Σ _ : B, ι) * (w + w)
  refine ⟨w + n + m, ?_⟩
  intro Ω _ _ _ P _ S _ F Y U v M l N h apart wide π g
  choose b o p len off big using h
  choose R count lies using (Y · |>.exists_liesOn)
  let E := Σ b, Fin ((l b).length + 1) × ι; let T (b j) := (M b :: l b).get j
  have card : Fintype.card E ≤ n := Fintype.card_sigma.trans_le (sum_le_card_nsmul _ _ _ fun b _ => by simpa using Nat.mul_le_mul_right (Fintype.card ι) (Nat.succ_le_succ (len b)))
  have slim (b j) : (T b j).IsSlim F v ∧ Disjoint (U b) (T b j).sites := (p b).pairwise.1 _ (List.get_mem ..)
  have sub (b j i) : ((T b j).frame i).sites ⊆ U b ∪ sitesOf (M b :: l b) := fun x k => .inr (not_not.1 fun n =>
    Set.disjoint_left.1 (((p b).off disjoint_compl_left).pairwise.1 _ (List.get_mem _ j)).2 n (Tuple.subset_sites _ i k))
  let Z : Tuple Ω G P E := ⟨fun e => (T e.1 e.2.1).frame e.2.2, fun ⟨a, j, i⟩ ⟨b, k, i'⟩ n => by
    obtain e | rfl := ne_or_eq a b; exact (apart e).mono (sub ..) (sub ..)
    obtain rfl | e := eq_or_ne j k; exact Tuple.disjoint _ fun (e : i = i') => n (e ▸ rfl)
    exact (e.lt_or_gt.elim (List.pairwise_iff_get.1 (p a).pairwise.2 _ _) fun h => (List.pairwise_iff_get.1 (p a).pairwise.2 _ _ h).symm).mono
      (Tuple.subset_sites ..) (Tuple.subset_sites ..)⟩
  let A := Z.sum N (Set.disjoint_iUnion_left.2 fun e => (off _).mono_left (sub ..))
  let X : Scene (E ⊕ κ) E (fun _ : B => ι) S := ⟨⟨fun e => e.2.1.lastCases (.inr (π e.1 e.2.2)) fun j => .inl ⟨e.1, j.succ, e.2.2⟩, .inl,
    fun e => ((T e.1 e.2.1).cell e.2.2).about (e.2.1.lastCases (g e.1 e.2.2) 1), Sum.inl_injective, Sum.elim (fun e => (l e.1).length + 1 - e.2.1) 0,
    fun ⟨b, j, i⟩ => by cases j using Fin.lastCases <;> simp; omega⟩, Y, fun b i => .inl ⟨b, 0, i⟩, 1, fun b => R b ∩ U b, w, by positivity, fun _ => ‹_›,
    fun b => (count b).mono Set.inter_subset_left, fun _ _ n => (apart n).mono (fun _ m => .inl m.2) fun _ m => .inl m.2, fun b => (lies b).inter (o b), (split <| b ·)⟩
  have far : Disjoint X.sites A.sites := Set.disjoint_iUnion_left.2 fun b => .mono_left Set.inter_subset_right <| Set.disjoint_iUnion_right.2 <| by
    rintro (⟨a, j, i⟩ | k); swap; exact (off b).mono Set.subset_union_left (N.subset_sites k)
    obtain rfl | e := eq_or_ne b a; exacts [(slim b j).2.mono_right (Tuple.subset_sites _ i), (apart e).mono Set.subset_union_left (sub ..)]
  have margin (x) : X.margin x ≤ m := by unfold Scene.margin m; gcongr; exacts [by simpa using card, card_le_univ _]
  have load (x a) : S.bound * X.load x a ≤ #{e | X.src e = x ∨ X.tip e = x} / 2 := by
    simp only [Forest.load, Finset.sum_apply, mul_sum]
    exact (sum_le_card_nsmul _ _ (1 / 2) fun e _ => by simp only [X, Cell.peak_about]; linarith [(slim e.1 e.2.1).1.peak e.2.2 a]).trans (le_of_eq (by simp [div_eq_mul_inv]; congr))
  have spare {x a} (h : w + n + m ≤ (A.frame x).width a) : w + S.bound * X.load x a ≤ (A.frame x).width a - X.margin x := by
    have : (#{e | X.src e = x ∨ X.tip e = x} : ℝ) ≤ n := Nat.cast_le.2 ((card_le_univ _).trans card)
    linarith [load x a, margin x, n.cast_nonneg (α := ℝ)]
  have nonneg (x a) : 0 ≤ S.bound * X.load x a := mul_nonneg S.bound_pos.le ((sum_nonneg fun _ _ => Cell.peak_nonneg _ : 0 ≤ X.load x) a)
  have all (x a) : max 1 (S.bound * X.load x a) ≤ (A.frame x).width a - X.margin x := by
    have easy {x} (h) := (spare (x := x) (a := a) h).trans' (max_le (le_add_of_le_of_nonneg one (nonneg ..)) (le_add_of_nonneg_left (by positivity)))
    obtain ⟨b, j, i⟩ | k := x; swap; exact easy ((wide k).2 a)
    induction j using Fin.cases with | zero => exact easy (big b i a) | succ j =>
    rw [show X.margin (.inl ⟨b, j.succ, i⟩) = 0 by
      rw [Scene.margin, filter_false_of_mem fun k _ e => by simpa [X] using congrArg (Sum.elim (fun e : E => e.2.1.1) 0) e]; simp, sub_zero]
    refine (max_le le_rfl ((load ..).trans ((div_le_one two_pos).2 (Nat.cast_le_ofNat.2 ((card_le_card (t := {⟨b, j.castSucc, i⟩, ⟨b, j.succ, i⟩}) ?_).trans card_le_two))))).trans
      ((slim b _).1.width i a).1
    rintro ⟨c, k, i'⟩ h; obtain h | h := (mem_filter.1 h).2; swap; simp [Sum.inl.inj h]
    cases k using Fin.lastCases <;> simp [X] at h; obtain ⟨rfl, h⟩ := Sigma.mk.inj h; simp at h; simp [h]
  obtain ⟨A₀, f⟩ := exists_fresh S X.countable' (w := fun x a => (A.frame x).width a - X.margin x) fun x a => one_pos.trans_le (le_of_max_le_left (all x a))
  have fits : X.Fits A₀ := ⟨⟨⟨f.mem, A₀.disjoint⟩, fun e => small_about ((slim _ _).1.small _) _, fun x a => f.width x ▸ le_of_max_le_right (all x a)⟩, f.off,
    fun b i a => f.width _ ▸ (le_add_of_nonneg_right (nonneg ..)).trans (spare (big b i a))⟩
  have key := (fits.flat (I := Empty) Empty.elim (h := 1) (·.elim) (Sum.forall.2 ⟨fun k a => f.width _ ▸ (lt_add_of_pos_left _ X.pos).trans_le (spare (big k.1 k.2 a)), (·.elim)⟩)).1
  dsimp only at key
  rw [fits.hilbert_eq (N := A) ⟨far, Sum.forall.2 ⟨fun _ => F.subset ((slim _ _).1.mem _), fun k => F.subset (wide k).1⟩, fun x => by ext; simp [f.width]⟩] at key
  obtain ⟨hom, e⟩ := Scene.modular_iff (𝒢 := univ) far
  refine ((e.1 key).distributes hom).mono ?_
  dsimp only at hom; clear e key fits f all spare load nonneg margin card
  have whole : N.space ⊓ (univ.inf fun b => ((Y b).term.along (M b :: l b)).top) = X.space ⊓ A.space := eq_of_forall_le_iff fun _ => by
    simp only [Term.along_top, pow_unit, show A.space = _ from Z.sum_space N _, Scene.space, _root_.le_inf_iff, Finset.le_inf_iff, mem_univ, true_imp_iff, le_spaces, List.forall_mem_iff_get]
    simp only [Sheaf.term_top, Tuple.le_space]
    exact ⟨fun h => ⟨(h.2 · |>.1), fun e => (h.2 e.1).2 e.2.1 e.2.2, h.1⟩, fun h => ⟨h.2.2, fun b => ⟨h.1 b, fun j i => h.2.1 ⟨b, j, i⟩⟩⟩⟩
  have mem {x} (a : Finset _) (l : x ≤ a.sup (X.rel A.frame)) (h : ∀ e ∈ a, X.space ⊓ A.space ⊓ X.rel A.frame e ≤ x) :
      X.space ⊓ A.space ⊓ x ∈ Set.range fun a : Finset _ => X.space ⊓ A.space ⊓ a.sup (X.rel A.frame) := by
    refine ⟨a, (inf_le_inf_left _ l).antisymm' (le_inf inf_le_left ?_)⟩; clear l
    induction a using Finset.induction with
    | empty => simp
    | insert e a _ i => rw [forall_mem_insert] at h; rw [insert_eq, hom, sup_singleton]; exact sup_le h.1 (i h.2)
  have le (b j) : X.space ⊓ A.space ≤ (T b j).space := inf_le_of_right_le (Finset.le_inf fun i _ => A.space_le (.inl ⟨b, j, i⟩))
  have tie {κ} [Fintype κ] {C : Tuple Ω G P κ} {π g} (b j) (l : X.space ⊓ A.space ≤ C.space)
      (e : ∀ i, X.rel A.frame (.inl ⟨b, j, i⟩) = ((C.frame (π i)).translate (g i : G)⁻¹).D ((T b j).frame i) ((T b j).cell i)) :
      X.space ⊓ A.space ⊓ (T b j).edgeDiagonal C π g ∈ Set.range fun a : Finset _ => X.space ⊓ A.space ⊓ a.sup (X.rel A.frame) := by
    refine mem (univ.image fun i => .inl ⟨b, j, i⟩) ?_ ?_ <;> simp only [sup_image, forall_mem_image, comp_def, e, Stop.edgeDiagonal]
    · exact sup_mono_fun fun _ _ => inf_le_right
    · intro i m; apply le_sup_of_le m; exact inf_le_inf_right _ (le_inf (le b j) l)
  rintro _ ⟨x, ⟨b, m⟩, rfl⟩; rw [whole]
  obtain rfl | m := List.mem_cons.1 m
  · refine mem {.inr b} ?_ ?_ <;> simp only [sup_singleton, mem_singleton, forall_eq, Term.hang_rel, Sheaf.term_null]
    exacts [null_le_marked (Y b) (M b).toTuple id 1, (inf_le_inf_right _ (le_inf (inf_le_of_left_le (inf_le (mem_univ b))) (le b 0))).trans (inf_marked_le ((o b).mono (p b).2.1.subset_compl_right) id 1)]
  obtain rfl | ⟨j, rfl⟩ := exists_of_mem_marks m
  exacts [tie b (.last _) (inf_le_of_right_le (Finset.le_inf fun k _ => A.space_le (.inr k))) (by simp [Scene.rel, Forest.diag, X, A, Z, Tuple.sum, Frame.D_translate_left]),
    tie b j.castSucc (le b j.succ) (by simp [Scene.rel, Forest.diag, X, A, Z, T])]

theorem _root_.SteinbergForms.Sheaf.IsBundle.exists_flat [IsRich Ω] [S.Smooth] {F : S.Ground} {v} {Y : Sheaf Ω G P ι} (b : Y.IsBundle F v) (L : ℕ) :
    ∃ w : ℝ, ∀ {U v' M l} (N : Tuple Ω G P κ) (π g), Y.LiesOn U → IsPath F v' U (M :: l) → l.length ≤ L → (∀ i a, w ≤ (M.frame i).width a) →
      Disjoint (U ∪ sitesOf (M :: l)) N.sites → (∀ k, N.frame k ∈ F.frames ∧ ∀ a, w ≤ (N.frame k).width a) →
        (Y.term.hang M).Flat l N.space ((Y.term.along (M :: l)).edgeDiagonal N π g) := by
  obtain _ | _ := isEmpty_or_nonempty ι
  · refine ⟨0, fun {_ _ M l} N _ _ _ _ _ _ _ _ => (Distributes.insert_bot (s := {(Y.term.hang M).rel ⊓ (spaces l ⊓ N.space).pow Unit})
      ⟨⟨{_}, supClosed_singleton, infClosed_singleton⟩, le_rfl, by rintro _ ⟨⟩ _ ⟨⟩ _ ⟨⟩; simp⟩).mono (Set.insert_subset (.inr rfl) (Set.image_subset_iff.2 fun D m => .inl ?_))⟩
    obtain rfl | ⟨_, rfl⟩ := (List.mem_cons.1 m).imp_right exists_of_mem_edges <;> simp [Stop.edgeDiagonal]
  refine (exists_distributes G ι κ Unit v L).imp fun w h _ _ M l N π g o p len big d wide =>
    (h (fun _ => ⟨b, o, p, len, d, big⟩) Subsingleton.pairwise wide (fun _ => π) fun _ => g).mono ?_
  have r : (Y.term.hang M).rel ≤ (Y.term.hang M).top := by rw [Term.hang_rel, Sheaf.term_null]; simpa using Y.null_le M.toTuple id 1
  simp only [univ_unique, inf_singleton, Term.along_cons, Term.along_top, pow_unit, inf_comm N.space, inf_assoc _ (spaces l)]
  rintro _ (rfl | ⟨D, m, rfl⟩)
  exacts [⟨_, ⟨(), List.mem_cons_self⟩, by simp only [inf_right_comm _ (spaces l ⊓ _), inf_eq_right.2 r]⟩, ⟨D, ⟨(), by simp [Term.marks, Term.along_toStop] at m ⊢; tauto⟩, rfl⟩]

variable (G) in
theorem exists_flat₂ (u : ℝ) (L : ℕ) : ∃ w : ℝ, ∀ {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {P : Type} [MulAction G P] {S : Variety Ω G P}
    [S.Smooth] {F : S.Ground} {Y Y' : Sheaf Ω G P Unit} {U V v M M' l l'} {N : Tuple Ω G P Unit}, Y.IsBundle F u → Y'.IsBundle F u → Y.LiesOn U → Y'.LiesOn V →
    Disjoint U V → IsPath F v (U ∪ V) (M :: l ++ M' :: l') → Disjoint (U ∪ V ∪ sitesOf (M :: l ++ M' :: l')) N.sites → l.length ≤ L → l'.length ≤ L →
    (∀ i, N.frame i ∈ F.frames ∧ ∀ a, w ≤ (M.frame i).width a ∧ w ≤ (M'.frame i).width a ∧ w ≤ (N.frame i).width a) →
      ∀ g g', (Y.term.hang M).Flat₂ l (Y'.term.hang M') l' N id g id g' := by
  refine (exists_distributes G Unit Unit Bool u L).imp fun w h => ?_
  intro Ω _ _ _ P _ S _ F Y Y' U V v M M' l l' N b b' o o' d p off len len' wide g g'
  obtain ⟨p, p'⟩ := isPath_append.1 p; rw [sitesOf_append] at off
  have k : Disjoint (U ∪ sitesOf (M :: l)) (V ∪ sitesOf (M' :: l')) := by sites [p.disjoint, p'.disjoint]
  refine (h (F := F) (Y := (cond · Y Y')) (U := (cond · U V)) (M := (cond · M M')) (l := (cond · l l')) (Bool.forall_bool.2
    ⟨⟨b', o', p'.anti fun _ m => .inl (.inr m), len', off.mono_left (Set.union_subset_union Set.subset_union_right Set.subset_union_right), (wide · |>.2 · |>.2.1)⟩,
      b, o, p.anti Set.subset_union_left, len, off.mono_left (Set.union_subset_union Set.subset_union_left Set.subset_union_left), (wide · |>.2 · |>.1)⟩)
    (by rintro (_ | _) (_ | _) n; exacts [(n rfl).elim, k.symm, k, (n rfl).elim]) (fun i => ⟨(wide i).1, (wide i |>.2 · |>.2.2)⟩) (fun _ => id) (cond · g g')).mono
    (List.forall_mem_map.2 fun x m => ⟨x, (List.mem_append.1 m).elim (⟨true, ·⟩) (⟨false, ·⟩), ?_⟩)
  simp [Term.whole]; ac_rfl

end SteinbergForms.Cycle.Flat
