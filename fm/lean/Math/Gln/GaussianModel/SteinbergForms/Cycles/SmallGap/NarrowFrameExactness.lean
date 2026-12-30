import Gln.GaussianModel.SteinbergForms.Cycles.BundleApproximation.PathResolution
import Gln.GaussianModel.SteinbergForms.Cycles.Splitting.Defs
import Gln.GaussianModel.SteinbergForms.Cycles.SmallGap.NewtonBound
import Gln.GaussianModel.SteinbergForms.Cycles.SmallGap.PathEndCube
import Gln.GaussianModel.SteinbergForms.Minors.Modules.Flat.NarrowLeaf

noncomputable section
namespace SteinbergForms.Cycle
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset
open Split (Leaves Pick Regular)
open Minors.Modules (hang on_hang StarFamily Fresh)

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P ι J n : Type} [MulAction G P] [Fintype ι] [Fintype J] [DecidableEq J] [Finite n]
  {S : Variety Ω G P} [S.Smooth] {F : S.Ground} {U R : Set Site} {v ε : ℝ} {p : List (Stop Ω G P ι)} {Y : Complex Ω G P ι (Unit ⊕ Unit)} {a : ℕ}

namespace Small.Far
variable {M N : Tuple Ω G P ι} {Z : Term Ω G P ι Unit} {Q W : Ω.Sub Unit} {s t : Finset J} (B : StarFamily ι J S) {k : Pick Ω G J ι}

set_option linter.unusedSectionVars false

theorem prod_inf (X X' Z Z' : Ω.Sub Unit) : X.prod X' ⊓ Z.prod Z' = (X ⊓ Z).prod (X' ⊓ Z') := by ext; simp; tauto
theorem pow_two (X : Ω.Sub Unit) : X.pow (Unit ⊕ Unit) = X.prod X := by ext; simp [Unique.forall_iff]
theorem exc_prod_prod_eq_add (X X' Z Z' : Ω.Sub Unit) : exc (X.prod X') (Z.prod Z') = exc X Z + exc X' Z' := by simp only [excess_eq_rank_sub_rank_inf₂, prod_inf, rk_prod]; ring

theorem cut_two (A A' C C' : Finset J → Ω.Sub Unit) :
    Split.cut (fun s => (A s).prod (A' s)) (fun s => (C s).prod (C' s)) s t = (Split.cut A C s t).prod (Split.cut A' C' s t) := by
  induction t using Finset.induction with
  | empty => simp [Split.cut]
  | insert c t _ i => simp only [Split.cut, sup_insert] at i ⊢; rw [sup_left_comm, i, prod_sup_prod', sup_left_comm, sup_left_comm (A' _)]

theorem regular_of {A C C' : Finset J → Ω.Sub Unit} (h : Regular A C ε) (m : Monotone A) (l : C' ≤ C) (u : ∀ s, A s ⊓ C s ≤ C' s) : Regular A C' ε :=
  fun s t c x y => (h s t c x y).trans' <| Split.excess_le_of_inf (inf_le_inf_left _ (sup_le_sup_right (l _) _)) <| (inf_le_inf_right _ inf_le_left).trans <|
    (inf_sup_assoc_of_le _ (Finset.sup_le fun _ _ => m (erase_subset ..))).ge.trans (sup_le_sup_right (u s) _)

variable (F U M) in
structure Ends : Prop where
  off : Disjoint U M.sites
  mem (i) : M.frame i ∈ F.frames
  width (i a) : 1 ≤ (M.frame i).width a

theorem Ends.path (m : Ends F U M) (q : IsPath F v ∅ p) (sub : sitesOf p ⊆ U) {l} (h : l <:+ p) : sitesOf l ⊆ U ∧ ∃ v, IsPath F v ∅ (l ++ [⟨M, 0⟩]) := by
  obtain ⟨_, rfl⟩ := h
  rw [sitesOf_append, Set.union_subset_iff] at sub
  obtain ⟨w, b⟩ := Finite.exists_le fun x : ι × _ => (M.frame x.1).width x.2
  exact ⟨sub.2, max v w, isPath_append.2 ⟨((isPath_append.1 q).2.anti (by simp)).mono le_sup_left,
    ⟨m.mem, fun i a => ⟨m.width i a, le_sup_of_le_right (b (i, a))⟩, by simp, by simp⟩, m.off.mono_left (by simpa using sub.2), trivial⟩⟩

theorem Ends.inf_le (m : Ends F U M) (q : IsPath F v ∅ p) (sub : sitesOf p ⊆ U) (h : Z.OnPath F U p) :
    Z.top ⊓ M.space ⊓ (Z.rel ⊔ hang M Z.toTuple Z.cell) ≤ Z.null M id 1 := by
  obtain ⟨T, l, h, X, -, x, rfl⟩ := h
  obtain ⟨sub, _, q⟩ := m.path q sub h
  refine le_trans ?_ ((inf_chain (s := (∅ : Finset Unit)) (B := fun _ => M) q x (by have := m.off; simp; grind) (.head _) (by simp) 0).trans
    (by simp [Term.hang_rel]))
  grw [rel_le_chain]; rw [Term.along_top]; simp [Term.top, Term.along_toStop, chain_snoc, inf_assoc]

abbrev leaves : Leaves Ω G P J ι := { marks _ := univ, frame j := (B.T (some j)).frame }

variable (k) in
abbrev corner (s : Finset J) : Ω.Sub Unit := (B.T none).space ⊓ (leaves B).corner k.one s

variable (k) in
abbrev weight : ℝ := (B.T none).unit * (leaves B).weight k.cell

theorem thin (j i) : Tendsto (fun k : Pick Ω G J ι => k.cell j i) ((leaves B).picks S.ground.const) G.thin :=
  fun _ h => Leaves.eventually_cell (Split.tendsto_thins j i h)

section
variable (off : ∀ j, Disjoint U (B.T j).sites)
include off

open Classical in
theorem leaves_off [Nonempty ι] : (leaves B).Off S.ground (U ∪ (B.T none).sites) :=
  Flat.off_of rfl (fun _ => B.mem _) (fun _ _ => ((off _).union_left (B.disjoint (by simp))).mono_right (Tuple.subset_sites ..))
    (fun x y n => B.all.disjoint (i := (some x.1, x.2)) (j := (some y.1, y.2)) (by simpa [Prod.ext_iff] using n)) fun _ => univ_nonempty

variable {B} (o : (leaves B).Off S.ground (U ∪ (B.T none).sites))
include o

theorem on_corner (x : k.Valid (leaves B) S.ground.const (U ∪ (B.T none).sites)) :
    0 < weight B k ∧ Monotone (corner B k) ∧ ∀ s, On Uᶜ (corner B k s) ∧ On Uᶜ (B.starDiagonals s k.cell) := by
  have f j := (off j).subset_compl_left
  refine ⟨mul_pos (Tuple.unit_pos _) ((x.flags o).prod_pos _), fun s t l => inf_le_inf_left _ ?_, fun s =>
    ⟨Class.inf _ (On.mono (Tuple.on_space _) (f _)) (Class.finsetInf _ fun j _ => ?_), Class.finsetSup _ fun _ _ => on_hang (f _) (f _)⟩⟩
  · rw [x.corner o, x.corner o]; exact (x.flags o).corner_mono ((x.flags o).one_le.trans (x.flags o).two_le) l
  split
  exacts [On.mono (B.T j).on_space (f _), On.mono (x.one j).1.2 (((o.disjoint j).union_right (x.off j)).mono_left Set.subset_union_left).subset_compl_left]

theorem scale (x : k.Valid (leaves B) S.ground.const (U ∪ (B.T none).sites)) {A X : Ω.Sub n} (a : On (U ∪ (B.T none).sites) A) (b : On (U ∪ (B.T none).sites) X) :
    exc (A ⊓ (B.top s).pow n) (X ⊔ (B.starDiagonals s k.cell).pow n) / B.unit s k.cell = exc (A ⊓ (corner B k s).pow n) (X ⊔ (B.starDiagonals s k.cell).pow n) / weight B k := by
  have old : U ∪ (B.T none).sites ⊆ (x.flags o).away sᶜ := (Set.disjoint_iUnion₂_right.2 fun j _ => (o.disjoint j).union_right (x.off j)).subset_compl_right
  have new j (m : j ∈ s) : (B.T j).sites ⊆ (x.flags o).away sᶜ := Disjoint.subset_compl_right <| Set.disjoint_iUnion₂_right.2 fun i n =>
    ((x.flags o).apart (ne_of_mem_of_not_mem m (mem_compl.1 n))).mono_left
      (Set.iUnion_subset fun c => (Leaves.subset_sites (L := leaves B) (mem_univ c)).trans Set.subset_union_left)
  have root := Set.subset_union_right.trans old
  have top : On ((x.flags o).away sᶜ) (A ⊓ (B.top s).pow n) := Class.inf _ (On.mono a old) (Class.pow _ (Class.inf _ (On.mono (Tuple.on_space _) root)
    (Class.finsetInf _ fun j m => On.mono (Tuple.on_space _) (new j m))))
  have rel : On ((x.flags o).away sᶜ) (X ⊔ (B.starDiagonals s k.cell).pow n) := Class.sup _ (On.mono b old) (Class.pow _ (Class.finsetSup _ fun j m => on_hang root (new j m)))
  have far : On _ (sᶜ.inf k.one) := (x.flags o).on_inf (x.flags o).on_one
  have r : rk (sᶜ.inf k.one) = sᶜ.prod ((leaves B).jets k.cell) := (x.flags o).rk_inf_one sᶜ
  rw [show corner B k s = B.top s ⊓ sᶜ.inf k.one by rw [corner, x.corner o]; exact (inf_assoc ..).symm, pow_inf', ← inf_assoc, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂,
    inf_right_comm _ ((sᶜ.inf k.one).pow n), rk_inf_pow (On.indep_compl top far), rk_inf_pow (On.indep_compl (Class.inf _ top rel) far), ← sub_mul, r, weight,
    Leaves.weight, ← prod_mul_prod_compl s, ← mul_assoc, B.unit_eq]
  exact .trans (by simp only [Leaves.jets, prod_mul_distrib, Tuple.unit]) (mul_div_mul_right _ _ ((x.flags o).prod_pos sᶜ).ne').symm

variable (u : U.Countable)
include u

theorem regular (m : Ends F U (B.T none)) (q : IsPath F v ∅ p) (sub : sitesOf p ⊆ U) (z : 0 < ε) : ∀ᶠ k in (leaves B).picks S.ground.const,
    ∀ Z : Term Ω G P ι Unit, Z.OnPath F U p →
      Regular (Z.top ⊓ corner B k ·) (fun s => Z.rel ⊔ (hang (B.T none) Z.toTuple Z.cell ⊔ B.starDiagonals s k.cell)) (ε * weight B k) := by
  have (L : List (Stop Ω G P ι)) (h : L ∈ p.tails) : ∀ᶠ k in (leaves B).picks S.ground.const, ∀ T l, T :: l = L →
      Regular (spaces (T :: l) ⊓ corner B k ·) (chain T (l ++ [⟨B.T none, 0⟩]) ⊔ B.starDiagonals · k.cell) (ε * weight B k) := by
    obtain _ | ⟨T, l⟩ := L; simp
    obtain ⟨sub, _, q⟩ := m.path q sub ((List.mem_tails ..).1 h)
    filter_upwards [(isForest q (by simp at sub ⊢; grind)).regular o rfl (mul_pos z (B.T none).unit_pos)] with k r
    rintro _ _ ⟨⟩
    simp only [List.append_eq, List.getLastD_concat, spaces_cons, spaces_append, spaces_nil, inf_top_eq, inf_assoc, mul_assoc] at r ⊢; exact r
  filter_upwards [p.tails.finite_toSet.eventually_all.2 this, Leaves.eventually_valid (u.union (B.T none).countable)] with k r valid
  rintro _ ⟨T, l, h, X, -, x, rfl⟩
  obtain ⟨sub, _, q⟩ := m.path q sub h
  obtain ⟨-, mono, far⟩ := on_corner off o valid
  have d : Disjoint (U \ sitesOf (T :: l)) (sitesOf (T :: (l ++ [⟨B.T none, 0⟩]))) := by have := m.off; simp; grind
  have out {X : Ω.Sub Unit} (h : On Uᶜ X) : On (U \ sitesOf (T :: l))ᶜ X := On.mono h (Set.compl_subset_compl.2 Set.sdiff_subset)
  replace r := Flat.regular_inf (r _ ((List.mem_tails ..).2 h) T l rfl) x (fun s => Class.inf _ (On.compl (on_spaces _) Set.disjoint_sdiff_left) (out (far s).1))
    fun s => Class.sup _ (On.compl on_chain d) (out (far s).2)
  have e s : spaces (T :: l) ⊓ corner B k s ⊓ X = ((Term.mk T X ⊥).along l).top ⊓ corner B k s := by
    rw [Term.along_top]; simp only [Term.top, pow_unit, spaces_cons]; ac_rfl
  simp only [← e]
  refine regular_of r (fun _ _ l => inf_le_inf_right _ (inf_le_inf_left _ (mono l))) (fun s => ?_) fun s => le_trans (inf_le_inf_right _ ?_)
    ((inf_chain (M := ⟨B.T none, 0⟩) (B := (B.T <| some ·)) (s := s) q x d (by simp) (fun j _ => ?_) k.cell).trans ?_)
  · dsimp only; grw [rel_le_chain, chain_snoc, Term.along_toStop, bot_sup_eq, sup_assoc]
  · simp only [List.append_eq, spaces_cons, spaces_append, spaces_nil, corner]; order
  · exact ((off j).union_left (B.disjoint (i := none) (by simp))).mono_left (by simp at sub ⊢; grind)
  · rw [List.append_eq, Term.along_append]; grw [rel_le_chain]; rw [chain, chain, sup_bot_eq, sup_assoc]; rfl

theorem onto (m : Ends F U (B.T none)) (l : t ⊆ s) (big : 2 * G.m * Fintype.card ι < #t) (z : 0 < ε) : ∀ᶠ k in (leaves B).picks S.ground.const,
    ∀ X C : Ω.Sub Unit, On U X → exc (X ⊓ corner B k s) (Split.cut (X ⊓ corner B k ·) (C ⊔ B.starDiagonals · k.cell) s t) ≤ ε * weight B k := by
  obtain ⟨δ, z, small⟩ := exists_pos_mul_lt z (2 * 2 ^ #t - 1 : ℝ)
  obtain ⟨-, _, q⟩ := m.path (p := []) (v := 0) trivial (by simp) List.suffix_rfl
  have valid := (leaves B).eventually_valid (k := S.ground.const) (u.union (B.T none).countable)
  have rank s : Tendsto (fun k => exc (corner B k s) (B.starDiagonals s k.cell) / weight B k) ((leaves B).picks S.ground.const) (𝓝 (B.vol s)) := by
    obtain ⟨N, f⟩ := Minors.Modules.exists_fresh S u (B.width_pos s)
    have := B.tendsto_excess₂ (E := Empty) (v := Empty.elim) s (thin B) u off f (p := ⟨Empty.elim, Empty.elim, by simp, by simp⟩) (by simp [StarFamily.Bears])
      (Class.top _) (Class.bot _)
    simp [Minors.Modules.Probe.rel, N.rk_space, f.width, N.unit_pos.ne'] at this
    exact this.congr' (valid.mono fun k x => by simpa using scale (n := Unit) (s := s) off o x (Class.top _) (Class.bot _))
  have zero : Flat.delta B.vol s t = 0 := by
    convert Flat.delta_prod (univ : Finset (ι × Fin 2 × Fin G.m)) 1 (fun x => ((B.T none).frame x.1).width x.2.1)
      (fun x (j : J) => ((B.T j).frame x.1).width x.2.1) l (by simpa [mul_comm] using big) using 2
    ext1; simp only [StarFamily.vol, DimGroup.vol, StarFamily.width_eq, Fintype.prod_prod_type]; simp
  filter_upwards [valid, (isForest q (by simp)).regular o rfl (mul_pos z (B.T none).unit_pos), eventually_all.2 fun s => Metric.tendsto_nhds.1 (rank s) δ z]
    with k valid r rank X C x
  obtain ⟨pos, mono, far⟩ := on_corner off o valid
  simp only [spaces_cons, spaces_nil, inf_top_eq, chain, bot_sup_eq, mul_assoc] at r
  have := Regular.abs_sub_le (A := corner B k) (B := (B.starDiagonals · k.cell)) (f := B.vol) (w := weight B k) r (fun _ _ l => le_sup_of_le_left (mono l))
    (fun _ _ => sup_mono) (fun s => by have := (rank s).le; rwa [Real.dist_eq, div_sub' pos.ne', abs_div, abs_of_pos pos, div_le_iff₀ pos, mul_comm] at this) l
  rw [zero, zero_mul, sub_zero] at this
  grw [← small, mul_assoc, ← this, ← le_abs_self, ← excess_inf_right_le (corner B k s) _ X]
  simp only [inf_comm X]; refine excess_mono₃ le_rfl ?_
  have e := Split.inf_cut (s := s) (t := t) (X := X) (far · |>.1) (far · |>.2) (by rwa [compl_compl]) (Class.bot _)
  simp only [sup_bot_eq] at e
  rw [inf_comm, ← e]; exact inf_le_of_right_le (sup_le_sup_right le_sup_right _)

end

def out (Y : Complex Ω G P ι n) : ℕ → Ω.Map n n
  | 0 => 0
  | a + 1 => Y.d a

variable (y : Y.Valid F U)
include y

theorem on_out : ∀ a, On (U \ Y.sites) (out Y a).graph := Nat.rec (Class.HasMap.zero (P := On _)) fun a _ => y.on_d a

theorem isComplex (q : On Uᶜ Q) (w : On (U \ Y.sites)ᶜ W) : IsComplex (out Y) (Y.top · ⊓ Q.pow _) (Y.rel · ⊔ W.pow _) := by
  refine IsComplex.sup ⟨?_, ?_, fun {a x} m => ?_⟩ fun a _ => apply_mem_pow (On.indep_compl (on_out y a) w)
  · rintro (_ | a) x m
    exacts [zero_mem _, ⟨y.top a (Lin.Map.mem_image.2 ⟨x, m.1, rfl⟩), apply_mem_pow (On.indep_compl (On.mono (y.on_d a) Set.sdiff_subset) q) m.2⟩]
  · rintro (_ | a) x m; exacts [zero_mem _, y.rel a (Lin.Map.mem_image.2 ⟨x, m, rfl⟩)]
  · cases a; exacts [zero_mem _, y.square _ (Lin.Map.mem_image.2 ⟨_, Lin.Map.mem_image.2 ⟨x, m.1, rfl⟩, rfl⟩)]

theorem homology_eq (q : On Uᶜ Q) (w : On (U \ Y.sites)ᶜ W) : homology (out Y) (Y.top · ⊓ Q.pow _) (Y.rel · ⊔ W.pow _) a =
    exc (Y.top a ⊓ Q.pow _) (Y.rel a ⊔ W.pow _) - exc ((out Y a).image (Y.top a) ⊓ Q.pow _) (Y.rel (a - 1) ⊔ W.pow _) -
      exc ((out Y (a + 1)).image (Y.top (a + 1)) ⊓ Q.pow _) (Y.rel a ⊔ W.pow _) := by
  simp only [(isComplex y q w).eq, fun a => image_inf_pow (A := Y.top a) (On.indep_compl (On.mono (on_out y a) Set.sdiff_subset) q) (On.indep_compl (y.term a).on_top q)]

omit y in
theorem on_edge (d : Disjoint U M.sites) (w : On Uᶜ W) : On (U \ Y.sites)ᶜ (hang M Y.toTuple Y.cell ⊔ W) :=
  Class.sup _ (on_hang (by grind) (by grind)) (On.mono w (by grind))

variable (q : IsPath F v ∅ p)
  (h : ∀ a, ∃ X R X' R' : Ω.Sub Unit, (Term.mk Y.toStop X R).OnPath F U p ∧ (Term.mk Y.toStop X' R').OnPath F U p ∧ Y.source a = X.prod X' ∧ Y.rel a = R.prod R')
  (sub : sitesOf p ⊆ U)
include q h sub

theorem gap_eq (m : Ends F U M) : Y.gap M a = homology (out Y) (Y.top · ⊓ M.space.pow _) (Y.rel · ⊔ (hang M Y.toTuple Y.cell).pow _) a / M.unit := by
  have e a : Y.top a ⊓ M.space.pow _ ⊓ (Y.rel a ⊔ (hang M Y.toTuple Y.cell).pow _) = (Y.hang ⟨M, 0⟩).rel a := by
    rw [Complex.hang_rel]
    refine le_antisymm ?_ (sup_le (le_inf (inf_le_inf_right _ (y.term a).rel_le) (le_sup_of_le_left inf_le_left))
      (le_inf (inf_le_inf_left _ (pow_mono' ((Stop.diagonalSum_le_inf ..).trans inf_le_right))) (le_sup_of_le_right (inf_le_of_right_le (pow_mono' (sup_mono_fun (by simp)))))))
    obtain ⟨X, R, X', R', x, x', s, r⟩ := h a
    have x := m.inf_le q sub x; have x' := m.inf_le q sub x'
    simp only [Complex.top, s, r, pow_two, prod_inf, prod_sup_prod', Term.null, Term.top, pow_unit] at x x' ⊢
    exact fun _ k => ⟨x k.1, x' k.2⟩
  rw [← (isComplex y (On.compl M.on_space m.off) (by simpa using on_edge (Y := Y) m.off (Class.bot _))).inf]; simp only [e]
  cases a; swap; rfl
  rw [homology, inf_eq_left.2 fun _ _ => Lin.Map.mem_preimage.2 (zero_mem _)]; rfl

variable {B} in
theorem tendsto_gap (u : U.Countable) (off : ∀ j, Disjoint U (B.T j).sites) (o : (leaves B).Off S.ground (U ∪ (B.T none).sites)) (m : Ends F U (B.T none))
    (n : Ends F U N) (w : ∀ i, (N.frame i).width = B.width s i) (a) : Tendsto (fun k => homology (out Y) (Y.top · ⊓ (corner B k s).pow _)
      (Y.rel · ⊔ (hang (B.T none) Y.toTuple Y.cell ⊔ B.starDiagonals s k.cell).pow _) a / weight B k) ((leaves B).picks S.ground.const) (𝓝 (Y.gap N a)) := by
  have valid := (leaves B).eventually_valid (k := S.ground.const) (u.union (B.T none).countable)
  have slim : Y.IsSlim F v := by
    obtain ⟨_, _, -, -, ⟨T, l, s, X, -, -, e⟩, -⟩ := h 0
    rw [show Y.toStop = _ from (congrArg Term.toStop e).trans Term.along_toStop]; exact (q.pairwise.1 _ (s.subset (List.getLastD_mem_cons ..))).1
  have rank {A} (x : On U A) (a) : Tendsto (fun k => exc (A ⊓ (corner B k s).pow _) (Y.rel a ⊔ (hang (B.T none) Y.toTuple Y.cell ⊔ B.starDiagonals s k.cell).pow _) / weight B k)
      ((leaves B).picks S.ground.const) (𝓝 (exc (A ⊓ N.space.pow _) (Y.rel a ⊔ (hang N Y.toTuple Y.cell).pow _) / N.unit)) := by
    obtain ⟨-, R, -, R', -, -, -, r⟩ := h a
    have c := Minors.Modules.on_prod.1 (r ▸ (y.term a).on_rel : On U (R.prod R'))
    have e (Q W : Ω.Sub Unit) : exc (A.reindex (Equiv.prodPUnit _).symm ⊓ Q.pow _) (.pi fun i : Unit ⊕ Unit => i.elim (fun _ => R) (fun _ => R') ⊔ W) =
        exc (A ⊓ Q.pow _) (Y.rel a ⊔ W.pow _) := by
      rw [r, pow_two W, prod_sup_prod', ← excess_reindex (e := (Equiv.prodPUnit.{0, 0} (Unit ⊕ Unit)).symm)]; congr 1 <;> ext <;> simp [Unique.forall_iff] <;> rfl
    have := B.tendsto_chains (I := Unit ⊕ Unit) (E := Unit) (v := fun _ => none) s (thin B) u off ⟨n.off, fun i => F.subset (n.mem i), w⟩
      (p := fun _ => ⟨fun _ => Y.toTuple, fun _ => Y.cell, fun _ i => ⟨1, by simpa using slim.fits slim i⟩, fun _ => (y.term 0).sites⟩)
      (fun _ _ => ⟨fun i => (slim.fits_of i (m.mem i) (m.width i)).wide, by simp⟩) (A := A.reindex (Equiv.prodPUnit _).symm) (N := Sum.elim (fun _ => R) fun _ => R')
      (by in_class) (by simp [c])
    simp only [Minors.Modules.Probe.rel, univ_unique, sup_singleton, sup_assoc, e] at this
    refine this.congr' (valid.mono fun k z => ?_)
    simpa only [sup_assoc, pow_two, prod_sup_prod'] using scale (s := s) off o z (On.inl x) (Class.sup _ (On.inl (y.term a).on_rel : On _ (Y.rel a))
      (Class.pow _ (on_hang (T := B.T none) (Z := Y.toTuple) (ψ := Y.cell) Set.subset_union_right ((y.term 0).sites.trans Set.subset_union_left))))
  have top a : On U (Y.top a) := (y.term a).on_top
  have img a := Class.HasMap.image (On.mono (on_out y a) Set.sdiff_subset) (top a)
  rw [gap_eq y q h sub n, homology_eq y (On.compl N.on_space n.off) (by simpa using on_edge (Y := Y) n.off (Class.bot _)), sub_div, sub_div]
  refine (((rank (top a) _).sub (rank (img _) _)).sub (rank (img _) _)).congr' (valid.mono fun k z => ?_)
  have far := (on_corner off o z).2.2 s
  simp only [homology_eq y far.1 (on_edge m.off far.2), sub_div]

variable {B} in
theorem gap_top (u : U.Countable) (off : ∀ j, Disjoint U (B.T j).sites) (o : (leaves B).Off S.ground (U ∪ (B.T none).sites)) (m : Ends F U (B.T none))
    {N : Finset J → Tuple Ω G P ι} (n : ∀ s, Ends F U (N s)) (w : ∀ s i, ((N s).frame i).width = B.width s i) {D} (dim : 2 * G.m * Fintype.card ι = D)
    (low : ∀ s, #s ≤ D → ∀ k ≤ D, Y.gap (N s) (a + k) = 0) (s) : Y.gap (N s) (a + D) = 0 := by
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun δ z => ?_) (div_nonneg (exc_nonneg ..) (Tuple.unit_pos _).le)
  obtain ⟨ε, z, small⟩ := exists_pos_mul_lt z (2 * 4 ^ (D + #s) : ℝ)
  have := picks_neBot o
  have lim s := tendsto_gap y q h sub u off o m (n s) (w s)
  refine le_of_tendsto (lim s _) ?_
  filter_upwards [Leaves.eventually_valid (u.union (B.T none).countable), regular off o u m q sub z, eventually_all.2 fun s => eventually_all.2 fun t =>
    eventually_imp_distrib_left.2 fun l : t ⊆ s ∧ #t = D + 1 => onto off o u m l.1 (by omega) z, eventually_all.2 fun s => (Set.finite_Iic D).eventually_all.2 fun k _ =>
      (lim s (a + k)).eventually_le_const (lt_add_of_pos_right _ z)] with k valid reg onto near
  obtain ⟨pos, mono, far⟩ := on_corner off o valid
  have := mul_pos z pos
  rw [div_le_iff₀ pos]
  refine (newton (ε := ε * weight B k + ε * weight B k) (A := fun a s => Y.top a ⊓ (corner B k s).pow _)
    (B := fun a s => Y.rel a ⊔ (hang (B.T none) Y.toTuple Y.cell ⊔ B.starDiagonals s k.cell).pow _)
    (fun a => ⟨fun _ _ l => inf_le_inf_left _ (pow_mono' (mono l)), fun _ _ l => sup_le_sup_left (pow_mono' (sup_le_sup_left (sup_mono l) _)) _⟩)
    (fun s => isComplex y (far s).1 (on_edge m.off (far s).2)) (by positivity) (fun a s t c l x => ?_) (fun a s t l e => ?_) (fun s l j x => ?_) s).trans
      (by grw [← small]; linarith)
  · obtain ⟨X, R, X', R', i, j, e, r⟩ := h a
    simpa only [Complex.top, Term.top, pow_unit, e, r, pow_two, prod_inf, prod_sup_prod', cut_two, exc_prod_prod_eq_add] using add_le_add (reg _ i s t c l x) (reg _ j s t c l x)
  · obtain ⟨X, R, X', R', -, -, x, r⟩ := h a
    have top : On U (Y.top a) := (y.term a).on_top
    simp only [Complex.top, x, r, pow_two, prod_inf, prod_sup_prod', cut_two, exc_prod_prod_eq_add, Minors.Modules.on_prod, ← sup_assoc] at top ⊢
    exact add_le_add (onto s t ⟨l, e⟩ _ _ top.1) (onto s t ⟨l, e⟩ _ _ top.2)
  · have := near s j x
    rw [low s l j x, div_le_iff₀ pos] at this; linarith

end Small.Far

open Small.Far in
theorem Complex.Valid.isExact_of_narrow (y : Y.Valid F U) (u : U.Countable) (q : IsPath F v ∅ p) (sub : sitesOf p ⊆ U)
    (h : ∀ a, ∃ X R X' R' : Ω.Sub Unit, (Term.mk Y.toStop X R).OnPath F U p ∧ (Term.mk Y.toStop X' R').OnPath F U p ∧ Y.source a = X.prod X' ∧ Y.rel a = R.prod R')
    (e : ∀ w : ι → ℚ, (∀ i, w i ∈ Set.Icc 1 2) → ∃ M : Tuple Ω G P ι, Disjoint U M.sites ∧ (∀ i, M.frame i ∈ F.frames ∧ ∀ b, (M.frame i).width b = w i) ∧
      ∀ k ≤ 2 * G.m * Fintype.card ι, Y.gap M (a + k) = 0) : Y.IsExact F U 2 (a + 2 * G.m * Fintype.card ι) := fun w big => by
  obtain _ | _ := isEmpty_or_nonempty ι
  · exact (e w (by simp)).imp fun _ k => ⟨k.1, k.2.1, k.2.2 _ le_rfl⟩
  generalize dim : 2 * G.m * Fintype.card ι = D at e
  obtain ⟨n, x, pos, low, top⟩ : ∃ (n : ℕ) (x : ι → ℚ), (∀ i, 0 < x i) ∧ (∀ i, D * x i ≤ 1) ∧ ∀ i, 1 + n * x i = w i := by
    obtain ⟨n, z, l⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun i => tendsto_natCast_atTop_atTop.eventually_ge_atTop (D * (w i - 1)))).exists
    exact ⟨n, fun i => (w i - 1) / n, fun i => div_pos (by linarith [show 2 ≤ w i from mod_cast big i]) (by positivity),
      fun i => by rw [← mul_div_assoc]; exact div_le_one_of_le₀ (l i) (by simp), fun i => by field_simp; ring⟩
  obtain ⟨A, mem, width, d⟩ := F.exists_tuple u (w := fun c : Option (Fin n) × ι => fun _ => c.1.elim 1 fun _ => x c.2) (by rintro ⟨_ | _, i⟩ _ <;> simp [pos])
  let B : StarFamily ι (Fin n) S := ⟨fun j => ⟨fun i => A.frame (j, i), fun _ _ k => A.disjoint (by simpa)⟩, fun _ _ => F.subset (mem _),
    fun _ _ k => Set.disjoint_iUnion_left.2 fun _ => Set.disjoint_iUnion_right.2 fun _ => A.disjoint (by simp [k])⟩
  have off j : Disjoint U (B.T j).sites := Set.disjoint_iUnion_right.2 fun _ => d.mono_right (A.subset_sites _)
  have one (k : ℕ) (i) : 1 ≤ 1 + k * x i := le_add_of_nonneg_right (mul_nonneg (by simp) (pos i).le)
  have (s : Finset (Fin n)) : ∃ M : Tuple Ω G P ι, Disjoint U M.sites ∧ (∀ i, M.frame i ∈ F.frames ∧ ∀ b, (M.frame i).width b = (1 + #s * x i : ℚ)) ∧
      (#s ≤ D → ∀ k ≤ D, Y.gap M (a + k) = 0) := by
    by_cases l : #s ≤ D
    · exact (e _ fun i => ⟨one #s i, by have := pos i; grw [l, low]; norm_num⟩).imp fun _ k => ⟨k.1, k.2.1, fun _ => k.2.2⟩
    obtain ⟨M, m, w, d⟩ := F.exists_tuple u (w := fun i _ => (1 + #s * x i : ℚ)) fun i _ => Rat.cast_pos.2 (one_pos.trans_le (one _ i))
    exact ⟨M, d, fun i => ⟨m i, congrFun (w i)⟩, by simp [l]⟩
  choose N d k zero using this
  refine ⟨N univ, d _, by simpa only [card_fin, top] using k univ, gap_top y q h sub u off (leaves_off B off)
    ⟨off _, fun _ => mem _, by simp [B, width]⟩ (fun s => ⟨d s, (k s · |>.1), fun i b => by rw [(k s i).2]; exact_mod_cast one _ i⟩) (fun s i => ?_) dim zero _⟩
  ext b; simp [k, StarFamily.width_eq, B, width]

end SteinbergForms.Cycle
