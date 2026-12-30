import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.RiemannRoch02
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.RootModule.ChainRank
import Gln.GaussianModel.MaassForms.Factor.Basic

namespace SteinbergRankThree.Picard.Modules

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hodge Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var}
  {u : ℕ → ℝ} {𝓛 : LeafFamily v} {β : Profile G} {p : Pair v u β} {X : ℕ → Ω.Sub Unit} {r r' : ℕ → Root Ω G P} {Q Q' : ℕ → Set Site}

noncomputable abbrev ThinBranchSequence.root (B : ThinBranchSequence 𝓛 u) (n : ℕ) : Root Ω G P := (B.b n).toRoot B.k

theorem Branch.exc_ties_sup_inf_space {J} (b : Branch 𝓛 J) {k} {T : Frame Ω G P} {Y Z C : Ω.Sub Unit} (y : Y ≤ b.space k) (d : Disjoint b.sites T.sites)
    (z : On b.sitesᶜ Z) (c : On b.sitesᶜ C) : exc Y (b.branchRelations k T β ⊔ Z ⊔ C ⊓ b.space k) = exc Y (b.branchRelations k T β ⊔ Z ⊔ C) := by
  let L (j) := (b.leaf j).frame (k j)
  have off {X : Ω.Sub Unit} {R} (x : On b.sitesᶜ X) (l : R ⊆ b.sites) : On Rᶜ X := On.mono x (Set.compl_subset_compl.2 l)
  have ind {X : Ω.Sub Unit} {F : Frame Ω G P} (x : On F.sitesᶜ X) := On.indep x F.on_space disjoint_compl_left
  have root (j) : b.root.sites ⊆ (L j).sitesᶜ := ((b.apart j).mono_right (Leaf.sites_le ..)).subset_compl_right
  have leaf {i j} (n : i ≠ j) : (L i).sites ⊆ (L j).sitesᶜ := ((b.disjoint n).mono (Leaf.sites_le ..) (Leaf.sites_le ..)).subset_compl_right
  rw [Branch.space, Stars.spaces]
  induction (Finset.univ : Finset (Fin J)) using Finset.induction with
  | empty =>
    simpa using Lower.exc_sup_inf_of_indep (b.branchRelations k T β) Z (y.trans inf_le_left) rfl (by simp [Branch.branchRelations, Stars.starRelations₂]) (ind (off z b.root_le)) (ind (off c b.root_le))
  | insert j s n h =>
    rw [← h, Finset.inf_insert, inf_comm (L j).space, ← inf_assoc b.root.space, ← inf_assoc C]
    refine Lower.exc_sup_inf_of_indep (b.root.D (L j) (b.α j)) (b.root.D T β ⊔ (Finset.univ.erase j).sup (fun i => b.root.D (L i) (b.α i)) ⊔ Z)
      (y.trans (inf_le_of_right_le (Finset.inf_le (Finset.mem_univ j)))) ?_ (Frame.D_le_right ..) (ind ?_) (ind ?_)
    · conv_lhs => rw [Branch.branchRelations, Stars.starRelations₂, ← Finset.insert_erase (Finset.mem_univ j), Finset.sup_insert, sup_left_comm, sup_assoc]
    · exact Class.sup _ (Class.sup _ (On.mono (Frame.on_D ..) (Set.union_subset (root j) (d.mono_left (b.frame_le ..)).subset_compl_left))
        (Class.finsetSup _ fun i m => On.mono (Frame.on_D ..) (Set.union_subset (root j) (leaf (Finset.ne_of_mem_erase m))))) (off z (b.frame_le _ _))
    · exact Class.inf _ (off c (b.frame_le _ _)) (Class.inf _ (On.mono b.root.on_space (root j))
        (Class.finsetInf _ fun i m => On.mono (L i).on_space (leaf (ne_of_mem_of_not_mem m n))))

theorem Sized.wide {w} {T : ℕ → Frame Ω G P} (s : ∀ n, Sized v (u n) w (T n)) (p : ∀ n, 0 < u n) : Wide v u T := by
  obtain ⟨c, m, t⟩ := (isCompact_Icc (a := 1) (b := w)).ultrafilter_le_nhds' ((hyperfilter ℕ).map fun n => (T n).width / u n)
    (Ultrafilter.mem_map.2 (univ_mem' fun n => ⟨(one_le_div (p n)).2 (s n).lo, (div_le_iff₀ (p n)).2 (s n).hi⟩))
  exact ⟨fun n => (s n).mem, fun n => (s n).lo, c, one_pos.trans_le m.1, t⟩

namespace Pair

variable (p) in
theorem wide : Wide v u p.T := Sized.wide p.sized fun n => one_pos.trans_le (p.one_le n)

variable (𝓛 p X r' Q') in
def Tests : Prop := ∃ Y κ, NetsExactOnTests u 𝓛 β p.T Y κ ∧ (∀ n, (Y n).sites ⊆ p.R n ∪ Q' n) ∧
  ∀ᶠ n in hyperfilter ℕ, ∀ r : ℕ → Root Ω G P, (Y n).count (u n • β) (r n) / κ n = p.rank X r r' n

namespace HasExactLeafNets

variable (x : p.HasExactLeafNets 𝓛 X)

abbrev sheaves (n : ℕ) : Sheaves v Bool Unit where
  frame _ i := cond i (p.T n) (p.T' n)
  space _ := X n
  unit i := (cond i (p.T n) (p.T' n)).unit
  sites := p.R n
  countable := p.countable n
  mem _ := Bool.rec (p.sized' n).mem (p.sized n).mem
  unit_eq _ _ := rfl
  sites_le _ := Bool.rec (p.le' n) (p.le n)
  disjoint _ := by simp [Pairwise, p.disjoint n, (p.disjoint n).symm]
  const _ := x.const n
  «on» _ := x.on n
  le _ := Bool.rec ((x.le n).trans inf_le_right) ((x.le n).trans inf_le_left)

include x

theorem tests_of_relations (c : ∀ n, (Q' n).Countable) (d : ∀ n, Disjoint (p.R n) (Q' n)) (pos : ∀ n, 0 < (r' n).unit)
    (fine : ∀ᶠ n in hyperfilter ℕ, ((r' n).part (u n • β) (Q' n)).Fine v (p.T' n))
    (size : ∃ C, ∀ᶠ n in hyperfilter ℕ, exc ((p.T' n).space ⊓ (r' n).source) ((r' n).rootRelations (p.T' n) (u n • β)) ≤ C * ((p.T' n).unit * u n ^ 2 * (r' n).unit))
    (leaf : ∀ B : ThinBranchSequence 𝓛 u, p.Apart (fun n => (B.b n).sites) Q' → ∀ j, Nearly (fun n e => ((B.b n).leaf j).op (B.k j + e))
      (fun n e => X n ⊓ ((B.b n).space (B.k + Pi.single j e) ⊓ (r' n).source))
      (fun n e => (B.b n).branchRelations (B.k + Pi.single j e) (p.T n) (u n • β) ⊔ (r' n).rootRelations (p.T' n) (u n • β)) (p.unit B.root r')) : p.Tests 𝓛 X r' Q' := by
  have ex (n) : ∃ Y : Test v 0, Y.frame 0 = p.T n ∧ Y.sites = p.R n ∪ Q' n ∧ (((r' n).part (u n • β) (Q' n)).Fine v (p.T' n) →
      Y.space 0 = X n ⊓ (r' n).source ∧ Y.coef 0 = (p.T' n).space ⊓ (r' n).source ∧ Y.rel 0 = (r' n).rootRelations (p.T' n) (u n • β)) := by
    by_cases f : ((r' n).part (u n • β) (Q' n)).Fine v (p.T' n)
    · obtain ⟨Y, a, b, -, e⟩ := Sheaves.Aside.exists_test (M := x.sheaves n) (s := {false}) (j := true) (h := 0) (Q := (cond · ∅ (Q' n))) (d := default) (t := 0)
        (p := fun _ _ => (r' n).part (u n • β) (Q' n)) ⟨by simp [f], nofun, nofun, nofun, nofun, nofun⟩ ⟨by simp [c], by simp [d], by simp [Pairwise]⟩ (by simp)
      exact ⟨Y, by simp [a], by simp [b], fun _ => by simpa [Sheaves.top, Sheaves.bot, Sheaves.ambient] using e⟩
    · exact ⟨.zero _ _ ((p.countable n).union (c n)) (fun _ => (p.sized n).mem) fun _ => (p.le n).trans Set.subset_union_left, rfl, rfl, fun y => (f y).elim⟩
  choose Y fr si eq using ex
  have := Divisor.area_pos.2 p.cell.ne_zero
  refine ⟨Y, fun n => β.area ^ 2 * ((p.T n).unit * u n ^ 2) * ((p.T' n).unit * u n ^ 2 * (r' n).unit), ⟨fr, fun n => ?_, ?_, fun {I b} t o k j ε e => ?_⟩,
    fun n => (si n).le, fine.mono fun n f r => ?_⟩
  · have := pos n; have := p.one_le n; have := (p.T n).unit_pos; have := (p.T' n).unit_pos; positivity
  · obtain ⟨C, l⟩ := size
    refine ⟨4 * C / β.area ^ 2, ?_⟩
    filter_upwards [l, fine] with n l f
    have := (p.T n).unit_pos; have := (p.T n).width_pos
    simp only [eq n f, Frame.rk_space]
    grw [(p.sized n).hi, l]
    exacts [le_of_eq (by field), exc_nonneg ..]
  · simp only [si, Set.disjoint_union_right] at o
    filter_upwards [leaf ⟨I, b, t, k⟩ ⟨fun n => (o n).1.symm, d, fun n => (o n).2⟩ j ε e, fine] with n y f
    simp only [eq n f]
    exact y.of_eq (le_of_eq (by simp only [unit, Branch.toRoot_unit]; ring)) (fun _ _ => rfl) (fun _ _ => by ac_rfl) fun _ _ => sup_comm ..
  · simp only [Test.count, eq n f, fr, rank, unit, div_div]
    congr 1; exacts [by ac_rfl, by ring]

theorem tests_root_of_disjoint_sites (B : ThinBranchSequence 𝓛 u) (d : ∀ n, Disjoint (p.R n) (B.b n).sites) : p.Tests 𝓛 X B.root fun n => (B.b n).sites := by
  have o (n) := (d n).symm.mono_right (p.le' n)
  refine x.tests_of_relations (fun _ => Branch.countable _) d (fun _ => Branch.unit_pos _)
    ((B.thin.hangs B.k p.large p.cell p.swap.wide o).mono fun _ h => h.fine) (B.thin.size B.k p.large p.cell p.swap.wide o) fun A a j ε e => ?_
  refine (x.exact A B a j).mono fun n y => y.of_eq ?_ (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl
  have := β.area_nonneg; have := (p.T n).unit_pos; have := (p.T' n).unit_pos; have := (A.b n).unit_pos; have := (B.b n).unit_pos
  simp only [unit, Branch.toRoot_unit]; positivity

variable [IsRich Ω]

theorem aside (B : ThinBranchSequence 𝓛 u) (d : ∀ n, Disjoint (p.R n) (B.b n).sites) (j) : ∀ᶠ n in hyperfilter ℕ,
    (x.sheaves n).Aside {true} (cond · (B.b n).sites (Q' n)) (fun _ => ()) (fun e => ((B.b n).leaf j).op (B.k j + e))
      (fun e _ => (B.b n).part (B.k + Pi.single j e) (u n • β)) false := by
  filter_upwards [(Set.finite_Iic 𝓛.h).eventually_all.2 fun e _ =>
    B.thin.hangs (B.k + Pi.single j e) p.large p.cell p.wide fun n => (d n).symm.mono_right (p.le n)] with n y
  have op := ((B.b n).leaf j).on_op
  have off := (d n).symm.mono_left ((B.b n).leaf_le j)
  refine ⟨fun l => by simpa using (y _ l).fine, fun c _ => On.mono (op _ c) (((B.b n).leaf_le j).trans (by simp)),
    fun c _ => .of_off (Leaf.isLocal ..).const (op _ c) (off.mono_right (p.le' n)), fun c _ => image_le_of_off (op _ c) (x.on n) off, fun {e} c l => ?_,
    fun {e _} c c' _ m => ((B.b n).leaf j).acts.comm c c' ?_⟩
  · simpa using (y e l.le).takes_leaf (y (e + 1) l) (j := j) (by simp [Pi.single_add, add_assoc]) c
  · rw [Sheaves.top, Finset.inf_singleton] at m
    simpa using Finset.inf_le (f := fun i => (((B.b n).leaf i).frame ((B.raise j e).k i)).space) (Finset.mem_univ j) m.2.2

theorem tests_of_isFlat (x' : p.swap.HasExactLeafNets 𝓛 X) (h : IsBoundedRootSequence v u Q' r') (d : ∀ n, Disjoint (p.R n) (Q' n))
    (f : IsFlat 𝓛 𝓛.h u β (fun n _ => p.T' n) r') : p.Tests 𝓛 X r' Q' := by
  have area := Divisor.area_pos.2 p.cell.ne_zero
  have rk (n) : rk (p.T' n).space ≤ 4 * ((p.T' n).unit * u n ^ 2) := by
    have := (p.T' n).unit_pos; have := (p.T' n).width_pos
    grw [Frame.rk_space, (p.sized' n).hi]; linarith
  refine x.tests_of_relations h.countable d (fun n => (h.lies n).unit_pos) (.of_forall fun n => (h.lies n).fine (p.cell.fits (v.subset (h.lies n).mem) (h.width n).ge)
    (p.sized' n).mem (p.cell.fits (v.subset (p.sized' n).mem) (p.sized' n).lo) ((d n).symm.mono_right (p.le' n))) ?_ fun B a j => ?_
  · obtain ⟨C, l⟩ := h.size
    exact ⟨4 * C, l.mono fun n l => ((h.lies n).excess_rootRelations_le ((d n).mono_left (p.le' n)) _).trans <|
      (mul_le_mul (rk n) l (exc_nonneg ..) ((rk_nonneg _).trans (rk n))).trans_eq (by ring)⟩
  have := IsFlat.step (M := x.sheaves) (d := fun _ => ()) (j := false) f (s := {true}) (Q := fun n i => cond i (B.b n).sites (Q' n))
    (ρ := fun n => β.area ^ 2 * ((p.T' n).unit * u n ^ 2)) (κ := fun i n => (cond i (p.T n) (p.T' n)).unit * u n ^ 2 * (B.b n).unit) (by simp)
    (fun n => ⟨Bool.rec (h.countable n) (Branch.countable _), Bool.rec (d n) (a.left n), by simp [Pairwise, a.roots n, (a.roots n).symm]⟩) h.lies
    (x.aside B a.left j) (fun n => ?_) (fun _ _ => ⟨4 / β.area ^ 2, fun n => (rk n).trans_eq (by field)⟩) (fun e _ i => ?_) fun I b t off k => ?_
  · simp only [Sheaves.top, Sheaves.bot, Finset.inf_singleton, Finset.sup_singleton, Finset.prod_singleton, inf_assoc, Bool.cond_true] at this
    exact fun ε e => (this ε e).mono fun n y => y.of_eq (le_of_eq (by simp only [unit, Branch.toRoot_unit]; ring)) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl
  · have := p.one_le n; have := (p.T n).unit_pos; have := (p.T' n).unit_pos; have := (B.b n).unit_pos
    simp only [Finset.prod_singleton, Bool.cond_true]; positivity
  · have w : Wide v u fun n => cond i (p.T n) (p.T' n) := by cases i; exacts [p.swap.wide, p.wide]
    simp only [Branch.part]
    with_reducible refine B.thin.size _ p.large p.cell w fun n => ?_
    exact (a.left n).symm.mono_right ((x.sheaves n).sites_le () i)
  simp only [Finset.set_biUnion_singleton, Set.disjoint_union_right] at off
  have pos {ε : ℝ} (e : 0 < ε) (n) : 0 ≤ ε * (β.area ^ 2 * ((p.T' n).unit * u n ^ 2) * ((p.T n).unit * u n ^ 2 * (B.b n).unit) * (b n).unit) := by
    have := (p.T n).unit_pos; have := (p.T' n).unit_pos; have := (B.b n).unit_pos; have := (b n).unit_pos; positivity
  simp only [Sheaves.top, Sheaves.bot, Finset.inf_singleton, Finset.sup_singleton, Finset.prod_singleton, inf_assoc]
  exact ⟨fun ε e => (x.exact B ⟨I, b, t, k⟩ ⟨a.left, fun n => (off n).1.symm, fun n => (off n).2.symm⟩ j).mono fun n y =>
      y.of_eq (pos e n) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl,
    fun c _ l ε e => (x'.exact ⟨I, b, t, k⟩ (B.raise j c) ⟨fun n => (off n).1.symm, a.left, fun n => (off n).2⟩ l).mono fun n y =>
      y.of_eq (pos e n) (fun _ _ => rfl) (fun _ _ => congrArg _ (inf_comm ..)) fun _ _ => sup_comm ..⟩

end HasExactLeafNets

theorem rank_add_corank_le (l : ∀ n, X n ≤ p.whole n) (h : IsBoundedRootSequence v u Q r) (h' : IsBoundedRootSequence v u Q' r') (n) :
    p.rank X r r' n + p.corank X r r' n ≤ p.rank p.whole r r' n := by
  have := β.area_nonneg; have := (p.T n).unit_pos; have := (p.T' n).unit_pos; have := (h.lies n).unit_pos; have := (h'.lies n).unit_pos
  rw [rank, corank, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (by unfold unit; positivity)
  rw [← sup_eq_left.2 (inf_le_inf_right _ (l n)), Factor.excess_sup_left₃, add_comm]
  exact add_le_add (excess_mono₃ le_rfl (sup_le_sup_right inf_le_left _)) le_rfl

theorem rank_add_corank (o : ∀ n, On (p.R n) (X n)) (l : ∀ n, X n ≤ p.whole n) (B B' : ThinBranchSequence 𝓛 u)
    (a : p.Apart (fun n => (B.b n).sites) fun n => (B'.b n).sites) (n) :
    p.rank X B.root B'.root n + p.corank X B.root B'.root n = p.rank p.whole B.root B'.root n := by
  have off {B : ThinBranchSequence 𝓛 u} {T : Frame Ω G P} {Q} (t : Disjoint T.sites Q) (b : Disjoint (B.b n).sites Q) : On Qᶜ ((B.b n).branchRelations B.k T (u n • β)) :=
    Class.sup _ (On.mono (Frame.on_D ..) ((b.mono_left (Branch.root_le _)).union_left t).subset_compl_right) (On.mono (Branch.on_inner ..) b.subset_compl_right)
  rw [rank, rank, corank, ← add_div, ← sup_eq_left.2 (inf_le_inf_right _ (l n)), Factor.excess_sup_left₃, add_comm, number]
  congr 2
  change exc (_ ⊓ ((B.b n).space _ ⊓ (B'.b n).space _)) (_ ⊔ ((B.b n).branchRelations .. ⊔ (B'.b n).branchRelations ..)) =
    exc (_ ⊓ ((B.b n).space _ ⊓ (B'.b n).space _)) (_ ⊓ ((B.b n).space _ ⊓ (B'.b n).space _) ⊔ ((B.b n).branchRelations .. ⊔ (B'.b n).branchRelations ..))
  rw [sup_comm (X n), ← (B.b n).exc_ties_sup_inf_space (inf_le_of_right_le inf_le_left) ((a.left n).symm.mono_right (p.le n))
    (off ((a.left n).mono_left (p.le' n)) (a.roots n).symm) (On.compl (o n) (a.left n).symm), sup_comm ((B.b n).branchRelations ..),
    ← (B'.b n).exc_ties_sup_inf_space (inf_le_of_right_le inf_le_right) ((a.right n).symm.mono_right (p.le' n)) (off ((a.right n).mono_left (p.le n)) (a.roots n))
      (Class.inf _ (On.compl (o n) (a.right n).symm) (On.compl (Branch.on_space ..) (a.roots n).symm))]
  unfold whole; ac_rfl

end Pair

end SteinbergRankThree.Picard.Modules
