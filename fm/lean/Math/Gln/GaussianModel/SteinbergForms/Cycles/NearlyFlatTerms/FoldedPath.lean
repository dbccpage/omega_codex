import Gln.GaussianModel.SteinbergForms.Cycles.NearlyFlatTerms.PairingContraction
import Gln.GaussianModel.SteinbergForms.Cycles.FlatTermDecomposition

noncomputable section
namespace SteinbergForms.Cycle.Joint
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} {F : S.Ground} {U V : Set Site} {v : ℝ}
  {Y : Term Ω G P Bool Unit} {l : List (Stop Ω G P Bool)} {a a' b : Stop Ω G P Unit} {m : List (Stop Ω G P Unit)} {ψ : Cell G} {Z E x : Ω.Sub Unit}
  {ds es : List (Ω.Sub Unit)}
set_option linter.unusedSectionVars false

def Sums (Z : Ω.Sub Unit) (es : List (Ω.Sub Unit)) (x : Ω.Sub Unit) : Prop := ∃ ds ⊆ es, Z ⊓ x = meets Z ds

theorem Sums.of_mem (m : x ∈ es) : Sums Z es x := ⟨[x], by simpa⟩
theorem Sums.mono : Sums Z ds x → ds ⊆ es → Sums Z es x | ⟨d, l, e⟩, k => ⟨d, List.Subset.trans l k, e⟩

theorem Sums.inf : Sums Z es x → On U Z → (∀ x ∈ es, On U x) → On Uᶜ E → Sums (Z ⊓ E) es x
  | ⟨d, l, h⟩, z, o, e => ⟨d, l, by rw [inf_right_comm, h, (meets_inf (On.indep_compl z e) fun x m => On.indep_compl (o x (l m)) e).2]⟩

theorem _root_.SteinbergForms.Cycle.Distributes.sums (h : Distributes {y | y ∈ es.map (Z ⊓ ·)}) (s : ∀ x ∈ ds, Sums Z es x) : Distributes {y | y ∈ ds.map (Z ⊓ ·)} := by
  obtain ⟨L, m, d⟩ := h.insert_bot
  refine ⟨L, List.forall_mem_map.2 fun x k => ?_, d⟩
  obtain ⟨l, i, e⟩ := s x k; rw [e]; clear e
  induction l with
  | nil => exact m (.inl rfl)
  | cons y l r => rw [List.cons_subset] at i; rw [meets, pow_unit]; exact L.sup_mem (m (.inr (List.mem_map_of_mem (f := (Z ⊓ ·)) i.1))) (r i.2)

def couple (a b : Stop Ω G P Unit) (ψ : Cell G) (d : Disjoint a.sites b.sites) : Stop Ω G P Bool where
  frame := (cond · (b.frame ()) (a.frame ()))
  disjoint := by rw [sites_eq, sites_eq] at d; simp [Pairwise, d, d.symm]
  cell := (cond · (b.cell ()) ψ)

@[simp] theorem couple_space {d} : (couple a b ψ d).space = a.space ⊓ b.space := by simp [Tuple.space, couple, inf_comm]
@[simp] theorem couple_sites {d} : (couple a b ψ d).sites = a.sites ∪ b.sites := by rw [sites_eq, sites_eq]; ext; simp [Tuple.sites, couple]

variable (S) in
def IsThinCell (ψ : Cell G) : Prop := ψ.supp ⊆ S.nhd ∧ ∀ a, 2 * S.bound * ψ.peak a ≤ 1

theorem isSlim_couple {d} (s : a.IsSlim F v) (t : b.IsSlim F v) (h : IsThinCell S ψ) : (couple a b ψ d).IsSlim F v :=
  ⟨Bool.rec (s.mem _) (t.mem _), Bool.rec (s.width _) (t.width _), Bool.rec h.1 (t.small _), Bool.rec h.2 (t.peak _)⟩

structure Folded (Y : Term Ω G P Bool Unit) (l : List (Stop Ω G P Bool)) (a : Stop Ω G P Unit) (m : List (Stop Ω G P Unit)) (ψ : Cell G) : Prop where
  last : ∃ d, l.getLastD Y.toStop = couple a (m.getLastD a) ψ d
  top : Y.top ⊓ spaces l = spaces (a :: m)
  sites : Y.sites ∪ sitesOf l = sitesOf (a :: m)
  sums : ∀ x ∈ Y.rel :: edges Y.toStop l, Sums (spaces (a :: m)) (edges a m) x
  cover : ∀ D ∈ edges a m, ∃ x ∈ Y.rel :: edges Y.toStop l, spaces (a :: m) ⊓ D ≤ x

theorem Folded.step (h : Folded Y l a m (a'.cell ()).star) (o : Disjoint (sitesOf (a :: m)) (a'.sites ∪ b.sites)) (d : Disjoint a'.sites b.sites)
    (y : (Y.along l).Valid F (sitesOf (a :: m))) : Folded Y (l ++ [couple a' b ψ d]) a' (a :: m ++ [b]) ψ := by
  obtain ⟨c, last⟩ := h.last
  have sp : spaces (a' :: (a :: m ++ [b])) = spaces (a :: m) ⊓ (a'.space ⊓ b.space) := by simp; ac_rfl
  have ed : edges a' (a :: m ++ [b]) = a'.edgeDiagonal a.toTuple id 1 :: (edges a m ++ [(m.getLastD a).edgeDiagonal b.toTuple id 1]) := by simp [edges_append, -List.getLastD_eq_getLast?]
  have new : spaces (a' :: (a :: m ++ [b])) ⊓ (l.getLastD Y.toStop).edgeDiagonal (couple a' b ψ d).toTuple id 1 =
      meets (spaces (a' :: (a :: m ++ [b]))) [a'.edgeDiagonal a.toTuple id 1, (m.getLastD a).edgeDiagonal b.toTuple id 1] := by
    have t : spaces (a :: m) = (Y.along l).top := by rw [Term.along_top, pow_unit, h.top]
    have s := y.on_source
    rw [sp, t, Term.top]; rw [Term.along_toStop, last] at s ⊢; generalize m.getLastD a = z at c s ⊢
    have e : (couple a z (a'.cell ()).star c).edgeDiagonal (couple a' b ψ d).toTuple id 1 =
        meets (a.space ⊓ z.space ⊓ (a'.space ⊓ b.space)) [a'.edgeDiagonal a.toTuple id 1, z.edgeDiagonal b.toTuple id 1] := by
      rw [Stop.edgeDiagonal, couple_space, couple_space]; simp [couple, diagonalSum_eq_translate, sup_comm]
    rw [couple_sites] at s
    rw [e, pow_unit, couple_space, inf_assoc (Term.source _), inf_assoc (Term.source _),
      inf_eq_right.2 (meets_le (a.space ⊓ z.space ⊓ (a'.space ⊓ b.space))), inf_comm (Term.source _), inf_comm (Term.source _)]
    exact (meets_inf (by sites [a.on_space, z.on_space, a'.on_space, b.on_space]) (List.forall_mem_cons.2 ⟨by sites [a'.on_path_relations a.toTuple id 1],
      List.forall_mem_singleton.2 (by sites [z.on_path_relations b.toTuple id 1])⟩)).2
  have mem {x} : x ∈ Y.rel :: edges Y.toStop (l ++ [couple a' b ψ d]) ↔
      x ∈ Y.rel :: edges Y.toStop l ∨ x = (l.getLastD Y.toStop).edgeDiagonal (couple a' b ψ d).toTuple id 1 := by simp [edges_append, or_assoc]
  refine ⟨by simpa only [List.getLastD_concat, exists_prop, and_true], by rw [sp, ← h.top]; simp [inf_assoc], ?_, fun x k => ?_, fun D k => ?_⟩
  · rw [sitesOf_append, ← Set.union_assoc, h.sites]; simp; ac_rfl
  · obtain k | rfl := mem.1 k
    · rw [sp, ed]; exact ((h.sums x k).inf (on_spaces _) (fun _ => on_edges) (by sites [a'.on_space, b.on_space])).mono (by simp)
    · exact ⟨_, by rw [ed]; simp, new⟩
  · by_cases i : D ∈ edges a m
    · exact (h.cover D i).imp fun x j => ⟨mem.2 (.inl j.1), le_trans (inf_le_inf_right _ (sp.trans_le inf_le_left)) j.2⟩
    · exact ⟨_, mem.2 (.inr rfl), (le_meets (by rw [ed] at k; simpa [i] using k)).trans (new.ge.trans inf_le_right)⟩

theorem exists_folded (n : ℕ) (p : IsPath F v ∅ (a :: m)) (len : m.length = 2 * n + 1) (s : ∀ T ∈ a :: m, IsThinCell S (T.cell ()).star) (t : IsThinCell S ψ) :
    ∃ Y l, Folded Y l a m ψ ∧ Y.Valid F Y.sites ∧ Y.IsSlim F v ∧ IsPath F v Y.sites l ∧ l.length = n := by
  induction n generalizing a m ψ with
  | zero =>
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.1 len
    have d : Disjoint a.sites b.sites := by simpa using p.2.2.2.1
    have w := isSlim_couple (d := d) p.1 p.2.2.1 t
    exact ⟨⟨couple a b ψ d, ⊤, a.edgeDiagonal b.toTuple id 1⟩, [], ⟨⟨d, rfl⟩, by simp [Term.top], by simp, fun _ => .of_mem, fun D m => ⟨D, m, inf_le_right⟩⟩,
      ⟨w.mem, w.fits w, ⟨Class.top _, a.const_starRelations _ _ _ p.1.mem p.2.2.1.mem d (p.1.fits p.1) (p.1.fits p.2.2.1)⟩, le_rfl, Class.top _,
        by simpa using a.on_path_relations b.toTuple id 1, by simpa [Term.top] using a.diagonalSum_le_inf b.toTuple id 1⟩, w, trivial, rfl⟩
  | succ n r =>
    obtain _ | ⟨c, m⟩ := m; simp at len
    obtain rfl | ⟨m, b, rfl⟩ := m.eq_nil_or_concat'; simp at len
    obtain ⟨q, w, o, -⟩ := (isPath_append (l := c :: m)).1 p.2.2
    rw [Set.empty_union] at q o; rw [Set.disjoint_union_left] at o
    obtain ⟨Y, l, f, y, z, k, e⟩ := r (q.anti (Set.empty_subset _)) (by simp at len; omega) (fun T i => s T (by simp at i ⊢; tauto)) (s a (by simp))
    have off := q.disjoint.symm.union_right o.2
    exact ⟨Y, _, f.step off o.1 (f.sites ▸ (y.along z k).1), y, z, isPath_append.2 ⟨k, isSlim_couple p.1 w t, by rwa [f.sites, couple_sites], trivial⟩, by simpa⟩

theorem Folded.flat [IsRich Ω] [S.Smooth] (h : Folded Y l a m ψ.star) (p : IsPath F v ∅ (a :: m)) (t : IsThinCell S ψ) (y : Y.Valid F Y.sites)
    (z : (Y.along l).Valid F (sitesOf (a :: m))) : Y.FlatOnFrames F Y.sites l 1 := fun w one => by
  have c := countable_sitesOf (a :: m)
  obtain ⟨A, i⟩ := F.exists_isFresh c (w := fun (_ : Unit) _ => w false) fun _ _ => one_pos.trans_le (one _)
  obtain ⟨B, j⟩ := F.exists_isFresh (c.union A.countable) (w := fun (_ : Unit) _ => w true) fun _ _ => one_pos.trans_le (one _)
  obtain ⟨o, d⟩ := Set.disjoint_union_left.1 j.off
  have f := h.step (a' := ⟨A, fun _ => ψ⟩) (b := ⟨B, 0⟩) (ψ := 0) (i.off.union_right o) d z
  have q : IsPath F (max v (max (w false) (w true))) ∅ (⟨A, fun _ => ψ⟩ :: (a :: m ++ [⟨B, 0⟩])) :=
    ⟨⟨i.mem, by simp [i.width, one], fun _ => t.1, fun _ => t.2⟩, by simp, isPath_append.2 ⟨(p.mono (le_max_left ..)).off (by simpa using i.off.symm),
      ⟨j.mem, by simp [j.width, one], by simp, by simp⟩, by rw [Set.empty_union]; exact d.union_left o, trivial⟩⟩
  refine ⟨(couple ⟨A, fun _ => ψ⟩ ⟨B, 0⟩ 0 d).toTuple, by rw [h.sites, couple_sites]; exact i.off.union_right o,
    Bool.rec ⟨i.mem _, congrFun (i.width _)⟩ ⟨j.mem _, congrFun (j.width _)⟩, ((q.distributes.mono ?_).sums f.sums).mono ?_⟩
  · exact List.forall_mem_map.2 fun D k => ⟨D, List.mem_cons_of_mem _ k, rfl⟩
  rw [← f.top, edges_append]; rintro _ (rfl | ⟨D, k, rfl⟩)
  · exact List.mem_map.2 ⟨Y.rel, by simp, by rw [inf_right_comm, inf_eq_right.2 y.rel_le]; simp⟩
  · exact List.mem_map.2 ⟨D, by rw [Term.along_toStop] at k; simp at k ⊢; tauto, by simp⟩

end SteinbergForms.Cycle.Joint
