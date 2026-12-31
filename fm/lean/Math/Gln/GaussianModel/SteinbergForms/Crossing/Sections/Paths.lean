import Gln.GaussianModel.SteinbergForms.Crossing.Sections.PathRelationsRegularShort
import Gln.GaussianModel.SteinbergForms.Lifting.AbsoluteField.FrameAvoidance
noncomputable section
namespace SteinbergForms.Sections
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filter Topology Filling Cover Lifting _root_.SteinbergForms.Cycle
open Filling.Divisor (hodge)
variable {G : DimGroup} {Ω : Lin} [Tensor Ω] [Complete Ω] {P : Type} [MulAction G P] {V : Variety Ω G P} {F : V.Ground} {S U W : Set Site} {β : ℕ → Cell G}
set_option linter.unusedSectionVars false

abbrev alone (T : Frame Ω G P) : Tuple Ω G P Unit := ⟨fun _ => T, Subsingleton.pairwise⟩

@[simp] theorem sites_alone (T : Frame Ω G P) : (alone T).sites = T.sites := Set.iUnion_const (ι := Unit) T.sites
@[simp] theorem space_alone (T : Frame Ω G P) : (alone T).space = T.space := by simp [Tuple.space]

theorem relations_alone_eq_D (T M : Frame Ω G P) (α : Cell G) : Stop.edgeDiagonal ⟨alone T, fun _ => α.star⟩ (alone M) id (fun _ => 1) = T.D M α := by
  simp [Stop.edgeDiagonal, Frame.D_star, Frame.D_le_left, Frame.D_le_right]

theorem isSlim_alone {T : Frame Ω G P} {α : Cell G} {v} (m : T ∈ F.frames) (w : ∀ a, T.width a ∈ Set.Icc 1 v) (s : Cyc.FitsUnitWidthFrames V α) : Stop.IsSlim ⟨alone T, fun _ => α⟩ F v :=
  ⟨fun _ => m, fun _ => w, fun _ => s.1, fun _ => s.2⟩

variable (F W) in
structure Line where
  T : ℕ → Frame Ω G P
  mem (t : ℕ) : T t ∈ F.frames
  ω : Width
  bounds (a : Fin 2) : ω a ∈ Set.Icc 1 2
  width (t : ℕ) : (T t).width = ω
  sub (t : ℕ) : (T t).sites ⊆ W
  apart : Pairwise fun s t => Disjoint (T s).sites (T t).sites

theorem exists_inside (h : W.Infinite) {w : Width} (p : w.Pos) : ∃ T ∈ F.frames, T.width = w ∧ T.sites ⊆ W := by
  obtain ⟨T, m, e⟩ := F.exists_frame p
  obtain ⟨g, -, le⟩ := Twigs.exists_perm_into (R := W) Set.countable_empty T.countable (by simpa)
  exact ⟨T.move g, F.move_mem m g, e, le.trans (by simp)⟩

theorem exists_line (u : U.Countable) : ∃ W : Set Site, W.Countable ∧ Disjoint U W ∧ ∀ ω : Width, (∀ a, ω a ∈ Set.Icc 1 2) → ∃ ℓ : Line F W, ℓ.ω = ω := by
  obtain ⟨W, h, d⟩ := Twigs.exists_spares (W := fun _ : ℕ => ∅) (by simp) (by simp [Pairwise]) u (by simp)
  refine ⟨_, Set.countable_iUnion (h · |>.2.2.1), Set.disjoint_iUnion_right.2 (h · |>.2.2.2), fun ω b => ?_⟩
  choose T m e sub using fun t => exists_inside (F := F) ((h t).2.1.mono Set.sdiff_subset) fun a => one_pos.trans_le (b a).1
  exact ⟨⟨T, m, ω, b, e, fun t => Set.subset_iUnion_of_subset t (sub t), fun s t n => (d n).mono (sub s) (sub t)⟩, rfl⟩

namespace Line
variable (ℓ : Line F W) (β)

theorem width_mem (t a) : (ℓ.T t).width a ∈ Set.Icc 1 2 := ℓ.width t ▸ ℓ.bounds a
theorem one_le (t) : 1 ≤ (ℓ.T t).width := (ℓ.width_mem t · |>.1)

abbrev stop (t : ℕ) : Stop Ω G P Unit := ⟨alone (ℓ.T t), fun _ => (β t).star⟩

def path : ℕ → List (Stop Ω G P Unit) | 0 => [] | t + 1 => ℓ.stop β t :: path t

abbrev shift (d : ℕ) : Line F W := ⟨fun t => ℓ.T (d + t), fun _ => ℓ.mem _, ℓ.ω, ℓ.bounds, fun _ => ℓ.width _, fun _ => ℓ.sub _, fun _ _ n => ℓ.apart (by omega)⟩

@[simp] theorem length_path (L) : (ℓ.path β L).length = L := by induction L <;> simp [path, *]

theorem take_path (d k) : (ℓ.path β (d + k)).take k = (ℓ.shift d).path (fun t => β (d + t)) k := by
  induction k with
  | zero => rfl
  | succ k h => exact congrArg (_ :: ·) h

theorem isPath (slim : ∀ t, Cyc.FitsUnitWidthFrames V (β t).star) (L) (d : ∀ t < L, Disjoint U (ℓ.T t).sites) : IsPath F 2 U (ℓ.path β L) := by
  induction L generalizing U with
  | zero => trivial
  | succ L h =>
    refine ⟨isSlim_alone (ℓ.mem L) (ℓ.width_mem L) (slim L), (sites_alone (ℓ.T L)).symm ▸ d L (by omega), h fun t lt => (d t (by omega)).union_left ?_⟩
    exact (sites_alone (ℓ.T L)).symm ▸ ℓ.apart lt.ne'

theorem sites_path (L) : sitesOf (ℓ.path β L) ⊆ W := by induction L <;> simp [path, ℓ.sub, *]

end Line

variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] {n q : ℕ} [n.AtLeastTwo] [NeZero q] {Y : Fibre n K} {Z : Y.Pt → Bool} {D : Filling.Divisor n} {μ : Mapping G Y}

namespace Mapping

abbrev Row.cons (ρ : μ.Row S) {T} (m : T ∈ μ.var.frames) (u : U.Countable) (le : T.sites ⊆ U) (sub : U ⊆ S \ Y.sites) (d : ∀ r, Disjoint U (ρ.U r)) : μ.Row S where
  T r := r.casesOn T ρ.T
  U r := r.casesOn U (U ∪ ρ.U ·)
  countable r := r.casesOn u fun r => u.union (ρ.countable r)
  mem r := r.casesOn m ρ.mem
  sub r := r.casesOn ⟨le, Set.subset_union_left, sub⟩ fun r => ⟨(ρ.sub r).1.trans Set.subset_union_right, Set.union_subset_union_right _ (ρ.sub r).2.1, Set.union_subset sub (ρ.sub r).2.2⟩
  off r := r.casesOn ((d 0).mono_right (ρ.sub 0).1) fun r => ((d _).mono_right (ρ.sub _).1).union_left (ρ.off r)

theorem Row.rel_eq (ρ : μ.Row S) (x : ρ.chain.Links) (r) : x.rel (r + 1) = ρ.space (r + 1) ⊓ x.rel 1 ⊔ (Finset.range r).sup fun t => ρ.space (r + 1) ⊓ x.Δ (t + 1) := by
  induction r with
  | zero => simpa using (x.rel_valid 1).1
  | succ r h =>
    have mono := monotone_nat_of_le_succ (ρ.sub · |>.2.1)
    have i {X} (o : On (ρ.U (r + 1)) X) : Indep (ρ.space (r + 1) ⊓ X) (ρ.T (r + 1 + 1)).space :=
      On.indep_compl (Class.inf _ (ρ.chain.on_top _) o) (On.compl (Frame.on_space _) (ρ.off _))
    have all {s : Finset ℕ} {f : ℕ → K.Sub Unit} {N : K.Sub Unit} (h : ∀ t ∈ s, Indep (f t) N) : Indep (s.sup f) N ∧ s.sup f ⊓ N = s.sup (f · ⊓ N) := by
      induction s using Finset.cons_induction with
      | empty => exact ⟨.bot_left, by simp⟩
      | cons a s _ k => rw [Finset.forall_mem_cons] at h; simpa only [Finset.sup_cons, h.1.sup_inf (k h.2).1, (k h.2).2, and_true] using h.1.sup_left (k h.2).1
    obtain ⟨a, b⟩ := all (s := .range r) fun t m => have := Finset.mem_range.1 m; i (On.mono (x.diagonal (t + 1)).2
      (Set.union_subset ((ρ.sub _).1.trans (mono (by omega))) ((ρ.sub _).1.trans (mono (by omega)))))
    rw [Chain.Links.rel, h, (i (On.mono (x.rel_valid 1).2 (mono (by omega)))).sup_inf a, b, Finset.range_add_one, Finset.sup_insert, sup_assoc, sup_comm (Finset.sup ..)]
    simp only [inf_right_comm _ _ (ρ.T (r + 1 + 1)).space]
    rw [show ρ.space (r + 1 + 1) = ρ.space (r + 1) ⊓ (ρ.T (r + 1 + 1)).space from rfl, inf_assoc _ _ (x.Δ (r + 1)), inf_eq_right.2 ((x.diagonal _).1.trans inf_le_left)]

variable (μ F) in
structure Over extends F.Hom μ.var.toGround where
  bound_eq : μ.V.bound = V.bound
  nhd_eq : μ.V.nhd = V.nhd

namespace Over
variable (o : μ.Over F) (ℓ : Line F W) (sub : W ⊆ S \ Y.sites) {T M : Frame Ω G P} {α : Cell G}

@[simp] theorem width (m : T ∈ F.frames) : (o.frame T).width = T.width := by simpa using o.width_eq m

include o in
theorem slim (h : Cyc.FitsUnitWidthFrames V α) : Cyc.FitsUnitWidthFrames μ.V α := by rwa [Cyc.FitsUnitWidthFrames, o.bound_eq, o.nhd_eq]

theorem fits (m : T ∈ F.frames) (h : V.Fits T α) : μ.V.Fits (o.frame T) α :=
  ⟨μ.var.subset (o.mem m), by rw [o.nhd_eq]; exact h.small, by rw [o.bound_eq, o.width m]; exact h.wide⟩

abbrev row : μ.Row S where
  T t := o.frame (ℓ.T t)
  U r := ⋃ t ≤ r, (ℓ.T t).sites
  countable _ := Set.countable_iUnion fun _ => Set.countable_iUnion fun _ => Frame.countable _
  mem t := o.mem (ℓ.mem t)
  sub r := ⟨(o.sites_eq (ℓ.mem r)).trans_subset (Set.subset_iUnion₂ (s := fun t (_ : t ≤ r) => (ℓ.T t).sites) r le_rfl),
    Set.biUnion_subset_biUnion_left fun _ => Nat.le_succ_of_le, Set.iUnion₂_subset fun t _ => (ℓ.sub t).trans sub⟩
  off r := Set.disjoint_iUnion₂_left.2 fun t h => (o.sites_eq (ℓ.mem _)).symm ▸ ℓ.apart (by omega)

theorem map_spaces (L) : F.const (spaces (ℓ.path β L)) ∧ o.emb (spaces (ℓ.path β L)) = (o.row ℓ sub).chain.source L := by
  induction L with
  | zero => exact ⟨Class.top _, o.emb.map_top⟩
  | succ L h =>
    rw [Line.path, spaces_cons, space_alone, o.emb.map_inf (F.const_space (ℓ.mem L)) h.1, h.2, o.map_space (ℓ.mem L)]
    exact ⟨Class.inf _ (F.const_space (ℓ.mem L)) h.1, inf_comm ..⟩

theorem emb_relations_alone (m : T ∈ F.frames) (k : M ∈ F.frames) (a : 1 ≤ T.width) (b : 1 ≤ M.width) (d : Disjoint T.sites M.sites) (s : Cyc.FitsUnitWidthFrames V α) :
    o.emb (Stop.edgeDiagonal ⟨alone T, fun _ => α.star⟩ (alone M) id fun _ => 1) = (o.frame T).D (o.frame M) α :=
  have f {T} (m : T ∈ F.frames) (a : 1 ≤ T.width) := isSlim_alone m (fun k => ⟨a k, le_ciSup (Set.finite_range _).bddAbove k⟩) s
  (congrArg _ (relations_alone_eq_D ..)).trans ((o.map_D m k d ((f m a).fits (f m a) ()) ((f k b).fits (f k b) ())).trans (by simp))

theorem map_edges (slim : ∀ t, Cyc.FitsUnitWidthFrames V (β t)) (X L) :
    Field.diagonals o.emb X (edges (ℓ.stop β L) (ℓ.path β L)) = (Finset.range L).sup fun t => X ⊓ (o.frame (ℓ.T (t + 1))).D (o.frame (ℓ.T t)) (β (t + 1)) := by
  classical
  induction L with
  | zero => simp [Field.diagonals, Line.path, edges]
  | succ L h =>
    rw [Finset.range_add_one, Finset.sup_insert, ← h, ← o.emb_relations_alone (ℓ.mem _) (ℓ.mem _) (ℓ.one_le _) (ℓ.one_le _) (ℓ.apart L.succ_ne_self) (slim _)]
    simp only [Field.diagonals, Line.path, edges, List.toFinset_cons, Finset.sup_insert]; rfl

end Over
end Mapping

variable (Y Z S q) in
structure Acting where
  scheme : Scheme n
  cut : scheme.Cut q
  action : Gauge.Action Y Z S scheme.nets cut.parts
  countable : Sᶜ.Countable
  nonempty : Sᶜ.Nonempty
  hasCut : Y.HasCut Z q

namespace Acting
variable (A : Acting S q Y Z)

abbrev gauge : Gauge Y Z S := ⟨⟨_, _⟩, A.action⟩

abbrev frames (ample : D.Ample) : Field.Frames K n where
  Y := A.scheme
  q := q
  cut := A.cut
  dim a := Y.dim (D + hodge n a)
  pos a := ⟨fun e => (mul_pos Y.unit_pos (Divisor.Ample.volume_pos (D := D + hodge n a) fun k => (ample k).trans_le (by simp [hodge]))).not_ge
    ((Y.rk_frame _).ge.trans ((rk_mono le_top).trans (by simp [e])))⟩
  rep := A.gauge.rep D
  adic := A.gauge.adic D
  sites := Y.sites ∪ Sᶜ
  countable := Y.countable.union A.countable
  lies h := have ⟨_, _, off, k⟩ := A.gauge.exists_form h; (k D).2.2 ▸ (k D).2.1.on off

theorem frame_eq (ample : D.Ample) (a) : (A.frames ample).frame a = Y.frame (D + hodge n a) := congrArg Lin.Map.range (A.gauge.rep_one D a)

end Acting

namespace Mapping
variable (μ D) in
structure Wide : Prop where
  le (k) : n ≤ Divisor.deg D k
  one : 1 ≤ μ.framed.width (Divisor.deg D)
  big : ∀ k ≤ n, n ^ 3 • μ.orders (μ.size k) ≤ Divisor.deg D

theorem Wide.ample (h : μ.Wide D) : D.Ample := fun k => (Nat.cast_pos.2 (NeZero.pos n)).trans_le (h.le k)

theorem width_mono (μ : Mapping G Y) : Monotone μ.framed.width := fun _ _ le k => by
  obtain ⟨σ, c, p, e⟩ := μ.framed.diagonal
  rw [e, e]; exact mul_le_mul_of_nonneg_left (le _) (p k).le

theorem eventually_wide (μ : Mapping G Y) : ∀ᶠ d in atTop, ∀ D : Filling.Divisor n, Divisor.deg D = d → μ.Wide D := by
  filter_upwards [eventually_ge_atTop fun _ => (n : ℝ), eventually_ge_atTop (μ.Φ 1),
    (Set.finite_Iic n).eventually_all.2 fun k _ => eventually_ge_atTop (n ^ 3 • μ.orders (μ.size k))]
  rintro _ a b c D rfl
  exact ⟨a, μ.width_eq 1 ▸ μ.width_mono b, c⟩

variable [HasRationals K] (o : μ.Over F) (A : Acting S q Y Z) (ℓ : Line F W)

variable (Y S U W) in
structure Room : Prop where
  countable : U.Countable
  countable' : W.Countable
  sub : Y.sites ∪ Sᶜ ⊆ U
  spare : (U \ Y.sites).Infinite
  off : Disjoint U W

theorem Room.inside (h : Room S U W Y) : W ⊆ S \ Y.sites := by have := h.sub; have := h.off; grind

omit [HasRationals K] in
theorem Row.rel_bot (ρ : μ.Row S) (α k) : (ρ.links α (Class.bot _)).rel k = (Finset.range k).sup fun t => ρ.space k ⊓ (ρ.T (t + 1)).D (ρ.T t) (α t) := by
  obtain _ | k := k
  · simp [Chain.Links.rel]
  rw [Row.rel_eq, Finset.range_add_one', Finset.sup_insert, Finset.sup_map,
    show (ρ.links α (Class.bot _)).rel 1 = (ρ.T 1).D (ρ.T 0) (α 0) by simp [Chain.Links.rel, Chain.source, Frame.D_le_right]]
  rfl

theorem Over.short (sub : W ⊆ S \ Y.sites) (three : 2 < n) (wide : μ.Wide D) (slim : ∀ t, Cyc.FitsUnitWidthFrames V (β t)) {k L} (le : k ≤ n) (long : k ≤ L) :
    letI X := o.emb (spaces (ℓ.stop β L :: (ℓ.path β L).take k))
    (A.frames wide.ample).IsRegular ((A.frames wide.ample).mix (fun a => mixed Y μ.φ.pt (D + hodge n a) (o.frame (ℓ.T L)) (β (L + 1)))
      (Field.diagonals o.emb X (edges (ℓ.stop β L) ((ℓ.path β L).take k))) X) := by
  obtain ⟨d, rfl⟩ : ∃ d, d + k = L := ⟨L - k, by omega⟩
  let ρ := o.row (ℓ.shift d) sub
  have h : (A.frames wide.ample).IsRegular _ := ρ.exists_stable_pathRelations_defect_eq_zero (𝒢 := A.gauge) (α := fun t => β (d + (t + 1))) (fun t => o.width (ℓ.mem (d + t)) ▸ ℓ.width_mem _)
    (fun _ => o.slim (slim _)) three A.countable A.cut.isLong_number A.hasCut (wide.big k le)
  rw [ℓ.take_path, show ℓ.stop β (d + k) = (ℓ.shift d).stop (fun t => β (d + t)) k from rfl, ← Line.path, (o.map_spaces (ℓ.shift d) sub (k + 1)).2, o.map_edges _ fun _ => slim _]
  convert h using 1
  funext a
  rw [Field.Frames.mix, A.frame_eq, Row.pathRelations, ρ.rel_bot]; rfl

abbrev Over.path (room : Room S U W Y) (three : 2 < n) (wide : μ.Wide D) {L} (long : max n (2 * G.m) < L) (slim : ∀ t, Cyc.FitsUnitWidthFrames V (β t) ∧ Cyc.FitsUnitWidthFrames V (β t).star) :
    (A.frames wide.ample).Path U o.emb :=
  have off : Disjoint Y.sites (o.frame (ℓ.T L)).sites := ((o.row ℓ room.inside).apart L).mono_right ((o.row ℓ room.inside).sub L).1
  have alg := μ.framed.algebraic (μ.var.subset (o.mem (ℓ.mem L)))
  { stop := ℓ.stop β L
    path := ℓ.path β L
    rel a := mixed Y μ.φ.pt (D + hodge n a) (o.frame (ℓ.T L)) (β (L + 1))
    size := 2
    countable := room.countable
    nonempty := A.nonempty.inr
    subset := room.sub
    isPath := ℓ.isPath β (slim · |>.2) (L + 1) fun t _ => room.off.mono_right (ℓ.sub t)
    long := by simpa using long
    lies a := On.mono (alg.on_mixed off ..) (by rw [o.sites_eq (ℓ.mem L)]; simp; grind)
    le a := by rw [A.frame_eq, space_alone, o.map_space (ℓ.mem L)]; exact alg.mixed_le off ..
    ranks a := by
      have one := wide.one.trans (μ.width_mono (b := Divisor.deg (D + hodge n a)) fun _ => by simp [hodge])
      obtain ⟨T, m, w, sub⟩ := exists_inside (F := F) room.spare fun k => one_pos.trans_le (one k)
      have s {α} := isSlim_alone (α := α) m fun k => ⟨w ▸ one k, le_ciSup (Set.finite_range _).bddAbove k⟩
      have f := o.fits m ((s (slim (L + 1)).1).fits (s (slim (L + 1)).1) ())
      have t := isSlim_alone (ℓ.mem L) (ℓ.width_mem L) (slim (L + 1)).1
      have le : Y.sites ∪ (o.frame T).sites ⊆ U := by rw [o.sites_eq m]; have := room.sub; grind
      refine ⟨_, _, μ.framed.degree / (o.frame T).unit, s (slim (L + 1)).2, (sites_alone T).trans_subset (sub.trans Set.sdiff_subset), fun X B x b => ?_⟩
      have := μ.rk_mix (D := D + hodge n a) ⟨fun k => (wide.ample k).trans_le (by simp [hodge]), f.small, f.wide.trans ((o.width m).trans w).le⟩ (o.fits (ℓ.mem L) (t.fits t ())) f.mem
        ((o.width m).trans w) (room.off.mono le ((o.sites_eq (ℓ.mem L)).trans_subset (ℓ.sub L))) (On.mono x (Set.compl_subset_compl.2 le)) (On.mono b (Set.compl_subset_compl.2 le)) 1
      rw [Cell.about_one] at this
      erw [Field.Frames.mix, A.frame_eq, this, space_alone, o.map_space m, o.emb_relations_alone m (ℓ.mem L) (w ▸ one) (ℓ.one_le L) (room.off.mono (sub.trans Set.sdiff_subset) (ℓ.sub L)) (slim _).1]
      ring
    regular := by rw [funext (A.frame_eq wide.ample)]; exact ⟨(A.gauge.frames D).stable, defect_frames A.gauge (wide.ample · |>.le)⟩
    short k le := o.short A ℓ room.inside three wide (slim · |>.1) le (by omega) }

end Mapping
end SteinbergForms.Sections
