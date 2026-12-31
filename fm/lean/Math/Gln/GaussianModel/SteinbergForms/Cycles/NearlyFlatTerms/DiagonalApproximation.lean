import Gln.GaussianModel.SteinbergForms.Cycles.NearlyFlatTerms.AlternatingSums
import Gln.GaussianModel.SteinbergForms.Cycles.Flatness.Paths

noncomputable section
namespace SteinbergForms.Cycle
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory
variable {G : DimGroup}
set_option linter.unusedSectionVars false

namespace Joint
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {P : Type} [MulAction G P] {S : Variety Ω G P} [S.Smooth] {F k : S.Ground} {U V R : Set Site} {v : ℝ}
  {K : ℕ} {Y Y' : Term Ω G P Unit Unit} {Z Z' : ℕ → Term Ω G P Unit Unit} {ms ms' : List (Ω.Sub Unit)} {l m : List (Stop Ω G P Unit)} {T : Stop Ω G P Unit}
  {N : Tuple Ω G P Unit}

def IsSum (Y : Term Ω G P Unit Unit) (Z : ℕ → Term Ω G P Unit Unit) (F : S.Ground) (U : Set Site) (K : ℕ) (ms : List (Ω.Sub Unit)) : Prop :=
  ∃ X xs zs, Expands Y X F U K xs zs ∧ (∀ x ∈ xs ++ zs, Sums Y.top ms x) ∧ (∀ x ∈ ms, On U x) ∧ ∀ b ≤ K, (Z b).Valid F U ∧
    ∀ {Y' R} {N : Tuple Ω G P Unit}, Term.Valid Y' F R → Disjoint U R → Disjoint (U ∪ R) N.sites → ∀ g, dot (Z b) Y' N g = dot (X b) Y' N g

theorem IsSum.dot (h : IsSum Y Z F U K ms) (h' : IsSum Y' Z' F V K ms') (d : Disjoint U V) (o : Disjoint (U ∪ V) N.sites) {g : G × G}
    (f : Distributes {y | y ∈ (ms ++ [Y.edgeDiagonal N id fun _ => g.1] ++ (ms' ++ [Y'.edgeDiagonal N id fun _ => g.2])).map (Y.top ⊓ N.space ⊓ Y'.top ⊓ ·)}) :
    dot Y Y' N g = ∑ b ∈ .range (K + 1), (-1) ^ b * ∑ c ∈ .range (K + 1), (-1) ^ c * dot (Z b) (Z' c) N g := by
  obtain ⟨X, xs, zs, e, s, on, z⟩ := h; obtain ⟨X', xs', zs', e', s', on', z'⟩ := h'
  have y := e.whole.valid.on_top; have y' := e'.whole.valid.on_top
  have a := e.dot e' d o (g := g) (almost_of_distributes (f.sums (List.forall_mem_append.2
    ⟨List.forall_mem_append.2 ⟨fun x m => by rw [inf_assoc]; exact ((s x m).inf y on (by sites [N.on_space])).mono (by simp),
      List.forall_mem_singleton.2 (.of_mem (by simp))⟩,
    List.forall_mem_append.2 ⟨fun x m => by rw [inf_comm]; exact ((s' x m).inf y' on' (by sites [N.on_space])).mono fun _ m => by simp [m],
      List.forall_mem_singleton.2 (.of_mem (by simp))⟩⟩)))
  rw [abs_zero, mul_zero, zero_div, abs_nonpos_iff, sub_eq_zero] at a
  refine a.trans (Finset.sum_congr rfl fun b i => congrArg _ (Finset.sum_congr rfl fun c j => congrArg _ ?_))
  rw [Finset.mem_range_succ_iff] at i j
  rw [(z b i).2 (z' c j).1 d o]
  exact Term.pairing_comm.trans (((z' c j).2 (e.part b i).valid d.symm (Set.union_comm U V ▸ o) g.swap).symm.trans Term.pairing_comm)

variable (G) in
def depth : ℕ := 2 * G.m * Fintype.card Bool

theorem exists_side (le : k.GroundFieldLe F) (q : IsPath k 1 ∅ m) (len : m.length = 2 * depth G + 4) (slim : ∀ T' ∈ T :: m, IsThinCell S (T'.cell ()).star) (t : T.IsSlim k v)
    (r : R.Countable)
    (d : Disjoint (sitesOf m) R) (one : 1 ≤ v) : ∃ (B : ℕ → Sheaf Ω G P Bool) (V : Set Site), V.Countable ∧ Disjoint V R ∧ (∀ c, (B c).rel ≤ (B c).space) ∧
      (∀ c ≤ depth G, (B c).IsBundle k (reach G Bool (max (max 1 (pathSize G Bool 1 (depth G + 2))) S.bound)) ∧ (B c).LiesOn V) ∧ ∀ {A : Sheaf Ω G P Unit} {U}, A.IsOver F →
        A.LiesOn U → S.Fits (T.frame ()) (A.cell ()) → IsPath F v U (T :: l) → U ∪ T.sites ∪ sitesOf l ⊆ R → IsSum ((A.term.hang T).along (m ++ l))
          (fun c => (A.through (T.frame ()) (B c)).along l) F (U ∪ T.sites ∪ V ∪ sitesOf l) (depth G) ((A.term.hang T).rel :: edges T (m ++ l)) := by
  obtain _ | ⟨a, m⟩ := m; simp at len
  obtain ⟨E, p, f, e, s, path, n⟩ := exists_folded (depth G + 1) q (by simp at len; omega) (fun _ m => slim _ (.tail _ m)) (slim T (by simp))
  have flat := f.flat q ⟨t.small _, t.peak _⟩ e (f.sites ▸ (e.along s path).1)
  have : Nonempty (Sheaf Ω G P Bool) := ⟨⟨E.toTuple, 0, ⊥⟩⟩
  choose! B V bundle c off rep using fun b (i : b ≤ depth G) => e.exists_parts s path flat (k := depth G) le_rfl (by omega) E.countable r (f.sites ▸ d) i
  have sub (b) (i : b ≤ depth G) : V b ⊆ ⋃ b ≤ depth G, V b := Set.subset_iUnion₂ (s := fun b _ => V b) b i
  have o := Set.disjoint_iUnion₂_left.2 off
  refine ⟨(trim <| B ·), sitesOf (a :: m) ∪ ⋃ b ≤ depth G, V b, (countable_sitesOf _).union ((Set.to_countable _).biUnion c), d.union_left o, fun _ => inf_le_left,
    fun b i => ⟨isBundle_trim (by simpa only [n] using bundle b i), liesOn_trim ((rep b i).liesOn.mono ((sub b i).trans Set.subset_union_right))⟩, ?_⟩
  replace o := d.union_left o; replace sub (b i) := (sub b i).trans (Set.subset_union_right (s := sitesOf (a :: m)))
  have big := Set.subset_union_left (s := sitesOf (a :: m)) (t := ⋃ b ≤ depth G, V b)
  generalize sitesOf (a :: m) ∪ ⋃ b ≤ depth G, V b = W at o sub big
  replace rep (b i) : (B b).Represents (E.part p (depth G) b) F W := have r := rep b i; have s := Set.compl_subset_compl.2 (sub b i)
    ⟨r.stop, ⟨fun i => le.frames (r.isOver.mem i), r.isOver.fits, le.const r.isOver.const⟩, r.liesOn.mono (sub b i), valid_le (r.valid.mono (sub b i)) le,
      fun a b => r.exc_eq (On.mono a s) (On.mono b (Set.union_subset_union_left _ s))⟩
  clear bundle c off sub flat
  intro A U isOver lies fit w inside
  obtain ⟨o, o'⟩ := Set.disjoint_union_right.1 (o.mono_right inside)
  have y := (isOver.valid lies).hang' w.1.mem (w.1.fits w.1) (fun _ => fit) w.2.1
  have q' := ((isPath_le q le).mono one).off (o.mono_left big).symm
  have w' := w.2.2.off (w.2.2.disjoint.union_left o')
  obtain ⟨_, last⟩ := f.last
  have stop (b) := (Term.part_toStop (Y := E) (l := p) (k := depth G) (b := b)).trans (Term.along_toStop.trans last)
  have fit' (b) : S.Fits ((A.term.hang T).frame ()) ((E.part p (depth G) b).cell false) := stop b ▸ (isSlim_couple q.1 (q.pairwise.1 _ List.getLastD_mem_cons).1
    (slim T (by simp))).fits_of false (t.mem ()) fun a => (t.width () a).1
  have whole := ((lists y).along w.1 q').mono (Set.union_subset_union_right _ big)
  have top : ((A.term.hang T).along (a :: m)).top = spaces (a :: m) ⊓ (A.term.hang T).top := by rw [Term.along_top, pow_unit, inf_comm]
  have sums : ∀ x ∈ E.rel :: edges E.toStop p ++ [(A.term.hang T).rel, T.edgeDiagonal a.toTuple id 1],
      Sums ((A.term.hang T).along (a :: m)).top ((A.term.hang T).rel :: edges T (a :: m)) x := List.forall_mem_append.2
    ⟨fun x i => top ▸ ((f.sums x i).inf (on_spaces _) (fun _ => on_edges) (On.mono y.on_top q'.disjoint.subset_compl_right)).mono (by simp),
      fun x i => .of_mem (by simp at i ⊢; tauto)⟩
  have part (b) (i : b ≤ depth G) := (lists e).part s path i (by omega)
  have ex : Expands ((A.term.hang T).along (a :: m)) (fun b => glue (A.term.hang T) (E.part p (depth G) b)) F (U ∪ T.sites ∪ W) (depth G)
      (E.rel :: edges E.toStop p) [(A.term.hang T).rel, T.edgeDiagonal a.toTuple id 1] := by
    refine ⟨by simp [length_edges]; omega, ⟨whole.valid, List.forall_mem_append.2 ⟨fun x i => On.inr (On.mono (((lists e).along s path).on x i) (f.sites.le.trans big)),
      fun x i => whole.on x (by simp at i ⊢; tauto)⟩, whole.rel.trans (le_antisymm (meets_le_iff.2 fun x i => ?_) (meets_le_iff.2 fun x i => ?_))⟩,
      fun b _ => by simp only [glue, stop, Term.along_toStop, List.getLastD_cons]; rfl,
      fun b i => by rw [glue_top, (part b i).1, top, Term.along_top, pow_unit, f.top, inf_right_comm], fun b i => ?_⟩
    · obtain _ | ⟨_, _ | ⟨_, i⟩⟩ := i; exact le_meets (by simp); exact le_meets (by simp)
      obtain ⟨z, j, h⟩ := f.cover x i
      exact (le_inf inf_le_left ((inf_le_inf_right _ (top.trans_le inf_le_left)).trans h)).trans (le_meets (List.mem_append_left _ j))
    · obtain ⟨ds, j, h⟩ := sums x i; exact h.trans_le (meets_le_iff.2 fun _ m => le_meets (j m))
    · convert (((part b i).2.mono (f.sites.le.trans big)).le le).glue y o.symm (fit' b) using 3; rw [stop]; simp [diagonalSum_eq_translate, couple]
  have z := (y.along w.1 q').2
  refine ⟨_, _, _, Term.along_append (Y := A.term.hang T) ▸ ex.along z w', ?_, ?_, fun b i => ?_⟩
  · rw [← List.append_assoc, Term.along_append, Term.along_top (l := l), pow_unit, edges_append, Term.along_toStop]
    exact List.forall_mem_append.2 ⟨fun x i => ((sums x i).inf whole.valid.on_top whole.on (On.mono (on_spaces l) w'.disjoint.subset_compl_left)).mono
      (List.subset_append_left ..), fun x i => .of_mem (.tail _ (List.mem_append_right _ i))⟩
  · have := (whole.along z w').on; rw [Term.along_toStop] at this; rw [edges_append]; exact this
  · beta_reduce; rw [through_eq lies (rep b i).liesOn w.2.1 o.symm]
    exact dot_glue (rep b i) y o.symm (fit' b) (Term.part_toStop (Y := E) ▸ (isSlim_le (e.along s path).2 le).mono one) w'

theorem eventually_isThinCell_star : ∀ᶠ β in G.thin, IsThinCell S β.star := by
  have := S.bound_pos; obtain ⟨T, m, -⟩ := S.ground.exists_frame Width.pos_one
  refine Cell.tendsto_star_thin.eventually (p := IsThinCell S) ?_
  filter_upwards [Cell.thin_peak_le (w := fun _ => 1 / (2 * S.bound)) fun _ => by positivity, S.thin_fits m] with β p q
  exact ⟨q.small, fun a => (le_div_iff₀' (by positivity)).1 (p a)⟩

theorem Sides.along (h : Sides Y Y' F R) (s : Y.IsSlim F v) (p : IsPath F v R l) : Sides (Y.along l) Y' F (R ∪ sitesOf l) ∧ (Y.along l).IsSlim F v := by
  induction l generalizing Y R with
  | nil => simpa using ⟨h, s⟩
  | cons T l i => simpa [Set.union_assoc] using i (h.hang p.1 (s.fits p.1) p.2.1) p.1 p.2.2

theorem Close.const_mul {f g : G → ℝ} {ε} (h : Close f g ε) (c : ℝ) : Close (c * f ·) (c * g ·) (|c| * ε) := by
  simp only [Close, ← mul_sub, abs_mul, integral_const_mul]; exact ⟨h.1.const_mul c, mul_le_mul_of_nonneg_left h.2 (abs_nonneg c)⟩

theorem forall_of_forall₂ {α β : Type*} {r : α → β → Prop} {l m} (h : List.Forall₂ r l m) : ∀ a ∈ l, ∃ b ∈ m, r a b := by induction h <;> grind

theorem isPath_of_widths {w} (p : IsPath F v U l) (h : ∀ T ∈ l, ∀ i a, (T.frame i).width a ≤ w) : IsPath F w U l := by
  induction l generalizing U with
  | nil => trivial
  | cons T l r => rw [List.forall_mem_cons] at h; exact ⟨{ p.1 with width i a := ⟨(p.1.width i a).1, h.1 i a⟩ }, p.2.1, r p.2.2 h.2⟩

end Joint

open Joint in
set_option maxHeartbeats 800000 in
variable (G) in
theorem exists_bridges' (β : ℝ) : ∃ v : ℝ, ∀ (u : ℝ) (l : List ℝ), (∀ x ∈ l, 1 ≤ x) → ∃ t w₀ : ℝ, ∀ w ≥ w₀, ∀ W : Finset ℝ, (∀ x ∈ W, w₀ ≤ x) →
    ∀ {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {P α : Type} [MulAction G P] [Finite α] {S : Variety Ω G P} [S.Smooth] {k F : S.Ground}
      {Y Y' : α → Sheaf Ω G P Unit} {U U' : Set Site} {e : G → ℝ}, S.bound = β → k.GroundFieldLe F → U.Countable → U'.Countable → Disjoint U U' →
      (∀ a, (Y a).IsBundle F u ∧ (Y a).LiesOn U) → (∀ a, (Y' a).IsBundle F u ∧ (Y' a).LiesOn U') → Integrable e → ∀ ε > 0,
      ∃ (B B' : Bridge Ω G P) (b : G → ℝ), B.Valid k v w l ∧ B'.Valid k v w l ∧ (Turns S B.path ∧ Turns S B'.path) ∧
        Disjoint (U ∪ U') (B.sites ∪ B'.sites) ∧ Disjoint B.sites B'.sites ∧
        Integrable b ∧ ∫ g, b g ≤ ε ∧ ∀ x ∈ W, ∃ N : Tuple Ω G P Unit, Disjoint (U ∪ U' ∪ (B.sites ∪ B'.sites)) N.sites ∧
          (∀ i, N.frame i ∈ k.frames ∧ ∀ a, (N.frame i).width a = x) ∧ ∀ a a' g,
            |e g| * |∑ c, ∑ c', B.coeff c * B'.coeff c' * (((Y a).through B.root (B.bundle c)).along B.path).pairing
              (((Y' a').through B'.root (B'.bundle c')).along B'.path) N id 1 id (fun _ => g) -
                (Y a).unit * (Y' a').unit * (((Y a).box (Y' a')).poly S (Sum.elim id id) (Sum.elim 1 fun _ => g)).eval fun _ => t + 4 * w + x| ≤ b g := by
  refine ⟨reach G Bool (max (max 1 (pathSize G Bool 1 (depth G + 2))) β), fun u l hl => ?_⟩
  obtain ⟨w₁, flat⟩ := Flat.exists_flat₂ G u (2 * depth G + 4 + (l.length + 1)); obtain ⟨w₂, poly⟩ := Sheaf.exists_reach G (Unit ⊕ Unit) Unit (max 1 u * max 1 u)
  refine ⟨2 * (2 * depth G + 4 + l.sum), max (max 1 u) (max w₁ w₂), fun w hw W hW Ω _ _ _ P α _ _ S _ k F Y Y' U U' e hβ le cU cU' d y y' int ε pos => ?_⟩
  subst hβ; simp only [ge_iff_le, max_le_iff] at hw hW
  have := Fintype.ofFinite α
  obtain ⟨δ, pδ, small⟩ := exists_pos_mul_lt pos (Fintype.card ((α × α) × W) * 2)
  let ws := w :: (.replicate (2 * depth G + 4) 1 ++ w :: l)
  have one : ∀ x ∈ ws, 1 ≤ x := by simpa [ws, hw.1.1] using hl
  have bound (x) (m : x ∈ ws) : x ∈ Set.Icc 1 ws.sum := ⟨one x m, List.single_le_sum (fun x m => zero_le_one.trans (one x m)) x m⟩
  have sum : 1 ≤ ws.sum := hw.1.1.trans (bound w List.mem_cons_self).2
  have peak {A : Sheaf Ω G P Unit} (b : A.IsBundle F u) (j) : S.bound * (A.term.cell ()).peak j ≤ u := ((b.fits ()).wide j).trans (b.within.width () j).2
  have sides (a : (α × α) × W) : Sides (Y a.1.1).term (Y' a.1.2).term F (U ∪ U') := ⟨U, U', (y _).1.isOver.valid (y _).2, (y' _).1.isOver.valid (y' _).2, d, le_rfl⟩
  have : Nonempty (Tuple Ω G P Unit) := (k.exists_isFresh cU (w := 1) fun _ => Width.pos_one).nonempty
  choose! N₀ n₀ using fun (x : ℝ) (l : 1 ≤ x) => k.exists_isFresh (cU.union cU') (w := fun (_ : Unit) _ => x + ws.sum) fun _ _ => by positivity
  obtain ⟨p, C, N₁, shape, path, n₁, near⟩ := exists_path le int (s := fun g => (1, g)) (by fun_prop) (eventually_isThinCell_star (S := S)) ws bound (x := fun a => a.2 + ws.sum) sides
    (cU.union cU') (by rintro _ ⟨⟩ a j; exact (peak (y _).1 j).trans hw.1.2)
    (fun a => have h := hW _ a.2.2; ⟨by linarith [h.1.1], fun j => by linarith [peak (y' a.1.2).1 j, h.1.2]⟩) n₀ pδ
  have split {p : List (Stop Ω G P Unit)} (h : p.Forall₂ (fun T w => IsThinCell S (T.cell ()).star ∧ ∀ i a, (T.frame i).width a = w) ws) : ∃ T m q, p = T :: (m ++ q) ∧
      (∀ i a, (T.frame i).width a = w) ∧ (∀ T' ∈ T :: m, IsThinCell S (T'.cell ()).star) ∧ (∀ T ∈ m, ∀ i a, (T.frame i).width a ≤ 1) ∧ m.length = 2 * depth G + 4 ∧
        HasShape q (w :: l) ∧ Turns S q := by
    unfold ws at h; obtain _ | ⟨t, h⟩ := h; have a := List.forall₂_take_append _ _ _ h
    exact ⟨_, _, _, congrArg _ (List.take_append_drop ..).symm, t.2, List.forall_mem_cons.2 ⟨t.1, fun T m => have ⟨_, _, h⟩ := forall_of_forall₂ a T m; h.1⟩,
      fun T m i j => have ⟨_, k, h⟩ := forall_of_forall₂ a T m; ((h.2 i j).trans (List.eq_of_mem_replicate k)).le, a.length_eq.trans (by simp),
      (List.forall₂_drop_append _ _ _ h).imp fun _ _ => And.right,
      fun T m _ => have ⟨_, _, h⟩ := forall_of_forall₂ (List.forall₂_drop_append _ _ _ h) T m; h.1.1⟩
  obtain ⟨T, m, q, rfl, wT, slim, narrow, len, sh, turns⟩ := split shape
  have fit {A : Sheaf Ω G P Unit} {T : Stop Ω G P Unit} {v} (b : A.IsBundle F u) (s : T.IsSlim k v) (h : ∀ i a, (T.frame i).width a = w) (i) :=
    b.fits_of (le.frames (s.mem i)) (fun a => h i a ▸ hw.1.2) i
  have big := isPath_le path le
  have sides' (a) := ((sides a).hang big.1 (fit (y _).1 path.1 wT) path.2.1).along big.1 big.2.2
  obtain ⟨δ', pδ', small'⟩ := exists_pos_mul_lt pδ |C|
  obtain ⟨p', C', N, shape', path', n, near'⟩ := exists_path le int (s := fun g => (g, 1)) (by fun_prop) (eventually_isThinCell_star (S := S)) ws bound (x := fun a => a.2)
    (sides' · |>.1.symm) (((cU.union cU').union T.countable).union (countable_sitesOf _)) (by rintro _ ⟨⟩ a j; exact (peak (y' _).1 j).trans hw.1.2)
    (fun a => have h := (hW _ a.2.2).1.1; ⟨h, fun j => by linarith [(sides' a).2.peak () j]⟩) (fun x h => by rw [Set.union_assoc]; exact n₁ _ (by linarith)) pδ'
  obtain ⟨T', m', q', rfl, wT', slim', narrow', len', sh', turns'⟩ := split shape'
  have close (a) := ((near' a).const_mul C).trans (by simpa only [dot, Term.along_cons, Term.pairing_comm (Y := (Y' _).term)] using near a :
    Close _ (fun g => e g * dot (Y a.1.1).term (Y' a.1.2).term (N₀ (a.2 + ws.sum)) (1, g)) δ)
  clear near near' split shape shape' sides'
  obtain ⟨pm, pq⟩ := isPath_append.1 path.2.2; obtain ⟨pm', pq'⟩ := isPath_append.1 path'.2.2
  have cN : (⋃ x : W, (N x).sites).Countable := Set.countable_iUnion fun _ => Tuple.countable _
  have d₀ := Set.disjoint_iUnion_right.2 fun x : W => (n x (hW _ x.2).1.1).off
  have subN := Set.subset_iUnion fun x : W => (N x).sites
  generalize (⋃ x : W, (N x).sites) = A at cN d₀ subN
  have d₁ := path.2.1; have d₂ := pm.disjoint; have d₃ := pq.disjoint; have d₄ := path'.2.1; have d₅ := pm'.disjoint; have d₆ := pq'.disjoint
  simp only [sitesOf_cons, sitesOf_append] at d₀ d₄ d₅ d₆
  have cR := (((cU.union cU').union cN).union (T.countable.union (countable_sitesOf q))).union (T'.countable.union (countable_sitesOf q'))
  obtain ⟨B, V, cV, dV, inside, b, side⟩ := exists_side (l := q) le ((isPath_of_widths pm narrow).anti (by simp)) len slim path.1 (cR.union (countable_sitesOf m')) (by sites) sum
  obtain ⟨B', V', cV', dV', inside', b', side'⟩ := exists_side (l := q') le ((isPath_of_widths pm' narrow').anti (by simp)) len' slim' path'.1 (cR.union cV) (by sites) sum
  refine ⟨⟨depth G + 1, fun c => C * (-1) ^ c.1, (B ·), T.frame (), q, V⟩, ⟨depth G + 1, fun c => C' * (-1) ^ c.1, (B' ·), T'.frame (), q', V'⟩, _,
    ⟨cV, fun c => b c c.is_le, ⟨path.1.mem _, by rw [← sites_eq]; dsimp only; sites, wT _⟩, ⟨_, pq.off (by rw [← sites_eq]; dsimp only; sites)⟩, sh, (inside ·)⟩,
    ⟨cV', fun c => b' c c.is_le, ⟨path'.1.mem _, by rw [← sites_eq]; dsimp only; sites, wT' _⟩, ⟨_, pq'.off (by rw [← sites_eq]; dsimp only; sites)⟩, sh', (inside' ·)⟩, ⟨turns, turns'⟩,
    by simp only [Bridge.sites, ← sites_eq]; sites, by simp only [Bridge.sites, ← sites_eq]; sites, integrable_finsetSum .univ fun a _ => (close a).1.abs, ?_, fun x i => ?_⟩
  · rw [integral_finsetSum _ fun a _ => (close a).1.abs]
    exact (Finset.sum_le_card_nsmul _ _ (2 * δ) fun a _ => (close a).2.trans (by linarith)).trans (by rw [nsmul_eq_mul, Finset.card_univ]; linarith)
  have h := hW x i; have o := n x h.1.1; have sub : (N x).sites ⊆ A := subN ⟨x, i⟩; have o₀ := n₀ (x + ws.sum) (by linarith [h.1.1])
  refine ⟨N x, by simp only [Bridge.sites, ← sites_eq]; sites, fun i => ⟨o.mem i, congrFun (o.width i)⟩, fun a a' g => le_trans (le_of_eq ?_)
    (Finset.single_le_sum (fun _ _ => abs_nonneg _) (Finset.mem_univ ((a, a'), ⟨x, i⟩)))⟩
  have f := flat (y a).1 (y' a').1 (y a).2 (y' a').2 d (isPath_le (isPath_append.2 ⟨path, by rwa [sitesOf_cons, ← Set.union_assoc]⟩) le)
    (by rw [sitesOf_append, sitesOf_cons (T := T), ← Set.union_assoc, ← Set.union_assoc]; exact o.off) (by simp [len, sh.length_eq]) (by simp [len', sh'.length_eq])
    (fun i => ⟨le.frames (o.mem i), by simp [wT, wT', o.width, hw.2.1, h.2.1]⟩) (fun _ => 1) fun _ => g
  have e₁ := (side (y a).1.isOver (y a).2 (fit (y a).1 path.1 wT ()) ⟨big.1, by sites, (isPath_le pq le).off (by sites)⟩ (by sites)).dot (N := N x) (g := (1, g))
    (side' (y' a').1.isOver (y' a').2 (fit (y' a').1 path'.1 wT' ()) ⟨isSlim_le path'.1 le, by sites, (isPath_le pq' le).off (by sites)⟩ (by sites)) (by sites) (by sites)
    (by rw [Term.along_toStop, Term.along_toStop]; exact f)
  have e₂ := ((y a).1.isOver.represents (y a).2).pairing (π := id) (π' := id) (g := 1) (g' := fun _ => g) ((y' a').1.isOver.represents (y' a').2) d o₀.off
    (poly (((y a).1.mono (.refl F) (le_max_right 1 u)).box ((y' a').1.mono (.refl F) (le_max_right 1 u)) (by simp) (by simp)) _ _).1 (fun _ => k.subset (o₀.mem _))
    fun _ _ => by rw [o₀.width]; linarith [h.2.2]
  simp only [o₀.width, show x + ws.sum + ws.sum = 2 * (2 * depth G + 4 + l.sum) + 4 * w + x by simp [ws]; ring] at e₂
  rw [← abs_mul, ← e₂, mul_sub]; congr 2
  refine .trans ?_ (congrArg (fun z => C * (C' * (e g * z))) (Term.pairing_comm.trans e₁)).symm
  simp only [Finset.sum_range, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp only [dot, Pi.one_def]; ring

end SteinbergForms.Cycle
