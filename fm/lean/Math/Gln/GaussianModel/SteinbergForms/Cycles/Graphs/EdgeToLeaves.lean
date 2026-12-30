import Gln.GaussianModel.SteinbergForms.Cycles.Graphs.SimplexEquations
import Gln.GaussianModel.SteinbergForms.Cycles.Graphs.WidthTransfer

namespace SteinbergForms.Scalar.Equations
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergForms.Lam Filter Topology Function Finset
open SteinbergRankThree (AdicField Bop)
open Graphs (edges back)

noncomputable section

variable {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]

section

variable {G : DimGroup} (F : Forest G V E) (s a b : E)

omit [DecidableEq E] in
theorem load_apply (z j) : F.load z j = ∑ k, if F.src k = z ∨ F.tip k = z then (F.cell k).peak j else 0 := by
  rw [Forest.load, Finset.sum_apply, sum_filter]; congr!

theorem vertexWeight_update_le (ψ z j) : (F.put s ψ).load z j ≤ F.load z j + ψ.peak j := by
  rw [load_apply, load_apply, ← Fintype.sum_ite_eq' s fun _ => ψ.peak j, ← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  have : 0 ≤ ψ.peak j := ψ.peak_nonneg j; have : 0 ≤ (F.cell k).peak j := Cell.peak_nonneg _ j
  simp only [update_apply]; split_ifs <;> linarith

theorem small_star {K : Lin} [Tensor K] [Complete K] {P : Type} [MulAction G P] {S : Frames K G P} {ψ : Cell G} (h : S.Small ψ) : S.Small ψ.star := by
  have this {u} (m : u ∈ ψ.star.supp) : u⁻¹ ∈ ψ.supp := (Cell.supp_comap ..).le m
  obtain ⟨x, y, h | h⟩ := h
  · exact ⟨x, y, .inr fun u m => h _ (this m)⟩
  · exact ⟨x, y, .inl fun u m => by simpa using h _ (this m)⟩

structure Hangs : Prop where
  root (k) : F.tip k ≠ F.src s
  (ne_a : a ≠ s) (ne_b : b ≠ s) (src_a : F.src a = F.src s) (src_b : F.src b = F.tip s)
  leaf_a (k) : F.src k ≠ F.tip a
  leaf_b (k) : F.src k ≠ F.tip b

variable {F s a b} (H : Hangs F s a b)
include H

omit [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem Hangs.ne : a ≠ b := fun e => H.root s (H.src_b.symm.trans (e ▸ H.src_a))

def Hangs.turn (ψ : Cell G) : Forest G V (Fin 3) where
  src := ![F.tip a, F.tip a, F.tip b]
  tip := ![F.tip b, F.src s, F.tip s]
  cell := ![ψ, (F.cell a).star, (F.cell b).star]
  injective := by simp [Injective, Fin.forall_fin_succ, H.root, (H.root _).symm, F.injective.ne H.ne_b, F.injective.ne H.ne_b.symm]
  depth := ⟨fun z => if z = F.tip a then 0 else if z = F.tip b then 1 else 2, by
    simp [Fin.forall_fin_succ, (H.root _).symm, F.injective.ne H.ne_a.symm, F.injective.ne H.ne_b.symm, F.injective.ne H.ne.symm]⟩

theorem Hangs.load_turn (ψ z j) : (H.turn ψ).load z j ≤ F.load z j + ψ.peak j := by
  have p (ψ : Cell G) : 0 ≤ ψ.peak j := ψ.peak_nonneg j
  grw [load_apply, load_apply, Fin.sum_univ_three, ← sum_le_univ_sum_of_nonneg (s := {a, b}) fun k => ite_nonneg (p _) le_rfl, sum_pair H.ne]
  simp only [turn, Matrix.cons_val, Cell.peak_star, H.src_a, H.src_b]; have := p ψ; grind

omit [Fintype E] [DecidableEq V] [DecidableEq E] H in
theorem back_lower {g : V → G} {x y} {C C' : Cell G} {η} (l : C ≤ C'.lower η) : back g x y C ≤ (back g x y C').lower η := Cell.le_def.2 fun _ _ m =>
  Cell.mem_lower.2 ((Cell.mem_lower.1 (l (Graphs.mem_back.1 m))).imp_right Graphs.mem_back.2)

omit [Fintype E] [DecidableEq V] [DecidableEq E] H in
theorem mem_back_star {g : V → G} {x y} {ψ : Cell G} {u t} (m : (u, t) ∈ back g x y ψ) : (u⁻¹, t) ∈ back g y x ψ.star :=
  Graphs.mem_back.2 (by simpa [mul_assoc] using Graphs.mem_back.1 m)

end

variable [SteinbergForms.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] [Fintype V] {S : Variety K 𝔾 Lam.Point} (R : Minors.Roots K V) (g : V → 𝔾)
  {F : Forest 𝔾 V E} {s a b : E} {v w : V → Width} {τ : Width} {α β ψ A C : Cell 𝔾} {t y : ℝ}

abbrev forestRelations (F : Forest 𝔾 V E) : R.pi.Sub := null R (edges F) (cells g F)

omit [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem jointKer_le_jointKer {L : Cuts K (V → Hs₂) (V → LeafGroup)} {E' : Type} {e : E → Edge V} {e' : E' → Edge V} {α : E → Cell 𝔾} {α' : E' → Cell 𝔾} (f : E' → E)
    (h : ∀ k, e' k = e (f k) ∧ α (f k) ≤ α' k) : (jointKer L e' fun k => SetLike.coe (α' k)) ≤ jointKer L e fun k => SetLike.coe (α k) := fun s m =>
  Graphs.mem_jointKer.2 fun δ t Z z k => by
    obtain rfl := funext (h · |>.1)
    exact iSup_comp_le (fun k => L.boxIdeal ((e k).dist (δ k)) (t k)) f (Graphs.mem_jointKer.1 m (δ <| f ·) (t <| f ·) Z z fun g m x => (h x).2 (k g m _))

omit [Fintype E] in
theorem edgeRelations_sub_le_put (ψ) : forestRelations R g (F.sub (· ≠ s)) ≤ forestRelations R g (F.put s ψ) :=
  jointKer_le_jointKer Subtype.val fun k => ⟨rfl, by simp only [cells, update_of_ne k.2, le_rfl]⟩

theorem edge_star (x y ψ) : edge R g y x (Cell.star ψ) ≤ edge R g x y ψ := fun s m => Edge.mem_ker.2 fun δ t Z z k => by
  rw [← Graphs.dist_flip]
  refine Edge.mem_ker.1 m _ t Z z fun u m => ?_
  rw [show Edge.addr ⟨.inl y, x⟩ δ⁻¹ u = (Edge.addr ⟨.inl x, y⟩ δ u)⁻¹ by simp [Edge.addr, Lam.shift, mul_assoc]]
  exact mem_back_star (G := 𝔾) (k u m)

omit [Fintype E] [DecidableEq E] in
theorem Carries.inf_le (k : Carries (F.cell a) (F.cell b) ψ A (F.cell s)) (H : Hangs F s a b) :
    edge R g (F.src s) (F.tip s) A ⊓ edge R g (F.tip a) (F.tip b) ψ ≤ forestRelations R g F := by
  obtain ⟨C, η, o, l, k⟩ := k
  refine (Graphs.ker_le_square ⟨?_, fun z => if z = F.src s ∨ z = F.tip a then 0 else 1, ?_⟩ k.back o).trans (jointKer_le_jointKer ![s, a, b] fun k => ?_)
  · simp [Injective, Fin.forall_fin_two, F.injective.ne H.ne_b, F.injective.ne H.ne_b.symm]
  · simp [Fin.forall_fin_two, H.root, F.injective.ne H.ne_a.symm, F.injective.ne H.ne.symm]
  · fin_cases k
    · exact ⟨rfl, back_lower l⟩
    · simp [edges, cells, H.src_a]
    · simp [edges, cells, H.src_b]

omit [Fintype E] in
theorem Hangs.inf_le (H : Hangs F s a b) (k : Carries (F.cell a) (F.cell b) ψ A C) :
    edge R g (F.src s) (F.tip s) A ⊓ edge R g (F.tip a) (F.tip b) ψ ≤ forestRelations R g (F.put s C) :=
  Carries.inf_le (F := F.put s C) R g (by simpa only [update_self, update_of_ne H.ne_a, update_of_ne H.ne_b]) { H with }

theorem Hangs.parts (H : Hangs F s a b) (small : ∀ k, S.Small (F.cell k)) : Parts S (F.sub (· ≠ s)) (F.tip a) (F.tip b) := by
  refine ⟨(small ·), fun δ A => ?_⟩
  let e (k : {k // k ≠ s}) : Edge V := if k.1 = a ∨ k.1 = b then ⟨.inl (F.tip k), F.src k⟩ else edges F k
  obtain ⟨d, lt⟩ := F.depth
  have inj := F.injective; have ⟨root, _, _, _, _, x, y⟩ := H
  have f : IsForest e := ⟨fun ⟨i, _⟩ ⟨j, _⟩ => by simp only [e, Subtype.mk.injEq]; grind [Injective],
    fun z => if z = F.tip a ∨ z = F.tip b then 0 else d z + 1, fun ⟨k, _⟩ z => by have := lt k; simp only [e]; grind [Injective]⟩
  have this (k) : ∃ ε, (e k).dist ε = (edges F k).dist (δ k) := by simp only [e]; split_ifs; exacts [⟨_, Graphs.dist_flip _ _ _⟩, ⟨_, rfl⟩]
  choose ε same using this
  simpa only [same] using f.isAxes ε A (f := fun z => (z (F.tip a), z (F.tip b))) fun k z _ => by simp only [e]; grind [Injective]

omit [DecidableEq V] [DecidableEq E] [Fintype V] in
theorem Spare.mono {E' : Type} [Fintype E'] {F' : Forest 𝔾 V E'} (k : Spare S F w τ t) (l : ∀ z j, F'.load z j + y * τ j ≤ F.load z j + t * τ j) (le : w ≤ v) :
    Spare S F' v τ y := fun z j => ((mul_le_mul_of_nonneg_left (l z j) (zero_le_one.trans S.one_le_bound)).trans (k z j)).trans (le z j)

omit [DecidableEq E] in
theorem mem_edgeRelations_of_isNet {μ : Minors.PiLine V} {u l} {q : Fin l → σ → _} (net : SteinbergRankThree.Picard.IsNet μ u q) (o : 0 < u) (pos : ∀ g z, 0 < μ.ω g z) {x}
    (m : ∀ c, R.pi.times (q c) x ∈ forestRelations R g F) : x ∈ forestRelations R g F := Graphs.mem_jointKer.2 fun δ t Y y mem => by
  have := Graphs.mem_of_net (I := Graphs.component R.pi.toCuts (edges F) δ t Y) (s := x) net o pos (Minors.piPolar V).ample
    (Graphs.isClosed_component (Graphs.isForest_edges F)) (fun f h Z z s m => Graphs.only_mem_component y z (Graphs.times_mem_component y h m))
  simp only [Graphs.component, Submodule.mem_comap, Cuts.only_only y .univ, Set.inter_univ] at this
  exact this fun c => Graphs.mem_jointKer.1 (m c) δ t Y y mem

omit [DecidableEq E] in
variable (S F w) in
theorem exists_dom : ∃ u > (0 : ℝ), (w + fun _ _ => Lam.rate * u) ∈ (mod S R g F).dom := by
  obtain ⟨u, u₀, big⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun z => eventually_all.2 fun j => (tendsto_atTop_add_const_left _ (w z j)
    (tendsto_id.const_mul_atTop Lam.rate_pos)).eventually ((eventually_gt_atTop 0).and (eventually_ge_atTop (S.bound * F.load z j))))).exists
  exact ⟨u, u₀, fun z => ⟨fun j => by simpa using (big z j).1, fun j => by simpa using (big z j).2⟩⟩

variable (h : IsLam S) (small : ∀ k, S.Small (F.cell k)) {f : functions σ V}
include h small

omit [DecidableEq E] in
theorem coxTopSubspace_inf_ties_le (dom : w ∈ (mod S R g F).dom) {X} (full : SteinbergRankThree.Lam.Full X) (l : ∀ k, coxTopSubspace R w ⊓ edge R g (F.src k) (F.tip k) (F.cell k) ≤ X) : coxTopSubspace R w ⊓ forestRelations R g F ≤ X := by
  rw [scalarSections_eq_sec_of_nonneg (nonneg_of_dom dom)] at l ⊢
  exact (Graphs.Roomy.le_hull (w := Lam.rate⁻¹ • w) (e := edges F) (α := cells g F) R.pi ⟨Graphs.isForest_edges F, fun _ => ⟨_, rfl⟩,
    fun e => (h.sparse (small e) _ _ _).mono le_sup_right le_rfl, fun a => h.lt (dom a) le_sup_right⟩).trans (hull_le full (iSup_le l))

omit h [Fintype E] [DecidableEq V] [Fintype V] in
theorem small_cell_put (o : S.Small ψ) (k) : S.Small ((F.put s ψ).cell k) := by simp only [update_apply]; split_ifs; exacts [o, small k]

theorem tops_inf_edgeRelations_put_le_comap (o : S.Small ψ) (dom : w ∈ (mod S R g (F.put s ψ)).dom) {X} (full : SteinbergRankThree.Lam.Full X) (l : forestRelations R g (F.sub (· ≠ s)) ≤ X)
    (k : ∀ x ∈ coxTopSubspace R w, R.pi.times f.1 x ∈ edge R g (F.src s) (F.tip s) ψ → R.pi.times f.1 x ∈ X) : coxTopSubspace R w ⊓ forestRelations R g (F.put s ψ) ≤ X.comap (R.pi.times f.1) := by
  refine coxTopSubspace_inf_ties_le R g h (small_cell_put small o) dom (full.comap _) fun e x ⟨m, z⟩ => ?_
  replace z : R.pi.times f.1 x ∈ edge R g (F.src e) (F.tip e) (update F.cell s ψ e) := Edge.mem_ker.2 fun δ t Z y k => by
    rw [Graphs.only_times f.2 y]; exact Graphs.times_mem_box f.2 (Edge.mem_ker.1 z δ t Z y k)
  obtain rfl | n := eq_or_ne e s
  · rw [update_self] at z; exact k x m z
  · rw [update_of_ne n] at z; exact l (Graphs.ker_le_jointKer (e := edges (F.sub (· ≠ s))) (α := cells g (F.sub (· ≠ s))) ⟨e, n⟩ z)

theorem Hangs.times_mem (H : Hangs F s a b) (k : Carries (F.cell a) (F.cell b) ψ A C) (o : S.Small A)
    (zero : ∀ w, ∀ x ∈ coxTopSubspace R w, R.pi.times f.1 x ∈ edge R g (F.tip a) (F.tip b) ψ) {x} (m : x ∈ coxTopSubspace R w) (z : x ∈ forestRelations R g (F.put s A)) :
    R.pi.times f.1 x ∈ forestRelations R g (F.put s C) := by
  obtain ⟨u, u₀, dom⟩ := exists_dom S R g (F.put s A) w
  obtain ⟨l, net⟩ := (Minors.wide_canons (ι := V) le_rfl).exists_isNet σ
  obtain ⟨q, net⟩ := net u u₀
  refine mem_edgeRelations_of_isNet R g net u₀ (Minors.canons_pos _) fun c => ?_
  have fn := (net.power c).1.1
  have deg : HasWidth (fun _ _ => Lam.rate * u) (q c) := .of_isSect (net.power c).1 u₀ (by ext; simp [Lam.rate_pos.ne'])
  rw [← Module.End.mul_apply, fn.commute_times f.2, Module.End.mul_apply, ← Submodule.mem_comap]
  exact tops_inf_edgeRelations_put_le_comap R g h small o dom ((Graphs.isForest_edges _).full_jointKer _ _) (edgeRelations_sub_le_put R g C) (fun x m z => H.inf_le R g k ⟨z, zero _ x m⟩)
    ⟨cox_acts_scalarSections (a := ⟨_, fn⟩) deg m, Graphs.times_mem_jointKer fn (Graphs.isForest_edges _) z⟩

theorem Hangs.le_comap (H : Hangs F s a b) (k : Carries (F.cell a).star (F.cell b).star ψ A C) (o : S.Small ψ) (o' : S.Small C) (deg : HasWidth v f.1)
    (zero : ∀ x ∈ coxTopSubspace R w, R.pi.times f.1 x ∈ edge R g (F.tip a) (F.tip b) A) (p : τ.Pos) (sp : Spare S F w τ t) (l : ψ.peak ≤ y • τ) (l' : C.peak ≤ y • τ) (lt : y < t) :
    coxTopSubspace R w ⊓ forestRelations R g (F.put s ψ) ≤ (fullHull (coxTopSubspace R (w + v) ⊓ edge R g (F.tip a) (F.tip b) C ⊔ forestRelations R g (F.sub (· ≠ s)))).comap (R.pi.times f.1) := by
  have other {e} (n : e ≠ s) := (edge_star R g (F.src e) (F.tip e) (F.cell e)).trans (Graphs.ker_le_jointKer (e := edges (F.sub (· ≠ s))) (α := cells g (F.sub (· ≠ s))) ⟨e, n⟩)
  refine tops_inf_edgeRelations_put_le_comap R g h small o ((sp.mono (fun z j => ?_) le_rfl).dom R g p (sub_pos.2 lt)) (full_fullHull _) (le_sup_right.trans (le_hull _)) fun x m z =>
    coxTopSubspace_inf_ties_le (F := H.turn C) R g h (fun k => ?_) ((sp.mono (fun z j => ?_) (le_add_of_nonneg_right deg.1)).dom R g p (sub_pos.2 lt)) (full_fullHull _)
      (fun k => le_trans ?_ (le_hull _)) ⟨cox_acts_scalarSections (a := f) deg m, Carries.inf_le (F := H.turn C) (s := 0) (a := 1) (b := 2) R g k ?_ ⟨zero x m, z⟩⟩
  · linarith [vertexWeight_update_le F s ψ z j, show _ ≤ y * τ j from l j]
  · fin_cases k; exacts [o', small_star (small a), small_star (small b)]
  · linarith [H.load_turn C z j, show _ ≤ y * τ j from l' j]
  · have x := other H.ne_a; have y := other H.ne_b
    rw [H.src_a] at x; rw [H.src_b] at y
    fin_cases k; exacts [le_sup_left, le_sup_of_le_right (inf_le_of_right_le x), le_sup_of_le_right (inf_le_of_right_le y)]
  · constructor <;> simp [turn, Fin.forall_fin_succ, H.root, (H.root _).symm, F.injective.eq_iff, H.ne_a, H.ne_a.symm, H.ne_b, H.ne.symm]

end

end SteinbergForms.Scalar.Equations
