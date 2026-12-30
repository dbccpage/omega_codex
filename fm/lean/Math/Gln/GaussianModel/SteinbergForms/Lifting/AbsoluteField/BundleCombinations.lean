import Gln.GaussianModel.SteinbergForms.Lifting.AbsoluteField.QuotientPaths
import Gln.GaussianModel.SteinbergForms.Cycles.FlatTermDecomposition
import Gln.GaussianModel.SteinbergForms.Cycles.EulerCharacteristics
import Gln.GaussianModel.SteinbergForms.Cycles.NearlyFlatTerms.Defs
import Gln.GaussianModel.SteinbergForms.Descent.Classes.CommonFramePairing

noncomputable section

namespace SteinbergForms.Lifting.Field
open Finset GaussianFoundations GaussianFoundations.Galois Maass SteinbergForms.Cycle MeasureTheory
open scoped Classical

variable {Ω K : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} {F : S.Ground} {U V W W' : Set Site} {v v' w w' x y : ℝ}
  {M : Tuple Ω G P Unit} {T : Stop Ω G P Unit} {l : List (Stop Ω G P Unit)} {g : G}

theorem distributes_emb {N : Lin} (f : Hom K N) {s : Set (K.Sub Unit)} {t} (l : t ⊆ (f ·) '' s) : Distributes s → Distributes t := fun ⟨L, s, d⟩ =>
  ⟨L.map ⟨⟨(f ·), f.map_sup⟩, f.map_inf⟩, l.trans (Set.image_mono s), by rintro _ ⟨a, p, rfl⟩ _ ⟨b, q, rfl⟩ _ ⟨c, r, rfl⟩; simpa using congr(f $(d a p b q c r))⟩

theorem excess_meets_embedding_eq_rank_sub [Ranked K] (f : Emb K Ω) (s : Finset (K.Sub Unit)) {Z l} (h : ∀ X, X ∈ l ↔ X ∈ s) :
    exc (f Z) (meets (f Z) (List.map (f ·) l)) = rk Z - rk (s.sup (Z ⊓ ·)) := by
  obtain rfl : l.toFinset = s := by ext; simp [h]
  rw [excess_of_le₂ (meets_le _), f.rk_eq, ← f.rk_eq (Finset.sup ..)]; congr 2
  clear h; induction l <;> simp [*]

open Term in
theorem pairing_eq_sum {Y Y' : Term Ω G P Unit Unit} (h : Y.IsChain F l U) (y : Y'.Valid F V) (d : Disjoint U V) (m : Disjoint (U ∪ V) M.sites) {g k} (le : k ≤ l.length)
    (f : Distributes {x | x ∈ (Y.marks l M id 1 ++ [Y'.null M id g]).map ((Y.along l).top ⊓ M.space ⊓ Y'.top ⊓ ·)}) :
    exc ((Y.along l).top ⊓ M.space ⊓ Y'.top) (meets ((Y.along l).top ⊓ M.space ⊓ Y'.top) (Y.marks l M id 1 ++ [Y'.null M id g])) / M.unit =
      ∑ b ∈ range (k + 1), (-1) ^ b * (Y.part l k b).pairing Y' M id 1 id g := by
  have pow (X : Ω.Sub Unit) := Variety.Ground.Over.pow_unit X
  have e {Y : Term Ω G P Unit Unit} {l} (h : Y.IsChain F l U) : exc ((Y.along l).top ⊓ M.space ⊓ Y'.top)
      (meets ((Y.along l).top ⊓ M.space ⊓ Y'.top) (Y.marks l M id 1 ++ [Y'.null M id g])) / M.unit = (Y.along l).pairing Y' M id 1 id g := by
    rw [meets_append, ← h.null_inf (m.mono_left le_sup_left) (On.compl y.on_top (d.union_left (m.mono_left le_sup_right).symm)), pairing]
    congr 3; ext x; have := @null_le _ _ _ _ _ _ _ _ _ _ _ _ M id g _ y.rel_le x; simp_all; tauto
  induction k generalizing Y l with
  | zero => simpa [part, after] using e h
  | succ k ih =>
    obtain _ | ⟨T, l⟩ := l; simp at le
    have r := h.choose_spec.choose_spec.1.rel_le
    have free := e h.free
    have next := ih h.next (by simpa using le)
    rw [show (Y.free.along (T :: l)).top = (Y.along (T :: l)).top by simp only [along_top]; rfl] at free
    rw [show ((Y.next T).along l).top ⊓ M.space ⊓ Y'.top = (Y.along (T :: l)).top ⊓ M.space ⊓ Y'.top ⊓ Y.rel by
      ext x; have := @r x; simp only [along_top, show (Y.next T).top = Y.rel ⊓ T.space.pow _ from rfl, spaces_cons, pow, Lin.Sub.mem_inf]; tauto] at next
    generalize (Y.along (T :: l)).top ⊓ M.space ⊓ Y'.top = Z at f free next ⊢
    let xs := edges Y.toStop (T :: l) ++ [((T :: l).getLastD Y.toStop).edgeDiagonal M id 1] ++ [Y'.null M id g]
    have c : ((Y.next T).marks l M id 1 ++ [Y'.null M id g]).map (Z ⊓ Y.rel ⊓ ·) = xs.map (Z ⊓ Y.rel ⊓ ·) := by
      simp only [xs, List.getLastD_cons]; exact congrArg (· :: _) (by simp [Term.next, inf_assoc])
    rw [meets_eq (Z := Z ⊓ _), c, ← meets_eq] at next
    specialize next (f.imp fun L => And.imp_left fun s => List.forall_mem_map.2 fun x k => by
      have s {x} (m : x ∈ Y.rel :: xs) : Z ⊓ x ∈ L := s (List.mem_map_of_mem (f := (Z ⊓ ·)) m)
      rw [inf_assoc, inf_inf_distrib_left]; exact L.inf_mem (s List.mem_cons_self) (s (List.mem_cons_of_mem _ k)))
    rw [show meets Z (Y.free.marks (T :: l) M id 1 ++ [Y'.null M id g]) = meets Z xs from show meets Z (⊥ :: xs) = _ by simp only [meets, pow, inf_bot_eq, bot_sup_eq]] at free
    refine (congrArg (· / _) (Distributes.quotRank_meets_cons (x := Y.rel) (xs := xs) f)).trans ?_
    rw [sub_div, free, next, sum_range_succ' _ (k + 1)]; simp [part, after, pow_succ, sub_eq_neg_add]

variable (F) in
def Extrapolates (e : G → ℝ) (w : ℝ) (N : Tuple Ω G P Unit → G → ℝ → Prop) (x : ℝ) : Prop := ∃ (p : G → MvPolynomial (Unit × Fin 2) ℝ) (U : Set Site),
  U.Countable ∧ (∀ M g, Cyc.Wide F (M.frame ()) (max 1 w) U → N M g ((p g).eval ((M.frame ()).width ·.2))) ∧ (∀ g k, (p g).degreeOf k ≤ G.m) ∧
    Integrable (fun g => e g * (p g).eval 0) ∧ x = ∫ g, e g * (p g).eval 0

theorem _root_.SteinbergForms.Cycle.IsPath.isSlim_of_mem (p : IsPath F v U l) (m : T ∈ l) : T.IsSlim F v := by
  induction m generalizing U; exacts [p.1, by apply_assumption; exact p.2.2]

theorem sites_unit (M : Tuple Ω G P Unit) : M.sites = (M.frame ()).sites := Set.iUnion_const (M.frame ()).sites
theorem space_unit (M : Tuple Ω G P Unit) : M.space = (M.frame ()).space := by simp [Tuple.space]

variable [IsRich Ω] [Tensor K] [Complete K] {j : PartialFieldEmb F.const K} (O : F.Over j) {e : G → ℝ}

theorem Extrapolates.unique {N} (h : Extrapolates F e w N x) (k : Extrapolates F e v N y) (u : ∀ M g x y, N M g x → N M g y → x = y) : x = y := by
  obtain ⟨p, U, c, h, -, -, rfl⟩ := h
  obtain ⟨q, V, d, k, -, -, rfl⟩ := k
  rw [funext fun g => Cyc.poly_ext F (max (max 1 w) (max 1 v)) (c.union d) fun M m => u ⟨fun _ => M, fun _ _ z => (z rfl).elim⟩ g _ _
    (h _ g ⟨m.mem, (le_of_max_le_left <| m.le ·), m.off.mono_left le_sup_left⟩) (k _ g ⟨m.mem, (le_of_max_le_right <| m.le ·), m.off.mono_left le_sup_right⟩)]

theorem integrable_euler [S.Smooth] (int : Integrable e) {Y : Sheaf Ω G P (Unit ⊕ Unit)} (b : Y.IsBundle F v) :
    Integrable fun g => e g * (Y.poly S (Sum.elim id id) (Sum.elim 1 fun _ => g)).eval 0 := by
  obtain ⟨C, le⟩ := Sheaf.exists_abs_euler_le G (Unit ⊕ Unit) Unit v
  have c : Continuous fun g : G => Sum.elim (1 : Unit → G) fun _ : Unit => g := continuous_pi (Sum.forall.2 ⟨fun _ => continuous_const, fun _ => continuous_id⟩)
  have := (b.continuous_euler (Sum.elim id id)).comp c
  simpa only [Function.comp_def, Sheaf.euler] using
    int.mul_bdd this.aestronglyMeasurable (.of_forall fun g => (Real.norm_eq_abs _).trans_le (le b (Sum.elim id id) (Sum.elim 1 fun _ => g)))

theorem extrapolates [S.Smooth] [IsRich K] (int : Integrable e) {α : Type} [Fintype α] {N : Tuple Ω G P Unit → G → ℝ → Prop}
    {y z : α → Cyc K F} (c : α → ℝ) (a : ∀ i, (y i).IsBundle j v)
    (b : ∀ i, (z i).IsBundle j v) (u : U.Countable)
    (h : ∀ (M : Tuple Ω G P Unit) g, Cyc.Wide F (M.frame ()) (max 1 w) U → N M g (∑ i, c i * (Cyc.poly O (y i) (z i) g).eval ((M.frame ()).width ·.2))) :
    Extrapolates F e w N (∑ i, c i * Cyc.pair j e (y i) (z i)) := by
  have k i : Integrable fun g => e g * (Cyc.poly O (y i) (z i) g).eval 0 := by simpa only [Cyc.poly] using integrable_euler int ((a i).box (b i) O)
  have eq i := (a i).pair_eq_integral (e := e) (b i) O
  have deg i g := (a i).degreeOf_le (g := g) (b i) O
  obtain ⟨p, q⟩ : ∃ p : α → G → _, ∀ i g, Cyc.poly O (y i) (z i) g = p i g := ⟨_, fun _ _ => rfl⟩
  simp only [q] at k eq deg h
  refine ⟨fun g => ∑ i, MvPolynomial.C (c i) * p i g, U, u, by simpa using h, fun g k => (MvPolynomial.degreeOf_sum_le ..).trans
    (Finset.sup_le fun i _ => (MvPolynomial.degreeOf_C_mul_le ..).trans (deg ..)), ?_⟩
  simp only [map_sum, map_mul, MvPolynomial.eval_C, mul_sum, mul_left_comm (e _)]
  exact ⟨integrable_finsetSum _ fun i _ => (k i).const_mul _, by simp only [integral_finsetSum _ fun i _ => (k i).const_mul (c i), integral_const_mul, eq]⟩

abbrev overStop (T : Stop Ω G P Unit) : Stop O.N G O.Q Unit := ⟨O.tuple (T.frame ()), T.cell⟩

theorem pathRelations_tuple_eq_emb (s : T.IsSlim F v) (m : Cyc.Wide F (M.frame ()) 1 T.sites) :
    (overStop O T).edgeDiagonal (O.tuple (M.frame ())) id (fun _ => g) = O.emb (j (T.edgeDiagonal M id fun _ => g)) := by
  let Y : Cyc.Term K F := ⟨⟨_, T.cell (), ⊥, s.mem ()⟩, ⊤⟩
  have y : Y.Valid j T.sites := ⟨⟨s.fits s (), T.subset_sites (), Class.bot _⟩, Class.top _, bot_le⟩
  have r : Cyc.Root F _ Y.cell _ := ⟨m.mem, s.fits_of () m.mem m.le, m.off⟩
  refine (O.relations_term_eq_emb_diagonal y r g).trans (congrArg _ ?_)
  rw [Stop.edgeDiagonal, univ_unique, sup_singleton, j.map_inf (F.const.inf (T.const_space s.mem) (M.const_space fun _ => m.mem)) (y.const_D (r.translate _)),
    j.map_inf (T.const_space s.mem) (M.const_space fun _ => m.mem)]
  exact right_eq_inf.2 (by simpa [space_unit, and_comm] using! y.D_le (j := j) (r.translate g⁻¹))

theorem over_path (p : IsPath F v U l) :
    IsPath O.ground v U (l.map (overStop O)) ∧ sitesOf (l.map (overStop O)) = sitesOf l ∧ spaces (l.map (overStop O)) = O.emb (j (spaces l)) := by
  induction l generalizing U with
  | nil => simp [IsPath]
  | cons T l h =>
    have m := p.1.mem ()
    have s := (O.tuple_sites m).trans (sites_unit _).symm
    obtain ⟨a, b, c⟩ := h p.2.2
    exact ⟨⟨⟨fun _ => O.hom.mem m, fun _ => by simpa [O.hom.width_eq m] using p.1.width (), O.like.nhd_eq ▸ p.1.small, O.like.bound_eq ▸ p.1.peak⟩, s ▸ p.2.1, s ▸ a⟩,
      congr($s ∪ $b), by rw [spaces_cons (T := T), j.map_inf (T.const_space p.1.mem) (Arm.const_spaces p.2.2)]; simp [c, O.tuple_space m, space_unit T.toTuple]⟩

theorem over_links (p : IsPath F v U (T :: l)) (m : Cyc.Wide F (M.frame ()) 1 (sitesOf (T :: l))) (g) :
    links (overStop O T) (l.map (overStop O)) (O.tuple (M.frame ())) g = ((links T l M g).map (j ·)).map (O.emb ·) := by
  induction l generalizing T U with
  | nil => simpa [links] using pathRelations_tuple_eq_emb O (g := g) p.1 ⟨m.1, m.2, m.3.mono_left le_sup_left⟩
  | cons T' l ih =>
    have := pathRelations_tuple_eq_emb O (g := 1) (M := T'.toTuple) p.1 ⟨p.2.2.1.mem (), (p.2.2.1.width () · |>.1), sites_unit T'.toTuple ▸ p.2.2.2.1.mono_left le_sup_right⟩
    simpa [links, -List.getLastD_eq_getLast?, List.getLastD_cons] using! And.intro this (ih p.2.2 ⟨m.1, m.2, m.3.mono_left le_sup_right⟩)

namespace Arm

def last {α : Type} (a : Arm Ω G P α) : Stop Ω G P Unit := a.path.getLastD a.stop

variable (a b : Arm Ω G P (K.Sub Unit))

variable (j) in
structure Valid (U : Set Site) (v : ℝ) : Prop where
  countable : U.Countable
  path : IsPath F v U (a.stop :: a.path)
  source : On U a.source
  rel : On (U ∪ a.stop.sites) a.rel
  le : a.rel ≤ a.source ⊓ j a.stop.space
  long : 2 * G.m < a.path.length

abbrev term : Term O.N G O.Q Unit Unit := ⟨overStop O a.stop, O.emb a.source, O.emb a.rel⟩
abbrev list : List (Stop O.N G O.Q Unit) := a.path.map (overStop O)

structure Parts (B : Fin (2 * G.m + 1) → Cyc K F) (V : Set Site) (w : ℝ) : Prop where
  countable : V.Countable
  frame (i) : (B i).frame = a.last.frame ()
  cell (i) : (B i).cell = a.last.cell ()
  isBundle (i) : (B i).IsBundle j w
  represents (i) : (O.sheaf (B i)).Represents ((a.term O).part (a.list O) (2 * G.m) i) O.ground V

namespace Valid
variable {a b} (h : a.Valid j U v)
include h

theorem term : (a.term O).Valid O.ground (U ∪ a.stop.sites) ∧ (a.term O).IsSlim O.ground v ∧ IsPath O.ground v (U ∪ a.stop.sites) (a.list O) ∧
    U ∪ a.stop.sites ∪ sitesOf (a.list O) = U ∪ a.sites := by
  have p := (over_path O h.path).1
  have s : (a.term O).sites = _ := (O.tuple_sites (h.path.1.mem ())).trans (sites_unit _).symm
  refine ⟨⟨p.1.mem, p.1.fits p.1, by simp [O.const_eq], s ▸ le_sup_right, O.emb.on (On.mono h.source (Set.subset_sdiff.2 ⟨le_sup_left, s ▸ h.path.2.1⟩)), O.emb.on h.rel,
    (O.emb.mono h.le).trans ?_⟩, p.1, (over_path O h.path.2.2).1, by rw [(over_path O h.path.2.2).2.1, Set.union_assoc]; rfl⟩
  simp [Term.top, O.tuple_space (h.path.1.mem ()), space_unit a.stop.toTuple]

theorem isChain : (a.term O).IsChain O.ground (a.list O) (U ∪ a.sites) := let ⟨y, s, p, e⟩ := h.term O; ⟨_, v, y, fun _ => s, p, e.le⟩

theorem top : ((a.term O).along (a.list O)).top = O.emb (a.top (j ·)) := by
  rw [Term.along_top, Arm.top, Hom.map_inf, ← (over_path O h.path).2.2]; simp [Term.top, inf_assoc]

theorem marks (m : Cyc.Wide F (M.frame ()) 1 a.sites) (g) :
    (a.term O).marks (a.list O) (O.tuple (M.frame ())) id (fun _ => g) = (a.rel :: (a.pathDiagonals M g).map (j ·)).map (O.emb ·) :=
  congrArg (O.emb a.rel :: ·) (over_links O h.path m g)

theorem pairing (k : b.Valid j V v') (d : Disjoint (U ∪ a.sites) (V ∪ b.sites)) (m : Cyc.Wide F (M.frame ()) 1 (U ∪ a.sites ∪ (V ∪ b.sites))) (f : a.Flat₂ b M g (j ·)) :
    (rk (a.whole b M (j ·)) - rk (a.null b M g (j ·))) / M.unit = ∑ i : Fin (2 * G.m + 1), ∑ k : Fin (2 * G.m + 1), (-1) ^ i.1 * ((-1) ^ k.1 *
      ((a.term O).part (a.list O) (2 * G.m) i).pairing ((b.term O).part (b.list O) (2 * G.m) k) (O.tuple (M.frame ())) id 1 id fun _ => g) := by
  have off := O.tuple_sites m.mem ▸ m.off
  have x := h.marks O ⟨m.1, m.2, m.3.mono_left (le_sup_right.trans le_sup_left)⟩ 1
  have y := k.marks O ⟨m.1, m.2, m.3.mono_left (le_sup_right.trans le_sup_right)⟩ g
  have top : Term.whole (a.list O) (b.list O) (O.tuple (M.frame ())) (a.term O) (b.term O) = O.emb (a.whole b M (j ·)) := by
    simp [Term.whole, whole, h.top O, k.top O, O.tuple_space m.mem, space_unit M]
  have := Term.Flat₂.pairing_eq_sum (π := id) (π' := id) (g := fun _ => 1) (g' := fun _ => g) (k := 2 * G.m) (k' := 2 * G.m) (h.isChain O) (k.isChain O) d off
    (distributes_emb O.emb.toHom (by
      rw [x, y, top, ← List.map_append, List.map_map]
      exact List.forall_mem_map.2 fun X m => ⟨_, ⟨X, by simpa only [both, Arm.marks, mem_coe, mem_union, List.mem_toFinset, List.mem_append] using m, rfl⟩, Hom.map_inf ..⟩) f)
    (by simpa using h.long.le) (by simpa using k.long.le)
  simp only [sum_range, mul_sum] at this
  refine .trans ?_ this
  rw [Term.pairing_eq (h.isChain O) (k.isChain O) d off, x, y, top, ← List.map_append, excess_meets_embedding_eq_rank_sub O.emb.toEmb (a.both b M g (j ·))
    (by simp only [both, Arm.marks, mem_union, List.mem_toFinset, List.mem_append, implies_true]), O.tuple_unit m.mem]
  simp [null, Tuple.unit]

variable [S.Smooth]

theorem meeting [IsRich K] {Y : Cyc.Term K F} (k : Y.Valid j V) (d : Disjoint (U ∪ a.sites) V) (m : Cyc.Wide F (M.frame ()) 1 (U ∪ a.sites)) (r : Cyc.Root F (M.frame ()) Y.cell V)
    (f : a.Flat M (j ·) (Y.top j) (Y.null j ((M.frame ()).translate g⁻¹))) :
    (rk (a.top (j ·) ⊓ (j M.space ⊓ Y.top j)) - rk (a.ends M (j ·) (Y.top j) (Y.null j ((M.frame ()).translate g⁻¹)))) / M.unit =
      ∑ i : Fin (2 * G.m + 1), (-1) ^ i.1 * ((a.term O).part (a.list O) (2 * G.m) i).pairing (O.term Y) (O.tuple (M.frame ())) id 1 id fun _ => g := by
  have := pairing_eq_sum (g := fun _ => g) (k := 2 * G.m) (h.isChain O) (k.over O) d (O.tuple_sites m.mem ▸ m.off.union_left r.off) (by simpa using h.long.le)
  erw [h.marks O ⟨m.1, m.2, m.3.mono_left le_sup_right⟩ 1] at this
  rw [O.term_null k r, h.top O, O.tuple_space m.mem, O.term_top, inf_assoc, ← Hom.map_inf, ← Hom.map_inf, ← space_unit, ← List.map_singleton (f := (O.emb ·)),
    ← List.map_append, List.map_map, sum_range, O.tuple_unit m.mem,
    excess_meets_embedding_eq_rank_sub O.emb.toEmb (insert (Y.null j ((M.frame ()).translate g⁻¹)) (a.marks M 1 (j ·))) (fun _ => by simp [Arm.marks]; grind)] at this
  refine .trans (by simp [ends, Tuple.unit]) (this (distributes_emb O.emb.toHom (fun _ x => ?_) f))
  obtain ⟨X, m, rfl⟩ := List.mem_map.1 x
  refine ⟨_, ⟨X, ?_, rfl⟩, Hom.map_inf ..⟩
  simp [Arm.marks] at m ⊢; grind

theorem exists_parts (c : W.Countable) (f : ∀ M, Cyc.Wide F (M.frame ()) w W → a.Flat M (j ·) ⊤ ⊥) (r : V.Countable) (d : Disjoint (U ∪ a.sites) V) :
    ∃ B W, U ∪ a.sites ⊆ W ∧ Disjoint W V ∧ a.Parts O B W (reach G Unit (max (max (max w 1) (pathSize G Unit v (a.path.length + 1))) S.bound)) := by
  obtain ⟨y, s, p, e⟩ := h.term O
  have u := h.countable.union (countable_sitesOf (a.stop :: a.path))
  have flat : (a.term O).FlatOnFrames O.ground (U ∪ a.stop.sites) (a.list O) (max w 1) := fun x l => by
    obtain ⟨M, m, z, d⟩ := F.exists_tuple (u.union c) (w := fun i _ => x i) fun i _ => one_pos.trans_le (le_of_max_le_right (l i))
    rw [sites_unit] at d
    refine ⟨O.tuple (M.frame ()), by rw [e, O.tuple_sites (m ())]; exact d.mono_left le_sup_left, fun _ => ⟨O.hom.mem (m ()), by simp [O.hom.width_eq (m ()), z]⟩, ?_⟩
    have k := h.marks O (M := M) ⟨m (), by simpa [z] using le_of_max_le_right (l ()), d.mono_left (le_sup_right.trans le_sup_left)⟩ 1
    refine distributes_emb O.emb.toHom ?_ (f M ⟨m (), by simpa [z] using le_of_max_le_left (l ()), d.mono_left le_sup_right⟩)
    have top : (a.term O).top ⊓ (spaces (a.list O) ⊓ (O.tuple (M.frame ())).space).pow Unit = O.emb (a.top (j ·) ⊓ (j M.space ⊓ ⊤)) := by
      rw [Hom.map_inf, ← h.top O, Term.along_top]; simp [O.tuple_space (m ()), space_unit M, inf_assoc]
    rw [← inf_eq_left.2 y.rel_le, inf_assoc, top, inf_comm (a.term O).rel, Term.along_toStop]
    simp only [Variety.Ground.Over.pow_unit]
    rw [← Set.image_insert_eq (f := (O.emb _ ⊓ ·)), Set.image_image]
    rintro _ ⟨X, m, rfl⟩
    obtain rfl | m : X = ⊥ ∨ X ∈ (a.term O).marks (a.list O) (O.tuple (M.frame ())) id fun _ => 1 := by
      simp only [Term.marks, Set.mem_insert_iff, Set.mem_ofPred, List.mem_cons, List.mem_append] at m ⊢; tauto
    · exact ⟨⊥, by simp⟩
    obtain ⟨X, x, rfl⟩ := List.mem_map.1 (k ▸ m)
    exact ⟨X, by simpa [Arm.marks] using .inr (by simpa using x), Hom.map_inf ..⟩
  choose B W b c d r using fun i : Fin (2 * G.m + 1) => y.exists_parts (k := 2 * G.m) s p flat (by simp) (by simpa using h.long)
    (h.countable.union a.stop.countable) r (e ▸ d) i.is_le
  have stop i : (B i).term.toStop = overStop O a.last := by rw [(r i).stop, Term.part_toStop, Term.along_toStop]; exact List.getLastD_map
  have ex i : ∃ X, O.sheaf ⟨a.last.frame (), a.last.cell (), X, (h.path.isSlim_of_mem List.getLastD_mem_cons).mem ()⟩ = B i := by
    obtain ⟨X, -, e⟩ := O.const_eq.le (r i).isOver.const
    exact ⟨X, (congrArg (fun T : Stop .. => Sheaf.mk T.toTuple T.cell (O.emb X)) (stop i).symm).trans (congrArg (Sheaf.mk _ _) e)⟩
  choose X eq using ex
  have le i : W i ⊆ U ∪ a.sites ∪ ⋃ i, W i := (Set.subset_iUnion ..).trans le_sup_right
  refine ⟨fun i => ⟨_, _, X i, (h.path.isSlim_of_mem List.getLastD_mem_cons).mem ()⟩, _, le_sup_left, Disjoint.union_left ‹_› (Set.disjoint_iUnion_left.2 d),
    u.union (Set.countable_iUnion c), fun _ => rfl, fun _ => rfl, fun i => ⟨O, by erw [eq, ← O.like.bound_eq]; simpa using b i⟩, fun i => ?_⟩
  erw [eq]
  exact ⟨(r i).stop, (r i).isOver, (r i).liesOn.mono (le i), (r i).valid.mono (le i), fun o p => (r i).exc_eq (On.mono o (Set.compl_subset_compl.2 (le i)))
    (On.mono p (Set.union_subset_union_left _ (Set.compl_subset_compl.2 (le i))))⟩

end Valid
end Arm
end SteinbergForms.Lifting.Field
