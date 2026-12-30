import Gln.GaussianModel.SteinbergForms.Cycles.NearlyFlatTerms.FoldedPath
import Gln.GaussianModel.SteinbergForms.Cycles.NearlyFlatTerms.Defs

noncomputable section
namespace SteinbergForms.Cycle.Joint
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P ι n : Type} [MulAction G P] [Fintype ι] [Finite n] {S : Variety Ω G P} {F F' : S.Ground}
  {U V R : Set Site} {v η : ℝ} {k : ℕ} {Y Y' : Term Ω G P Unit Unit} {Z Z' : ℕ → Term Ω G P Unit Unit} {xs zs xs' zs' : List (Ω.Sub Unit)}
  {l : List (Stop Ω G P Unit)} {N : Tuple Ω G P Unit} {E : Term Ω G P Bool Unit} {B : Sheaf Ω G P Bool}
set_option linter.unusedSectionVars false

theorem valid_le {Y : Term Ω G P ι n} (y : Y.Valid F U) (l : F.GroundFieldLe F') : Y.Valid F' U :=
  { y with mem i := l.frames (y.mem i), const := ⟨l.const y.const.1, l.const y.const.2⟩ }
theorem isSlim_le {T : Stop Ω G P ι} (s : T.IsSlim F v) (l : F.GroundFieldLe F') : T.IsSlim F' v := { s with mem i := l.frames (s.mem i) }
theorem isPath_le {p : List (Stop Ω G P ι)} (s : IsPath F v U p) (l : F.GroundFieldLe F') : IsPath F' v U p := by
  induction p generalizing U with | nil => trivial | cons T p i => exact ⟨isSlim_le s.1 l, s.2.1, i s.2.2⟩
theorem Lists.le {Y : Term Ω G P ι Unit} (y : Lists Y F U xs) (l : F.GroundFieldLe F') : Lists Y F' U xs := { y with valid := valid_le y.valid l }

structure Expands (Y : Term Ω G P Unit Unit) (Z : ℕ → Term Ω G P Unit Unit) (F : S.Ground) (U : Set Site) (k : ℕ) (xs zs : List (Ω.Sub Unit)) : Prop where
  le : k ≤ xs.length
  whole : Lists Y F U (xs ++ zs)
  stop : ∀ b ≤ k, (Z b).toStop = Y.toStop
  top : ∀ b ≤ k, (Z b).top = Y.top ⊓ all (xs.take b)
  part : ∀ b ≤ k, Lists (Z b) F U (xs.drop (min (b + 1) k) ++ zs)

theorem Expands.along (h : Expands Y Z F U k xs zs) (s : Y.IsSlim F v) (p : IsPath F v U l) :
    Expands (Y.along l) (Z · |>.along l) F (U ∪ sitesOf l) k xs (zs ++ edges Y.toStop l) :=
  ⟨h.le, by simpa using h.whole.along s p, fun b i => by rw [Term.along_toStop, Term.along_toStop, h.stop b i],
    fun b i => by rw [Term.along_top, Term.along_top, h.top b i, inf_right_comm], fun b i => by simpa [h.stop b i] using (h.part b i).along (h.stop b i ▸ s) p⟩

theorem Expands.dot (h : Expands Y Z F U k xs zs) (h' : Expands Y' Z' F V k xs' zs') (d : Disjoint U V) (o : Disjoint (U ∪ V) N.sites) {g : G × G}
    (a : Almost (Y.top ⊓ N.space ⊓ Y'.top) (xs ++ zs ++ [Y.edgeDiagonal N id fun _ => g.1] ++ (xs' ++ zs' ++ [Y'.edgeDiagonal N id fun _ => g.2])) η) :
    |dot Y Y' N g - ∑ b ∈ .range (k + 1), (-1) ^ b * ∑ c ∈ .range (k + 1), (-1) ^ c * dot (Z b) (Z' c) N g| ≤ (k + 2) * (2 ^ k * 2 ^ k) * |η| / N.unit := by
  have e (Z) (xs xs' t : List (Ω.Sub Unit)) : co Z (xs ++ zs ++ (xs' ++ zs' ++ t)) = co Z (xs ++ (xs' ++ (zs ++ zs' ++ t))) := by
    simp only [co, meets_append]; congr 1; ac_rfl
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (a.sum₂ (zs := zs ++ zs' ++ [Y.edgeDiagonal N id fun _ => g.1, Y'.edgeDiagonal N id fun _ => g.2])
    (by grind) (by grind) (by grind) h.le h'.le) N.unit_pos.le)
  rw [← abs_of_pos N.unit_pos, ← abs_div, sub_div, Finset.sum_div, Joint.dot, h.whole.pairing h'.whole d o, e]; congr 2
  refine Finset.sum_congr rfl fun b i => ?_
  rw [mul_div_assoc, Finset.sum_div]; congr 1; refine Finset.sum_congr rfl fun c j => ?_
  rw [Finset.mem_range_succ_iff] at i j
  rw [Joint.dot, (h.part b i).pairing (h'.part c j) d o, e, mul_div_assoc, h.top b i, h'.top c j, h.stop b i, h'.stop c j]; congr 3; ac_rfl

def glue (Y : Term Ω G P Unit Unit) (E : Term Ω G P Bool Unit) : Term Ω G P Unit Unit where
  frame _ := E.frame true
  disjoint _ _ n := (n rfl).elim
  cell _ := E.cell true
  source := Y.top ⊓ E.source ⊓ (E.frame false).space
  rel := meets (E.top ⊓ Y.top) [E.rel, Y.rel, (Y.frame ()).D (E.frame false) (E.cell false)]

theorem glue_top : (glue Y E).top = E.top ⊓ Y.top := by simp [glue, Term.top, Tuple.space]; ac_rfl

theorem on_link : On (Y.sites ∪ E.sites) ((Y.frame ()).D (E.frame false) (E.cell false)) :=
  On.mono (Frame.on_D ..) (Set.union_subset_union (Y.subset_sites _) (E.subset_sites _))

theorem Lists.meets_cons {Y : Term Ω G P ι Unit} (h : Lists Y F U xs) {Q : Ω.Sub Unit} (o : On Uᶜ Q) : meets (Y.top ⊓ Q) (Y.rel :: zs) = meets (Y.top ⊓ Q) (xs ++ zs) := by
  rw [meets_append, meets, ← (meets_inf (xs := xs) (On.indep_compl h.valid.on_top o) fun x m => On.indep_compl (h.on x m) o).2, ← h.rel, pow_unit, inf_right_comm,
    inf_eq_right.2 h.valid.rel_le]

theorem Lists.glue (h : Lists E F V xs) (y : Y.Valid F U) (d : Disjoint U V) (f : S.Fits (Y.frame ()) (E.cell false)) :
    Lists (glue Y E) F (U ∪ V) (xs ++ [Y.rel, (Y.frame ()).D (E.frame false) (E.cell false)]) := by
  have e := h.valid
  have o := On.mono on_link (Set.union_subset_union y.sites e.sites)
  refine ⟨⟨fun _ => e.mem _, fun _ => e.fits _, ?_, by rw [sites_eq]; exact (E.subset_sites _).trans (e.sites.trans Set.subset_union_right), ?_, ?_,
    (meets_le _).trans glue_top.ge⟩, List.forall_mem_append.2 ⟨fun x m => On.inr (h.on x m), by simpa using ⟨On.inl y.on_rel, o⟩⟩,
    by rw [glue_top]; exact h.meets_cons (On.mono y.on_top d.subset_compl_right)⟩
  · have := y.const_top; have := e.const_top; have := y.const.2; have := e.const.1; have := e.const.2; have := F.const_space (e.mem false)
    have := F.const_D (y.mem ()) (e.mem false) (d.mono ((Y.subset_sites _).trans y.sites) ((E.subset_sites _).trans e.sites)) f (e.fits _)
    simp only [Joint.glue, meets, pow_unit]; constructor <;> in_class
  · rw [sites_eq]; simp only [Joint.glue]
    sites [y.on_top, e.on_source, e.sites, E.subset_sites true, E.subset_sites false, (E.frame false).on_space, show Disjoint (E.frame true).sites (E.frame false).sites from E.disjoint (by simp)]
  · simp only [Joint.glue, meets, pow_unit]; sites [y.on_top, e.on_top, y.on_rel, e.on_rel]

theorem co_represents (r : B.Represents E F V) {Q} (o : On Vᶜ Q) (z : ∀ x ∈ zs, On (Vᶜ ∪ E.sites) x) :
    co (B.term.top ⊓ Q) (B.term.rel :: zs) = co (E.top ⊓ Q) (E.rel :: zs) := by
  have k {Y : Term Ω G P Bool Unit} (y : Y.Valid F V) (s : Y.toStop = E.toStop) : meets (Y.top ⊓ Q) (Y.rel :: zs) = Y.ends Q (meets (E.space ⊓ Q) zs) := by
    have i {x : Ω.Sub Unit} (o : On (Vᶜ ∪ E.sites) x) : Indep x Y.source := by have := y.on_source; rw [s] at this; sites
    rw [meets, Term.ends]; simp only [pow_unit]
    rw [inf_right_comm, inf_eq_right.2 y.rel_le, Term.top, pow_unit, s, inf_assoc, inf_assoc, inf_eq_right.2 ((meets_le (xs := zs) (E.space ⊓ Q)).trans inf_le_left), inf_comm Y.source,
      inf_comm Y.source, (meets_inf (i (Class.inf _ (On.inr E.on_space) (On.inl o))) fun x m => i (z x m)).2]
  rw [co, co, k r.valid rfl, k (r.isOver.valid r.liesOn) r.stop]
  simpa using (r.exc_eq (ξ := meets (E.space ⊓ Q) zs) o (by
    clear k; induction zs with
    | nil => exact Class.bot _
    | cons x l i =>
      rw [List.forall_mem_cons] at z; exact Class.sup _ (Class.inf _ (Class.inf _ (On.inr E.on_space) (On.inl o)) (Class.pow _ z.1)) (i z.2)) ((meets_le _).trans inf_le_right)).symm

theorem dot_glue (r : B.Represents E F V) (y : Y.Valid F U) (d : Disjoint U V) (f : S.Fits (Y.frame ()) (E.cell false)) (s : E.IsSlim F v)
    (p : IsPath F v (U ∪ V) l) : ((glue Y B.term).along l).Valid F (U ∪ V ∪ sitesOf l) ∧ ∀ {Y' R} {N : Tuple Ω G P Unit}, Term.Valid Y' F R →
      Disjoint (U ∪ V ∪ sitesOf l) R → Disjoint (U ∪ V ∪ sitesOf l ∪ R) N.sites → ∀ g, dot ((glue Y B.term).along l) Y' N g = dot ((glue Y E).along l) Y' N g := by
  have t : (glue Y B.term).toStop = (glue Y E).toStop := by simp only [glue, r.stop]
  have w : (glue Y E).IsSlim F v := ⟨fun _ => s.mem _, fun _ => s.width _, fun _ => s.small _, fun _ => s.peak _⟩
  have a := ((lists r.valid).glue y d f).along w p
  have b := ((lists (r.isOver.valid r.liesOn)).glue y d (r.stop ▸ f)).along (t ▸ w) p
  refine ⟨b.valid, fun {Y' R N} z i j g => ?_⟩
  rw [dot, dot, a.pairing (lists z) i j, b.pairing (lists z) i j]
  simp only [Term.along_top, Term.along_toStop, glue_top, t, r.stop, inf_assoc, List.cons_append, List.nil_append]
  have u : (glue Y E).sites ⊆ E.sites := by rw [sites_eq]; exact E.subset_sites _
  have := p.disjoint
  refine congrArg (· / _) (co_represents r (by sites [y.on_top, on_spaces l, N.on_space, z.on_top]) ?_)
  simp only [List.forall_mem_cons, List.forall_mem_append]
  refine ⟨by sites [y.on_rel], by sites [on_link (Y := Y) (E := E), y.sites], fun x m => by sites [on_edges m], by sites [z.on_rel], ?_,
    by sites [Y'.on_path_relations N id fun _ => g.2, z.sites], by simp⟩
  have k (l : List (Stop Ω G P Unit)) (T) : (l.getLastD T).sites ⊆ T.sites ∪ sitesOf l := by
    induction l generalizing T with | nil => simp | cons A l i => rw [List.getLastD_cons]; exact (i A).trans Set.subset_union_right
  sites [(l.getLastD (glue Y E).toStop).on_path_relations N id fun _ => g.1, k l (glue Y E).toStop]

def trim (B : Sheaf Ω G P ι) : Sheaf Ω G P ι := { B with rel := B.space ⊓ B.rel }
theorem trim_term (B : Sheaf Ω G P ι) : (trim B).term = B.term := by simp [trim, Sheaf.term]
theorem liesOn_trim {B : Sheaf Ω G P ι} (h : B.LiesOn U) : (trim B).LiesOn U := ⟨h.frame, Class.inf _ h.space h.rel⟩

theorem isBundle_trim {B : Sheaf Ω G P ι} (h : B.IsBundle F v) : (trim B).IsBundle F v :=
  have e (M : Tuple Ω G P ι) : (trim B).null M id 1 = B.null M id 1 := by rw [← Sheaf.term_null, trim_term, Sheaf.term_null]
  ⟨h.within, h.fits, F.const.inf (B.const_space h.within.mem) h.const, fun ε p c => (h.split ε p c).map fun s =>
    { s with apart := liesOn_trim s.apart, into := by rw [e]; exact s.into, fixes := by rw [e]; exact s.fixes }, h.spare⟩

open Minors.Modules in
theorem through_eq {A : Sheaf Ω G P Unit} {T : Stop Ω G P Unit} (a : A.LiesOn U) (b : B.LiesOn V) (t : Disjoint U T.sites) (d : Disjoint (U ∪ T.sites) V) :
    A.through (T.frame ()) (trim B) = glue (A.term.hang T) B.term := by
  refine Term.ext rfl rfl (by simp [Sheaf.through, glue, space_eq T.toTuple]; simp [Sheaf.term, trim]) ?_
  simp only [Sheaf.through, glue, meets, Term.hang_top, Sheaf.term_top, Term.hang_rel, Sheaf.term_null, pow_unit, sup_bot_eq, ← space_eq]
  simp only [trim, Sheaf.term, Term.hang_toStop]
  set D := (T.frame ()).D (A.frame ()) (A.cell ()); set D' := (T.frame ()).D (B.frame false) (B.cell false)
  have le : D ≤ A.space ⊓ T.space := by simp [D, space_eq]
  let X := (A.sum T.toTuple (t.mono_left a.sites)).sum B.toTuple (by rw [Tuple.sum_sites]; sites [a.sites, b.sites])
  have c : Cuts (factors X) (A.space ⊓ T.space ⊓ B.space) := by
    rw [← show X.space = A.space ⊓ T.space ⊓ B.space by simp only [X, Tuple.sum_space]]; exact .finsetInf fun i _ => .frame (factors X) i
  have p : Plain (factors X) (A.null T.toTuple id 1) := .of <| by
    rintro ((i | i) | i); exacts [.inl ((A.null_le ..).trans (inf_le_of_left_le (A.space_le i))), .inl ((A.null_le ..).trans (inf_le_of_right_le (T.space_le i))),
      .inr (On.mono (a.null ..) (d.mono_right (b.frame i)).subset_compl_right)]
  have q : Plain (factors X) (B.space ⊓ B.rel) := .of <| by
    have o := Class.inf _ b.space b.rel
    rintro ((i | i) | i); exacts [.inr (On.mono o (d.mono_left ((a.frame i).trans Set.subset_union_left)).subset_compl_left),
      .inr (On.mono o (d.mono_left ((T.subset_sites i).trans Set.subset_union_right)).subset_compl_left), .inl (inf_le_of_left_le (B.space_le i))]
  have r : Plain (factors X) D' := .D (T := X) (.inl ⟨.inl (.inr ()), rfl⟩) (.inl ⟨.inr false, rfl⟩) _
  have e : A.null T.toTuple id 1 = A.space ⊓ A.rel ⊓ T.space ⊔ D := by simp [Sheaf.null, inf_right_comm _ A.rel]; rw [inf_eq_right.2 le]
  have s : Plain (factors X) (A.space ⊓ A.rel) := .of <| by
    have o := Class.inf _ a.space a.rel
    rintro ((i | i) | i); exacts [.inl (inf_le_of_left_le (A.space_le i)), .inr (On.mono o (t.mono_right (T.subset_sites i)).subset_compl_right),
      .inr (On.mono (On.inl o) (d.mono_right (b.frame i)).subset_compl_right)]
  rw [inf_comm B.space (_ ⊓ _), ← (c p).2 r, ← (c q).2 (p.sup r)]
  refine le_antisymm ?_ (inf_le_inf_left _ (by rw [e]; exact sup_le le_sup_right (le_sup_of_le_left (by gcongr; exact inf_le_left.trans inf_le_right))))
  have o : On Uᶜ (D' ⊔ B.space ⊓ B.rel) := by sites [(T.frame ()).on_D (B.frame false) (B.cell false), T.subset_sites (), b.frame false, b.space, b.rel]
  have k : A.space ⊓ (A.rel ⊔ D ⊔ D' ⊔ B.space ⊓ B.rel) ≤ A.space ⊓ A.rel ⊔ (B.space ⊓ B.rel ⊔ (A.null T.toTuple id 1 ⊔ D')) := by
    rw [sup_comm _ D, sup_assoc, sup_assoc, inf_comm, sup_inf_assoc_of_le _ (le.trans inf_le_left), inf_comm]
    grw [inf_sup_le_of_indep (On.indep_compl a.space o) (On.indep_compl a.rel o), ← show D ≤ A.null T.toTuple id 1 from le_sup_right.trans e.ge]
    exact le_of_eq (by ac_rfl)
  refine (le_inf inf_le_left ((inf_le_inf_right _ (inf_le_left.trans inf_le_left)).trans k)).trans ?_
  rw [(c s).2 (q.sup (p.sup r))]
  exact sup_le (le_inf inf_le_left (le_sup_of_le_right (le_sup_of_le_left (e ▸ le_sup_of_le_left fun _ m => ⟨m.2, m.1.1.2⟩)))) le_rfl

end SteinbergForms.Cycle.Joint
