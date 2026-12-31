import Gln.GaussianModel.SteinbergForms.Cycles.SheafComplexes
import Gln.GaussianModel.SteinbergForms.Cycles.ExternalProduct

noncomputable section
namespace SteinbergForms.Cycle
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P ι κ n n' : Type} [MulAction G P] [Fintype ι] [Fintype κ] [Finite n] [Finite n']
  {S : Variety Ω G P} {F : S.Ground} {U V : Set Site} {v v' : ℝ} {T T' : Stop Ω G P ι} {l l' : List (Stop Ω G P ι)} {Q R E ξ : Ω.Sub Unit}
set_option linter.unusedSectionVars false

theorem pow_inf' (Q R : Ω.Sub Unit) : (Q ⊓ R).pow n = Q.pow n ⊓ R.pow n := by ext; simp [forall_and]
theorem pow_mono' (l : Q ≤ R) : Q.pow n ≤ R.pow n := fun _ h => mem_pow.2 fun i => l (mem_pow.1 h i)

theorem image_inf_pow {f : Ω.Map n n'} {A} (i : Indep f.graph Q) (j : Indep A Q) : f.image (A ⊓ Q.pow n) = f.image A ⊓ Q.pow n' := by
  have k : Indep f.ker Q := Class.HasMap.preimage (P := Apart Q) i (Class.bot _)
  refine (eq_of_le_of_rk_le ?_ ?_).symm
  · have := map_inf_pow (X := f.graph ⊓ A.comap .fst) (Q := Q) (by indep) .snd
    rintro y ⟨a, b⟩
    obtain ⟨x, m, rfl⟩ := Lin.Map.mem_image.1 a
    obtain ⟨z, h, e⟩ := mem_map.1 (this.ge (x := f x) (mem_inf.2 ⟨mem_map.2 ⟨Sum.elim x (f x), by simpa [Lin.Map.mem_graph], by simp⟩, b⟩))
    simp only [mem_inf, Lin.Map.mem_graph, mem_comap, Mat.pull_app, mem_pow] at h e
    exact Lin.Map.mem_image.2 ⟨_, mem_inf.2 ⟨h.1.2, mem_pow.2 fun i => h.2 (.inl i)⟩, h.1.1.trans e⟩
  · rw [rk_inf_pow (Class.HasMap.image (P := Apart Q) i j), f.rk_image, f.rk_image, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_right_comm, rk_inf_pow j,
      rk_inf_pow (j.inf_left k), sub_mul]

theorem apply_mem_pow {f : Ω.Map n n'} (i : Indep f.graph Q) {x} (m : x ∈ Q.pow n) : f x ∈ Q.pow n' :=
  ((image_inf_pow i (A := ⊤) .top_left).le (Lin.Map.mem_image.2 ⟨x, ⟨trivial, m⟩, rfl⟩)).2

theorem image_pow_le {f : Ω.Map n n'} (i : Indep f.graph Q) (A) : f.image (A ⊓ Q.pow n) ≤ f.image A ⊓ Q.pow n' :=
  le_inf (f.image_mono inf_le_left) (Lin.Map.image_le_iff.2 fun _ m => Lin.Map.mem_preimage.2 (apply_mem_pow i m.2))

@[simp] theorem spaces_nil : spaces ([] : List (Stop Ω G P ι)) = ⊤ := rfl
@[simp] theorem spaces_cons : spaces (T :: l) = T.space ⊓ spaces l := rfl
@[simp] theorem sitesOf_nil : sitesOf ([] : List (Stop Ω G P ι)) = ∅ := rfl
@[simp] theorem sitesOf_cons : sitesOf (T :: l) = T.sites ∪ sitesOf l := rfl
@[simp] theorem sitesOf_append : sitesOf (l ++ l') = sitesOf l ∪ sitesOf l' := by induction l <;> simp [*, Set.union_assoc]
@[simp] theorem spaces_append : spaces (l ++ l') = spaces l ⊓ spaces l' := by induction l <;> simp [*, inf_assoc]
@[simp] theorem units_nil : units ([] : List (Stop Ω G P ι)) = 1 := rfl
@[simp] theorem units_cons : units (T :: l) = T.unit * units l := rfl
@[simp] theorem units_append : units (l ++ l') = units l * units l' := by simp [units]

theorem units_pos : ∀ l : List (Stop Ω G P ι), 0 < units l | [] => one_pos | T :: l => mul_pos T.unit_pos (units_pos l)
theorem countable_sitesOf : ∀ l : List (Stop Ω G P ι), (sitesOf l).Countable | [] => Set.countable_empty | T :: l => T.countable.union (countable_sitesOf l)
theorem on_spaces : ∀ l : List (Stop Ω G P ι), On (sitesOf l) (spaces l)
  | [] => Class.top _
  | T :: l => Class.inf _ (On.inl T.on_space) (On.inr (on_spaces l))

theorem Stop.IsSlim.mono (h : T.IsSlim F v) (k : v ≤ v') : T.IsSlim F v' := { h with width i a := (h.width i a).imp_right k.trans' }

theorem Stop.IsSlim.fits_of (h : T.IsSlim F v) (i) {M} (m : M ∈ F.frames) (w : ∀ a, 1 ≤ M.width a) : S.Fits M (T.cell i) :=
  ⟨F.subset m, h.small i, fun a => by have := h.peak i a; have := w a; simp only [Pi.smul_apply, smul_eq_mul]; linarith⟩

theorem Stop.IsSlim.fits (h : T.IsSlim F v) (k : T'.IsSlim F v') (i) : S.Fits (T'.frame i) (T.cell i) := h.fits_of i (k.mem i) fun a => (k.width i a).1

theorem isPath_iff : IsPath F v U l ↔ IsPath F v ∅ l ∧ Disjoint U (sitesOf l) := by
  induction l generalizing U with
  | nil => simp [IsPath]
  | cons T l h => simp only [IsPath]; rw [h, h (U := ∅ ∪ _)]; simp; tauto

theorem isPath_append : IsPath F v U (l ++ l') ↔ IsPath F v U l ∧ IsPath F v (U ∪ sitesOf l) l' := by
  induction l generalizing U <;> simp [IsPath, *, and_assoc, Set.union_assoc]

theorem IsPath.disjoint (h : IsPath F v U l) : Disjoint U (sitesOf l) := (isPath_iff.1 h).2
theorem IsPath.off (h : IsPath F v U l) (d : Disjoint V (sitesOf l)) : IsPath F v V l := isPath_iff.2 ⟨(isPath_iff.1 h).1, d⟩
theorem IsPath.anti (h : IsPath F v U l) (s : V ⊆ U) : IsPath F v V l := h.off (h.disjoint.mono_left s)

theorem IsPath.mono (h : IsPath F v U l) (k : v ≤ v') : IsPath F v' U l := by
  induction l generalizing U with
  | nil => trivial
  | cons T l i => exact ⟨h.1.mono k, h.2.1, i h.2.2⟩

namespace Stop
variable (T) (M : Tuple Ω G P κ) (π : ι → κ) (g : ι → G)

theorem diagonalSum_le_inf : T.edgeDiagonal M π g ≤ T.space ⊓ M.space := Finset.sup_le fun _ _ => inf_le_left

theorem diagonalSum_eq_null : T.edgeDiagonal M π g = (Sheaf.mk T.toTuple T.cell ⊥).null M π g := by simp [edgeDiagonal, Sheaf.null]

theorem on_path_relations : On (T.sites ∪ M.sites) (T.edgeDiagonal M π g) := diagonalSum_eq_null T M π g ▸ Sheaf.LiesOn.null M π g ⟨T.subset_sites, Class.bot _⟩

theorem const_starRelations (m : ∀ i, T.frame i ∈ F.frames) (m' : ∀ k, M.frame k ∈ F.frames) (d : Disjoint T.sites M.sites) (f : ∀ i, S.Fits (T.frame i) (T.cell i))
    (f' : ∀ i, S.Fits (M.frame (π i)) (T.cell i)) : F.const (T.edgeDiagonal M π g) := diagonalSum_eq_null T M π g ▸
  Sheaf.IsOver.const_null ⟨m, f, F.const.bot⟩ m' ⟨fun i => (T.subset_sites i).trans d.subset_compl_right, Class.bot _⟩ (fun i => (f' i).wide) g

end Stop

theorem on_edges {D} (m : D ∈ edges T l) : On (T.sites ∪ sitesOf l) D := by
  induction l generalizing T with
  | nil => simp at m
  | cons T' l h =>
    obtain rfl | m := List.mem_cons.1 m
    exacts [On.mono (T.on_path_relations ..) (Set.union_subset_union_right _ Set.subset_union_left), On.inr (h m)]

namespace Term
variable {Y : Term Ω G P ι n}

@[simp] theorem along_nil : Y.along [] = Y := rfl
@[simp] theorem along_cons : Y.along (T :: l) = (Y.hang T).along l := rfl
@[simp] theorem along_append : Y.along (l ++ l') = (Y.along l).along l' := List.foldl_append ..
@[simp] theorem hang_top : (Y.hang T).top = Y.top ⊓ T.space.pow n := rfl
theorem along_toStop : (Y.along l).toStop = l.getLastD Y.toStop := by
  induction l generalizing Y <;> simp [*, -List.getLastD_eq_getLast?, List.getLastD_cons, List.getLastD_nil]

theorem along_top : (Y.along l).top = Y.top ⊓ (spaces l).pow n := by
  induction l generalizing Y <;> simp [*, pow_inf', inf_assoc]

namespace Valid
variable (h : Y.Valid F U)
include h

theorem on_top : On U Y.top := Class.inf _ (On.mono h.on_source Set.sdiff_subset) (Class.pow _ (On.mono Y.on_space h.sites))
theorem const_top : F.const Y.top := F.const.inf h.const.1 (F.const.pow (Y.const_space h.mem))

theorem mono (s : U ⊆ V) : Y.Valid F V :=
  { h with sites := h.sites.trans s, on_source := On.mono h.on_source (Set.sdiff_subset_sdiff_left s), on_rel := On.mono h.on_rel s }

theorem hang' (m : ∀ i, T.frame i ∈ F.frames) (f : ∀ i, S.Fits (T.frame i) (T.cell i)) (f' : ∀ i, S.Fits (T.frame i) (Y.cell i)) (d : Disjoint U T.sites) :
    (Y.hang T).Valid F (U ∪ T.sites) :=
  ⟨m, f, ⟨h.const_top, F.const.sup (F.const.inf h.const.2 (F.const.pow (T.const_space m)))
    (F.const.inf h.const_top (F.const.pow (Y.const_starRelations _ _ _ h.mem m (d.mono_left h.sites) h.fits f')))⟩, Set.subset_union_right,
    On.mono h.on_top (Set.subset_sdiff.2 ⟨Set.subset_union_left, d⟩),
    by rw [hang_rel, null]; sites [h.on_top, h.on_rel, T.on_space, Y.on_path_relations T.toTuple id 1, h.sites],
    sup_le (inf_le_inf_right _ h.rel_le) (inf_le_inf_left _ (pow_mono' ((Y.diagonalSum_le_inf ..).trans inf_le_right)))⟩

theorem hang (s : Y.IsSlim F v') (t : T.IsSlim F v) (d : Disjoint U T.sites) : (Y.hang T).Valid F (U ∪ T.sites) := h.hang' t.mem (t.fits t) (s.fits t) d

theorem along (s : Y.IsSlim F v) (p : IsPath F v U l) : (Y.along l).Valid F (U ∪ sitesOf l) ∧ (Y.along l).IsSlim F v := by
  induction l generalizing Y U with
  | nil => simpa using ⟨h, s⟩
  | cons T l i => simpa [Set.union_assoc] using i (h.hang s p.1 p.2.1) p.1 p.2.2

theorem hang_rel_inf (o : On (U ∪ T.sites)ᶜ E) :
    (Y.hang T).rel ⊓ E.pow n = Y.rel ⊓ (T.space ⊓ E).pow n ⊔ Y.top ⊓ (T.space ⊓ E).pow n ⊓ (Y.edgeDiagonal T.toTuple id 1).pow n := by
  have := h.on_top; have := h.on_rel; have := T.on_space; have := Y.on_path_relations T.toTuple id 1; have := h.sites
  rw [hang_rel, null, sup_inf_pow (by sites) (by sites), pow_inf', inf_assoc]; congr 1
  conv_lhs => rw [← inf_eq_right.2 (pow_mono' (n := n) ((Y.diagonalSum_le_inf T.toTuple id 1).trans inf_le_right))]
  ac_rfl

theorem flat_hang (p : IsPath F v U (T :: l)) (o : On (U ∪ T.sites)ᶜ E) (f : Y.Flat (T :: l) E ξ) : (Y.hang T).Flat l E ξ := by
  obtain ⟨L, s, d⟩ := f
  refine ⟨L, ?_, d⟩
  rw [Set.insert_subset_iff, Set.image_subset_iff] at s ⊢
  rw [h.hang_rel_inf (Class.inf _ (On.mono (on_spaces l) p.2.2.disjoint.subset_compl_left) o), ← inf_assoc T.space]
  refine ⟨L.sup_mem s.1 (s.2 (by simp)), fun D m => ?_⟩
  simpa [pow_inf', inf_assoc] using s.2 (show D ∈ _ by simp at m ⊢; tauto)

theorem flat_along (s : Y.IsSlim F v) (p : IsPath F v U (l ++ l')) (f : Y.Flat (l ++ l')) : (Y.along l).Flat l' := by
  induction l generalizing Y U with
  | nil => exact f
  | cons T l i => exact i (h.hang s p.1 p.2.1) p.1 p.2.2 (h.flat_hang p (Class.top _) f)

end Valid
end Term

namespace Complex
variable {Y : Complex Ω G P ι n} {A : Complex Ω G P ι n'} {f : ℕ → Ω.Map n' n} {a : ℕ}

@[simp] theorem along_nil : Y.along [] = Y := rfl
@[simp] theorem along_cons : Y.along (T :: l) = (Y.hang T).along l := rfl
@[simp] theorem along_append : Y.along (l ++ l') = (Y.along l).along l' := List.foldl_append ..
@[simp] theorem hang_term : (Y.hang T).term a = (Y.term a).hang T := rfl
@[simp] theorem along_term : (Y.along l).term a = (Y.term a).along l := by induction l generalizing Y <;> simp [*]
@[simp] theorem along_d : (Y.along l).d = Y.d := by induction l generalizing Y <;> simp [*, hang]
theorem hang_top : (Y.hang T).top a = Y.top a ⊓ T.space.pow n := rfl
theorem hang_rel : (Y.hang T).rel a = Y.rel a ⊓ T.space.pow n ⊔ Y.top a ⊓ (Y.edgeDiagonal T.toTuple id 1).pow n := rfl

theorem _root_.SteinbergForms.Cycle.Term.image_hang {Y : Term Ω G P ι n} {A : Term Ω G P ι n'} {f : Ω.Map n' n} (e : A.toStop = Y.toStop) (o : On (U \ Y.sites) f.graph)
    (d : Disjoint U T.sites) (s : f.image A.top ≤ Y.top) (r : f.image A.rel ≤ Y.rel) : f.image (A.hang T).rel ≤ (Y.hang T).rel := by
  simp only [Term.hang_rel, Term.null, Lin.Map.image_sup, e]
  grw [image_pow_le (by sites [T.on_space]), image_pow_le (by sites [Y.on_path_relations T.toTuple id 1]), s, r]

namespace Valid
variable (h : Y.Valid F U)
include h

theorem top (a) : (Y.d a).image (Y.top (a + 1)) ≤ Y.top a :=
  (image_pow_le (by sites [h.on_d a, Y.on_space]) _).trans (inf_le_inf_right _ (h.source a))

theorem mono (s : U ⊆ V) : Y.Valid F V :=
  { h with term a := (h.term a).mono s, on_d a := On.mono (h.on_d a) (Set.sdiff_subset_sdiff_left s) }

theorem hang' (m : ∀ i, T.frame i ∈ F.frames) (f : ∀ i, S.Fits (T.frame i) (T.cell i)) (f' : ∀ i, S.Fits (T.frame i) (Y.cell i)) (d : Disjoint U T.sites) :
    (Y.hang T).Valid F (U ∪ T.sites) :=
  ⟨fun a => (h.term a).hang' m f f' d, h.const, fun a => On.mono (h.on_d a) (Set.sdiff_subset.trans (Set.subset_sdiff.2 ⟨Set.subset_union_left, d⟩)), h.top,
    fun a => Term.image_hang (Y := Y.term a) (A := Y.term (a + 1)) rfl (h.on_d a) d (h.top a) (h.rel a), fun a => le_sup_of_le_left <| by
      change (Y.d a).image ((Y.d (a + 1)).image (Y.top (a + 2) ⊓ T.space.pow n)) ≤ Y.rel a ⊓ T.space.pow n
      grw [image_pow_le (by sites [h.on_d (a + 1), T.on_space]), image_pow_le (by sites [h.on_d a, T.on_space]), h.square]⟩

theorem hang (s : Y.IsSlim F v') (t : T.IsSlim F v) (d : Disjoint U T.sites) : (Y.hang T).Valid F (U ∪ T.sites) := h.hang' t.mem (t.fits t) (s.fits t) d

theorem along (s : Y.IsSlim F v) (p : IsPath F v U l) : (Y.along l).Valid F (U ∪ sitesOf l) ∧ (Y.along l).IsSlim F v := by
  induction l generalizing Y U with
  | nil => simpa using ⟨h, s⟩
  | cons T l i => simpa [Set.union_assoc] using i (h.hang s p.1 p.2.1) p.1 p.2.2

end Valid
namespace IsMap
variable (h : Y.IsMap A f F U)
include h

theorem top (a) : (f a).image (A.top a) ≤ Y.top a := by
  rw [Complex.top, h.stop]; exact (image_pow_le (by sites [h.on_f a, Y.on_space]) _).trans (inf_le_inf_right _ (h.source a))

theorem mono (s : U ⊆ V) : Y.IsMap A f F V := { h with on_f a := On.mono (h.on_f a) (Set.sdiff_subset_sdiff_left s) }

theorem hang (y : Y.Valid F U) (z : A.Valid F U) (d : Disjoint U T.sites) : (Y.hang T).IsMap (A.hang T) f F (U ∪ T.sites) :=
  ⟨rfl, h.const, fun a => On.mono (h.on_f a) (Set.sdiff_subset.trans (Set.subset_sdiff.2 ⟨Set.subset_union_left, d⟩)), h.top,
    fun a => Term.image_hang (Y := Y.term a) (A := A.term a) h.stop (h.on_f a) d (h.top a) (h.rel a), fun a x m =>
    have k {n n'} [Finite n] [Finite n'] {f : Ω.Map n n'} {V} (o : On (U \ V) f.graph) {x} :=
      apply_mem_pow (x := x) (On.indep o T.on_space (d.mono_left Set.sdiff_subset))
    le_sup_left (a := Y.rel a ⊓ T.space.pow n) (mem_inf.2 ⟨h.comm a x m.1, sub_mem (k (y.on_d a) (k (h.on_f _) m.2)) (k (h.on_f a) (k (z.on_d a) m.2))⟩)⟩

theorem along (y : Y.Valid F U) (z : A.Valid F U) (s : Y.IsSlim F v) (p : IsPath F v U l) : (Y.along l).IsMap (A.along l) f F (U ∪ sitesOf l) := by
  induction l generalizing Y A U with
  | nil => simpa using h
  | cons T l i => simpa [Set.union_assoc] using i (h.hang y z p.2.1) (y.hang s p.1 p.2.1) (z.hang (h.stop ▸ s) p.1 p.2.1) p.1 p.2.2

end IsMap
end Complex
end SteinbergForms.Cycle
