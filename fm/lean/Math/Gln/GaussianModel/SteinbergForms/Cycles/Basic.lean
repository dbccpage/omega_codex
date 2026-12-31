import Gln.GaussianModel.SteinbergForms.Cycles.Defs
import Gln.GaussianModel.SteinbergForms.Variety.Frames
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations
import Mathlib.Algebra.MvPolynomial.Funext

noncomputable section
namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset
variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {G : DimGroup} {P P' ι ι' κ κ' : Type} [MulAction G P] [MulAction G P']
  [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] {S : Variety Ω G P} {F F₁ : S.Ground} {U : Set Site} {v v' : ℝ}
set_option linter.unusedSectionVars false

namespace Tuple
variable (T : Tuple Ω G P ι)

theorem space_le (i) : T.space ≤ (T.frame i).space := inf_le (mem_univ i)
theorem le_space {X} : X ≤ T.space ↔ ∀ i, X ≤ (T.frame i).space := by simp [space]
theorem subset_sites (i) : (T.frame i).sites ⊆ T.sites := Set.subset_iUnion (fun i => (T.frame i).sites) i
theorem sites_subset : T.sites ⊆ U ↔ ∀ i, (T.frame i).sites ⊆ U := Set.iUnion_subset_iff
theorem countable : T.sites.Countable := Set.countable_iUnion fun i => (T.frame i).countable
theorem on_space : On T.sites T.space := Class.finsetInf _ fun i _ => On.mono (T.frame i).on_space (T.subset_sites i)
theorem unit_pos : 0 < T.unit := prod_pos fun i _ => (T.frame i).unit_pos
theorem const_space (m : ∀ i, T.frame i ∈ F.frames) : F.const T.space := Class.finsetInf _ fun i _ => F.const_space (m i)

theorem rk_finsetInf {X : ι → Ω.Sub Unit} (o : ∀ i, On (T.frame i).sites (X i)) (s : Finset ι) : rk (s.inf X) = ∏ i ∈ s, rk (X i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s n h =>
    rw [inf_cons, prod_cons, ← h]
    exact (On.indep_compl (o a) (Class.finsetInf _ fun i m => On.mono (o i) (T.disjoint (ne_of_mem_of_not_mem m n)).subset_compl_right)).rk_inf

theorem rk_space : rk T.space = T.unit * ∏ i, G.vol (T.frame i).width := by
  simp [space, T.rk_finsetInf fun i => (T.frame i).on_space, Frame.rk_space, unit, prod_mul_distrib]

theorem exists_rest (i) : ∃ X, On (T.sites \ (T.frame i).sites) X ∧ T.space = X ⊓ (T.frame i).space ∧
    ∀ C : Class Ω, (∀ j, C (T.frame j).space) → C X := by
  classical
  refine ⟨(univ.erase i).inf fun j => (T.frame j).space, Class.finsetInf _ fun j m => On.mono (T.frame j).on_space
    (Set.subset_sdiff.2 ⟨T.subset_sites j, T.disjoint (ne_of_mem_erase m)⟩), ?_, fun C h => C.finsetInf fun j _ => h j⟩
  rw [inf_comm, ← inf_insert (f := fun j => (T.frame j).space), insert_erase (mem_univ i)]; rfl

@[simp] theorem move_space (g) : (T.move g).space = perm g T.space := by simp [space]
@[simp] theorem move_sites (g) : (T.move g).sites = g '' T.sites := by simp [sites, Set.image_iUnion]
@[simp] theorem move_unit (g) : (T.move g).unit = T.unit := rfl
@[simp] theorem move_move (g h) : (T.move g).move h = T.move (h * g) := by ext1; ext1; simp
@[simp] theorem move_one : T.move 1 = T := by ext1; ext1; simp

@[simps] def comap (e : ι' ≃ ι) : Tuple Ω G P ι' := ⟨fun i => T.frame (e i), fun _ _ n => T.disjoint (e.injective.ne n)⟩
@[simp] theorem comap_space (e : ι' ≃ ι) : (T.comap e).space = T.space := eq_of_forall_le_iff fun X => by
  simpa [le_space] using e.forall_congr_right (q := fun i => X ≤ (T.frame i).space)
@[simp] theorem comap_sites (e : ι' ≃ ι) : (T.comap e).sites = T.sites := e.surjective.iUnion_comp fun i => (T.frame i).sites
@[simp] theorem comap_unit (e : ι' ≃ ι) : (T.comap e).unit = T.unit := e.prod_comp fun i => (T.frame i).unit

@[simps] def shift (g : ι → G) : Tuple Ω G P ι := ⟨fun i => (T.frame i).translate (g i), T.disjoint⟩
@[simp] theorem shift_space (g) : (T.shift g).space = T.space := rfl
@[simp] theorem shift_sites (g) : (T.shift g).sites = T.sites := rfl
@[simp] theorem shift_unit (g) : (T.shift g).unit = T.unit := rfl

variable (T' : Tuple Ω G P ι') (d : Disjoint T.sites T'.sites)

@[simps] def sum : Tuple Ω G P (ι ⊕ ι') where
  frame := Sum.elim T.frame T'.frame
  disjoint := by
    rintro (i | i) (j | j) n
    exacts [T.disjoint (by simpa using n), d.mono (T.subset_sites i) (T'.subset_sites j), d.symm.mono (T'.subset_sites i) (T.subset_sites j),
      T'.disjoint (by simpa using n)]

@[simp] theorem sum_space : (T.sum T' d).space = T.space ⊓ T'.space := eq_of_forall_le_iff fun X => by simp [le_space]
@[simp] theorem sum_sites : (T.sum T' d).sites = T.sites ∪ T'.sites := by simp [sites, Set.iUnion_sum]
@[simp] theorem sum_unit : (T.sum T' d).unit = T.unit * T'.unit := by simp [unit]

variable {T}

theorem Within.mono (h : T.Within F v) (l : F.frames ⊆ F₁.frames) (k : v ≤ v') : T.Within F₁ v' :=
  ⟨fun i => l (h.mem i), fun i a => ⟨(inv_anti₀ (((T.frame i).width_pos a).trans_le (h.width i a).2) k).trans (h.width i a).1, (h.width i a).2.trans k⟩⟩

theorem Within.move (h : T.Within F v) (g) : (T.move g).Within F v := ⟨fun i => F.move_mem (h.mem i) g, h.width⟩
theorem Within.comap (h : T.Within F v) (e : ι' ≃ ι) : (T.comap e).Within F v := ⟨fun _ => h.mem _, fun _ => h.width _⟩
variable {T'} in
theorem Within.sum (h : T.Within F v) (k : T'.Within F v) : (T.sum T' d).Within F v :=
  ⟨Sum.forall.2 ⟨h.mem, k.mem⟩, Sum.forall.2 ⟨h.width, k.width⟩⟩

end Tuple

variable (F) in
theorem Variety.Ground.exists_tuple (c : U.Countable) {w : ι → Width} (p : ∀ i, (w i).Pos) :
    ∃ T : Tuple Ω G P ι, (∀ i, T.frame i ∈ F.frames) ∧ (∀ i, (T.frame i).width = w i) ∧ Disjoint U T.sites :=
  have ⟨T, h, d⟩ := F.exists_frames_off c p
  ⟨⟨T, d⟩, fun i => (h i).1, fun i => (h i).2.1, Set.disjoint_iUnion_right.2 fun i => (h i).2.2.symm⟩

variable (S) in
theorem Variety.exists_tuple (c : U.Countable) {w : ι → Width} (p : ∀ i, (w i).Pos) :
    ∃ T : Tuple Ω G P ι, (∀ i, T.frame i ∈ S.frames) ∧ (∀ i, (T.frame i).width = w i) ∧ Disjoint U T.sites :=
  have ⟨T, h, d⟩ := S.exists_frames_off c p
  ⟨⟨T, d⟩, fun i => (h i).1, fun i => (h i).2.1, Set.disjoint_iUnion_right.2 fun i => (h i).2.2.symm⟩

theorem poly_ext {σ : Type} {p q : MvPolynomial σ ℝ} (w : ℝ) (h : ∀ x : σ → ℝ, (∀ s, 0 < x s ∧ w ≤ x s) → p.eval x = q.eval x) : p = q :=
  MvPolynomial.funext_set (fun _ => Set.Ioi (max 0 w)) (fun _ => Set.Ioi_infinite _) fun x m =>
    h x fun s => (max_lt_iff.1 (m s trivial)).imp_right le_of_lt

namespace Sheaf
variable (Y : Sheaf Ω G P ι) (M : Tuple Ω G P κ) (π : ι → κ) (g : ι → G)

theorem null_le : Y.null M π g ≤ Y.space ⊓ M.space := sup_le inf_le_left (Finset.sup_le fun _ _ => inf_le_left)
theorem rel_le_null : Y.space ⊓ M.space ⊓ Y.rel ≤ Y.null M π g := le_sup_left
theorem D_le_null (i) : Y.space ⊓ M.space ⊓ ((M.frame (π i)).translate (g i)⁻¹).D (Y.frame i) (Y.cell i) ≤ Y.null M π g :=
  le_sup_of_le_right (le_sup (f := fun i => Y.space ⊓ M.space ⊓ ((M.frame (π i)).translate (g i)⁻¹).D (Y.frame i) (Y.cell i)) (mem_univ i))

theorem null_id (M : Tuple Ω G P ι) :
    Y.null M id 1 = Y.space ⊓ M.space ⊓ Y.rel ⊔ univ.sup fun i => Y.space ⊓ M.space ⊓ (M.frame i).D (Y.frame i) (Y.cell i) := by simp [null]

theorem number_nonneg : 0 ≤ Y.number M π g := div_nonneg (exc_nonneg ..) (mul_pos Y.unit_pos M.unit_pos).le

variable {Y}

theorem LiesOn.sites (h : Y.LiesOn U) : Y.sites ⊆ U := Y.sites_subset.2 h.frame
theorem LiesOn.space (h : Y.LiesOn U) : On U Y.space := On.mono Y.on_space h.sites
theorem LiesOn.inter {V} (h : Y.LiesOn U) (k : Y.LiesOn V) : Y.LiesOn (U ∩ V) := ⟨fun i => Set.subset_inter (h.frame i) (k.frame i), On.inter h.rel k.rel⟩

variable {M} in
theorem LiesOn.disjoint (h : Y.LiesOn M.sitesᶜ) (k i) : Disjoint (M.frame k).sites (Y.frame i).sites :=
  disjoint_compl_right.mono (M.subset_sites k) (h.frame i)

theorem LiesOn.null (h : Y.LiesOn U) : On (U ∪ M.sites) (Y.null M π g) :=
  have a : On (U ∪ M.sites) (Y.space ⊓ M.space) := Class.inf _ (On.inl h.space) (On.inr M.on_space)
  Class.sup _ (Class.inf _ a (On.inl h.rel)) (Class.finsetSup _ fun i _ => Class.inf _ a (On.mono (Frame.on_D ..)
    (Set.union_subset ((M.subset_sites _).trans Set.subset_union_right) ((h.frame i).trans Set.subset_union_left))))

theorem LiesOn.move_eq (h : Y.LiesOn U) {s : Equiv.Perm Site} (e : ∀ a ∈ U, s a = a) : Y.move s = Y :=
  Sheaf.ext (funext fun i => Frame.move_eq_self _ fun a m => e a (h.frame i m)) rfl (On.fixed h.rel e)

variable (Y)

@[simp] theorem move_toTuple (s) : (Y.move s).toTuple = Y.toTuple.move s := rfl
@[simp] theorem reindex_toTuple (e : ι' ≃ ι) : (Y.reindex e).toTuple = Y.comap e := rfl

theorem null_move (s) : (Y.move s).null (M.move s) π g = perm s (Y.null M π g) := by
  simp [null, ← Frame.move_translate, Frame.D_move]

theorem number_move (s) : (Y.move s).number (M.move s) π g = Y.number M π g := by
  simp [number, null_move, ← Hom.map_inf]

theorem null_reindex (e : ι' ≃ ι) (f : κ' ≃ κ) : (Y.reindex e).null (M.comap f) (f.symm ∘ π ∘ e) (g ∘ e) = Y.null M π g := by
  simp only [null, reindex_toTuple, Tuple.comap_space, reindex_rel]; congr 1
  rw [← map_univ_equiv e, sup_map]; simp [Function.comp_def]

variable {Y π g} {w : ℝ} {p q : MvPolynomial (κ × Fin 2) ℝ}

theorem HasPoly.mono (h : Y.HasPoly S π g w p) {w'} (l : w ≤ w') : Y.HasPoly S π g w' p := fun M m k => h M m fun a b => l.trans (k a b)

theorem HasPoly.unique {w'} (h : Y.HasPoly S π g w p) (k : Y.HasPoly S π g w' q) : p = q := poly_ext (max w w') fun x l => by
  obtain ⟨U, c, o⟩ := Y.exists_liesOn
  obtain ⟨M, m, e, d⟩ := S.exists_tuple c (w := fun k a => x (k, a)) fun _ _ => (l _).1
  have o := o.mono d.subset_compl_right
  simpa [e] using (h M m (by simpa [e] using fun a b => le_of_max_le_left (l (a, b)).2) o).symm.trans
    (k M m (by simpa [e] using fun a b => le_of_max_le_right (l (a, b)).2) o)

theorem HasPoly.poly_eq (h : Y.HasPoly S π g w p) : Y.poly S π g = p := by
  have e : ∃ p w, Y.HasPoly S π g w p := ⟨p, w, h⟩
  rw [poly, dite_eq_left e]; exact e.choose_spec.choose_spec.unique h

theorem poly_congr {Y' : Sheaf Ω G P ι'} {π' : ι' → κ} {g'} (h : ∀ p w, Y'.HasPoly S π' g' w p ↔ Y.HasPoly S π g w p) :
    Y'.poly S π' g' = Y.poly S π g := by
  by_cases k : ∃ p w, Y.HasPoly S π g w p
  · obtain ⟨p, w, k⟩ := k
    rw [k.poly_eq, ((h p w).2 k).poly_eq]
  · rw [poly, poly, dite_eq_right k, dite_eq_right (by simpa only [h] using k)]

theorem HasPoly.of_move {s} (h : (Y.move s).HasPoly S π g w p) : Y.HasPoly S π g w p := fun M m l o => by
  rw [← Y.number_move M π g s]
  exact h (M.move s) (fun k => S.move_mem (m k) s) l (by simpa [Set.image_compl_eq s.bijective] using o.move s)

theorem poly_move (Y : Sheaf Ω G P ι) (s) (π : ι → κ) (g) : (Y.move s).poly S π g = Y.poly S π g :=
  poly_congr fun _ _ => ⟨.of_move, fun h => .of_move (s := s⁻¹) (by convert h; exact Sheaf.ext (by ext1; simp) rfl (by simp [← perm_mul, perm_one]))⟩

theorem euler_move (Y : Sheaf Ω G P ι) (s) (π : ι → κ) (g) : (Y.move s).euler S π g = Y.euler S π g := by rw [euler, poly_move, euler]

theorem HasPoly.mul_right (h : Y.HasPoly S π g w p) (k : κ → G) : Y.HasPoly S π (g * k ∘ π) w p := fun M m l o => by
  simpa [number, null] using h (M.shift k⁻¹) (fun _ => S.translate_mem (m _) _) l o

theorem poly_mul_right (Y : Sheaf Ω G P ι) (π : ι → κ) (g) (h : κ → G) : Y.poly S π (g * h ∘ π) = Y.poly S π g :=
  poly_congr fun _ _ => ⟨fun k => by convert k.mul_right h⁻¹; ext; simp, fun k => k.mul_right h⟩

theorem euler_mul_right (Y : Sheaf Ω G P ι) (π : ι → κ) (g) (h : κ → G) : Y.euler S π (g * h ∘ π) = Y.euler S π g := by
  rw [euler, poly_mul_right, euler]

theorem HasPoly.reindex (h : Y.HasPoly S π g w p) (e : ι' ≃ ι) (f : κ ≃ κ') : (Y.reindex e).HasPoly S (f ∘ π ∘ e) (g ∘ e) w (p.rename (Prod.map f id)) := fun M m l o => by
  have k := h (M.comap f) (fun _ => m _) (fun _ => l _) ⟨fun i => by simpa using o.frame (e.symm i), by simpa using o.rel⟩
  have c : (M.comap f).comap f.symm = M := by ext1; ext1; simp
  rw [number, ← Y.null_reindex _ π g e f.symm, c] at k
  simpa [number, MvPolynomial.eval_rename, Function.comp_def] using k

theorem euler_reindex (Y : Sheaf Ω G P ι) (e : ι' ≃ ι) (f : κ ≃ κ') (π : ι → κ) (g) : (Y.reindex e).euler S (f ∘ π ∘ e) (g ∘ e) = Y.euler S π g := by
  by_cases h : ∃ p w, Y.HasPoly S π g w p
  · obtain ⟨p, w, h⟩ := h
    simp [euler, h.poly_eq, (h.reindex e f).poly_eq]
  · rw [euler, euler, poly, poly, dite_eq_right h, dite_eq_right]; simp
    refine fun ⟨p, w, k⟩ => h ⟨_, w, by convert k.reindex e.symm f.symm <;> first | (ext1 <;> simp; done) | (ext1 <;> try ext1) <;> simp⟩

end Sheaf
end SteinbergForms
