import Gln.GaussianModel.MaassForms.Curve.IsomorphicFrames

noncomputable section

namespace SteinbergRankThree.Coordinates.Cube
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Copying Filter Topology Function

variable {K L : Lin} [Tensor K] [Tensor L] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] (T : Fin 3 → Frame K G P)
  {T' : Fin 3 → Frame K G P} {A A' : (Fin 3 → P) → ℝ} {B : Fin 3 → Divisor G P} {R : Set Site}

def cell (B : Fin 3 → Divisor G P) : K.Sub Unit := (T 0).K (B 0) ⊓ (T 1).K (B 1) ⊓ (T 2).K (B 2)

def box (B : Fin 3 → Divisor G P) : K.Sub Unit := cell T ![B 0, 0, 0] ⊔ cell T ![0, B 1, 0] ⊔ cell T ![0, 0, B 2]

def Fits (A : (Fin 3 → P) → ℝ) (B : Fin 3 → Divisor G P) : Prop := ∀ u, (∀ j, 0 < B j (u j)) → ∑ j, B j (u j) ≤ A u

def support : Set Site := (T 0).sites ∪ (T 1).sites ∪ (T 2).sites

def Apart : Prop := Disjoint (T 0).sites (T 1).sites ∧ Disjoint (T 0).sites (T 2).sites ∧ Disjoint (T 1).sites (T 2).sites

theorem countable_support : (support T).Countable := ((T 0).countable.union (T 1).countable).union (T 2).countable

theorem exists_apart {p : Frame K G P → Prop} (h : ∀ R : Set Site, R.Countable → ∃ U, p U ∧ Disjoint U.sites R) (c : R.Countable) :
    ∃ T, (∀ j, p (T j)) ∧ Apart T ∧ Disjoint (support T) R := by
  obtain ⟨U, u, d⟩ := h R c
  obtain ⟨V, v, e⟩ := h _ (c.union U.countable)
  obtain ⟨W, w, f⟩ := h _ ((c.union U.countable).union V.countable)
  simp only [Set.disjoint_union_right] at e f
  exact ⟨![U, V, W], by simp [Fin.forall_fin_succ, *], ⟨e.2.symm, f.1.2.symm, f.2.symm⟩, (d.union_left e.1).union_left f.1.1⟩

theorem on_cell (B) : On (support T) (cell T B) := by unfold cell support; sites [(T 0).on_K (B 0), (T 1).on_K (B 1), (T 2).on_K (B 2)]

theorem cell_le (B) : cell T B ≤ cell T 0 := inf_le_inf (inf_le_inf ((T 0).K_le _) ((T 1).K_le _)) ((T 2).K_le _)

theorem box_le (B) : box T B ≤ cell T 0 := by simp [box, cell_le]

theorem rk_cell (d : Apart T) (B) : rk (cell T B) = ∏ j, rk ((T j).K (B j)) := by
  obtain ⟨_, _, _⟩ := d
  have := (T 0).on_K (B 0); have := (T 1).on_K (B 1); have := (T 2).on_K (B 2)
  rw [cell, Indep.rk_inf (by sites), Indep.rk_inf (by sites), Fin.prod_univ_three]

theorem rk_cell_zero (d : Apart T) {w} (p : 0 < w) (h : ∀ j, (T j).width = w) : rk (cell T 0) = (∏ j, (T j).unit) * w ^ 3 := by
  simp [rk_cell T d, Frame.rk_K, h, p.le, Finset.prod_mul_distrib]

variable [Complete K] [Complete L]

def ker (A : (Fin 3 → P) → ℝ) : K.Sub Unit := ⨅ B : {B // Fits (G := G) A B}, box T B

theorem ker_le_box (h : Fits A B) : ker T A ≤ box T B := iInf_le (fun B : {B // Fits (G := G) A B} => box T B) ⟨B, h⟩

theorem ker_le (A) : ker T A ≤ cell T 0 := (ker_le_box T (B := 0) fun _ h => by simpa using h 0).trans (box_le T _)

theorem ker_anti : Antitone (ker T) := fun _ _ l => le_iInf fun B => ker_le_box T fun u h => (B.2 u h).trans (l u)

theorem on_ker (A) : On (support T) (ker T A) := on_iInf fun _ => (On _).sup ((On _).sup (on_cell ..) (on_cell ..)) (on_cell ..)

@[simp] theorem ker_zero : ker T 0 = cell T 0 := (ker_le T _).antisymm <| le_iInf fun ⟨B, h⟩ => by
  obtain ⟨j, e⟩ : ∃ j, B j = 0 := by
    by_contra! n
    choose u p using fun j => (DFunLike.ne_iff.1 (n j)).imp fun _ => Divisor.apply_pos.2
    exact (h u p).not_gt (Finset.sum_pos (fun j _ => p j) (by simp))
  fin_cases j <;> simp at e <;> simp only [box, e]
  exacts [le_sup_of_le_left le_sup_left, le_sup_of_le_left le_sup_right, le_sup_right]

theorem map_ker (j : SitedFieldEmbedding L K) {U : Fin 3 → Frame L G P} {f : Divisor G P → Divisor G P} (s : Surjective f) (z : f 0 = 0)
    (h : ∀ i B, (T i).K (f B) = j ((U i).K B)) (e : ∀ B, Fits A' (f ∘ B) ↔ Fits A B) : j (ker U A) = ker T A' := by
  have b (B) : j (box U B) = box T (f ∘ B) := by simp [box, cell, ← h, z]
  refine (j.toEmb.map_iInf _).trans (eq_of_forall_le_iff fun X => ?_)
  simp only [ker, le_iInf_iff, Subtype.forall]
  rw [s.comp_left.forall (p := fun B => Fits A' B → _)]
  simp only [e, ← b]

variable [IsRich K] {T} (h : ∀ j, (T j).IsCopy (T' j)) (a : Apart T) (a' : Apart T') (c : R.Countable) (d : Disjoint (support T) R)
  (d' : Disjoint (support T') (support T ∪ R))
include h a a' c d d'

theorem rk_poly {I : Type} {f : (I → K.Sub Unit) → K.Sub Unit} (p : LatPoly f) (E : I → Fin 3 → Divisor G P) {Z : I → K.Sub Unit}
    (o : ∀ i, On R (Z i)) : rk (f fun i => cell T' (E i) ⊓ Z i) / ∏ j, (T' j).unit = rk (f fun i => cell T (E i) ⊓ Z i) / ∏ j, (T j).unit := by
  simp only [support, Set.disjoint_union_left, Set.disjoint_union_right, Apart] at d d' a a'
  have key (j k l) (U V : Frame K G P) := (h j).rk_poly p (E · j) (Z := fun i => U.K (E i k) ⊓ V.K (E i l) ⊓ Z i)
    ((U.countable.union V.countable).union c) fun i => by sites [U.on_K (E i k), V.on_K (E i l), o i]
  have x := key 0 1 2 (T 1) (T 2) (by simp [*]) (by simp [*])
  have y := key 1 0 2 (T' 0) (T 2) (by simp [*, d'.1.1.2.1.1.symm]) (by simp [*, a'.1.symm])
  have z := key 2 0 1 (T' 0) (T' 1) (by simp [*, d'.1.2.1.1.symm, d'.1.2.1.2.symm]) (by simp [*, a'.2.1.symm, a'.2.2.symm])
  rw [div_eq_iff (Frame.unit_pos _).ne'] at x y z
  simp only [cell, inf_assoc, Fin.prod_univ_three] at x y z ⊢
  simp only [inf_left_comm ((T' 2).K _), inf_left_comm ((T 2).K _)] at z
  simp only [inf_left_comm _ ((T' 0).K _)] at y
  have := (T' 0).unit_pos; have := (T' 1).unit_pos; have := (T' 2).unit_pos
  rw [z, y, x]; field_simp

theorem rk_sol {J : Type*} (A : J → (Fin 3 → P) → ℝ) {Y : J → K.Sub Unit} (o : ∀ i, On R (Y i)) :
    rk (cell T' 0 ⊓ ⨅ i, ker T' (A i) ⊔ Y i) / ∏ j, (T' j).unit = rk (cell T 0 ⊓ ⨅ i, ker T (A i) ⊔ Y i) / ∏ j, (T j).unit := by
  let I := (Fin 3 → Divisor G P) × {Z : K.Sub Unit // On R Z}
  let x (T : Fin 3 → Frame K G P) (i : I) := cell T i.1 ⊓ i.2.1
  let S := closure ((fun f => (f (x T'), f (x T))) '' {f : (I → K.Sub Unit) → K.Sub Unit | LatPoly f})
  have var (B) {Z} (o : On R Z) : (cell T' B ⊓ Z, cell T B ⊓ Z) ∈ S := subset_closure ⟨_, .var (B, ⟨Z, o⟩), rfl⟩
  have cl (B) : (cell T' B, cell T B) ∈ S := by simpa using var B (Class.top _)
  have sup {p q} (a : p ∈ S) (b : q ∈ S) : (p.1 ⊔ q.1, p.2 ⊔ q.2) ∈ S := map_mem_closure₂ (f := fun p q : K.Sub Unit × K.Sub Unit => (p.1 ⊔ q.1, p.2 ⊔ q.2))
    (by unfold uncurry; fun_prop) a b (by rintro _ ⟨f, a, rfl⟩ _ ⟨g, b, rfl⟩; exact ⟨_, a.sup b, rfl⟩)
  have inf {p q} (a : p ∈ S) (b : q ∈ S) : (p.1 ⊓ q.1, p.2 ⊓ q.2) ∈ S := map_mem_closure₂ (f := fun p q : K.Sub Unit × K.Sub Unit => (p.1 ⊓ q.1, p.2 ⊓ q.2))
    (by unfold uncurry; fun_prop) a b (by rintro _ ⟨f, a, rfl⟩ _ ⟨g, b, rfl⟩; exact ⟨_, a.inf b, rfl⟩)
  have all {s} (m : s ⊆ S) : (cell T' 0 ⊓ ⨅ p : s, p.1.1, cell T 0 ⊓ ⨅ p : s, p.1.2) ∈ S := by
    refine isClosed_closure.mem_of_tendsto ((tendsto_const_nhds.inf_nhds (tendsto_finsetInf _)).prodMk_nhds
      (tendsto_const_nhds.inf_nhds (tendsto_finsetInf _))) (.of_forall fun t => ?_)
    induction t using Finset.cons_induction with
    | empty => exact var 0 (Class.top _)
    | cons p t n i => simp only [Finset.inf_cons, inf_left_comm (cell _ 0)]; exact inf (m p.2) i
  have k (A) : (ker T' A, ker T A) ∈ S := by
    have := all (s := .range fun B : {B // Fits (G := G) A B} => (box T' B, box T B)) (Set.range_subset_iff.2 fun ⟨B, _⟩ =>
      (sup (sup (cl ![B 0, 0, 0]) (cl ![0, B 1, 0])) (cl ![0, 0, B 2]) :))
    rw [iInf_range' Prod.fst, iInf_range' Prod.snd] at this
    rwa [← inf_eq_right.2 (ker_le T A), ← inf_eq_right.2 (ker_le T' A)]
  have m := all (Set.range_subset_iff.2 fun i => sup (k (A i)) (var 0 (o i)))
  have e (T : Fin 3 → Frame K G P) : cell T 0 ⊓ ⨅ i, ker T (A i) ⊔ Y i = cell T 0 ⊓ ⨅ i, ker T (A i) ⊔ cell T 0 ⊓ Y i :=
    eq_of_forall_le_iff fun X => by simp +contextual [inf_comm _ (Y _), ← sup_inf_assoc_of_le _ (ker_le T _)]
  rw [iInf_range' Prod.fst, iInf_range' Prod.snd] at m
  rw [e, e]
  refine closure_minimal (t := {p | rk p.1 / ∏ j, (T' j).unit = rk p.2 / ∏ j, (T j).unit}) ?_ (isClosed_eq (by fun_prop) (by fun_prop)) m
  rintro _ ⟨f, p, rfl⟩
  exact rk_poly h a a' c d d' p (·.1) (·.2.2)

end SteinbergRankThree.Coordinates.Cube
