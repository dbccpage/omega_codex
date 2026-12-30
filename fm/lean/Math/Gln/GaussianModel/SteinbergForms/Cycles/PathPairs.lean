import Gln.GaussianModel.SteinbergForms.Cycles.Koszul

noncomputable section
namespace SteinbergForms.Cycle
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P ι ι' κ n : Type} [MulAction G P] [Fintype ι] [Fintype ι'] [Fintype κ] [Finite n]
  {S : Variety Ω G P} {F : S.Ground} {U V : Set Site} {T : Stop Ω G P ι} {l : List (Stop Ω G P ι)} {l' : List (Stop Ω G P ι')} {v : ℝ} {k k' : ℕ}
  {M : Tuple Ω G P κ} {π : ι → κ} {g : ι → G} {π' : ι' → κ} {g' : ι' → G} {Y : Term Ω G P ι Unit} {Y' : Term Ω G P ι' Unit} {Z x ξ E : Ω.Sub Unit}
  {xs ys : List (Ω.Sub Unit)}
set_option linter.unusedSectionVars false

theorem meets_append (X : Ω.Sub n) : meets X (xs ++ ys) = meets X xs ⊔ meets X ys := by induction xs <;> simp [*, sup_assoc]
theorem meets_le (X : Ω.Sub n) : meets X xs ≤ X := by induction xs <;> simp [*]
theorem meets_eq : meets Z xs = (xs.map (Z ⊓ ·)).foldr (· ⊔ ·) ⊥ := by induction xs <;> simp [*]

theorem meets_inf (z : Indep Z E) (h : ∀ x ∈ xs, Indep x E) : Indep (meets Z xs) E ∧ meets Z xs ⊓ E = meets (Z ⊓ E) xs := by
  induction xs with
  | nil => simp
  | cons x xs i =>
    rw [List.forall_mem_cons] at h; simp only [meets, pow_unit]
    exact ⟨(z.inf_left h.1).sup_left (i h.2).1, by rw [(z.inf_left h.1).sup_inf (i h.2).1, (i h.2).2, inf_right_comm]⟩

theorem Distributes.insert_bot {s : Set (Ω.Sub n)} (h : Distributes s) : Distributes (insert ⊥ s) := by
  obtain ⟨L, m, d⟩ := h
  refine ⟨⟨insert ⊥ L, ?_, ?_⟩, Set.insert_subset_insert m, ?_⟩
  · rintro a (rfl | p) b (rfl | q) <;> simp_all [L.sup_mem]
  · rintro a (rfl | p) b (rfl | q) <;> simp_all [L.inf_mem]
  · rintro a (rfl | p) b (rfl | q) c (rfl | r) <;> first | exact d a p b q c r | simp

theorem Distributes.quotRank_meets_cons (h : Distributes {y | y ∈ (x :: xs).map (Z ⊓ ·)}) :
    exc Z (meets Z (x :: xs)) = exc Z (meets Z xs) - exc (Z ⊓ x) (meets (Z ⊓ x) xs) := by
  obtain ⟨L, m, d⟩ := h
  simp only [Set.subset_def, Set.mem_ofPred_eq, List.forall_mem_map, List.forall_mem_cons] at m
  obtain ⟨a, m⟩ := m
  have e : (meets Z xs = ⊥ ∨ meets Z xs ∈ L) ∧ meets (Z ⊓ x) xs = Z ⊓ x ⊓ meets Z xs := by
    induction xs with
    | nil => simp
    | cons y ys i =>
      rw [List.forall_mem_cons] at m
      have c : Z ⊓ x ⊓ y = Z ⊓ x ⊓ (Z ⊓ y) := by rw [inf_assoc, inf_inf_distrib_left]
      obtain ⟨b | b, e⟩ := i m.2 <;> simp only [meets, pow_unit, e, c]
      exacts [by simpa only [b, sup_bot_eq, inf_bot_eq, and_true] using .inr m.1, ⟨.inr (L.sup_mem m.1 b), (d _ a _ m.1 _ b).symm⟩]
  rw [excess_of_ge₂ (meets_le _), excess_of_ge₂ (meets_le _), excess_of_ge₂ (meets_le _), e.2, meets, pow_unit]
  linarith [rk_sup_add_inf (Z ⊓ x) (meets Z xs)]

namespace Term

def part (Y : Term Ω G P ι n) (l : List (Stop Ω G P ι)) (k b : ℕ) : Term Ω G P ι n := if b < k then Y.piece l b else Y.syzygy l b

theorem part_toStop {Y : Term Ω G P ι n} {b} : (Y.part l k b).toStop = (Y.along l).toStop := by unfold part; split; exacts [piece_toStop, syzygy_toStop]

def pairing (Y : Term Ω G P ι Unit) (Y' : Term Ω G P ι' Unit) (M : Tuple Ω G P κ) (π : ι → κ) (g : ι → G) (π' : ι' → κ) (g' : ι' → G) : ℝ :=
  exc (Y.top ⊓ M.space ⊓ Y'.top) (Y.null M π g ⊓ Y'.top ⊔ Y'.null M π' g' ⊓ Y.top) / M.unit

variable (Y l M π g) in
def marks : List (Ω.Sub Unit) := Y.rel :: (edges Y.toStop l ++ [(l.getLastD Y.toStop).edgeDiagonal M π g])

variable (Y l Y' l' M) in
def whole : Ω.Sub Unit := (Y.along l).top ⊓ M.space ⊓ (Y'.along l').top

def Flat₂ (Y : Term Ω G P ι Unit) (l : List (Stop Ω G P ι)) (Y' : Term Ω G P ι' Unit) (l' : List (Stop Ω G P ι')) (M : Tuple Ω G P κ) (π : ι → κ) (g : ι → G)
    (π' : ι' → κ) (g' : ι' → G) : Prop := Distributes {y | y ∈ (Y.marks l M π g ++ Y'.marks l' M π' g').map (whole l l' M Y Y' ⊓ ·)}

def IsChain (Y : Term Ω G P ι n) (F : S.Ground) (l : List (Stop Ω G P ι)) (U : Set Site) : Prop :=
  ∃ V v, Y.Valid F V ∧ (l ≠ [] → Y.IsSlim F v) ∧ IsPath F v V l ∧ V ∪ sitesOf l ⊆ U

theorem IsChain.free (h : Y.IsChain F l U) : Y.free.IsChain F l U := have ⟨V, v, y, h⟩ := h; ⟨V, v, y.free, h⟩
theorem IsChain.next (h : Y.IsChain F (T :: l) U) : (Y.next T).IsChain F l U :=
  have ⟨_, v, y, s, p, h⟩ := h; ⟨_, v, y.next (s (by simp)) p.1 p.2.1, fun _ => p.1, p.2.2, by rwa [Set.union_assoc]⟩

theorem IsChain.valid {Y : Term Ω G P ι n} (h : Y.IsChain F l U) : (Y.along l).Valid F U := by
  obtain ⟨V, v, y, s, p, h⟩ := h
  obtain rfl | n := eq_or_ne l []
  exacts [y.mono (by simpa using h), (y.along (s n) p).1.mono h]

theorem IsChain.null_inf (h : Y.IsChain F l U) (d : Disjoint U M.sites) (o : On (U ∪ M.sites)ᶜ E) :
    (Y.along l).null M π g ⊓ E = meets ((Y.along l).top ⊓ M.space ⊓ E) (Y.marks l M π g) := by
  have z := h.valid
  obtain ⟨V, v, y, s, p, h⟩ := h
  have t := ((Y.along l).diagonalSum_le_inf M π g).trans inf_le_right
  rw [← (meets_inf (On.indep_compl (Class.inf _ (On.inl z.on_top) (On.inr M.on_space)) o) fun x m => On.indep_compl ?_ o).2]
  · have : (Y.along l).null M π g = Y.rel ⊓ (spaces l ⊓ M.space) ⊔ meets (Y.top ⊓ (spaces l ⊓ M.space)) (edges Y.toStop l ++ [(Y.along l).edgeDiagonal M π g]) := by
      obtain rfl | n := eq_or_ne l []
      · simp [null, inf_assoc, show Y.edgeDiagonal M π g ≤ _ from t]
      · simpa only [pow_unit, ends, null] using y.ends_along (s n) p (by sites [M.on_space]) t
    rw [this, marks, meets, along_top, along_toStop, pow_unit, pow_unit, inf_assoc Y.top, inf_right_comm Y.top, inf_eq_right.2 y.rel_le]
  · simp only [marks, List.mem_cons, List.mem_append, List.not_mem_nil, or_false, ← along_toStop] at m
    obtain rfl | m | rfl := m
    exacts [by sites [y.on_rel], by sites [on_edges m, y.sites], by sites [(Y.along l).on_path_relations M π g, z.sites]]

theorem pairing_comm : Y.pairing Y' M π g π' g' = Y'.pairing Y M π' g' π g := by rw [pairing, pairing, sup_comm]; congr 2; ac_rfl
theorem whole_comm : whole l l' M Y Y' = whole l' l M Y' Y := by unfold whole; ac_rfl

theorem Flat₂.symm (f : Y.Flat₂ l Y' l' M π g π' g') : Y'.Flat₂ l' Y l M π' g' π g := by
  simpa only [Flat₂, whole_comm (Y := Y), List.mem_map, List.mem_append, or_comm] using f

variable (h : Y.IsChain F l U) (h' : Y'.IsChain F l' V) (d : Disjoint U V) (m : Disjoint (U ∪ V) M.sites)
include h h' d m

theorem pairing_eq : (Y.along l).pairing (Y'.along l') M π g π' g' =
    exc (whole l l' M Y Y') (meets (whole l l' M Y Y') (Y.marks l M π g ++ Y'.marks l' M π' g')) / M.unit := by
  rw [pairing, h.null_inf (by sites) (by sites [h'.valid.on_top]), h'.null_inf (by sites) (by sites [h.valid.on_top]), meets_append]
  congr 4; exact whole_comm

omit h in
theorem Flat₂.step (h : Y.IsChain F (T :: l) U) (f : Y.Flat₂ (T :: l) Y' l' M π g π' g') : Y.free.Flat₂ (T :: l) Y' l' M π g π' g' ∧
    (Y.next T).Flat₂ l Y' l' M π g π' g' ∧ (Y.along (T :: l)).pairing (Y'.along l') M π g π' g' =
      (Y.free.along (T :: l)).pairing (Y'.along l') M π g π' g' - ((Y.next T).along l).pairing (Y'.along l') M π g π' g' := by
  have r := h.choose_spec.choose_spec.1.rel_le
  have a : whole (T :: l) l' M Y.free Y' = whole (T :: l) l' M Y Y' := by simp only [whole, along_top]; rfl
  have b : whole l l' M (Y.next T) Y' = whole (T :: l) l' M Y Y' ⊓ Y.rel := by
    ext x; have := @r x; simp only [whole, along_top, show (Y.next T).top = Y.rel ⊓ T.space.pow _ from rfl, spaces_cons, pow_unit, mem_inf]; tauto
  rw [pairing_eq h h' d m, pairing_eq h.free h' d m, pairing_eq h.next h' d m, Flat₂, Flat₂, a, b]
  unfold Flat₂ at f; generalize whole (T :: l) l' M Y Y' = Z at f ⊢
  let xs := edges Y.toStop (T :: l) ++ [((T :: l).getLastD Y.toStop).edgeDiagonal M π g] ++ Y'.marks l' M π' g'
  have c : ((Y.next T).marks l M π g ++ Y'.marks l' M π' g').map (Z ⊓ Y.rel ⊓ ·) = xs.map (Z ⊓ Y.rel ⊓ ·) := by
    simp only [xs, List.getLastD_cons]; exact congrArg (· :: _) (by simp [next, inf_assoc])
  have ⟨L, s, e⟩ := f
  have s {x} (m : x ∈ Y.rel :: xs) : Z ⊓ x ∈ L := s (List.mem_map_of_mem (f := (Z ⊓ ·)) m)
  refine ⟨f.insert_bot.imp fun _ => And.imp_left (Set.Subset.trans fun x k => ?_), ⟨L, ?_, e⟩, ?_⟩
  · exact (List.mem_cons.1 k).imp (·.trans (inf_bot_eq _)) (List.mem_cons_of_mem _)
  · rw [c]; refine List.forall_mem_map.2 fun x k => ?_
    rw [inf_assoc, inf_inf_distrib_left]; exact L.inf_mem (s List.mem_cons_self) (s (List.mem_cons_of_mem _ k))
  · rw [← sub_div, meets_eq (Z := Z ⊓ _), c, ← meets_eq]; congr 1
    refine (Distributes.quotRank_meets_cons (x := Y.rel) (xs := xs) f).trans ?_
    change _ = exc Z (meets Z (⊥ :: xs)) - _; simp only [meets, pow_bot, inf_bot_eq, bot_sup_eq]

theorem Flat₂.expand (f : Y.Flat₂ l Y' l' M π g π' g') (a : k ≤ l.length) (Φ : Term Ω G P ι Unit → ℝ)
    (e : ∀ {Y : Term Ω G P ι Unit} {l}, Y.IsChain F l U → Y.Flat₂ l Y' l' M π g π' g' → (Y.along l).pairing (Y'.along l') M π g π' g' = Φ (Y.along l)) :
    (Y.along l).pairing (Y'.along l') M π g π' g' = ∑ b ∈ .range (k + 1), (-1) ^ b * Φ (Y.part l k b) := by
  induction k generalizing Y l with
  | zero => simpa [part, after] using e h f
  | succ k i =>
    obtain _ | ⟨T, l⟩ := l; simp at a
    obtain ⟨p, q, r⟩ := f.step h' d m h
    rw [r, e h.free p, i h.next q (by simpa using a), Finset.sum_range_succ' _ (k + 1)]
    simp [part, after, pow_succ, sub_eq_neg_add]

theorem Flat₂.pairing_eq_sum (f : Y.Flat₂ l Y' l' M π g π' g') (a : k ≤ l.length) (a' : k' ≤ l'.length) : (Y.along l).pairing (Y'.along l') M π g π' g' =
    ∑ b ∈ .range (k + 1), (-1) ^ b * ∑ b' ∈ .range (k' + 1), (-1) ^ b' * (Y.part l k b).pairing (Y'.part l' k' b') M π g π' g' :=
  f.expand h h' d m a (fun Z => ∑ b' ∈ .range (k' + 1), (-1) ^ b' * Z.pairing (Y'.part l' k' b') M π g π' g') fun {Y l} h f =>
    pairing_comm.trans (f.symm.expand h' h d.symm (Set.union_comm .. ▸ m) a' (fun Z => (Y.along l).pairing Z M π g π' g') fun _ _ => pairing_comm)

end Term
end SteinbergForms.Cycle
