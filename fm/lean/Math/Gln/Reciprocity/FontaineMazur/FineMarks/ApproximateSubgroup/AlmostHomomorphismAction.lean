import Gln.Reciprocity.FontaineMazur.FineMarks.ApproximateSubgroup.SharpApproximateSubgroup

noncomputable section

open Function Set FontaineMazurTheory.Traces

namespace FontaineMazurTheory.Fine

open Scale

variable {I : Type*} {S : Scale I} {P : I → Points} {β : ∀ i, (P i).Pairing} (E : Elements S β) {A B C D : I → Type}
  [∀ i, AddCommGroup (A i)] [∀ i, Finite (A i)] [∀ i, AddCommGroup (B i)] [∀ i, Finite (B i)]
  [∀ i, AddCommGroup (C i)] [∀ i, Finite (C i)] [∀ i, AddCommGroup (D i)] [∀ i, Finite (D i)]
  {θ θ' : ∀ i, A i → B i}

def _root_.FontaineMazurTheory.Traces.Points.graphOf (P : Points) {A B : Type} [Finite A] [Nonempty A] [AddCommGroup B] [Finite B]
    (θ : A → B) : P.Point (A × B) := P.noise fun x => x.2 - θ x.1

theorem _root_.FontaineMazurTheory.Traces.Points.graphOf_eq (P : Points) {A B : Type} [Finite A] [Nonempty A] [AddCommGroup B] [Finite B]
    (θ : A → B) : P.graphOf θ = P.relabel (shearBy θ) (P.sum (P.neg A) 0) := by
  rw [← P.noise_infoSubWhole_snd, P.noise_relabel_infoSubWhole]; rfl

theorem Scale.IsAlmostHom.represents_graph (h : S.IsAlmostHom θ) :
    S.Represents (fun i => (P i).graphOf (θ i)) fun i => range fun a => (a, θ i a) :=
  ((isAlmostHom_id.prod h).represents_range (fun _ => .fst _ _) fun _ _ => rfl).near
    (short_of_eq fun i => (P i).noise_infoSubWhole_congr (by simp [Prod.ext_iff]))

namespace Elements

open Classical in
irreducible_def inducedElementHom (θ : ∀ i, A i → B i) : E.El A →+ E.El B :=
  if h : ∃ u, E.IsDefHom u ∧ (E.group fun i => (P i).graphOf (θ i)) = E.graph u then h.choose else 0

variable [S.Moderate A] [S.Moderate B] [S.Moderate C] [S.Moderate D]

instance (θ : ∀ i, A i → B i) : E.IsDefHom (E.inducedElementHom θ) := by
  rw [inducedElementHom]
  split_ifs with h
  exacts [h.choose_spec.1, inferInstance]

variable [∀ i, (β i).IsLocal]

theorem group_graphOf (h : S.IsAlmostHom θ) : (E.group fun i => (P i).graphOf (θ i)) = E.graph (E.inducedElementHom θ) := by
  have := (h.represents_graph (P := P)).isCrudeSubgroup
  have ex := E.exists_eq_graph (E.group fun i => (P i).graphOf (θ i))
    (by rw [dim_group]; simp [Points.graphOf_eq, entropy]) <| by
    have (i : I) : (P i).noise (AddMonoidHom.fst (A i) (B i)) = (P i).relabel (shearBy (θ i)) ((P i).sum 0 ((P i).neg _)) := by
      rw [← Points.noise_infoSubWhole_fst, Points.noise_relabel_infoSubWhole]; rfl
    rw [← fst_map, dim_group_inf_ker]
    simp only [this, Points.graphOf_eq]
    simp
  rw [inducedElementHom, dif_pos ex]
  exact ex.choose_spec.2

theorem _root_.FontaineMazurTheory.Fine.Scale.Arrow.inducedElementHom_mem_group {E : Elements S β} {Z : ∀ i, (P i).Point (A i)} {W : ∀ i, (P i).Point (B i)}
    [S.IsCrudeSubgroup₂ Z] [S.IsCrudeSubgroup₂ W] (a : S.Arrow θ Z W) (h : S.IsAlmostHom θ) {x} (mem : x ∈ E.group Z) :
    E.inducedElementHom θ x ∈ E.group W := by
  have sharp := (h.represents_graph (P := P)).isSharp
  have := sharp.isCrudeSubgroup
  have dim := sharp.dim_inf E fun i => (P i).sum (Z i) (W i)
  rw [← a.short.value_pair_right β, E.group_graphOf h, group_sum] at dim
  have := E.eq_of_le_of_dim_le (X := E.graph (E.inducedElementHom θ) ⊓ E.prod (E.group Z) (E.group W))
    (X' := E.graph (E.inducedElementHom θ) ⊓ (E.group Z).comap E.fst) (inf_le_inf_left _ inf_le_left)
    (by rw [dim, dim_graph_inf, dim_group]; simp [Points.graphOf_eq])
  simpa [mem] using SetLike.ext_iff.1 this (E.pair x (E.inducedElementHom θ x))

theorem almostHomMap_map_pair {j : ∀ i, C i → D i} (hj : S.IsAlmostHom j) (h : S.IsAlmostHom θ) (f : ∀ i, C i × D i →+ A i)
    (g : ∀ i, C i × D i →+ B i) (c : S.Close (fun i x => g i (x, j i x)) fun i x => θ i (f i (x, j i x))) (x : E.El C) :
    E.inducedElementHom θ (E.map f (E.pair x (E.inducedElementHom j x))) = E.map g (E.pair x (E.inducedElementHom j x)) := by
  simpa [E.group_graphOf h] using E.map_mem_group (fun i => (f i).prod (g i))
    (hj.represents_graph.arrow h.represents_graph (isAlmostHom _)
      (maps_range_range (fun i x => f i (x, j i x)) (Close.rfl.prod c)))
    (x := E.pair x (E.inducedElementHom j x)) (by simp [E.group_graphOf hj])

@[simp] theorem almostHomMap_hom_eq_map (f : ∀ i, A i →+ B i) : (E.inducedElementHom fun i a => f i a) = E.map f := by
  ext x
  simpa using E.almostHomMap_map_pair isAlmostHom_id (isAlmostHom f) (fun _ => .fst _ _) (fun i => (f i).comp (.fst _ _)) .rfl x

@[simp] theorem inducedElementHom_id (x : E.El A) : E.inducedElementHom (fun _ a => a) x = x :=
  (DFunLike.congr_fun (E.almostHomMap_hom_eq_map fun _ => .id _) x).trans (E.id_map x)

@[simp] theorem almostHomMap_zero : (E.inducedElementHom fun i (_ : A i) => (0 : B i)) = 0 :=
  (E.almostHomMap_hom_eq_map fun _ => 0).trans (by ext; simp)

@[simp] theorem almostHomMap_fst : (E.inducedElementHom fun i (a : A i × B i) => a.1) = E.fst := E.almostHomMap_hom_eq_map fun i => .fst (A i) (B i)

@[simp] theorem almostHomMap_snd : (E.inducedElementHom fun i (a : A i × B i) => a.2) = E.snd := E.almostHomMap_hom_eq_map fun i => .snd (A i) (B i)

variable (h : S.IsAlmostHom θ)
include h

theorem almostHomMap_congr_of_close (c : S.Close θ θ') : E.inducedElementHom θ = E.inducedElementHom θ' := by
  ext x
  simpa using (E.almostHomMap_map_pair h (h.congr c) (fun _ => .fst _ _) (fun _ => .snd _ _) c x).symm

theorem map_almostHomMap (g : ∀ i, B i →+ C i) (x) : E.map g (E.inducedElementHom θ x) = E.inducedElementHom (fun i a => g i (θ i a)) x := by
  simpa using (E.almostHomMap_map_pair h ((isAlmostHom g).comp h) (fun _ => .fst _ _) (fun i => (g i).comp (.snd _ _)) .rfl x).symm

theorem almostHomMap_prod {φ : ∀ i, A i → C i} (k : S.IsAlmostHom φ) (x) :
    E.inducedElementHom (fun i a => (θ i a, φ i a)) x = E.pair (E.inducedElementHom θ x) (E.inducedElementHom φ x) :=
  E.prod_ext (by simpa using E.map_almostHomMap (h.prod k) (fun _ => .fst _ _) x)
    (by simpa using E.map_almostHomMap (h.prod k) (fun _ => .snd _ _) x)

theorem inducedElementHom_comp {φ : ∀ i, C i → A i} (k : S.IsAlmostHom φ) (x) :
    E.inducedElementHom θ (E.inducedElementHom φ x) = E.inducedElementHom (fun i a => θ i (φ i a)) x := by
  simpa [E.almostHomMap_prod k (h.comp k)] using E.almostHomMap_map_pair (k.prod (h.comp k)) h
    (fun _ => .comp (.fst _ _) (.snd _ _)) (fun _ => .comp (.snd _ _) (.snd _ _)) .rfl x

theorem almostHomMap_map (f : ∀ i, C i →+ A i) (x) : E.inducedElementHom θ (E.map f x) = E.inducedElementHom (fun i a => θ i (f i a)) x := by
  rw [← E.almostHomMap_hom_eq_map f, E.inducedElementHom_comp h (isAlmostHom f)]

theorem almostHomMap_add (k : S.IsAlmostHom θ') (x) : E.inducedElementHom (fun i a => θ i a + θ' i a) x = E.inducedElementHom θ x + E.inducedElementHom θ' x := by
  simpa [E.almostHomMap_prod h k] using (E.map_almostHomMap (C := B) (h.prod k) (fun _ => .coprod (.id _) (.id _)) x).symm

theorem almostHomMap_neg (x) : E.inducedElementHom (fun i a => -θ i a) x = -E.inducedElementHom θ x := by
  simpa using (E.map_almostHomMap h (fun _ => -.id _) x).symm

theorem almostHomMap_sub (k : S.IsAlmostHom θ') (x) : E.inducedElementHom (fun i a => θ i a - θ' i a) x = E.inducedElementHom θ x - E.inducedElementHom θ' x := by
  simp only [sub_eq_add_neg, E.almostHomMap_add h k.neg, E.almostHomMap_neg k]

omit h in
theorem almostHomMap_eq_zero_of_fewValues (few : S.HasSmallRange θ) : E.inducedElementHom θ = 0 := by
  rw [← E.almostHomMap_congr_of_close isAlmostHom_zero few.close_zero.symm, almostHomMap_zero]

omit h in
theorem almostHomMap_sum {ι : Type} (s : Finset ι) {θ : ι → ∀ i, A i → B i} (h : ∀ j, S.IsAlmostHom (θ j)) (x) :
    E.inducedElementHom (fun i a => ∑ j ∈ s, θ j i a) x = ∑ j ∈ s, E.inducedElementHom (θ j) x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => simp only [Finset.sum_cons, E.almostHomMap_add (h a) (isAlmostHom_sum s fun j _ => h j), ih]

end Elements

end FontaineMazurTheory.Fine
