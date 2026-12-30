import Gln.Reciprocity.FontaineMazur.Ground.Lattice.PlaceByPlace

noncomputable section

open MetricLattice

namespace FontaineMazurTheory.Bundle.Lat

variable {Λ : DepthSpace} {E F P : Bundle Λ} {X : E.Lat} {ι κ : Type*} {s : Finset ι} {d : ι → Λ}
  {Y Z : ι → E.Lat} {i : ι} {η : Λ}

theorem _root_.FontaineMazurTheory.Depth.Apart.inf_sum_sub (apart : Depth.Apart s d) (hi : i ∈ s) :
    d i ⊓ (∑ j ∈ s, d j - d i) = 0 := by
  classical
  rw [← Finset.sum_erase_eq_sub hi]
  exact apart.inf_sum hi (s.erase_subset i) (s.notMem_erase i)

structure IsGlue (s : Finset ι) (d : ι → Λ) (Y : ι → E.Lat) (X : E.Lat) : Prop where
  boundedBy : X.BoundedBy (∑ j ∈ s, d j)
  within : ∀ i ∈ s, Within (∑ j ∈ s, d j - d i) X (Y i)

def glue (s : Finset ι) (Y : ι → E.Lat) : E.Lat :=
  Classical.epsilon fun X => ∀ d, (∀ i ∈ s, (Y i).BoundedBy (d i)) → IsGlue s d Y X

theorem isGlue_fold (hY : ∀ i ∈ s, (Y i).BoundedBy (d i)) :
    IsGlue s d Y (s.fold (· ⊔ ·) (-(∑ j ∈ s, d j) +ᵥ E.o) fun i => (d i - ∑ j ∈ s, d j) +ᵥ Y i) := by
  have nonneg i hi := (hY i hi).nonneg
  have sum := Finset.sum_nonneg nonneg
  have one i (hi : i ∈ s) := sub_nonneg.2 (Finset.single_le_sum nonneg hi)
  have two i (hi : i ∈ s) j (hj : j ∈ s) (ne : i ≠ j) := sub_nonneg.2 (Finset.add_le_sum nonneg hi hj ne)
  generalize hΔ : ∑ j ∈ s, d j = Δ at *
  have iff (X : E.Lat) := s.fold_op_rel_iff_and (op := (· ⊔ ·)) (b := -Δ +ᵥ E.o) (f := fun i => (d i - Δ) +ᵥ Y i)
    (r := (· ≥ ·)) sup_le_iff (c := X)
  have key {A B : E.Lat} {α β γ ε : Λ} (le : A ≤ γ +ᵥ B) (h : 0 ≤ ε) (eq : β = α + γ + (ε + ε)) : α +ᵥ A ≤ β +ᵥ B :=
    le_vadd_of_depth_le (le_vadd_trans le_rfl le) (eq ▸ le_add_of_nonneg_right (add_nonneg h h))
  obtain ⟨base, term⟩ := (iff _).1 le_rfl
  constructor <;> rw [hΔ]
  · exact ⟨sum, base, (iff _).2 ⟨key (le_vadd le_rfl _) sum (by abel), fun i hi => key (hY i hi).le (one i hi) (by abel)⟩⟩
  · refine fun i hi => ⟨(iff _).2 ⟨key (hY i hi).within.ge (one i hi) (by abel), fun j hj => ?_⟩,
      neg_vadd_le_iff.1 (by simpa using term i hi)⟩
    by_cases eq : i = j
    · exact eq ▸ key (le_vadd le_rfl _) (one i hi) (by abel)
    · exact key ((hY j hj).le_vadd (hY i hi)) (two i hi j hj eq) (by abel)

theorem IsGlue.mono {d' : ι → Λ} (h : IsGlue s d Y X) (le : ∀ i ∈ s, d i ≤ d' i) : IsGlue s d' Y X := by
  classical
  refine ⟨h.1.mono (Finset.sum_le_sum le), fun i hi => (h.2 i hi).mono ?_⟩
  simp only [← Finset.sum_erase_eq_sub hi]
  exact Finset.sum_le_sum fun j hj => le j (Finset.mem_of_mem_erase hj)

theorem IsGlue.agreeOn (h : IsGlue s d Y X) (apart : Depth.Apart s d) (hi : i ∈ s) : AgreeOn (d i) X (Y i) :=
  (h.2 i hi).agreeOn (apart.inf_sum_sub hi)

theorem IsGlue.unique {X' : E.Lat} (h : IsGlue s d Y X) (h' : IsGlue s d Y X') (apart : Depth.Apart s d) : X = X' :=
  (AgreeOn.depth_sum fun _ hi => (h.agreeOn apart hi).trans (h'.agreeOn apart hi).symm).eq
    h.1.supportedOn h'.1.supportedOn

theorem glue_congr (h : ∀ i ∈ s, Y i = Z i) : glue s Y = glue s Z := by
  have (d : ι → Λ) (X : E.Lat) : IsGlue s d Y X ↔ IsGlue s d Z X :=
    ⟨fun g => ⟨g.1, fun i hi => h i hi ▸ g.2 i hi⟩, fun g => ⟨g.1, fun i hi => (h i hi).symm ▸ g.2 i hi⟩⟩
  simp +contextual only [glue, this, h]

section

variable (apart : Depth.Apart s d)
include apart

theorem isGlue_glue (hY : ∀ i ∈ s, (Y i).BoundedBy (d i)) : IsGlue s d Y (glue s Y) := by
  obtain ⟨X, hX⟩ : ∃ X, IsGlue s d Y X := ⟨_, isGlue_fold hY⟩
  refine Classical.epsilon_spec (p := fun X => ∀ d, (∀ i ∈ s, (Y i).BoundedBy (d i)) → IsGlue s d Y X)
    ⟨X, fun d' hY' => ?_⟩ d hY
  have := isGlue_fold (s := s) (d := fun i => d i ⊓ d' i) fun i hi =>
    ((hY i hi).within.depth_inf (hY' i hi).within).boundedBy (le_inf (hY i hi).nonneg (hY' i hi).nonneg)
  exact (this.mono fun _ _ => inf_le_left).unique hX apart ▸ this.mono fun _ _ => inf_le_right

theorem boundedBy_glue (hY : ∀ i ∈ s, (Y i).BoundedBy (d i)) : (glue s Y).BoundedBy (∑ i ∈ s, d i) :=
  (isGlue_glue apart hY).1

theorem glue_eq_fold (hY : ∀ i ∈ s, (Y i).BoundedBy (d i)) :
    glue s Y = s.fold (· ⊔ ·) (-(∑ j ∈ s, d j) +ᵥ E.o) fun i => (d i - ∑ j ∈ s, d j) +ᵥ Y i :=
  (isGlue_glue apart hY).unique (isGlue_fold hY) apart

variable (hY : ∀ i ∈ s, (Y i).SupportedOn (d i))
include hY

private theorem exists_isGlue : ∃ a : ℝ, 0 < a ∧ IsGlue s (fun i => a • d i) Y (glue s Y) :=
  let ⟨a, pos, h⟩ := ((Filter.eventually_gt_atTop 0).and (s.eventually_all.2 fun i hi => (hY i hi).eventually)).exists
  ⟨a, pos, isGlue_glue (apart.smul fun _ _ => pos.le) h⟩

theorem supportedOn_glue : (glue s Y).SupportedOn (∑ i ∈ s, d i) :=
  let ⟨a, _, h⟩ := exists_isGlue apart hY; ⟨apart.sum_nonneg, a, by rw [Finset.smul_sum]; exact h.1⟩

theorem agreeOn_glue (hi : i ∈ s) : AgreeOn (d i) (glue s Y) (Y i) :=
  let ⟨_, pos, h⟩ := exists_isGlue apart hY
  (h.agreeOn (apart.smul fun _ _ => pos.le) hi).of_le_smul (apart.nonneg i hi) (inv_smul_smul₀ pos.ne' _).ge

theorem agreeOn_glue_o (nonneg : 0 ≤ η) (disj : ∀ i ∈ s, η ⊓ d i = 0) : AgreeOn η (glue s Y) E.o :=
  (supportedOn_glue apart hY).agreeOn_o (Depth.inf_sum_eq_zero nonneg disj)

theorem eq_glue (hX : X.SupportedOn (∑ i ∈ s, d i)) (h : ∀ i ∈ s, AgreeOn (d i) X (Y i)) : X = glue s Y :=
  (AgreeOn.depth_sum fun i hi => (h i hi).trans (agreeOn_glue apart hY hi).symm).eq hX (supportedOn_glue apart hY)

theorem le_glue {a : ℝ} (hX : X ≤ a • ∑ i ∈ s, d i +ᵥ E.o) (h : ∀ i ∈ s, LEOn (d i) X (Y i)) : X ≤ glue s Y :=
  let ⟨b, bdd⟩ := (supportedOn_glue apart hY).2
  (LEOn.depth_sum fun i hi => (h i hi).trans (agreeOn_glue apart hY hi).ge).le_of_le_vadd (a := a + b)
    (by rw [add_smul]; exact le_vadd_trans hX bdd.within.ge)

theorem glue_le {a : ℝ} (hX : E.o ≤ a • ∑ i ∈ s, d i +ᵥ X) (h : ∀ i ∈ s, LEOn (d i) (Y i) X) : glue s Y ≤ X :=
  let ⟨b, bdd⟩ := (supportedOn_glue apart hY).2
  (LEOn.depth_sum fun i hi => (agreeOn_glue apart hY hi).le.trans (h i hi)).le_of_le_vadd (a := b + a)
    (by rw [add_smul]; exact le_vadd_trans bdd.le hX)

theorem map_glue (e : Embedding E F) : e.lat (glue s Y) = glue s fun i => e.lat (Y i) :=
  eq_glue apart (fun i hi => (hY i hi).map e) ((supportedOn_glue apart hY).map e)
    fun _ hi => (agreeOn_glue apart hY hi).map e

theorem tensor_glue {V : ι → F.Lat} (hV : ∀ i ∈ s, (V i).SupportedOn (d i)) (t : Tensor E F P) :
    t.lat (glue s Y) (glue s V) = glue s fun i => t.lat (Y i) (V i) :=
  eq_glue apart (fun i hi => (hY i hi).tensor (hV i hi) t) ((supportedOn_glue apart hY).tensor (supportedOn_glue apart hV) t)
    fun _ hi => (agreeOn_glue apart hY hi).tensor (agreeOn_glue apart hV hi) t

variable (hZ : ∀ i ∈ s, (Z i).SupportedOn (d i))
include hZ

theorem glue_sup_glue : glue s Y ⊔ glue s Z = glue s fun i => Y i ⊔ Z i :=
  eq_glue apart (fun i hi => (hY i hi).sup (hZ i hi)) ((supportedOn_glue apart hY).sup (supportedOn_glue apart hZ))
    fun _ hi => (agreeOn_glue apart hY hi).sup (agreeOn_glue apart hZ hi)

theorem glue_inf_glue : glue s Y ⊓ glue s Z = glue s fun i => Y i ⊓ Z i :=
  eq_glue apart (fun i hi => (hY i hi).inf (hZ i hi)) ((supportedOn_glue apart hY).inf (supportedOn_glue apart hZ))
    fun _ hi => (agreeOn_glue apart hY hi).inf (agreeOn_glue apart hZ hi)

theorem cut_glue (S : E.Sub) : S.cut (glue s Y) (glue s Z) = glue s fun i => S.cut (Y i) (Z i) :=
  eq_glue apart (fun i hi => (hY i hi).cut (hZ i hi) S) ((supportedOn_glue apart hY).cut (supportedOn_glue apart hZ) S)
    fun _ hi => (agreeOn_glue apart hY hi).cut (agreeOn_glue apart hZ hi) S

theorem glue_mono (le : ∀ i ∈ s, Y i ≤ Z i) : glue s Y ≤ glue s Z := by
  rw [← inf_eq_left, glue_inf_glue apart hY hZ]
  exact glue_congr fun i hi => inf_eq_left.2 (le i hi)

end

@[simp] theorem glue_o (s : Finset ι) : (glue s fun _ => E.o) = E.o := by
  refine BoundedBy.eq_o ?_
  simpa using boundedBy_glue (s := s) (d := fun _ => 0) ⟨by simp, by simp⟩ fun _ _ => boundedBy_o (E := E) le_rfl

@[simp] theorem glue_empty (Y : ι → E.Lat) : glue ∅ Y = E.o := (glue_congr (by simp)).trans (glue_o _)

@[simp] theorem glue_singleton (i : ι) (Y : ι → E.Lat) : glue {i} Y = Y i := by
  obtain ⟨δ, h⟩ := (Y i).exists_boundedBy
  exact (eq_glue (d := fun _ => δ) ⟨fun _ _ => h.nonneg, by simp⟩ (by simpa using h.supportedOn)
    (by simpa using h.supportedOn) (by simpa using AgreeOn.refl h.nonneg _)).symm

section

variable (apart : Depth.Apart s d) (hY : ∀ i ∈ s, (Y i).SupportedOn (d i))
include apart hY

theorem glue_subset [DecidableEq ι] {t : Finset ι} (le : t ⊆ s) :
    glue t Y = glue s fun i => if i ∈ t then Y i else E.o := by
  have ht i hi := hY i (le hi)
  refine eq_glue apart (fun i hi => ?_) ((supportedOn_glue (apart.subset le) ht).mono
    (Finset.sum_le_sum_of_subset_of_nonneg le fun i hi _ => apart.nonneg i hi)) fun i hi => ?_ <;> split_ifs with h
  · exact hY i hi
  · exact supportedOn_o (apart.nonneg i hi)
  · exact agreeOn_glue (apart.subset le) ht h
  · exact (supportedOn_glue (apart.subset le) ht).agreeOn_o (apart.inf_sum hi le h)

theorem glue_union [DecidableEq ι] {t u : Finset ι} (disj : Disjoint t u) (eq : t ∪ u = s) :
    glue t Y ⊔ glue u Y = glue s Y ⊔ E.o ∧ glue t Y ⊓ glue u Y = glue s Y ⊓ E.o := by
  have ho i hi := supportedOn_o (E := E) (apart.nonneg i hi)
  have part (t : Finset ι) i (hi : i ∈ s) : (if i ∈ t then Y i else E.o).SupportedOn (d i) := by
    split_ifs; exacts [hY i hi, ho i hi]
  rw [← glue_o (E := E) s, glue_sup_glue apart hY ho, glue_inf_glue apart hY ho,
    glue_subset (t := t) apart hY (eq ▸ Finset.subset_union_left),
    glue_subset (t := u) apart hY (eq ▸ Finset.subset_union_right),
    glue_sup_glue apart (part t) (part u), glue_inf_glue apart (part t) (part u)]
  have iff i (hi : i ∈ s) : i ∈ u ↔ i ∉ t := by rw [Finset.disjoint_left] at disj; grind
  constructor <;> refine glue_congr fun i hi => ?_ <;> by_cases h : i ∈ t <;> simp [h, iff i hi, sup_comm, inf_comm]

theorem val_glue : val (glue s Y) = ∑ i ∈ s, val (Y i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s not ih =>
    obtain ⟨sup, inf⟩ := glue_union (t := {i}) (u := s) apart hY (by simpa) (by simp)
    rw [glue_singleton] at sup inf
    rw [Finset.sum_insert not, ← ih (apart.subset (by simp)) fun j hj => hY j (by simp [hj]),
      ← val_sup_add_val_inf, sup, inf, val_sup_add_val_inf, val_o, add_zero]

theorem vol_glue (S : E.Sub) : (glue s Y).vol S = ∑ i ∈ s, (Y i).vol S := by
  have ho i hi := supportedOn_o (E := E) (apart.nonneg i hi)
  rw [vol, ← glue_o (E := E) s, cut_glue apart hY ho, cut_glue apart ho hY, val_glue apart hY,
    val_glue apart fun i hi => (hY i hi).cut (ho i hi) S, val_glue apart fun i hi => (ho i hi).cut (hY i hi) S]
  simp only [vol, Finset.sum_add_distrib, Finset.sum_sub_distrib]

theorem relVal_glue (hZ : ∀ i ∈ s, (Z i).SupportedOn (d i)) :
    relVal (glue s Y) (glue s Z) = ∑ i ∈ s, relVal (Y i) (Z i) := by
  simp only [relVal, Finset.sum_sub_distrib]
  rw [glue_inf_glue apart hY hZ, val_glue apart hY, val_glue apart fun i hi => (hY i hi).inf (hZ i hi)]

theorem dist_glue (hZ : ∀ i ∈ s, (Z i).SupportedOn (d i)) :
    dist (glue s Y) (glue s Z) = ∑ i ∈ s, dist (Y i) (Z i) := by
  simp only [dist_eq_relVal_add_relVal, Finset.sum_add_distrib, relVal_glue apart hY hZ, relVal_glue apart hZ hY]

theorem sum_vadd_glue {e : ι → Λ} {a : ι → ℝ} (le : ∀ i ∈ s, |e i| ≤ a i • d i) :
    (∑ i ∈ s, e i) +ᵥ glue s Y = glue s fun i => e i +ᵥ Y i := by
  classical
  obtain ⟨b, nonneg, hb⟩ := ((Filter.eventually_ge_atTop 0).and
    (s.eventually_all.2 fun i _ => Filter.eventually_ge_atTop (a i))).exists
  have bound {t : Finset ι} (ht : t ⊆ s) : |∑ i ∈ t, e i| ≤ b • ∑ i ∈ t, d i := by
    rw [Finset.smul_sum]
    exact (Finset.le_sum_of_subadditive _ abs_zero.le abs_add_le _ _).trans (Finset.sum_le_sum fun i hi =>
      (le i (ht hi)).trans (smul_le_smul_of_nonneg_right (hb i (ht hi)) (apart.nonneg i (ht hi))))
  refine eq_glue apart (fun i hi => (hY i hi).vadd (le i hi)) ((supportedOn_glue apart hY).vadd (bound le_rfl))
    fun i hi => (agreeOn_glue apart hY hi).vadd_vadd (η := b • (∑ j ∈ s, d j - d i)) ?_ ?_
  · simpa using Depth.smul_inf_smul_eq_zero (apart.inf_sum_sub hi) zero_le_one nonneg
  · simpa only [Finset.sum_erase_eq_sub hi] using bound (s.erase_subset i)

theorem sum_smul_vadd_glue (a : ι → ℝ) : (∑ i ∈ s, a i • d i) +ᵥ glue s Y = glue s fun i => a i • d i +ᵥ Y i :=
  sum_vadd_glue (a := fun i => |a i|) apart hY fun i hi => by rw [Depth.abs_smul, abs_of_nonneg (apart.nonneg i hi)]

theorem glue_le_o (le : ∀ i ∈ s, Y i ≤ E.o) : glue s Y ≤ E.o := by
  simpa using glue_mono apart hY (fun i hi => supportedOn_o (apart.nonneg i hi)) le

theorem o_le_glue (le : ∀ i ∈ s, E.o ≤ Y i) : E.o ≤ glue s Y := by
  simpa using glue_mono apart (fun i hi => supportedOn_o (apart.nonneg i hi)) hY le

theorem glue_eq_fold_inf (le : ∀ i ∈ s, Y i ≤ E.o) : glue s Y = s.fold (β := E.Lat) (· ⊓ ·) E.o Y := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s not ih =>
    have := (glue_union (t := {i}) (u := s) apart hY (by simpa) (by simp)).2
    rw [glue_singleton, inf_eq_left.2 (glue_le_o apart hY le)] at this
    rw [Finset.fold_insert not, ← this,
      ih (apart.subset (by simp)) (fun j hj => hY j (by simp [hj])) fun j hj => le j (by simp [hj])]

theorem glue_eq_fold_sup (le : ∀ i ∈ s, E.o ≤ Y i) : glue s Y = s.fold (β := E.Lat) (· ⊔ ·) E.o Y := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s not ih =>
    have := (glue_union (t := {i}) (u := s) apart hY (by simpa) (by simp)).1
    rw [glue_singleton, sup_eq_left.2 (o_le_glue apart hY le)] at this
    rw [Finset.fold_insert not, ← this,
      ih (apart.subset (by simp)) (fun j hj => hY j (by simp [hj])) fun j hj => le j (by simp [hj])]

theorem le_glue_iff (le : ∀ i ∈ s, Y i ≤ E.o) : X ≤ glue s Y ↔ X ≤ E.o ∧ ∀ i ∈ s, X ≤ Y i := by
  rw [glue_eq_fold_inf apart hY le]; exact Finset.fold_op_rel_iff_and le_inf_iff

theorem glue_le_iff (le : ∀ i ∈ s, E.o ≤ Y i) : glue s Y ≤ X ↔ E.o ≤ X ∧ ∀ i ∈ s, Y i ≤ X := by
  rw [glue_eq_fold_sup apart hY le]; exact Finset.fold_op_rel_iff_and (r := (· ≥ ·)) sup_le_iff

theorem glue_induction_inf {p : E.Lat → Prop} (le : ∀ i ∈ s, Y i ≤ E.o) (o : p E.o) (term : ∀ i ∈ s, p (Y i))
    (inf : ∀ A B, p A → p B → p (A ⊓ B)) : p (glue s Y) := by
  rw [glue_eq_fold_inf apart hY le]
  clear apart hY le
  induction s using Finset.cons_induction with
  | empty => exact o
  | cons i s not ih =>
    rw [Finset.fold_cons]; exact inf _ _ (term i (by simp)) (ih fun j hj => term j (by simp [hj]))

theorem glue_map {t : Finset κ} (f : κ ↪ ι) (eq : t.map f = s) : glue s Y = glue t fun k => Y (f k) := by
  subst eq
  have mem {k} (hk : k ∈ t) := t.mem_map_of_mem f hk
  exact eq_glue (d := fun k => d (f k))
    ⟨fun k hk => apart.1 _ (mem hk), fun k hk l hl ne => apart.2 _ (mem hk) _ (mem hl) (f.injective.ne ne)⟩
    (fun k hk => hY _ (mem hk)) (by simpa using supportedOn_glue apart hY) fun k hk => agreeOn_glue apart hY (mem hk)

end

theorem BoundedBy.eq_glue_clamp (h : X.BoundedBy (∑ i ∈ s, d i)) (apart : Depth.Apart s d) :
    X = glue s fun i => X.clamp (d i) :=
  eq_glue apart (fun i hi => (boundedBy_clamp (apart.nonneg i hi) X).supportedOn) h.supportedOn fun _ hi =>
    BoundedBy.agreeOn_clamp (by simpa using h) (apart.inf_sum_sub hi)

theorem glue_smul_vadd_o (apart : Depth.Apart s d) (a : ι → ℝ) :
    (glue s fun i => a i • d i +ᵥ E.o) = (∑ i ∈ s, a i • d i) +ᵥ E.o := by
  rw [← sum_smul_vadd_glue apart fun i hi => supportedOn_o (apart.nonneg i hi), glue_o]

theorem glue_red (apart : Depth.Apart s d) (S : E.Sub) : (glue s fun i => S.red (d i)) = S.red (∑ i ∈ s, d i) := by
  have ho i hi := supportedOn_o (E := E) (apart.nonneg i hi)
  have := cut_glue apart ho (fun i hi => (ho i hi).smul_vadd (-1)) S
  rw [glue_smul_vadd_o apart] at this
  simpa [Sub.red] using this.symm

end FontaineMazurTheory.Bundle.Lat
