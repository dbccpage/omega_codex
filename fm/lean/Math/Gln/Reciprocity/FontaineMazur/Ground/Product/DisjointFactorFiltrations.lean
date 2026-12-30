import Gln.Reciprocity.FontaineMazur.Ground.Product.DisjointFactors

noncomputable section

open Set MetricLattice CompleteMetricLattice CatZeroCone EuclideanCone
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Ground

variable {Λ : DepthSpace} {G : Ground Λ} {ι ι' : Type*} [Countable ι] [Countable ι'] {i : ι}

section

variable {s s' : Set ι} {x x' y y' : RealFiltration G.Sub}

theorem rename_rename_filt (f g : ℕ ↪ ℕ) (x : RealFiltration G.Sub) :
    (G.rename g).filt ((G.rename f).filt x) = (G.rename (f.trans g)).filt x := by rw [G.rename_trans]; rfl

theorem filtOn_iff : G.FiltOn s x ↔ ∀ f, IndexRelabelling.Fixes s f → (G.rename f).filt x = x :=
  ⟨fun h f hf => RealFiltration.ext fun a => h a f hf, fun h a f hf => congrArg (·.step a) (h f hf)⟩

@[simp] theorem filtOn_zero : G.FiltOn s 0 := by simp [filtOn_iff]

@[simp] theorem filtOn_const (a : ℝ) : G.FiltOn s (.const a) := by simp [filtOn_iff]

theorem IsSupportedOnFactors.indicator {S : G.Sub} (h : G.IsSupportedOnFactors s S) : G.FiltOn s (.indicator S) :=
  filtOn_iff.2 fun f hf => by simp [h f hf]

theorem EmbOn.filt {A : Bundle Λ} {e : Embedding A G.toBundle} (h : G.EmbOn s e) (x) : G.FiltOn s (e.filt x) :=
  fun _ => h.sub _

variable (G) in
theorem filtOn_copy (h : i ∈ s) (x : RealFiltration G.Sub) : G.FiltOn s ((G.copy i).filt x) :=
  (G.embOn_copy h).filt x

variable (G s) in
theorem isClosed_filtOn : IsClosed {x | G.FiltOn s x} := by
  simp only [filtOn_iff, setOf_forall]
  exact isClosed_iInter fun f => isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_id

namespace FiltOn

theorem rename_eq (h : G.FiltOn s x) {f : ℕ ↪ ℕ} (hf : IndexRelabelling.Fixes s f) : (G.rename f).filt x = x :=
  filtOn_iff.1 h f hf

theorem rename_congr (h : G.FiltOn s x) {f g : ℕ ↪ ℕ} (agree : EqOn f g (IndexRelabelling.of s)) :
    (G.rename f).filt x = (G.rename g).filt x := RealFiltration.ext fun a => (h a).rename_congr agree

protected theorem relabel (h : G.FiltOn s x) (σ : ι ↪ ι') : G.FiltOn (σ '' s) ((G.relabel σ).filt x) :=
  fun a => (h a).relabel σ

theorem mono (h : G.FiltOn s x) (le : s ⊆ s') : G.FiltOn s' x := fun a => (h a).mono le

theorem compl (h : G.FiltOn s' x) (d : Disjoint s s') : G.FiltOn sᶜ x := h.mono d.subset_compl_left

theorem sup (hx : G.FiltOn s x) (hy : G.FiltOn s y) : G.FiltOn s (x ⊔ y) := fun a => (hx a).sup (hy a)

theorem inf (hx : G.FiltOn s x) (hy : G.FiltOn s y) : G.FiltOn s (x ⊓ y) := fun a => (hx a).inf (hy a)

theorem translate (h : G.FiltOn s x) (c : ℝ) : G.FiltOn s (x.translate c) := fun _ => h _

theorem truncate (h : G.FiltOn s x) (R : ℝ≥0) : G.FiltOn s (x.truncate R) :=
  (h.inf (filtOn_const _)).sup (filtOn_const _)

theorem smul (h : G.FiltOn s x) (a : ℝ≥0) : G.FiltOn s (a • x) :=
  filtOn_iff.2 fun f hf => by rw [Embedding.filt_smul, h.rename_eq hf]

theorem coneAdd (hx : G.FiltOn s x) (hy : G.FiltOn s y) : G.FiltOn s (x ∔ y) :=
  filtOn_iff.2 fun f hf => by rw [Embedding.filt_coneAdd, hx.rename_eq hf, hy.rename_eq hf]

theorem inl (h : G.FiltOn s x) : (G.split s).inl x = x := RealFiltration.ext fun a => (h a).left

theorem inr (h : G.FiltOn sᶜ y) : (G.split s).inr y = y := RealFiltration.ext fun a => (h a).right

theorem sum (hx : G.FiltOn s x) (hy : G.FiltOn sᶜ y) : (G.split s).sum x y = x ∔ y := by
  rw [Tensor.sum, hx.inl, hy.inr]

theorem inner_eq (hx : G.FiltOn s x) (hy : G.FiltOn sᶜ y) : ⟪x, y⟫ = x.mean * y.mean := by
  simpa only [hx.inl, hy.inr] using (G.split s).inner_inl_inr x y

theorem coneAdd_coneAdd (hx : G.FiltOn s x) (hy : G.FiltOn sᶜ y) (hx' : G.FiltOn s x') (hy' : G.FiltOn sᶜ y') :
    (x ∔ y) ∔ (x' ∔ y') = (x ∔ x') ∔ (y ∔ y') := by
  rw [← hx.sum hy, ← hx'.sum hy', Tensor.sum_coneAdd_sum, (hx.coneAdd hx').sum (hy.coneAdd hy')]

theorem coneAdd_assoc (hx : G.FiltOn s x) (hy : G.FiltOn sᶜ y) (hy' : G.FiltOn sᶜ y') :
    x ∔ y ∔ y' = x ∔ (y ∔ y') := by simpa using hx.coneAdd_coneAdd hy filtOn_zero hy'

theorem inner_coneAdd_coneAdd (hx : G.FiltOn s x) (hy : G.FiltOn sᶜ y) (hx' : G.FiltOn s x')
    (hy' : G.FiltOn sᶜ y') : ⟪x ∔ y, x' ∔ y'⟫ = ⟪x, x'⟫ + ⟪y, y'⟫ + x.mean * y'.mean + x'.mean * y.mean := by
  rw [← hx.sum hy, ← hx'.sum hy', Tensor.inner_sum_sum]; simp

theorem inner_coneAdd (hx : G.FiltOn s x) (hx' : G.FiltOn s x') (hy : G.FiltOn sᶜ y) :
    ⟪x, x' ∔ y⟫ = ⟪x, x'⟫ + x.mean * y.mean := by simpa using hx.inner_coneAdd_coneAdd filtOn_zero hx' hy

end FiltOn

variable (G s) in
theorem isSubcone_filtOn : IsSubcone {x | G.FiltOn s x} :=
  ⟨filtOn_zero, fun a _ h => FiltOn.smul h a, fun _ h _ => FiltOn.coneAdd h⟩

end

variable (G) {s s' : Finset ι} (x y : ι → RealFiltration G.Sub)

theorem filtOn_copySum {u : Set ι} (h : ↑s ⊆ u) (x : ι → RealFiltration G.Sub) : G.FiltOn u (G.copySum s x) :=
  coneSum_induction_on (P := fun _ x => G.FiltOn u x) s filtOn_zero fun _ hi _ _ _ => (G.filtOn_copy (h hi) _).coneAdd

theorem filtOn_copy_self (i : ι) (x : RealFiltration G.Sub) : G.FiltOn {i} ((G.copy i).filt x) :=
  G.filtOn_copy (mem_singleton i) x

theorem filtOn_copySum_compl (h : i ∉ s) (x : ι → RealFiltration G.Sub) : G.FiltOn {i}ᶜ (G.copySum s x) :=
  G.filtOn_copySum (by simpa) x

@[simp] theorem copySum_empty : G.copySum ∅ x = 0 := by simp [copySum, coneSum]

@[simp] theorem copySum_singleton : G.copySum {i} x = (G.copy i).filt (x i) := coneSum_singleton ..

variable {x y} in
theorem copySum_congr (h : ∀ i ∈ s, x i = y i) : G.copySum s x = G.copySum s y :=
  coneSum_congr fun i hi => by rw [h i hi]

theorem copySum_cons (h : i ∉ s) (x : ι → RealFiltration G.Sub) :
    G.copySum (s.cons i h) x = (G.copy i).filt (x i) ∔ G.copySum s x := by
  let F (l : List ι) := (l.map fun i => (G.copy i).filt (x i)).foldr (· ∔ ·) 0
  have on (j : ι) (l : List ι) (out : j ∉ l) : G.FiltOn {j}ᶜ (F l) := by
    induction l with
    | nil => exact filtOn_zero
    | cons k l ih => exact (G.filtOn_copy (by grind) _).coneAdd (ih (by grind))
  have perm {l l' : List ι} (p : l.Perm l') (nodup : l.Nodup) : F l = F l' := by
    induction p with
    | nil => rfl
    | cons k _ ih => exact congrArg (_ ∔ ·) (ih nodup.of_cons)
    | swap j k l =>
      change _ ∔ (_ ∔ F l) = _ ∔ (_ ∔ F l)
      rw [coneAdd_comm _ (F l), ← (G.filtOn_copy_self k _).coneAdd_assoc (on k l (by grind))
        (G.filtOn_copy (by grind) _), coneAdd_comm]
    | trans p _ ih ih' => exact (ih nodup).trans (ih' (p.nodup nodup))
  exact perm (Finset.toList_cons h) (Finset.nodup_toList _)

theorem copySum_insert [DecidableEq ι] (h : i ∉ s) (x : ι → RealFiltration G.Sub) :
    G.copySum (insert i s) x = (G.copy i).filt (x i) ∔ G.copySum s x := by
  rw [← G.copySum_cons h, Finset.cons_eq_insert]

theorem copySum_union [DecidableEq ι] (d : Disjoint s s') (x : ι → RealFiltration G.Sub) :
    G.copySum (s ∪ s') x = G.copySum s x ∔ G.copySum s' x := by
  induction s using Finset.induction with
  | empty => simp
  | insert i s h ih =>
    rw [Finset.disjoint_insert_left] at d
    rw [Finset.insert_union, G.copySum_insert (by simp [h, d.1]), G.copySum_insert h, ih d.2,
      (G.filtOn_copy_self i _).coneAdd_assoc (G.filtOn_copySum_compl h x) (G.filtOn_copySum_compl d.1 x)]

theorem copySum_sdiff [DecidableEq ι] (le : s ⊆ s') (x : ι → RealFiltration G.Sub) :
    G.copySum (s' \ s) x ∔ G.copySum s x = G.copySum s' x := by
  rw [← G.copySum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset le]

variable (s)

@[simp] theorem copySum_zero : G.copySum s (fun _ => 0) = 0 := by
  induction s using Finset.cons_induction <;> simp [copySum_cons, *]

theorem copySum_filter (p : ι → Prop) [DecidablePred p] :
    G.copySum (s.filter p) x = G.copySum s fun i => if p i then x i else 0 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s h ih => rw [Finset.filter_cons, copySum_cons]; split_ifs <;> simp [copySum_cons, ih]

variable {s} in
theorem copySum_eq_ite [DecidableEq ι] (le : s ⊆ s') (x : ι → RealFiltration G.Sub) :
    G.copySum s x = G.copySum s' fun i => if i ∈ s then x i else 0 := by
  rw [← copySum_filter]; congr 1; grind

theorem smul_copySum (a : ℝ≥0) : a • G.copySum s x = G.copySum s fun i => a • x i := by
  induction s using Finset.cons_induction <;> simp [copySum_cons, smul_coneAdd, Embedding.filt_smul, *]

theorem copySum_coneAdd : G.copySum s x ∔ G.copySum s y = G.copySum s fun i => x i ∔ y i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s h ih =>
    simp only [copySum_cons, ← ih, Embedding.filt_coneAdd]
    exact (G.filtOn_copy_self i _).coneAdd_coneAdd (G.filtOn_copySum_compl h x) (G.filtOn_copy_self i _)
      (G.filtOn_copySum_compl h y)

theorem copySum_translate (c : ι → ℝ) :
    (G.copySum s fun i => (x i).translate (c i)) = (G.copySum s x).translate (∑ i ∈ s, c i) := by
  induction s using Finset.cons_induction <;>
    simp [copySum_cons, RealFiltration.translate_zero, Embedding.filt_translate,
      RealFiltration.translate_coneAdd_translate, *]

theorem relabel_copySum (σ : ι ↪ ι') (x : ι' → RealFiltration G.Sub) :
    (G.relabel σ).filt (G.copySum s fun i => x (σ i)) = G.copySum (s.map σ) x := by
  induction s using Finset.cons_induction <;> simp [copySum_cons, Embedding.filt_coneAdd, *]

@[simp] theorem mean_copySum : (G.copySum s x).mean = ∑ i ∈ s, (x i).mean := by
  induction s using Finset.cons_induction <;> simp [copySum_cons, RealFiltration.mean_coneAdd, *]

theorem inner_copySum' : ⟪G.copySum s x, G.copySum s y⟫ =
    ∑ i ∈ s, (⟪x i, y i⟫ - (x i).mean * (y i).mean) + (∑ i ∈ s, (x i).mean) * ∑ i ∈ s, (y i).mean := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s h ih =>
    rw [copySum_cons, copySum_cons, (G.filtOn_copy_self i _).inner_coneAdd_coneAdd (G.filtOn_copySum_compl h x)
      (G.filtOn_copy_self i _) (G.filtOn_copySum_compl h y), ih]
    simp; ring

variable {s x y}

theorem inner_copySum (h : ∀ i ∈ s, (x i).mean = 0) (y : ι → RealFiltration G.Sub) :
    ⟪G.copySum s x, G.copySum s y⟫ = ∑ i ∈ s, ⟪x i, y i⟫ := by
  simp +contextual [inner_copySum', h]

theorem inner_copySum_inter [DecidableEq ι] (h : ∀ i ∈ s, (x i).mean = 0) (s' : Finset ι)
    (y : ι → RealFiltration G.Sub) : ⟪G.copySum s x, G.copySum s' y⟫ = ∑ i ∈ s ∩ s', ⟪x i, y i⟫ := by
  rw [G.copySum_eq_ite (s.subset_union_left (s₂ := s')) x, G.copySum_eq_ite (s.subset_union_right (s₂ := s')) y,
    inner_copySum _ fun i _ => by split_ifs <;> simp [*]]
  exact (Finset.sum_subset_zero_on_sdiff Finset.inter_subset_union (fun i hi => by split_ifs <;> simp_all)
    fun i hi => by simp_all).symm

theorem norm_copySum_sq (h : ∀ i ∈ s, (x i).mean = 0) : ‖G.copySum s x‖ ^ 2 = ∑ i ∈ s, ‖x i‖ ^ 2 := by
  simpa only [EuclideanCone.inner_self] using G.inner_copySum h x

theorem dist_copySum_sq (h : ∀ i ∈ s, (x i).mean = (y i).mean) :
    dist (G.copySum s x) (G.copySum s y) ^ 2 = ∑ i ∈ s, dist (x i) (y i) ^ 2 := by
  simp +contextual only [RealFiltration.dist_sq_eq_inner, inner_copySum', h, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

variable (s x y) in
theorem dist_copySum_le : dist (G.copySum s x) (G.copySum s y) ≤ ∑ i ∈ s, dist (x i) (y i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s h ih => rw [copySum_cons, copySum_cons]; exact (dist_coneAdd_coneAdd_le ..).trans (by simpa)

variable (s) in
@[fun_prop] theorem continuous_copySum : Continuous (G.copySum s) := by
  change Continuous fun x => G.copySum s x
  induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons i s h ih => simp only [copySum_cons]; exact .coneAdd (by fun_prop) ih

theorem copySum_mono (h : ∀ i ∈ s, x i ≤ y i) : G.copySum s x ≤ G.copySum s y :=
  coneSum_induction_on₂ (P := fun _ x y => x ≤ y) s le_rfl fun i hi _ _ _ _ =>
    RealFiltration.coneAdd_mono (by simpa using h i hi)

theorem isBounded_copySum {R : ι → ℝ} (h : ∀ i ∈ s, (x i).IsBounded (R i)) :
    (G.copySum s x).IsBounded (∑ i ∈ s, R i) :=
  ⟨by simpa [copySum_translate] using G.copySum_mono fun i hi => (h i hi).1,
    by simpa [copySum_translate] using G.copySum_mono fun i hi => (h i hi).2⟩

theorem isOpposite_copySum (h : ∀ i ∈ s, IsOpposite (x i) (y i)) : IsOpposite (G.copySum s x) (G.copySum s y) :=
  (G.copySum_coneAdd ..).trans ((G.copySum_congr h).trans (G.copySum_zero s))

end FontaineMazurTheory.Ground
