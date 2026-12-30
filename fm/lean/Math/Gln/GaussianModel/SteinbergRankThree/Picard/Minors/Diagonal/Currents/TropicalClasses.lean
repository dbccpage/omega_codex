import Gln.GaussianModel.SteinbergRankThree.Picard.Minors.Diagonal.Currents.LineDifferences

noncomputable section

namespace SteinbergRankThree.Picard.Minors

open Half Vertex Function Filter
open scoped NNReal

namespace Germ

variable [Datum] {ι κ α : Type} [Fintype ι] [Fintype κ] [dec : DecidableEq κ] (o : Germ ι) (M : Mesh ι) {f g : (ι → Hs) → ℝ} {a b : Pt ι → ℝ}

def cl (f : (ι → Hs) → ℝ) : o.R := Classical.epsilon (o.Has 0 fun z => (ℓ : ℝ≥0) ^ f z)

theorem has_cl (h : Trop f) : o.Has 0 (fun z => (ℓ : ℝ≥0) ^ f z) (o.cl f) :=
  let ⟨q, e, m, h⟩ := o.exists_piece (h.fine o.v); let ⟨_, h⟩ := h q.measurable; Classical.epsilon_spec ⟨_, h o rfl m⟩

theorem cl_eq {c} (h : o.Has 0 (fun z => (ℓ : ℝ≥0) ^ f z) c) : o.cl f = c := by
  have k : o.Has 0 (fun z => (ℓ : ℝ≥0) ^ f z) (o.cl f) := Classical.epsilon_spec ⟨_, h⟩
  simpa [sub_eq_zero] using prod_eq_zero (n := 1) (f := fun _ _ => 1) (fun _ => k) (fun _ => h) (fun _ => by is_fn) (by simp) (by simp)

theorem cl_congr (e : Set.EqOn f g o.v.star) : o.cl f = o.cl g := by
  unfold cl; congr 1; ext; constructor <;> exact (Has.congr · fun z m => by simp only [e m])

@[simp] theorem cl_zero : o.cl (fun _ => 0) = 0 := o.cl_eq (by simpa using Has.one)

theorem cl_add (h : Trop f) (k : Trop g) : o.cl (fun z => f z + g z) = o.cl f + o.cl g :=
  o.cl_eq (by simpa only [NNReal.rpow_add ell_pos.ne'] using (o.has_cl h).mul (o.has_cl k))

theorem cl_sub (h : Trop f) (k : Trop g) : o.cl (fun z => f z - g z) = o.cl f - o.cl g := by
  rw [eq_sub_iff_add_eq, ← o.cl_add (h.sub k) k]; simp

theorem cl_smul (h : Trop f) (q : ℚ) : o.cl (fun z => q * f z) = (q : ℝ) • o.cl f := by
  simpa using map_ratCast_smul (AddMonoidHom.mk' (fun q : ℚ => o.cl fun z => q * f z) fun q r => by
    simpa [add_mul] using o.cl_add (h.smul q) (h.smul r)) ℚ ℝ q 1

abbrev hat (x : Pt ι) : o.R := o.cl fun z => M.hat x (pos ∘ z)

theorem cl_sum (s : Finset (Pt ι)) (q : Pt ι → ℚ) : o.cl (fun z => ∑ x ∈ s, q x * M.hat x (pos ∘ z)) = ∑ x ∈ s, (q x : ℝ) • o.hat M x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x s _ k => simp only [Finset.sum_cons]; rw [o.cl_add ((M.isPiecewiseLinear₂ x).trop.smul _) (IsPiecewiseLinear.combination s q M.isPiecewiseLinear₂).trop, k, o.cl_smul (M.isPiecewiseLinear₂ x).trop]

def linear : (Pt ι → ℝ) →ₗ[ℝ] o.R := ∑ x ∈ M.around o.v, (LinearMap.proj x : (Pt ι → ℝ) →ₗ[ℝ] ℝ).smulRight (o.hat M x)

theorem linear_apply : o.linear M a = ∑ x ∈ M.around o.v, a x • o.hat M x := by simp [linear]

theorem linear_eq_cl (h : IsPiecewiseLinear a) (l : M.Linear a) : o.linear M a = o.cl fun z => a (pos ∘ z) := by
  choose q e using h.rational
  rw [o.cl_congr fun z m => l.eq_sum_around m]; simp only [linear_apply, e, cl_sum]

theorem linear_of_affine (h : a ∈ affines ι) : M.Linear a := by
  classical
  intro z; rw [M.finsum_cell]
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨i, a, -, rfl⟩ := h
    simp only [Pos.log]
    rw [Finset.sum_congr rfl fun x m => by rw [(x i).finsum_eq (S := (z i).finite.toFinset) fun u n => by simpa using (M.pos_of_hat (M.mem_cell.1 m) n).ne'],
      (z i).finsum_eq (S := (z i).finite.toFinset) (by simp)]
    simp only [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← M.coord z i u, M.finsum_cell, Finset.mul_sum]; simp only [mul_left_comm]
  | zero => simp
  | add _ _ _ _ a b => simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ← a, ← b]
  | smul c _ _ a => simp only [Pi.smul_apply, mul_smul_comm, ← Finset.smul_sum, ← a]

theorem linear_eq_zero (h : a ∈ affines ι) : o.linear M a = 0 := by
  refine (Submodule.span_le (p := LinearMap.ker (o.linear M))).2 ?_ h
  rintro _ ⟨i, a, n, rfl⟩
  choose q e using fun x : Pt ι => show ∃ q : ℚ, (x i).log a = q by
    obtain ⟨z, e⟩ := pos_surjective (x i); rw [← e, Pos.log_pos]; exact exists_rat_logb _
  have := prod_eq_zero (n := 1) (f := fun _ z => (z i).form a) (fun _ => o.has_cl (IsPiecewiseLinear.combination (M.around o.v) q M.isPiecewiseLinear₂).trop) (fun _ => .one)
    (fun _ => Hs.isFn_form (isFn_apply i) a) (by simp) fun z m => by
      simp only [← e, ← (linear_of_affine M (log_mem_affines i a)).eq_sum_around m]
      have := Bundles.rpow_logNorm (x := (z i).form a) (by simpa); unfold Bundles.lg at this; simp [this]
  simpa [linear_apply, e, cl_sum] using this

def kernel (F : (κ → Pt ι) → ℝ) : o.R :=
  ∑ x ∈ Fintype.piFinset fun _ => (M.finite o.v).toFinset, F x • ∏ k, o.cl fun z => M.hat (x k) (pos ∘ z)

theorem kernel_eq (F : (κ → Pt ι) → ℝ) : o.kernel M F = ∑ x ∈ Fintype.piFinset fun _ => M.around o.v, F x • ∏ k, o.hat M (x k) := rfl

variable (κ) in
@[simps] def kernelMap : ((κ → Pt ι) → ℝ) →ₗ[ℝ] o.R where
  toFun := o.kernel M
  map_add' _ _ := by simp [kernel, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [kernel, mul_smul, Finset.smul_sum]

theorem kernel_pure (a : κ → Pt ι → ℝ) : o.kernel M (fun x => ∏ k, a k (x k)) = ∏ k, o.linear M (a k) := by
  simp only [kernel_eq, linear_apply, Finset.prod_univ_sum, Finset.prod_smul]

theorem prod_hat {x : κ → Pt ι} (h : ¬M.Spans o.v x) : ∏ k, o.hat M (x k) = 0 := by
  let e := (Fintype.equivFin κ).symm
  rw [← e.prod_comp]
  simpa using prod_eq_zero (f := fun _ _ => 1) (fun i => o.has_cl (M.isPiecewiseLinear₂ (x (e i))).trop) (fun _ => .one) (fun _ => by is_fn) (by simp) fun z m =>
    ⟨fun _ => by simpa using NNReal.one_le_rpow one_lt_ell.le (M.nonneg ..), by
      by_contra! n; exact h ⟨_, m, fun k z => n (e.symm k) (by simp [z])⟩⟩

theorem smul_prod_hat {x : κ → Pt ι} {c d : ℝ} (h : M.Spans o.v x → c = d) : c • ∏ k, o.hat M (x k) = d • ∏ k, o.hat M (x k) := by
  by_cases s : M.Spans o.v x
  exacts [by rw [h s], by simp only [o.prod_hat M s, smul_zero]]

theorem kernel_null {F : (κ → Pt ι) → ℝ} (h : F ∈ M.null κ o.v) : o.kernel M F = 0 := by
  refine (Submodule.span_le (p := LinearMap.ker (o.kernelMap κ M))).2 (fun F h => ?_) h
  rw [SetLike.mem_coe, LinearMap.mem_ker, kernelMap_apply, kernel_eq]
  have same := fun d : DecidableEq κ => Subsingleton.elim d dec
  cases h with
  | apart h => exact Finset.sum_eq_zero fun x _ => by rw [o.smul_prod_hat M (h x), zero_smul]
  | perm F σ =>
    simp only [sub_smul, Finset.sum_sub_distrib, sub_eq_zero]
    exact .symm <| Finset.sum_equiv (σ.symm.arrowCongr (.refl _)) (fun x => by simpa using σ.surjective.forall) fun x _ => by rw [← Equiv.prod_comp σ]; rfl
  | @affine d _ k h =>
    obtain rfl := same d
    classical
    refine Finset.sum_cancels_of_partition_cancels (.ker fun x (j : {j // j ≠ k}) => x j) fun x m => ?_
    obtain ⟨a, l, e⟩ := h x
    rw [← zero_mul (∏ j ∈ {k}ᶜ, o.hat M (x j)), ← o.linear_eq_zero M l, linear_apply, Finset.sum_mul]
    symm; refine Finset.sum_nbij' (update x k) (· k) ?_ ?_ (by simp) ?_ fun y _ => ?_
    iterate 3 simp [Setoid.ker_def, funext_iff (α := {j // j ≠ k}), funext_iff (α := κ)] at m ⊢; grind
    rw [o.smul_prod_hat M (d := a y) (by convert e y), Fintype.prod_eq_mul_prod_compl k, smul_mul_assoc, update_self]
    congr 2; exact Finset.prod_congr rfl (by simp +contextual)

variable (ι) in
def fineMeshFilter : Filter (Mesh ι) := ⨅ a : {a // IsPiecewiseLinear a}, 𝓟 {M | M.Linear a.1}

instance : (fineMeshFilter ι).NeBot := by
  classical
  refine (hasBasis_iInf_principal_finite _).neBot_iff.2 fun {s} h => (exists_mesh (h.toFinset.image (↑)) (by simp +contextual)).imp fun M l => ?_
  exact Set.mem_iInter₂.2 fun a m => l _ (Finset.mem_image_of_mem _ (by simpa))

def Quadratic (f : (ι → Hs) → ℝ) (c : o.R) : Prop := ∀ᶠ M in fineMeshFilter ι, ∃ K : Pt ι → Pt ι → ℝ, (∀ y, M.Linear (K · y)) ∧ (∀ x, M.Linear (K x)) ∧
  (∀ z ∈ o.v.star, K (pos ∘ z) (pos ∘ z) = f z) ∧ o.kernel M (fun x : Fin 2 → _ => K (x 0) (x 1)) = c

theorem eventually_linear (h : IsPiecewiseLinear a) : ∀ᶠ M in fineMeshFilter ι, M.Linear a ∧ o.linear M a = o.cl fun z => a (pos ∘ z) :=
  mem_iInf_of_mem (Subtype.mk a h) fun M l => ⟨l, o.linear_eq_cl M h l⟩

namespace Quadratic

variable {o M} {c d : o.R}

private theorem linear_add (h : M.Linear a) (k : M.Linear b) : M.Linear fun z => a z + b z := fun z => by
  beta_reduce; rw [h z, k z, M.finsum_cell z fun x => a x + b x]; simp only [M.finsum_cell, mul_add, Finset.sum_add_distrib]

private theorem linear_mul (h : M.Linear a) (r : ℝ) : M.Linear fun z => r * a z := fun z => by
  beta_reduce; rw [h z]; simp only [mul_finsum, mul_left_comm]

theorem congr (h : o.Quadratic f c) (e : Set.EqOn f g o.v.star) : o.Quadratic g c :=
  h.mono fun _ ⟨K, l, r, h, k⟩ => ⟨K, l, r, fun z m => (h z m).trans (e m), k⟩

theorem zero : o.Quadratic 0 0 := .of_forall fun _ => ⟨0, by simp [Mesh.Linear, kernel]⟩

theorem add (h : o.Quadratic f c) (k : o.Quadratic g d) : o.Quadratic (f + g) (c + d) := by
  filter_upwards [h, k]; rintro M ⟨K, l, r, e, rfl⟩ ⟨K', l', r', e', rfl⟩
  exact ⟨K + K', fun _ => linear_add (l _) (l' _), fun _ => linear_add (r _) (r' _), by simp +contextual [e, e'], (o.kernelMap _ M).map_add ..⟩

theorem smul (h : o.Quadratic f c) (t : ℝ) : o.Quadratic (t • f) (t • c) := by
  filter_upwards [h]; rintro M ⟨K, l, r, e, rfl⟩
  exact ⟨t • K, fun _ => linear_mul (l _) t, fun _ => linear_mul (r _) t, by simp +contextual [e], (o.kernelMap _ M).map_smul t _⟩

theorem mul (h : ∀ᶠ M in fineMeshFilter ι, M.Linear a ∧ o.linear M a = c) (k : ∀ᶠ M in fineMeshFilter ι, M.Linear b ∧ o.linear M b = d) :
    o.Quadratic (fun z => a (pos ∘ z) * b (pos ∘ z)) (c * d) := by
  filter_upwards [h, k]; rintro M ⟨l, rfl⟩ ⟨r, rfl⟩
  exact ⟨(a · * b ·), fun y => by simpa only [mul_comm] using linear_mul l (b y), fun _ => linear_mul r _, by simp, by simpa using o.kernel_pure M ![a, b]⟩

theorem sum (s : Finset α) {f : α → _} {c : α → _} (h : ∀ i, o.Quadratic (f i) (c i)) : o.Quadratic (∑ i ∈ s, f i) (∑ i ∈ s, c i) :=
  Finset.sum_hom_rel zero fun i _ _ => (h i).add

theorem of_trop (h : Trop f) (k : Trop g) : o.Quadratic (fun z => f z * g z) (o.cl f * o.cl g) := by
  obtain ⟨R, r⟩ := o.v.exists_region
  obtain ⟨a, h, e⟩ := h R
  obtain ⟨b, k, d⟩ := k R
  rw [o.cl_congr fun z m => e z (r m), o.cl_congr fun z m => d z (r m)]
  exact (mul (o.eventually_linear h) (o.eventually_linear k)).congr fun z m => by simp only [e z (r m), d z (r m)]

theorem of_null (h : f ∈ o.v.nulls) : o.Quadratic f 0 := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a, l, b, k, e⟩ := h
    simpa using (mul (.of_forall fun M => ⟨linear_of_affine M l, o.linear_eq_zero M l⟩) (o.eventually_linear k)).congr fun z m => (e z m).symm
  | zero => exact zero
  | add _ _ _ _ a b => simpa using a.add b
  | smul c _ _ a => simpa using a.smul c

theorem eq_zero (h : o.Quadratic 0 c) : c = 0 := by
  obtain ⟨M, K, l, r, e, rfl⟩ := h.exists
  refine o.kernel_null M ((Submodule.smul_mem_iff _ (two_ne_zero' ℝ)).1 ?_)
  have : M.Relation o.v fun x : Fin 2 → _ => K (x 0) (x 1) + K (x 1) (x 0) := .apart fun x ⟨z, s, n⟩ =>
    M.polarise (v := fun _ : Unit => o.v) l r (pos_surjective.comp_left.forall.2 fun z s => e z (s ())) (fun _ => s) (n 0) (n 1)
  convert (M.null _ o.v).add_mem (Submodule.subset_span this) (Submodule.subset_span (.perm (fun x => K (x 0) (x 1)) (.swap 0 1))) using 1
  ext; simp [two_mul]

end Quadratic

theorem kernel_eq_mul {K : Pt ι → Pt ι → ℝ} (l : ∀ y, M.Linear (K · y)) (r : ∀ x, M.Linear (K x)) (h : Trop f) (k : Trop g)
    (e : (fun z => K (pos ∘ z) (pos ∘ z) - f z * g z) ∈ o.v.nulls) : o.kernel M (fun x : Fin 2 → _ => K (x 0) (x 1)) = o.cl f * o.cl g := by
  have s := Quadratic.sum (o := o) (M.around o.v ×ˢ M.around o.v) fun x => .smul (.of_trop (M.isPiecewiseLinear₂ x.1).trop (M.isPiecewiseLinear₂ x.2).trop) (K x.1 x.2)
  have := ((s.add (((Quadratic.of_null e).add (.of_trop h k)).smul (-1))).congr (g := 0) fun z m => by
    simp only [neg_one_smul, Pi.add_apply, Pi.neg_apply, sub_add_cancel, Pi.zero_apply, add_neg_eq_zero, Finset.sum_apply]
    rw [(l _).eq_sum_around m, Finset.sum_product]; refine Finset.sum_congr rfl fun x _ => ?_
    rw [(r _).eq_sum_around m, Finset.sum_mul]; exact Finset.sum_congr rfl fun y _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring).eq_zero
  rw [zero_add, neg_one_smul, add_neg_eq_zero] at this
  rw [← this, kernel_eq]; exact Finset.sum_equiv (finTwoArrowEquiv _) (by simp) (by simp)

end Germ

end SteinbergRankThree.Picard.Minors
