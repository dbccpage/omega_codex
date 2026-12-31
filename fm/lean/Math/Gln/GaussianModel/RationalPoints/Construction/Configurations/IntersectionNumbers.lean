import Gln.GaussianModel.RationalPoints.Construction.Configurations.Defs

noncomputable section
namespace GaussianFoundations.Points.Construction.WeightedConfiguration
open Finset Zeros.Spectrum DeterminantCycleExpansion
open Zeros (Spectrum)
open Rules (mass comass)
open scoped RealInnerProductSpace
variable {Z : Flow} {S : Spectrum Z} {I : Type*} [DecidableEq I] {t : Finset I} {i j : I} (g : WeightedConfiguration S I) (s : Finset I) (x v y : I → S.N)

theorem classOf_adj (f : Z → ℝ) : S.classOf (Z.adj f) = star (S.classOf f) := by
  by_cases h : S.cls f ∈ S.finiteClasses
  · have val {f} (h : S.cls f ∈ S.finiteClasses) : (S.classOf f).val = S.cls f := congrArg N.val (dite_eq_left h)
    exact N.ext (by rw [N.val_star, val h, val (by simpa using star_mem h), cls_adj])
  · simp [classOf, star_mem_iff, h]

theorem star_mat (i j) : star (g.mat s i j) = g.mat s j i := by
  rcases eq_or_ne i j with rfl | n
  · simp [mat]
  · simp [mat, n, n.symm, ← g.adj i j, classOf_adj]

theorem inr_mixed : (g.mixed s x v : Unitization ℝ S.N) = -∑ j ∈ s, ∑ i ∈ s, (star (x j) : S.N) * cof (trace S) s (g.mat s) j i * (v i : S.N) := by
  have fst := map_sum (ι := I) (Unitization.fstHom ℝ S.N)
  have snd := map_sum (ι := I) (Unitization.sndHom ℝ ℝ S.N)
  simp only [Unitization.fstHom_apply, Unitization.sndHom_apply] at fst snd
  ext1 <;> simp [mixed, fst, snd]

@[simp] theorem star_mixed : star (g.mixed s x v) = g.mixed s v x := by
  apply Unitization.inr_injective (R := ℝ)
  rw [Unitization.inr_star, inr_mixed, inr_mixed, sum_comm]
  simp +contextual [star_cof _ (g.star_mat s), mul_assoc]

theorem mixed_mul (a : S.N) : g.mixed s x (Probe.mul v a) = g.mixed s x v * a :=
  Unitization.inr_injective (R := ℝ) (by simp [inr_mixed, sum_mul, mul_assoc])

theorem mixed_add : g.mixed s x (v + y) = g.mixed s x v + g.mixed s x y :=
  Unitization.inr_injective (R := ℝ) (by simp [inr_mixed, mul_add, sum_add_distrib, add_comm])

theorem τ_mixed_comm : N.τ (g.mixed s x v) = N.τ (g.mixed s v x) := by rw [← N.τ_star, star_mixed]

theorem der_outer : der (trace S) s (g.mat s) (outer v x) = -N.τ (g.mixed s x v) := by
  rw [← trace_inr, inr_mixed, der_eq, sum_comm]
  simp only [map_neg, neg_neg, map_sum, outer, Unitization.inr_mul, mul_assoc, (trace S).comm (v _)]

theorem degree_apply : g.degree s x = -der (trace S) s (g.mat s) (outer x x) := rfl
theorem chi_apply : g.chi s x v = der₂ (trace S) s (g.mat s) (outer x x) (outer v v) := rfl
theorem chern_apply : g.chern s x = g.degree s x / g.rank s := inv_mul_eq_div ..
theorem degree_eq : g.degree s x = N.τ (g.mixed s x x) := by rw [degree_apply, der_outer, neg_neg]

theorem bil_degree : (g.degree s).bil x v = N.τ (g.mixed s x v) := by
  simp only [Form.bil_eq, degree_eq, mixed_add, map_add, g.τ_mixed_comm s (x + v), g.τ_mixed_comm s v x]; ring

theorem inner_mixed (a : S.N) : ⟪g.mixed s x v, a⟫ = (g.degree s).bil (Probe.mul x a) v := by
  rw [Form.bil_comm, bil_degree, mixed_mul, N.inner_eq, star_mixed]

theorem inner_kappa (a : S.N) : ⟪g.kappa s x v, a⟫ = (g.chern s).bil (Probe.mul x a) v := by simp [kappa, chern, real_inner_smul_left, inner_mixed]
theorem chi_comm : g.chi s x v = g.chi s v x := der₂_comm ..

section
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [ShiftRightModule S E] [FiniteDimensional ℝ E] (f : ShiftEquivariantMap E (I → S.N)) (x v : E)

theorem kappa_degree : (Form.comap f (g.degree s)).kappa x v = g.mixed s (f x) (f v) := ext_inner_right ℝ (by simp [Form.inner_kappa, inner_mixed])
theorem kappa_chern : (Form.comap f (g.chern s)).kappa x v = g.kappa s (f x) (f v) := ext_inner_right ℝ (by simp [Form.inner_kappa, inner_kappa])

theorem error_eq : g.error s (f x) (f v) = g.chi s (f x) (f v) / g.rank s - (Form.comap f (g.chern s)).ch x v := by
  rw [Form.chernForm_apply, kappa_chern]; rfl

end

theorem insertNone_eq : s.insertNone = insert none (s.map .some) := by ext (_ | _) <;> simp

section
variable (x : I → Z → ℝ) (a : ℝ)

@[simp] theorem mat_some_some : (g.extend s x a).mat s.insertNone (some i) (some j) = g.mat s i j := by
  simp only [mat, sum_insertNone]; simp [extend, add_comm (g.w i)]

@[simp] theorem mat_none_none : (g.extend s x a).mat s.insertNone none none = a • 1 := by simp [mat, extend, Rules.mass_adj]
@[simp] theorem mat_some_none : (g.extend s x a).mat s.insertNone (some i) none = S.classOf (x i) := by simp [mat, extend]
@[simp] theorem mat_none_some : (g.extend s x a).mat s.insertNone none (some i) = (star (S.classOf (x i)) : S.N) := by simp [mat, extend, classOf_adj]

theorem rank_extend : (g.extend s x a).rank s.insertNone = a * g.rank s + g.degree s (S.classOf ∘ x) := by
  rw [rank, congrArg (det _) (insertNone_eq s), det_insert _ (by simp), det_map, der_map, degree_apply]
  unfold outer; simp [(trace S).one, rank, sub_eq_add_neg]

theorem degree_extend (v : I → S.N) (φ : S.N) : (g.extend s x a).degree s.insertNone (Option.elim' φ v) =
    a * g.degree s v + g.chi s (S.classOf ∘ x) v - (2 * ⟪g.mixed s (S.classOf ∘ x) v, φ⟫ + g.rank s * ‖φ‖ ^ 2) := by
  have h := g.der_outer s v (Probe.mul (S.classOf ∘ x) φ)
  have k := g.der_outer s (Probe.mul (S.classOf ∘ x) φ) v
  rw [τ_mixed_comm] at h
  rw [degree_apply, congrArg (der _) (insertNone_eq s), der_insert _ (by simp), chi_comm, chi_apply, degree_apply, inner_mixed, bil_degree, N.norm_sq,
    N.τ_comm, ← trace_inr (φ * _)]
  unfold outer at h k ⊢
  simp [det_map, der_map, der₂_map, (trace S).one, rank, mul_assoc] at h k ⊢
  rw [h, k]; ring

end

structure Apart (t : Finset I) : Prop where
  disjoint : Disjoint s t
  zero : ∀ i ∈ s, ∀ j ∈ t, g.ψ i j = 0

variable {g s}

namespace Apart
variable (h : g.Apart s t)
include h

omit [DecidableEq I] in
theorem symm : g.Apart t s := ⟨h.1.symm, fun i a j b => by simp [← g.adj j i, h.2 j b i a]⟩

theorem blocks (u) : ∀ i ∈ s, ∀ j ∈ t, g.mat u i j = 0 ∧ g.mat u j i = 0 := fun i a j b => by
  have n := disjoint_iff_ne.1 h.1 i a j b
  simp [mat, n, n.symm, h.2 i a j b, h.symm.2 j b i a]

theorem left : ∀ i ∈ s, ∀ j ∈ s, g.mat (s ∪ t) i j = g.mat s i j := fun i a _ _ => by
  rw [mat, sum_union h.1, sum_eq_zero (s := t) (by simp +contextual [h.2 i a]), add_zero, mat]
theorem right : ∀ i ∈ t, ∀ j ∈ t, g.mat (s ∪ t) i j = g.mat t i j := union_comm s t ▸ h.symm.left

theorem rank_eq : g.rank (s ∪ t) = g.rank s * g.rank t := by
  rw [rank, det_union _ h.1 fun i a j b => (h.blocks _ j b i a).2, det_congr _ h.left, det_congr _ h.right]; rfl

theorem degree_eq : g.degree (s ∪ t) = g.rank t • g.degree s + g.rank s • g.degree t := by
  ext x
  rw [degree_apply, der_union _ h.1 (h.blocks _), det_congr _ h.left, det_congr _ h.right, der_congr _ h.left fun _ _ _ _ => rfl,
    der_congr _ h.right fun _ _ _ _ => rfl]
  simp [degree_apply, rank]; ring

theorem mixed_eq (x v) : g.mixed (s ∪ t) x v = g.rank t • g.mixed s x v + g.rank s • g.mixed t x v :=
  ext_inner_right ℝ (by simp [inner_add_left, real_inner_smul_left, inner_mixed, h.degree_eq])

theorem cross_eq (x v) : cross (trace S) s t (g.mat (s ∪ t)) (outer x x) (outer v v) = ⟪g.mixed s x v, g.mixed t x v⟫ := by
  rw [N.inner_eq, star_mixed, ← trace_inr, Unitization.inr_mul, inr_mixed, inr_mixed, neg_mul_neg, sum_comm, sum_comm (s := t), sum_mul, map_sum]
  refine sum_congr rfl fun i a => ?_
  simp only [mul_sum, map_sum]
  simp only [sum_mul, map_sum]
  refine sum_congr rfl fun j b => sum_congr rfl fun k c => sum_congr rfl fun l d => ?_
  rw [cof_congr _ (fun i m _ => h.left i m) d a, cof_congr _ (fun i m _ => h.right i m) c b]
  rw [mul_assoc _ (x i : Unitization ℝ S.N), (trace S).comm (_ * cof _ s _ l i)]
  simp only [outer, Unitization.inr_mul, mul_assoc]

theorem chi_eq (x v) : g.chi (s ∪ t) x v = g.rank t * g.chi s x v + g.rank s * g.chi t x v +
    (g.degree s x * g.degree t v + g.degree t x * g.degree s v - 2 * ⟪g.mixed s x v, g.mixed t x v⟫) := by
  rw [chi_apply, der₂_union _ h.1 (h.blocks _), h.cross_eq, union_comm, h.symm.cross_eq, union_comm, real_inner_comm]
  simp only [det_congr _ h.left, det_congr _ h.right, fun N => der_congr (N := N) (trace S) h.left fun _ _ _ _ => rfl,
    fun N => der_congr (N := N) (trace S) h.right fun _ _ _ _ => rfl, der₂_congr _ h.left, der₂_congr _ h.right, degree_apply, chi_apply, rank]
  ring

variable (p : g.rank s ≠ 0) (q : g.rank t ≠ 0)
include p q

theorem chern_eq : g.chern (s ∪ t) = g.chern s + g.chern t := by simp only [chern, h.degree_eq, h.rank_eq]; match_scalars <;> field_simp

theorem kappa_eq (x v) : g.kappa (s ∪ t) x v = g.kappa s x v + g.kappa t x v := by
  simp only [kappa, h.mixed_eq, h.rank_eq]; match_scalars <;> field_simp

theorem error_eq (x v) : g.error (s ∪ t) x v = g.error s x v + g.error t x v := by
  simp only [error, h.chern_eq p q, h.kappa_eq p q, norm_add_sq_real, Form.add_apply, h.chi_eq, h.rank_eq]
  simp only [chern_apply, kappa, real_inner_smul_left, real_inner_smul_right]
  field_simp; ring

end Apart

variable (g)

@[simp] theorem rank_empty : g.rank ∅ = 1 := det_empty ..
@[simp] theorem degree_empty : g.degree ∅ = 0 := by ext; simp [degree_apply]
@[simp] theorem chern_empty : g.chern ∅ = 0 := by simp [chern]
@[simp] theorem chi_empty : g.chi ∅ x = 0 := rfl
@[simp] theorem error_empty : g.error ∅ x v = 0 := by simp [error, kappa, mixed]
@[simp] theorem rank_singleton : g.rank {i} = g.w i := by simpa [mat, g.self, (trace S).one] using! det_insert (trace S) (notMem_empty i) (g.mat {i})

@[simp] theorem cof_singleton (M) : cof (trace S) {i} M i i = 1 := by simpa using cof_self (trace S) (notMem_empty i) M
@[simp] theorem mixed_singleton : g.mixed {i} x v = -(star (x i) * v i) := by simp [mixed]
@[simp] theorem degree_singleton : g.degree {i} x = -‖x i‖ ^ 2 := by simp [degree_eq, N.norm_sq]
@[simp] theorem chi_singleton : g.chi {i} x = 0 := by ext; simp [chi_apply, der₂]

variable {g}

theorem numbers_congr {g' : WeightedConfiguration S I} (e : ∀ i ∈ s, ∀ j ∈ s, g'.ψ i j = g.ψ i j) (w : ∀ j ∈ s, g'.w j = g.w j) :
    g'.rank s = g.rank s ∧ g'.degree s = g.degree s ∧ g'.mixed s = g.mixed s ∧ g'.chi s = g.chi s := by
  have h : ∀ i ∈ s, ∀ j ∈ s, g'.mat s i j = g.mat s i j := by simp +contextual [mat, e, w]
  have d : g'.degree s = g.degree s := Form.ext fun _ => congrArg Neg.neg (der_congr _ h (by simp))
  exact ⟨det_congr _ h, d, funext₂ fun _ _ => ext_inner_right ℝ (by simp [inner_mixed, d]), funext fun _ => Form.ext fun _ => der₂_congr _ h ..⟩

theorem sub_width {g' : WeightedConfiguration S I} (n : i ∉ s) (z : ∀ j ∈ s, g.ψ i j = 0) (e : g'.ψ = g.ψ) (w : ∀ j ∈ s, g'.w j = g.w j) :
    g.rank (insert i s) - g'.rank (insert i s) = (g.w i - g'.w i) * g.rank s ∧
    g.degree (insert i s) - g'.degree (insert i s) = (g.w i - g'.w i) • g.degree s ∧
    ∀ x, g.chi (insert i s) x - g'.chi (insert i s) x = (g.w i - g'.w i) • g.chi s x := by
  have h : g.Apart {i} s := ⟨by simpa, by simpa⟩
  have k : g'.Apart {i} s := ⟨h.1, e ▸ h.2⟩
  have q := numbers_congr (by simp [e]) w
  simp only [insert_eq, Form.ext_iff, Form.sub_apply, h.rank_eq, k.rank_eq, h.degree_eq, k.degree_eq, h.chi_eq, k.chi_eq, q]
  simp [sub_mul]

end GaussianFoundations.Points.Construction.WeightedConfiguration
