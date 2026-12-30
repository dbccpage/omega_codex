import Gln.GaussianModel.SteinbergForms.TrueCovers.StandardLFunction.TwistPair
import Gln.GaussianModel.SteinbergForms.TrueCovers.Infinity.CayleyOnFactor
import Gln.GaussianModel.FiniteCovers.CuspForms.UnitaryCharacters

noncomputable section
namespace SteinbergForms.Actual.Linear
open NumberField GaussianFoundations.Ideles ComplexConjugate Analysis.Standard Cayley
open MeasureTheory hiding integral
open Automorphic.Tate (psi)
open mixedEmbedding (mixedSpace)
open SteinbergForms.Statement (HasExponents)
open scoped Classical

variable [Rank] [rational : Fact (Module.finrank ℚ F = 1)]

def line : ℝ ≃ₐ[ℝ] mixedSpace F :=
  .ofBijective (Algebra.ofId ..) (Algebra.finrank_eq_one_iff_bijective_algebraMap.1 ((mixedEmbedding.finrank F).trans rational.1))

theorem line_apply (x) : line x = x • 1 := Algebra.algebraMap_eq_smul_one x

@[fun_prop] theorem continuous_line : Continuous line.symm := line.symm.toLinearMap.continuous_of_finiteDimensional

def toReal : Adele F →+* ℝ := line.symm.toRingHom.comp arch

def ofReal : ℝ →ₙ+* Adele F where
  toFun x := withArch (line x) 0
  map_zero' := Adele.ext (by simp) (by simp)
  map_add' _ _ := Adele.ext (by simp) (by simp)
  map_mul' _ _ := Adele.ext (by simp) (by simp)

@[simp] theorem line_toReal (z) : line (toReal z) = arch z := line.apply_symm_apply _
@[simp] theorem arch_ofReal (x) : arch (ofReal x) = line x := arch_withArch ..
@[simp] theorem ev_ofReal (v x) : ev v (ofReal x) = 0 := rfl

theorem psi_ofReal (x) : psi (ofReal x) = Real.fourierChar x := (Automorphic.Tate.psi_withArch _).trans <| by
  rw [line_apply, map_smul, ← map_one (mixedEmbedding F), Automorphic.Tate.tr_embedding, ← map_one (algebraMap ℚ F), Algebra.trace_algebraMap, rational.1]; simp

theorem inorm_unit {z : Idele F} (h : ∀ v, ‖ev v z.1‖ = 1) : inorm z = |toReal z.1| := by
  rw [inorm_eq, ← line_toReal, line_apply, mixedEmbedding.norm_smul, rational.1]; simp [h]

def corner : Corner n ℝ AdelicMatrices where
  emb := ⟨⟨(·.map ofReal), fun _ _ => Matrix.map_mul⟩, Matrix.map_zero _ (map_zero _), Matrix.map_add _ (map_add _)⟩
  mat := toReal.mapMatrix
  mat_emb A := Matrix.ext fun i j => line.injective ((line_toReal _).trans (arch_ofReal _))
  mul_emb x A := Matrix.ext fun i j => show ∑ k, x i k * ofReal (A k j) = ofReal (∑ k, toReal (x i k) * A k j) from
    Adele.ext (by simp) (by simp)
  continuous_emb := continuous_id.matrix_map (continuous_withArch (continuous_algebraMap ℝ _) continuous_const)
  continuous_mat := continuous_id.matrix_map (continuous_line.comp continuous_arch)

theorem corner_apply (A i j) : corner.emb A i j = ofReal (A i j) := rfl
theorem trace_corner (A) : (corner.emb A).trace = ofReal A.trace := (map_sum ofReal A.diag _).symm
theorem det_corner (x) : (corner.mat x).det = toReal x.det := (RingHom.map_det ..).symm

theorem ev_corner (v y) : ev v (det (corner.unit y)).1 = 1 := by
  rw [val_det, ← det_mat, Corner.val_unit, map_add, show mat v (corner.emb _) = 0 from rfl]; simp

variable {S : Finset (Place F)} {P Q : ℕ} {γ : Inf → ℂ} {φ : AdelicMatricesˣ → ℂ} {e : Fin n → ℂ} {s : ℂ}

def spread : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Inf :=
  ⟨⟨⟨fun A p => line (A p.1 p.2), fun _ _ => funext fun _ => map_add ..⟩, fun _ _ => funext fun _ => map_smul line ..⟩,
    continuous_pi fun _ => (continuous_algebraMap ℝ _).comp (continuous_id.matrix_elem ..)⟩

theorem deep_corner (γ x A) : deep S P γ (x + corner.emb A) = deep S P 1 x * γ (infinite (x - 1) + spread A) := by
  have a : x - 1 + corner.emb A ∈ lattice S P ↔ x - 1 ∈ lattice S P := lattice_congr (by simp [corner_apply])
  have b : infinite (corner.emb A) = spread A := funext fun _ => arch_ofReal _
  have c (r z) : ofReal r * withArch 0 z = 0 := Adele.ext (by simp) (by simp)
  simp only [test, base, add_sub_right_comm, a, map_add, b, Matrix.trace_add, trace_corner, add_mul, c, add_zero, Pi.one_apply]
  split <;> ring

theorem cayleyAt_deep : cayleyAt corner.emb (deep S P γ) = deep S P (cayleyAt spread γ) := funext fun x => by
  have := deep_corner (S := S) (P := P) (cayleyAt spread γ) x 0
  simp only [map_zero, add_zero] at this
  simp only [this, cayleyAt, deep_corner, cayley_const_mul]

def gather (u : Inf) : Matrix (Fin n) (Fin n) ℝ := .of (fun i j => line.symm (u (i, j))) + 1

theorem continuous_gather : Continuous gather := .add_const (continuous_matrix fun i j => continuous_line.comp (continuous_apply (i, j))) _

theorem gather_infinite (x) : gather (infinite (x - 1)) = corner.mat x := by
  rw [show gather _ = corner.mat (x - 1) + 1 from rfl, map_sub, map_one, sub_add_cancel]

theorem mem_gather {x} (z : deep S P γ x ≠ 0) : corner.mat x ∈ gather '' tsupport γ :=
  ⟨_, subset_tsupport _ (ite_ne_right_iff.1 (left_ne_zero_of_mul z)).2, gather_infinite x⟩

structure IsCap (γ : Inf → ℂ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) γ
  compact : HasCompactSupport γ
  pos : ∀ A ∈ gather '' tsupport γ, 0 < A.det

namespace IsCap
variable (h : IsCap γ)
include h

theorem next : IsCap (cayleyAt spread γ) := ⟨contDiff_cayleyAt spread h.1, h.2.of_isClosed_subset (isClosed_tsupport _) (tsupport_cayleyAt spread),
  fun A m => h.3 A (Set.image_mono (tsupport_cayleyAt spread) m)⟩

theorem schwartz : ∃ g : SchwartzMap Inf ℂ, ∀ u, γ u = g u := ⟨h.2.toSchwartzMap h.1, fun _ => rfl⟩

open scoped Matrix.Norms.Operator in
theorem bump : corner.IsBump (deep S P γ) :=
  ⟨fun x => by simp only [deep_corner]; exact contDiff_const.mul (h.1.comp (contDiff_const.add (ContinuousLinearMap.contDiff (E := Matrix (Fin n) (Fin n) ℝ) spread))),
    _, h.2.image continuous_gather, fun A m => A.isUnit_iff_isUnit_det.2 (h.3 A m).ne'.isUnit, fun _ => mem_gather⟩

variable (l : IsLevel S P Q)
include l

theorem size_det {g} (c : g ∈ core S) (z : deep S P γ g ≠ 0) : size g = (corner.mat g).det :=
  (inorm_unit (l.units (z := det g) (fun _ => norm_core c) (l.near z)).1).trans (by rw [val_det, ← det_corner, abs_of_pos (h.3 _ (mem_gather z))])

theorem entire {α x} (f : IsForm S α φ) (ne : ∫ g in core S, term (deep S P γ) (fun g => φ (x * g)) s g ≠ 0) :
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ ∀ s : ℂ, 1 < s.re → L s = euler S α s := by
  refine exists_entire (σ := n + 1) (fun _ => differentiableAt_euler f.norm) (by positivity) fun z => ?_
  let β (u) := γ u * Complex.exp (Real.log (gather u).det * (s - z))
  have smooth : ContDiff ℝ (⊤ : ℕ∞) fun u => (gather u).det := by
    simp only [Matrix.det_apply']
    exact .sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ =>
      (line.symm.toLinearMap.toContinuousLinearMap.contDiff.comp (contDiff_apply ℝ _ (σ i, i))).add contDiff_const)
  have k : IsCap β := ⟨contDiff_iff_contDiffAt.2 fun u => (em (u ∈ tsupport γ)).elim
    (fun m => h.1.contDiffAt.mul ((Complex.ofRealCLM.contDiff.comp_contDiffAt u (smooth.contDiffAt.log (h.3 _ ⟨u, m, rfl⟩).ne')).mul contDiffAt_const).cexp)
    fun m => (contDiffAt_const (c := 0)).congr_of_eventuallyEq ((notMem_tsupport_iff_eventuallyEq.1 m).mono fun _ e => mul_eq_zero_of_left e _),
      h.2.mul_right, fun A m => h.3 A (Set.image_mono tsupport_mul_subset_left m)⟩
  have b := l.balanced k.schwartz
  have o := (isOpen_core S).measurableSet
  refine ⟨_, fun s => ∫ g in core S, term (deep S P β) (fun g => φ (x * g)) s g, differentiable_zeta f.1 b x, ?_, Eq.trans_ne (setIntegral_congr_fun o fun g c => ?_) ne,
    fun s p => (zeta_eq f.1 b x p).trans (f.euler_direct p x b.1 l.usual)⟩
  · obtain ⟨r, p, le⟩ := (k.2.image continuous_gather).exists_forall_le' continuous_id.matrix_det.continuousOn k.3
    have zero (s) : ∀ g ∈ (core S : Set AdelicMatricesˣ) \ (core S ∩ size ⁻¹' .Ici r), term (deep S P β) (fun g => φ (x * g)) s g = 0 := fun g i =>
      mul_eq_zero_of_left (not_not.1 fun t => i.2 ⟨i.1, (le _ (mem_gather t)).trans (k.size_det l i.1 t).ge⟩) _
    simp only [fun s => setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume) o Set.inter_subset_left (zero s)]
    exact (f.direct b.1 x).entire (o.inter (continuous_size.measurable measurableSet_Ici)) p fun _ => And.right
  have : deep S P β g = deep S P γ g * Complex.exp (Real.log (corner.mat g).det * (s - z)) := by
    simp only [test, base, β, gather_infinite]; split <;> ring
  rw [term, this, mul_assoc]
  refine mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun t => ?_)
  rw [← h.size_det l c t, Complex.ofReal_log (size_pos g).le, ← Complex.cpow_def_of_ne_zero (mod_cast (size_pos g).ne'), mul_left_comm,
    ← Complex.cpow_add _ _ (mod_cast (size_pos g).ne'), ← add_assoc, sub_add_cancel]

theorem transform_next (ξ) : transform (deep S P (cayleyAt spread γ)) ξ = (-(2 * Real.pi * Complex.I)) ^ n * toReal ξ.det * transform (deep S P γ) ξ := by
  have i {γ} (h : IsCap γ) : Integrable fun x => deep S P γ x * psi (x * ξ).trace := coords.symm.toHomeomorph.measurableEmbedding.integrable_map_iff.2 <| by
    simpa only [sub_zero] using! Automorphic.Tate.Rapid.integrable ((l.balanced h.schwartz).1.rapid.shift 0 (continuous_mul_const ξ).matrix_trace)
  rw [← cayleyAt_deep, ← det_corner, ← inc_real (Matrix.det _)]
  refine corner.transform_cayleyAt (E := fun x => psi (x * ξ).trace) h.bump (fun x A => ?_) (i h) (cayleyAt_deep ▸ i h.next)
  rw [add_mul, Matrix.trace_add, Automorphic.Tate.coe_psi_add, Matrix.trace_mul_comm (corner.emb A), corner.mul_emb, trace_corner, psi_ofReal, Real.fourierChar_apply,
    Matrix.trace_mul_comm A]
  congr 2; simp; ring

theorem direct (f : IsBounded φ) (k : HasExponents corner.emb φ e) (x) (big : n + 1 < s.re) :
    ∫ g in core S, term (deep S P (cayleyAt spread γ)) (fun g => φ (x * g)) (s + 1) g = (∏ i, -(s + e i)) * ∫ g in core S, term (deep S P γ) (fun g => φ (x * g)) s g := by
  have o := (isOpen_core S).measurableSet
  replace k : HasExponents corner.emb (fun g => φ (x * g)) e := corner.hasExponents_iff.2 fun g => by
    exact (corner.hasExponents_iff.1 k (x * g)).congr (.of_forall fun A => by simp only [SteinbergForms.Statement.around, mul_assoc])
  replace k := corner.twist (χ := fun g => (size g : ℂ) ^ (s + m / 2)) k (shifts_norm (s + m / 2)) fun g y => by
    rw [map_mul, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (size_pos _).le (size_pos _).le,
      show size (corner.unit y) = _ from inorm_unit fun v => by rw [ev_corner, norm_one], val_det, ← det_corner]
    simp
  have same : Set.EqOn (term (deep S P (cayleyAt spread γ)) (fun g => φ (x * g)) (s + 1))
      (fun g => cayleyAt corner.emb (deep S P γ) g.1 * (inc (corner.mat g).det * (φ (x * g) * (size g : ℂ) ^ (s + m / 2)))) (core S) := fun g c => by
    rw [cayleyAt_deep]
    refine mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun z => ?_)
    rw [← h.next.size_det l c z, inc_real, add_right_comm, Complex.cpow_add _ 1 (mod_cast (size_pos g).ne'), Complex.cpow_one]; ring
  rw [setIntegral_congr_fun o same, corner.integral_cayleyAt o (fun y => mem_core.2 fun v _ => ?_) h.bump k
    ((f.direct (l.balanced h.schwartz).1 x).integrable big).integrableOn
    (((f.direct (l.balanced h.next.schwartz).1 x).integrable (big.trans (by simp))).integrableOn.congr_fun same o)]
  · exact congrArg (· * _) (Finset.prod_congr rfl fun i _ => by push_cast; ring)
  rw [show comp v (corner.unit y) = 1 from Units.ext (by rw [val_comp, Corner.val_unit, map_add, show mat v (corner.emb _) = 0 from rfl]; simp)]
  exact one_mem _

theorem dual : ∃ c ≠ (0 : ℂ), ∀ φ s, ∫ g in core S, term (transform (deep S P (cayleyAt spread (cayleyAt spread γ)))) φ s g =
    c * ∫ g in core S, term (transform (deep S P γ)) φ (s + 2) g := by
  obtain ⟨a, far⟩ := l.exists_far
  have ne := Complex.ofReal_ne_zero.2 ((diag a).isUnit.map toReal).ne_zero
  refine ⟨((-(2 * Real.pi * Complex.I)) ^ n / toReal (diag a).1) ^ 2, pow_ne_zero _ (div_ne_zero (by simp) ne),
    fun φ s => .trans (setIntegral_congr_fun (isOpen_core S).measurableSet fun g c => ?_) (integral_const_mul ..)⟩
  rw [term, term, h.next.transform_next l, h.transform_next l]
  by_cases z : transform (deep S P γ) g = 0
  · simp only [z, mul_zero, zero_mul]
  have := congr($(inorm_unit (far γ g c z).1) ^ 2)
  rw [map_mul, inorm_diag, one_mul, sq_abs, Units.val_mul, map_mul, val_det] at this
  rw [add_right_comm, Complex.cpow_add _ 2 (mod_cast (size_pos g).ne'), Complex.cpow_two, ← Complex.ofReal_pow, show size g ^ 2 = _ from this,
    Complex.ofReal_pow, Complex.ofReal_mul]
  field_simp

open FiniteCoverTheory.Forms Automorphic.Standard in
theorem steps {α x} (f : IsForm S α φ) (k : HasExponents corner.emb φ e) (ne : ∫ g in core S, term (deep S P γ) (fun g => φ (x * g)) (n + 2) g ≠ 0)
    {L : ℂ → ℂ} (d : Differentiable ℂ L) (val : ∀ s : ℂ, n + 1 < s.re → L s = Analysis.Standard.euler S α s) : Steps L (stepPoly (Finset.univ.val.map (-e ·))) := by
  have b := l.balanced h.schwartz
  have b' := l.balanced h.next.next.schwartz
  have Z := differentiable_zeta f.1 b x
  have Z' := differentiable_zeta f.1 b' x
  have M := differentiable_mirror d
  have big : n + 1 < (n + 2 : ℂ).re := by simp
  obtain ⟨c, z, dual⟩ := h.dual l
  have A := eq_of_large (a := fun s => zeta (deep S P (cayleyAt spread (cayleyAt spread γ))) φ x (s + 1 + 1) * L s)
    (b := fun s => (stepPoly (Finset.univ.val.map (-e ·))).eval (s + 1 + 1) * (zeta (deep S P γ) φ x s * L (s + 1 + 1))) (by fun_prop) (by fun_prop) (σ := n + 1) fun s p => by
      have q : n + 1 < (s + 1).re := p.trans (by simp)
      have r : n + 1 < (s + 1 + 1).re := q.trans (by simp)
      have : (stepPoly (Finset.univ.val.map (-e ·))).eval (s + 1 + 1) = (∏ i, -(s + 1 + e i)) * ∏ i, -(s + e i) := by
        rw [stepPoly, Multiset.map_map, Finset.prod_map_val, Polynomial.eval_prod, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => by simp; ring
      rw [zeta_eq f.1 b' x r, zeta_eq f.1 b x p, f.euler_direct r x b'.1 l.usual, f.euler_direct p x b.1 l.usual, h.next.direct l f.1 k x q, h.direct l f.1 k x p,
        val _ p, val _ r, this]
      ring
  have B := eq_of_large (a := fun s => zeta (deep S P (cayleyAt spread (cayleyAt spread γ))) φ x (1 - s) * mirror L (1 - (s + 2)))
    (b := fun s => c * (zeta (deep S P γ) φ x (1 - (s + 2)) * mirror L (1 - s))) (by fun_prop) (by fun_prop) (σ := n + 1) fun s p => by
      have r : n + 1 < (s + 2).re := p.trans (by simp)
      have e {s : ℂ} (p : n + 1 < s.re) : mirror L (1 - s) = Analysis.Standard.euler S α⁻¹ s := by
        simp only [mirror, map_sub, map_one, sub_sub_cancel]
        rw [val (conj s) p, ← euler_inv f.norm, Complex.conj_conj]
      rw [zeta_one_sub f.1 b' x p, zeta_one_sub f.1 b x r, f.euler_dual p x b'.1 (l.usual.transform l.different),
        f.euler_dual r x b.1 (l.usual.transform l.different), dual, e p, e r]
      ring
  have E : Entire (zeta (deep S P γ) φ x) := ⟨Z, n + 2, by
    rw [zeta_eq f.1 b x big, f.euler_direct big x b.1 l.usual]; exact mul_ne_zero (Complex.exp_ne_zero _) ne⟩
  refine .of_const ⟨d, _, (val _ big).trans_ne (Complex.exp_ne_zero _)⟩ (monic_stepPoly _) z ?_
  simp only [← sub_eq_zero (a := _ * c)]
  refine E.shift.cancel (by fun_prop) fun s => ?_
  have a := A (s - 2)
  have b := B (1 - s)
  rw [show s - 2 + 1 + 1 = s by ring] at a
  rw [sub_sub_cancel, show 1 - (1 - s + 2) = s - 2 by ring] at b
  linear_combination mirror L (s - 2) * a - L (s - 2) * b

end IsCap

open FiniteCoverTheory.Forms SteinbergRankThree.Statement in
theorem IsForm.steps {α x} (f : IsForm S α φ) (ne : φ x ≠ 0) (k : HasExponents corner.emb φ e) : ∃ δ > 0, ∀ {P Q χ}, IsLevel S P Q →
    (∀ v ∈ S, ‖(Q : v.adicCompletion F)‖ < δ) → (∀ v ∉ S, charAt v χ ≠ 0) → IsDeep P χ → ∃ L, Steps L (stepPoly (Finset.univ.val.map (-e ·))) ∧
      ∀ s : ℂ, 1 < s.re → L s = Analysis.Standard.euler S (fun v i => charAt v χ * α v i) s := by
  refine (f.exists_deep ne).imp fun δ narrow => ⟨narrow.1, fun {P Q χ} l small u high => ?_⟩
  obtain ⟨r, p, pos⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    ((continuous_gather.matrix_det.tendsto' 0 1 (by simpa using congr(($(gather_infinite 1)).det))).eventually_const_lt one_pos)
  let γ : ContDiffBump (0 : Inf) := ⟨_, _, half_pos p, half_lt_self p⟩
  have cap {γ' : Inf → ℝ} (c : ContDiff ℝ (⊤ : ℕ∞) γ') (e : ∀ u, γ u = 0 → γ' u = 0) : IsCap (γ' ·) :=
    have le : Function.support (fun u => (γ' u : ℂ)) ⊆ Function.support γ := fun u => mt fun z => Complex.ofReal_eq_zero.2 (e u z)
    ⟨Complex.ofRealCLM.contDiff.comp c, γ.hasCompactSupport.mono le, Set.forall_mem_image.2 fun _ m => pos (γ.tsupport_eq.subset (closure_mono le m))⟩
  obtain ⟨t, -, ne⟩ := narrow.2 l small u high γ (cap γ.contDiff fun _ => id).schwartz (fun _ => γ.nonneg)
    (γ.one_of_mem_closedBall (Metric.mem_closedBall_self γ.rIn_pos.le))
  replace cap := cap ((contDiff_gauss (t := t)).mul γ.contDiff) fun _ => mul_eq_zero_of_right _
  obtain ⟨L, d, val⟩ := cap.entire l (f.twist u) ne
  refine ⟨L, cap.steps l (f.twist u) ?_ ne d fun s p => val s ((le_add_of_nonneg_left n.cast_nonneg).trans_lt p), val⟩
  simpa only [add_zero] using corner.twist (χ := fun g => GaussianFoundations.HeckeCharacters₂.pull χ (det g)) k shifts_one fun g y => by
    rw [map_mul, map_mul, Circle.coe_mul, high (det (corner.unit y)) 0 (fun v => by rw [ev_corner, norm_one])]
    · simp
    all_goals intro v; simp only [map_sub, ev_corner, map_one, map_zero, sub_self, norm_zero, norm_nonneg]

end SteinbergForms.Actual.Linear
