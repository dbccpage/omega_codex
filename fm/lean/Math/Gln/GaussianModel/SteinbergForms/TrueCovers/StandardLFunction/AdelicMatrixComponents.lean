import Gln.GaussianModel.SteinbergForms.TrueCovers.StandardLFunction.HaarPoissonSummation
import Gln.GaussianModel.SteinbergForms.Automorphic.StandardLFunction.Tamagawa
import Gln.GaussianModel.Ramanujan.BaseChange.KuznetsovComparison.AdeleTruncation

noncomputable section
namespace SteinbergForms.Actual.Linear
open NumberField GaussianFoundations.Ideles Filter Topology
open RamanujanBound.Change.Compare (trunc)
open scoped Classical
export Analysis.Standard (whole mem_whole mem_compact valued_det Satake Inverts inverts inverts_inv)
export RamanujanBound.Statement (maximalCompact matrixAt adeleAt)
export RamanujanBound.Cusp (comp comp_matrixAt comp_matrixAt_ne ev_adeleAt ev_adeleAt_ne arch_adeleAt)

variable [Rank] {v w : Place F} {S : Finset (Place F)}

theorem norm_trace_le {a} (h : a ∈ whole n v) : ‖a.trace‖ ≤ 1 := mem_integers.1 (sum_mem fun i _ => h i i)

theorem isOpen_whole : IsOpen (whole n v : Set (Matrix (Fin n) (Fin n) (v.adicCompletion F))) := IsOpen.matrix (Valued.isOpen_valuationSubring _)

variable (v) in
def mat : AdelicMatrices →+* Matrix (Fin n) (Fin n) (v.adicCompletion F) := (ev v).mapMatrix

variable (v) in
def emb (a : Matrix (Fin n) (Fin n) (v.adicCompletion F)) : AdelicMatrices := a.map (adeleAt v)

abbrev Inf := AdelicMatrixIndex → mixedEmbedding.mixedSpace F

def infinite : AdelicMatrices →+ Inf := .mk' (fun x p => arch (x p.1 p.2)) fun _ _ => funext fun _ => map_add ..

theorem mat_apply (x i j) : mat v x i j = ev v (x i j) := rfl
theorem emb_apply (a i j) : emb v a i j = adeleAt v (a i j) := rfl
theorem infinite_apply (x p) : infinite x p = arch (x p.1 p.2) := rfl
theorem val_comp (g : AdelicMatricesˣ) : (comp v g).1 = mat v g := rfl
@[simp] theorem infinite_emb (a) : infinite (emb v a) = 0 := funext fun _ => arch_adeleAt _
@[simp] theorem mat_emb (a) : mat v (emb v a) = a := Matrix.ext fun _ _ => ev_adeleAt _
theorem mat_emb_ne (ne : w ≠ v) (a) : mat w (emb v a) = 0 := Matrix.ext fun _ _ => ev_adeleAt_ne ne _
@[simp] theorem mat_matrixAt (a : GL (Fin n) _) : mat v (matrixAt v a).1 = a := congrArg Units.val (comp_matrixAt a)
@[simp] theorem det_mat (x) : (mat v x).det = ev v x.det := (RingHom.map_det ..).symm
theorem trace_emb (a) : (emb v a).trace = adeleAt v a.trace := (map_sum (adeleAt v) a.diag _).symm
@[fun_prop] theorem continuous_mat : Continuous (mat v) := continuous_id.matrix_map (continuous_ev v)
@[fun_prop] theorem continuous_infinite : Continuous infinite := continuous_pi fun _ => continuous_arch.comp (continuous_id.matrix_elem ..)

theorem adeleAt_mul (a r) : adeleAt v a * r = adeleAt v (a * ev v r) := Adele.ext (by simp) fun w => by
  obtain rfl | ne := eq_or_ne w v
  · simp
  · simp [ev_adeleAt_ne ne]

theorem emb_mul (a x) : emb v a * x = emb v (a * mat v x) := Matrix.ext fun i j => by
  simp only [Matrix.mul_apply, emb_apply, mat_apply, adeleAt_mul, map_sum]

theorem mul_emb (x a) : x * emb v a = emb v (mat v x * a) := Matrix.ext fun i j => by
  simp only [Matrix.mul_apply, emb_apply, mat_apply, mul_comm (x ..), mul_comm (ev v _), adeleAt_mul, map_sum]

theorem mul_matrixAt (x : AdelicMatrices) (a : GL (Fin n) _) : x * (matrixAt v a).1 = x + emb v (mat v x * (a.1 - 1)) := by rw [← mul_emb, ← mul_one_add]; rfl

theorem ev_atFin (a) : ev v (atFin v a).1 = a := Pi.mulSingle_eq_same (M := fun w : Place F => w.adicCompletion F) v a.1
theorem ev_atFin_ne (ne : w ≠ v) (a) : ev w (atFin v a).1 = 1 := Pi.mulSingle_eq_of_ne (M := fun w : Place F => w.adicCompletion F) ne a.1
theorem arch_atFin (a) : arch (atFin v a).1 = 1 := map_one (InfiniteAdeleRing.ringEquiv_mixedSpace F)

theorem det_matrixAt (a) : det (matrixAt v a) = atFin v a.det := by
  refine Units.ext (Adele.ext ?_ fun w => ?_)
  · rw [arch_atFin, val_det, RingHom.map_det]; exact congr(($(RamanujanBound.Cusp.compArch_matrixAt a)).1.det).trans Matrix.det_one
  rw [val_det, ← det_mat, ← val_comp]
  obtain rfl | ne := eq_or_ne w v
  · rw [comp_matrixAt, ev_atFin]; rfl
  · rw [comp_matrixAt_ne ne, ev_atFin_ne ne]; exact Matrix.det_one

theorem inorm_atFin (a) : inorm (atFin v a) = ‖a.1‖ := by
  rw [inorm_eq, arch_atFin, map_one, one_mul, finprod_eq_single _ v fun w n => by rw [ev_atFin_ne n, norm_one], ev_atFin]

theorem size_matrixAt {k} (h : k ∈ maximalCompact n v) : size (matrixAt v k) = 1 := by
  rw [size, MonoidHom.comp_apply, det_matrixAt, inorm_atFin, norm_eq_zpow (n := 0) (valued_det h), zpow_zero]

variable (S) in
def order : Subring AdelicMatrices := ⨅ v ∉ S, (whole n v).comap (mat v)

variable (S) in
def core : Subgroup AdelicMatricesˣ := (order S).toSubmonoid.units

theorem mem_order {x} : x ∈ order S ↔ ∀ v ∉ S, mat v x ∈ whole n v := by simp [order, Subring.mem_iInf]

theorem mem_core {g} : g ∈ core S ↔ ∀ v ∉ S, comp v g ∈ maximalCompact n v := by
  simp only [mem_compact, forall_and]; exact and_congr mem_order mem_order

theorem norm_core {g} (c : g ∈ core S) (h : v ∉ S) : ‖ev v g.1.det‖ = 1 := by
  rw [← det_mat]; exact (norm_eq_zpow (n := 0) (valued_det (mem_core.1 c v h))).trans (zpow_zero _)

variable (S) in
theorem isOpen_core : IsOpen (core S : Set AdelicMatricesˣ) := Submonoid.isOpen_units <| (order S).toAddSubgroup.isOpen_of_mem_nhds (g := 0) <|
  mem_of_superset (isOpen_integral.matrix.mem_nhds fun _ _ => zero_mem (integral F)) fun _ h => mem_order.2 fun v _ => mem_whole.2 (h · · v)

omit [Rank] in
theorem exists_ball {R : Type} [NormedCommRing R] [CompleteSpace R] {k} {P : GL (Fin k) R → Prop} (h : ∀ᶠ g in 𝓝 1, P g) :
    ∃ δ > 0, ∀ g, (∀ i j, ‖(g.1 - 1) i j‖ ≤ δ) → P g := by
  rw [(Units.isEmbedding_val_mk' (M := Matrix (Fin k) (Fin k) R) (f := (·⁻¹)) (fun x u => (continuousAt_matrix_inv x
    (NormedRing.inverse_continuousAt (x.isUnit_iff_isUnit_det.1 u).unit)).continuousWithinAt) (by simp)).nhds_eq_comap, eventually_comap] at h
  obtain ⟨δ, p, h⟩ := (Metric.nhds_basis_closedBall (α := Fin k → Fin k → R)).eventually_iff.1 h
  exact ⟨δ, p, fun g l => h (x := g.1) ((dist_pi_le_iff p.le).2 fun i => (dist_pi_le_iff p.le).2 fun j => (dist_eq_norm ..).trans_le (l i j)) g rfl⟩

theorem exists_narrow {w : AdelicMatricesˣ → ℂ} (c : Continuous w) (u : ∀ v ∉ S, RamanujanBound.Statement.IsUnramified v w) {P : ℂ → Prop} (h : ∀ᶠ z in 𝓝 (w 1), P z) :
    ∃ δ > 0, ∀ g ∈ core S, ‖infinite (g - 1)‖ ≤ δ → (∀ v ∈ S, ∀ i j, ‖ev v ((g.1 - 1) i j)‖ ≤ δ) → P (w g) := by
  refine (exists_ball (R := mixedEmbedding.mixedSpace F × ∀ v : S, v.1.adicCompletion F)
    (((c.comp (RamanujanBound.Change.Compare.continuous_spread (S := S))).tendsto' 1 _ (congrArg w (map_one _))).eventually h)).imp fun δ k => ⟨k.1, fun g o a b => ?_⟩
  rw [← RamanujanBound.Change.Compare.apply_trunc c u (mem_core.1 o)]
  let π : Adele F →+* mixedEmbedding.mixedSpace F × ∀ v : S, v.1.adicCompletion F := arch.prod (RingHom.pi fun p => ev p.1)
  refine k.2 (Matrix.GeneralLinearGroup.map π g) fun i j => ?_
  rw [show (Matrix.GeneralLinearGroup.map π g).1 - 1 = π.mapMatrix (g.1 - 1) by rw [map_sub, map_one]; rfl]
  exact max_le ((norm_le_pi_norm _ (i, j)).trans a) ((pi_norm_le_iff_of_nonneg k.1.le).2 fun v => b v v.2 i j)

def Divides (N : ℕ) (x : AdelicMatrices) : Prop := ∀ i j, x i j ∈ multiples F N

theorem taylor {M : ℕ} (ne : M ≠ 0) {x : AdelicMatrices} (d : Divides M (x - 1)) : x.det - 1 ∈ multiples F M ∧ x.det - 1 - (x - 1).trace ∈ multiples F (M ^ 2) := by
  suffices _ from ⟨sub_add_cancel (x.det - 1) (x - 1).trace ▸ add_mem (multiples_le (dvd_pow_self M two_ne_zero) this) (sum_mem fun i _ => d i i), this⟩
  intro v
  let ι := (v.adicCompletionIntegers F).subtype
  obtain ⟨y, e⟩ : ∃ y : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers F), ι.mapMatrix ((M : v.adicCompletionIntegers F) • y) = mat v (x - 1) :=
    ⟨.of fun i j => ⟨_ / M, mem_integers.2 ((norm_div ..).trans_le (div_le_one_of_le₀ (d i j v) (norm_nonneg _)))⟩,
      Matrix.ext fun i j => mul_div_cancel₀ (b := (M : v.adicCompletion F)) _ (by simpa)⟩
  have t := congrArg ι (Matrix.det_one_add_smul (M : v.adicCompletionIntegers F) y)
  generalize Polynomial.eval (M : v.adicCompletionIntegers F) _ = r at t
  have : ι (y.trace * M) = ev v (x - 1).trace := by
    rw [mul_comm, ← smul_eq_mul, ← Matrix.trace_smul, AddMonoidHom.map_trace, AddMonoidHom.map_trace]; exact congrArg _ e
  rw [RingHom.map_det, map_add, e, map_sub, map_one, map_one, add_sub_cancel, det_mat, map_add, map_add, this, map_one, map_mul, map_pow, map_natCast] at t
  rw [sub_sub, map_sub, t, map_add, map_one, add_sub_cancel_left, norm_mul, Nat.cast_pow]
  exact mul_le_of_le_one_left (norm_nonneg _) (mem_integers.1 r.2)

end SteinbergForms.Actual.Linear
