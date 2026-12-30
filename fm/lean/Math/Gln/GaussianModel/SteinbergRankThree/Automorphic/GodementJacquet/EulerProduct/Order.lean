import Gln.GaussianModel.SteinbergRankThree.Automorphic.GodementJacquet.Places
import Gln.GaussianModel.SteinbergRankThree.Statement

noncomputable section

namespace SteinbergRankThree.Analysis.Standard.Euler

open NumberField GaussianFoundations.Ideles Filter Topology
open Statement (Splitting Eigenform)

section
variable {K : Type} [NormedField K] [IsUltrametricDist K]

variable (K) in
def ball : Subring K where
  carrier := {a | ‖a‖ ≤ 1}
  zero_mem' := by simp
  one_mem' := by simp
  neg_mem' := by simp
  add_mem' a b := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)
  mul_mem' a b := (norm_mul _ _).trans_le ((mul_le_of_le_one_left (norm_nonneg _) a).trans b)

variable (K) in
def whole : Subring (M3 K) := (ball K).matrix

theorem mem_whole {m : M3 K} : m ∈ whole K ↔ ∀ i j, ‖m i j‖ ≤ 1 := .rfl

theorem norm_trace_le {m : M3 K} (h : m ∈ whole K) : ‖m.trace‖ ≤ 1 := (ball K).sum_mem fun i _ => h i i

theorem exists_lift {m : M3 K} (h : m ∈ whole K) : ∃ n : M3 (ball K), (ball K).subtype.mapMatrix n = m := ⟨fun i j => ⟨_, h i j⟩, rfl⟩

theorem norm_det_le {m : M3 K} (h : m ∈ whole K) : ‖m.det‖ ≤ 1 := by
  obtain ⟨n, rfl⟩ := exists_lift h
  rw [← RingHom.map_det]; exact n.det.2

theorem adjugate_mem {m : M3 K} (h : m ∈ whole K) : m.adjugate ∈ whole K := by
  obtain ⟨n, rfl⟩ := exists_lift h
  rw [← RingHom.map_adjugate]; exact fun i j => (n.adjugate i j).2

theorem smul_mem_whole {m : M3 K} {a : K} (l : ‖a‖ ≤ 1) (h : m ∈ whole K) : a • m ∈ whole K := fun i j => (ball K).mul_mem l (h i j)

theorem inv_mem_whole {g : GL (Fin 3) K} (h : g.1 ∈ whole K) : g⁻¹.1 ∈ whole K ↔ ‖g.1.det‖ = 1 := by
  refine ⟨fun k => (norm_det_le h).antisymm ?_, fun e => ?_⟩
  · have := mul_le_of_le_one_right (norm_nonneg g.1.det) (norm_det_le k)
    rwa [← norm_mul, ← Matrix.det_mul, Units.mul_inv, Matrix.det_one, norm_one] at this
  · rw [Matrix.coe_units_inv, Matrix.inv_def]; exact smul_mem_whole (by simp [e]) (adjugate_mem h)

theorem isOpen_whole : IsOpen (whole K : Set (M3 K)) := by
  show IsOpen {m : M3 K | ∀ i j, ‖m i j‖ ≤ 1}
  simp only [Set.ofPred_forall, ← mem_closedBall_zero_iff]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    (IsUltrametricDist.isOpen_closedBall _ one_ne_zero).preimage (continuous_id.matrix_elem i j)

end

variable [Datum] {v w : Place E} (ι : Splitting v D)

def part (v : Place E) : AdelicAlgebra →+* Alg (v.adicCompletion E) := Alg.map ⟨ev v, by simp⟩

@[simp] theorem coords_part (x i) : Alg.coords (part v x) i = ev v (Alg.coords x i) := Alg.repr_map ..
@[simp] theorem part_algebraMap (r) : part v (algebraMap (Adele E) _ r) = algebraMap _ _ (ev v r) := Alg.map_algebraMap ..

def emb : M3 (v.adicCompletion E) →ₙ+* AdelicAlgebra := ι.emb

def gl : GL (Fin 3) (v.adicCompletion E) →* AdelicAlgebraˣ := ι.unit

theorem val_gl (m) : (gl ι m).1 = 1 + emb ι (m.1 - 1) := rfl
theorem emb_algebraMap (a) : emb ι (algebraMap (v.adicCompletion E) _ a) = algebraMap _ _ (adeleAt v a) := ι.scalar a
theorem emb_one : emb ι 1 = algebraMap _ _ (adeleAt v 1) := by simpa using emb_algebraMap ι 1

def equiv : M3 (v.adicCompletion E) ≃ₐ[v.adicCompletion E] Alg (v.adicCompletion E) :=
  let ρ : M3 (v.adicCompletion E) →ₐ[v.adicCompletion E] Alg (v.adicCompletion E) :=
    { toFun m := part v (emb ι m)
      map_one' := by simp [emb_one]
      map_mul' := by simp
      map_zero' := by simp
      map_add' := by simp
      commutes' a := by rw [emb_algebraMap]; simp }
  have := (Alg.basis (v.adicCompletion E)).repr.toEquiv.nontrivial
  .ofBijective ρ ⟨ρ.toRingHom.injective, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := ρ.toLinearMap)
    (by simp [Module.finrank_matrix, Module.finrank_eq_card_basis (Alg.basis _)])).1 ρ.toRingHom.injective⟩

theorem equiv_apply (m) : equiv ι m = part v (emb ι m) := rfl

def mat : AdelicAlgebra →+* M3 (v.adicCompletion E) := (equiv ι).symm.toRingHom.comp (part v)

theorem mat_apply (x) : mat ι x = (equiv ι).symm (part v x) := rfl
@[simp] theorem mat_emb (m) : mat ι (emb ι m) = m := (equiv ι).symm_apply_apply m
@[simp] theorem mat_algebraMap (r) : mat ι (algebraMap (Adele E) _ r) = algebraMap _ _ (ev v r) := by simp [mat_apply]
@[simp] theorem mat_smul (r : Adele E) (x) : mat ι (r • x) = ev v r • mat ι x := Alg.hom_smul _ _ (mat_algebraMap ι) ..
@[simp] theorem det_mat (x) : (mat ι x).det = ev v (reducedNorm₂ x) := det_eq_reducedNorm _ _ (mat_algebraMap ι) x
@[simp] theorem trace_mat (x) : (mat ι x).trace = ev v (trd x) := trace_eq_reducedTrace _ _ (mat_algebraMap ι) x
@[simp] theorem mat_gl (m) : mat ι (gl ι m) = m := by simp [val_gl]

theorem adeleAt_mul (a r) : adeleAt v a * r = adeleAt v (a * ev v r) := Adele.ext (by simp) fun w => by
  obtain rfl | n := eq_or_ne w v
  · simp
  · simp [ev_adeleAt_ne n]

theorem emb_mat (x) : emb ι (mat ι x) = adeleAt v 1 • x := by
  rw [← one_mul (mat ι x), map_mul, emb_one, ← Algebra.smul_def]
  refine Alg.coords.injective (funext fun i => ?_)
  simp only [map_smul, Pi.smul_apply, smul_eq_mul, adeleAt_mul, ← coords_part, ← equiv_apply, mat_apply, AlgEquiv.apply_symm_apply]

theorem emb_mul (m x) : emb ι m * x = emb ι (m * mat ι x) := by rw [← mat_emb ι m, ← map_mul, emb_mat, emb_mat, smul_mul_assoc]
theorem mul_emb (x m) : x * emb ι m = emb ι (mat ι x * m) := by rw [← mat_emb ι m, ← map_mul, emb_mat, emb_mat, mul_smul_comm]
theorem smul_emb (r : Adele E) (m) : r • emb ι m = emb ι (ev v r • m) := by simp [Algebra.smul_def, mul_emb, -map_mul]

theorem coords_emb (m i) : Alg.coords (emb ι m) i = adeleAt v (Alg.coords (equiv ι m) i) := by
  conv_lhs => rw [← mat_emb ι m, emb_mat]
  simp [adeleAt_mul, equiv_apply]

theorem reducedTrace_embedding₂ (m) : trd (emb ι m) = adeleAt v m.trace := by
  rw [← mat_emb ι m, emb_mat, trace_mat, map_smul, smul_eq_mul, adeleAt_mul, one_mul]

theorem mat_emb_ne (κ : Splitting w D) (n : w ≠ v) (m) : mat κ (emb ι m) = 0 := by
  rw [← mat_emb ι m, emb_mat, mat_smul, ev_adeleAt_ne n, zero_smul]

theorem mat_gl_ne (κ : Splitting w D) (n : w ≠ v) (m) : mat κ (gl ι m) = 1 := by rw [val_gl, map_add, mat_emb_ne ι κ n, map_one, add_zero]

theorem mul_gl (x : AdelicAlgebra) (m) : x * gl ι m = x + emb ι (mat ι x * (m.1 - 1)) := by rw [val_gl, mul_add, mul_one, mul_emb]
theorem gl_mul (m) (x : AdelicAlgebra) : gl ι m * x = x + emb ι ((m.1 - 1) * mat ι x) := by rw [val_gl, add_mul, one_mul, emb_mul]

theorem commute_gl {y : AdelicAlgebraˣ} (e : mat ι y = 1) (m) : Commute (gl ι m) y := Units.ext (by simp only [Units.val_mul, mul_gl, gl_mul, e, mul_one, one_mul])

@[fun_prop] theorem continuous_mat : Continuous (mat ι) :=
  (IsModuleTopology.continuous_of_linearMap (equiv ι).symm.toLinearMap).comp (Alg.continuous_map (continuous_ev v))

@[fun_prop] theorem continuous_emb : Continuous (emb ι) := by
  have : IsModuleTopology (v.adicCompletion E) (M3 (v.adicCompletion E)) :=
    inferInstanceAs (IsModuleTopology _ (Fin 3 → Fin 3 → v.adicCompletion E))
  refine Alg.coords.comp_continuous_iff.1 (continuous_pi fun i => ?_)
  simp only [Function.comp_apply, coords_emb]
  exact (Local.prime v).continuous_single.comp <| (continuous_apply i).comp <| Alg.coords.continuous.comp
    (IsModuleTopology.continuous_of_linearMap (equiv ι).toLinearMap)

open Classical in
theorem ev_atFin (a) : ev v (atFin v a).1 = a := Pi.mulSingle_eq_same (M := fun w : Place E => w.adicCompletion E) v a.1

open Classical in
theorem ev_atFin_ne (n : w ≠ v) (a) : ev w (atFin v a).1 = 1 := Pi.mulSingle_eq_of_ne (M := fun w : Place E => w.adicCompletion E) n a.1

theorem arch_atFin (a) : arch (atFin v a).1 = 1 := map_one (InfiniteAdeleRing.ringEquiv_mixedSpace E)

theorem det_gl (m) : det (gl ι m) = atFin v m.det := by
  have k {R : Type} [CommRing R] (φ : Adele E →+* R) (z : φ (adeleAt v 1) = 0) : φ (reducedNorm₂ (gl ι m).1) = 1 := by
    let := (φ.comp (algebraMap E _)).toAlgebra
    refine (reducedNorm_map₂ (⟨φ, fun _ => rfl⟩ : Adele E →ₐ[E] R) _).symm.trans ?_
    rw [val_gl, ← mat_emb ι (m.1 - 1), emb_mat]; simp [z]
  refine Units.ext (Adele.ext ((k arch (by simp)).trans (arch_atFin _).symm) fun w => ?_)
  obtain rfl | n := eq_or_ne w v
  · rw [val_det, ← det_mat ι, ev_atFin]; simp
  · exact (k (ev w) (ev_adeleAt_ne n _)).trans (ev_atFin_ne n _).symm

variable (f : Eigenform E D)

def order : Subring AdelicAlgebra := ⨅ (v) (h), (whole _).comap (mat (f.ι v h))

def core : Subgroup AdelicAlgebraˣ := (order f).toSubmonoid.units

variable {f} in
theorem mem_order {x} : x ∈ order f ↔ ∀ v h, mat (f.ι v h) x ∈ whole _ := by simp [order, Subring.mem_iInf]

variable {f} in
theorem mem_core {g} : g ∈ core f ↔ g.1 ∈ order f ∧ ∀ v ∉ f.S, ‖ev v (reducedNorm₂ g.1)‖ = 1 := by
  refine (Submonoid.mem_units_iff ..).trans (and_congr_right fun m => mem_order.trans (forall₂_congr fun v h => ?_))
  rw [← det_mat (f.ι v h)]
  exact inv_mem_whole (g := Units.map (mat (f.ι v h)).toMonoidHom g) (mem_order.1 m v h)

theorem eventually_whole : ∀ᶠ v in cofinite, ∀ h x, mat (f.ι v h) x ∈ whole _ ↔ ∀ i, ‖ev v (Alg.coords x i)‖ ≤ 1 := by
  have k (d) : ∀ᶠ v in cofinite, ∀ h, mat (f.ι v h) (Alg.of _ d) ∈ whole _ := (f.integral d).mono fun v k h => by
    obtain ⟨m, l, e : emb (f.ι v h) m = adeleAt v 1 • Alg.of (Adele E) d⟩ := k h
    have := congrArg (mat (f.ι v h)) e
    rw [mat_emb, mat_smul, ev_adeleAt, one_smul] at this
    exact this ▸ mem_whole.2 fun i j => Valued.toNormedField.norm_le_one_iff.2 (l i j)
  choose c e using Alg.exists_repr_eq
  filter_upwards [eventually_all.2 fun i => k (c i), eventually_all.2 fun i => k (basisD i)] with v a b h x
  refine ⟨fun m i => ?_, fun l => ?_⟩
  · rw [Alg.coords_apply, e, ← trace_mat (f.ι v h), map_mul]; exact norm_trace_le (mul_mem m (a i h))
  · rw [← (Alg.basis _).sum_repr x, map_sum]
    exact sum_mem fun i _ => by rw [mat_smul, Alg.basis_apply]; exact smul_mem_whole (l i) (b i h)

theorem isOpen_order : IsOpen (order f : Set AdelicAlgebra) := by
  refine (order f).toAddSubgroup.isOpen_of_mem_nhds (g := 0) ?_
  have a (v h) : ∀ᶠ x in 𝓝 0, mat (f.ι v h) x ∈ whole _ := (isOpen_whole.preimage (continuous_mat _)).mem_nhds (by simp)
  have b (i) : ∀ᶠ x : AdelicAlgebra in 𝓝 0, Alg.coords x i ∈ integral E :=
    (isOpen_integral.preimage ((continuous_apply i).comp Alg.coords.continuous)).mem_nhds (by simp)
  filter_upwards [(eventually_cofinite.1 (eventually_whole f)).eventually_all.2 fun v _ => eventually_all.2 (a v), eventually_all.2 b] with x a b
  refine mem_order.2 fun v h => by_contra fun n => n (a v (fun k => n ((k h x).2 fun i => b i v)) h)

theorem isClopen_order : IsClopen (order f : Set AdelicAlgebra) := ⟨(order f).toAddSubgroup.isClosed_of_isOpen (isOpen_order f), isOpen_order f⟩

theorem isOpen_core : IsOpen (core f : Set AdelicAlgebraˣ) := Submonoid.isOpen_units (isOpen_order f)

end SteinbergRankThree.Analysis.Standard.Euler
