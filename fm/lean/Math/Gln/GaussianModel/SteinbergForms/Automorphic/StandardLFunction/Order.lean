import Gln.GaussianModel.SteinbergForms.Automorphic.StandardLFunction.HaarMeasure
import Gln.GaussianModel.SteinbergForms.Automorphic.StandardLFunction.Tamagawa
import Gln.GaussianModel.SteinbergForms.Statement.Forms

noncomputable section
namespace SteinbergForms.Analysis.Standard
open NumberField GaussianFoundations.Ideles Filter Topology
open Statement (Splitting)
open RamanujanBound.Statement (maximalCompact)

variable [Datum] {v w : Place F} (ι : Splitting n v D)

theorem norm_trace_le {a} (h : a ∈ whole n v) : ‖a.trace‖ ≤ 1 := mem_integers.1 (sum_mem fun i _ => h i i)
theorem smul_mem_whole {a} {r : v.adicCompletion F} (l : ‖r‖ ≤ 1) (h : a ∈ whole n v) : r • a ∈ whole n v :=
  fun i j => mul_mem (s := v.adicCompletionIntegers F) (mem_integers.2 l) (h i j)

theorem isOpen_whole : IsOpen (whole n v : Set (Mat (v.adicCompletion F))) := IsOpen.matrix (Valued.isOpen_valuationSubring _)

def part (v : Place F) : AlgebraAdeles →+* Alg D (v.adicCompletion F) := Alg.map ⟨ev v, by simp⟩

@[simp] theorem coords_part (x i) : Alg.coords (part v x) i = ev v (Alg.coords x i) := Alg.repr_map ..
@[simp] theorem part_algebraMap (r) : part v (algebraMap (Adele F) _ r) = algebraMap _ _ (ev v r) := Alg.map_algebraMap ..

def emb : Mat (v.adicCompletion F) →ₙ+* AlgebraAdeles := ι.emb

def gl : GL (Fin n) (v.adicCompletion F) →* AlgebraAdelesˣ := ι.unit

theorem val_gl (m) : (gl ι m).1 = 1 + emb ι (m.1 - 1) := rfl
theorem emb_algebraMap (a) : emb ι (algebraMap (v.adicCompletion F) _ a) = algebraMap _ _ (adeleAt v a) := ι.scalar a
theorem emb_one : emb ι 1 = algebraMap _ _ (adeleAt v 1) := by simpa using emb_algebraMap ι 1

def equiv : Mat (v.adicCompletion F) ≃ₐ[v.adicCompletion F] Alg D (v.adicCompletion F) :=
  let ρ : Mat (v.adicCompletion F) →ₐ[v.adicCompletion F] Alg D (v.adicCompletion F) :=
    { toFun m := part v (emb ι m)
      map_one' := by simp [emb_one]
      map_mul' := by simp
      map_zero' := by simp
      map_add' := by simp
      commutes' a := by rw [emb_algebraMap]; simp }
  have := (Alg.basis D (v.adicCompletion F)).repr.toEquiv.nontrivial
  .ofBijective ρ ⟨ρ.toRingHom.injective, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := ρ.toLinearMap)
    (by simp [Module.finrank_matrix, sq])).1 ρ.toRingHom.injective⟩

theorem equiv_apply (m) : equiv ι m = part v (emb ι m) := rfl

def mat : AlgebraAdeles →+* Mat (v.adicCompletion F) := (equiv ι).symm.toRingHom.comp (part v)

theorem mat_apply (x) : mat ι x = (equiv ι).symm (part v x) := rfl
@[simp] theorem mat_emb (m) : mat ι (emb ι m) = m := (equiv ι).symm_apply_apply m
@[simp] theorem mat_algebraMap (r) : mat ι (algebraMap (Adele F) _ r) = algebraMap _ _ (ev v r) := by simp [mat_apply]
@[simp] theorem mat_smul (r : Adele F) (x) : mat ι (r • x) = ev v r • mat ι x := Alg.hom_smul _ _ (mat_algebraMap ι) ..
@[simp] theorem det_mat (x) : (mat ι x).det = ev v (reducedNorm₂ x) := det_eq_reducedNorm₂ _ _ (mat_algebraMap ι) x
@[simp] theorem trace_mat (x) : (mat ι x).trace = ev v (trd x) := trace_eq_reducedTrace₂ _ _ (mat_algebraMap ι) x
@[simp] theorem mat_gl (m) : mat ι (gl ι m) = m := by simp [val_gl]

theorem adeleAt_mul (a r) : adeleAt v a * r = adeleAt v (a * ev v r) := Adele.ext (by simp) fun w => by
  obtain rfl | ne := eq_or_ne w v
  · simp
  · simp [ev_adeleAt_ne ne]

theorem emb_mat (x) : emb ι (mat ι x) = adeleAt v 1 • x := by
  rw [← one_mul (mat ι x), map_mul, emb_one, ← Algebra.smul_def]
  refine Alg.coords.injective (funext fun i => ?_)
  simp only [map_smul, Pi.smul_apply, smul_eq_mul, adeleAt_mul, ← coords_part, ← equiv_apply, mat_apply, AlgEquiv.apply_symm_apply]

theorem emb_mul (m x) : emb ι m * x = emb ι (m * mat ι x) := by rw [← mat_emb ι m, ← map_mul, emb_mat, emb_mat, smul_mul_assoc]
theorem mul_emb (x m) : x * emb ι m = emb ι (mat ι x * m) := by rw [← mat_emb ι m, ← map_mul, emb_mat, emb_mat, mul_smul_comm]
theorem smul_emb (r : Adele F) (m) : r • emb ι m = emb ι (ev v r • m) := by simp [Algebra.smul_def, mul_emb, -map_mul]

theorem coords_emb (m i) : Alg.coords (emb ι m) i = adeleAt v (Alg.coords (equiv ι m) i) := by
  conv_lhs => rw [← mat_emb ι m, emb_mat]
  simp [adeleAt_mul, equiv_apply]

theorem reducedTrace_emb (m) : trd (emb ι m) = adeleAt v m.trace := by
  rw [← mat_emb ι m, emb_mat, trace_mat, map_smul, smul_eq_mul, adeleAt_mul, one_mul]

theorem mat_emb_ne (κ : Splitting n w D) (ne : w ≠ v) (m) : mat κ (emb ι m) = 0 := by
  rw [← mat_emb ι m, emb_mat, mat_smul, ev_adeleAt_ne ne, zero_smul]

theorem mat_gl_ne (κ : Splitting n w D) (ne : w ≠ v) (m) : mat κ (gl ι m) = 1 := by rw [val_gl, map_add, mat_emb_ne ι κ ne, map_one, add_zero]

theorem mul_gl (x : AlgebraAdeles) (m) : x * gl ι m = x + emb ι (mat ι x * (m.1 - 1)) := by rw [val_gl, mul_add, mul_one, mul_emb]
theorem gl_mul (m) (x : AlgebraAdeles) : gl ι m * x = x + emb ι ((m.1 - 1) * mat ι x) := by rw [val_gl, add_mul, one_mul, emb_mul]

theorem commute_gl {y : AlgebraAdelesˣ} (e : mat ι y = 1) (m) : Commute (gl ι m) y := Units.ext (by simp only [Units.val_mul, mul_gl, gl_mul, e, mul_one, one_mul])

@[fun_prop] theorem continuous_mat : Continuous (mat ι) :=
  (IsModuleTopology.continuous_of_linearMap (equiv ι).symm.toLinearMap).comp (Alg.continuous_map (continuous_ev v))


abbrev glAt : AlgebraAdelesˣ →* GL (Fin n) (v.adicCompletion F) := Units.map (mat ι).toMonoidHom

@[simp] theorem glAt_gl (m) : glAt ι (gl ι m) = m := Units.ext (mat_gl ι m)
theorem glAt_gl_ne (κ : Splitting n w D) (ne : w ≠ v) (m) : glAt κ (gl ι m) = 1 := Units.ext (mat_gl_ne ι κ ne m)

open Classical in
theorem ev_atFin (a) : ev v (atFin v a).1 = a := Pi.mulSingle_eq_same (M := fun w : Place F => w.adicCompletion F) v a.1

open Classical in
theorem ev_atFin_ne (ne : w ≠ v) (a) : ev w (atFin v a).1 = 1 := Pi.mulSingle_eq_of_ne (M := fun w : Place F => w.adicCompletion F) ne a.1

theorem arch_atFin (a) : arch (atFin v a).1 = 1 := map_one (InfiniteAdeleRing.ringEquiv_mixedSpace F)

theorem det_gl (m) : det (gl ι m) = atFin v m.det := by
  have k {R : Type} [CommRing R] (φ : Adele F →+* R) (z : φ (adeleAt v 1) = 0) : φ (reducedNorm₂ (gl ι m).1) = 1 := by
    let := (φ.comp (algebraMap F _)).toAlgebra
    refine (reducedNorm_map₃ (⟨φ, fun _ => rfl⟩ : Adele F →ₐ[F] R) _).symm.trans ?_
    rw [val_gl, ← mat_emb ι (m.1 - 1), emb_mat]; simp [z]
  refine Units.ext (Adele.ext ((k arch (by simp)).trans (arch_atFin _).symm) fun w => ?_)
  obtain rfl | ne := eq_or_ne w v
  · rw [val_unitNrd, ← det_mat ι, ev_atFin]; simp
  · exact (k (ev w) (ev_adeleAt_ne ne _)).trans (ev_atFin_ne ne _).symm

theorem inorm_atFin (a) : inorm (atFin v a) = ‖a.1‖ := by
  rw [inorm_eq, arch_atFin, map_one, one_mul, finprod_eq_single _ v fun w n => by rw [ev_atFin_ne n, norm_one], ev_atFin]

structure Frame where
  S : Finset (Place F)
  ι : ∀ v ∉ S, Splitting n v D
  integral (d : D) : ∀ᶠ v in cofinite, ∀ h, mat (ι v h) (Alg.of _ d) ∈ whole n v

variable (f : Frame)

def order : Subring AlgebraAdeles := ⨅ (v) (h), (whole n v).comap (mat (f.ι v h))

def core : Subgroup AlgebraAdelesˣ := (order f).toSubmonoid.units

variable {f} in
theorem mem_order {x} : x ∈ order f ↔ ∀ v h, mat (f.ι v h) x ∈ whole n v := by simp [order, Subring.mem_iInf]

variable {f} in
theorem mem_core {g} : g ∈ core f ↔ ∀ v h, glAt (f.ι v h) g ∈ maximalCompact n v := by
  simp only [mem_compact, forall_and]; exact and_congr mem_order mem_order

variable {f} in
theorem norm_core {g} (c : g ∈ core f) (h : v ∉ f.S) : ‖ev v (reducedNorm₂ g.1)‖ = 1 := by
  have := norm_eq_zpow (n := 0) ((valued_det (mem_core.1 c v h)).trans WithZero.exp_zero.symm)
  rwa [Matrix.GeneralLinearGroup.val_det_apply, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, det_mat, zpow_zero] at this

theorem eventually_whole : ∀ᶠ v in cofinite, ∀ h x, mat (f.ι v h) x ∈ whole n v ↔ ∀ i, ‖ev v (Alg.coords x i)‖ ≤ 1 := by
  have k := f.integral
  choose c e using Alg.exists_repr_eq (B := D)
  filter_upwards [eventually_all.2 fun i => k (c i), eventually_all.2 fun i => k ((basisD D) i)] with v a b h x
  refine ⟨fun m i => ?_, fun l => ?_⟩
  · rw [Alg.coords_apply, e, ← trace_mat (f.ι v h), map_mul]; exact norm_trace_le (mul_mem m (a i h))
  · rw [← (Alg.basis D _).sum_repr x, map_sum]
    exact sum_mem fun i _ => by rw [mat_smul, Alg.basis_apply]; exact smul_mem_whole (l i) (b i h)

theorem isOpen_order : IsOpen (order f : Set AlgebraAdeles) := by
  refine (order f).toAddSubgroup.isOpen_of_mem_nhds (g := 0) ?_
  have a (v h) : ∀ᶠ x in 𝓝 0, mat (f.ι v h) x ∈ whole n v := (isOpen_whole.preimage (continuous_mat _)).mem_nhds (by simp)
  have b (i) : ∀ᶠ x : AlgebraAdeles in 𝓝 0, Alg.coords x i ∈ integral F :=
    (isOpen_integral.preimage ((continuous_apply i).comp Alg.coords.continuous)).mem_nhds (by simp)
  filter_upwards [(eventually_cofinite.1 (eventually_whole f)).eventually_all.2 fun v _ => eventually_all.2 (a v), eventually_all.2 b] with x a b
  refine mem_order.2 fun v h => by_contra fun ne => ne (a v (fun k => ne ((k h x).2 fun i => b i v)) h)

theorem isClopen_order : IsClopen (order f : Set AlgebraAdeles) := ⟨(order f).toAddSubgroup.isClosed_of_isOpen (isOpen_order f), isOpen_order f⟩

theorem isOpen_core : IsOpen (core f : Set AlgebraAdelesˣ) := Submonoid.isOpen_units (isOpen_order f)

end SteinbergForms.Analysis.Standard
