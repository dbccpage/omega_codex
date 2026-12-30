import Gln.GaussianModel.Ramanujan.BaseChange.SpectralTheory.CompactConvolution
import Gln.GaussianModel.Ramanujan.BaseChange.SpectralTheory.Moments
import Gln.GaussianModel.Ramanujan.BaseChange.LocalHaarMeasure

noncomputable section
namespace RamanujanBound.Change.Spectral
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Cusp.Bounded Automorphic.Tate Filter Topology
open _root_.MeasureTheory.Measure (haar)
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace BoundedContinuousFunction Pointwise
variable {n d : ℕ} {E : Type} [Field E] [NumberField E] {v : Place E} {φ : GA n E → ℂ} {g x : GA n E} {w : L2 n E} {U : Set (GA n E)} {A : Op n E}
  {k : GL (Fin n) (Loc v)} {h : Hecke n} {m : ℤ} {s t : ℝ}

theorem mem_compact : k ∈ maximalCompact n v ↔ k • (.std _ _ n : LatAt n v) = .std _ _ n := Lat.smul_std_eq.symm

variable (v) in
theorem exists_split (g : GA n E) : ∃ x k, comp v x = 1 ∧ x * matrixAt v k = g := ⟨g * (matrixAt v (comp v g))⁻¹, _, by simp, inv_mul_cancel_right ..⟩

theorem eventually_compact (g : GA n E) : ∀ᶠ p in cofinite, comp p g ∈ maximalCompact n p := by
  simp only [mem_maximalCompact, eventually_all]
  exact fun i j => (g i j).2.2.and (g⁻¹ i j).2.2

theorem unramified_right (u : IsUnramified v φ) (o : comp v x ∈ maximalCompact n v) : IsUnramified v fun g => φ (g * x) := fun k p g => by
  have := u _ (mul_mem (mul_mem (inv_mem o) p) o) (g * x)
  rwa [mul_assoc g, mul_matrixAt x, mul_assoc _ k, mul_inv_cancel_left, mul_inv_cancel_right, ← mul_assoc] at this

theorem hecke_right (u : IsUnramified v φ) (o : comp v x ∈ maximalCompact n v) : hecke v h m (fun g => φ (g * x)) g = hecke v h m φ (g * x) := by
  obtain ⟨x, k, e, rfl⟩ := exists_split v x
  rw [map_mul, e, one_mul, comp_matrixAt] at o
  simp only [← mul_assoc, u k o, unramified_hecke u k o]
  simp only [hecke, mul_assoc, (commute_matrixAt e _).eq]

theorem continuous_atOne (c : Continuous φ) (ι : GL (Fin n) (Loc v) → GA n E) :
    Continuous fun g => atOne (v.adicCompletionIntegers E) h m fun x => φ (g * ι x) := by
  obtain ⟨s, z, e, -⟩ := exists_sum h m (v.adicCompletionIntegers E) (Loc v)
  exact (continuous_finsetSum s fun x _ => (c.comp (continuous_mul_const (ι x))).const_mul (z x)).congr fun g => (e _).symm

theorem continuous_hecke (c : Continuous φ) : Continuous (hecke v h m φ) := continuous_atOne c (matrixAt v)

theorem hecke_global (left : ∀ γ g, φ (global γ * g) = φ g) (γ g) : hecke v h m φ (global γ * g) = hecke v h m φ g := by simp only [hecke, mul_assoc, left]

theorem detPos_matrixAt (z : (k • (.std _ _ n : LatAt n v)).level = 0) : detPos (matrixAt v k) = 0 := by
  obtain ⟨u, e⟩ := Lat.exists_det (v.adicCompletionIntegers E) k
  have : (matrixAt v k).det = atFin v k.det := Units.ext <| Adele.ext
    ((arch.map_det _).trans (congr(($(compArch_matrixAt k)).1.det).trans (Matrix.det_one.trans (map_one arch).symm))) fun w => ((ev w).map_det _).trans (by
      change (comp w (matrixAt v k)).1.det = _
      obtain rfl | ne := eq_or_ne w v
      · rw [ev_atFin_self, comp_matrixAt]; rfl
      · rw [ev_atFin_other ne, comp_matrixAt_ne ne]; exact Matrix.det_one)
  have one : inorm (matrixAt v k).det = 1 := by
    rw [this, inorm_atFin, e, z, neg_zero, zpow_zero, mul_one]
    change ‖u.1.1‖ = 1
    exact le_antisymm (Valued.toNormedField.norm_le_one_iff.2 u.1.2) (not_lt.1 ((isUnit_iff_norm v).not_right.1 u.isUnit))
  simpa [inorm_eq_exp, detPos] using one

def ray (s : ℝ) : GA n E := .scalar _ (realIdele E (s / n))

theorem commute_ray (s) (g : GA n E) : Commute (ray s) g := Matrix.GeneralLinearGroup.scalar_commute ..

@[simp] theorem ray_zero : (ray 0 : GA n E) = 1 := by simp [ray]

@[simp] theorem comp_ray : comp v (ray s : GA n E) = 1 := Units.ext <| Matrix.ext fun i j => by
  by_cases i = j <;> simp [ray, comp_apply, *]

def flat : GA n E →* GA n E := .mk' (fun g => g * ray (-detPos g)) fun g x => by
  rw [(commute_ray ..).mul_mul_mul_comm]; simp only [ray, detPos_mul, neg_add, add_div, realIdele_add, map_mul]

theorem flat_apply : flat g = g * ray (-detPos g) := rfl

theorem flat_eq (z : detPos g = 0) : flat g = g := by simp [flat_apply, z]

@[fun_prop] theorem continuous_flat : Continuous (flat (n := n) (E := E)) :=
  continuous_id.mul ((Continuous.units_map _ (continuous_pi fun _ => continuous_id).matrix_diagonal).comp
    (continuous_realIdele.comp (continuous_detPos.neg.div_const _)))

variable (v) in
def flatAt : GL (Fin n) (Loc v) →* GA n E := flat.comp (matrixAt v)

attribute [irreducible] ray flat

theorem flatAt_apply : flatAt v k = matrixAt v k * ray (-detPos (matrixAt v k)) := flat_apply

theorem flatAt_level (z : (k • (.std _ _ n : LatAt n v)).level = 0) : flatAt v k = matrixAt v k := flat_eq (detPos_matrixAt z)

theorem flatAt_eq (o : k ∈ maximalCompact n v) : flatAt v k = matrixAt v k := flatAt_level (by rw [mem_compact.1 o, Lat.level_std])

variable (n v) in
abbrev spherical : Submodule ℂ (L2 n E) := fixed (v.adicCompletionIntegers E) (right.comp (flatAt v))

theorem mem_spherical : w ∈ spherical n v ↔ ∀ k ∈ maximalCompact n v, right (matrixAt v k) w = w := by
  simp +contextual only [mem_fixed, ← mem_compact, MonoidHom.comp_apply, flatAt_eq]

theorem Rep.spherical (r : Rep w φ) (u : IsUnramified v φ) : w ∈ Spectral.spherical n v :=
  mem_spherical.2 fun k o => ((r.right (matrixAt v k)).congr (ψ := φ) (u k o)).ext r

theorem Rep.unramified (r : Rep w φ) (c : Continuous φ) (o : w ∈ Spectral.spherical n v) : IsUnramified v φ := fun k p =>
  congrFun ((r.right (matrixAt v k)).unique (ψ := φ) (by rwa [mem_spherical.1 o k p]) (c.comp' (continuous_mul_const _)) c)

theorem Rep.left (r : Rep w φ) (c : Continuous φ) (γ) : ∀ g, φ (global γ * g) = φ g :=
  congrFun (Rep.unique ((ae_left r (global γ)).mono fun _ => (fn_global ..).symm.trans) r (by fun_prop) c)

variable (v h m) in
def trueOp : Op n E := op h m (v.adicCompletionIntegers E) (right.comp (matrixAt v))

variable (v h m) in
def flatOp : Op n E := op h m (v.adicCompletionIntegers E) (right.comp (flatAt v))

theorem flatOp_eq {m : ℕ} (e : HasDegree (n * m) h) : flatOp v h m = trueOp v h m :=
  op_congr (fun _ z => by rw [MonoidHom.comp_apply, MonoidHom.comp_apply, flatAt_level z]) e

theorem Rep.op (r : Rep w φ) {ι : GL (Fin n) (Loc v) →* GA n E} (u : ∀ k ∈ maximalCompact n v, ∀ g, φ (g * ι k) = φ g) :
    Rep (op h m (v.adicCompletionIntegers E) (right.comp ι) w) fun g => atOne (v.adicCompletionIntegers E) h m fun x => φ (g * ι x) := by
  rw [Spectral.op, mul_apply_eq_comp, Submodule.starProjection_eq_self_iff.2 (mem_fixed.2 fun k o => ((r.right _).congr (u k (mem_compact.2 o))).ext r), sum_apply]
  exact (rep_sum _ fun x => (r.right (ι x)).smul _).congr fun g => ((exists_sum h m _ _).choose_spec.choose_spec.1 _).symm

protected theorem Rep.trueOp (r : Rep w φ) (u : IsUnramified v φ) : Rep (trueOp v h m w) (hecke v h m φ) := r.op u

protected theorem Rep.flatOp (r : Rep w φ) (u : IsUnramified v φ) :
    Rep (flatOp v h m w) fun g => atOne (v.adicCompletionIntegers E) h m fun x => φ (g * flatAt v x) := r.op fun k o => flatAt_eq o ▸ u k o

theorem Rep.pow (r : Rep w φ) (u : IsUnramified v φ) {m : ℕ} (e : HasDegree (n * m) h) (k : ℕ) : Rep ((flatOp v h m ^ k) w) (hecke v (h ^ k) (m * k) φ) := by
  rw [hecke_pow u, flatOp_eq e]
  induction k generalizing w φ with
  | zero => exact r
  | succ k ih => exact ih (r.trueOp u) (unramified_hecke u)

theorem small_star_mul [NeZero n] (s : Small d h) : Small (n * d) (adjoint h * h) := by
  simpa only [← add_one_mul, Nat.sub_add_cancel NeZero.one_le] using s.adjoint.mul s

theorem star_mul_flatOp (e : HasDegree d h) : star (flatOp v h m) * flatOp v h m = flatOp v (adjoint h * h) d := (unitary_comp _).star_mul_op e

theorem star_mul_trueOp [NeZero n] (s : Small d h) : star (trueOp v h m) * trueOp v h m = flatOp v (adjoint h * h) d := by
  rw [flatOp_eq (small_star_mul s).1]; exact (unitary_comp (matrixAt v)).star_mul_op s.1

theorem commute_flatOp (o : comp v g ∈ maximalCompact n v) : Commute (flatOp v h m) (right g) := by
  obtain ⟨x, k, e, rfl⟩ := exists_split v g
  rw [map_mul, e, one_mul, comp_matrixAt] at o
  rw [map_mul, ← flatAt_eq o]
  refine .symm (.mul_left ((unitary_comp (flatAt v)).commute_op fun y => ?_) ((unitary_comp (flatAt v)).commute_compact (mem_compact.1 o)))
  rw [MonoidHom.comp_apply, flatAt_apply]
  exact ((commute_matrixAt e y).mul_right (commute_ray _ x).symm).map right

theorem commute_excess (o : comp v g ∈ maximalCompact n v) : Commute (excess (flatOp v h m)) (right g) := (commute_flatOp o).cfc_real _

theorem spherical_map (c : ∀ k ∈ maximalCompact n v, Commute A (right (matrixAt v k))) (o : w ∈ spherical n v) : A w ∈ spherical n v :=
  mem_spherical.2 fun k p => congr($(c k p) w).symm.trans congr(A $(mem_spherical.1 o k p))

theorem flatOp_commute (c : ∀ x, Commute A (right (flatAt v x))) : Commute (flatOp v h m) A := ((unitary_comp (flatAt v)).commute_op c).symm

theorem flatOp_cusp : Commute (flatOp v h m) (cusp n E).starProjection :=
  flatOp_commute fun x => ((stable_cusp (U := .univ)).central.1 (flatAt v x) (Set.mem_univ _)).1

theorem central_flatOp [NeZero n] (o : ∀ g ∈ U, comp v g ∈ maximalCompact n v) : Central U (flatOp v h m) :=
  ⟨fun g p => ⟨commute_flatOp (o g p), commute_flatOp (by simpa using o g p)⟩, fun χ => flatOp_commute fun x => commute_weight <| by
    have this (s) : detPos (ray s : GA n E) = s := by
      apply neg_injective; apply Real.exp_injective
      rw [detPos, ← inorm_eq_exp, ray, Matrix.GeneralLinearGroup.det_scalar, map_pow, inorm_realIdele, ← Real.exp_nat_mul]
      simp [mul_div_cancel₀, NeZero.ne n]
    rw [flatAt_apply, detPos_mul, this, add_neg_cancel]⟩

theorem Central.excess (c : Central U A) : Central U (excess A) := ⟨fun g o => (c.1 g o).imp (·.cfc_real _) (·.cfc_real _), fun χ => (c.2 χ).cfc_real _⟩

theorem Stable.inf {M N : Submodule ℂ (L2 n E)} (s : Stable U M) (t : Stable U N) : Stable U (M ⊓ N) :=
  ⟨fun g o w => .imp (s.1 g o w) (t.1 g o w), fun χ w => .imp (s.2 χ w) (t.2 χ w)⟩

theorem stable_spherical (o : ∀ g ∈ U, comp v g ∈ maximalCompact n v) : Stable U (spherical n v) := by
  refine ⟨fun g p w e => mem_spherical.2 fun k q => ?_, fun χ w => spherical_map fun k q => commute_weight (detPos_matrixAt (by rw [mem_compact.1 q, Lat.level_std]))⟩
  replace p : comp v g⁻¹ ∈ maximalCompact n v := p.elim (by simpa using o g) (o _)
  conv_rhs => rw [← mem_spherical.1 e _ (mul_mem (mul_mem p q) (inv_mem p)), ← mul_inv_eq_iff_eq_mul.2 (mul_matrixAt g⁻¹ k)]
  simp only [← mul_apply_eq_comp, ← right.map_mul, inv_inv, mul_assoc, mul_inv_cancel_left]

end RamanujanBound.Change.Spectral
