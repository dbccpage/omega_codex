import Gln.Reciprocity.FontaineMazur.JetTransfer.Curve.Generation
import Gln.Reciprocity.FontaineMazur.JetTransfer.Pencil.Basic
import Gln.Reciprocity.FontaineMazur.Marks.FrobeniusLaw
import Gln.Reciprocity.FontaineMazur.Windows.Frobenius

open Finset Filter Topology MetricLattice CompleteMetricLattice NumberField IsDedekindDomain Discrete CatZeroCone
open EuclideanCone ModP FontaineMazurTheory.Window
open Real (exp log)
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace FontaineMazurTheory.Transfer

variable {F : Type} [Field F] [NumberField F] [IsGalois ℚ F] {X : FiltrationCone F} {Λ : DepthSpace} {G : Ground Λ}
  [Registers G] {P : PrimeDepths Λ} {V : FieldDepths P F} (W : ReceivesPaths X G V) (ℓ : ℕ) [Fact ℓ.Prime]

namespace Plane

variable (κ : ℝ) (z : 𝓞 F)

def windowAt (a : DigitProfile) (x : Pt Gal(F/ℚ)) : RealFiltration G.Sub :=
  κ.toNNReal • W.window (fun _ => dilate (log κ + x.u) a) (form ℓ (.some (x.sheet • z)))

def movingAt (x : Pt Gal(F/ℚ)) : RealFiltration G.Sub :=
  windowAt W ℓ κ z (flat ℓ) x ∔ κ.toNNReal • W.point fun _ => opposite X ℓ

variable {κ} (pos : 0 < κ)
include pos

omit [IsGalois ℚ F] in
theorem smul_movingAt (x : Pt Gal(F/ℚ)) :
    (exp x.u).toNNReal • movingAt W ℓ κ z x = w' W ℓ (κ * exp x.u) (.some (x.sheet • z)) ∧
    (exp x.u).toNNReal • windowAt W ℓ κ z (steep ℓ) x = m W ℓ (κ * exp x.u) (.some (x.sheet • z)) := by
  simp only [movingAt, windowAt, w', w, m, smul_coneAdd, smul_smul, Real.log_mul pos.ne' (Real.exp_ne_zero _), Real.log_exp,
    Real.toNNReal_mul pos.le, mul_comm κ.toNNReal, and_self]

omit [IsGalois ℚ F] in
theorem step_movingAt (x : Pt Gal(F/ℚ)) (s : ℝ) :
    (movingAt W ℓ κ z x).step s = (w' W ℓ (κ * exp x.u) (.some (x.sheet • z))).step (s * exp x.u) := by
  rw [← (smul_movingAt W ℓ z pos x).1, RealFiltration.step_smul (by positivity), Real.coe_toNNReal _ (Real.exp_pos _).le,
    mul_div_cancel_right₀ _ (Real.exp_ne_zero _)]

theorem isFunction_windowAt {a : DigitProfile} (ha : a.IsSupportedIn 1 1 ℓ) (low : IsLow a) :
    IsFunction V.galois.toPlaces (windowAt W ℓ κ z a) where
  uniformContinuous γ := (EuclideanCone.lipschitzWith_smul _).uniformContinuous.comp
    ((W.uniformContinuous_window (alwaysFull_form X ha (.some (γ • z)))).comp
      ((uniformContinuous_const (b := log κ)).add uniformContinuous_id))
  congruent γ ε hε := by
    have conj (g : Gal(F/ℚ)) : (fun o k => g • form ℓ (.some z) o k) = form ℓ (.some (g • z)) := by
      funext o k
      simp only [form, OnePoint.elim_some, ← MulSemiringAction.toRingHom_apply, map_add, map_mul, map_natCast]
    filter_upwards [W.eventually_frobenius (a := fun _ => a) (U := form ℓ (.some z)) (ε := ε / κ ^ 2) (fun _ => low)
      (fun g => conj g ▸ alwaysFull_form X ha _) (by positivity)] with p hp g u
    have hδ (u) : 0 ≤ exp u • V.galois p g := smul_nonneg (Real.exp_pos u).le (V.galois.nonneg p g)
    have := (le_add_of_nonneg_right (defect_nonneg (hδ _) _ _)).trans (hp g 1 (log κ + u) γ)
    simp only [conj] at this
    simp only [pow_one, Nat.cast_one, one_mul, Real.exp_add, Real.exp_log pos, defect, size_smul, add_assoc, add_comm u] at this
    simp only [PlaceDepths.toPlaces_above_singleton, windowAt, defect, Pt.mul_u, Pt.mul_sheet, Pt.frob_u, Pt.frob_sheet, size_smul,
      EuclideanCone.norm_smul]
    rw [pairing_smul_left (hδ u), pairing_smul_right (hδ u), Real.coe_toNNReal _ pos.le, smul_smul κ]
    exact le_of_eq_of_le (by ring) ((mul_le_mul_of_nonneg_left this pos.le).trans_eq (by field_simp))

theorem isMoving_movingAt : IsMoving V.galois.toPlaces κ (movingAt W ℓ κ z) := by
  have base := isFunction_windowAt W ℓ z pos isSupportedIn_flat isLow_flat
  have ho := isOppositeInfo_point W ℓ
  have free := mul_zero (κ.toNNReal : ℝ) ▸ (W.htLE_opposite ho).smul κ.toNNReal
  have splits (x) : Splits (κ.toNNReal • W.point fun _ => opposite X ℓ) (κ.toNNReal • info _ (seed ℓ)) (windowAt W ℓ κ z (flat ℓ) x) := by
    have full := (alwaysFull_form (X := X) (ℓ := ℓ) isSupportedIn_flat (.some (x.sheet • z))).dilate (log κ + x.u)
    have := W.isCentered_window full
    exact (((ho.splits ((W.dependsOnVar_window full).mono fun _ _ e => by unfold form; rw [e])).smul _).smul_pair _).symm
  refine ⟨⟨fun γ => ?_, fun γ ε hε => (base.congruent γ ε hε).mono fun p hp g u => ?_⟩, fun x s => ?_, pos, fun γ ε hε => ?_⟩
  · exact (LipschitzWith.mk_one fun x y => dist_coneAdd_right_le x y _).uniformContinuous.comp (base.uniformContinuous γ)
  · exact (defect_coneAdd_of_splits (place_nonneg ..) (ho.isOpposite.smul _).symm free
      (by simpa using (W.htLE_info (uniform_seed ℓ).isLocal).smul κ.toNNReal) (splits _) (splits _)).trans_le (hp g u)
  · rw [step_movingAt W ℓ z pos]
    exact (abs_val_step_w'_le W (by positivity) _ _).trans_eq (by rw [abs_mul, Real.abs_exp, mul_div_mul_right _ _ (Real.exp_ne_zero _)])
  obtain ⟨C, hC⟩ := W.exists_near_window (alwaysFull_form X (ℓ := ℓ) isSupportedIn_flat (.some (γ • z))) (div_pos hε pos)
  refine ⟨κ * C * κ, fun u => ?_⟩
  obtain ⟨y, near, ht⟩ := hC (log κ + u)
  refine ⟨κ.toNNReal • y ∔ _, (dist_coneAdd_right_le ..).trans ?_, ?_⟩
  · rwa [windowAt, dist_smul_smul, Real.coe_toNNReal _ pos.le, ← le_div_iff₀' pos]
  · simpa only [Real.coe_toNNReal _ pos.le, Real.exp_add, Real.exp_log pos, add_zero, mul_assoc] using (ht.smul κ.toNNReal).coneAdd free

end Plane

theorem Plane.onCurve (Q : Cover.Form Gal(F/ℚ)) (z : 𝓞 F) {δ₀ : Λ} {p : ℕ} {b : ℝ} (pos : 0 < δ₀) (le : δ₀ ≤ b • P p) :
    (Plane.pencil W ℓ).OnCurve δ₀ (Short.filter G V.galois.toPlaces Q) Short.unit Short.jets fun γ => γ • z := by
  intro κ a δ ν a' δ' ε hκ ha hδ hν ha' hδ' hε
  have h := isMoving_movingAt W ℓ z hκ
  have above {t : ℝ} (ht : 0 < t) : t • δ₀ ≤ (t * b) • P p := mul_smul t b (P p) ▸ smul_le_smul_of_nonneg_left le ht.le
  have positive {t : ℝ} (ht : 0 < t) : 0 < t • δ₀ := (smul_nonneg ht.le pos.le).lt_of_ne' (smul_ne_zero ht.ne' pos.ne')
  have zero (x r) : weight ((windowAt W ℓ κ z (steep ℓ) x).truncate r) ((movingAt W ℓ κ z x).step 0) = 0 := by
    have := weight_truncate_m_A (ℓ := ℓ) W (κ * exp x.u) (.some (x.sheet • z)) ((exp x.u).toNNReal * r)
    rw [← (smul_movingAt W ℓ z hκ x).2, ← RealFiltration.smul_truncate, weight, EuclideanCone.inner_smul_right] at this
    rw [step_movingAt W ℓ z hκ, zero_mul]
    exact (mul_eq_zero.1 this).resolve_left (by positivity)
  rw [Short.eventually_iff]
  filter_upwards [h.eventually_generates Q 1 ha (positive hδ) (above hδ) hε,
    h.eventually_generates Q ν ha' (positive hδ') (above hδ') hε,
    h.eventually_follows Q (isFunction_windowAt W ℓ z hκ isSupportedIn_steep isLow_steep) zero 1 ha hε, self_mem_nhdsWithin]
    with η h1 h2 h3 η0
  filter_upwards [exists_of_choices (h1.and (h2.and h3)), eventually_gt_atTop (η * (Fintype.card Gal(F/ℚ) * a))] with d all lt S hS
  refine ⟨Short.isJets hS.toIsPrecurve 1 η0 lt, ?_⟩
  simpa only [step_movingAt W ℓ z hκ, Real.exp_log hν, Real.log_one, Real.exp_zero, mul_one, zero_mul, pencil_A, pencil_m, A, m,
    windowAt, add_zero] using all S hS

end FontaineMazurTheory.Transfer
