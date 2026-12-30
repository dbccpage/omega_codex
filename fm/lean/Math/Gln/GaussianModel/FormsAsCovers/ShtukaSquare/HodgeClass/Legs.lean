import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.HodgeClass.Halving
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.HodgeClass.Periods
import Gln.GaussianModel.Ramanujan.Automorphic.Completions

noncomputable section
namespace FormsAsCovers.Blur.Hodge
open Grand Chain 𝔸 MeasureTheory Set Filter Topology NumberField
open Matrix hiding vec
open GaussianFoundations.Ideles (Adele Place)
open RamanujanBound.Cusp (GA)
variable {n : ℕ} [HasField n] {c : Chain n} {φ : Test (Fin n) ℝ} {v v' : Place (Fld n)} {R w : ℝ}

theorem fieldAnomaly_of_inTube (f : c.IsFixed) (z : c.z = 0) (t : c.InTube) {a : (Fld n)ˣ} (i : IsIntegral ℤ a.1) (u : c.fieldMirror.prime.valuation _ a.1 = 1) : c.fieldAnomaly a = 0 := by
  obtain ⟨s, S⟩ := c.inTube_iff_inner.1 t
  have z' : c.fieldMirror.z = 0 := by simpa using S.mirror.2.2 z
  have B : c.fieldMirror.Atomic (-s) := (atomic_smul _ _).2 S.mirror.1.1
  have e (φ) : c.before 1 (c.time 1 s) φ = c.G φ - c.fieldMirror.before 1 (c.fieldMirror.time 1 (-s)) (Test.realPartFourierTransform φ) := by
    rw [c.before_eq_upto 1 (S.1.time_mem 1), S.1.radius_time 1, before_eq_upto _ 1 (B.time_mem 1), B.radius_time 1, ← c.upto_add_mirror s,
      show c.fieldMirror.upto (-s) _ = _ from (c.mirror.carries_smul (twist n)).upto_eq (-s) _]
    simp [Test.twist_fmirror]
  have k : c.shift 1 a (c.time 1 s) = c.time 1 s := c.eq_of_before 1 (f.shift_mem 1 a (S.1.time_mem 1)) (S.1.time_mem 1) fun φ => by
    have p := f.before_shift 1 a (S.1.time_mem 1) φ
    have q := f.isFixed_fieldMirror.before_shift 1 a (B.time_mem 1) (multGL n a • Test.realPartFourierTransform φ)
    rw [e, f.G_mult, ← map_inv, Test.fmirror_multGL, inv_inv] at p
    rw [f.isFixed_fieldMirror.shift_eq_self 1 z' u (B.time_mem 1), inv_smul_smul, Test.act_apply, mulVec_zero, Test.realPartFourierTransform_apply_zero] at q
    linarith [e φ]
  refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds ((c.tendsto_upto_atBot (φ := (multGL n a)⁻¹ • origin n - origin n) (by simp)).comp (c.tendsto_radius 1))
    ((c.eventually_mem_times 1).mono fun t m => ?_)
  have := f.before_shift 1 a m (origin n)
  rw [Period.shift_eq_self 1 f z (S.1.time_mem 1) i k m, c.before_eq_upto 1 m, c.before_eq_upto 1 m] at this
  simp [this]

theorem of_zFin_pos (p : 0 < c.zFin v) : c.z = 0 ∧ c.prime = v :=
  ⟨c.z_nonneg.antisymm' (le_of_not_gt fun h => p.ne' (c.zFin_of_z_pos h v)), by_contra fun h => p.ne' (c.zFin_of_ne (Ne.symm h))⟩

theorem hasLeg_of_ne (f : c.IsFixed) (o : v ≠ v') (p : 0 < c.zFin v) (q : 0 < c.fieldMirror.zFin v') : HasLeg c v ∧ HasLeg c.fieldMirror v' := by
  obtain ⟨z, e⟩ := of_zFin_pos p
  obtain ⟨z', e'⟩ := of_zFin_pos q
  suffices IsProper c from ⟨⟨this, f, e⟩, this.isProper_fmirror, f.isFixed_fieldMirror, e'⟩
  refine ⟨z, by simpa using z', fun t => ?_⟩
  obtain ⟨a, m, k⟩ := SetLike.not_le_iff_exists.1 fun l => o (IsDedekindDomain.HeightOneSpectrum.ext (v.isMaximal.eq_of_le v'.isPrime.ne_top l))
  have ne : (a : Fld n) ≠ 0 := fun h => k (by simp [show a = 0 by simpa using h])
  have := fieldAnomaly_of_inTube f z t (a := .mk0 _ ne) a.2 (e' ▸ v'.valuation_eq_one_iff_notMem.2 k)
  rw [f.fieldAnomaly_of_sharp z, e, neg_eq_zero] at this
  exact (mul_neg_of_pos_of_neg p (Real.log_neg (FinitePlace.pos_iff.2 ne) (Period.mk_lt_one.2 ((v.valuation_lt_one_iff_mem a).2 m)))).ne this

theorem HasLeg.order_eq (h : HasLeg c v) (k : HasLeg c.fieldMirror v') {Λ Λ'} (f : HasFactor v Λ φ) (g : HasFactor v' Λ' (Test.realPartFourierTransform φ)) :
    c.G φ = φ 0 * lam v c Λ + (∫ x, φ x) * lam v' c.fieldMirror Λ' + divisor c φ := by
  rw [h.G_eq, h.period_eq f, ← Test.realPartFourierTransform_apply_zero, ← k.period_eq g, fmirror_eq, period_act]; simp [Test.twist_fmirror]

variable (v) in
def latticeOf (g : GL (Fin (frank n)) (v.adicCompletion (Fld n))) : Set (Vectors v) := (g.1 *ᵥ ·) '' {y | ‖y‖ ≤ 1}

@[simp] theorem latticeOf_one : latticeOf v 1 = {y | ‖y‖ ≤ 1} := by simp [latticeOf]

theorem isLattice_of (g) : IsLattice (latticeOf v g) := by
  have e : latticeOf v g = (g⁻¹.1 *ᵥ ·) ⁻¹' Metric.closedBall 0 1 := by
    rw [latticeOf, image_eq_preimage_of_inverse (g := (g⁻¹.1 *ᵥ ·)) (fun _ => by simp) fun _ => by simp]; ext; simp
  have k : IsCompact {y : Vectors v | ‖y‖ ≤ 1} := (isCompact_univ_pi fun _ => RamanujanBound.Cusp.isCompact_integers v).of_isClosed_subset (isClosed_le continuous_norm continuous_const)
    fun y l j _ => Valued.toNormedField.norm_le_one_iff.1 ((norm_le_pi_norm y j).trans l)
  refine ⟨k.image (by fun_prop),
    e ▸ (IsUltrametricDist.isOpen_closedBall 0 one_ne_zero).preimage (by fun_prop),
    (IsUltrametricDist.closedBall_openAddSubgroup (Vectors v) one_pos).1.comap g⁻¹.1.mulVecLin.toAddMonoidHom, e.symm⟩

open scoped Pointwise in
theorem smul_latticeOf {a : v.adicCompletion (Fld n)} (l : ‖a‖ ≤ 1) (g) : a • latticeOf v g ⊆ latticeOf v g := by
  rintro _ ⟨_, ⟨y, m, rfl⟩, rfl⟩
  exact ⟨a • y, (norm_smul a y).trans_le ((mul_le_of_le_one_left (norm_nonneg y) l).trans m), mulVec_smul ..⟩

structure IsModel (v' : Place (Fld n)) (Λ : Set (Vectors v)) (s t : ℝ) (φ : Test (Fin n) ℝ) : Prop extends IsTheta φ where
  apply_zero : φ 0 = s
  integral_eq : ∫ x, φ x = t
  factor : HasFactor v Λ φ
  factor' : HasFactor v' (latticeOf v' 1) (Test.realPartFourierTransform φ)

theorem IsModel.order_eq {Λ s t} (m : IsModel v' Λ s t φ) (h : HasLeg c v) (k : HasLeg c.fieldMirror v') :
    c.G φ = s * lam v c Λ + t * lam v' c.fieldMirror (latticeOf v' 1) + divisor c φ := by rw [h.order_eq k m.factor m.factor', m.apply_zero, m.integral_eq]

theorem IsModel.act {Λ : Set (Vectors v)} {s t} (m : IsModel v' Λ s t φ) {g : GA (frank n) (Fld n)} (e : RamanujanBound.Cusp.comp v' g = 1) :
    IsModel v' (((RamanujanBound.Cusp.comp v g).1 *ᵥ ·) '' Λ) s (absDet (resGL n g) * t) (resGL n g • φ) := by
  refine ⟨m.1.act _, by simpa using m.apply_zero, by rw [Test.integral_act, m.integral_eq]; rfl, m.factor.act g, ?_⟩
  let d : GA (frank n) (Fld n) := ((isUnit_transpose _).2 g⁻¹.isUnit).unit
  have k : (RamanujanBound.Cusp.comp v' d).1 = 1 := (show _ = (RamanujanBound.Cusp.comp v' g⁻¹).1ᵀ from rfl).trans (by rw [map_inv, e]; simp)
  rw [Test.fmirror_act, ← restrictScalarsGL_dual (h := d) rfl]
  exact .smul (by simpa only [k, one_mulVec, image_id'] using m.factor'.act d) _

theorem isModel_bell (good : (latticeDenominator n : 𝓞 (Fld n)) ∉ v.asIdeal) (good' : (latticeDenominator n : 𝓞 (Fld n)) ∉ v'.asIdeal) (p : 0 < R) {s} (l : 0 ≤ s) :
    IsModel v' (latticeOf v 1) s (s * R ^ n) (s • widen R (bell n)) := by
  refine ⟨(isTheta_bell.widen p).smul l, by simp, by rw [← Test.mirror_apply_zero, map_smul, mirror_widen p]; simp, ?_, ?_⟩ <;> rw [latticeOf_one]
  · exact (hasFactor_bell good p.ne').smul s
  · rw [map_smul, fmirror_widen_bell p]; exact ((hasFactor_bell good' (inv_pos.2 p).ne').smul _).smul s

theorem eventually_notMem (v : Place (Fld n)) : ∀ᶠ q : ℕ in atTop, q.Prime → ↑q ∉ v.asIdeal := by
  obtain ⟨p, h, -⟩ := Restrict.exists_below v
  filter_upwards [eventually_ne_atTop p.1] with q o k m
  exact o ((Nat.prime_dvd_prime_iff_eq p.2 k).1 ((h q).1 m)).symm

theorem HasLeg.anomaly_eq_zero (h : HasLeg c v) {q : ℕ} (o : ↑q ∉ v.asIdeal) : c.anomaly q = 0 :=
  (c.beginsSharp h.sharp).anomaly_eq_zero fun d => o (Ideal.mem_of_dvd _ (Nat.cast_dvd_cast d) (h.prime ▸ c.leg_mem_prime))

end FormsAsCovers.Blur.Hodge
