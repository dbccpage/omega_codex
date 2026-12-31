import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.ChartProperties
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.NullSetPrinciples
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Bands.Main
import Gln.GaussianModel.FormsAsCovers.SheafTests.Tubes.Main
import Gln.GaussianModel.AllRanks.VarietyProperties.PolytopeFibres

namespace FormsAsCovers.Graph
open Grand Grand.Limit NumberField IsDedekindDomain Tube Filter Topology Real
variable {n : ℕ} [HasField n] (v : HeightOneSpectrum (𝓞 (Fld n))) {c : Chain n}

theorem half_le_step : 2⁻¹ ≤ step v :=
  le_trans (by linarith [one_sub_inv_le_log_of_pos two_pos]) (log_le_log two_pos (mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v))

theorem step_pos' : 0 < step v := lt_of_lt_of_le (by simp) (half_le_step v)

theorem sharp_of_zFin {v} (h : 0 < c.zFin v) : c.z = 0 := c.z_nonneg.eq_or_lt'.resolve_right fun z => h.ne' (c.zFin_of_z_pos z v)

theorem prime_of_zFin {v} (h : 0 < c.zFin v) : v = c.prime := not_not.1 fun z => h.ne' (c.zFin_of_ne z)

theorem z_eq_of_fieldAnomaly {c' : Chain (base n)} (e : ∀ a : (Fld n)ˣ, c'.fieldAnomaly a = c.fieldAnomaly a) : c'.z = c.z := by
  have := (c'.fieldAnomaly_rat (k := 2) (Rat.cast_ofNat 2).symm).symm.trans ((e (.mk0 2 two_ne_zero)).trans (c.fieldAnomaly_rat (k := 2) (by simp)))
  simp [Chain.z, this]

theorem Pair.isFinite_det (p : Pair n) : IsFinite p.det ↔ IsFinite p.chain := by
  simp only [IsFinite, ← Chain.fieldMirror_z, z_eq_of_fieldAnomaly p.first, z_eq_of_fieldAnomaly p.second]

variable [IsPrincipalIdealRing (𝓞 (Fld n))]

theorem exists_uniformiser : ∃ (a : 𝓞 (Fld n)) (b : (Fld n)ˣ), b.1 = a ∧ Prime a ∧ log (FinitePlace.mk v b.1) = -step v ∧ ∀ w ≠ v, FinitePlace.mk w b.1 = 1 := by
  obtain ⟨a, e : v.asIdeal = .span {a}⟩ := (IsPrincipalIdealRing.principal v.asIdeal).1
  have z : a ≠ 0 := by simpa [e] using v.ne_bot
  refine ⟨a, .mk0 a (by simpa), rfl, (Ideal.span_singleton_prime z).1 (e ▸ v.isPrime), ?_, fun w ne =>
    (FinitePlace.norm_eq_one_iff_notMem _ w a).2 fun m => ne (HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top (by simpa [e])).symm)⟩
  refine (congrArg log (FinitePlace.norm_embedding_int (Fld n) v a)).trans ?_
  rw [v.intValuation_singleton z e, WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
  simp [step, WithZero.toAdd_unzero_eq_log]

theorem fieldAnomaly_uniformiser {v} {b : (Fld n)ˣ} (e : log (FinitePlace.mk v b.1) = -step v ∧ ∀ w ≠ v, FinitePlace.mk w b.1 = 1) (f : c.IsFixed) (z : c.z = 0) :
    c.fieldAnomaly b = c.zFin v * step v := by
  rw [f.fieldAnomaly_of_sharp z]
  obtain rfl | ne := eq_or_ne v c.prime
  exacts [by rw [e.1]; ring, by rw [e.2 _ ne.symm, c.zFin_of_ne ne]; simp]

theorem zFin_eq_of_fieldAnomaly {c' : Chain (base n)} (f : c.IsFixed) (f' : c'.IsFixed) (e : ∀ a : (Fld n)ˣ, c'.fieldAnomaly a = c.fieldAnomaly a) : c'.zFin v = c.zFin v := by
  obtain z | z := c.z_nonneg.eq_or_lt'
  · obtain ⟨-, b, -, -, k⟩ := exists_uniformiser v
    exact mul_right_cancel₀ (step_pos' v).ne' ((fieldAnomaly_uniformiser (n := base n) k f' ((z_eq_of_fieldAnomaly e).trans z)).symm.trans
      ((e b).trans (fieldAnomaly_uniformiser k f z)))
  · exact (c'.zFin_of_z_pos (z_eq_of_fieldAnomaly e ▸ z) v).trans (c.zFin_of_z_pos z v).symm

theorem Pair.zFin_det (p : Pair n) : p.det.zFin v = p.chain.zFin v := zFin_eq_of_fieldAnomaly v p.fixed p.det_fixed p.first

theorem Pair.zFin_det' (p : Pair n) : p.det.fieldMirror.zFin v = p.chain.fieldMirror.zFin v := zFin_eq_of_fieldAnomaly v p.fixed.isFixed_fieldMirror p.det_fixed.isFixed_fieldMirror p.second

variable {P : Type} [PairPlaces n P] {p : P} {h : linearGL n} {D : P → ℝ} {C : ℝ}

theorem isFinite_of_stays (s : Stays (seen p h)) : IsFinite (pair p).chain := s.sharp_view

noncomputable abbrev leg (p : P) : ℝ := (pair p).chain.zFin v * step v

noncomputable abbrev leg' (p : P) : ℝ := (pair p).chain.fieldMirror.zFin v * step v

theorem periods (s : Stays (seen p h)) :
    (min (leg v p) (exp (-position h.1) * leg' v p) < duration (seen p h) → exp (-position h.1) * leg' v p = leg v p) ∧ ∀ i,
    (∀ j ≠ i, 0 < left (seen p h) j) → (∀ j ≠ i, 0 < right (seen p h) j) → min (leg v p) (exp (-position h.1) * leg' v p) ≤ duration (seen p h) := by
  obtain ⟨a, b, e, prime, k⟩ := exists_uniformiser v
  rw [position, neg_neg, exp_log (𝔸.absDet_pos _), leg, leg', ← fieldAnomaly_uniformiser k (pair p).fixed (isFinite_of_stays s).1,
    ← fieldAnomaly_uniformiser k (pair p).fixed.isFixed_fieldMirror (by simpa using (isFinite_of_stays s).2)]
  exact ⟨s.fieldAnomaly_mirror (pair p).fixed h.2 e, fun _ => s.corner (pair p).fixed h.2 e prime⟩

theorem progression_of_stays [IsGauss (Fld n)] (s : Stays (seen p h)) (z : 0 < leg v p) : IsProgression (graph (pair p).det) (step v) (leg v p) (leg' v p) := by
  have z' : 0 < (pair p).chain.fieldMirror.zFin v := (Chain.zFin_nonneg _ v).lt_of_ne' fun e =>
    z.ne (by simpa only [leg', e, zero_mul, mul_zero, min_lt_iff, s.duration_pos, or_true, forall_const] using (periods v s).1)
  have := isProgression (pair p).det_fixed (v := v) (((pair p).zFin_det v).symm ▸ pos_of_mul_pos_left z (step_pos' v).le) (((pair p).zFin_det' v).symm ▸ z')
  rwa [(pair p).zFin_det v, (pair p).zFin_det' v] at this

omit [IsPrincipalIdealRing (𝓞 (Fld n))]

theorem leg_nonneg (p : P) : 0 ≤ leg v p := mul_nonneg (Chain.zFin_nonneg ..) (step_pos' v).le

theorem convex_pole : IsConvex (pole : P → ℝ) :=
  ((IsConvex.of_unit (neg_mem ((PairPlaces.chains P).unit _))).max .zero).div_const (log_nonneg one_le_two)

theorem unit_legs (s : Finset (HeightOneSpectrum (𝓞 (Fld n)))) : (fun p : P => ∑ v ∈ s, leg v p - (∑ v ∈ s, step v) / fdeg n * pole p) ∈ units P := by
  obtain ⟨φ, e⟩ := Export.exists_fibre s fun v _ => (step_pos' v).le
  convert (PairPlaces.chains P).unit φ.val using 2 with p
  exact .trans (by simp only [leg, mul_comm (step _)]; ring) (e _ (pair p).fixed).1

theorem unit_leg : (fun p : P => leg v p - step v / fdeg n * pole p) ∈ units P := by simpa using unit_legs {v}

theorem isVertical_of_leg (div : IsDivisor D) (pos : 0 ≤ D) (le : ∀ᶠ p in almost P, pole p = 0 → 0 < leg v p → D p ≤ C * leg v p) : IsVertical pole D :=
  have z (p : P) (l : 0 < leg v p) : pole p = 0 := sharp_of_zFin (pos_of_mul_pos_left l (step_pos' v).le)
  isVertical_of_le convex_pole (fun _ => Chain.z_nonneg _) (leg_nonneg v) (div_pos (step_pos' v) (mod_cast fieldDegree_pos n)) (unit_leg v)
    (fun p => (leg_nonneg v p).eq_or_lt'.imp_right (z p)) div pos (le.mono fun p k l => k (z p l) l)

theorem isVertical_of_two (div : IsDivisor D) (pos : 0 ≤ D)
    (le : ∀ᶠ p in almost P, pole p = 0 → 0 < (pair p).chain.zp 2 → D p ≤ C * (pair p).chain.zp 2) : IsVertical pole D :=
  have z (p : P) := mul_eq_zero.1 ((pair p).chain.z_mul_fibreWeight 2)
  isVertical_of_le convex_pole (fun _ => Chain.z_nonneg _) (fun p => (pair p).chain.fibreWeight_nonneg 2) (log_pos one_lt_two)
    (by convert (PairPlaces.chains P).unit (Chain.shrink (2 : ℕ) (Chain.origin n)) using 2 with p
        exact .trans (by simp [mul_comm]) ((pair p).chain.anomaly_nat two_ne_zero).symm)
    (fun p => (z p).symm) div pos (le.mono fun p k l => k ((z p).resolve_right l.ne') l)

end FormsAsCovers.Graph
