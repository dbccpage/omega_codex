import Gln.GaussianModel.QuaternionForms.ValuedField.Law.Results
import Gln.GaussianModel.QuaternionForms.ValuedField.Residue.Results
import Gln.GaussianModel.QuaternionForms.Rings.TensorPowers

noncomputable section
namespace QuaternionForms.Rigid
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory
open scoped NNReal

variable {E : Type} [VField E] {x y e f : 𝒪 E} {s : ℝ≥0}

def vol (s : ℝ≥0) (x : 𝒪 E) : ℝ := s - lenTo s (x : E)

theorem integrable_rks (s : ℝ) (x : E) : IntegrableOn (rks · x) (Ioc 0 s) := ((monotone_rks x).intervalIntegrable (a := 0) (b := s)).1

theorem vol_eq (s) (x : 𝒪 E) : vol s x = ∫ r in Ioc (0 : ℝ) s, rks r (x : E) := by
  rw [vol, lenTo, integral_sub (integrable_const _) (integrable_rks ..)]; simp

theorem vol_nonneg (s) (x : 𝒪 E) : 0 ≤ vol s x := sub_nonneg.2 (lenTo_le s.2 _)
theorem vol_le (s) (x : 𝒪 E) : vol s x ≤ s := by simp [vol]
@[simp] theorem vol_zero : vol s (0 : 𝒪 E) = 0 := by simp [vol]
@[simp] theorem vol_smul (g : 𝔖) : vol s (g • x) = vol s x := by simp [vol]
theorem vol_mul_left (x y : 𝒪 E) : vol s (x * y) ≤ vol s x := sub_le_sub_left (lenTo_le_of_rks fun _ _ _ => rks_mul_int_le y.v_nonneg ..) _
theorem vol_mul_right (x y : 𝒪 E) : vol s (x * y) ≤ vol s y := sub_le_sub_left (lenTo_le_of_rks fun _ _ _ => rks_int_mul_le x.v_nonneg ..) _

theorem vol_eq_of_mul {a b c d : 𝒪 E} (h : a * x * b = y) (k : c * y * d = x) : vol s y = vol s x :=
  (h ▸ (vol_mul_left ..).trans (vol_mul_right ..) : vol s y ≤ _).antisymm (k ▸ (vol_mul_left ..).trans (vol_mul_right ..))

theorem vol_add (ex : e * x = x) (ey : e * y = 0) (xf : x * f = x) (yf : y * f = 0) : vol s (x + y) = vol s x + vol s y := by
  simp only [vol_eq, ← integral_add (integrable_rks ..) (integrable_rks ..)]
  congr! 2 with r
  exact rks_add_of_blocks e.v_nonneg f.v_nonneg (congrArg 𝒪.val ex) (congrArg 𝒪.val ey) (congrArg 𝒪.val xf) (congrArg 𝒪.val yf) r

theorem vol_idem_mul (p : e ⫫ x) (i : e * e = e) : vol s (e * x) = ‖(e : E)‖ * vol s x := by
  simp [vol_eq, rks_idem_mul (by apart : (e : E) ⫫ (x : E)) (mod_cast i) e.v_nonneg, integral_const_mul]

theorem mul_int {a b : E} {s r : ℝ} (h : s ≤ v a) (k : r ≤ v b) (l : 0 ≤ s + r) : 0 ≤ v (a * b) := le_v_mul_of_le h k l
theorem rks_mul_left (s : ℝ) (x y : 𝒪 E) : rks s (x * y : E) ≤ rks s (x : E) := rks_mul_int_le y.v_nonneg ..

theorem exists_coimage (x : 𝒪 E) : ∃ e : 𝒪 E, e * e = e ∧ x * e = x ∧ ‖(e : E)‖ = ‖(x : E)‖ ∧ ∀ y, x * y = 0 → e * y = 0 := by
  obtain ⟨b, p, q, -, i⟩ := exists_quasi_int (x : E)
  exact ⟨.mk _ i, by ext; simp [← mul_assoc, q], by ext; simp [← mul_assoc, p], rank_quasi_mul p, by simp +contextual [𝒪.ext_iff, mul_assoc, -𝒪.coe_inj]⟩

theorem dvd_of_rks (i : e * e = e) (h : ‖(e : E)‖ ≤ rks 0 (e * y : E)) : e * y ∣ e := by
  obtain ⟨w, k⟩ := mul_dvd_of_rank (a := red e) (b := red y) (by rw [← map_mul, rank_red, rank_red]; exact (rks_le_rank ..).trans h)
  obtain ⟨w, rfl⟩ := red_surjective w
  obtain ⟨u, c⟩ := (isUnit_red (a := e * y * w + (1 - e)).1 (by simp [← k, -isUnit_red])).exists_right_inv
  have := congrArg (e * ·) c
  exact ⟨w * u, by simpa [← mul_assoc, mul_add, mul_sub, i] using this.symm⟩

theorem dvd_of_vol (h : ∀ s, vol s x ≤ vol s (x * y)) : x * y ∣ x := by
  obtain ⟨e, i, m, n, -⟩ := exists_coimage x
  have k (r : ℝ) (p : 0 < r) (s : ℝ) (q : 0 ≤ s) : rks s (x : E) ≤ rks r (e * y : E) := by
    have a := add_le_lenTo_mul x.v_nonneg (e * y).v_nonneg q p.le
    rw [← 𝒪.coe_mul, ← mul_assoc, m] at a
    have b := (sub_le_sub_iff_left _).1 (h ⟨s + r, by positivity⟩)
    have c := lenTo_sub_le q (le_add_of_nonneg_right p.le) (x : E)
    have d := mul_le_lenTo r (e * y : E)
    replace a := a.trans b
    change _ + lenTo r (e * y : E) ≤ lenTo (s + r) (x : E) at a
    nlinarith
  have := dvd_of_rks (y := y) i <| n ▸ ge_of_tendsto ((tendsto_rks_right 0 _).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self))
    (eventually_nhdsWithin_of_forall fun r p => le_of_tendsto (tendsto_rks_atTop _) ((eventually_ge_atTop 0).mono (k r p)))
  simpa [← mul_assoc, m] using mul_dvd_mul_left x this

theorem vol_triangular (i : e * e = e) (t : e * x * y = 0) : vol s (x * y) + vol s (e * x) ≤ vol s x := by
  obtain ⟨b, p, q, l, r⟩ := exists_quasi_int (e * x : E)
  replace i : (e * e : E) = e := mod_cast i
  replace t : (e * x * y : E) = 0 := mod_cast t
  have o : (e * x * b * e * x : E) = e * x := by rwa [mul_assoc _ (e : E)]
  have j : IsIdempotentElem (e * x * b * e : E) := by simp only [IsIdempotentElem, ← mul_assoc]; rw [mul_assoc _ (e : E) e, i, o]
  have j' : IsIdempotentElem (b * (e * x) : E) := by rw [IsIdempotentElem, ← mul_assoc _ b, q]
  have w := le_v_sub v_one.ge (v_mul_nonneg l e.v_nonneg)
  obtain ⟨u, un, c⟩ := exists_isometry_conj j'.one_sub j.one_sub (le_v_sub v_one.ge r) w <| by
    rw [rank_one_sub j, rank_one_sub j', rank_quasi_mul p, ((rank_mul_le_left (e * x * b : E) e).trans (rank_mul_le_left ..)).antisymm]
    simpa only [o] using rank_mul_le_left (e * x * b * e : E) x
  have T := poleAt_triangular (a := x * u) j.one_sub w (by rw [sub_sub_cancel, ← mul_assoc, o, mul_assoc _ u, ← c, ← mul_assoc, mul_one_sub, ← mul_assoc _ b, p]; simp) s
  rw [sub_sub_cancel, ← mul_assoc, o, mul_assoc _ u, ← c, ← mul_assoc] at T
  have k (a : E) : poleAt s (a * u) = poleAt s a := by simp [un.poleAt_mul_right]
  have m := poleAt_mul_le_of_right (r := 0) y.v_nonneg s (x * (1 - b * (e * x)) : E)
  rw [mul_assoc, one_sub_mul, mul_assoc b, t, mul_zero, sub_zero, sub_zero] at m
  grw [k, k, k, ← m] at T
  have P (a : 𝒪 E) : poleAt s (a : E) = .ofReal (vol s a) := poleAt_eq_sub_lenTo a.v_nonneg s
  rwa [← 𝒪.coe_mul, ← 𝒪.coe_mul, P, P, P, ← ENNReal.ofReal_add (vol_nonneg ..) (vol_nonneg ..), ENNReal.ofReal_le_ofReal_iff (vol_nonneg ..)] at T

theorem pure_iff {m : ℝ} (l : ‖(x : E)‖ ≤ m) : (∀ r, vol (s + r) x = m * r) ↔ (s : ℝ) ≤ v (x : E) ∧ m ≤ rks s (x : E) := by
  have A (r : ℝ≥0) := le_lenTo_sub s.coe_nonneg (le_add_of_nonneg_right r.coe_nonneg) (x : E)
  simp only [vol, NNReal.coe_add]
  refine ⟨fun h => ?_, fun ⟨p, q⟩ r => ?_⟩
  · have z : lenTo s (x : E) = s := .symm (by simpa [sub_eq_zero] using h 0)
    refine ⟨s.coe_nonneg.eq_or_lt.elim (fun e => by simp [← e]) fun p => (le_v_iff_lenTo p).2 z,
      ge_of_tendsto ((tendsto_rks_right s _).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)) (eventually_nhdsWithin_of_forall fun r (p : _ < r) => ?_)⟩
    obtain ⟨r, rfl⟩ : ∃ d : ℝ≥0, s + d = r := ⟨⟨r - s, by linarith⟩, add_sub_cancel ..⟩
    nlinarith [A r, h r]
  · nlinarith [A r, lenTo_sub_le s.coe_nonneg (le_add_of_nonneg_right r.coe_nonneg) (x : E), lenTo_eq_self s.coe_nonneg p, r.coe_nonneg,
      (rks_le_rank (s + r) _).trans l]

theorem eventually_rks_lt {a : E} {ε : ℝ} (h : rks 0 a < ε) : ∀ᶠ s : ℝ≥0 in 𝓝[>] 0, rks s a < ε :=
  ((tendsto_rks_right 0 a).comp (tendsto_nhdsWithin_iff.2 ⟨(NNReal.continuous_coe.tendsto 0).mono_left nhdsWithin_le_nhds,
    .of_forall fun s => s.2⟩)).eventually_lt_const h

theorem exists_cut (s : ℝ) (a : E) : ∃ e : 𝒪 E, ‖(1 - e : E)‖ = rks s a ∧ s ≤ v (a * e) :=
  let ⟨b, h⟩ := exists_splits s a
  ⟨.mk _ (le_v_sub v_one.ge h.right), by simpa using h.rank_right, by simpa [mul_sub, mul_assoc] using h.rest⟩

end QuaternionForms.Rigid
