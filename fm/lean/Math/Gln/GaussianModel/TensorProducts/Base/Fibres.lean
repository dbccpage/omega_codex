import Gln.GaussianModel.TensorProducts.FibreProduct.Rational
import Gln.GaussianModel.AllRanks.Limit.DivisorSizes

noncomputable section
namespace GaussianTensorProducts
open Grand Grand.Limit Real Finset

section
variable {n d e q r : ℕ} {c : Chain n}

theorem z_eq_zero_of_zp_pos (h : 0 < c.zp d) : c.z = 0 := (mul_eq_zero.1 (c.z_mul_fibreWeight d)).resolve_right h.ne'

theorem leg_eq_of_zp_pos (pr : q.Prime) (h : 0 < c.zp q) : c.leg = q :=
  (Nat.prime_dvd_prime_iff_eq c.leg_prime pr).1 (by_contra fun k => h.ne' (c.fibreWeight_eq_zero k))

theorem primeFibre_eq_zero_of_ne (pr : q.Prime) (h : 0 < c.zp q) (pr' : r.Prime) (ne : r ≠ q) : c.zp r = 0 :=
  (c.fibreWeight_nonneg r).eq_of_not_lt' fun k => ne ((leg_eq_of_zp_pos pr' k).symm.trans (leg_eq_of_zp_pos pr h))

theorem Base.gauge_shrink (h : d ≠ 0) (φ : Test (Fin n) ℝ) (k) : (Chain.shrink d φ).gauge k ≤ (d * d : ℝ) ^ k * φ.gauge k := by
  have z : (d : ℚ) ≠ 0 := by simpa
  have one : (1 : ℝ) ≤ d := by simpa [Nat.one_le_iff_ne_zero]
  let a := Units.map (algebraMap ℚ 𝔸).toMonoidHom (Units.mk0 (d : ℚ) z)
  have D := Test.LevelSeminormBound.of_idele (ι := Fin n) (a := a) h ((𝔸.algebraMap_mem_multiples (r := d)).2 ⟨d * d, by simp [z]⟩)
    ((𝔸.algebraMap_mem_multiples (r := (d : ℚ)⁻¹)).2 ⟨1, by simp⟩)
  have x : a.1.1 = d := Rat.cast_natCast d
  have y : a⁻¹.1.1 = (d : ℝ)⁻¹ := Rat.cast_inv_nat d
  refine (D.gauge_le (φ := φ) (fun x => ?_) k).trans_eq ?_
  · exact (Chain.shrink_apply z ..).trans (congrArg φ (algebraMap_smul 𝔸 (d : ℚ) x).symm)
  · rw [x, y]; simp [one, inv_le_one_of_one_le₀]

end

namespace IsChains
variable {n : ℕ} {P ι : Type} [Divisors P] {c : P → Chain n} (h : IsChains c) {R : ι → ℝ} {q : ι → ℕ}
include h

theorem fibre_convex : IsConvex fun p => (c p).z := ((IsConvex.of_unit (neg_mem (h.unit _))).max .zero).div_const (log_nonneg one_le_two)

theorem prime_convex (d : ℕ) : IsConvex fun p => (c p).zp d := (IsConvex.of_unit (h.unit _)).max .zero

theorem prime_unit {d : ℕ} (z : d ≠ 0) : (fun p => (c p).zp d - log d * (c p).z) ∈ units P := by
  simpa only [mul_comm (log _), ← Chain.anomaly_nat _ z, Chain.anomaly] using h.unit _

theorem prime_size (b : Bounded R fun i => (q i : ℝ)) : BoundedSize R fun i p => (c p).zp (q i) := by
  obtain ⟨k, C, l⟩ := h.bound
  refine ⟨fun i => |C| * ((q i * q i + 1 : ℝ) ^ k * (Chain.origin n).gauge k), by bounded, fun i p => ?_⟩
  have g := (Chain.origin n).gauge_nonneg k
  have : (Chain.shrink (q i) (Chain.origin n)).gauge k ≤ (q i * q i + 1 : ℝ) ^ k * (Chain.origin n).gauge k := by
    obtain e | e := eq_or_ne (q i) 0
    · simp [e, Chain.shrink]
    grw [Base.gauge_shrink e]; gcongr; simp
  have m := (majorant_pos p).le
  have g' := (Chain.shrink (q i) (Chain.origin n)).gauge_nonneg k
  rw [norm_of_nonneg ((c p).fibreWeight_nonneg _)]
  refine (max_le (le_abs_self ((c p).anomaly (q i))) (abs_nonneg _)).trans ((l _ p).trans ?_)
  exact mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self C) this g' (abs_nonneg C)) m

end IsChains

variable {I P ι : Type} {n : I → ℕ} [Factors I n P] {R : ι → ℝ} {q : ℕ} {p : P} {S : Finset ℕ} {A B : Set ℕ}

def placesOver (A : Set ℕ) : Set P := {p | ∃ q ∈ A, q.Prime ∧ 0 < zp q p}

def zs (S : Finset ℕ) (p : P) : ℝ := ∑ q ∈ S, zp q p

theorem over_mono (h : A ⊆ B) : placesOver A ⊆ placesOver (P := P) B := fun _ ⟨q, m, k⟩ => ⟨q, h m, k⟩

theorem z_of_over : p ∈ placesOver A → z p = 0 | ⟨_, _, _, h⟩ => z_eq_zero_of_zp_pos h

theorem z_nonneg (p : P) : 0 ≤ z p := Chain.z_nonneg _
theorem z'_nonneg (p : P) : 0 ≤ z' p := Chain.z_nonneg _
theorem fibreWeight_nonneg (q) (p : P) : 0 ≤ zp q p := Chain.fibreWeight_nonneg ..
theorem zp'_nonneg (q) (p : P) : 0 ≤ zp' q p := Chain.fibreWeight_nonneg ..
theorem setFibre_nonneg (S) (p : P) : 0 ≤ zs S p := sum_nonneg fun q _ => fibreWeight_nonneg q p

theorem primeFibre_le_setFibre (m : q ∈ S) (p : P) : zp q p ≤ zs S p := single_le_sum (fun q _ => fibreWeight_nonneg q p) m

theorem zs_eq_zp_of_pos (pr : ∀ q ∈ S, q.Prime) (m : q ∈ S) (h : 0 < zp q p) : zs S p = zp q p :=
  sum_eq_single_of_mem q m fun r k => primeFibre_eq_zero_of_ne (pr q m) h (pr r k)

theorem setFibre_eq_zero_of_not_mem (pr : ∀ q ∈ S, q.Prime) (k : q.Prime) (m : q ∉ S) (h : 0 < zp q p) : zs S p = 0 :=
  sum_eq_zero fun r l => primeFibre_eq_zero_of_ne k h (pr r l) fun e => m (e ▸ l)

theorem setFibre_eq_zero_or_eq_primeFibre (pr : ∀ q ∈ S, q.Prime) (p : P) : (∀ q ∈ S, zp q p = 0) ∧ zs S p = 0 ∨ ∃ q ∈ S, 0 < zp q p ∧ zs S p = zp q p := by
  by_cases! h : ∀ q ∈ S, zp q p = 0
  · exact .inl ⟨h, sum_eq_zero h⟩
  obtain ⟨q, m, h⟩ := h
  exact .inr ⟨q, m, (fibreWeight_nonneg q p).lt_of_ne' h, zs_eq_zp_of_pos pr m ((fibreWeight_nonneg q p).lt_of_ne' h)⟩

@[fun_prop] theorem convex_z : IsConvex (z : P → ℝ) := (dets P).fibre_convex
@[fun_prop] theorem convex_z' : IsConvex (z' : P → ℝ) := (dets P).mirror.fibre_convex
@[fun_prop] theorem isConvex_zp₃ (q) : IsConvex (zp q : P → ℝ) := (dets P).prime_convex q
@[fun_prop] theorem convex_zp' (q) : IsConvex (zp' q : P → ℝ) := (dets P).mirror.prime_convex q
@[fun_prop] theorem isConvex_zs (S) : IsConvex (zs S : P → ℝ) := .sum fun q _ => isConvex_zp₃ q

theorem zp_sub_log_mul_z_mem_units (h : q ≠ 0) : (fun p => zp q p - log q * z p) ∈ units P := (dets P).prime_unit h
theorem zp'_unit (h : q ≠ 0) : (fun p => zp' q p - log q * z' p) ∈ units P := (dets P).mirror.prime_unit h

theorem setFibre_sub_sum_log_mul_mem_units (h : ∀ q ∈ S, q ≠ 0) : (fun p => zs S p - (∑ q ∈ S, log q) * z p) ∈ units P := by
  convert sum_mem fun q m => zp_sub_log_mul_z_mem_units (P := P) (h q m)
  simp [zs, sum_mul]

theorem class_fibreAt (h : q ≠ 0) : cl (zp q : P → ℝ) = (log q : ℂ) • cl z := by
  rw [← sub_eq_zero, ← cl_mul, ← cl_sub, cl_unit (zp_sub_log_mul_z_mem_units h)]

theorem cl_zp' (h : q ≠ 0) : cl (zp' q : P → ℝ) = (log q : ℂ) • cl z' := by
  rw [← sub_eq_zero, ← cl_mul, ← cl_sub, cl_unit (zp'_unit h)]

theorem class_fibreSum (h : ∀ q ∈ S, q ≠ 0) : cl (zs S : P → ℝ) = ((∑ q ∈ S, log q : ℝ) : ℂ) • cl z := by
  rw [← sub_eq_zero, ← cl_mul, ← cl_sub, cl_unit (setFibre_sub_sum_log_mul_mem_units h)]

theorem size_z : BoundedSize R fun _ (p : P) => z p := let ⟨M, h⟩ := (convex_z (P := P)).exists_size; ⟨_, .const M, fun _ => h⟩
theorem size_z' : BoundedSize R fun _ (p : P) => z' p := let ⟨M, h⟩ := (convex_z' (P := P)).exists_size; ⟨_, .const M, fun _ => h⟩
theorem boundedSize_zp {q : ι → ℕ} (b : Bounded R fun i => (q i : ℝ)) : BoundedSize R fun i (p : P) => zp (q i) p := (dets P).prime_size b
theorem size_zp' {q : ι → ℕ} (b : Bounded R fun i => (q i : ℝ)) : BoundedSize R fun i (p : P) => zp' (q i) p := (dets P).mirror.prime_size b

theorem Base.bounded_card {S : ι → Finset ℕ} {Q : ι → ℝ} (b : Bounded R Q) (h : ∀ i, ∀ q ∈ S i, (q : ℝ) ≤ Q i) : Bounded R fun i => (#(S i) : ℝ) :=
  counted_nat.bounded_card ((b.comp _).of_nonneg (fun _ => Nat.cast_nonneg _) fun x => h _ _ x.2.2)

theorem boundedSize_zs {S : ι → Finset ℕ} {Q : ι → ℝ} (b : Bounded R Q) (h : ∀ i, ∀ q ∈ S i, (q : ℝ) ≤ Q i) : BoundedSize R fun i (p : P) => zs (S i) p := by
  obtain ⟨M, m, s⟩ := boundedSize_zp (P := P) (q := fun x : Σ i, S i => x.2) ((b.comp Sigma.fst).of_nonneg (fun _ => Nat.cast_nonneg _) fun x => h _ _ x.2.2)
  obtain ⟨N, k, -, l⟩ := m.exists_uniform (R := R) Sigma.fst
  exact ⟨_, (Base.bounded_card b h).mul k, fun i => (SizeLE.sum (M := fun _ => N i) fun q m => (s ⟨i, q, m⟩).mono ((le_abs_self _).trans (l ⟨i, q, m⟩))).mono (by simp)⟩

@[simp] theorem z_flow (t) (p : P) : z (flow t p) = z p := by rw [z, det_flow, Chain.smul_z]
@[simp] theorem primeFibre_flow (t) (p : P) : zp q (flow t p) = zp q p := by rw [zp, det_flow, Chain.smul_fibreWeight]
@[simp] theorem setFibre_flow (t) (p : P) : zs S (flow t p) = zs S p := by simp [zs]
theorem z'_flow (t) (p : P) : z' (flow t p) = exp (-t) * z' p := by rw [z', det_flow, smul_mirror_z, absDet_dilation one_ne_zero, exp_neg]
theorem zp'_flow (t) (p : P) : zp' q (flow t p) = exp (-t) * zp' q p := by rw [zp', det_flow, smul_mirror_fibreAt, absDet_dilation one_ne_zero, exp_neg]
@[simp] theorem flow_mem_over (t) : flow t p ∈ placesOver A ↔ p ∈ placesOver A := exists_congr fun _ => by rw [primeFibre_flow]
@[simp] theorem preimage_over (t) : flow t ⁻¹' placesOver A = placesOver (P := P) A := Set.ext fun p => Set.mem_preimage.trans (flow_mem_over (p := p) (A := A) t)

end GaussianTensorProducts
