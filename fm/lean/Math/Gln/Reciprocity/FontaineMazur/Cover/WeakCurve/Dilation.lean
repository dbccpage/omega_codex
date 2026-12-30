import Gln.Reciprocity.FontaineMazur.Cover.Defs
import Gln.Reciprocity.FontaineMazur.Cover.Divisor.Basic
import Gln.Reciprocity.FontaineMazur.BaseCurve.ExactHeights

noncomputable section

open MeasureTheory Real Set MetricLattice

namespace FontaineMazurTheory

variable {Λ : DepthSpace} {P : PrimeDepths Λ} {E F : Bundle Λ} {T : (ℝ → ℝ) → E.Sub} {D D' : ℝ → ℝ} {d k l : ℝ}

namespace BaseCurve

open Weil

def dilate (k : ℝ) (D : ℝ → ℝ) : ℝ → ℝ := k • translate (-log k) D

@[simp] theorem dilate_apply (u : ℝ) : dilate k D u = k * D (u + log k) := by simp [dilate]

@[simp] theorem dilate_one : dilate 1 D = D := by ext; simp

theorem dilate_add : dilate k (D + D') = dilate k D + dilate k D' := by ext; simp [mul_add]

theorem dilate_smul : dilate k (l • D) = l • dilate k D := by ext; simp [mul_left_comm]

@[simp] theorem deg_dilate : deg (dilate k D) = k * deg D := by simp [dilate]

theorem _root_.FontaineMazurTheory.Weil.Regular.dilate (h : Regular D) (k : ℝ) : Regular (dilate k D) := (h.translate _).smul _

theorem _root_.FontaineMazurTheory.Weil.IsSmooth.dilate (h : IsSmooth D) (k : ℝ) : IsSmooth (dilate k D) := (h.translate _).smul _

section

variable (pos : 0 < k)
include pos

theorem dilate_dilate_inv : dilate k (dilate k⁻¹ D) = D := by ext; simp [pos.ne']

theorem dilate_sup : dilate k (D ⊔ D') = dilate k D ⊔ dilate k D' := by ext; simp [mul_max_of_nonneg _ _ pos.le]

theorem dilate_nonneg (h : 0 ≤ D) : 0 ≤ dilate k D := fun _ => mul_nonneg pos.le (h _)

theorem wt_dilate : wt (dilate k D) = wt D := by simp [dilate, wt_translate, exp_neg, exp_log pos, pos.ne']

theorem exactHeight_dilate : exactHeight d (dilate k D) = k * exactHeight (d / k) D := by
  rw [exactHeight, exactHeight, wt_dilate pos, deg_dilate, dilate, Q_smul, Q_translate, exp_neg, exp_log pos]
  field_simp

theorem fibreSlope_dilate (u : ℝ) : fibreSlope d (dilate k D) u = fibreSlope (d / k) D (u + log k) := by
  simp only [fibreSlope, dilate, pairing_smul, pairing_translate, exp_neg, exp_add, exp_log pos, sub_neg_eq_add]
  field_simp

protected theorem IsDivisor.dilate (h : IsDivisor D) : IsDivisor (dilate k D) := (h.translate _).smul pos.le

protected theorem Dominates.dilate {a δ : ℝ} (h : Dominates a δ D D') : Dominates a δ (dilate k D) (dilate k D') := by
  intro u hu
  have := mul_le_mul_of_nonneg_left (h (u + log k) (by simpa [pos] using hu)) pos.le
  rw [add_right_comm u, exp_add _ (log k), exp_add _ (log k), exp_log pos, ← min_mul_of_nonneg _ _ pos.le] at this
  rw [dilate_apply, dilate_apply]
  exact le_of_eq_of_le (by field_simp) this

end

protected theorem Apart.dilate {p : ℕ} (h : Apart p D D') (k : ℝ) : Apart p (dilate k D) (dilate k D') := fun u j =>
  (h (u + log k) j).imp (by simp +contextual) (by simp +contextual [add_right_comm u (log k)])

end BaseCurve

section

open Weil BaseCurve

structure IsBaseCurveOf (P : PrimeDepths Λ) (d : ℝ) (T : (ℝ → ℝ) → E.Sub) : Prop where
  isNeutral : E.IsNeutral
  val_eq : ∀ {D}, IsDivisor D → d * val (T D) = max (d - deg D) 0
  map_sup : ∀ {D D'}, IsDivisor D → IsDivisor D' → T (D ⊔ D') = T D ⊓ T D'
  fermat : ∀ {p : ℕ} {L D D'} {j : ℤ} {δ : ℝ}, p.Prime → IsDivisor L → IsDivisor D → IsDivisor D' →
    j ≠ 0 → 0 < δ → Dominates (j * log p) δ D D' → (T (L + D)).red (δ • P p) ≤ (T (L + D')).red (δ • P p)
  unramified : ∀ {p : ℕ} {L D D'} {δ : ℝ}, p.Prime → IsDivisor L → IsDivisor D → IsDivisor D' →
    0 < δ → Apart p D D' → contact (δ • P p) (T (L + D)) (T (L + D')) = 0
  degGE : ∀ {D}, IsTest D → 0 ≤ D → deg D < d → (T D).DegGE (-(exactHeight d D / d))

theorem isBaseCurveOf_one (one : E.dim = 1) : IsBaseCurveOf P 1 T ↔ IsBaseCurve P T :=
  ⟨fun h => ⟨h.1, fun hD => by simpa [one] using h.val_eq hD, h.map_sup, h.fermat, h.unramified, 1,
    fun _ hD h0 lt => by simpa [one, exactHeight] using h.degGE hD h0 (one ▸ lt)⟩,
  fun h => ⟨h.1, fun hD => by simpa [one] using h.val_eq hD, h.map_sup, h.fermat, h.unramified,
    fun hD h0 lt => by simpa [one] using h.degGE hD.regular h0 (one ▸ lt.le)⟩⟩

namespace IsBaseCurveOf

variable (h : IsBaseCurveOf P d T)
include h

protected theorem dilate (pos : 0 < k) : IsBaseCurveOf P (d / k) fun D => T (dilate k D) where
  isNeutral := h.1
  val_eq hD := by
    rw [div_mul_eq_mul_div, h.val_eq (hD.dilate pos), ← max_div_div_right pos.le]
    simp [sub_div, pos.ne']
  map_sup hD hD' := by rw [dilate_sup pos, h.map_sup (hD.dilate pos) (hD'.dilate pos)]
  fermat hp hL hD hD' hj hδ dom := by
    simpa only [dilate_add] using h.fermat hp (hL.dilate pos) (hD.dilate pos) (hD'.dilate pos) hj hδ (dom.dilate pos)
  unramified hp hL hD hD' hδ apart := by
    simpa only [dilate_add] using h.unramified hp (hL.dilate pos) (hD.dilate pos) (hD'.dilate pos) hδ (apart.dilate k)
  degGE {D} hD h0 lt := by
    rw [div_div_eq_mul_div, mul_comm, ← exactHeight_dilate pos]
    exact h.degGE ((hD.translate _).smul _) (dilate_nonneg pos h0) (by rwa [deg_dilate, ← lt_div_iff₀' pos])

theorem congr {T' : (ℝ → ℝ) → E.Sub} (eq : ∀ {D}, IsDivisor D → T D = T' D) : IsBaseCurveOf P d T' where
  isNeutral := h.1
  val_eq hD := eq hD ▸ h.val_eq hD
  map_sup hD hD' := by rw [← eq hD, ← eq hD', ← eq (hD.sup hD'), h.map_sup hD hD']
  fermat hp hL hD hD' := eq (hL.add hD) ▸ eq (hL.add hD') ▸ h.fermat hp hL hD hD'
  unramified hp hL hD hD' := eq (hL.add hD) ▸ eq (hL.add hD') ▸ h.unramified hp hL hD hD'
  degGE hD h0 := eq (.of_isTest hD h0) ▸ h.degGE hD h0

end IsBaseCurveOf

end

namespace Cover

open BaseCurve (dilate)

variable {K : Type} [Group K] {S : (Pt K → ℝ) → E.Sub}

theorem right_central_base (pos : 0 < d) : right (.central (log d)) (base D : Pt K → ℝ) = base (dilate d D) := by
  ext; simp [exp_log pos]

theorem isBaseCurve_right_iff (pos : 0 < d) (one : E.dim = 1) :
    (IsBaseCurve P fun D => S (right (.central (log d)) (base D))) ↔ IsBaseCurveOf P d fun D => S (base D) := by
  simp only [← isBaseCurveOf_one one, right_central_base pos]
  exact ⟨fun h => by simpa [BaseCurve.dilate_dilate_inv pos] using h.dilate (inv_pos.2 pos),
    fun h => by simpa [pos.ne'] using h.dilate pos⟩

variable [SheetGroup K] {law : FrobeniusLaw K} {V : Places P law}

theorem IsPrecurve.isBaseCurveOf (h : IsPrecurve V d S) : IsBaseCurveOf P d fun D => S (base D) :=
  (isBaseCurve_right_iff h.pos h.dim_eq).1 h.isBaseCurve

theorem IsPrecurve.isBaseCurve_dilate (h : IsPrecurve V d S) : IsBaseCurve P fun D => S (base (dilate d D)) := by
  simpa only [right_central_base h.pos] using h.isBaseCurve

end Cover

end FontaineMazurTheory
