import Gln.Reciprocity.FontaineMazur.BaseCurve.DivisorSegment

open Real Set MetricLattice

namespace FontaineMazurTheory.IsBaseCurve

open Weil BaseCurve

variable {Λ : DepthSpace} {E : Bundle Λ} {P : PrimeDepths Λ} {S : (ℝ → ℝ) → E.Sub} {N L D : ℝ → ℝ} {a : ℝ}
  (hS : IsBaseCurve P S)

include hS

theorem deg_null_add (hN : IsNull N) (hN' : IsSmooth N) (hN0 : 0 ≤ N) (hD : IsTest D) (h0 : 0 ≤ D)
    (lt : deg (N + D) < E.dim) : (S (N + D)).deg = -exactHeight E.dim (N + D) := by
  have hG := NullAtEnds.of_isNull hN hN'
  have G0 := add_nonneg hN0 h0
  have reg := hN.regular.add hD.regular
  apply le_antisymm
  · have h := hS.deg_add_exactHeight_le hG hN0 hD h0 lt
    have h' := hS.deg_le_of_le hN.regular hN0 (hS.finDeg hN.regular hN0) le_rfl
    rw [hS.val_of_le (.of_regular hN.regular hN0) ((deg_mono hN.regular reg (le_add_of_nonneg_right h0)).trans lt.le)] at h'
    rw [exactHeight.eq_1 _ N, hN.Q_eq] at h
    linarith
  obtain ⟨K, rough⟩ := hS.exists_rough
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨θ, small, hθ, room⟩ := ((eventually_mul_lt |K| hε).and (Ioo_mem_nhdsGT (sub_pos.2 lt))).exists
  obtain ⟨r, hr, r0, -, rd, -, rQ⟩ := hD.exists_test_completion hθ 0
  have lt' : deg (N + D + r) < E.dim := by rw [deg_add reg hr.regular]; linarith
  have h := hS.deg_add_exactHeight_le (hG.add hD) G0 hr r0 lt'
  rw [← hN.Q_add_left (hD.add hr).regular, ← add_assoc] at rQ
  rw [exactHeight.eq_1 _ (N + D + r)] at h
  linarith [(rough _ (reg.add hr.regular) (add_nonneg G0 r0) lt').2, Q_nonneg (N + D + r),
    mul_le_mul (le_abs_self K) rQ (Q_nonneg _) (abs_nonneg K)]

theorem slopesLE_null_add (hN : IsNull N) (hN' : IsSmooth N) (hN0 : 0 ≤ N) (hL : IsTest L) (hL0 : 0 ≤ L)
    (hD : IsTest D) (h0 : 0 ≤ D) (lt : deg (N + L + D) < E.dim)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u, 0 < D u → fibreSlope E.dim (N + L + t • D) u ≤ a) :
    SlopesLE Bundle.Sub.deg (S (N + L + D)) (S (N + L)) a := by
  have hG := (NullAtEnds.of_isNull hN hN').add hL
  have G0 := add_nonneg hN0 hL0
  have fin := hS.finLE_of_regular_of_le hG.1.regular G0 (hG.add hD).1.regular (le_add_of_nonneg_right h0)
  refine ⟨fin.1, fin.2, fin.3, fun hX l l' => ?_⟩
  have e := hS.deg_null_add hN hN' hN0 (hL.add hD) (add_nonneg hL0 h0)
  rw [← add_assoc] at e
  linarith [hS.deg_le_path hG G0 hD h0 lt h hX l l', e lt, hS.deg_null_add hN hN' hN0 hL hL0
    ((deg_mono hG.1.regular (hG.add hD).1.regular (le_add_of_nonneg_right h0)).trans_lt lt)]

theorem slopesGE_null_add (hN : IsNull N) (hN' : IsSmooth N) (hN0 : 0 ≤ N) (hL : IsTest L) (hL0 : 0 ≤ L)
    (hD : IsTest D) (h0 : 0 ≤ D) (lt : deg (N + L + D) < E.dim)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u, 0 < D u → a ≤ fibreSlope E.dim (N + L + t • D) u) :
    SlopesGE Bundle.Sub.deg (S (N + L + D)) (S (N + L)) a :=
  hS.slopesGE_path ((NullAtEnds.of_isNull hN hN').add hL) (add_nonneg hN0 hL0) hD h0 lt h

theorem deg_eq (hD : IsTest D) (h0 : 0 ≤ D) (lt : deg D < E.dim) : (S D).deg = -exactHeight E.dim D := by
  simpa using hS.deg_null_add .zero .zero le_rfl hD h0 (by simpa)

theorem deg_eq_form (hD : IsTest D) (h0 : 0 ≤ D) (lt : deg D < E.dim) :
    (S D).deg = -(E.dim * wt D - form D D / 2) := by
  rw [hS.deg_eq hD h0 lt, form_eq hD.regular hD.regular, polar_self, exactHeight]; ring

theorem degGE (hD : Regular D) (h0 : 0 ≤ D) (le : deg D ≤ E.dim) : (S D).DegGE (-exactHeight E.dim D) := by
  rcases le.eq_or_lt with e | lt
  · exact ⟨hS.finDeg hD h0, by simp [hS.eq_bot (.of_regular hD h0) e.ge, exactHeight, e, Q_nonneg]⟩
  rw [exactHeight, ← one_mul (Q D)]
  exact hS.degGE_of_test (fun D hD h0 lt => ⟨hS.finDeg hD.regular h0, by rw [hS.deg_eq hD h0 lt, one_mul]; rfl⟩) hD h0 lt

theorem slopesLE (hL : IsTest L) (hL0 : 0 ≤ L) (hD : IsTest D) (h0 : 0 ≤ D) (lt : deg (L + D) < E.dim)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u, 0 < D u → fibreSlope E.dim (L + t • D) u ≤ a) :
    SlopesLE Bundle.Sub.deg (S (L + D)) (S L) a := by
  simpa using hS.slopesLE_null_add .zero .zero le_rfl hL hL0 hD h0 (by simpa) (by simpa only [zero_add] using h)

theorem slopesGE (hL : IsTest L) (hL0 : 0 ≤ L) (hD : IsTest D) (h0 : 0 ≤ D) (lt : deg (L + D) < E.dim)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u, 0 < D u → a ≤ fibreSlope E.dim (L + t • D) u) :
    SlopesGE Bundle.Sub.deg (S (L + D)) (S L) a := by
  simpa using hS.slopesGE_null_add .zero .zero le_rfl hL hL0 hD h0 (by simpa) (by simpa only [zero_add] using h)

end FontaineMazurTheory.IsBaseCurve
