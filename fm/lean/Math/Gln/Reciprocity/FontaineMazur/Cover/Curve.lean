import Gln.Reciprocity.FontaineMazur.Cover.Defs
import Gln.Reciprocity.FontaineMazur.Ground.Limit.Defs
import Gln.Reciprocity.FontaineMazur.Cover.DegreeLowering.Limit
import Gln.Reciprocity.FontaineMazur.Cover.FarFibre.RiemannRoch
import Gln.Reciprocity.FontaineMazur.Cover.WeakCurve.Fermat
import Gln.Reciprocity.FontaineMazur.Cover.DegreeLowering.Positivity
import Gln.Reciprocity.FontaineMazur.Cover.Divisor.Induction

noncomputable section

open MeasureTheory Real Set MetricLattice

namespace FontaineMazurTheory.Cover

variable {K : Type} [Group K] [SheetGroup K] {Λ Λ' : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Places P law} {Q : Form K} {E : Bundle Λ} {d a : ℝ} {S : (Pt K → ℝ) → E.Sub} {L D : Pt K → ℝ}

theorem IsPrecurve.dist_left_le_of_integral_le (h : IsPrecurve V d S) {D' : Pt K → ℝ} (hD : IsDivisor D)
    (hD' : IsDivisor D') {ε : ℝ} (le : ∫ x, |D x - D' x| ≤ d * ε) (x : Pt K) : dist (S (left x D)) (S (left x D')) ≤ ε :=
  le_of_mul_le_mul_left ((h.dist_le (hD.left x) (hD'.left x)).trans ((deg_left x |D - D'|).trans_le le)) h.pos

theorem isTest_iff_of_finite [Finite K] : IsTest D ↔ ∀ κ, Weil.IsTest fun u => D ⟨u, κ⟩ := ⟨IsTest.sheet, isTest_of_sheets⟩

namespace IsCurve

variable (h : IsCurve V Q d S)
include h

theorem finDeg (hD : IsTestDivisor D) (adm : Admissible d D) : (S D).FinDeg :=
  (h.slopesLE (a := 0) hD .zero (by simpa) (by simp)).3

theorem degGE_left (hD : IsTestDivisor D) (adm : Admissible d D) (x : Pt K) :
    (S (left x D)).DegGE (-((wt D - Q.prod D D / (2 * d)) * x.freq)) := by
  have e : Q.prod (left x D) (left x D) = x.freq * Q.prod D D := by
    rw [Form.prod, ← integral_mul_left_eq_self _ x]
    simp [Q.map_left hD.1, mul_assoc, integral_const_mul, Form.prod]
  have d0 := h.pos
  refine ⟨h.finDeg (hD.left x) (adm.left x), (mul_left_cancel₀ d0.ne' ?_).le⟩
  rw [h.deg_eq (hD.left x) (adm.left x), e, wt_left]
  field_simp; ring

theorem isWeakCurve : IsWeakCurve V d S := by
  have := h.isNeutral
  refine ⟨h.1, fun {D} hD => ?_, fun {χ} hχ ε pos => ?_⟩
  · refine hD.isDivisor.admissible_induction h.pos (p := fun D => ∀ ε > 0, ∃ C : ℝ, ∀ᶠ u in Filter.atTop,
      ∃ Y : E.Sub, dist Y (S (left (.central u) D)) ≤ ε ∧ Y.DegGE (-(C * exp u)))
      (fun D hD adm ε pos => ⟨_, .of_forall fun u => ⟨_, by simp [pos.le], h.degGE_left hD adm (.central u)⟩⟩)
      (fun D D' hD hD' a b ε pos => ?_) fun D hD near ε pos => ?_
    · obtain ⟨A, a⟩ := a _ (half_pos pos)
      obtain ⟨B, b⟩ := b _ (half_pos pos)
      refine ⟨A + B, (a.and b).mono fun u ⟨⟨Y, a, hY⟩, Z, b, hZ⟩ => ⟨_, ?_, (hY.inf hZ).mono (by linarith)⟩⟩
      rw [left_sup, h.map_sup (hD.left _) (hD'.left _)]
      exact (dist_inf_inf_le_add ..).trans (by linarith)
    · obtain ⟨F, hF, a, le⟩ := near _ (mul_pos h.pos (half_pos pos))
      exact (a _ (half_pos pos)).imp fun _ a => a.mono fun u => .imp fun Y => .imp_left fun a =>
        (dist_triangle_right ..).trans ((add_le_add a (h.dist_left_le_of_integral_le hD hF le _)).trans (add_halves ε).le)
  · obtain ⟨F, hF, le, -, near, -⟩ := hχ.exists_test_below (mul_pos h.pos pos)
    obtain ⟨e, -, adm⟩ := hF.isBump.exists_admissible
    have small : ∀ a {b : ℝ}, 0 < b → ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), t * a ≤ b := fun a b pos =>
      (((continuous_mul_const a).tendsto' 0 0 (zero_mul a)).eventually_le_const pos).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, small e h.pos, small (-Q.prod F F / (2 * d)) pos] with t (t0 : 0 < t) te tQ
    refine .of_forall fun u => ⟨_, le_of_mul_le_mul_left ((h.dist_le_of_le ((hF.smul t0.le).isDivisor.left _)
      ((hχ.smul t0.le).isDivisor.left _) (by gcongr)).trans ?_) h.pos,
      (h.degGE_left (hF.smul t0.le) ((adm.smul t0).mono_degree te) (.central u)).mono ?_⟩
    · simp only [deg_left, deg_smul]; linear_combination t * near
    · have e : Q.prod (t • F) (t • F) = t * t * Q.prod F F := by
        simp only [Form.prod, Q.map_smul hF.1, Pi.smul_apply, smul_eq_mul, mul_mul_mul_comm t _ t, integral_const_mul]
      have w : wt F ≤ wt χ := integral_mono hF.integrable_wt hχ.integrable_wt fun x =>
        mul_le_mul_of_nonneg_left (le x) x.frequency_pos₂.le
      rw [e, wt_smul, Pt.frequency_central]
      linear_combination t * exp u * (w + tQ) + t * pos.le

theorem val_eq (hD : IsDivisor D) : d * val (S D) = max (d - deg D) 0 := h.isWeakCurve.val_eq hD

theorem slopesGE (hL : IsTestDivisor L) (hD : IsTestDivisor D) (adm : Admissible d (L + D))
    (le : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, 0 < D x → a ≤ d * x.freq - (Q L x + t * Q D x)) :
    SlopesGE Bundle.Sub.deg (S (L + D)) (S L) a := Lowering.slopesGE_of_isCurve h hL hD adm le

theorem slopesLE_sections_base {N : ℝ → ℝ} (hN : Weil.Regular N) (h0 : 0 ≤ N) :
    SlopesLE Bundle.Sub.deg ⊥ (S (base N)) (-Weil.wt N) := h.slopesLE_bot_base hN h0

theorem rightTranslate (k : Pt K) : IsCurve V Q (k.freq * d) fun D => S (right k⁻¹ D) := by
  have adm : ∀ {D}, Admissible (k.freq * d) D → Admissible d (right k⁻¹ D) := fun a => by
    simpa [k.frequency_pos₂.ne'] using a.right k⁻¹
  refine ⟨h.toIsPrecurve.rightTranslate k, fun {D} hD a => ?_, fun {L D a} hL hD a' le => ?_⟩
  · have e : Q.prod (right k⁻¹ D) (right k⁻¹ D) = k⁻¹.freq * Q.prod D D := by
      simp only [Form.prod, Q.map_right hD.1, right_apply, mul_left_comm _ k⁻¹.freq]
      exact deg_right k⁻¹ fun x => Q D x * D x
    rw [mul_assoc, h.deg_eq (hD.right _) (adm a), e, wt_right, Pt.frequency_inv]
    field_simp
  · rw [right_add]
    refine h.slopesLE (hL.right _) (hD.right _) (right_add k⁻¹ L D ▸ adm a') fun t ht x hx =>
      le_of_eq_of_le ?_ (le t ht (x * k⁻¹) (pos_of_mul_pos_right hx k⁻¹.frequency_pos₂.le))
    rw [Q.map_right hL.1, Q.map_right hD.1, Pt.frequency_mul, Pt.frequency_inv]
    field_simp

theorem map {F : Bundle Λ} (e : Embedding E F) : IsCurve V Q d fun D => e.sub (S D) :=
  ⟨h.toIsPrecurve.map e, fun hD adm => by rw [e.deg_sub (h.finDeg hD adm), h.deg_eq hD adm], fun hL hD adm le => by
    simpa using e.lat_slopesLE (Y := E.o) (by simpa using h.slopesLE hL hD adm le)⟩

theorem sum_le_pairing (hD : IsTestDivisor D) {x : Pt K} (hx : D x = 0) (s : Finset (ℕ × ℤ)) :
    ∑ i ∈ s, log i.1 * (x.freq * min 1 ((i.1 : ℝ) ^ i.2)) * ∫ g, D (Pt.frob i.1 g ^ i.2 * x) ∂law.measure i.1 ≤
      Q D x := by
  obtain ⟨e, pos, adm⟩ := hD.isBump.exists_admissible
  simpa only [Lowering.primeTerm_eq] using Lowering.sum_primeTerm_le (h.rightTranslate (.central (log (e / d)))) hD
    (by rwa [Pt.frequency_central, exp_log (div_pos pos h.pos), div_mul_cancel₀ _ h.pos.ne']) hx s

end IsCurve

variable {G : Ground Λ} {G' : Ground Λ'} {φ : DepthHom Λ Λ'}

theorem _root_.FontaineMazurTheory.Ground.HasCurve.exists_curve (h : G.HasCurve V Q) (pos : 0 < d) :
    ∃ S : (Pt K → ℝ) → G.Sub, IsCurve V Q d S :=
  let ⟨_, h⟩ := h
  ⟨_, by simpa only [Pt.frequency_central, exp_log pos, mul_one] using h.rightTranslate (.central (log d))⟩

theorem _root_.FontaineMazurTheory.Ground.HasCurve.hasCurve_of_isIteratedLimit (h : G.HasCurve V Q) (later : G.IsIteratedLimit G' φ) : G'.HasCurve (V.map φ) Q := by
  induction later with
  | refl => exact h
  | limit L _ lim _ ih =>
    choose S hS using ih
    exact ⟨_, Lowering.isCurve_limit (fun i => (hS i).1) (Lowering.hasUpperSlopes_of_isCurve hS) one_pos L.1 lim⟩

end FontaineMazurTheory.Cover
