import Gln.Reciprocity.FontaineMazur.Local.Kernel.Defs
import Gln.Reciprocity.FontaineMazur.Local.Kernel.PairLattices
import Gln.Reciprocity.FontaineMazur.Cover.Curve
import Gln.Reciprocity.FontaineMazur.Cover.WeakCurve.BaseDivisors
import Gln.Reciprocity.FontaineMazur.Zeros.EulerCharacteristic.Convolution

noncomputable section

open MeasureTheory Set Real Filter Topology MetricLattice

namespace FontaineMazurTheory.Local.Kernel

open Cover

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {G : Ground Λ} {V : Places P law} {Q Q' : Form K} {C C' a d θ θ' : ℝ} {L D D' ξ : Pt K → ℝ} {x : Pt K}
  {S : (Pt K → ℝ) → G.Sub}

theorem form_zero (Q : Form K) (x : Pt K) : Q 0 x = 0 := by simpa using Q.map_smul IsTest.zero 0 x

theorem form_sub (Q : Form K) (h : IsTest D) (h' : IsTest D') (x : Pt K) : Q (D - D') x = Q D x - Q D' x := by
  rw [eq_sub_iff_add_eq, ← Q.map_add (h.sub h') h', sub_add_cancel]

theorem form_left (Q : Form K) (h : IsTest D) (g x : Pt K) : Q (left g D) x = g.freq * Q D (g⁻¹ * x) := by
  rw [← Q.map_left h, mul_inv_cancel_left]

theorem form_nonneg (h : G.HasCurve V Q) (hD : IsTestDivisor D) (hx : D x = 0) : 0 ≤ Q D x := by
  obtain ⟨S, hS⟩ := h
  simpa using hS.sum_le_pairing hD hx ∅

theorem Thin.mono (h : Thin θ x ξ) (le : θ ≤ θ') : Thin θ' x ξ :=
  ⟨fun y => (h.le y).trans le, fun y hy => (h.near y hy).trans le⟩

theorem eventually_apart (hx : x ∉ tsupport D) : ∀ᶠ θ in 𝓝[>] 0, ∀ ξ, Thin θ x ξ → ∀ y, D y = 0 ∨ ξ y = 0 := by
  obtain ⟨r, pos, h⟩ := Metric.eventually_nhds_iff.1 (notMem_tsupport_iff_eventuallyEq.1 hx)
  filter_upwards [Ioo_mem_nhdsGT pos] with θ hθ ξ thin y
  exact or_iff_not_imp_right.2 fun ne => h ((thin.near y ne).trans_lt hθ.2)

namespace Tame

protected theorem zero (h : 0 ≤ C) : Tame Q C 0 :=
  ⟨.zero, .zero, fun _ => h, fun x => by rw [form_zero, abs_zero]; positivity⟩

variable (h : Tame Q C D)
include h

theorem zero_le : 0 ≤ C := (h.nonneg 1).trans (h.le 1)

theorem mono (le : C ≤ C') : Tame Q C' D :=
  ⟨h.1, h.livesNear.mono le, fun x => (h.le x).trans le, fun x => (h.pairing x).trans (by gcongr)⟩

protected theorem add (h' : Tame Q C' D') : Tame Q (C + C') (D + D') :=
  ⟨h.1.add h'.1, (h.livesNear.mono (by linarith [h'.zero_le])).add (h'.livesNear.mono (by linarith [h.zero_le])),
    fun x => add_le_add (h.le x) (h'.le x), fun x => by
      rw [Q.map_add h.toIsTest h'.toIsTest]; linarith [abs_add_le (Q D x) (Q D' x), h.pairing x, h'.pairing x]⟩

protected theorem smul (ha : 0 ≤ a) (le : a * C ≤ C') (near : LivesNear 0 C' D) : Tame Q C' (a • D) :=
  ⟨h.1.smul ha, near.smul a, fun x => (mul_le_mul_of_nonneg_left (h.le x) ha).trans le, fun x => by
    rw [Q.map_smul h.toIsTest, abs_mul, abs_of_nonneg ha]; grw [h.pairing x, ← mul_assoc, le]⟩

protected theorem reflect : Tame Q (exp C * C) (reflect D) := by
  have h0 := h.zero_le
  have le : C ≤ exp C * C := le_mul_of_one_le_left h0 (one_le_exp h0)
  refine ⟨h.1.reflect, by simpa using h.livesNear.reflect.mono le, fun x => ?_, fun x => ?_⟩
  · by_cases z : D x⁻¹ = 0
    · simpa [z] using h0.trans le
    · exact mul_le_mul (by simpa using h.livesNear.frequency_le_of_livesNear z) (h.le _) (h.nonneg _) (by positivity)
  · have := x.frequency_pos₂
    rw [Zeros.pairing_reflect Q h.toIsTest, abs_mul, abs_of_pos this]
    grw [h.pairing, ← le, Pt.frequency_inv]
    exact le_of_eq (by field_simp; ring)

theorem admissible (lt : 2 * C * C < d) : Admissible d D := h.livesNear.admissible h.zero_le h.le lt

end Tame

theorem eventually_tame (h : G.HasCurve V Q) (hD : IsTestDivisor D) : ∀ᶠ C in atTop, Tame Q C D := by
  obtain ⟨c, hc, c0, le⟩ := hD.exists_abs_le_base
  have hb := isTestDivisor_base (K := K) hc c0
  have le : D ≤ base c := fun x => (le_abs_self _).trans (le x)
  obtain ⟨M, M0, hM⟩ := exists_abs_pairing_translate_le hc.isSmooth
  obtain ⟨B, hB⟩ := hb.hasCompactSupport.isCompact.exists_bound_of_continuousOn (Q.continuous hD.toIsTest).continuousOn
  obtain ⟨R, -, near⟩ := hD.exists_livesNear
  obtain ⟨A, -, hA⟩ := hD.isBump.exists_le
  filter_upwards [eventually_ge_atTop M, eventually_ge_atTop B, eventually_ge_atTop R, eventually_ge_atTop A] with C h₁ h₂ h₃ h₄
  refine ⟨hD, near.mono h₃, fun x => (hA x).trans h₄, fun x => ?_⟩
  have := x.frequency_pos₂
  by_cases mem : x ∈ tsupport (base c)
  · exact (hB x mem).trans (by nlinarith)
  have z := image_eq_zero_of_notMem_tsupport mem
  have z' : D x = 0 := ((le x).trans z.le).antisymm (hD.nonneg x)
  have up := form_nonneg h (hb.sub hD le) (x := x) (by rw [Pi.sub_apply, z, z', sub_zero])
  rw [form_sub Q hb.toIsTest hD.toIsTest, Q.map_base hc] at up
  have b : Weil.pairing c x.u ≤ M * (x.freq + 1) := by simpa [Pt.freq] using (le_abs_self _).trans (hM 0 x.u)
  rw [abs_of_nonneg (form_nonneg h hD z')]
  nlinarith

section

variable (h : IsCurve V Q d S) (hL : IsDivisor L) (hD : IsDivisor D) (hξ : IsDivisor ξ)
  (apart : ∀ y, D y = 0 ∨ ξ y = 0) (adm : Admissible d (L + D + ξ))
include h hL hD hξ apart adm

theorem pair_sup : S (L + D) ⊔ S (L + ξ) = S L := by
  rw [← h.map_inf_of_admissible (hL.add hD) (hL.add hξ) (adm.mono (sup_le (le_add_of_nonneg_right hξ.nonneg)
    (add_le_add (le_add_of_nonneg_right hD.nonneg) le_rfl)))]
  congr 1; ext y
  rcases apart y with e | e <;> simp [e, hD.apply_nonneg, hξ.apply_nonneg]

theorem pair_relVal : d * relVal (S (L + D)) (S (L + ξ)) = deg ξ := by
  rw [← h.relVal_add_of_admissible (hL.add hD) hξ adm, h.map_add_add hL hD hξ apart, relVal_of_ge inf_le_left, relVal]

end

theorem deg_jets (h : IsCurve V Q d S) (hL : IsTestDivisor L) (hξ : IsTestDivisor ξ) (adm : Admissible d (L + ξ)) :
    d * ((S L).deg - (S (L + ξ)).deg) = ∫ x, Lowering.fibreSlope Q d L ξ 2⁻¹ x * ξ x := by
  rw [← Lowering.exactDegree_sub Q d hL.toIsTest hξ.toIsTest, mul_sub, h.deg_eq hL (adm.of_add_left hξ.nonneg),
    h.deg_eq (hL.add hξ) adm]
  rfl

theorem integrable_fibreSlope (Q : Form K) (d t : ℝ) (hL : IsTest L) (hξ : IsTest ξ) :
    Integrable fun x => Lowering.fibreSlope Q d L ξ t x * ξ x := by
  have := Q.continuous hL; have := Q.continuous hξ
  exact hξ.integrable_mul (by unfold Lowering.fibreSlope; fun_prop)

theorem pair_gap (h : IsCurve V Q d S) (hL : IsTestDivisor L) (hD : IsTestDivisor D) (hξ : IsTestDivisor ξ)
    (apart : ∀ y, D y = 0 ∨ ξ y = 0) (adm : Admissible d (L + D + ξ)) :
    d * gap (S (L + D)) (S (L + ξ)) = ∫ y, Q D y * ξ y := by
  have e := integral_sub (integrable_fibreSlope Q d 2⁻¹ hL.toIsTest hξ.toIsTest)
    (integrable_fibreSlope Q d 2⁻¹ (hL.add hD).toIsTest hξ.toIsTest)
  rw [← deg_jets h (hL.add hD) hξ adm, ← deg_jets h hL hξ (adm.mono (add_le_add (le_add_of_nonneg_right hD.nonneg) le_rfl))] at e
  rw [gap, pair_sup h hL.isDivisor hD.isDivisor hξ.isDivisor apart adm, ← h.map_add_add hL.isDivisor hD.isDivisor hξ.isDivisor apart]
  refine Eq.trans (by ring) (e.symm.trans ?_)
  congr 1; ext y
  simp only [Lowering.fibreSlope, Q.map_add hL.toIsTest hD.toIsTest]; ring

end FontaineMazurTheory.Local.Kernel
