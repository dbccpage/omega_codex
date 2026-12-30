import Gln.Reciprocity.FontaineMazur.JetTransfer.ExactContact.SheetContact
import Gln.Reciprocity.FontaineMazur.JetTransfer.ExactContact.LowFrequencyConditions
import Gln.Reciprocity.FontaineMazur.Cover.DegreeLowering.Main

open Filter Topology MetricLattice CompleteMetricLattice MeasureTheory Real Set
open scoped NNReal
noncomputable section
namespace FontaineMazurTheory.Transfer
open Cover

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Cover.Places P law} {Q : Form K} {E W B : Bundle Λ} {d : ℝ} {S : (Pt K → ℝ) → E.Sub}

open DeRham Bundle Lowering

theorem eventually_le_pairing {c : ℝ → ℝ} (hc : Weil.IsTest c) (c0 : 0 ≤ c) {a : ℝ} (lt : a < Weil.deg c) :
    ∀ᶠ u in atTop, a * exp u ≤ Weil.pairing c u := by
  obtain ⟨C, le⟩ : ∃ C, ∀ u, |Weil.zeroTerm c u| ≤ C * exp (u / 2) :=
    Weil.exists_abs_zeroTerm_le.elim fun _ h => ⟨_, fun u => (h.2 c hc.isSmooth u).trans_eq (mul_right_comm ..)⟩
  filter_upwards [((tendsto_exp_atTop.comp (tendsto_id.atTop_div_const two_pos)).const_mul_atTop
    (sub_pos.2 lt)).eventually_ge_atTop C] with u (large : C ≤ _ * exp (u / 2))
  rw [hc.pairing_eq, show exp u = exp (u / 2) * exp (u / 2) by rw [← exp_add, add_halves]]
  linear_combination le_of_abs_le (le u) + exp (u / 2) * large + Weil.wt_nonneg c0

variable {N : ℝ → ℝ}

theorem eventually_slopesLE_low (h : IsCurve V Q (d + Weil.deg N) S) (hN : Weil.IsNullDivisor N) (zero : ∀ v, 2 ≤ v → N v = 0)
    {L D : Pt K → ℝ} (hL : IsTestDivisor L) (hD : IsTestDivisor D) (adm : Admissible d (L + D)) {a b : ℝ}
    (le : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, 0 < D x → fibreSlope Q d L D t x ≤ a) (lt : a < b) : ∀ᶠ u in atBot,
    SlopesLE Sub.deg (S (base (translate u N) + (L + D))) (S (base (translate u N) + L)) b := by
  obtain ⟨R, -, lives⟩ := (hL.add hD).isBump.exists_livesNear
  have livesD := lives.of_le hD.2 (le_add_of_nonneg_left hL.2)
  obtain ⟨κ, κ0, hκ⟩ := exists_pos_mul_lt (sub_pos.2 lt) (exp (0 + R))
  obtain ⟨c, ⟨test, c0, below⟩, large⟩ : ∃ c, (Weil.IsTest c ∧ 0 ≤ c ∧ c ≤ N) ∧ Weil.deg N - κ < Weil.deg c :=
    have ⟨F, hF, lim⟩ := hN.regular.exists_test_below hN.nonneg
    (lim.tendsto_deg.eventually_const_lt (sub_lt_self _ κ0)).exists.elim fun n h => ⟨_, hF n, h⟩
  obtain ⟨w, far⟩ := eventually_atTop.1 (eventually_le_pairing test c0 large)
  have hc : IsTestDivisor (base c : Pt K → ℝ) := isTestDivisor_base test c0
  filter_upwards [eventually_le_atBot (-R - 2), eventually_le_atBot (-R - w)] with u low low'
  have hM := hN.translate u
  have under : left (.central u) (base c) ≤ (base (translate u N) : Pt K → ℝ) := by rw [left_base]; exact fun _ => below _
  have slopes := h.slopesLE (a := b) ((hc.left (.central u)).add hL) hD
    (((adm.base_add hM.regular.integrable).mono_degree (by simp [add_comm])).mono (by rw [add_assoc]; gcongr)) fun t ht x hx => by
      have h1 := Q.map_left hc.1 (.central u) ((.central u)⁻¹ * x)
      rw [mul_inv_cancel_left, Q.map_base test, Pt.frequency_central] at h1
      have h2 := far ((.central u)⁻¹ * x).u (by simp [Pt.central]; linarith [abs_le.1 (livesD x hx.ne')])
      have h3 : exp u * exp ((.central u)⁻¹ * x).u = x.freq := by simp [← exp_add, Pt.central, Pt.freq]
      have h4 := le t ht x hx
      rw [Q.map_add (hc.left _).1 hL.1, h1]
      unfold fibreSlope at h4
      linear_combination h4 + exp u * h2 - (Weil.deg N - κ) * h3 + κ * livesD.frequency_le_of_livesNear hx.ne' + hκ.le
  have split {F} (hF : IsDivisor F) (le : F ≤ L + D) :
      S (base (translate u N)) ⊓ S (left (.central u) (base c) + F) = S (base (translate u N) + F) := by
    rw [← h.map_sup (isDivisor_base hM.nonneg hM.regular.integrable) ((hc.left _).isDivisor.add hF)]
    refine congrArg S (funext fun x => ?_)
    have : base (translate u N) x = 0 ∨ F x = 0 := (le_or_gt 2 (x.u - u)).imp (zero _) fun lt =>
      (lives.of_le hF.1 le).eq_zero (lt_abs.2 (.inr (by linarith)))
    have h1 := under x
    have h2 := (hc.left (.central u)).isDivisor.apply_nonneg x
    have h3 := hF.apply_nonneg x
    simp only [Pi.sup_apply, Pi.add_apply]
    grind
  simpa only [add_assoc, split (hL.add hD).isDivisor le_rfl, split hL.isDivisor (le_add_of_nonneg_right hD.2)] using
    slopes.inf_left (h.finDeg_base hM.regular hM.nonneg)

variable [Fintype K]

variable {G : Ground Λ}

variable (V Q d S) in
structure IsTypical (t : Tensor E G.toBundle B) : Prop extends IsCurve V Q d S where
  abs_sub_le : ∀ {y : K → RealFiltration G.Sub} {a u v b x ε : ℝ} {δ : Λ} {p : ℕ}, 0 ≤ δ → δ ≤ b • P p → 0 ≤ a →
    (∀ κ, (y κ).step (-a) = ⊤) → u ≤ v → a * (v - u) < d →
    (∀ᶠ d' in atTop, ∀ S', IsCurve V Q d' S' → |d' * sheetContact G.tensor S' δ (Ico u v) y - x| ≤ ε) →
    |d * sheetContact t S δ (Ico u v) y - x| ≤ ε

end FontaineMazurTheory.Transfer
