import Gln.Reciprocity.FontaineMazur.Cover.WeakCurve.Defs
import Gln.Reciprocity.FontaineMazur.Cover.Divisor.Basic
import Gln.Reciprocity.FontaineMazur.WeilPairing.NullDivisors.PositiveNullDivisor
import Gln.Reciprocity.FontaineMazur.Cover.Product.FreeDivisors

noncomputable section

open MeasureTheory Real Set Filter Topology

namespace FontaineMazurTheory.Cover

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {G : Ground Λ} {V : Places P law} {u C C' s R : ℝ} {D D' : Pt K → ℝ} {N : ℝ → ℝ}

variable (G V) in
def FreeAt (u C : ℝ) (D : Pt K → ℝ) : Prop := IsFree G V C (C * exp u) (left (.central u) D)

variable (G V) in
def FreeBy (C : ℝ) (D : Pt K → ℝ) : Prop := ∀ u, FreeAt G V u C D

namespace FreeAt

theorem isDivisor (h : FreeAt G V u C D) : IsDivisor D := by simpa using (IsFree.isDivisor h).left (.central u)⁻¹

theorem nonneg (h : FreeAt G V u C D) : 0 ≤ C :=
  let ⟨_, hc, _, le, _⟩ := h.exists_null
  (integral_nonneg hc.nonneg).trans le

theorem mono (h : FreeAt G V u C D) (le : C ≤ C') : FreeAt G V u C' D := IsFree.mono h le (by gcongr)

theorem zero : FreeAt G V u 0 0 := by simpa [FreeAt] using IsFree.zero

theorem add (h : FreeAt G V u C D) (h' : FreeAt G V u C' D') : FreeAt G V u (C + C') (D + D') :=
  (IsFree.add h h').mono le_rfl (add_mul ..).ge

theorem inf (h : FreeAt G V u C D) (h' : FreeAt G V u C D') : FreeAt G V u C (D ⊓ D') := IsFree.inf h h'

theorem smul_right (h : FreeAt G V (u + log s) C D) (pos : 0 < s) {k : Pt K} (one : 1 ≤ R) (le : k.freq ≤ R) :
    FreeAt G V u (s * R * C) (s • right k D) := by
  have C0 := h.nonneg
  have := IsFree.right h (.central (log s) * k)
  rw [← right_right, right_left, right_central, left_left, ← Pt.central_add, neg_add_cancel_comm_assoc,
    Pt.frequency_mul, Pt.frequency_central, exp_add, exp_log pos] at this
  exact this.mono (by gcongr) (by nlinarith [show 0 ≤ C * (exp u * s) by positivity])

theorem of_approx (h : FreeAt G V u C D') (le : D ≤ D') (hD : IsDivisor D)
    (near : ∀ ε > 0, ∃ F, FreeAt G V u C F ∧ ∫ x, |D x - F x| ≤ ε) : FreeAt G V u C D :=
  IsFree.of_approx (hD.left _) (h.exists_null.imp fun _ h => ⟨h.1, (left_mono _ le).trans h.2.1, h.2.2⟩) fun ε pos =>
    let ⟨F, hF, le⟩ := near ε pos
    ⟨_, hF, (deg_left (.central u) |D - F|).trans_le le⟩

theorem divide (h : FreeAt G V u C (base N + D)) (hN : Weil.IsNullDivisor N) (hD : IsBump D) :
    FreeAt G V u (2 * C) D := by
  have C0 := h.nonneg
  rw [FreeAt, left_add, left_base] at h
  exact (h.of_null_add (hN.translate _) (hD.isDivisor.left _)).mono le_rfl (by gcongr; linarith)

theorem of_touch (hD : IsDivisor D) (touch : ∀ x, ∃ F, (Continuous F ∧ FreeAt G V u C F ∧ D ≤ F) ∧ F x = D x) :
    FreeAt G V u C D := by
  obtain ⟨F₀, h₀, -⟩ := touch 1
  obtain ⟨s, sub, count, glb⟩ := exists_countable_upperSemicontinuous_isGLB (s := D)
    (𝓕 := {F | Continuous F ∧ FreeAt G V u C F ∧ D ≤ F}) (fun _ h => h.1.upperSemicontinuous)
    ⟨fun _ h => h.2.2, fun L h x => let ⟨F, hF, e⟩ := touch x; (h hF x).trans e.le⟩
  obtain ⟨F, range⟩ := (count.insert F₀).exists_eq_range (insert_nonempty ..)
  have mem : ∀ n, Continuous (F n) ∧ FreeAt G V u C (F n) ∧ D ≤ F n := fun n =>
    insert_subset (by exact h₀) sub (range ▸ mem_range_self n)
  let M : ℕ → Pt K → ℝ := fun n => n.rec F₀ fun n M => M ⊓ F n
  have hM : ∀ n, FreeAt G V u C (M n) ∧ D ≤ M n := fun n =>
    n.rec h₀.2 fun n ih => ⟨ih.1.inf (mem n).2.1, le_inf ih.2 (mem n).2.2⟩
  have anti : Antitone M := antitone_nat_of_succ_le fun _ => inf_le_left
  have lim : Tendsto M atTop (𝓝 D) := tendsto_atTop_isGLB anti ⟨forall_mem_range.2 fun n => (hM n).2,
    fun L h => glb.2 fun f hf => by
      obtain ⟨n, rfl⟩ := range.subset (mem_insert_of_mem _ hf)
      exact (h (mem_range_self (n + 1))).trans inf_le_right⟩
  refine h₀.2.1.of_approx h₀.2.2 hD fun ε pos => ?_
  obtain ⟨n, hn⟩ := ((integral_tendsto_of_tendsto_of_antitone (fun n => (hM n).1.isDivisor.2) hD.2
    (.of_forall fun x _ _ le => anti le x) (.of_forall (tendsto_pi_nhds.1 lim))).eventually_le_const
      (lt_add_of_pos_right _ pos)).exists
  refine ⟨M n, (hM n).1, ?_⟩
  simp only [fun x => abs_of_nonpos (sub_nonpos.2 ((hM n).2 x)), neg_sub]
  rw [integral_sub (hM n).1.isDivisor.2 hD.2]
  linarith

end FreeAt

theorem FreeBy.add (h : FreeBy G V C D) (h' : FreeBy G V C' D') : FreeBy G V (C + C') (D + D') :=
  fun u => (h u).add (h' u)

theorem FreeBy.smul (h : FreeBy G V C D) (hs : 0 ≤ s) : FreeBy G V (s * C) (s • D) := fun u => by
  obtain rfl | pos := hs.eq_or_lt
  · simpa using FreeAt.zero
  · simpa using (h (u + log s)).smul_right pos (k := 1) le_rfl (by simp)

variable (G V)

theorem exists_freeBy_base (hN : Weil.IsSmooth N) (h0 : 0 ≤ N) : ∃ C, FreeBy G V C (base N) :=
  let ⟨C, _, h⟩ := exists_isFree_base V G hN h0
  ⟨C, fun u => by simpa [FreeAt] using h u 1 zero_le_one⟩

theorem exists_freeBy_multiples {f : ℝ → ℝ} (hf : Weil.IsTest f) {A : ℝ} (pos : 0 < A) :
    ∃ N C, Weil.IsNullDivisor N ∧ ∀ a, |a| ≤ A → FreeBy G V C (base (N + a • f)) := by
  obtain ⟨c, c0, le⟩ := (hf.smul A).regular.exists_abs_le_bell
  have hN := Weil.isNullDivisor_bell.smul c0.le
  obtain ⟨C₁, h₁⟩ := exists_freeBy_base G V (hN.smooth.add (hf.smul A).isSmooth) fun u =>
    neg_le_iff_add_nonneg'.1 (abs_le.1 (le u)).1
  obtain ⟨C₂, h₂⟩ := exists_freeBy_base G V (hN.smooth.sub (hf.smul A).isSmooth) fun u =>
    sub_nonneg.2 (abs_le.1 (le u)).2
  refine ⟨_, max C₁ C₂, hN, fun a ha => ?_⟩
  obtain ⟨l, r⟩ := abs_le.1 ha
  convert (FreeBy.smul (s := (A + a) / (2 * A)) (fun u => (h₁ u).mono (le_max_left C₁ C₂))
    (div_nonneg (by linarith) (by linarith))).add (FreeBy.smul (s := (A - a) / (2 * A))
    (fun u => (h₂ u).mono (le_max_right C₁ C₂)) (div_nonneg (by linarith) (by linarith))) using 1
  · field_simp; ring
  · ext; simp; field_simp; ring

theorem Free.exists_window (hR : 0 ≤ R) : ∃ χ, Weil.IsTest χ ∧ (∀ u, 0 ≤ χ u) ∧ (∀ u, χ u ≤ 1) ∧
    (∀ u, |u| ≤ R → χ u = 1) ∧ ∀ u, R + 1 ≤ |u| → χ u = 0 :=
  ⟨Weil.plateau 1 (-(R + 1)) R, Weil.isTest_plateau one_pos _ _, Weil.plateau_nonneg one_pos (by linarith),
    Weil.plateau_le_one _ _ _, fun u h => Weil.plateau_eq_one one_pos (by linarith [abs_le.1 h]) (abs_le.1 h).2,
    fun u h => (le_abs'.1 h).elim (Weil.plateau_of_le one_pos (by linarith)) (Weil.plateau_of_ge one_pos (by linarith))⟩

end FontaineMazurTheory.Cover
