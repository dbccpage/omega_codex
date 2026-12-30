import Gln.Reciprocity.FontaineMazur.Cover.Defs
import Gln.Reciprocity.FontaineMazur.Cover.Divisor.PartitionOfUnity
import Gln.Reciprocity.FontaineMazur.Cover.Divisor.Norm
import Gln.Reciprocity.FontaineMazur.Ground.Slope.Basic

noncomputable section

open MeasureTheory Real Set Filter Topology MetricLattice

namespace FontaineMazurTheory.Cover.Lowering

open Bundle

variable {K : Type} [Group K] [SheetGroup K] (Q : Form K) (d : ℝ) {L D : Pt K → ℝ} {R τ ε a : ℝ}

def fibreSlope (L D : Pt K → ℝ) (t : ℝ) (x : Pt K) : ℝ := d * x.freq - (Q L x + t * Q D x)

def exactDegree (D : Pt K → ℝ) : ℝ := Q.prod D D / 2 - d * wt D

theorem continuous_fibreSlope (hL : IsTest L) (hD : IsTest D) :
    Continuous fun z : ℝ × Pt K => fibreSlope Q d L D z.1 z.2 := by
  have := Q.continuous hL; have := Q.continuous hD
  unfold fibreSlope; fun_prop

theorem fibreSlope_left (hL : IsTest L) (hD : IsTest D) (t : ℝ) (g x : Pt K) :
    fibreSlope Q d (left g L) (left g D) t x = fibreSlope Q d L D t (g⁻¹ * x) * g.freq := by
  obtain ⟨x, rfl⟩ := mul_left_surjective g x
  simp only [fibreSlope, Q.map_left hL, Q.map_left hD, inv_mul_cancel_left, Pt.frequency_mul]
  ring

theorem exists_abs_fibreSlope_le (hL : IsTest L) (hD : IsTest D) :
    ∀ᶠ C in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, 0 < D x → |fibreSlope Q d L D t x| ≤ C :=
  let ⟨C, h⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod hD.2).exists_bound_of_continuousOn
    (continuous_fibreSlope Q d hL hD).continuousOn
  (eventually_ge_atTop C).mono fun _ le t ht x hx => (h (t, x) ⟨ht, subset_tsupport _ hx.ne'⟩).trans le

@[simp] theorem exactDegree_zero : exactDegree Q d 0 = 0 := by simp [exactDegree, Form.prod]

theorem exactDegree_sub (hL : IsTest L) (hD : IsTest D) :
    exactDegree Q d L - exactDegree Q d (L + D) = ∫ x, fibreSlope Q d L D 2⁻¹ x * D x := by
  have := hL.integrable_mul (Q.continuous hL); have := hL.integrable_mul (Q.continuous hD)
  have := hD.integrable_mul (Q.continuous hL); have := hD.integrable_mul (Q.continuous hD)
  have := hD.integrable_wt
  simp only [exactDegree, fibreSlope, Form.prod, Q.map_add hL hD, hL.wt_add hD, Pi.add_apply, add_mul, mul_add,
    sub_mul, mul_assoc]
  simp (disch := fun_prop) only [integral_add, integral_sub, integral_const_mul]
  rw [Q.symm hD hL, ← wt]
  ring

theorem slab_induction (hL : IsTest L) (hD : IsSmall 0 R τ D) (pos : 0 < ε) {p : (Pt K → ℝ) → Prop} (zero : p 0)
    (step : ∀ B F x, ∀ t ∈ Icc (0 : ℝ) 1, IsSmall 0 R (τ + ε) B → IsSmall 0 R ε F → B + F ≤ D → 0 < D x →
      LivesNear x.u ε F →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ y, 0 < F y → |fibreSlope Q d (L + B) F s y - fibreSlope Q d L D t x| ≤ ε) →
      p B → p (B + F)) : p D := by
  obtain ⟨r, r0, near⟩ := Metric.uniformContinuousOn_iff.1 (((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    hD.hasCompactSupport).uniformContinuousOn_of_continuous (continuous_fibreSlope Q d hL hD.toIsTest).continuousOn)
    _ (half_pos pos)
  refine hD.path_induction (lt_min r0 pos) zero fun B F x hB hF le hx supp => ?_
  obtain ⟨C, hC, C0⟩ := ((exists_abs_fibreSlope_le Q 0 hB.1 hF.1).and (eventually_gt_atTop 0)).exists
  have FD : F ≤ D := (le_add_of_nonneg_left hB.2).trans le
  filter_upwards [hB.eventually_normLE_smul pos, hF.eventually_normLE_smul pos,
    Ioo_mem_nhdsGT (div_pos (half_pos pos) C0)] with s nB nF ⟨s0, small⟩ t t0 t1 le'
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨t0, by linarith⟩
  refine step _ _ x t ht ((hD.smul_of_le_one t0 ht.2).add ⟨hB.smul s0.le,
    (hD.livesNear.of_le hB.2 ((le_add_of_nonneg_right hF.2).trans le)).smul s, nB⟩)
    ⟨hF.smul s0.le, (hD.livesNear.of_le hF.2 FD).smul s, nF⟩ le' (hx.trans_le (FD x))
    (.smul (fun y hy => (Pt.abs_u_sub_le y x).trans (lt_min_iff.1 (supp y hy)).2.le) s) fun v hv y hy => ?_
  have hy : 0 < F y := pos_of_mul_pos_right hy s0.le
  have e : fibreSlope Q d (L + (t • D + s • B)) (s • F) v y = fibreSlope Q d L D t y + s * fibreSlope Q 0 B F v y := by
    have h₁ := hD.toIsTest.smul t
    have h₂ := hB.1.smul s
    simp only [fibreSlope, Q.map_add hL (h₁.add h₂), Q.map_add h₁ h₂, Q.map_smul hD.toIsTest, Q.map_smul hB.1,
      Q.map_smul hF.1]
    ring
  have h₁ := near (t, y) ⟨ht, subset_tsupport _ (hy.trans_le (FD y)).ne'⟩ (t, x)
    ⟨ht, subset_tsupport _ (hx.trans_le (FD x)).ne'⟩ (by simpa using (lt_min_iff.1 (supp y hy.ne')).1)
  rw [e, add_sub_right_comm, ← add_halves ε]
  refine (abs_add_le ..).trans (add_le_add h₁.le ?_)
  rw [abs_mul, abs_of_pos s0]
  exact (mul_le_mul_of_nonneg_left (hC v hv y hy) s0.le).trans ((lt_div_iff₀ C0).1 small).le

variable {ι : Type} {Λ : ι → DepthSpace} {E : ∀ i, Bundle (Λ i)}

def HasUpperSlopes (l : Filter ι) (f : ι → ℝ) (S : ∀ i, (Pt K → ℝ) → (E i).Sub) : Prop :=
  ∀ {L D a b}, IsTestDivisor L → IsTestDivisor D → Admissible d (L + D) →
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, 0 < D x → fibreSlope Q d L D t x ≤ a) → a < b →
    ∀ᶠ i in l, SlopesLE Sub.deg (S i (L + D)) (S i L) (b * f i)

variable {Q d} {l : Filter ι} {f : ι → ℝ} {S : ∀ i, (Pt K → ℝ) → (E i).Sub}

theorem HasUpperSlopes.eventually_deg_le (h : HasUpperSlopes Q d l f S) (d0 : 0 < d) (f0 : ∀ i, 0 < f i)
    (dims : ∀ i D, IsTestDivisor D → Admissible d D → d * val (S i D) = d - deg D)
    (hL : IsTestDivisor L) (hD : IsTestDivisor D) (adm : Admissible d (L + D))
    (low : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, 0 < D x → a ≤ fibreSlope Q d L D t x) (pos : 0 < ε) :
    ∀ᶠ i in l, ∀ X : (E i).Sub, X.FinDeg → X ≤ S i L →
      d * (X.deg - (X ⊓ S i (L + D)).deg - a * f i * relVal X (S i (L + D))) ≤
        (exactDegree Q d L - exactDegree Q d (L + D) - a * deg D + ε) * f i := by
  obtain ⟨R, -, τ, -, small⟩ := hD.exists_isSmall
  obtain ⟨η, η0, lt⟩ := exists_pos_mul_lt pos (3 * deg D)
  refine (slab_induction Q d hL.1 small η0 (p := fun B => ∀ᶠ i in l, ∀ X : (E i).Sub, X.FinDeg → X ≤ S i L →
    d * (X.deg - (X ⊓ S i (L + B)).deg - a * f i * relVal X (S i (L + B))) ≤
      (exactDegree Q d L - exactDegree Q d (L + B) - a * deg B + 3 * deg B * η) * f i) ?_ ?_).mono
    fun i h X fin le => (h X fin le).trans (by have := f0 i; gcongr)
  · exact .of_forall fun i X _ le => by simp [relVal, le]
  intro B F x t ht hB hF le hx _ near ih
  have hLB := hL.add hB.1
  have adm' : Admissible d (L + B + F) := adm.mono (by rw [add_assoc]; gcongr)
  have low := low t ht x hx
  set σ := fibreSlope Q d L D t x
  have mean := hF.isDivisor.le_integral_mul (f := fibreSlope Q d (L + B) F 2⁻¹) (a := σ - η)
    (hF.integrable_mul ((continuous_fibreSlope Q d hLB.1 hF.toIsTest).comp (.prodMk_right _)))
    fun y hy => by linarith [abs_le.1 (near 2⁻¹ (by norm_num) y hy)]
  rw [← exactDegree_sub Q d hLB.1 hF.toIsTest] at mean
  filter_upwards [ih, h (a := σ + η) (b := σ + 2 * η) hLB hF.1 adm'
    (fun s hs y hy => by linarith [abs_le.1 (near s hs y hy)]) (by linarith)] with i ih slab X fin hX
  have ih := ih X fin hX
  have step := mul_le_mul_of_nonneg_left (slab.deg_inf (fin.inf slab.finDeg_right) inf_le_right) d0.le
  have dim : d * relVal (X ⊓ S i (L + B)) (S i (L + B + F)) ≤ deg F := by
    refine (mul_le_mul_of_nonneg_left (relVal_mono inf_le_right le_rfl) d0.le).trans ?_
    rw [relVal_of_ge slab.le, mul_sub, dims i _ hLB (adm'.of_add_left hF.nonneg), dims i _ (hLB.add hF.1) adm',
      hLB.deg_add hF.1]
    linarith
  have dim := mul_le_mul_of_nonneg_left dim (mul_nonneg (show 0 ≤ σ + 2 * η - a by linarith) (f0 i).le)
  rw [← add_assoc L, hB.1.deg_add hF.1]
  simp only [relVal, inf_assoc, inf_of_le_right slab.le] at ih step dim ⊢
  linarith [mul_le_mul_of_nonneg_right mean (f0 i).le]

end FontaineMazurTheory.Cover.Lowering
