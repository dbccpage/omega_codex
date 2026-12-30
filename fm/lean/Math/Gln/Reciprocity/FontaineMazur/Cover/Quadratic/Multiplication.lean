import Gln.Reciprocity.FontaineMazur.Cover.Quadratic.Lipschitz
import Gln.Reciprocity.FontaineMazur.Cover.Quadratic.ExponentialTails
import Gln.Reciprocity.FontaineMazur.Cover.Square.Jets
import Gln.Reciprocity.FontaineMazur.Cover.WeakCurve.Shift

noncomputable section

open MeasureTheory Real Set Filter Topology MetricLattice

namespace FontaineMazurTheory.Cover

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Places P law} {G : Ground Λ} {E E' : Bundle Λ} {d d' u R C σ τ θ ε a : ℝ} {S : (Pt K → ℝ) → E.Sub}
  {S' : (Pt K → ℝ) → E'.Sub} {A B D : Pt K → ℝ}

theorem IsSmall.exists_chain (hA : IsSmall u R σ A) (hB : IsSmall u R σ B) (le : A ≤ B) (lt : σ < τ) {f : Pt K → ℝ}
    (hf : ContinuousOn f {x | |x.u - u| ≤ R}) (hθ : 0 < θ) (pos : 0 < ε) :
    ∃ (n : ℕ) (L : ℕ → Pt K → ℝ) (x : ℕ → Pt K), L 0 = A ∧ L n = B ∧ (∀ i ≤ n, IsSmall u R τ (L i) ∧ A ≤ L i ∧ L i ≤ B) ∧
      (∀ i < n, L i ≤ L (i + 1) ∧ A (x i) < B (x i) ∧ (∀ y, L (i + 1) y - L i y ≤ θ) ∧
        ∀ y, L (i + 1) y - L i y ≠ 0 → dist y (x i) ≤ θ) ∧
      ∑ i ∈ .range n, (deg (L (i + 1)) - deg (L i)) * f (x i) ≤ (∫ y, f y * (B y - A y)) + ε := by
  have hΨ := hB.sub hA le
  obtain ⟨η, hη, small⟩ := exists_pos_mul_lt pos (deg (B - A))
  obtain ⟨r, hr, near⟩ := Metric.uniformContinuousOn_iff.1 ((isCompact_near u R).uniformContinuousOn_of_continuous hf) η hη
  obtain ⟨n, L, first, last, hL, step⟩ := hΨ.exists_path (sub_pos.2 lt)
    (((thin_le hθ).and (thin_dist_lt (lt_min hr hθ))).mono fun _ h _ => h)
  choose! ψ x hψ thin mem eq using step
  have close : ∀ i < n, ∀ y, left (x i) (ψ i) y ≠ 0 → dist y (x i) < r ∧ dist y (x i) < θ := fun i hi y hy => by
    simpa using (thin i hi).2 _ hy
  have lives : ∀ i ≤ n, LivesNear u R (L i) := fun i hi => hΨ.livesNear.of_le (hL i hi).1.nonneg (hL i hi).2.1
  refine ⟨n, fun i => A + L i, x, by simp [first], by simp [last], fun i hi => ?_, fun i hi => ?_, ?_⟩
  · obtain ⟨test, le, t, ht, norm⟩ := hL i hi
    refine ⟨⟨hA.toIsTestDivisor.add test, hA.livesNear.add (lives i hi), ?_⟩, le_add_of_nonneg_right test.nonneg,
      le_sub_iff_add_le'.1 le⟩
    convert ((hA.normLE.smul (sub_nonneg.2 ht.2)).add (hB.normLE.smul ht.1)).add norm using 1
    · ring
    · module
  · simp only [eq i hi, ← add_assoc, Pi.add_apply, add_sub_cancel_left]
    exact ⟨le_add_of_nonneg_right ((hψ i hi).left _).nonneg, sub_pos.1 (mem i hi), fun y => (thin i hi).1 _,
      fun y hy => (close i hi y hy).2.le⟩
  · refine (Finset.sum_le_sum fun i hi => ?_).trans
      ((Finset.sum_range_sub (fun i => (∫ y, f y * L i y) + η * deg (L i)) n).trans_le (by simp [first, last]; linarith))
    rw [Finset.mem_range] at hi
    have test := (hψ i hi).left (x i)
    have hLi := (hL i hi.le).1
    have live : LivesNear u R (left (x i) (ψ i)) := by simpa [eq i hi] using (lives (i + 1) hi).sub (lives i hi.le)
    have int := live.integrable_mul_of_continuousOn test.continuous hf
    have := test.isDivisor.le_integral_mul (a := f (x i) - η) int fun y hy => by
      linarith [(abs_lt.1 (near y (live y hy.ne') _ (hΨ.livesNear _ (mem i hi).ne') (close i hi y hy.ne').1)).1]
    simp only [eq i hi, ← add_assoc, (hA.toIsTestDivisor.add hLi).deg_add test, hLi.deg_add test, Pi.add_apply, mul_add,
      integral_add ((lives i hi.le).integrable_mul_of_continuousOn hLi.continuous hf) int]
    linarith

theorem IsControlled.jets {M : ℝ} (hA : IsControlled d S M A) (hB : IsControlled d S M B) (h : IsPrecurve V d S) (le : A ≤ B) :
    SlopesGE Bundle.Sub.deg (S B) (S A) (-M) ∧ SlopesLE Bundle.Sub.deg (S B) (S A) M ∧
      d * (val (S A) - val (S B)) = deg B - deg A :=
  have anti := h.anti hA.isBump.isDivisor hB.isBump.isDivisor le
  ⟨hA.slopesGE.quot hB.finDeg bot_le anti, hB.slopesLE.sub hA.finDeg anti le_top, by
    linarith [h.val_of_admissible hA.isBump.isDivisor hA.admissible, h.val_of_admissible hB.isBump.isDivisor hB.admissible]⟩

theorem Controls.eventually_jets (h : Controls G V (R + 1) C) (hS : IsWeakCurveIn G V d S) (hD : IsSmall u R τ D)
    (lt : C * τ < d) : ∀ᶠ Δ in thin K, IsTest Δ → ∀ x : Pt K, |x.u - u| ≤ R →
      SlopesGE Bundle.Sub.deg (S (D + left x Δ)) (S D) (-(C * d * exp u)) ∧
      SlopesLE Bundle.Sub.deg (S (D + left x Δ)) (S D) (C * d * exp u) ∧
      val (S D) - val (S (D + left x Δ)) = deg Δ / d ∧
      (S D).deg - (S (D + left x Δ)).deg = (d * (wt Δ / deg Δ) * x.freq - probe d S D Δ x) * (deg Δ / d) := by
  obtain ⟨τ', gt, lt'⟩ := h.exists_gt lt
  have hd := hS.pos
  filter_upwards [hD.eventually_add_left gt, thin_isBump, thin_deg_pos] with Δ small bump pos test x hx
  obtain ⟨ge, le, eq⟩ := (h.isControlled hS (hD.mono (by linarith) le_rfl) lt).jets (h.isControlled hS (small test x hx) lt')
    hS.toIsPrecurve (le_add_of_nonneg_right (bump.left x).nonneg)
  rw [hD.isBump.deg_add (bump.left x), deg_left] at eq
  refine ⟨ge, le, eq_div_of_mul_eq hd.ne' (by linarith), ?_⟩
  rw [probe, halfSquare, halfSquare, hD.isBump.wt_add (bump.left x), wt_left]
  field_simp
  ring

theorem HasBoundedSlopes.exists_shifts (bounded : HasBoundedSlopes G V) (R : ℝ) : ∀ᶠ C in atTop, ∀ {E E' : Bundle Λ} {d d' d₀}
    {S : (Pt K → ℝ) → E.Sub} {S' : (Pt K → ℝ) → E'.Sub}, IsWeakCurveIn G V d S → IsWeakCurveIn G V d' S' → 0 < d₀ → d₀ + d' = d →
    ∃ (F : ℝ → Bundle Λ) (T : ∀ v, (Pt K → ℝ) → (F v).Sub), (∀ v, IsWeakCurveIn G V d₀ (T v)) ∧
    ∀ {u τ₀ σ τ τ' θ a N A B D}, IsSmall u R τ₀ N → IsSmall u R σ A → IsSmall u R σ B → IsSmall u R τ' D → A ≤ B → σ < τ →
      0 < τ' → C * τ' < d' → C * (τ₀ + τ + τ') < d₀ → 0 < θ →
      (∀ v L L', IsSmall u R τ L → IsSmall u R τ L' → A ≤ L → L ≤ L' → L' ≤ B → SlopeTailLE θ (T v (N + L')) (T v (N + L)) a) →
      ∀ b s, ∀ ε > 0, ∀ᶠ v in atBot, ∀ᶠ Δ in thin K, IsTest Δ →
      (∀ x : Pt K, |x.u - u| ≤ R → A x < B x → SlopeMomentLE θ (S' (D + left x Δ)) (S' D) b) →
      d * slopeExcess Bundle.Sub.deg (S (N + B + D)) (S (N + A + D)) s + (halfSquare d S (N + B + D) - halfSquare d S (N + A + D)) ≤
        halfSquare d₀ (T v) (N + B) - halfSquare d₀ (T v) (N + A) + (∫ x, probe d' S' D Δ x * (B x - A x)) +
          (deg B - deg A) * (exp (θ * (a + b - s)) / θ) + ε := by
  obtain ⟨C₁, pos₁, raw⟩ := bounded.slopeDeficit_jets_le R
  filter_upwards [bounded.eventually_controls (R + 1), eventually_ge_atTop C₁] with C ctl hC E E' d d' d₀ S S' hS hS' hd₀ total
  have hd := hS.pos
  have hd' := hS'.pos
  have pos := ctl.pos
  have ctl₀ := ctl.mono (R' := R) (by linarith)
  have dega : ∀ v, d - Weil.deg (d' • translate v Weil.bell) = d₀ := fun v => by simp [← total]
  choose F e T shift hT using fun v =>
    hS.exists_shift ((Weil.isNullDivisor_bell.translate v).smul hd'.le) (by linarith [dega v])
  simp only [dega] at hT
  obtain ⟨W, -, ⟨t⟩⟩ := hS.exists_tensor hS'
  refine ⟨F, T, hT, fun {u τ₀ σ τ τ' θ a N A B D} hN hA hB hD le lt hτ' lt' lt₀ hθ tails b s ε hε => ?_⟩
  have hτ := hA.normLE.nonneg.trans_lt lt
  have hτ₀ := hN.normLE.nonneg
  have hA' := hA.mono le_rfl lt.le
  have hB' := hB.mono le_rfl lt.le
  have hΨ := hB.sub hA le
  have quarter : 0 < ε / 4 := by positivity
  filter_upwards [raw t hS hS' (by positivity) hτ' (hN.add hA') (hN.add hB') hD (lt'.trans_le' (by gcongr))
      (by grw [hC]; linarith) s (ε / 4 / d) (by positivity),
    (tendsto_exp_atBot.mul_const (d' * (deg B - deg A))).eventually_lt_const (u := ε / 4) (by simpa)] with v raw low
  filter_upwards [raw, ctl.eventually_jets hS' hD lt', ctl.eventually_abs_probe_le hS' hD lt', thin_deg_pos,
    ((tendsto_wt_div_deg_thin.const_sub 1).mul_const (d' * (wt B - wt A))).eventually_lt_const (u := ε / 4) (by simpa)]
    with Δ raw jets cont hΔ narrow test moments
  obtain ⟨r, hr, raw⟩ := raw test
  replace cont := (cont test).1
  have wta : Weil.wt (d' • translate v Weil.bell) = d' * exp v := by simp
  specialize dega v
  specialize shift v
  generalize d' • translate v Weil.bell = c at *
  have back : ∀ {L}, IsSmall u R τ L → d * val (S (base c + (N + L))) = d₀ - deg N - deg L ∧
      d * (S (base c + (N + L))).deg = halfSquare d₀ (T v) (N + L) - d₀ * (wt N + wt L) - d' * exp v * (d₀ - deg N - deg L) := by
    intro L hL
    have ctl := ctl₀.isControlled (hT v) (hN.add hL) (lt₀.trans_le' (by gcongr _ * ?_; linarith))
    have div := (hN.add hL).isDivisor
    have eq := (hT v).val_of_admissible div ctl.admissible
    rw [hN.isBump.deg_add hL.isBump] at eq
    rw [shift.val_eq div, shift.deg_eq div ctl.finDeg, dega, wta, halfSquare, hN.isBump.wt_add hL.isBump]
    exact ⟨by linarith, by linear_combination -d' * exp v * eq⟩
  set X := exp (θ * (a + b - s)) / θ
  let f : Pt K → ℝ := fun x => probe d' S' D Δ x + (X + s) - d' * (wt Δ / deg Δ) * x.freq
  obtain ⟨n, L, x, first, last, hL, step, sum⟩ := hA.exists_chain hB le lt (f := f) (by fun_prop) hr quarter
  specialize raw n (fun i => N + L i) x (by rw [first]) (by rw [last]) (fun i hi => hN.add (hL i hi).1)
    (fun i hi => add_le_add le_rfl (step i hi).1) (fun i hi => by simpa using (step i hi).2.2.1)
    (fun i hi => by simpa using (step i hi).2.2.2)
  have term : ∀ i ∈ Finset.range n, d * (d' / deg Δ) *
      t.productDeficit (S (base c + (N + L (i + 1)))) (S (base c + (N + L i))) (S' (D + left (x i) Δ)) (S' D) s ≤
      (deg (L (i + 1)) - deg (L i)) * f (x i) +
        (d * (S (base c + (N + L (i + 1)))).deg - d * (S (base c + (N + L i))).deg) := fun i hi => by
    rw [Finset.mem_range] at hi
    obtain ⟨h₁, ge, -⟩ := hL i hi.le
    obtain ⟨h₂, -, le⟩ := hL (i + 1) hi
    obtain ⟨mono, mem, -⟩ := step i hi
    have near := hΨ.livesNear _ (sub_pos.2 mem).ne'
    have tail := ((tails v _ _ h₁ h₂ ge mono le).sub (e v)).mono hθ (b := a) (by simp [shift.shift, wta]; positivity)
    rw [shift.sub_eq (hN.add h₁).isDivisor, shift.sub_eq (hN.add h₂).isDivisor] at tail
    have moment := moments _ near mem
    have prod := tail.product moment hθ t
    obtain ⟨-, -, e₁, e₂⟩ := jets test _ near
    have e₃ : deg (L (i + 1)) - deg (L i) = d * (val (S (base c + (N + L i))) - val (S (base c + (N + L (i + 1))))) := by
      linarith [(back h₁).1, (back h₂).1]
    grw [Tensor.productDeficit, slopeDeficit_eq _ prod.finLE, prod.le s]
    rw [t.val_sub_of_finLE tail.finLE moment.finLE, t.degree_sub Bundle.Sub.deg Bundle.Sub.deg tail.finLE moment.finLE, e₁, e₂, e₃]
    apply le_of_eq
    simp only [f, X]
    field_simp
    ring
  replace term := Finset.sum_le_sum term
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_range_sub fun i => d * (S (base c + (N + L i))).deg, first, last,
    (back hA').2, (back hB').2] at term
  have int : ∫ y, f y * (B y - A y) = (∫ y, probe d' S' D Δ y * (B y - A y)) + (X + s) * (deg B - deg A) -
      d' * (wt Δ / deg Δ) * (wt B - wt A) := by
    have i₁ := hΨ.livesNear.integrable_mul_of_continuousOn hΨ.continuous cont
    have i₂ := hΨ.integrable.const_mul (X + s)
    have := integral_sub (i₁.fun_add i₂) (hΨ.integrable_wt.const_mul (d' * (wt Δ / deg Δ)))
    rw [integral_add i₁ i₂, integral_const_mul, integral_const_mul] at this
    rw [← hB.toIsTest.deg_sub hA.toIsTest, ← hB.toIsTest.wt_sub hA.toIsTest]
    exact Eq.trans (by congr 1; ext y; simp only [f, Pi.sub_apply]; ring) this
  obtain ⟨-, fin, dim⟩ := (ctl₀.isControlled hS ((hN.add hA').add hD) (by linarith)).jets
    (ctl₀.isControlled hS ((hN.add hB').add hD) (by linarith)) hS.toIsPrecurve (by gcongr)
  rw [slopeDeficit_eq _ fin.finLE] at raw
  rw [(hN.add hA).isBump.deg_add hD.isBump, (hN.add hB).isBump.deg_add hD.isBump, hN.isBump.deg_add hA.isBump,
    hN.isBump.deg_add hB.isBump] at dim
  rw [halfSquare, halfSquare, (hN.add hA).isBump.wt_add hD.isBump, (hN.add hB).isBump.wt_add hD.isBump,
    hN.isBump.wt_add hA.isBump, hN.isBump.wt_add hB.isBump]
  linear_combination d * raw + term + sum + int - s * dim + low.le + narrow.le - (wt B - wt A) * total +
    mul_div_cancel₀ (ε / 4) hd.ne'

end FontaineMazurTheory.Cover
