import Gln.Reciprocity.FontaineMazur.Cover.Quadratic.BasePairing

noncomputable section

open MeasureTheory Real Set Filter Topology MetricLattice

namespace FontaineMazurTheory.Cover

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Places P law} {G : Ground Λ} {E E' : Bundle Λ} {d d' u R C τ M ε : ℝ} {S : (Pt K → ℝ) → E.Sub}
  {S' : (Pt K → ℝ) → E'.Sub} {D D' Ψ Ψ' : Pt K → ℝ} {c : ℝ → ℝ}

theorem IsPrecurve.sum_halfSquare_le (h : IsPrecurve V d S) (hD : IsBump D) (fin : (S D).FinDeg) {ι : Type*}
    {F : ι → Pt K → ℝ} (hF : ∀ i, IsBump (F i)) (finF : ∀ i, (S (D + F i)).FinDeg)
    (apart : Pairwise fun i j => ∀ x, F i x = 0 ∨ F j x = 0) (s : Finset ι) (adm : Admissible d (D + ∑ i ∈ s, F i)) :
    (S (D + ∑ i ∈ s, F i)).FinDeg ∧ ∑ i ∈ s, (halfSquare d S (D + F i) - halfSquare d S D) ≤
      halfSquare d S (D + ∑ i ∈ s, F i) - halfSquare d S D := by
  induction s using Finset.cons_induction with
  | empty => simpa
  | cons i s hi ih =>
    simp only [Finset.sum_cons] at adm ⊢
    have hB : IsBump (∑ i ∈ s, F i) := .sum fun i _ => hF i
    have zero : ∀ x, F i x = 0 ∨ (∑ i ∈ s, F i) x = 0 := fun x => or_iff_not_imp_left.2 fun ne =>
      (Finset.sum_apply ..).trans (Finset.sum_eq_zero fun j hj => (apart (ne_of_mem_of_not_mem hj hi) x).resolve_right ne)
    generalize ∑ i ∈ s, F i = B at *
    obtain ⟨finB, ih⟩ := ih (adm.mono fun x => by simpa using (hF i).apply_nonneg x)
    have sup : (D + F i) ⊔ (D + B) = D + (F i + B) := funext fun x => by
      rcases zero x with e | e <;> simp [e, hB.apply_nonneg x, (hF i).apply_nonneg x]
    have inf : (D + F i) ⊓ (D + B) = D := funext fun x => by
      rcases zero x with e | e <;> simp [e, hB.apply_nonneg x, (hF i).apply_nonneg x]
    have e₁ := h.map_sup (hD.add (hF i)).isDivisor (hD.add hB).isDivisor
    have e₂ := h.map_inf_of_admissible (hD.add (hF i)).isDivisor (hD.add hB).isDivisor (sup ▸ adm)
    have := IsDegree.supermodular Bundle.Sub.deg (finF i) finB
    rw [← e₁, ← e₂, sup, inf] at this
    refine ⟨by rw [← sup, e₁]; exact (finF i).inf finB, ?_⟩
    have hd := h.pos
    grw [ih]
    simp only [halfSquare, hD.wt_add hB, hD.wt_add (hF i), hD.wt_add ((hF i).add hB), (hF i).wt_add hB]
    linear_combination d * this

theorem IsTest.exists_pairing_comm (h : IsTest D) : ∃ f : ℝ → ℝ, Continuous f ∧
    ∀ b, Weil.IsTest b → ∫ x, Weil.pairing b x.u * D x = ∫ x : Pt K, f x.u * base b x := by
  refine ⟨_, h.integral_sheets.isSmooth.continuous_pairing, fun b hb => ?_⟩
  have := hb.isSmooth.continuous_pairing
  rw [Pt.integral_eq (h.integrable_mul (by fun_prop))]
  simp only [integral_const_mul]
  exact (Weil.form_comm hb.regular h.integral_sheets.regular).trans (deg_base (K := K) _).symm

theorem Controls.exists_cells (h : Controls G V (R + 1) C) (hS : IsWeakCurveIn G V d S) (hτ : 0 < τ)
    (hD : IsSmall u R τ D) (lt : C * (τ + τ) < d) {f : ℝ → ℝ} (hf : Continuous f)
    (eq : ∀ b, IsSmall u (R + 1) τ (base b : Pt K → ℝ) → crossTerm d S D (base b) = ∫ x : Pt K, f x.u * base b x)
    {r : ℝ} (hr : 0 < r) (pos : 0 < ε) : ∃ (n : ℕ) (F : Fin n → Pt K → ℝ) (κ : Fin n → K), |∑ i, deg (F i) - 1| ≤ ε ∧
      (∀ i, IsTestDivisor (F i) ∧ 0 < deg (F i) ∧ ∀ y, F i y ≠ 0 → dist y ⟨0, κ i⟩ < r) ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x : Pt K, |x.u - u| ≤ R →
        ∑ i, (halfSquare d S (D + left x (t • F i)) - halfSquare d S D) ≤ t * (f x.u + ε) := by
  have third : 0 < ε / 3 := by positivity
  have hd := hS.pos
  have hC := h.pos
  obtain ⟨r₁, hr₁, near⟩ := exists_radius_near hf u R third
  obtain ⟨g, test, g0, one, low, high⟩ := Weil.exists_test_deg_eq_one (neg_lt_self (lt_min hr (lt_min hr₁ one_pos)))
  have lives : ∀ v, g v ≠ 0 → |v| < r ∧ |v| < r₁ ∧ |v| < 1 := fun v hv => by
    rw [← lt_min_iff, ← lt_min_iff]
    exact abs_lt.2 ⟨not_le.1 (mt (low v) hv), not_le.1 (mt (high v) hv)⟩
  have hg := isTestDivisor_base (K := K) test g0
  obtain ⟨η, hη, small⟩ := exists_pos_mul_lt third (2 * (C * d * exp u) + 1)
  obtain ⟨n, F, y, le, ge, apart, hF⟩ := hg.isBump.exists_cells hr hη
  have sum : IsTestDivisor (∑ i, F i) := .sum fun i _ => (hF i).1
  have each : ∀ i, F i ≤ base g := fun i => (Finset.single_le_sum (fun i _ => (hF i).1.nonneg) (Finset.mem_univ i)).trans le
  have ne : ∀ {A : Pt K → ℝ}, IsTestDivisor A → A ≤ base g → ∀ x, A x ≠ 0 → g x.u ≠ 0 := fun hA le x hx =>
    (((hA.apply_nonneg x).lt_of_ne' hx).trans_le (le x)).ne'
  have tiny : ∀ {A : Pt K → ℝ}, IsTestDivisor A → A ≤ base g → ∀ᶠ t : ℝ in 𝓝[>] 0, IsSmall 0 1 τ (t • A) := fun hA le => by
    filter_upwards [self_mem_nhdsWithin, hA.eventually_normLE_smul hτ] with t (ht : 0 < t) norm
    exact ⟨hA.smul ht.le, .smul (fun x hx => by simpa using (lives _ (ne hA le x hx)).2.2.le) t, norm⟩
  have total := deg_sum (s := .univ) fun i _ => (hF i).1.integrable
  have le_one := sum.isDivisor.deg_mono hg.isDivisor le
  rw [deg_base, one] at ge le_one
  have : 0 < C * d * exp u * η := by positivity
  refine ⟨n, F, fun i => (y i).sheet, abs_le.2 ⟨by linarith, by linarith⟩, fun i => ⟨(hF i).1,
    (hF i).1.isBump.deg_pos (hF i).2.1.ne', fun z hz => ?_⟩, ?_⟩
  · rw [Pt.dist_eq]
    exact max_lt (by simpa using (lives _ (ne (hF i).1 (each i) z hz)).1) ((z.dist_sheet_le (y i)).trans_lt ((hF i).2.2 z hz))
  filter_upwards [self_mem_nhdsWithin, tiny hg le_rfl, tiny sum le, eventually_all.2 fun i => tiny (hF i).1 (each i),
    nhdsWithin_le_nhds (((continuous_mul_const (exp (u + R) * |Weil.form g g|)).tendsto' 0 0
      (zero_mul _)).eventually_le_const third)] with t (ht : 0 < t) s₁ s₂ s₃ s₄ x hx
  have add : ∀ {A : Pt K → ℝ}, IsSmall 0 1 τ A → IsSmall u (R + 1) (τ + τ) (D + left x A) := fun hA =>
    (hD.mono (by linarith) le_rfl).add (hA.left_of_near hx)
  have h₁ := hS.sum_halfSquare_le hD.isBump (h.isControlled hS (hD.mono (by linarith) (by linarith)) lt).finDeg
    (fun i => (s₃ i).isBump.left x) (fun i => (h.isControlled hS (add (s₃ i)) lt).finDeg) (fun i j ne z => by
      by_contra! both
      exact Set.disjoint_left.1 (apart ne) (subset_tsupport _ (right_ne_zero_of_mul both.1))
        (subset_tsupport _ (right_ne_zero_of_mul both.2))) .univ
  rw [← left_sum, ← Finset.smul_sum] at h₁
  replace h₁ := (h₁ (h.isControlled hS (add s₂) lt).admissible).2
  generalize ∑ i, F i = A at *
  have h₂ := h.halfSquare_le hS (add s₁) (add s₂) lt
  have e : ∫ z, |(D + left x (t • A)) z - (D + left x (t • base g)) z| = deg (left x (t • (base g - A))) :=
    congrArg deg (funext fun z => by
      simp only [Pi.add_apply, left_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, add_sub_add_left_eq_sub]
      rw [abs_sub_comm, ← mul_sub, abs_of_nonneg (mul_nonneg ht.le (sub_nonneg.2 (le _)))])
  rw [e, deg_left, deg_smul, deg_sub hg.integrable sum.integrable, deg_base, one, total] at h₂
  have hb := s₁.left_of_near hx
  rw [left_smul x (base g), left_base, ← base_smul] at hb h₂
  have h₃ := (eq _ hb).trans_le (hb.isDivisor.integral_mul_le (a := f x.u + ε / 3) (hb.integrable_mul (by fun_prop))
    fun z hz => by linarith [(abs_lt.1 (near _ z.u hx (lives _ (right_ne_zero_of_mul hz.ne')).2.1)).2])
  rw [crossTerm, hS.halfSquare_base hb.toIsTestDivisor (h.isControlled hS (hb.mono le_rfl (by linarith)) lt).admissible,
    Weil.form_smul_left, Weil.form_smul_right, Weil.form_translate, deg_base, Weil.deg_smul, Weil.deg_translate, one] at h₃
  have h₄ : t * (exp x.u * Weil.form g g) ≤ ε / 3 := le_trans (by
    gcongr t * ?_
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (exp_pos _).le).trans (by gcongr; linarith [le_abs_self (x.u - u)])) s₄
  linear_combination h₁ + h₂ + h₃ + t / 2 * h₄ + 2 * (C * d * exp u) * t * ge + t * small.le + t * hη.le + t / 6 * pos.le

theorem HasBoundedSlopes.frequently_integral_le_pairing (bounded : HasBoundedSlopes G V) (R : ℝ) : ∃ C > 0,
    ∀ {E : Bundle Λ} {d} {S : (Pt K → ℝ) → E.Sub}, IsWeakCurveIn G V d S → ∀ {u τ τ' D c}, 0 < τ → IsSmall u R τ D →
      IsSmall u R τ' (base c : Pt K → ℝ) → C * τ < d → ∀ ε > 0, ∃ᶠ Δ in thin K, IsTest Δ ∧
        ∫ x, probe d S D Δ x * base c x ≤ (∫ x, Weil.pairing c x.u * D x) + ε := by
  obtain ⟨C₁, pos₁, cross⟩ := bounded.crossTerm_base (R + 1)
  obtain ⟨C, ctl, hC⟩ := ((bounded.eventually_controls (R + 1)).and (eventually_ge_atTop C₁)).exists
  have := ctl.pos
  refine ⟨2 * C, by positivity, fun {E d S} hS u τ τ' D c hτ hD hc lt ε hε bad => ?_⟩
  obtain ⟨f, hf, comm⟩ := hD.exists_pairing_comm
  rw [comm c (hc.sheet 1)] at bad
  set v := ∫ x : Pt K, f x.u * base c x
  obtain ⟨r, hr, bad⟩ := eventually_thin.1 (bad.and (ctl.eventually_abs_probe_le hS hD (by nlinarith)))
  obtain ⟨η, hη, small⟩ := exists_pos_mul_lt hε (|v + ε| + deg (base c : Pt K → ℝ))
  obtain ⟨n, F, κ, total, hF, le⟩ := ctl.exists_cells hS hτ hD (by linarith) hf
    (fun b hb => (cross hS hτ (hD.mono (by linarith) le_rfl) hb (by nlinarith)).trans (comm b (hb.sheet 1))) hr hη
  have each : ∀ i, ∀ᶠ t : ℝ in 𝓝[>] 0,
      Integrable (fun x => (halfSquare d S (D + left x (t • F i)) - halfSquare d S D) * base c x) ∧
      t * deg (F i) * (v + ε) ≤ ∫ x, (halfSquare d S (D + left x (t • F i)) - halfSquare d S D) * base c x := fun i => by
    obtain ⟨test, pos, near⟩ := hF i
    filter_upwards [self_mem_nhdsWithin, bad _ (test.left (⟨0, κ i⟩)⁻¹).isBump (by simpa) fun x hx => by simpa using near _ hx]
      with t (ht : 0 < t) ⟨ge, cont⟩
    replace test := (test.left (⟨0, κ i⟩)⁻¹).toIsTest.smul t
    set φ := fun x => probe d S D (t • left (⟨0, κ i⟩)⁻¹ (F i)) x * base c x
    have int : Integrable φ := hc.livesNear.integrable_mul_of_continuousOn hc.continuous (cont test).1
    have e : ∀ x, (halfSquare d S (D + left x (t • F i)) - halfSquare d S D) * base c x = t * deg (F i) * φ (x * ⟨0, κ i⟩) :=
      fun x => by
        simp only [φ, probe, left_smul, left_left, mul_inv_cancel_right, deg_smul, deg_left, base_apply, Pt.mul_u, add_zero]
        field_simp
    simp only [e, integral_const_mul, integral_mul_right_eq_self]
    exact ⟨(int.comp_mul_right _).const_mul _, mul_le_mul_of_nonneg_left (le_of_not_ge fun h => ge ⟨test, h⟩) (by positivity)⟩
  obtain ⟨t, (ht : 0 < t), le, each⟩ := (eventually_mem_nhdsWithin.and (le.and (eventually_all.2 each))).exists
  have h₁ := Finset.sum_le_sum (s := .univ) fun i _ => (each i).2
  have int : Integrable fun x : Pt K => f x.u * base c x := hc.integrable_mul (by fun_prop)
  rw [← integral_finsetSum _ fun i _ => (each i).1] at h₁
  have h₂ := h₁.trans (integral_mono (g := fun x => t * (f x.u * base c x + η * base c x))
    (integrable_finsetSum _ fun i _ => (each i).1) ((int.add (hc.integrable.const_mul η)).const_mul t) fun x => by
      simp only [← Finset.sum_mul]
      rcases (hc.apply_nonneg x).eq_or_lt with zero | pos
      · rw [← zero]; simp
      · linear_combination base c x * le x (hc.livesNear x pos.ne'))
  rw [integral_const_mul, integral_add int (hc.integrable.const_mul η), integral_const_mul, ← Finset.sum_mul,
    ← Finset.mul_sum, mul_assoc] at h₂
  have h₃ : (∑ i, deg (F i)) * (v + ε) ≤ v + η * deg (base c : Pt K → ℝ) := le_of_mul_le_mul_left h₂ ht
  have h₄ : |(∑ i, deg (F i) - 1) * (v + ε)| ≤ η * |v + ε| := by rw [abs_mul]; gcongr
  linarith [(abs_le.1 h₄).1]

end FontaineMazurTheory.Cover
