import Gln.Reciprocity.FontaineMazur.JetTransfer.Curve.Dimension
import Gln.Reciprocity.FontaineMazur.JetTransfer.Curve.MovingFiltrations

open Finset Filter Topology MetricLattice CompleteMetricLattice RealFiltration
open Real (exp log)
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace FontaineMazurTheory.Transfer
open Cover

variable {Λ : DepthSpace} {G : Ground Λ} {K : Type} [Group K] [SheetGroup K] [Fintype K] {P : PrimeDepths Λ}
  {law : FrobeniusLaw K} {V : Cover.Places P law} {Q : Form K}

section FarPointMaximum
variable {W : Bundle Λ} {x : RealFiltration W.Sub} {δ δ' : Λ} {R : ℝ}

theorem isBounded_of_mem_Icc (hR : 0 ≤ R) (h : x ∈ Set.Icc (const (-R)) (const 0)) : x.IsBounded R := by
  have := Pairing.isBounded_sup (x.isBounded_truncate R.toNNReal) (x.isBounded_truncate R.toNNReal)
  rw [sup_idem, max_self, Real.coe_toNNReal _ hR] at this
  convert this using 1
  ext a
  have h1 := RealFiltration.le_def.1 h.1 a
  have h2 := RealFiltration.le_def.1 h.2 a
  rw [step_const] at h1 h2
  rw [step_truncate, Real.coe_toNNReal _ hR]
  split_ifs at h1 h2 ⊢ <;> first | rfl | exact top_unique h1 | exact bot_unique h2 | (exfalso; linarith)

theorem abs_pairing_indicator_sub_le (hδ : 0 ≤ δ) (hx : x.IsBounded R) (hR : 0 ≤ R) (Y Z : W.Sub) :
    |pairing δ (indicator Y) x - pairing δ (indicator Z) x| ≤ R * size δ * dist Y Z := by
  simpa only [pairing_indicator_eq_vol hδ hx, size_smul] using (boundedBy_filtLat hδ hx hR).abs_vol_sub_le Y Z

theorem pairing_indicator_le_of_depth (hδ : 0 ≤ δ) (le : δ ≤ δ') (hx : x.IsBounded R) (hR : 0 ≤ R) (Y : W.Sub) :
    pairing δ (indicator Y) x ≤ pairing δ' (indicator Y) x + R * (size δ' - size δ) * val Y := by
  have := Bundle.Lat.vol_mono (filtLat_le_vadd_filtLat hδ (hδ.trans le) hx hR) Y
  rw [pairing_indicator_eq_vol hδ hx, pairing_indicator_eq_vol (hδ.trans le) hx]
  simpa [abs_of_nonpos (sub_nonpos.2 le)] using this

theorem abs_isLUB_sub_le {α : Type*} [MetricSpace α] {s : Set α} {Ψ Φ : α → ℝ} {A : α} {c t e N N' : ℝ} (mem : A ∈ s)
    (h : IsLUB (Ψ '' s) N) (h' : IsLUB ((fun Y => Ψ Y + Φ Y) '' s) N') (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (sharp : ∀ Y ∈ s, Ψ Y + c * dist Y A ≤ Ψ A + e) (slow : ∀ Y, |Φ Y - Φ A| ≤ t * c * dist Y A) :
    |N - N' + Φ A| ≤ t * e := by
  have top {Y} (hY : Y ∈ s) : Ψ Y ≤ N := h.1 ⟨Y, hY, rfl⟩
  have near {Y} (hY : Y ∈ s) := abs_le.1 <| (slow Y).trans <|
    show _ ≤ t * (N - Ψ Y + e) by linear_combination t * (sharp Y hY + top mem)
  have h1 : N' ≤ N + Φ A + t * e := h'.2 <| Set.forall_mem_image.2 fun Y hY => by nlinarith [(near hY).2, top hY]
  have h2 : N ≤ (N' - Φ A + t * (N + e)) / (1 + t) := h.2 <| Set.forall_mem_image.2 fun Y hY => by
    rw [le_div_iff₀ (by linarith)]
    linarith [(near hY).1, h'.1 ⟨Y, hY, rfl⟩]
  rw [le_div_iff₀ (by linarith)] at h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem sharp_maximum [W.IsNeutral] {ι : Type*} {s : Finset ι} {δ : ι → Λ} (apart : Depth.Apart s δ) {B : ι → W.Sub}
    {A A' Y : W.Sub} {c ε h : ℝ} (near : dist A A' ≤ ε) (low : A'.DegGE (-h)) (hY : Y.FinDeg)
    (each : ∀ j ∈ s, val (B j) = val A ∧ lengthMod (δ j) A (B j) ≤ ε * size (δ j)) (large : 2 * c ≤ size (∑ j ∈ s, δ j)) :
    c * val Y + Y.deg - ∑ j ∈ s, lengthMod (δ j) Y (B j) + c * dist Y A' ≤
      c * val A' + A'.deg - ∑ j ∈ s, lengthMod (δ j) A' (B j) + (2 * h + 3 * ε * size (∑ j ∈ s, δ j)) := by
  have h1 : ∑ j ∈ s, (lengthMod (δ j) Y A' + lengthMod (δ j) A' (B j)) ≤ ∑ j ∈ s, (lengthMod (δ j) Y (B j) + 3 * ε * size (δ j)) := by
    refine sum_le_sum fun j hj => ?_
    have hδ := apart.nonneg j hj
    have eq := lengthMod_sub_lengthMod hδ A (B j)
    have := mul_le_mul_of_nonneg_left near (size_nonneg hδ)
    rw [(each j hj).1] at eq
    rw [dist_eq_relVal_add_relVal] at this
    linarith [(each j hj).2, lengthMod_triangle (δ j) Y (B j) A', lengthMod_triangle (δ j) (B j) A A',
      lengthMod_triangle (δ j) A' A (B j), lengthMod_le hδ A A', lengthMod_le hδ A' A]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← size_sum, ← lengthMod_sum apart] at h1
  have h2 := liouville hY low.finDeg apart.sum_nonneg
  have h3 : dist Y A' = 2 * relVal Y A' + val A' - val Y := by
    rw [dist_eq_relVal_add_relVal, relVal, relVal, inf_comm]; ring
  rw [contact] at h2
  rw [h3]
  linarith [low.le, Bundle.IsNeutral.deg_nonpos (hY.sup low.finDeg), Bundle.IsNeutral.deg_nonpos (hY.inf low.finDeg),
    mul_le_mul_of_nonneg_right large (relVal_nonneg Y A')]

end FarPointMaximum

variable {X : Scales ℕ} [X.IsFar] {A : Pt K → G.Sub} {Z : (X.farBundle G.toBundle).Sub} {u η a b κ : ℝ} {γ : K}
  {y : RealFiltration G.Sub} {w : Pt K → RealFiltration G.Sub}

theorem step_filtrationInLimit (y : RealFiltration G.Sub) (a : ℝ) : ((X.farLimit G.toBundle).filtrationInLimit y).step a = X.old (y.step a) := rfl

theorem const_compatibility (c : ℝ) : (X.farLimit G.toBundle).filtrationInLimit (const c) = const c := by
  ext a
  simp only [step_filtrationInLimit, step_const]
  split_ifs <;> simp

theorem filtrationInLimit_mark {σ : ℝ} (hσ : 0 ≤ σ) (Y : G.Sub) : (X.farLimit G.toBundle).filtrationInLimit (mark σ Y) = mark σ (X.old Y) := by
  ext a
  simp only [step_filtrationInLimit, step_mark hσ]
  split_ifs <;> simp

variable (X) in
theorem isBounded_filtrationInLimit (ha : 0 ≤ a) (h : y ∈ Set.Icc (const (-a)) (const 0)) : ((X.farLimit G.toBundle).filtrationInLimit y).IsBounded a := by
  refine isBounded_of_mem_Icc ha ?_
  simpa only [← const_compatibility, Set.mem_Icc, RealFiltration.le_def, step_filtrationInLimit, Scales.BundleLimit.constLimit_le_constLimit] using h

omit [Fintype K] in
variable (X) in
theorem IsMoving.exists_far [Finite K] (h : IsMoving V κ w) :
    ∃ Z, (X.farLimit G.toBundle).SubLim (fun n => (w (X.point n)).step 0) Z ∧ val Z = 1 / 2 := by
  obtain ⟨Z, lim⟩ : (X.farLimit G.toBundle).HasLim fun n => (w (X.point n)).step 0 := .of_approx_degGE fun ε pos => by
    obtain ⟨C, hC⟩ := h.exists_height 1 pos
    refine ⟨-C, .of_forall fun n => (hC (log (X.factor n))).imp fun Y hY => ⟨?_, hY.1⟩⟩
    rw [neg_mul, ← X.frequency_point (K := K)]
    exact hY.2
  exact ⟨Z, lim, tendsto_nhds_unique lim.tendsto_val (by simpa only [h.half] using tendsto_const_nhds)⟩

theorem le_pairing_sum {ι : Type*} {s : Finset ι} {δ : ι → Λ} {x : RealFiltration G.Sub} (apart : Depth.Apart s δ)
    (h : ∀ j ∈ s, b * size (δ j) ≤ pairing (δ j) x y) : b * size (∑ j ∈ s, δ j) ≤ pairing (∑ j ∈ s, δ j) x y := by
  rw [pairing_sum_depth apart.nonneg fun i hi j hj => apart.disjoint i hi j hj, size_sum, mul_sum]
  exact sum_le_sum h

theorem Pairs.eventually_le (h : Pairs V A u η γ y b) {f : Pt K → ℝ} (hf : IsBump f) (le : f ≤ DeRham.cell (Set.Ico u (u + η)) γ) :
    ∀ᶠ v in atTop, b * size (V.depthAt f (.central v)) ≤ pairing (V.depthAt f (.central v)) (indicator (A (.central v))) y := by
  classical
  obtain ⟨p₀, h⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop (u + η + p₀)] with v hv
  obtain ⟨N, eq⟩ := (V.eventually_depthAt_eq hf.hasCompactSupport (.central v)).exists
  rw [eq]
  refine le_pairing_sum (V.apart_chart (fun _ _ => .of_finite) fun p _ => Cover.Places.weight_nonneg hf.nonneg _ p) fun p _ => ?_
  have inside {x} (ne : f x ≠ 0) : x ∈ {x : Pt K | x.u ∈ Set.Ico u (u + η) ∧ x.sheet = γ} :=
    Set.mem_of_indicator_ne_zero (f := (1 : Pt K → ℝ)) (((hf.nonneg x).lt_of_ne' ne).trans_le (le x)).ne'
  have one : Cover.Places.weight f (.central v) p =
      f ⟨v - log p, γ⟩ • exp (v - log p) • ({γ⁻¹} : Set K).indicator (1 : K → ℝ) := funext fun g => by
    rw [Cover.Places.weight, show (Pt.frob p g)⁻¹ * .central v = ⟨v - log p, g⁻¹⟩ by ext <;> simp [neg_add_eq_sub]]
    by_cases e : g = γ⁻¹
    · simp [e, mul_comm]
    · simpa [e] using not_not.1 fun ne => e (inv_eq_iff_eq_inv.1 (inside (x := ⟨v - log p, g⁻¹⟩) ne).2)
  rw [one, (V.chart p).map_smul _ .of_finite, (V.chart p).map_smul _ .of_finite, ← Cover.Places.above]
  by_cases zero : f ⟨v - log p, γ⟩ = 0
  · simp [zero]
  have mem := (inside zero).1
  have := h p (Nat.cast_le (α := ℝ).1 (by linarith [mem.2, Real.log_le_self p.cast_nonneg])) γ⁻¹ _ mem
  rw [show Pt.frob p γ⁻¹ * ⟨v - log p, γ⟩ = .central v by ext <;> simp] at this
  rw [size_smul, mul_left_comm]
  exact (mul_le_mul_of_nonneg_left this (hf.nonneg _)).trans (mul_pairing_le_pairing_smul (place_nonneg ..) _ _ (hf.nonneg _)
    ((le _).trans (Set.indicator_le_self' (f := (1 : Pt K → ℝ)) (by simp) _)))

variable [law.Along X]

omit [X.IsFar] in
theorem size_farDepth_cell (nonneg : 0 ≤ η) : size (X.farDepth V (DeRham.cell (Set.Ico u (u + η)) γ)) = η / Fintype.card K := by
  rw [X.size_farDepth V (isDivisor_cell ..).integrable, deg_cell nonneg]

theorem Pairs.le_far (h : Pairs V A u η γ y b) (lim : (X.farLimit G.toBundle).SubLim (fun n => A (X.point n)) Z) (pos : 0 < η)
    (ha : 0 ≤ a) (mem : y ∈ Set.Icc (const (-a)) (const 0)) : b * (η / Fintype.card K) ≤
      pairing (X.farDepth V (DeRham.cell (Set.Ico u (u + η)) γ)) (indicator Z) ((X.farLimit G.toBundle).filtrationInLimit y) := by
  have small : Tendsto (fun r : ℝ => b * (η / Fintype.card K) - |b + a * val Z| * (2 * r / Fintype.card K)) (𝓝[>] 0)
      (𝓝 (b * (η / Fintype.card K))) := tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))
  refine le_of_tendsto small ?_
  filter_upwards [Ioo_mem_nhdsGT (half_pos pos)] with r ⟨r0, r1⟩
  obtain ⟨f, hf, le_one, one, inside⟩ := Cover.exists_plateau
    (Pt.isometryProd.toHomeomorph.isCompact_preimage.2 ((isCompact_Icc (a := u + r) (b := u + r + (η - 2 * r))).prod (isCompact_singleton (x := γ))))
    (((isOpen_Ioo (a := u) (b := u + η)).prod (isOpen_discrete {γ})).preimage Pt.isometryProd.toHomeomorph.continuous)
    (Set.preimage_mono (Set.prod_mono_left (Set.Icc_subset_Ioo (by linarith) (by linarith))))
  have le : f ≤ DeRham.cell (Set.Ico u (u + η)) γ := Set.le_indicator (fun x _ => le_one x) fun x out =>
    le_of_eq (not_not.1 fun ne => out ((inside (subset_tsupport _ ne)).imp_left (Set.Ioo_subset_Ico_self ·)))
  have ge : DeRham.cell (Set.Ico (u + r) (u + r + (η - 2 * r))) γ ≤ f :=
    Set.indicator_le' (fun x hx => (one x ⟨Set.Ico_subset_Icc_self hx.1, hx.2⟩).ge) fun x _ => hf.nonneg x
  have depth := X.lim_farDepth V hf.1.continuous hf.hasCompactSupport
  have h1 := le_of_tendsto_of_tendsto (((X.farDepthLimit Λ).tendsto_size depth).const_mul b)
    ((Scales.BundleLimit.FiltLim.indicator lim).tendsto_pairing (Scales.BundleLimit.filtLim_filtrationInLimit _ y) depth
      (.of_forall fun _ => V.depthAt_nonneg hf.isBump _))
    ((X.tendsto_log_factor.eventually (h.eventually_le hf.isBump le)).mono fun n hn =>
      (mul_div_assoc ..).ge.trans (div_le_div_of_nonneg_right hn (X.frequency_point (K := K) n ▸ Pt.frequency_pos₂ _).le))
  replace le := X.farDepth_mono V hf.isDivisor.integrable (isDivisor_cell ..).integrable le
  replace ge := size_mono (X.farDepth_mono V (isDivisor_cell ..).integrable hf.isDivisor.integrable ge)
  have h2 := pairing_indicator_le_of_depth (X.farDepth_nonneg V hf.isDivisor) le (isBounded_filtrationInLimit X ha mem) ha Z
  replace le := size_mono le
  rw [size_farDepth_cell (by linarith)] at le ge h2
  have := mul_le_mul (le_abs_self (b + a * val Z))
    (show η / Fintype.card K - size (X.farDepth V f) ≤ 2 * r / Fintype.card K by linear_combination ge) (by linarith) (abs_nonneg _)
  linarith

theorem abs_farWeight_sub_le {y : K → RealFiltration G.Sub} (nonneg : 0 ≤ η) (ha : 0 ≤ a)
    (mem : ∀ γ, y γ ∈ Set.Icc (const (-a)) (const 0)) (Y Z) :
    |farWeight V X u η y Y - farWeight V X u η y Z| ≤ a * η * dist Y Z := by
  rw [farWeight, farWeight, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun γ _ => abs_pairing_indicator_sub_le
    (X.farDepth_nonneg V (isDivisor_cell ..)) (isBounded_filtrationInLimit X ha (mem γ)) ha Y Z).trans_eq ?_)
  simp only [size_farDepth_cell nonneg, sum_const, card_univ, nsmul_eq_mul]
  field_simp

end FontaineMazurTheory.Transfer
