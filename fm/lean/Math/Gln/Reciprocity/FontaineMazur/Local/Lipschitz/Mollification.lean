import Gln.Reciprocity.FontaineMazur.Cover.Divisor.Approximation

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace FontaineMazurTheory.Local.Lipschitz

open Cover

variable {K : Type} [Group K] {len D D' : Pt K → ℝ} {A A' a ε : ℝ} {F F' : ℕ → Pt K → ℝ}

def Lip (len : Pt K → ℝ) (A : ℝ) (D : Pt K → ℝ) : Prop := ∀ x y, |D x - D y| ≤ A * len (x⁻¹ * y)

theorem Lip.mono (h : Lip len A D) (nonneg : 0 ≤ len) (le : A ≤ A') : Lip len A' D :=
  fun x y => (h x y).trans (mul_le_mul_of_nonneg_right le (nonneg _))

theorem Lip.add (h : Lip len A D) (h' : Lip len A' D') : Lip len (A + A') (D + D') := fun x y => by
  rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm, add_mul]
  exact (abs_add_le ..).trans (add_le_add (h x y) (h' x y))

theorem Lip.neg (h : Lip len A D) : Lip len A (-D) := fun x y => by
  rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, abs_sub_comm]; exact h x y

theorem Lip.sub (h : Lip len A D) (h' : Lip len A' D') : Lip len (A + A') (D - D') :=
  sub_eq_add_neg D D' ▸ h.add h'.neg

theorem Lip.smul (h : Lip len A D) (ha : 0 ≤ a) : Lip len (a * A) (a • D) := fun x y => by
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, abs_of_nonneg ha, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h x y) ha

theorem Lip.mul_left (h : Lip len A D) (z x y : Pt K) : |D (z * x) - D (z * y)| ≤ A * len (x⁻¹ * y) := by
  simpa [mul_assoc] using h (z * x) (z * y)

variable [SheetGroup K]

theorem contDiff_integral_bump (hD : IsBump D) {g : Pt.Ambient K × Pt.Ambient K → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun p => ∫ x, D x * g (p, x.coord) := by
  have emb := Pt.isClosedEmbedding_coord (K := K)
  obtain ⟨f, hf⟩ := ContinuousMap.exists_extension' emb ⟨D, hD.continuous⟩
  have e x : f (Pt.coord x) = D x := congrFun hf x
  obtain ⟨r, pos, le⟩ := (hD.hasCompactSupport.image Pt.continuous_coord).isBounded.exists_pos_norm_le
  let b : ContDiffBump (0 : Pt.Ambient K) := ⟨r, r + 1, pos, lt_add_one r⟩
  let μ := (volume : Measure (Pt K)).map fun x => x.coord
  have : IsFiniteMeasureOnCompacts μ := ⟨fun C hC => by
    rw [emb.measurableEmbedding.map_apply]; exact (emb.isCompact_preimage hC).measure_lt_top⟩
  have h := contDiffOn_univ.1 (contDiffOn_convolution_right_with_param_comp (μ := μ) (n := ⊤) (ContinuousLinearMap.mul ℝ ℝ)
    (v := fun _ => 0) contDiffOn_const (g := fun p a => b a * g (p, -a)) isOpen_univ b.hasCompactSupport
    (fun p a _ h => by simp [image_eq_zero_of_notMem_tsupport h]) f.continuous.locallyIntegrable
    ((b.contDiff.comp contDiff_snd).mul (hg.comp (contDiff_fst.prodMk contDiff_snd.neg))).contDiffOn)
  convert h using 2 with p
  rw [convolution_def, emb.integral_map]
  congr 1 with x
  by_cases hx : D x = 0
  · simp [e, hx]
  · simp [e, b.one_of_mem_closedBall (x := -x.coord) (by simpa using le _ ⟨x, subset_tsupport _ hx, rfl⟩)]

theorem exists_below (hD : IsBump D) (lip : Lip len A D) (pos : 0 < ε) :
    ∃ F, IsTestDivisor F ∧ Lip len A F ∧ F ≤ D ∧ ∀ x, D x ≤ F x + ε := by
  obtain ⟨r, hr, near⟩ := Metric.uniformContinuous_iff.1 hD.uniformContinuous _ (half_pos pos)
  obtain ⟨χ, hχ, one, small⟩ : ∃ χ : Pt K → ℝ, IsTestDivisor χ ∧ deg χ = 1 ∧ ∀ z, χ z ≠ 0 → dist z 1 < r := by
    obtain ⟨χ, hχ, -, one, small⟩ := exists_plateau_ball (1 : Pt K) hr
    have := hχ.isBump.deg_pos (x := 1) (by simp [one])
    exact ⟨(deg χ)⁻¹ • χ, hχ.smul (by positivity), by simp [this.ne'], fun z h => small z (right_ne_zero_of_mul h)⟩
  have cont := hD.continuous
  obtain ⟨B, hB, eq⟩ : ∃ B, IsBump B ∧ ∀ x, B x = max (D x - ε / 2) 0 :=
    ⟨fun x => max (D x - ε / 2) 0, hD.of_le (by fun_prop) (fun _ => le_max_right ..)
      fun x => max_le (by linarith) (hD.nonneg x), fun _ => rfl⟩
  have contB := hB.continuous
  have int y : Integrable fun z => B (z * y) * χ z := hχ.integrable_mul (by fun_prop)
  have close z y (h : 0 < χ z) : |D (z * y) - D y| < ε / 2 := near (by
    simpa only [one_mul] using (dist_mul_right z 1 y).trans_lt (small z h.ne'))
  have nonneg y : 0 ≤ ∫ z, B (z * y) * χ z := integral_nonneg fun z => mul_nonneg (hB.nonneg _) (hχ.nonneg _)
  have le y : ∫ z, B (z * y) * χ z ≤ D y := by
    simpa only [one, mul_one] using hχ.isDivisor.integral_mul_le (a := D y) (int y) fun z h => by
      rw [eq]; exact max_le (by linarith [(abs_lt.1 (close z y h)).2]) (hD.nonneg y)
  refine ⟨fun y => ∫ z, B (z * y) * χ z, ⟨⟨?_, hD.hasCompactSupport.mono fun y h zero =>
    h (le_antisymm ((le y).trans zero.le) (nonneg y))⟩, nonneg⟩, fun x y => ?_, le, fun y => ?_⟩
  · obtain ⟨f, hf, e⟩ := hχ.smooth
    refine ⟨_, contDiff_integral_bump hB (g := fun p => f (Pt.ambientMul p.2 (Pt.ambientInv p.1)))
      (hf.comp (by fun_prop)), fun y => ?_⟩
    simp only [← Pt.coord_inv, ← Pt.coord_mul, ← e]
    simpa using integral_mul_right_eq_self (μ := volume) (fun w => B w * χ (w * y⁻¹)) y
  · dsimp only
    rw [← integral_sub (int x) (int y)]
    refine abs_integral_le_integral_abs.trans ?_
    simp only [← sub_mul, abs_mul, abs_of_nonneg (hχ.apply_nonneg _)]
    refine (hχ.isDivisor.integral_mul_le (a := A * len (x⁻¹ * y)) (hχ.integrable_mul (by fun_prop)) fun z _ => ?_).trans
      (by rw [one, mul_one])
    rw [eq, eq]
    exact (abs_max_sub_max_le_abs ..).trans (by simpa using lip.mul_left z x y)
  · have := hχ.isDivisor.le_integral_mul (a := D y - ε) (int y) fun z h => by
      rw [eq]; exact le_max_of_le_left (by linarith [(abs_lt.1 (close z y h)).1])
    rw [one] at this
    linarith

structure Approx (len : Pt K → ℝ) (A : ℝ) (D : Pt K → ℝ) (F : ℕ → Pt K → ℝ) : Prop where
  isBump : IsBump D
  test : ∀ n, IsTestDivisor (F n)
  lip : ∀ n, Lip len A (F n)
  le : ∀ n, F n ≤ D
  near : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x, D x ≤ F n x + ε

theorem exists_approx (hD : IsBump D) (lip : Lip len A D) : ∃ F, Approx len A D F := by
  choose F test lip le near using fun n : ℕ => exists_below hD lip (Nat.one_div_pos_of_nat (n := n))
  exact ⟨F, hD, test, lip, le, fun ε pos => (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const pos).mono
    fun n h x => by linarith [near n x]⟩

namespace Approx

theorem const (hD : IsTestDivisor D) (lip : Lip len A D) : Approx len A D fun _ => D :=
  ⟨hD.isBump, fun _ => hD, fun _ => lip, fun _ => le_rfl, fun _ pos => .of_forall fun _ _ => by linarith⟩

variable (h : Approx len A D F)
include h

theorem add (h' : Approx len A' D' F') : Approx len (A + A') (D + D') fun n => F n + F' n :=
  ⟨h.isBump.add h'.isBump, fun n => (h.test n).add (h'.test n), fun n => (h.lip n).add (h'.lip n),
    fun n => add_le_add (h.le n) (h'.le n), fun ε pos => by
      filter_upwards [h.near _ (half_pos pos), h'.near _ (half_pos pos)] with n a b x
      simp only [Pi.add_apply]; linarith [a x, b x]⟩

theorem smul (ha : 0 ≤ a) : Approx len (a * A) (a • D) fun n => a • F n :=
  ⟨h.isBump.smul ha, fun n => (h.test n).smul ha, fun n => (h.lip n).smul ha,
    fun n => smul_le_smul_of_nonneg_left (h.le n) ha, fun ε pos => by
      obtain ⟨η, hη, lt⟩ := exists_pos_mul_lt pos a
      filter_upwards [h.near η hη] with n near x
      simp only [Pi.smul_apply, smul_eq_mul]; nlinarith [near x]⟩

theorem tendsto_deg : Tendsto (fun n => deg (F n)) atTop (𝓝 (deg D)) :=
  tendsto_integral_of_dominated_convergence D (fun n => (h.test n).integrable.1) h.isBump.integrable
    (fun n => .of_forall fun x => (Real.norm_of_nonneg ((h.test n).nonneg x)).trans_le (h.le n x))
    (.of_forall fun x => tendsto_order.2 ⟨fun a lt => (h.near ((D x - a) / 2) (by linarith)).mono fun n k => by
      linarith [k x], fun _ lt => .of_forall fun n => (h.le n x).trans_lt lt⟩)

end Approx

end FontaineMazurTheory.Local.Lipschitz
