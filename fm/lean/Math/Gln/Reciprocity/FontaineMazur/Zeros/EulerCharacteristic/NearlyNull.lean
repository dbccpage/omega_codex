import Gln.Reciprocity.FontaineMazur.Zeros.EulerCharacteristic.Algebra
import Gln.Reciprocity.FontaineMazur.Zeros.FarGround.Defs
import Gln.Reciprocity.FontaineMazur.WeilPairing.NullDivisors

noncomputable section

open MeasureTheory Filter Topology Real

namespace FontaineMazurTheory.Zeros

open Cover TestAlgebra

variable {K : Type} [Group K] [SheetGroup K] {Q : Form K} {a b : TestAlgebra K} {D : Pt K → ℝ} {ε η C : ℝ}

def TestAlgebra.total (a : TestAlgebra K) : ℝ := deg |a.fn| + wt |a.fn|

@[simp] theorem TestAlgebra.total_star (a : TestAlgebra K) : (star a).total = a.total := by
  have : |reflect a.fn| = reflect |a.fn| := by ext x; simp [x.frequency_pos₂.le]
  simp [total, this, add_comm]

theorem TestAlgebra.total_of_nonneg (h : 0 ≤ a.fn) : a.total = deg a.fn + wt a.fn := by rw [total, abs_of_nonneg h]

theorem nearlyNull_iff : NearlyNull Q ε D ↔ ∀ x, |zeroPart Q D x| ≤ ε * (1 + x.freq) := .rfl

namespace NearlyNull

theorem le (h : NearlyNull Q ε D) (x : Pt K) : |zeroPart Q D x| ≤ ε * (1 + x.freq) := h x

theorem bound_nonneg (h : NearlyNull Q ε D) : 0 ≤ ε := by simpa using (abs_nonneg _).trans (h 1)

theorem weaken (h : NearlyNull Q ε D) (le : ε ≤ η) : NearlyNull Q η D := fun x => (h x).trans (by gcongr)

protected theorem zero : NearlyNull Q 0 0 := by simp [nearlyNull_iff]

protected theorem add (h : NearlyNull Q ε a.fn) (h' : NearlyNull Q η b.fn) : NearlyNull Q (ε + η) (a + b).fn :=
  nearlyNull_iff.2 fun x => by
    rw [fn_add, zeroPart_add Q a.isTest b.isTest, add_mul]
    exact (abs_add_le ..).trans (add_le_add (h x) (h' x))

protected theorem smul (h : NearlyNull Q ε a.fn) {c : ℝ} (le : |c| ≤ C) : NearlyNull Q (C * ε) (c • a).fn :=
  nearlyNull_iff.2 fun x => by
    rw [fn_smul, zeroPart_smul Q a.isTest, abs_mul, mul_assoc]
    exact mul_le_mul le (h x) (abs_nonneg _) ((abs_nonneg _).trans le)

protected theorem sub (h : NearlyNull Q ε a.fn) (h' : NearlyNull Q η b.fn) : NearlyNull Q (ε + η) (a - b).fn := by
  simpa only [one_mul, neg_one_smul, ← sub_eq_add_neg] using h.add (h'.smul (c := -1) (C := 1) (by simp))

protected theorem sum {ι : Type*} {s : Finset ι} {a : ι → TestAlgebra K} {ε : ι → ℝ}
    (h : ∀ i ∈ s, NearlyNull Q (ε i) (a i).fn) : NearlyNull Q (∑ i ∈ s, ε i) (∑ i ∈ s, a i).fn := by
  induction s using Finset.cons_induction with
  | empty => exact .zero
  | cons i s _ ih => rw [Finset.forall_mem_cons] at h; simpa only [Finset.sum_cons] using h.1.add (ih h.2)

protected theorem star (h : NearlyNull Q ε a.fn) : NearlyNull Q ε (star a).fn := nearlyNull_iff.2 fun x => by
  have := x.frequency_pos₂
  rw [fn_star, zeroPart_reflect Q a.isTest, abs_mul, abs_of_pos this]
  refine (mul_le_mul_of_nonneg_left (h.le x⁻¹) this.le).trans_eq ?_
  rw [Pt.frequency_inv]; field_simp; ring

theorem mul_left (h : NearlyNull Q ε a.fn) (le : b.total ≤ C) : NearlyNull Q (C * ε) (b * a).fn := by
  have nonneg := h.bound_nonneg
  have bump := b.isTest.isBump_abs
  refine weaken (nearlyNull_iff.2 fun y => ?_) (mul_le_mul_of_nonneg_right le nonneg)
  rw [fn_mul, zeroPart_conv Q b.isTest a.isTest, total, deg, wt, ← integral_add bump.integrable bump.integrable_wt, mul_assoc,
    ← integral_mul_const, ← norm_eq_abs]
  refine norm_integral_le_of_norm_le ((bump.integrable.add bump.integrable_wt).mul_const _) (.of_forall fun x => ?_)
  have := x.frequency_pos₂
  calc _ = |b.fn x| * (x.freq * |zeroPart Q a.fn (x⁻¹ * y)|) := by simp [this.le]
    _ ≤ |b.fn x| * (x.freq * (ε * (1 + (x⁻¹ * y).freq))) + |b.fn x| * ε * (1 + x.freq * y.freq) :=
      le_add_of_le_of_nonneg (by gcongr; exact h _) (by positivity)
    _ = _ := by simp; field_simp; ring

theorem mul_right (h : NearlyNull Q ε a.fn) (le : b.total ≤ C) : NearlyNull Q (C * ε) (a * b).fn := by
  simpa only [star_mul, star_star] using (h.star.mul_left (b.total_star.trans_le le)).star

theorem abs_halfTrace_le (h : NearlyNull Q ε a.fn) : |halfTrace Q a| ≤ ε := by
  have := h.le 1
  rw [Pt.frequency_one] at this
  rw [halfTrace_eq, abs_div, abs_two]; linarith

end NearlyNull

variable (Q) in
theorem exists_nearlyNull_cutoff {N : ℝ → ℝ} (hN : Weil.IsNullDivisor N) :
    ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧ ∀ n, NearlyNull Q (η n) (base (Weil.cutoff n N)) := by
  obtain ⟨C, pos, h⟩ := hN.isNull.exists_abs_zeroTerm_cutoff_le hN.smooth
  refine ⟨fun n => C / exp n, (tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop C, fun n x => ?_⟩
  have test := hN.smooth.isTest_cutoff n
  rw [Q.map_base test, test.pairing_eq, deg_base, wt_base, Pt.freq, sub_sub_cancel]
  refine (h n _).trans ?_
  have := Weil.two_mul_exp_half_mul_le 0 x.u
  rw [zero_div, exp_zero] at this
  rw [exp_sub, ← mul_div_assoc, mul_div_right_comm]
  gcongr
  linarith [exp_pos (x.u / 2)]

theorem eventually_le_base_cutoff {N : ℝ → ℝ} (hD : IsTest D) (nonneg : 0 ≤ N) (le : D ≤ base N) :
    ∀ᶠ n in atTop, D ≤ base (Weil.cutoff n N) := by
  obtain ⟨R, -, near⟩ := hD.exists_livesNear
  filter_upwards [Weil.eventually_cutoff_eq N R] with n hn x
  by_cases hx : D x = 0
  · exact hx.trans_le (Weil.cutoff_nonneg nonneg n _)
  · exact (le x).trans (hn _ (by simpa using near x hx)).ge

theorem exists_abs_le_bell (hD : IsTest D) : ∃ C > 0, ∀ x, |D x| ≤ C * Weil.bell x.u := by
  obtain ⟨c, hc, -, le⟩ := hD.exists_abs_le_base
  obtain ⟨C, pos, h⟩ := hc.regular.exists_abs_le_bell
  exact ⟨C, pos, fun x => (le x).trans ((le_abs_self _).trans (h _))⟩

theorem exists_divisors_tendsto (Q : Form K) (a : TestAlgebra K) : ∃ b : ℕ → TestAlgebra K,
    (∀ᶠ n in atTop, 0 ≤ (b n).fn ∧ 0 < deg (b n).fn) ∧
    ∀ m, Tendsto (fun n => Q.powerSum (b n).fn (m + 1)) atTop (𝓝 (Q.powerSum a.fn (m + 1))) := by
  obtain ⟨N, hN, lt⟩ : ∃ N, Weil.IsNullDivisor N ∧ ∀ x : Pt K, -a.fn x < N x.u := by
    obtain ⟨C, pos, le⟩ := exists_abs_le_bell a.isTest
    refine ⟨_, Weil.isNullDivisor_bell.smul (c := C + 1) (by positivity), fun x => ?_⟩
    have := Weil.bell_pos x.u
    rw [Pi.smul_apply, smul_eq_mul]; linarith [le x, neg_le_abs (a.fn x)]
  have test := fun n => isTest_base (K := K) (hN.smooth.isTest_cutoff n)
  let b := fun n => a + mk _ (test n)
  have nonneg : ∀ᶠ n in atTop, 0 ≤ (b n).fn :=
    (eventually_le_base_cutoff a.isTest.neg hN.nonneg fun x => (lt x).le).mono fun n h => neg_le_iff_add_nonneg'.1 h
  refine ⟨b, nonneg.mono fun n h => ⟨h, (IsTestDivisor.mk (b n).isTest h).isBump.deg_pos (x := 1) ?_⟩, fun m => ?_⟩
  · simpa [b, Weil.cutoff_of_abs_le] using (neg_lt_iff_pos_add'.1 (lt 1)).ne'
  obtain ⟨C, bound⟩ : ∃ C, ∀ᶠ n in atTop, (b n).total ≤ C :=
    ⟨deg a.fn + Weil.deg N + (wt a.fn + Weil.wt N), nonneg.mono fun n h => by
      rw [total_of_nonneg h, fn_add, fn_mk, a.isTest.deg_add (test n), a.isTest.wt_add (test n), deg_base, wt_base]
      have le := Weil.cutoff_le hN.nonneg n
      linarith [Weil.deg_mono (hN.regular.cutoff n) hN.regular le, Weil.wt_mono (hN.regular.cutoff n) hN.regular le]⟩
  let Near := fun (x : ℕ → TestAlgebra K) y => ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧ ∀ᶠ n in atTop, NearlyNull Q (η n) (x n - y).fn
  have mul : ∀ {x y x' y'}, (∀ᶠ n in atTop, total (x n) ≤ C) → Near x y → Near x' y' → Near (fun n => x n * x' n) (y * y') := by
    rintro x y x' y' le ⟨η, lim, h⟩ ⟨η', lim', h'⟩
    refine ⟨fun n => C * η' n + y'.total * η n, by simpa using (lim'.const_mul C).add (lim.const_mul y'.total), ?_⟩
    filter_upwards [le, h, h'] with n le h h'
    simpa only [mul_sub, sub_mul, sub_add_sub_cancel] using (h'.mul_left le).add (h.mul_right (b := y') le_rfl)
  have near : Near b a := (exists_nearlyNull_cutoff Q hN).imp fun η h => ⟨h.1, .of_forall (by simpa [b] using h.2)⟩
  have near' : Near (fun n => star (b n)) (star a) := near.imp fun η h => ⟨h.1, h.2.mono fun n h => star_sub (b n) a ▸ h.star⟩
  obtain ⟨η, lim, h⟩ : Near (fun n => (b n * star (b n) * ·)^[m] (b n * star (b n))) ((a * star a * ·)^[m] (a * star a)) := by
    induction m with
    | zero => exact mul bound near near'
    | succ m ih =>
      simpa only [Function.iterate_succ_apply', mul_assoc] using mul bound near (mul (by simpa only [total_star]) near' ih)
  rw [← tendsto_sub_nhds_zero_iff]
  exact squeeze_zero_norm' (h.mono fun n h => by simpa [powerSum_fn] using h.abs_halfTrace_le) lim

end FontaineMazurTheory.Zeros
