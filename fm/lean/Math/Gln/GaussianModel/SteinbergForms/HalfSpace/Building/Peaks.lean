import Gln.GaussianModel.SteinbergForms.HalfSpace.Building.Chamber
import Gln.GaussianModel.SteinbergForms.HalfSpace.Building.LogarithmicFormSizes
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Building.AmpleWeights

noncomputable section
namespace SteinbergForms.Lam
open SteinbergRankThree.Half SteinbergForms.Hs Function Set Filter
open scoped NNReal MatrixGroups Matrix
variable [SteinbergRankThree.Datum] {m : ℕ} {𝕜 : Coef} {x y z : Hs m} (γ : GL (Fin (m + 1)) ℚ_[ℓ]) {c : ℚ_[ℓ]}

def peakDeg (m : ℕ) : ℕ := 2 * ((m + 1) * (m + 1))
omit [SteinbergRankThree.Datum] in theorem even_peakDeg (m) : Even (peakDeg m) := even_two_mul _
omit [SteinbergRankThree.Datum] in @[simp] theorem peakDeg_pos (m) : 0 < peakDeg m := by unfold peakDeg; positivity
omit [SteinbergRankThree.Datum] in @[simp] theorem peakDeg_ne_zero (m) : peakDeg m ≠ 0 := (peakDeg_pos m).ne'

def transvectionOrOne (i j : Fin (m + 1)) (c : ℚ_[ℓ]) : GL (Fin (m + 1)) ℚ_[ℓ] :=
  .mkOfDetNeZero (.updateRow 1 i (update (Pi.single j c) i 1)) (by simp [det_updateRow_one])

@[simp] theorem transvectionOrOne_self (i : Fin (m + 1)) : transvectionOrOne i i c = 1 := by
  ext a b; by_cases h : a = i <;> by_cases k : b = i <;> simp [transvectionOrOne, Matrix.updateRow_apply, Matrix.one_apply, h, k, eq_comm (a := i)]

theorem logForm_transvectionOrOne {i j} (n : i ≠ j) (z : Hs m) :
    logForm (transvectionOrOne i j c) z * z.form (Pi.single i 1 + Pi.single j c) = logForm 1 z * z.vec i := by
  have e : update (Pi.single j c) i 1 = (Pi.single i 1 + Pi.single j c : _ → ℚ_[ℓ]) := by ext k; by_cases h : k = i <;> simp [h, n]
  have k : z.form (update (Pi.single j c) i 1) ≠ 0 := form_eq_zero.not.2 (ne_iff.2 ⟨i, by simp⟩)
  have := z.vec_ne_zero i
  rw [logForm_one, logForm, Fin.prod_univ_succAbove _ i, Fin.prod_univ_succAbove _ i, ← e]
  simp [transvectionOrOne, det_updateRow_one]; field_simp

theorem transvectionOrOne_le (l : ‖c‖₊ ≤ 1) (i j) (z : Hs m) : ‖logForm (transvectionOrOne i j c) z‖₊ / canon z * (‖c‖₊ * ‖z.vec j‖₊) ≤ ‖z.vec i‖₊ := by
  obtain rfl | n := eq_or_ne i j
  · grw [logForm_le, l]; simp
  refine le_of_mul_le_mul_left ?_ (logForm_pos 1 z)
  grw [← nnnorm_mul (logForm 1 z), ← logForm_transvectionOrOne (c := c) n, nnnorm_mul, ← logForm_mul_le z _ j]
  exact le_of_eq (by simp [n.symm]; ring)

theorem transvectionOrOne_eq {i j} (o : z.Orth) (l : ‖c‖₊ * ‖z.vec j‖₊ ≤ ‖z.vec i‖₊) : ‖logForm (transvectionOrOne i j c) z‖₊ = canon z := by
  obtain rfl | n := eq_or_ne i j
  · simpa using orth_iff.1 o
  refine (logForm_le ..).antisymm (le_of_mul_le_mul_right ?_ (z.vec_pos i))
  rw [← orth_iff.1 o, ← nnnorm_mul, ← logForm_transvectionOrOne (c := c) n, nnnorm_mul, map_add]
  grw [IsUltrametricDist.nnnorm_add_le_max]; gcongr; simpa [form, nnnorm_smul]

def bump (c : ℚ_[ℓ]) (z : Hs m) : Cl := (∏ p : Fin (m + 1) × Fin (m + 1), logForm (transvectionOrOne p.1 p.2 (if p.1 < p.2 then c else 1)) z) ^ 2
def peak : Hs m → Cl := bump ℓ
def standardVertexPeak : Hs m → Cl := bump 1

theorem exists_bump_eq (m) (c : ℚ_[ℓ]) : ∃ δ : Fin (peakDeg m) → GL (Fin (m + 1)) ℚ_[ℓ], ∀ z, bump c z = ∏ i, logForm (δ i) z := by
  have e : Fin (peakDeg m) ≃ Fin 2 × Fin (m + 1) × Fin (m + 1) := Fintype.equivOfCardEq (by simp; rfl)
  let δ (p : Fin 2 × Fin (m + 1) × Fin (m + 1)) := transvectionOrOne p.2.1 p.2.2 (if p.2.1 < p.2.2 then c else 1)
  exact ⟨fun i => δ (e i), fun z => by rw [e.prod_comp fun p => logForm (δ p) z, Fintype.prod_prod_type]; exact (Fin.prod_const ..).symm⟩

@[fun_prop] theorem isFn_bump : IsFn 𝕜 (bump (m := m) c) := (IsFn.prod fun _ _ => isFn_logForm _).pow 2
@[fun_prop] theorem isInv_bump : IsInv 𝕜 (bump (m := m) c) := (IsInv.prod fun _ _ => isInv_logForm _).pow 2
theorem bump_ne_zero (z : Hs m) : bump c z ≠ 0 := by simp [bump, Finset.prod_eq_zero_iff]

theorem bump_le (z : Hs m) : ‖bump c z‖₊ ≤ canon z ^ peakDeg m := by
  obtain ⟨δ, e⟩ := exists_bump_eq m c
  rw [e, nnnorm_prod, ← Fin.prod_const]; exact Finset.prod_le_prod fun _ _ => logForm_le ..

theorem nnnorm_bump (h : z ∈ chamber) (l : ∀ i j, ‖c‖₊ * ‖z.vec j‖₊ ≤ ‖z.vec i‖₊) : ‖bump c z‖₊ = canon z ^ peakDeg m := by
  rw [bump, nnnorm_pow, nnnorm_prod, Finset.prod_eq_pow_card (b := canon z) fun p _ => transvectionOrOne_eq h.1 ?_]
  · simp [peakDeg, ← pow_mul']
  · split_ifs with k; exacts [l _ _, by simpa using vec_mono h (not_lt.1 k)]

theorem finiteUpToPowers_slash_bump (c : ℚ_[ℓ]) (R) : FiniteUpToPowers (region (Hs m) R) fun γ z => ‖slash (peakDeg m) γ (bump c) z‖₊ := by
  obtain ⟨δ, e⟩ := exists_bump_eq m c
  have h (s : Finset _) : FiniteUpToPowers (region (Hs m) R) fun γ z => ∏ i ∈ s, ‖logForm (δ i * γ) z‖₊ := by
    induction s using Finset.cons_induction with
    | empty => simpa using (finiteUpToPowers_logForm (m := m) R).pow 0
    | cons i s _ h => simpa only [Finset.prod_cons] using ((finiteUpToPowers_logForm R).comp (δ i * ·)).mul h
  convert h .univ using 3 with γ z
  simp [← slash_logForm, nnnorm_slash, e, Finset.prod_mul_distrib]

theorem bump_decay (l : ‖c‖₊ ≤ 1) (n : c ≠ 0) (z : Hs m) : ‖bump c z‖₊ / canon z ^ peakDeg m * height z ≤ ‖c‖₊⁻¹ := by
  obtain ⟨u, p, e, h⟩ : ∃ u > 0, ‖bump c z‖₊ / canon z ^ peakDeg m = u ^ 2 ∧ ∀ i j, u ≤ ‖logForm (transvectionOrOne i j (if i < j then c else 1)) z‖₊ / canon z := by
    refine ⟨∏ p : Fin (m + 1) × Fin (m + 1), ‖logForm (transvectionOrOne p.1 p.2 (if p.1 < p.2 then c else 1)) z‖₊ / canon z,
      Finset.prod_pos (by simp), by simp [bump, peakDeg, div_pow, ← pow_mul'], fun i j => ?_⟩
    exact (Finset.prod_le_prod_of_subset_of_le_one (Finset.subset_univ {(i, j)}) fun _ _ _ => div_le_one_of_le₀ (logForm_le ..) zero_le).trans_eq
      (Finset.prod_singleton ..)
  have k (i j) : u * (‖if i < j then c else 1‖₊ * ‖z.vec j‖₊) ≤ ‖z.vec i‖₊ := by grw [h i j]; exact transvectionOrOne_le (by split_ifs <;> simp [l]) ..
  have o : u ≤ ‖logForm 1 z‖₊ / canon z := by simpa using h 0 0
  have up (i) : u * ‖z.vec i‖₊ ≤ 1 := by simpa [i.le_last.not_gt] using k (.last m) i
  have down (i) : u * ‖c‖₊ ≤ ‖z.vec i‖₊ := by grw [← k i (.last m)]; gcongr; split_ifs <;> simp [l]
  have := nnnorm_pos.2 n
  have H : height z ≤ (u * (u * ‖c‖₊))⁻¹ := by
    refine height_le_iff.2 ⟨fun i => ?_, fun a => pi_nnnorm_le_iff.2 fun i => ?_⟩
    · rw [← one_div, le_div_iff₀ (by positivity)]
      exact le_of_eq_of_le (by ring) (mul_le_one' (up i) (by simpa using down (.last m) : u * ‖c‖₊ ≤ 1))
    · grw [le_inv_mul_iff₀ (by positivity), ← logForm_mul_le z a i, ← o, down i, mul_right_comm, mul_assoc]
  grw [H, e]; exact le_of_eq (by field_simp)

theorem _root_.SteinbergForms.Hs.le_mul_rpow {t w K : ℝ≥0} {n : ℕ} (p : n ≠ 0) (q : 0 < w) (h : (t / w) ^ n ≤ K) : t ≤ w * K ^ (n : ℝ)⁻¹ := by
  rwa [← div_le_iff₀' q, NNReal.le_rpow_inv_iff (by positivity), NNReal.rpow_natCast]

@[fun_prop] theorem isFn_peak : IsFn 𝕜 (peak (m := m)) := isFn_bump
@[fun_prop] theorem isFn_spike : IsFn 𝕜 (standardVertexPeak (m := m)) := isFn_bump
@[fun_prop] theorem isInv_peak : IsInv 𝕜 (peak (m := m)) := isInv_bump
@[fun_prop] theorem isInv_spike : IsInv 𝕜 (standardVertexPeak (m := m)) := isInv_bump
@[simp] theorem peak_ne_zero (z : Hs m) : peak z ≠ 0 := bump_ne_zero z
@[simp] theorem spike_ne_zero (z : Hs m) : standardVertexPeak z ≠ 0 := bump_ne_zero z
theorem peak_le (z : Hs m) : ‖peak z‖₊ ≤ canon z ^ peakDeg m := bump_le z
theorem spike_le (z : Hs m) : ‖standardVertexPeak z‖₊ ≤ canon z ^ peakDeg m := bump_le z
theorem slash_peak_le (z) : ‖slash (peakDeg m) γ peak z‖₊ ≤ canon z ^ peakDeg m := by grw [nnnorm_slash, peak_le]; simp

theorem nnnorm_peak (h : z ∈ chamber) : ‖peak z‖₊ = canon z ^ peakDeg m :=
  nnnorm_bump h fun i j => by rw [nnnorm_ell_padic, inv_mul_le_iff₀ ell_pos]; exact vec_le_ell_mul h j i
theorem nnnorm_spike (h : z ∈ region (Hs m) 0) : ‖standardVertexPeak z‖₊ = 1 :=
  (nnnorm_bump (region_zero_subset h) (by simp [nnnorm_vec_eq_one h])).trans (by simp [canon_of_mem_region h])

theorem peak_mul_height (z : Hs m) : ‖peak z‖₊ / canon z ^ peakDeg m * height z ≤ ℓ := by
  simpa [peak, nnnorm_ell_padic] using bump_decay (IsUltrametricDist.nnnorm_natCast_le_one _ ℓ) (mod_cast NeZero.ne ℓ) z
theorem spike_mul_height (z : Hs m) : ‖standardVertexPeak z‖₊ / canon z ^ peakDeg m * height z ≤ 1 := by
  simpa [standardVertexPeak] using bump_decay (c := 1) (by simp) (by simp) z

theorem peak_decay : ∃ c > (0 : ℝ), ∀ z : Hs m, ‖peak z‖₊ ≤ canon z ^ peakDeg m * (1 ⊓ ℓ / height z) ^ c := by
  refine ⟨1, one_pos, fun z => ?_⟩
  rw [NNReal.rpow_one, ← div_le_iff₀' (by simp)]
  exact le_inf (div_le_one_of_le₀ (peak_le z) zero_le) ((le_div_iff₀ (height_pos z)).2 (peak_mul_height z))

theorem spike_decay : ∃ c > (0 : ℝ), ∀ z : Hs m, ‖standardVertexPeak z‖₊ ≤ canon z ^ peakDeg m * (height z)⁻¹ ^ c := by
  refine ⟨1, one_pos, fun z => ?_⟩
  rw [NNReal.rpow_one, ← div_le_iff₀' (by simp), NNReal.le_inv_iff_mul_le (height_pos z).ne']; exact spike_mul_height z

theorem peak_pow_mul_spread (y z) : (‖slash (peakDeg m) γ peak y‖₊ / canon y ^ peakDeg m * (‖slash (peakDeg m) γ peak z‖₊ / canon z ^ peakDeg m)) ^ 2 *
    spread y z ≤ ℓ ^ 4 := by
  grw [nnnorm_slash_div, nnnorm_slash_div, ← spread_smul γ y, spread_le_height]
  convert pow_le_pow_left' (mul_le_mul' (peak_mul_height (γ • y)) (peak_mul_height (γ • z))) 2 using 1 <;> ring

theorem isPeak_slash : ∃ C, ∀ γ, IsPeak (canon ^ peakDeg m : Hs m → ℝ≥0) C (slash (peakDeg m) γ peak) := by
  refine ⟨4, fun γ => ⟨isFn_slash isFn_peak _ γ, isInv_slash isInv_peak _ γ, fun z => by simp [slash, γ.det_ne_zero], slash_peak_le γ, fun y z => ?_⟩⟩
  have o (z) := div_le_one_of_le₀ (slash_peak_le γ z) zero_le
  grw [height_le_spread y z, ← mul_assoc, Pi.pow_apply, Pi.pow_apply, pow_le_pow_right_of_le_one' (mul_le_one' (o y) (o z)) (by simp : 2 ≤ 4),
    peak_pow_mul_spread, mul_pow]
  exact mul_le_mul' le_rfl (le_self_pow (one_le_height y) (by simp))

theorem few_nnnorm_slash_peak (R) : FiniteUpToPowers (region (Hs m) R) fun γ z => ‖slash (peakDeg m) γ peak z‖₊ := finiteUpToPowers_slash_bump _ R

theorem finite_peaks (R) {ε : ℝ≥0} (p : 0 < ε) : ((fun γ (z : region (Hs m) R) => ‖slash (peakDeg m) γ peak z‖₊) ''
    {γ | ∃ z ∈ region (Hs m) R, ε ≤ ‖slash (peakDeg m) γ peak z‖₊}).Finite :=
  FiniteUpToPowers.finite (ρ := fun γ z => ‖slash (peakDeg m) γ peak z‖₊) (C := ((ℓ ^ R) ^ (m + 1)) ^ peakDeg m) (few_nnnorm_slash_peak (m := m) R)
    (fun γ z r => by grw [slash_peak_le, canon_le, mem_region_iff_height.1 r]) p

theorem exists_finset_peaks {α : Type*} (γ : α → GL (Fin (m + 1)) ℚ_[ℓ]) (k : α → ℕ) (M R : ℕ) : ∃ s : Finset α, ∀ a, ∀ z ∈ region (Hs m) R,
    ∃ b ∈ s, (ℓ : ℝ≥0)⁻¹ ^ k a * ‖slash (peakDeg m) (γ a) peak z‖₊ ^ M ≤ (ℓ : ℝ≥0)⁻¹ ^ k b * ‖slash (peakDeg m) (γ b) peak z‖₊ ^ M :=
  ((FiniteUpToPowers.ell k).mul (((few_nnnorm_slash_peak (m := m) R).comp γ).pow M)).exists_le

theorem ample_canon : Ample (canon ^ peakDeg m : Hs m → ℝ≥0) := by
  obtain ⟨C, p⟩ := isPeak_slash (m := m)
  refine ample_iff.2 ((eventually_ge_atTop C).mono fun D l R => ?_)
  obtain ⟨s, h⟩ := (few_nnnorm_slash_peak (m := m) R).exists_le
  refine ⟨_, s.finite_toSet.image (slash (peakDeg m) · peak), forall_mem_image.2 fun γ _ => (p γ).mono l, fun z r => ?_⟩
  obtain ⟨γ, c⟩ := exists_smul_mem_chamber z
  obtain ⟨δ, M, l⟩ := h γ.toGL z r
  exact ⟨_, ⟨δ, M, rfl⟩, (slash_peak_le δ z).antisymm (by simpa [nnnorm_slash γ.toGL, ← sl_smul, nnnorm_peak c] using l)⟩

theorem exists_centre : ∃ c > (0 : ℝ), ∃ K : ℝ≥0, ∀ (n) (γ : Fin n → GL (Fin (m + 1)) ℚ_[ℓ]), ∃ x, ∀ z,
    ∏ i, ‖slash (peakDeg m) (γ i) peak z‖₊ ≤ (canon z ^ peakDeg m * (1 ⊓ K / spread x z) ^ c) ^ n := by
  refine ⟨(4 : ℕ)⁻¹, by simp, 2 ^ 2 * ℓ ^ 4, fun n γ => ?_⟩
  obtain rfl | p := eq_or_ne n 0
  · simp
  obtain ⟨F, e⟩ : ∃ F : Hs m → ℝ≥0, ∀ z, F z ^ n = ∏ i, ‖slash (peakDeg m) (γ i) peak z‖₊ / canon z ^ peakDeg m := ⟨_, fun _ => NNReal.rpow_inv_natCast_pow _ p⟩
  have o (z) : F z ≤ 1 := (pow_le_one_iff p).1 (e z ▸ Finset.prod_le_one fun i _ => div_le_one_of_le₀ (slash_peak_le ..) zero_le)
  have s (x z) : (F x * F z) ^ 2 * spread x z ≤ ℓ ^ 4 := by
    refine le_of_pow_le_pow_left₀ p zero_le ?_
    rw [mul_pow, pow_right_comm, mul_pow, e, e]
    simpa only [Finset.prod_mul_distrib, Finset.prod_pow, Fin.prod_const, pow_right_comm _ n] using
      Finset.prod_le_prod (s := .univ) fun i _ => peak_pow_mul_spread (γ i) x z
  have b := le_ciSup ⟨1, forall_mem_range.2 o⟩
  obtain ⟨x, h⟩ : ∃ x, ⨆ z, F z ≤ 2 * F x := by
    obtain q | q := eq_or_ne (⨆ z, F z) 0
    · simp only [q, zero_le, exists_const]
    · exact (exists_lt_of_lt_ciSup (NNReal.half_lt_self q)).imp fun _ h => (div_le_iff₀' two_pos).1 h.le
  refine ⟨x, fun z => le_of_eq_of_le (b := (F z * canon z ^ peakDeg m) ^ n) (by simp [mul_pow, e]) (pow_le_pow_left' (le_mul_rpow (by simp) (by simp) ?_) n)⟩
  rw [mul_div_cancel_right₀ _ (by simp)]
  refine le_inf (pow_le_one' (o z) _) ?_
  grw [le_div_iff₀ (spread_pos x z), ← s x z, ← mul_assoc, ← mul_pow, ← mul_assoc, ← h, ← b z]; exact le_of_eq (by ring)

end SteinbergForms.Lam
