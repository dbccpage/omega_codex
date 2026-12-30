import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.TaylorPolynomials
import Gln.GaussianModel.SteinbergRankThree.Generation.LagrangeGrid
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.ClassicalTheorems

noncomputable section

namespace SteinbergRankThree.Lam

open Half Filter Topology Set CoordinateGeneration
open scoped NNReal

variable [Datum] {ι : Type} {𝕜 : Coef} {Y : Set Hs} {ρ : Hs → ℝ≥0} {f : Hs → Cl} {R j : ℕ}

def Separates (y : ι → Hs) (Y : ι → Set Hs) (d : ℕ) : Prop := ∀ᶠ 𝕜 : Coef in atTop, ∀ k n, ∀ h ∈ Sec 𝕜 (Y k) 1,
  ∃ f ∈ Sec 𝕜 univ fun z => (ℓ * height z) ^ (d * n), (∀ k' ≠ k, f ∈ Sec 𝕜 (Y k') fun _ => (ℓ : ℝ≥0)⁻¹ ^ n) ∧
    ∃ e ∈ Sec 𝕜 (Y k) fun _ => (ℓ : ℝ≥0)⁻¹ ^ n, taylorPoly n (y k) f = taylorPoly n (y k) (h + e)

private theorem mem_mult {a : ℕ} : f ∈ mult _ _ (ℓ ^ a) * Sec 𝕜 Y ρ ↔ f ∈ Sec 𝕜 Y fun z => (ℓ : ℝ≥0)⁻¹ ^ a * ρ z := by
  have n := (Fact.out : ℓ.Prime).ne_zero
  refine mem_mult_mul.trans ⟨?_, fun ⟨a, b⟩ => ?_⟩
  · rintro ⟨f, m, rfl⟩; exact ⟨(isFn_natCast _).mul m.1, fun z y => by dsimp only; grw [← m.2 z y]; simp⟩
  · rename ℕ => k
    exact ⟨fun z => f z / ℓ ^ k, ⟨by is_fn, fun z y => by grw [nnnorm_div, b z y]; simp [n, mul_right_comm _ (ρ z)]⟩, by ext; simp [mul_div_cancel₀, n]⟩

private theorem Sec_pow (e : ℕ) : Sec 𝕜 Y ρ ^ e ≤ Sec 𝕜 Y (ρ ^ e) := by
  induction e with
  | zero => exact Submodule.one_le.2 ⟨isFn_one, by simp⟩
  | succ e ih => rw [pow_succ, Submodule.pow_succ]; exact Submodule.mul_le.2 fun f a g b => mul_mem_Sec (ih a) b

private theorem isUnit_int (n : ℕ) (h : ¬ℓ ∣ n) : IsUnit (n : 𝕜.int) := by
  have e : ‖(n : Cl)‖₊ = 1 := NNReal.eq <| by
    rw [coe_nnnorm, ← map_natCast (algebraMap ℚ_[ℓ] Cl), norm_algebraMap']; simpa using (Nat.Prime.coprime_iff_not_dvd Fact.out).2 h
  exact .of_mul_eq_one ⟨(n : Cl)⁻¹, inv_mem (natCast_mem ..), by simp [e]⟩ (Subtype.ext (mul_inv_cancel₀ (nnnorm_ne_zero_iff.1 (e ▸ one_ne_zero))))

theorem taylorPoly_le_of_disc {y z : Hs} {r c B : ℝ≥0} (m : f ∈ Sec 𝕜 (disc y r) fun _ => B) (h : r * height y < 1) (l : 1 ≤ c)
    (k : z ∈ disc y (r * c)) (n) : ‖taylorPoly n y f z‖₊ ≤ B * c ^ n := by
  refine IsUltrametricDist.nnnorm_sum_le_of_forall_le fun d _ => ?_
  have : ‖monomialAt y d.1 z‖₊ ≤ (r * c) ^ d.1.degree := by
    rw [monomialAt, nnnorm_prod, Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]; gcongr with i; grw [nnnorm_pow, k i]
  grw [nnnorm_mul, this, mul_pow, ← mul_assoc, jetOf, (m.1.cauchy (B := B) h).1 m.2, pow_le_pow_right₀ l d.2.le]

theorem separates_grid [Finite ι] {y : ι → Hs} (m : ∀ k, y k ∈ region Hs R) (b : ι → Fin 2 → ℤ)
    (inj : ∀ k k', (∀ i, (ℓ : ℤ) ^ j ∣ b k' i - b k i) → k' = k)
    (h : ∀ k k' i, ‖(coord (y k') i - coord (y k) i) / ℓ ^ (R + 1) - (b k' i - b k i : ℤ)‖₊ ≤ (ℓ : ℝ≥0)⁻¹ ^ j) :
    ∃ Y : ι → Set Hs, (∀ k, Y k ⊆ region Hs R ∧ ∃ r > 0, r * height (y k) < 1 ∧ disc (y k) r = Y k) ∧ Separates y Y (18 * (R + 1) * ℓ ^ j) := by
  have p := ell_pos; have o := one_lt_ell; have n := (Fact.out : ℓ.Prime).ne_zero
  let r := (ℓ : ℝ≥0)⁻¹ ^ (R + 1) * (ℓ : ℝ≥0)⁻¹ ^ j
  have small (k) : r * height (y k) < 1 := by
    unfold r; grw [mem_region_iff_height.1 (m k), pow_le_one₀ (n := j) zero_le (inv_le_one_of_one_le₀ o.le)]
    simpa [pow_succ', n] using inv_lt_one_of_one_lt₀ o
  refine ⟨fun k => disc (y k) r, fun k => ⟨fun z a => ?_, r, by positivity, small k, rfl⟩, ?_⟩
  · rw [mem_region_iff_height, height_eq_of_mem_disc (small k) a]; exact mem_region_iff_height.1 (m k)
  filter_upwards [eventually_all.2 fun k => Coef.eventually_has (y k)] with 𝕜 has k N f hf
  let P (i : Fin 2) (z : Hs) : Cl := (coord z i - coord (y k) i) / ℓ ^ (R + 1)
  have fn (i) : IsFn 𝕜 (P i) := ((isFn_coord (P := Hs) i).sub (isFn_const (has k i))).div (isFn_const (inv_mem (pow_mem (natCast_mem 𝕜 ℓ) (R + 1))))
  have lin := isLinear_taylorPoly (has k) N
  have T {z} {c : ℝ≥0} (l : 1 ≤ c) (a : ∀ i, ‖P i z‖₊ ≤ (ℓ : ℝ≥0)⁻¹ ^ j * c) : ‖taylorPoly N (y k) f z‖₊ ≤ c ^ N :=
    (taylorPoly_le_of_disc (B := 1) hf (small k) l (fun i => by unfold r; grw [mul_assoc, ← a i]; simp [P, mul_comm, n]) N).trans_eq (one_mul _)
  obtain ⟨χ, far, near⟩ := exists_lagrange (R := 𝕜.int) isUnit_int (Pi.isUnit_iff.2 fun _ : Hs => (Nat.cast_ne_zero.2 n).isUnit) j N 1 P
  set e := gridDegree ℓ (Fintype.card (Fin 2)) j N
  have big (z : Hs) : ℓ ≤ ℓ * height z := le_mul_of_one_le_right' (by simp)
  have bound (i z) : ‖P i z‖₊ ≤ (ℓ * height z) ^ (R + 1 + R) := by
    have : ‖coord z i - coord (y k) i‖₊ ≤ height z * ℓ ^ R := by
      grw [sub_eq_add_neg, IsUltrametricDist.nnnorm_add_le_max, nnnorm_neg]
      exact max_le (le_mul_of_le_of_one_le (coord_le_height z i) (one_le_pow₀ o.le)) (le_mul_of_one_le_of_le (by simp) ((m k).1 i))
    grw [nnnorm_div, this, pow_add _ _ R, mul_pow, ← big z, ← le_self_pow₀ (one_le_height z) R.add_one_ne_zero]
    simp [← mul_rotate (_ ^ (R + 1))]
  have far := Sec_pow e (far (Sec 𝕜 univ fun z => (ℓ * height z) ^ (R + 1 + R))
    ⟨isFn_one, fun z _ => by simpa using one_le_pow₀ (o.le.trans (big z))⟩ fun i => ⟨fn i, fun z _ => bound i z⟩)
  have hχ : IsFn 𝕜 χ := by simpa [n] using far.1.div (g := fun _ => ℓ ^ e) (by is_fn)
  have := Classical.decEq ι
  have near (k') : (χ - if k' = k then 1 else 0) * taylorPoly N (y k) f ∈ Sec 𝕜 (disc (y k') r) fun _ => (ℓ : ℝ≥0)⁻¹ ^ N := by
    have a (i z) (a : z ∈ disc (y k') r) : ‖P i z - (b k' i - b k i : ℤ)‖₊ ≤ (ℓ : ℝ≥0)⁻¹ ^ j := by
      rw [← sub_add_sub_cancel _ (P i (y k'))]
      refine (IsUltrametricDist.nnnorm_add_le_max ..).trans (max_le ?_ (h k k' i))
      grw [← sub_div, sub_sub_sub_cancel_right, nnnorm_div, a i]; simp [r, mul_right_comm _ _ (_ ^ (R + 1)), n]
    obtain ⟨c, l, d, s⟩ := near (Sec 𝕜 (disc (y k') r) 1) (fun i => b k' i - b k i) ⟨isFn_one, by simp⟩ fun i =>
      mem_mult.2 ⟨(fn i).sub ((isFn_intCast _).mul isFn_one), by simpa using a i⟩
    grw [Sec_pow, one_pow, one_pow, mem_mult] at s
    simp only [Iff.intro (inj k k') (by simp +contextual)] at s
    refine ⟨s.1.mul (lin.isFn hf.1), fun z m => ?_⟩
    grw [Pi.mul_apply, nnnorm_mul, s.2 z m, T (one_le_pow₀ o.le (n := c)) fun i => ?_]
    · simp [pow_mul, ← mul_pow, pow_succ, ← inv_pow, mul_right_comm _ _ (_ ^ c), n]
    obtain ⟨c', rfl⟩ := exists_add_of_le l
    obtain ⟨q, d⟩ := d i
    grw [← sub_add_cancel (P i z) (b k' i - b k i : ℤ), IsUltrametricDist.nnnorm_add_le_max, a i z m]
    refine max_le (le_mul_of_one_le_right' (one_le_pow₀ o.le)) ?_
    grw [d, Int.cast_mul, nnnorm_mul, IsUltrametricDist.nnnorm_intCast_le_one Cl q]; simp [pow_add, mul_right_comm _ _ (_ ^ c), n]
  refine ⟨χ * taylorPoly N (y k) f, ⟨hχ.mul (lin.isFn hf.1), fun z _ => ?_⟩, fun k' a => by simpa only [a, ite_false, sub_zero] using near k',
    _, near k, ?_⟩
  · have a : ‖χ z‖₊ ≤ ℓ ^ e * ((ℓ * height z) ^ (R + 1 + R)) ^ e := (inv_mul_le_iff₀ (by positivity)).1 (by simpa using far.2 z trivial)
    have l := big z; have b := (bound · z)
    dsimp only; generalize ℓ * height z = H at a l b ⊢
    grw [Pi.mul_apply, nnnorm_mul, a, T (c := ℓ ^ j * H ^ (R + 1 + R)) (one_le_mul (one_le_pow₀ o.le) (one_le_pow₀ (o.le.trans l))) (by simpa [n] using b), l]
    simp only [← pow_mul, ← pow_add]
    refine pow_le_pow_right₀ (o.le.trans l) ?_
    have c : j < ℓ ^ j := Nat.lt_pow_self (mod_cast o)
    grw [show e ≤ ℓ ^ j * 2 * (4 * N) by simp only [e, gridDegree, Fintype.card_fin]; gcongr; omega, show j + (R + 1 + R) ≤ 2 * (R + 1) * ℓ ^ j by nlinarith]
    linarith
  · rw [lin.add hf.1 (near k).1]
    conv_rhs => arg 1; rw [← min_self N, ← taylorPoly_taylorPoly]
    rw [← lin.add (lin.isFn hf.1) (near k).1]; simp [sub_mul]

theorem exists_unit_near (z : Hs) (a : Fin 2 → ℚ_[ℓ]) {r : ℝ≥0} (p : 0 < r) :
    ∃ δ : Dˣ, ∀ i, ‖coord (unitMat δ • z) i - (coord z i + algebraMap _ _ (a i))‖₊ ≤ r := by
  let m : M3 ℚ_[ℓ] := !![1, 0, a 0; 0, 1, a 1; 0, 0, 1]
  have c (i) : ContinuousAt (fun m : M3 ℚ_[ℓ] => z.form (m i)) m := (z.form.continuous_of_finiteDimensional.comp (continuous_apply i)).continuousAt
  have n : z.form (m 2) ≠ 0 := by simp [m, Hs.form_apply, Fin.sum_univ_three]
  obtain ⟨δ, o, h⟩ := denseRange_matL.mem_nhds (((c 2).eventually_ne n).and <| eventually_all.2 fun i : Fin 2 =>
    (((c 2).inv₀ n).mul (c i.castSucc)).eventually (Metric.closedBall_mem_nhds _ (NNReal.coe_pos.2 p)))
  refine ⟨.mk0 δ (by rintro rfl; exact o (by simp [Hs.form_apply])), fun i => le_of_eq_of_le ?_ ((nndist_eq_nnnorm ..).ge.trans (dist_le_coe.1 (h i)))⟩
  congr 2
  · exact Hs.vec_smul ..
  · fin_cases i <;> simp [m, Hs.form_apply, Fin.sum_univ_three, Hs.coord_eq, Algebra.algebraMap_eq_smul_one]

theorem exists_grid {z : Hs} (m : z ∈ region Hs R) (j : ℕ) : ∃ (δ : Fin ((ℓ ^ j) ^ 2) → Dˣ) (Y : _ → Set Hs),
    (∀ k, Y k ⊆ region Hs R ∧ ∃ r > 0, r * height (unitMat (δ k) • z) < 1 ∧ disc (unitMat (δ k) • z) r = Y k) ∧
      Separates (fun k => unitMat (δ k) • z) Y (18 * (R + 1) * ℓ ^ j) := by
  have p := ell_pos; have o := one_lt_ell; have n := (Fact.out : ℓ.Prime).ne_zero
  let b (k : Fin ((ℓ ^ j) ^ 2)) (i) : ℤ := finFunctionFinEquiv.symm k i
  choose δ h using fun k => exists_unit_near z (fun i => ℓ ^ (R + 1) * b k i) (r := (ℓ : ℝ≥0)⁻¹ ^ j * (ℓ : ℝ≥0)⁻¹ ^ (R + 1)) (by positivity)
  simp only [map_mul, map_pow, map_natCast, map_intCast] at h
  refine ⟨δ, separates_grid (fun k => ?_) b (fun k k' d => finFunctionFinEquiv.symm.injective (funext fun i => Fin.ext ?_)) fun k k' i => ?_⟩
  · rw [mem_region_iff_height] at m ⊢
    refine (height_eq_of_mem_disc (r := (ℓ : ℝ≥0)⁻¹ ^ (R + 1)) (by grw [m]; simpa [pow_succ', n] using inv_lt_one_of_one_lt₀ o) fun i => ?_).trans_le m
    grw [← sub_add_cancel (_ - _) ((ℓ : Cl) ^ (R + 1) * b k i), IsUltrametricDist.nnnorm_add_le_max, sub_sub, h, nnnorm_mul,
      IsUltrametricDist.nnnorm_intCast_le_one Cl, pow_le_one₀ (n := j) zero_le (inv_le_one_of_one_le₀ o.le)]
    simp
  · exact ((Nat.modEq_iff_dvd.2 ((Nat.cast_pow ℓ j).dvd.trans (d i))).eq_of_lt_of_lt (Fin.is_lt _) (Fin.is_lt _)).symm
  · have := (IsUltrametricDist.nnnorm_add_le_max ..).trans (max_le (h k' i) ((nnnorm_neg _).trans_le (h k i)))
    rw [← div_le_iff₀ (by positivity), ← nnnorm_ell, ← nnnorm_pow, ← nnnorm_div, nnnorm_ell] at this
    convert this using 2; push_cast; field_simp; ring

end SteinbergRankThree.Lam
