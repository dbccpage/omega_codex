import Gln.PadicHodgeTheory.DeRham.LocallyAnalytic.Taylor
import Gln.PadicHodgeTheory.DeRham.LocallyAnalytic.AnalyticVectors

noncomputable section

namespace DeRhamLocal.SenAux

open Polynomial

variable {p : ℕ} [Fact p.Prime]

variable {d : Type} [Fintype d] [DecidableEq d]


variable (p d) in
def tSub (k : ℕ) : Submodule ℚ_[p] (Matrix d d (ExtendedRobbaInterval p)) where
  carrier := {M | ∀ i j, tI p ^ k ∣ M i j}
  add_mem' ha hb i j := dvd_add (ha i j) (hb i j)
  zero_mem' i j := dvd_zero _
  smul_mem' c M h i j := by
    rw [Matrix.smul_apply, Algebra.smul_def]
    exact (h i j).mul_left _

omit [Fintype d] [DecidableEq d] in
theorem isClosed_tSub (k : ℕ) : IsClosed (tSub p d k : Set (Matrix d d (ExtendedRobbaInterval p))) := by
  have : (tSub p d k : Set (Matrix d d (ExtendedRobbaInterval p))) =
      ⋂ i, ⋂ j, (fun M : Matrix d d (ExtendedRobbaInterval p) => M i j) ⁻¹' {b | tI p ^ k ∣ b} := by
    ext M
    simp only [Set.mem_iInter]
    rfl
  rw [this]
  exact isClosed_iInter fun i => isClosed_iInter fun j =>
    (isClosed_period_pow_dvd k).preimage (continuous_apply_apply i j)

section
variable {D : Type} [AddCommGroup D] [Module ℚ_[p] D] (f : Module.End ℚ_[p] D)

theorem bin_succ_apply (i : ℕ) (v : D) :
    bin p f (i + 1) v = ((i : ℚ_[p]) + 1)⁻¹ • (f (bin p f i v) - (i : ℚ_[p]) • bin p f i v) := by
  rw [bin, LinearMap.smul_apply, Module.End.mul_apply, LinearMap.sub_apply, Module.End.natCast_apply,
    Nat.cast_smul_eq_nsmul]

theorem apply_bin (i : ℕ) (v : D) :
    f (bin p f i v) = (i : ℚ_[p]) • bin p f i v + ((i : ℚ_[p]) + 1) • bin p f (i + 1) v := by
  rw [bin_succ_apply, smul_inv_smul₀ (Nat.cast_add_one_ne_zero i)]
  abel

theorem bin_sub_mem {S : Submodule ℚ_[p] D} (st : ∀ v ∈ S, f v ∈ S) {v : D} {k : ℕ}
    (h : f v - (k : ℚ_[p]) • v ∈ S) (i : ℕ) : bin p f i v - (k.choose i : ℚ_[p]) • v ∈ S := by
  induction i with
  | zero => simp [bin]
  | succ i ih =>
    have ne : (i : ℚ_[p]) + 1 ≠ 0 := Nat.cast_add_one_ne_zero i
    have e : (k.choose (i + 1) : ℚ_[p]) = ((i : ℚ_[p]) + 1)⁻¹ * (k.choose i * (k - i)) := by
      rw [eq_inv_mul_iff_mul_eq₀ ne]
      rcases le_or_gt i k with hi | hi
      · rw [← Nat.cast_sub hi, mul_comm]
        exact_mod_cast Nat.choose_succ_right_eq k i
      · simp [Nat.choose_eq_zero_of_lt hi, Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_lt hi)]
    rw [bin_succ_apply, e, mul_smul, ← smul_sub]
    refine S.smul_mem _ ?_
    convert S.add_mem (S.sub_mem (st _ ih) (S.smul_mem (i : ℚ_[p]) ih)) (S.smul_mem (k.choose i : ℚ_[p]) h) using 1
    rw [map_sub, map_smul]
    module

def proj (v : D) (k n : ℕ) : D :=
  ∑ i ∈ Finset.range n, ((-1 : ℚ_[p]) ^ (i + k) * (i.choose k : ℚ_[p])) • bin p f i v

theorem apply_proj (v : D) (k n : ℕ) : f (proj f v k n) - (k : ℚ_[p]) • proj f v k n =
    (-((-1 : ℚ_[p]) ^ (n + k) * (n.choose k * (n - k)))) • bin p f n v := by
  induction n with
  | zero => rcases k with _ | k <;> simp [proj]
  | succ n ih =>
    have e : (((n + 1).choose k : ℕ) : ℚ_[p]) * (((n + 1 : ℕ) : ℚ_[p]) - k) = n.choose k * (n + 1) := by
      rcases le_or_gt k (n + 1) with hi | hi
      · rw [← Nat.cast_sub hi]
        exact_mod_cast (Nat.choose_mul_succ_eq n k).symm
      · simp [Nat.choose_eq_zero_of_lt hi, Nat.choose_eq_zero_of_lt (Nat.lt_of_succ_lt hi)]
    have s : proj f v k (n + 1) =
        proj f v k n + ((-1 : ℚ_[p]) ^ (n + k) * (n.choose k : ℚ_[p])) • bin p f n v := Finset.sum_range_succ _ _
    rw [e, s, map_add, map_smul, apply_bin, sub_eq_iff_eq_add.1 ih, Nat.add_right_comm n 1 k, pow_succ]
    module

theorem sum_proj (v : D) (w : ℕ) : ∑ k ∈ Finset.range (w + 1), proj f v k (w + 1) = v := by
  unfold proj
  rw [Finset.sum_comm, Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single 0]
    · simp [bin]
    · intro k _ hk
      simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hk)]
    · simp
  · intro i hi ne
    have z : ∑ k ∈ Finset.range (i + 1), (-1 : ℚ_[p]) ^ k * (i.choose k : ℚ_[p]) = 0 := by
      exact_mod_cast Int.alternating_sum_range_choose_of_ne ne
    rw [← Finset.sum_smul, ← Finset.sum_subset (Finset.range_mono (Finset.mem_range.1 hi))]
    · simp_rw [pow_add, mul_assoc]
      rw [← Finset.mul_sum, z, mul_zero, zero_smul]
    · intro k _ hk
      simp [Nat.choose_eq_zero_of_lt (show i < k by simpa using hk)]
  · simp
end

theorem thetaI_eq_zero {b : ExtendedRobbaInterval p} : thetaI p b = 0 ↔ tI p ∣ b := by
  rw [thetaI_eq_zero_iff, associated_period_omega.dvd_iff_dvd_left]

omit [Fintype d] [DecidableEq d] in
theorem exists_eq_smul {k : ℕ} {M : Matrix d d (ExtendedRobbaInterval p)} (h : ∀ i j, tI p ^ k ∣ M i j) :
    ∃ M' : Matrix d d (ExtendedRobbaInterval p), M = tI p ^ k • M' := by
  choose M' e using h
  exact ⟨Matrix.of M', Matrix.ext e⟩

theorem period_t_mul_left_cancel {a b : ExtendedRobbaInterval p} (h : tI p * a = tI p * b) : a = b := by
  obtain ⟨c, -, -, hc⟩ := exists_period_bound (p := p)
  have := hc (a - b)
  rw [mul_sub, h, sub_self, norm_zero, mul_zero] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

theorem dvd_of_pow_mul (a : ℕ) {x y : ExtendedRobbaInterval p} (h : tI p ^ a * x ∣ tI p ^ a * y) : x ∣ y := by
  induction a with
  | zero => simpa using h
  | succ a ih =>
    obtain ⟨c, e⟩ := h
    refine ih ⟨c, period_t_mul_left_cancel ?_⟩
    linear_combination e

theorem mem_Lam_of_pow_mul {n : ℕ} (k : ℕ) {b : ExtendedRobbaInterval p} (h : tI p ^ k * b ∈ Lam p (n + 1)) : b ∈ Lam p (n + 1) := by
  induction k with
  | zero => simpa using h
  | succ k ih => exact ih (mem_level_of_period_mul_mem (by rwa [← mul_assoc, ← pow_succ']))

section
variable {K D D' : Type} [Field K] [AddCommGroup D] [Module K D] [AddCommGroup D'] [Module K D']

theorem map_aeval_apply (f : D →ₗ[K] D') {N : Module.End K D} {N' : Module.End K D'}
    (h : ∀ v, f (N v) = N' (f v)) (b : K[X]) (v : D) : f (aeval N b v) = aeval N' b (f v) := by
  have pw : ∀ (n : ℕ) v, f ((N ^ n) v) = (N' ^ n) (f v) := fun n => by
    induction n with
    | zero => simp
    | succ n ih => intro v; rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, h]
  induction b using Polynomial.induction_on' with
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | monomial n a => simp [aeval_monomial, pw]

theorem exists_aeval_mem [Module.Finite K D'] (φ : D →ₗ[K] D') (N : Module.End K D) {S : Submodule K D}
    (ker : LinearMap.ker φ ≤ S) (st : ∀ v ∈ S, N v ∈ S) : ∃ b : K[X], b ≠ 0 ∧ ∀ v, aeval N b v ∈ S := by
  have : Module.Finite K (D ⧸ LinearMap.ker φ) := Module.Finite.equiv φ.quotKerEquivRange.symm
  have : Module.Finite K (D ⧸ S) := Module.Finite.of_surjective _ (Submodule.factor_surjective ker)
  obtain ⟨b, mb, hb⟩ := Algebra.IsIntegral.isIntegral (R := K) (S.mapQ S N st : Module.End K (D ⧸ S))
  refine ⟨b, mb.ne_zero, fun v => ?_⟩
  have := map_aeval_apply S.mkQ (N := N) (N' := S.mapQ S N st) (fun _ => rfl) b v
  rw [aeval_def (S.mapQ S N st), hb] at this
  exact (Submodule.Quotient.mk_eq_zero S).1 this
end

theorem sum_antidiagonal_assoc {M : Type} [AddCommMonoid M] (f : ℕ → ℕ → ℕ → M) (k : ℕ) :
    ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, ∑ y ∈ Finset.HasAntidiagonal.antidiagonal x.1, f y.1 x.2 y.2 =
    ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, ∑ y ∈ Finset.HasAntidiagonal.antidiagonal x.1, f y.1 y.2 x.2 := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun s => ⟨(s.2.1 + s.1.2, s.2.2), (s.2.1, s.1.2)⟩)
    (fun s => ⟨(s.2.1 + s.1.2, s.2.2), (s.2.1, s.1.2)⟩) ?_ ?_ ?_ ?_ ?_ <;>
    rintro ⟨⟨a, j⟩, l, m⟩ h <;>
    simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at h ⊢
  · exact ⟨by omega, trivial⟩
  · exact ⟨by omega, trivial⟩
  · rw [h.2]
  · rw [h.2]

end DeRhamLocal.SenAux
