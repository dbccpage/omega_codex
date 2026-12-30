import Gln.PadicHodgeTheory.DeRham.PeriodRings.Descent
import Gln.PadicHodgeTheory.DeRham.LocallyAnalytic.CocycleExpansion

noncomputable section

namespace DeRhamLocal

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

variable {d : Type} [Fintype d] [DecidableEq d] {ρ : PadicAbsoluteGaloisGroup₃ p →* Matrix d d ℤ_[p]}

namespace PoleAux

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

theorem dvd_smul (g : PadicAbsoluteGaloisGroup₃ p) {k : ℕ} {b : ExtendedRobbaInterval p} (h : tI p ^ k ∣ b) : tI p ^ k ∣ g • b := by
  obtain ⟨c, rfl⟩ := h
  rw [smul_mul', smul_pow', smul_period, Algebra.smul_def, mul_pow]
  exact ((dvd_mul_left _ _).mul_right _)

theorem star_mem (g : PadicAbsoluteGaloisGroup₃ p) {k : ℕ} {M : Matrix d d (ExtendedRobbaInterval p)} (h : M ∈ tSub p d k) : star ρ g M ∈ tSub p d k := by
  intro i j
  rw [star, Matrix.mul_apply]
  exact Finset.dvd_sum fun a _ => (dvd_smul g (h i a)).mul_right _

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

end PoleAux

open PoleAux

theorem Expansion.dvd_nabla (E : Expansion ρ) {k : ℕ} {v : E.D} (h : ∀ i j, tI p ^ k ∣ v.1 i j) (i j : d) :
    tI p ^ k ∣ (E.N v).1 i j := by
  obtain ⟨A, hA⟩ := E.bound v
  haveI : @CompleteSpace (Matrix d d (ExtendedRobbaInterval p)) PseudoMetricSpace.toUniformSpace := matComplete
  have := mem_of_hasSum (c := fun i => (bin p E.N i v).1) hA E.pos (S := tSub p d k) (isClosed_tSub k)
    (fun g hg => ⟨_, star_mem g h, E.hasSum g hg v⟩) 1
  have e : bin p E.N 1 v = E.N v := by simp [bin]
  rw [e] at this
  exact this i j

theorem PoleAux.star_sub_mem (E : Expansion ρ) {k K : ℕ} {v : E.D}
    (h : (E.N v - (k : ℚ_[p]) • v).1 ∈ tSub p d K) {g : PadicAbsoluteGaloisGroup₃ p} (hg : ‖cyclotomicCharSubOne g‖ ≤ E.δ) :
    star ρ g v.1 - (1 + cyclotomicCharSubOne g) ^ k • v.1 ∈ tSub p d K := by
  have m := bin_sub_mem E.N (S := (tSub p d K).comap E.D.subtype) (fun v hv => E.dvd_nabla hv) h
  have s : HasSum (fun i => (cyclotomicCharSubOne g ^ i * (k.choose i : ℚ_[p])) • v.1) ((1 + cyclotomicCharSubOne g) ^ k • v.1) := by
    rw [add_comm, add_pow, Finset.sum_smul]
    simp only [one_pow, mul_one]
    refine hasSum_sum_of_ne_finset_zero fun i hi => ?_
    simp [Nat.choose_eq_zero_of_lt (show k < i by simpa using hi)]
  refine (isClosed_tSub K).mem_of_tendsto ((E.hasSum g hg v).sub s) (.of_forall fun T => ?_)
  refine (tSub p d K).sum_mem fun i _ => ?_
  rw [mul_smul, ← smul_sub]
  exact (tSub p d K).smul_mem _ (m i)

theorem Expansion.hasWeightsIn (E : Expansion ρ) {w : ℕ} (h : ∀ k i j, tI p ^ k ∣ E.Y (w + k) i j) :
    HasWeightsIn ρ w := by
  refine hasWeightsIn_of_eigen E.pos (fun k K => (proj E.N E.y k (w + K)).1) (fun k K => ?_)
    (fun g hg k K => ?_) ?_
  · change _ ∈ tSub p d K
    rw [← Submodule.coe_sub, ← add_assoc, proj, proj, Finset.sum_range_succ, add_sub_cancel_left]
    exact (tSub p d K).smul_mem _ (h K)
  · refine star_sub_mem E ?_ hg
    rw [apply_proj]
    exact (tSub p d K).smul_mem _ (h K)
  · rw [← Submodule.coe_sum, sum_proj]
    exact ((Matrix.isUnit_det_of_left_inverse E.inv).map (thetaI p)).ne_zero
theorem Expansion.exists_pole (E : Expansion ρ) {w : ℕ} (h : ¬ HasWeightsIn ρ w) :
    ∃ (l : ℕ) (Y' : ℕ → Matrix d d (ExtendedRobbaInterval p)) (a b : d), (∀ k < l, E.Y (w + 1 + k) = tI p ^ (k + 1) • Y' k) ∧
      E.Y (w + 1 + l) = tI p ^ l • Y' l ∧ thetaI p ((E.Q * Y' l) a b) ≠ 0 := by
  classical
  have ex : ∃ k, E.Y (w + k) ∉ tSub p d k := by
    by_contra c
    exact h (E.hasWeightsIn fun k => not_not.1 (not_exists.1 c k))
  have bad := Nat.find_spec ex
  have good : ∀ k < Nat.find ex, E.Y (w + k) ∈ tSub p d k := fun k hk => not_not.1 (Nat.find_min ex hk)
  generalize Nat.find ex = n at bad good
  rcases n with _ | l
  · exact (bad fun i j => by simp).elim
  have last : E.Y (w + 1 + l) ∈ tSub p d l := by
    have m := good l l.lt_succ_self
    rw [Nat.add_right_comm, Expansion.Y, bin_succ_apply]
    exact (tSub p d l).smul_mem _ ((tSub p d l).sub_mem (E.dvd_nabla m) ((tSub p d l).smul_mem _ m))
  have all : ∀ k, ∃ M : Matrix d d (ExtendedRobbaInterval p), (k < l → E.Y (w + 1 + k) = tI p ^ (k + 1) • M) ∧
      (k = l → E.Y (w + 1 + l) = tI p ^ l • M) := by
    intro k
    by_cases hk : k < l
    · obtain ⟨M, e⟩ := exists_eq_smul (good (k + 1) (Nat.succ_lt_succ hk))
      exact ⟨M, fun _ => by rw [← e, add_assoc, add_comm 1 k], fun c => (hk.ne c).elim⟩
    · obtain ⟨M, e⟩ := exists_eq_smul last
      exact ⟨M, fun c => (hk c).elim, fun _ => e⟩
  choose Y' e₁ e₂ using all
  by_contra c
  refine bad fun i j => ?_
  have z : ∀ a b, tI p ∣ (E.Q * Y' l) a b := fun a b => thetaI_eq_zero.1 <| not_not.1 fun ne =>
    c ⟨l, Y', a, b, e₁, e₂ l rfl, ne⟩
  have e : Y' l = E.y.1 * (E.Q * Y' l) := by rw [← mul_assoc, mul_eq_one_comm.1 E.inv, one_mul]
  rw [add_comm l 1, ← add_assoc, e₂ l rfl, Matrix.smul_apply, smul_eq_mul, add_comm 1 l, pow_succ, e,
    Matrix.mul_apply]
  exact mul_dvd_mul_left _ (Finset.dvd_sum fun a _ => (z a j).mul_left _)

end DeRhamLocal
