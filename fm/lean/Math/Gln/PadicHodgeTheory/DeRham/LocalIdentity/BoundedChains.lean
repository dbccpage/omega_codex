import Gln.PadicHodgeTheory.DeRham.LocalIdentity.Gluing

noncomputable section

namespace DeRhamLocal.IdentityAux

open Finset WittVector

variable {p : ℕ} [Fact p.Prime]

theorem one_le_p : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le

theorem pow_le_pow_p {a b : ℕ} (h : a ≤ b) : (p : ℝ) ^ a ≤ (p : ℝ) ^ b := pow_le_pow_right₀ one_le_p h

theorem chain_mono {i a b : ℕ} {z : ℕ → ExtendedRobbaInterval p} (h : IsChain (3 * i) ((p : ℝ) ^ (a * i)) z) (le : a ≤ b) :
    IsChain (3 * i) ((p : ℝ) ^ (b * i)) z :=
  ⟨h.glue, fun m hm => (h.le m hm).trans (pow_le_pow_p (Nat.mul_le_mul_right i le))⟩

variable (p) in
def Fam : Subring (ℕ → ℕ → ExtendedRobbaInterval p) where
  carrier := {z | ∃ b : ℕ, ∀ i, 1 ≤ i → IsChain (3 * i) ((p : ℝ) ^ (b * i)) (z i)}
  mul_mem' := by
    rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a + b, fun i hi => ⟨fun m hm => ?_, fun m hm => ?_⟩⟩
    · simp only [Pi.mul_apply, map_mul, (ha i hi).glue m hm, (hb i hi).glue m hm]
    · rw [add_mul, pow_add]
      exact (norm_mul_le _ _).trans
        (mul_le_mul ((ha i hi).le m hm) ((hb i hi).le m hm) (norm_nonneg _) (by positivity))
  one_mem' := ⟨0, fun i hi => ⟨fun m hm => by simp, fun m hm => by simp⟩⟩
  add_mem' := by
    rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a + b, fun i hi => ⟨fun m hm => ?_, fun m hm => ?_⟩⟩
    · simp only [Pi.add_apply, map_add, (ha i hi).glue m hm, (hb i hi).glue m hm]
    · exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
        ((chain_mono (ha i hi) (Nat.le_add_right a b)).le m hm)
        ((chain_mono (hb i hi) (Nat.le_add_left b a)).le m hm))
  zero_mem' := ⟨0, fun i hi => ⟨fun m hm => by simp, fun m hm => by simp⟩⟩
  neg_mem' := by
    rintro x ⟨a, ha⟩
    refine ⟨a, fun i hi => ⟨fun m hm => ?_, fun m hm => ?_⟩⟩
    · simp only [Pi.neg_apply, map_neg, (ha i hi).glue m hm]
    · simpa using (ha i hi).le m hm

theorem mem_Fam {z : ℕ → ℕ → ExtendedRobbaInterval p} (a b : ℕ)
    (glue : ∀ i, 1 ≤ i → ∀ m < 3 * i, frob p (z i m) = res p (z i (m + 1)))
    (le : ∀ i, 1 ≤ i → ∀ m ≤ 3 * i, ‖z i m‖ ≤ (p : ℝ) ^ (a + b * i)) : z ∈ Fam p :=
  ⟨a + b, fun i hi => ⟨glue i hi, fun m hm => (le i hi m hm).trans (pow_le_pow_p (by nlinarith))⟩⟩

theorem exists_uniform {ι : Type} [Finite ι] {z : ι → ℕ → ℕ → ExtendedRobbaInterval p} (h : ∀ j, z j ∈ Fam p) :
    ∃ b : ℕ, ∀ i, 1 ≤ i → ∀ j, IsChain (3 * i) ((p : ℝ) ^ (b * i)) (z j i) := by
  choose b hb using h
  obtain ⟨B, hB⟩ := (Set.finite_range b).bddAbove
  exact ⟨B, fun i hi j => chain_mono (hb j i hi) (hB ⟨j, rfl⟩)⟩

theorem exists_uniform_le {ι : Type} [Finite ι] {z : ℕ → ι → ℕ → ℕ → ExtendedRobbaInterval p} (P : ℕ)
    (h : ∀ a ≤ P, ∀ j, z a j ∈ Fam p) :
    ∃ b : ℕ, ∀ i, 1 ≤ i → ∀ a ≤ P, ∀ j, IsChain (3 * i) ((p : ℝ) ^ (b * i)) (z a j i) := by
  obtain ⟨b, hb⟩ := exists_uniform (ι := Fin (P + 1) × ι) (z := fun x => z x.1 x.2)
    fun x => h _ (Nat.lt_succ_iff.1 x.1.2) _
  exact ⟨b, fun i hi a ha j => hb i hi (⟨a, Nat.lt_succ_iff.2 ha⟩, j)⟩

theorem exists_uniform_nat {ι : Type} [Finite ι] {z : ℕ → ι → ℕ → ℕ → ExtendedRobbaInterval p} (P : ℕ)
    (h : ∀ a j, z a j ∈ Fam p) (zero : ∀ a, P < a → ∀ j, z a j = 0) :
    ∃ b : ℕ, ∀ i, 1 ≤ i → ∀ a j, IsChain (3 * i) ((p : ℝ) ^ (b * i)) (z a j i) := by
  obtain ⟨b, hb⟩ := exists_uniform_le P fun a _ => h a
  refine ⟨b, fun i hi a j => ?_⟩
  rcases le_or_gt a P with ha | ha
  · exact hb i hi a ha j
  · rw [zero a ha]
    exact ⟨fun m hm => by simp, fun m hm => by simp⟩

theorem leg_mem (y : ℕ → Ainf p) : (fun i m => leg m (y i)) ∈ Fam p :=
  mem_Fam 0 0 (fun i _ m _ => frob_leg m _) fun i _ m _ => by simpa [leg] using norm_toInterval_le_one _

theorem norm_zpow_le {n : ℤ} {a : ℕ} (h : -n ≤ a) : ‖(p : ℚ_[p]) ^ n‖ ≤ (p : ℝ) ^ a := by
  rw [Padic.norm_p_zpow, ← zpow_natCast]
  exact zpow_le_zpow_right₀ one_le_p h

theorem inv_mem (a b : ℕ) :
    (fun i _ => algebraMap ℚ_[p] (ExtendedRobbaInterval p) ((p : ℚ_[p]) ^ (-(a + b * i : ℕ) : ℤ))) ∈ Fam p :=
  mem_Fam a b (fun i _ m _ => by simp only [AlgHom.commutes]) fun i _ m _ => by
    rw [norm_algebraMap']
    exact norm_zpow_le (neg_neg _).le

variable (p) in
def tF (i m : ℕ) : ExtendedRobbaInterval p := (p : ℚ_[p]) ^ ((m : ℤ) - i) • tI p

theorem tF_self_eq_period_t (i : ℕ) : tF p i i = tI p := by simp [tF]

theorem p_ne : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero

theorem frob_periodFamily (i m : ℕ) : frob p (tF p i m) = res p (tF p i (m + 1)) := by
  have : frob p (tI p) = (p : ℚ_[p]) • res p (tI p) := by
    rw [Algebra.smul_def, map_natCast]; exact frob_logTeichmuller tiltNorm_epsFlat_sub_one_le
  rw [tF, tF, map_smul, map_smul, this, smul_smul, ← zpow_add_one₀ p_ne]
  congr 2
  push_cast; ring

theorem periodFamily_mem : tF p ∈ Fam p := by
  obtain ⟨c, hc, -⟩ := exists_period_bound (p := p)
  refine mem_Fam c 1 (fun i _ m _ => frob_periodFamily i m) fun i _ m _ => ?_
  rw [tF, norm_smul, pow_add, mul_comm, one_mul]
  exact mul_le_mul (hc _ tiltNorm_epsFlat_sub_one_le) (norm_zpow_le (by omega)) (norm_nonneg _) (by positivity)

theorem exists_div_one {z : ℕ → ℕ → ExtendedRobbaInterval p} (hz : z ∈ Fam p) {k : ℕ}
    (dvd : ∀ i, 1 ≤ i → ∀ m ≤ 3 * i, tI p ^ (k + 1) ∣ z i m) :
    ∃ W ∈ Fam p, ∀ i, 1 ≤ i → ∀ m ≤ 3 * i, z i m = tF p i m * W i m ∧ tI p ^ k ∣ W i m := by
  obtain ⟨c, -, -, hc⟩ := exists_period_bound (p := p)
  obtain ⟨b, hb⟩ := hz
  choose! y hy using dvd
  have e : ∀ i, 1 ≤ i → ∀ m ≤ 3 * i,
      z i m = tF p i m * ((p : ℚ_[p]) ^ ((i : ℤ) - m) • (tI p ^ k * y i m)) := by
    intro i hi m hm
    rw [hy i hi m hm, tF, smul_mul_smul_comm, ← zpow_add₀ p_ne]
    simp only [sub_add_sub_cancel, sub_self, zpow_zero, one_smul]
    ring
  refine ⟨fun i m => (p : ℚ_[p]) ^ ((i : ℤ) - m) • (tI p ^ k * y i m),
    mem_Fam c (2 + b) (fun i hi m hm => ?_) fun i hi m hm => ?_, fun i hi m hm => ⟨e i hi m hm, ?_⟩⟩
  · have := (hb i hi).glue m hm
    rw [e i hi m hm.le, e i hi (m + 1) hm, map_mul, map_mul, frob_periodFamily] at this
    refine mul_left_cancel₀ ?_ this
    rw [tF, map_smul]
    exact smul_ne_zero (zpow_ne_zero _ p_ne) res_period_ne_zero
  · have h1 := hc (tI p ^ k * y i m)
    rw [← mul_assoc, ← pow_succ', ← hy i hi m hm] at h1
    rw [norm_smul]
    calc _ ≤ (p : ℝ) ^ (2 * i) * ((p : ℝ) ^ c * (p : ℝ) ^ (b * i)) :=
          mul_le_mul (norm_zpow_le (by omega)) (h1.trans (by gcongr; exact (hb i hi).le m hm))
            (norm_nonneg _) (by positivity)
      _ = _ := by ring
  · exact ⟨_, (mul_smul_comm _ _ _).symm⟩

theorem exists_div (k : ℕ) {z : ℕ → ℕ → ExtendedRobbaInterval p} (hz : z ∈ Fam p)
    (dvd : ∀ i, 1 ≤ i → ∀ m ≤ 3 * i, tI p ^ k ∣ z i m) :
    ∃ W ∈ Fam p, ∀ i, 1 ≤ i → z i i = tI p ^ k * W i i := by
  induction k generalizing z with
  | zero => exact ⟨z, hz, by simp⟩
  | succ k ih =>
    obtain ⟨W, hW, h⟩ := exists_div_one hz dvd
    obtain ⟨W', hW', h'⟩ := ih hW fun i hi m hm => (h i hi m hm).2
    refine ⟨W', hW', fun i hi => ?_⟩
    rw [(h i hi i (by omega)).1, h' i hi, tF_self_eq_period_t]
    ring

theorem exists_congr (P : ℕ) (s : ExtendedRobbaInterval p) (A : ℕ → ℕ → Ainf p) :
    ∃ Z ∈ Fam p, ∀ i, ∀ m ≤ 3 * i, tI p ^ P ∣ Z i m - ainfToRobbaInterval p (A i m) * s := by
  obtain ⟨c, hc⟩ := exists_chineseRemainder_legs (p := p) P
  obtain ⟨a, s', hs⟩ := exists_period_pow_dvd_sub_toInterval s P
  choose y hy using fun i => hc (3 * i) fun m => A i m * s'
  refine ⟨_, (Fam p).mul_mem (inv_mem a (c * 3)) (leg_mem y), fun i m hm => ?_⟩
  simp only [Pi.mul_apply]
  have one : algebraMap ℚ_[p] (ExtendedRobbaInterval p) ((p : ℚ_[p]) ^ (-(a + c * 3 * i : ℕ) : ℤ)) *
      (p : ExtendedRobbaInterval p) ^ (a + c * 3 * i) = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] (ExtendedRobbaInterval p)) p, ← map_pow, ← map_mul, zpow_neg, zpow_natCast,
      inv_mul_cancel₀ (pow_ne_zero _ p_ne), map_one]
  generalize algebraMap ℚ_[p] (ExtendedRobbaInterval p) ((p : ℚ_[p]) ^ (-(a + c * 3 * i : ℕ) : ℤ)) = r at one
  have h := (dvd_sub (hy i m hm) (hs.mul_left ((p : ExtendedRobbaInterval p) ^ (c * (3 * i)) * ainfToRobbaInterval p (A i m)))).mul_left r
  rw [map_mul] at h
  convert h using 1
  linear_combination (ainfToRobbaInterval p (A i m) * s) * one

theorem isCoprime_period_of_theta_ne_zero {b : ExtendedRobbaInterval p} (h : thetaI p b ≠ 0) : IsCoprime b (tI p) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ‖(p : ℂ_[p]) ^ n * (thetaI p b)⁻¹‖ ≤ 1 := by
    have hp : ‖(p : ℂ_[p])‖ < 1 := by
      rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]) p, norm_algebraMap']
      exact Padic.norm_p_lt_one
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 h) hp
    refine ⟨n, ?_⟩
    rw [norm_mul, norm_pow, norm_inv, ← div_eq_mul_inv, div_le_one (norm_pos_iff.2 h)]
    exact hn.le
  obtain ⟨x, hx⟩ := exists_sharp_eq hn
  have : thetaI p (1 - (((p : ℚ_[p]) ^ n)⁻¹ • ainfToRobbaInterval p (teichmuller p x)) * b) = 0 := by
    rw [map_sub, map_one, map_mul, map_smul, thetaInterval_toInterval, theta_teichmuller, hx, Algebra.smul_def, map_inv₀,
      map_pow, map_natCast]
    have : (p : ℂ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    field_simp
    simp
  obtain ⟨y, hy⟩ := associated_period_omega.dvd.trans (thetaI_eq_zero_iff.1 this)
  exact ⟨((p : ℚ_[p]) ^ n)⁻¹ • ainfToRobbaInterval p (teichmuller p x), y, by linear_combination -hy⟩

end DeRhamLocal.IdentityAux
