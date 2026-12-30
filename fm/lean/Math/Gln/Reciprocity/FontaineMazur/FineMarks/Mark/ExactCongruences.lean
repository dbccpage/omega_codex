import Gln.Reciprocity.FontaineMazur.FineMarks.Mark.CoefficientPowerSum

noncomputable section

open Polynomial Finset Filter Topology

namespace FontaineMazurTheory.Fine

variable {O 𝔼 : Type*} [CommRing O] [NormedCommRing 𝔼] [NormedAlgebra ℝ 𝔼] (j : O →+* 𝔼) {p ϱ : ℝ} {r H : ℕ}

def scaled (ϱ : ℝ) : O[X] →+* 𝔼[X] := (compRingHom (C (algebraMap ℝ 𝔼 ϱ) * X)).comp (mapRingHom j)

@[simp] theorem coeff_scaled (B : O[X]) (n : ℕ) : (scaled j ϱ B).coeff n = ϱ ^ n • j (B.coeff n) := by
  change ((B.map j).comp _).coeff n = _
  rw [comp_C_mul_X_coeff, coeff_map, Algebra.smul_def, map_pow, mul_comm]

@[simp] theorem scaled_C (a : O) : scaled j ϱ (C a) = C (j a) := by simp [scaled]

theorem natDegree_scaled_le {B : O[X]} (u : 𝔼) (h : B.natDegree ≤ r) : (C u * scaled j ϱ B).natDegree ≤ r := by
  rw [natDegree_le_iff_coeff_eq_zero] at h ⊢
  intro n hn
  simp [h n hn]

theorem scaled_expand (B : O[X]) : scaled j ϱ (expand O H B) = expand 𝔼 H (scaled j (ϱ ^ H) B) := by
  refine RingHom.congr_fun (f := (scaled j ϱ).comp (expand O H).toRingHom)
    (g := (expand 𝔼 H).toRingHom.comp (scaled j (ϱ ^ H))) (ringHom_ext (by simp) ?_) B
  simp [scaled, mul_pow]

structure IsPurePoly (r : ℕ) (ϱ : ℝ) (P : O[X]) : Prop where
  natDegree_le : P.natDegree ≤ r
  coeff_le : ∀ n, ‖ϱ ^ n • j (P.coeff n)‖ ≤ 2 ^ r * ϱ ^ r
  exists_inv : ∃ d, j (P.coeff 0) * d = 1 ∧ ‖d‖ * ϱ ^ r ≤ 1

def NearUnipotent (e : 𝔼) (r : ℕ) (ϱ η : ℝ) (P : O[X]) : Prop :=
  ∀ n, ‖e * ((ϱ ^ r)⁻¹ • ϱ ^ n • j (P.coeff n) - ((X - 1) ^ r : 𝔼[X]).coeff n)‖ ≤ η

variable {j} [NormOneClass 𝔼]

theorem IsPurePoly.coeffSum_le {P : O[X]} (h : IsPurePoly j r ϱ P) (pos : 0 < p) {d : 𝔼} (hd : ‖d‖ * ϱ ^ r ≤ 1) :
    coeffSum p (C d * scaled j ϱ P) ≤ (r + 1) * (2 ^ r) ^ p := by
  refine coeffSum_le_mul pos (natDegree_scaled_le j d h.natDegree_le) fun n _ => ?_
  rw [coeff_C_mul, coeff_scaled]
  refine (norm_mul_le_of_le le_rfl (h.coeff_le n)).trans ?_
  rw [mul_left_comm]
  exact mul_le_of_le_one_right (by positivity) hd

theorem exists_round {c : ℝ} (dense : ∀ x, ∃ a, ‖j a - x‖ ≤ c) (pos : 0 < p) (hϱ : 1 ≤ ϱ) {u : 𝔼} (hu : IsUnit u)
    (Q : 𝔼[X]) : ∃ B : O[X], B.natDegree ≤ Q.natDegree ∧
      coeffSum p (C u * scaled j ϱ B - Q) ≤ (Q.natDegree + 1) * (‖u‖ * ϱ ^ Q.natDegree * c) ^ p := by
  obtain ⟨u', inv⟩ := hu.exists_right_inv
  choose a ha using fun n => dense ((ϱ ^ n)⁻¹ • (u' * Q.coeff n))
  have deg : (∑ n ∈ range (Q.natDegree + 1), monomial n (a n)).natDegree ≤ Q.natDegree :=
    natDegree_sum_le_of_forall_le _ _ fun n hn => (natDegree_monomial_le _).trans (mem_range_succ_iff.1 hn)
  refine ⟨_, deg, coeffSum_le_mul pos ((natDegree_sub_le ..).trans (max_le (natDegree_scaled_le j u deg) le_rfl))
    fun n hn => ?_⟩
  have : u * ϱ ^ n • j (a n) - Q.coeff n = u * ϱ ^ n • (j (a n) - (ϱ ^ n)⁻¹ • (u' * Q.coeff n)) := by
    rw [smul_sub, smul_inv_smul₀ (by positivity), mul_sub, ← mul_assoc, inv, one_mul]
  rw [coeff_sub, coeff_C_mul, coeff_scaled]
  simp only [finsetSum_coeff, coeff_monomial, sum_ite_eq', mem_range_succ_iff.2 hn, if_true]
  rw [this, mul_assoc]
  refine norm_mul_le_of_le le_rfl ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul (pow_le_pow_right₀ hϱ hn) (ha n) (norm_nonneg _) (by positivity)

theorem exists_relation {c : ℝ} (dense : ∀ x, ∃ a, ‖j a - x‖ ≤ c) (pos : 0 < p) (le : p ≤ 1) {e : 𝔼} (he : ‖e‖ ≤ 1)
    (r : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ η > 0, ∃ D : ℕ, ∀ {ϱ P u}, 1 ≤ ϱ → IsPurePoly j r ϱ P →
      NearUnipotent j e r ϱ η P → IsUnit u → ‖u‖ * ϱ ^ D ≤ η →
      ∃ B, P ∣ B ∧ B.natDegree ≤ D ∧ coeffSum p (C u * scaled j ϱ B - C e * (X - 1)) ≤ ε := by
  obtain ⟨Q, hQ⟩ := exists_coeffSum_sub_pow_le 𝔼 pos le r (half_pos hε)
  have hc : 0 ≤ c := (dense 0).elim fun _ h => (norm_nonneg _).trans h
  set D := (C e * Q).natDegree
  have cont : Continuous fun η : ℝ =>
      (r + 1) * (2 ^ r : ℝ) ^ p * ((D + 1) * (η * c) ^ p) + (r + 1) * η ^ p * coeffSum p Q := by
    fun_prop (disch := exact pos.le)
  obtain ⟨η, hη, small⟩ := ((cont.tendsto' 0 0 (by simp [pos.ne'])).eventually_le_const (half_pos hε)).exists_gt
  refine ⟨η, hη, r + D, fun {ϱ P u} hϱ hP near hu fine => ?_⟩
  have hr : 0 < ϱ ^ r := by positivity
  obtain ⟨B, deg, hB⟩ := exists_round dense pos hϱ ((hr.ne'.isUnit.map (algebraMap ℝ 𝔼)).mul hu) (C e * Q)
  refine ⟨P * B, dvd_mul_right .., natDegree_mul_le_of_le hP.natDegree_le deg, ?_⟩
  set d := algebraMap ℝ 𝔼 (ϱ ^ r)⁻¹ with hd
  have inv : C d * C (algebraMap ℝ 𝔼 (ϱ ^ r)) = 1 := by rw [← map_mul, ← map_mul, inv_mul_cancel₀ hr.ne']; simp
  replace hB := hB.trans (show _ ≤ (D + 1) * (η * c) ^ p by
    gcongr
    rwa [← Algebra.smul_def, norm_smul, Real.norm_of_nonneg hr.le, mul_comm (ϱ ^ r), mul_assoc, ← pow_add])
  have h₁ := hP.coeffSum_le pos (d := d) (by
    rw [norm_algebraMap', Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hr.ne'])
  have h₂ : coeffSum p (C e * (C d * scaled j ϱ P - (X - 1) ^ r)) ≤ (r + 1) * η ^ p := by
    refine coeffSum_le_mul pos ((natDegree_C_mul_le ..).trans ((natDegree_sub_le ..).trans
      (max_le (natDegree_scaled_le j d hP.natDegree_le) (by compute_degree!)))) fun n _ => ?_
    rw [coeff_C_mul, coeff_sub, coeff_C_mul, coeff_scaled, hd, ← Algebra.smul_def]
    exact near n
  have h₃ := (coeffSum_C pos e).trans_le (Real.rpow_le_one (norm_nonneg e) he pos.le)
  have := (coeffSum_sub_le pos le _ _).trans (add_le_add (((coeffSum_add_le pos le _ _).trans (add_le_add
    (coeffSum_mul_le_of_le pos le h₁ hB) (coeffSum_mul_le_of_le pos le h₂ le_rfl))).trans small)
    (coeffSum_mul_le_of_le pos le h₃ hQ))
  refine le_trans (le_of_eq (congrArg _ ?_)) (this.trans_eq (by ring))
  simp only [map_mul]
  linear_combination (-C u * scaled j ϱ P * scaled j ϱ B) * inv

theorem IsPurePoly.exists_shift {F : O[X]} (h : IsPurePoly j r (ϱ ^ H) F) (pos : 0 < p) (le : p ≤ 1) :
    ∃ J : O[X], X ^ H ∣ J ∧ J.natDegree ≤ r * H ∧ C (F.coeff 0) - J = expand O H F ∧ ∀ u B,
      coeffSum p (C u * scaled j ϱ (J * B)) ≤
        (1 + (r + 1) * (2 ^ r) ^ p) * coeffSum p (C (u * j (F.coeff 0)) * scaled j ϱ B) := by
  refine ⟨C (F.coeff 0) - expand O H F, ?_, (natDegree_sub_le ..).trans ?_, by ring, fun u B => ?_⟩
  · simpa using map_dvd (expand O H) (X_dvd_iff.2 (by simp) : X ∣ C (F.coeff 0) - F)
  · simpa [natDegree_expand] using Nat.mul_le_mul_right H h.natDegree_le
  obtain ⟨d, inv, hd⟩ := h.exists_inv
  have := (coeffSum_sub_le pos le _ _).trans (add_le_add (coeffSum_one pos).le
    ((coeffSum_expand_le pos le H _).trans (h.coeffSum_le pos hd)))
  refine le_trans (le_of_eq (congrArg _ ?_)) (coeffSum_mul_le_of_le pos le this le_rfl)
  replace inv := congrArg C inv
  simp only [map_mul, map_sub, scaled_C, scaled_expand, expand_C, map_one] at inv ⊢
  linear_combination (C u * scaled j ϱ B * expand 𝔼 H (scaled j (ϱ ^ H) F)) * inv

variable (j) in
def HasHighDegreeTerms (p ϱ : ℝ) (u : 𝔼) (I : Ideal O[X]) (H D : ℕ) (c : ℝ) (B : O[X]) : Prop :=
  ∃ A, X ^ H ∣ A ∧ A.natDegree ≤ D ∧ B - A ∈ I ∧ coeffSum p (C u * scaled j ϱ A) ≤ c

theorem exists_vectors {c : ℝ} (dense : ∀ x, ∃ a, ‖j a - x‖ ≤ c) (pos : 0 < p) (le : p ≤ 1) {e : 𝔼} (he : ‖e‖ ≤ 1)
    (r : ℕ) : ∃ L > 0, ∀ ε > 0, ε ≤ 1 → ∃ η > 0, ∃ D : ℕ, ∀ {ϱ H P F u} (I : Ideal O[X]), 1 ≤ ϱ →
      IsPurePoly j r ϱ P → IsPurePoly j r (ϱ ^ H) F → P ∈ I → expand O H F ∈ I →
      NearUnipotent j e r ϱ η P → IsUnit u → ‖u‖ * 2 ^ r * ϱ ^ (r * H + D) ≤ η →
      ∃ ω ω' : O, ‖u * j ω - e‖ ^ p ≤ ε ∧ ‖u * ϱ • j ω' - e‖ ^ p ≤ ε ∧
        HasHighDegreeTerms j p ϱ u I H (r * H + D) (L * 2) (C ω) ∧ HasHighDegreeTerms j p ϱ u I H (r * H + D) (L * ε) (C ω' * X - C ω) := by
  refine ⟨1 + (r + 1) * (2 ^ r) ^ p, by positivity, fun ε hε one => ?_⟩
  obtain ⟨η, hη, D, hD⟩ := exists_relation dense pos le he r hε
  refine ⟨η, hη, D, fun {ϱ H P F u} I hϱ hP hF memP memF near hu fine => ?_⟩
  obtain ⟨J, dvd, degJ, eq, hJ⟩ := hF.exists_shift pos le
  obtain ⟨B, hPB, deg, hB⟩ := hD (u := u * j (F.coeff 0)) hϱ hP near
    (hu.mul (hF.exists_inv.elim fun _ h => .of_mul_eq_one _ h.1)) (le_trans (by
      have := hF.coeff_le 0
      rw [pow_zero, one_smul] at this
      exact (mul_le_mul_of_nonneg_right (norm_mul_le_of_le le_rfl this) (by positivity)).trans_eq (by ring)) fine)
  set d := F.coeff 0
  have h₀ : ‖u * j (d * -B.coeff 0) - e‖ ^ p ≤ ε := by
    refine le_trans (le_of_eq (congrArg (· ^ p) ?_)) ((coeff_le_coeffSum pos _ 0).trans hB)
    rw [← norm_neg, coeff_sub, coeff_C_mul]; congr 1; simp; ring
  refine ⟨d * -B.coeff 0, d * B.coeff 1, h₀, ?_, ⟨J * C (-B.coeff 0), dvd.mul_right _,
    natDegree_mul_le_of_le degJ (by simp), ?_, (hJ _ _).trans ?_⟩,
    ⟨J * (C (B.coeff 1) * X + C (B.coeff 0) - B), dvd.mul_right _, natDegree_mul_le_of_le degJ ?_, ?_,
      (hJ _ _).trans ?_⟩⟩
  · refine le_trans (le_of_eq (congrArg (‖·‖ ^ p) ?_)) ((coeff_le_coeffSum pos _ 1).trans hB)
    rw [coeff_sub, coeff_C_mul]; simp [coeff_one, mul_assoc]
  · rw [C_mul, ← sub_mul, eq]; exact I.mul_mem_right _ memF
  · gcongr
    have := norm_add_rpow_le pos le (u * j (d * -B.coeff 0) - e) e
    rw [sub_add_cancel] at this
    rw [scaled_C, ← C_mul, coeffSum_C pos, mul_assoc, ← map_mul]
    linarith [Real.rpow_le_one (norm_nonneg e) he pos.le]
  · rw [natDegree_le_iff_coeff_eq_zero] at deg ⊢
    rintro (_ | _ | n) hn <;> simp [deg _ hn]
  · convert I.add_mem (I.mul_mem_right (C (B.coeff 1) * X + C (B.coeff 0)) memF)
      (I.mul_mem_left J (I.mem_of_dvd hPB memP)) using 1
    rw [← eq]; simp only [map_mul, map_neg]; ring
  · gcongr
    refine (coeffSum_mono pos fun n => ?_).trans hB
    simp only [coeff_sub, coeff_C_mul, coeff_scaled]
    rcases n with _ | _ | n <;> simp [coeff_one, coeff_X]

end FontaineMazurTheory.Fine
