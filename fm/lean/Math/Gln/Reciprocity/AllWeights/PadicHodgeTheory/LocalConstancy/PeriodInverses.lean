import Gln.PadicHodgeTheory.DeRham.Cyclotomic.Fields

noncomputable section

open DeRhamLocal DeRhamLocal.PeriodAux

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc.PeriodsAux

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

local notation "⟦" x "⟧ₜ" => WittVector.teichmuller p x

theorem q_le_rad : 𝐪 ≤ 𝐪 ^ rad p := by
  simpa using Real.rpow_le_rpow_of_exponent_ge (q_pos (p := p)) q_lt_one.le (rad_lt_one (p := p)).le

theorem norm_teichmuller_primeFlat_le : ‖ainfToRobbaInterval p ⟦pF p⟧ₜ‖ ≤ 𝐪 ^ rad p := by
  have e : ‖ainfToRobbaField p ⟦pF p⟧ₜ‖ = 𝐪 ^ rad p := by rw [norm_toRobba_teichmuller, tiltNorm_pFlat]
  rw [norm_robbaInterval_eq_max, res_T, frob_T, map_pow, map_pow, norm_pow, ← e]
  exact max_le le_rfl (pow_le_of_le_one (norm_nonneg _) (norm_toRobba_le_one _) (Fact.out : p.Prime).ne_zero)

theorem exists_inv_root {c : ℝ} (h : 1 < c) : ∃ n v, ainfToRobbaInterval p ⟦rt n (pF p)⟧ₜ * v = 1 ∧ ‖v‖ ≤ c := by
  obtain ⟨V, hV⟩ := (isUnit_toInterval_teichmuller (pFlat_ne_zero₄ (p := p))).exists_right_inv
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖V‖ h
  have ne : p ^ n ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  obtain ⟨v, hv⟩ := (isUnit_toInterval_teichmuller (x := rt n (pF p)) fun e =>
    pFlat_ne_zero₄ (p := p) (by rw [← root_pow₂ n (pF p), e, zero_pow ne])).exists_right_inv
  have e : v ^ p ^ n = V := by
    have := congrArg (· ^ p ^ n) hv
    simp only [mul_pow, one_pow] at this
    rw [← map_pow, ← map_pow, root_pow₂] at this
    exact left_inv_eq_right_inv ((mul_comm _ _).trans this) hV
  have le : ‖v ^ p ^ n‖ ≤ c ^ p ^ n :=
    e ▸ hn.le.trans (pow_le_pow_right₀ h.le (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le)
  rw [norm_robbaInterval_eq_max, map_pow, map_pow, norm_pow, norm_pow, max_le_iff] at le
  have c0 : 0 ≤ c := zero_le_one.trans h.le
  exact ⟨n, v, hv, max_le (le_of_pow_le_pow_left₀ ne c0 le.1) (le_of_pow_le_pow_left₀ ne c0 le.2)⟩

section
variable {A : Type} [NormedCommRing A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] [NormedAlgebra ℚ_[p] A]

theorem norm_inv_natCast {m : ℕ} (h : ¬ p ∣ m) : ‖(m : ℚ_[p])⁻¹‖ = 1 := by
  rw [norm_inv, Padic.norm_natCast_eq_one_iff.2 ((Fact.out : p.Prime).coprime_iff_not_dvd.2 h), inv_one]

omit [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] in
theorem inv_smul_natCast_mul {m : ℕ} (h : ¬ p ∣ m) (a : A) : (m : ℚ_[p])⁻¹ • ((m : A) * a) = a := by
  have : (m : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 fun e => h (e ▸ dvd_zero p)
  rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ_[p], inv_smul_smul₀ this]

theorem exists_pow_sub_one_mul {E : A} (lt : ‖E - 1‖ < 1) {m : ℕ} (h : ¬ p ∣ m) :
    ∃ w, (E ^ m - 1) * w = E - 1 ∧ ‖w‖ ≤ 1 := by
  have near : ‖(m : ℚ_[p])⁻¹ • ∑ l ∈ Finset.range m, E ^ l - 1‖ < 1 := by
    rw [← inv_smul_natCast_mul h (1 : A), ← smul_sub, norm_smul, norm_inv_natCast h, one_mul]
    have e : ∑ l ∈ Finset.range m, E ^ l - m * 1 = ∑ l ∈ Finset.range m, (E ^ l - 1) := by simp
    rw [e]
    exact (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun l _ =>
      LogAux.pow_sub_one_le lt.le l).trans_lt lt
  obtain ⟨z, hz, nz⟩ := LogAux.exists_div 1 near
  rw [norm_sub_rev 1] at nz
  refine ⟨(m : ℚ_[p])⁻¹ • z, ?_, ?_⟩
  · rw [mul_smul_comm, ← smul_mul_assoc] at hz
    rw [← geom_sum_mul, mul_comm, ← mul_assoc, ← hz, one_mul]
  · rw [norm_smul, norm_inv_natCast h, one_mul]
    exact LogAux.norm_le_one (nz.trans_lt near).le

end

theorem norm_map_associated {a b : Ainf p} (h : Associated a b) : ‖ainfToRobbaField p a‖ = ‖ainfToRobbaField p b‖ := by
  have key : ∀ {a b : Ainf p}, a ∣ b → ‖ainfToRobbaField p b‖ ≤ ‖ainfToRobbaField p a‖ := by
    rintro a _ ⟨c, rfl⟩
    rw [map_mul, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_toRobba_le_one c)
  exact le_antisymm (key h.symm.dvd) (key h.dvd)

theorem norm_teichmullerEps_zero_sub_one : ‖CyclotomicTeichmullerRobba p 0 - 1‖ = ‖ainfToRobbaField p ⟦pF p⟧ₜ‖ * ‖CyclotomicTeichmullerRobba p 1 - 1‖ := by
  have e := norm_map_associated (associated_xi (p := p))
  rw [map_sum] at e
  simp only [map_pow (ainfToRobbaField p)] at e
  rw [← CycloAux.cyclotomicTeichmullerRobba_succ_pow 0, ← geom_sum_mul, norm_mul, ← norm_res_omega, res_toInterval, ← e]
  rfl

theorem norm_teichmullerEps_zero_sub_one_pos : 0 < ‖CyclotomicTeichmullerRobba p 0 - 1‖ := by
  rw [norm_teichmullerEps_zero_sub_one]
  exact mul_pos (norm_pos_iff.2 (T_ne_zero pFlat_ne_zero₄)) (norm_pos_iff.2 (CycloAux.EB_succ_sub_one_ne_zero 0))

theorem norm_teichmullerEps_zero_sub_one_le (n : ℕ) : ‖CyclotomicTeichmullerRobba p 0 - 1‖ ≤ ‖CyclotomicTeichmullerRobba p n - 1‖ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← CycloAux.cyclotomicTeichmullerRobba_succ_pow n] at ih
    exact ih.trans (CycloAux.norm_pow_sub_one_le (norm_toRobba_le_one _) _)

theorem isUnit_teichmullerEps_succ_sub_one (n : ℕ) : IsUnit (CyclotomicTeichmullerInterval p (n + 1) - 1) := by
  cases n with
  | succ n => exact isUnit_cyclotomicTeichmullerInterval_sub_one n
  | zero =>
    have r : res p (CyclotomicTeichmullerInterval p (0 + 1) - 1) = CyclotomicTeichmullerRobba p 1 - 1 := by rw [map_sub, map_one]; rfl
    have f : frob p (CyclotomicTeichmullerInterval p (0 + 1) - 1) = CyclotomicTeichmullerRobba p 0 - 1 := by rw [map_sub, map_one, frob_cyclotomicTeichmullerInterval]
    refine isUnit_of_norm (y := pF p) ?_ ?_ ?_
    · rw [r]; exact CycloAux.EB_succ_sub_one_ne_zero 0
    · rw [f]; exact norm_pos_iff.1 norm_teichmullerEps_zero_sub_one_pos
    · rw [r, f]; exact norm_teichmullerEps_zero_sub_one

theorem exists_inv_period (n : ℕ) : ∃ v, (CyclotomicTeichmullerInterval p (n + 1) - 1) * v = 1 ∧ ‖v‖ ≤ ‖CyclotomicTeichmullerRobba p 0 - 1‖⁻¹ := by
  obtain ⟨v, hv⟩ := (isUnit_teichmullerEps_succ_sub_one (p := p) n).exists_right_inv
  have key : ∀ (k : ℕ) (w : ExtendedRobbaField p), (CyclotomicTeichmullerRobba p k - 1) * w = 1 → ‖w‖ ≤ ‖CyclotomicTeichmullerRobba p 0 - 1‖⁻¹ := fun k w h => by
    rw [eq_inv_of_mul_eq_one_right h, norm_inv]
    exact inv_anti₀ norm_teichmullerEps_zero_sub_one_pos (norm_teichmullerEps_zero_sub_one_le k)
  refine ⟨v, hv, max_le (key (n + 1) (res p v) ?_) (key n (frob p v) ?_)⟩
  · have := congrArg (res p) hv
    rwa [map_mul, map_sub, map_one] at this
  · have := congrArg (frob p) hv
    rwa [map_mul, map_sub, map_one, frob_cyclotomicTeichmullerInterval] at this

theorem exists_inv_eps : ∃ c ≥ 1, ∀ n i : ℕ, ¬ p ^ n ∣ i → ∃ v, (CyclotomicTeichmullerInterval p n ^ i - 1) * v = 1 ∧ ‖v‖ ≤ c := by
  refine ⟨‖CyclotomicTeichmullerRobba p 0 - 1‖⁻¹, (one_le_inv₀ norm_teichmullerEps_zero_sub_one_pos).2 (CycloAux.norm_cyclotomicTeichmullerRobba_sub_one_lt 0).le, fun n i h => ?_⟩
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := i) (fun e => h (e ▸ dvd_zero _)) p
    (Fact.out : p.Prime).ne_one
  obtain ⟨l, rfl⟩ : ∃ l, n = l + 1 + k := by
    have : ¬ n ≤ k := fun le => h ((pow_dvd_pow p le).mul_right m)
    exact ⟨n - k - 1, by omega⟩
  obtain ⟨v, hv, nv⟩ := exists_inv_period (p := p) l
  obtain ⟨w, hw, nw⟩ := exists_pow_sub_one_mul (CycloAux.norm_cyclotomicTeichmullerInterval_sub_one_lt (p := p) (l + 1)) hm
  exact ⟨w * v, by rw [pow_mul, CycloAux.cyclotomicTeichmullerInterval_add_pow, ← mul_assoc, hw, hv], (LogAux.mul_le nw).trans nv⟩

theorem exists_primitiveRoot {N : ℕ} (h : ¬ p ∣ N) : ∃ ζ : Flat p, IsPrimitiveRoot ⟦ζ⟧ₜ N := by
  have : NeZero (N : Flat p) := ⟨fun e => h ((CharP.cast_eq_zero_iff (Flat p) p N).1 e)⟩
  obtain ⟨ζ, hζ⟩ := (flat_splits (Polynomial.cyclotomic.monic N (Flat p))).exists_eval_eq_zero
    (Polynomial.degree_cyclotomic_pos N _ (Nat.pos_of_ne_zero fun e => h (e ▸ dvd_zero p))).ne'
  refine ⟨ζ, (Polynomial.isRoot_cyclotomic_iff.1 hζ).map_of_injective fun x y e => ?_⟩
  simpa using congrArg (fun a : Ainf p => a.coeff 0) e

theorem sum_pow_eq {R : Type} [CommRing R] [IsDomain R] {τ : R} {N i k : ℕ} (h : IsPrimitiveRoot τ N) (hi : i < N)
    (hk : k < N) : ∑ l ∈ Finset.range N, (τ ^ l) ^ (N - i) * (τ ^ l) ^ k = if k = i then (N : R) else 0 := by
  have e : ∀ l, (τ ^ l) ^ (N - i) * (τ ^ l) ^ k = (τ ^ (N - i + k)) ^ l := fun l => by ring
  simp only [e]
  split_ifs with ki
  · rw [ki, Nat.sub_add_cancel hi.le, h.pow_eq_one]; simp
  · have g := geom_sum_mul (τ ^ (N - i + k)) N
    rw [pow_right_comm, h.pow_eq_one, one_pow, sub_self] at g
    refine (mul_eq_zero.1 g).resolve_right fun z => ki (h.pow_inj hk hi ?_)
    have := congrArg (· * τ ^ i) (sub_eq_zero.1 z)
    simp only [one_mul] at this
    rwa [← pow_add, show N - i + k + i = N + k by omega, pow_add, h.pow_eq_one, one_mul] at this

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc.PeriodsAux
