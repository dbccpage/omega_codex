import Gln.PadicHodgeTheory.DeRham.LocalToGlobal.Statement
import Gln.PadicHodgeTheory.DeRham.LocalIdentity.ElementaryModifications

noncomputable section

namespace DeRhamLocal.LocMainAux

open DeRhamLocal WittVector Finset Filter Topology

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

theorem q_pos : 0 < 𝐪 := inv_pos.2 (by exact_mod_cast (Fact.out : p.Prime).pos)
theorem q_lt_one : 𝐪 < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

theorem isSmall_teichmuller {x : Flat p} (h : ¬ IsUnit x) : IsSmall (teichmuller p x) := by
  intro n
  rcases n.eq_zero_or_pos with rfl | pos
  · rwa [teichmuller_coeff_zero]
  · rw [teichmuller_coeff_pos p x n pos]; exact not_isUnit_zero

variable (p) in
def small : Ideal (Ainf p) where
  carrier := {a | IsSmall a}
  add_mem' := IsSmall.add
  zero_mem' := fun n => by rw [zero_coeff]; exact not_isUnit_zero
  smul_mem' := fun b _ h => IsSmall.mul_left b h

theorem not_isUnit_root {x : Flat p} (h : nrm x ≤ 𝐪) (j : ℕ) : ¬ IsUnit (rt j x) := fun u => by
  have := u.pow (p ^ j)
  rw [root_pow₂, flat_isUnit_iff] at this
  exact absurd (this ▸ h) (not_le.2 q_lt_one)

theorem mk_xi (j : ℕ) : Ideal.Quotient.mk (small p) (xi p j) = Ideal.Quotient.mk (small p) p := by
  have : Ideal.Quotient.mk (small p) (teichmuller p (rt j (pF p))) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (isSmall_teichmuller (not_isUnit_root tiltNorm_pFlat.le j))
  rw [xi, map_sub, this, sub_zero]

theorem root_add_pow₅ (n k : ℕ) (x : Flat p) : rt (n + k) x ^ p ^ k = rt n x := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', pow_mul, ← add_assoc, root_succ_pow₃, ih]

theorem root_dvd_root_of_le {m n : ℕ} (h : n ≤ m) (x : Flat p) : rt m x ∣ rt n x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [← root_add_pow₅ n k x]
  exact dvd_pow_self _ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)

theorem pow_mul_mem (K : ℕ) (a : Ainf p) : (p : Ainf p) ^ K * a ∈ modulus p K :=
  Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))

theorem isThin {K j κ N : ℕ} {u : Ainf p} (hu : IsSmall u) (dvd : constantCoeff u ∣ rt (j + κ) (pF p) ^ N)
    (lt : N * K < p ^ κ) : IsThin K j u := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_lt lt
  obtain ⟨c, hc⟩ := dvd
  obtain ⟨w, hw, -⟩ := exists_eq_teichmuller_add u
  rw [constantCoeff_apply] at hc
  set x := rt (j + κ) (pF p) with hx
  obtain ⟨z, hz⟩ := sub_dvd_pow_sub_pow (teichmuller p (u.coeff 0)) (p * -w) K
  have e : rt j (pF p) = u.coeff 0 ^ K * (c ^ K * x ^ r) * x := by
    rw [← root_add_pow₅ j κ, ← hx, hr, pow_succ, pow_add, pow_mul, hc]
    ring
  refine ⟨hu, (z * teichmuller p (c ^ K * x ^ r)) * teichmuller p x,
    IsSmall.mul_left _ (isSmall_teichmuller (not_isUnit_root tiltNorm_pFlat.le _)), ?_⟩
  convert pow_mul_mem K ((-w) ^ K * teichmuller p (c ^ K * x ^ r) * teichmuller p x) using 1
  rw [mul_neg, sub_neg_eq_add, ← hw, ← mul_neg, mul_pow] at hz
  rw [e, map_mul, map_mul, map_pow]
  linear_combination (teichmuller p (c ^ K * x ^ r) * teichmuller p x) * hz

theorem eps_sub_one_dvd {m n : ℕ} (h : n ≤ m) : rt m (epsF p) - 1 ∣ rt n (pF p) ^ 2 := by
  have two : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have e : rt 0 (epsF p) = epsF p := by simpa using root_pow₂ 0 (epsF p)
  have h₀ : epsF p - 1 ∣ pF p ^ 2 := by
    rw [flat_dvd_iff, nrm_pow, tiltNorm_pFlat, ← e, tiltNorm_root_eps_sub_one, ← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_ge q_pos q_lt_one.le ?_
    rw [pow_zero, mul_one, div_le_iff₀ (by linarith)]
    push_cast
    linarith
  have := map_dvd (rt m) h₀
  rw [map_sub, map_one, map_pow] at this
  exact this.trans (pow_dvd_pow_of_dvd (root_dvd_root_of_le h _) 2)

theorem isThin_prod {K j κ m P : ℕ} (g : PadicAbsoluteGaloisGroup₃ p) {σ : Ainf p} (hσ : σ = teichmuller p (rt m (epsF p) - 1))
    (hm : j + κ ≤ m) (T : Finset ℕ) (hT : ∀ l ∈ T, j + κ ≤ l) (lt : (4 + P * T.card) * K < p ^ κ) :
    IsThin K j (σ * galoisAinf g σ * ∏ l ∈ T, xi p l ^ P) := by
  refine isThin ?_ ?_ lt
  · rw [mul_assoc, mul_comm]
    refine IsSmall.mul_left _ (hσ ▸ isSmall_teichmuller ?_)
    have := not_isUnit_root (tiltNorm_epsFlat_sub_one_le (p := p)) m
    rwa [map_sub, map_one] at this
  · have h₁ : constantCoeff σ ∣ rt (j + κ) (pF p) ^ 2 := by
      rw [hσ, constantCoeff_apply, teichmuller_coeff_zero]
      exact eps_sub_one_dvd hm
    have h₂ : constantCoeff (galoisAinf g σ) ∣ constantCoeff σ := by
      rw [flat_dvd_iff, constantCoeff_apply, constantCoeff_apply, galoisAinf, map_coeff, ← smul_flat_def, nrm_smul]
    have h₃ : ∀ l ∈ T, constantCoeff (xi p l ^ P) ∣ rt (j + κ) (pF p) ^ P := fun l hl => by
      rw [map_pow, xi, map_sub, map_natCast, CharP.cast_eq_zero, zero_sub, constantCoeff_apply,
        teichmuller_coeff_zero]
      exact pow_dvd_pow_of_dvd (neg_dvd.2 (root_dvd_root_of_le (hT l hl) _)) P
    have h₄ := prod_dvd_prod_of_dvd _ _ h₃
    rw [prod_const, ← pow_mul] at h₄
    rw [map_mul, map_mul, map_prod, pow_add, show 4 = 2 + 2 from rfl, pow_add]
    exact mul_dvd_mul (mul_dvd_mul h₁ (h₂.trans h₁)) h₄

theorem exists_large {ε : ℝ} (pos : 0 < ε) (A B P : ℕ) : ∃ K₁ : ℕ, ∀ K i κ : ℕ, K₁ ≤ K → i = ⌊ε * K⌋₊ →
    κ = ⌈(K : ℝ) ^ (1 / 3 : ℝ)⌉₊ → A + B * κ ≤ i ∧ (4 + P * K) * K < 2 ^ κ := by
  have h₁ : Tendsto (fun K : ℕ => (K : ℝ) ^ (1 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have h₂ := (tendsto_pow_const_div_const_pow_of_one_lt 6 (r := 2) one_lt_two).comp
    (tendsto_nat_ceil_atTop.comp h₁)
  have h₃ := (h₁.eventually_ge_atTop 1).and ((h₁.eventually_ge_atTop ((A + 2 * B) / ε)).and
    (h₂.eventually_lt_const (show (0 : ℝ) < 1 / (4 + P) by positivity)))
  obtain ⟨K₁, hK⟩ := eventually_atTop.1 h₃
  refine ⟨K₁, fun K i κ le hi hκ => ?_⟩
  obtain ⟨one, big, lt⟩ := hK K le
  simp only [Function.comp_apply] at lt
  rw [← hκ] at lt
  have cube : ((K : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = K := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul K.cast_nonneg]; norm_num
  have up : (κ : ℝ) < (K : ℝ) ^ (1 / 3 : ℝ) + 1 := hκ ▸ Nat.ceil_lt_add_one (by linarith)
  have low : (K : ℝ) ^ (1 / 3 : ℝ) ≤ κ := hκ ▸ Nat.le_ceil _
  generalize (K : ℝ) ^ (1 / 3 : ℝ) = t at one big cube up low
  rw [div_le_iff₀ pos] at big
  have hA : (0 : ℝ) ≤ A := A.cast_nonneg
  have hB : (0 : ℝ) ≤ B := B.cast_nonneg
  constructor
  · rw [hi]
    refine Nat.le_floor ?_
    push_cast
    have a₁ : (B : ℝ) * κ ≤ B * (2 * t) := mul_le_mul_of_nonneg_left (by linarith) hB
    have a₂ : (A : ℝ) ≤ A * t := le_mul_of_one_le_right hA one
    have a₃ : ((A : ℝ) + 2 * B) * t ≤ t * ε * t := mul_le_mul_of_nonneg_right big (by linarith)
    have a₄ : t * ε * t ≤ t * ε * t * t := le_mul_of_one_le_right (by positivity) one
    rw [← cube]
    linarith
  · have a₁ : (K : ℝ) ≤ κ ^ 3 := cube ▸ pow_le_pow_left₀ (by linarith) low 3
    have a₂ : K ≤ κ ^ 3 := by exact_mod_cast a₁
    rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul] at lt
    have a₃ : κ ^ 6 * (4 + P) < 2 ^ κ := by exact_mod_cast lt
    have a₄ : K * K ≤ κ ^ 3 * κ ^ 3 := Nat.mul_le_mul a₂ a₂
    have a₅ : K ≤ K * K := Nat.le_mul_self K
    calc (4 + P * K) * K = 4 * K + P * (K * K) := by ring
      _ ≤ 4 * (κ ^ 3 * κ ^ 3) + P * (κ ^ 3 * κ ^ 3) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (a₅.trans a₄)) (Nat.mul_le_mul_left _ a₄)
      _ = κ ^ 6 * (4 + P) := by ring
      _ < 2 ^ κ := a₃

theorem norm_cyclotomicCharSubOne_le_iff (g : PadicAbsoluteGaloisGroup₃ p) (n : ℕ) : ‖cyclotomicCharSubOne g‖ ≤ 𝐪 ^ n ↔ (p : ℤ_[p]) ^ n ∣ (chi p g : ℤ_[p]) - 1 := by
  rw [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow, zpow_neg, zpow_natCast, inv_pow]
  rfl

theorem exists_unit_part {y : ℤ_[p]} {n m : ℕ} (h : (p : ℤ_[p]) ^ n ∣ y) (h' : ¬ (p : ℤ_[p]) ^ (n + m) ∣ y)
    (P K : ℕ) : ∃ (r w : ℕ) (c : ℤ_[p]), r ≤ m ∧ y ^ P * w = p ^ (P * (n + r)) + p ^ K * c := by
  obtain ⟨y, rfl⟩ := h
  have ne : y ≠ 0 := by rintro rfl; simp at h'
  obtain ⟨r, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ne PadicInt.irreducible_p
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec K ((u⁻¹ : ℤ_[p]ˣ) ^ P : ℤ_[p]))
  refine ⟨r, PadicInt.appr ((u⁻¹ : ℤ_[p]ˣ) ^ P : ℤ_[p]) K, -(p ^ (P * (n + r)) * u ^ P * c), ?_, ?_⟩
  · by_contra lt
    exact h' (by rw [pow_add]; exact mul_dvd_mul_left _ ((pow_dvd_pow _ (by omega)).mul_left _))
  · have e : (u : ℤ_[p]) ^ P * (u⁻¹ : ℤ_[p]ˣ) ^ P = 1 := by rw [← mul_pow, Units.mul_inv, one_pow]
    linear_combination (p : ℤ_[p]) ^ (P * (n + r)) * e - (p : ℤ_[p]) ^ (P * (n + r)) * (u : ℤ_[p]) ^ P * hc

end DeRhamLocal.LocMainAux
