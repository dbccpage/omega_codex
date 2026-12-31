import Gln.PadicHodgeTheory.DeRham.LocalIdentity.Identity

noncomputable section

namespace DeRhamLocal.LocalMainAux

open WittVector Finset

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

theorem one_lt_p : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
theorem p_pos : (0 : ℝ) < p := one_pos.trans one_lt_p
theorem q_pos : (0 : ℝ) < 𝐪 := inv_pos.2 p_pos
theorem q_le_one : 𝐪 ≤ 1 := inv_le_one_of_one_le₀ one_lt_p.le
theorem q_pow_le {m n : ℕ} (h : m ≤ n) : 𝐪 ^ n ≤ 𝐪 ^ m := pow_le_pow_of_le_one q_pos.le q_le_one h
theorem q_pow_le_one (n : ℕ) : 𝐪 ^ n ≤ 1 := pow_le_one₀ q_pos.le q_le_one
theorem p_pow_le {m n : ℕ} (h : m ≤ n) : (p : ℝ) ^ m ≤ (p : ℝ) ^ n := pow_le_pow_right₀ one_lt_p.le h

theorem q_mul_p_le {m n K : ℕ} (h : K + n ≤ m) : 𝐪 ^ m * (p : ℝ) ^ n ≤ 𝐪 ^ K := by
  calc 𝐪 ^ m * (p : ℝ) ^ n ≤ 𝐪 ^ (K + n) * (p : ℝ) ^ n := mul_le_mul_of_nonneg_right (q_pow_le h) (pow_pos p_pos _).le
    _ = 𝐪 ^ K := by rw [pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ p_pos.ne', one_pow, mul_one]

theorem norm_res_le (b : ExtendedRobbaInterval p) : ‖res p b‖ ≤ ‖b‖ := by rw [norm_robbaInterval_eq_max]; exact le_max_left _ _

theorem norm_p_pow_I (n : ℕ) : ‖(p : ExtendedRobbaInterval p) ^ n‖ = 𝐪 ^ n := by
  rw [norm_robbaInterval_eq_max, map_pow, map_pow, map_natCast, map_natCast, max_self, norm_pow, norm_p_B]

theorem norm_smul_I (g : PadicAbsoluteGaloisGroup₃ p) (b : ExtendedRobbaInterval p) : ‖g • b‖ = ‖b‖ := norm_robbaIntervalMap _ b

theorem smul_toInterval (g : PadicAbsoluteGaloisGroup₃ p) (a : Ainf p) : g • ainfToRobbaInterval p a = ainfToRobbaInterval p (galoisAinf g a) := robbaIntervalMap_toInterval _ a

theorem ultra_add {E : Type} [SeminormedAddCommGroup E] [IsUltrametricDist E] {x y : E} {c : ℝ}
    (hx : ‖x‖ ≤ c) (hy : ‖y‖ ≤ c) : ‖x + y‖ ≤ c :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)

theorem mul_le {E : Type} [SeminormedRing E] {x y : E} {c c' : ℝ} (hx : ‖x‖ ≤ c) (hy : ‖y‖ ≤ c') :
    ‖x * y‖ ≤ c * c' :=
  (norm_mul_le x y).trans (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))

def IsApproximationInRobba (K : ℕ) (a : Ainf p) (y : ExtendedRobbaInterval p) : Prop := ‖ainfToRobbaField p a - res p y‖ ≤ 𝐪 ^ K

section
variable {K : ℕ} {a a' : Ainf p} {y y' : ExtendedRobbaInterval p}

theorem IsApproximationInRobba.refl (K : ℕ) (a : Ainf p) : IsApproximationInRobba K a (ainfToRobbaInterval p a) := by
  rw [IsApproximationInRobba, res_toInterval, sub_self, norm_zero]; exact (pow_pos q_pos _).le

theorem IsApproximationInRobba.norm_le (h : IsApproximationInRobba K a y) : ‖res p y‖ ≤ 1 := by
  have e : res p y = ainfToRobbaField p a + -(ainfToRobbaField p a - res p y) := by ring
  rw [e]
  exact ultra_add (norm_toRobba_le_one a) (by rw [norm_neg]; exact le_trans h (q_pow_le_one K))

theorem IsApproximationInRobba.add (h : IsApproximationInRobba K a y) (h' : IsApproximationInRobba K a' y') : IsApproximationInRobba K (a + a') (y + y') := by
  have e : ainfToRobbaField p (a + a') - res p (y + y') = (ainfToRobbaField p a - res p y) + (ainfToRobbaField p a' - res p y') := by
    rw [map_add, map_add]; ring
  rw [IsApproximationInRobba, e]; exact ultra_add h h'

theorem IsApproximationInRobba.sub (h : IsApproximationInRobba K a y) (h' : IsApproximationInRobba K a' y') : IsApproximationInRobba K (a - a') (y - y') := by
  have e : ainfToRobbaField p (a - a') - res p (y - y') = (ainfToRobbaField p a - res p y) + -(ainfToRobbaField p a' - res p y') := by
    rw [map_sub, map_sub]; ring
  rw [IsApproximationInRobba, e]; exact ultra_add h (by rw [norm_neg]; exact h')

theorem IsApproximationInRobba.mul (h : IsApproximationInRobba K a y) (h' : IsApproximationInRobba K a' y') : IsApproximationInRobba K (a * a') (y * y') := by
  have e : ainfToRobbaField p (a * a') - res p (y * y') = (ainfToRobbaField p a - res p y) * ainfToRobbaField p a' + res p y * (ainfToRobbaField p a' - res p y') := by
    rw [map_mul, map_mul]; ring
  rw [IsApproximationInRobba, e]
  exact ultra_add ((mul_le h (norm_toRobba_le_one a')).trans_eq (mul_one _)) ((mul_le h.norm_le h').trans_eq (one_mul _))

theorem IsApproximationInRobba.sum {ι : Type} (s : Finset ι) {f : ι → Ainf p} {z : ι → ExtendedRobbaInterval p} (h : ∀ i ∈ s, IsApproximationInRobba K (f i) (z i)) :
    IsApproximationInRobba K (∑ i ∈ s, f i) (∑ i ∈ s, z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsApproximationInRobba.refl K (0 : Ainf p)
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem IsApproximationInRobba.gal (h : IsApproximationInRobba K a y) (g : PadicAbsoluteGaloisGroup₃ p) : IsApproximationInRobba K (galoisAinf g a) (g • y) := by
  have e : ainfToRobbaField p (galoisAinf g a) = robbaMap (.gal g) (ainfToRobbaField p a) := (robbaMap_toRobba (.gal g) a).symm
  rw [IsApproximationInRobba, e, smul_eq_robbaIntervalMap, res_robbaIntervalMap, ← map_sub, norm_robbaMap]; exact h

theorem IsApproximationInRobba.mem_res (h : IsApproximationInRobba K a y) (le : ‖res p y‖ ≤ 𝐪 ^ K) : a ∈ modulus p K := by
  apply mem_modulus
  have e : ainfToRobbaField p a = (ainfToRobbaField p a - res p y) + res p y := by ring
  rw [e]; exact ultra_add h le

theorem IsApproximationInRobba.mem (h : IsApproximationInRobba K a y) (le : ‖y‖ ≤ 𝐪 ^ K) : a ∈ modulus p K := h.mem_res ((norm_res_le y).trans le)

variable {d : Type} [Fintype d] [DecidableEq d] {ρ : PadicAbsoluteGaloisGroup₃ p →* Matrix d d ℤ_[p]}

theorem IsApproximationInRobba.star {Ψ : Matrix d d (Ainf p)} {Z : Matrix d d (ExtendedRobbaInterval p)} (h : ∀ e e', IsApproximationInRobba K (Ψ e e') (Z e e')) (g : PadicAbsoluteGaloisGroup₃ p)
    (e e' : d) : IsApproximationInRobba K (twistedActionAinf ρ g Ψ e e') (DeRhamLocal.star ρ g Z e e') := by
  rw [twistedActionAinf, DeRhamLocal.star, Matrix.mul_apply, Matrix.mul_apply]
  refine IsApproximationInRobba.sum _ fun f _ => ((h e f).gal g).mul ?_
  have := IsApproximationInRobba.refl K (zW p (ρ g⁻¹ f e'))
  rwa [jI_zW_eq_algebraMap] at this

theorem star_smul_apply (g : PadicAbsoluteGaloisGroup₃ p) (c : ExtendedRobbaInterval p) (Z : Matrix d d (ExtendedRobbaInterval p)) (e e' : d) :
    DeRhamLocal.star ρ g (c • Z) e e' = (g • c) * DeRhamLocal.star ρ g Z e e' := by
  simp only [DeRhamLocal.star, Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, smul_mul', mul_sum,
    mul_assoc]
end

section
variable {M : ℕ} {C C' : ℝ} {z z' : ℕ → ExtendedRobbaInterval p}

theorem chain_mono (h : IsChain M C z) (le : C ≤ C') : IsChain M C' z :=
  ⟨h.glue, fun m hm => (h.le m hm).trans le⟩

theorem chain_mul (h : IsChain M C z) (h' : IsChain M C' z') : IsChain M (C * C') fun m => z m * z' m :=
  ⟨fun m hm => by rw [map_mul, map_mul, h.glue m hm, h'.glue m hm], fun m hm => mul_le (h.le m hm) (h'.le m hm)⟩

theorem chain_one : IsChain M 1 fun _ => (1 : ExtendedRobbaInterval p) :=
  ⟨fun m _ => by rw [map_one, map_one], fun m _ => norm_one.le⟩

theorem chain_zero (h : 0 ≤ C) : IsChain M C fun _ => (0 : ExtendedRobbaInterval p) :=
  ⟨fun m _ => by rw [map_zero, map_zero], fun m _ => norm_zero.trans_le h⟩

theorem chain_pow (h : IsChain M C z) (n : ℕ) : IsChain M (C ^ n) fun m => z m ^ n := by
  induction n with
  | zero => simpa using chain_one
  | succ n ih => simpa only [pow_succ] using chain_mul ih h

theorem chain_p (n : ℕ) : IsChain M (𝐪 ^ n) fun _ => (p : ExtendedRobbaInterval p) ^ n :=
  ⟨fun m _ => by rw [map_pow, map_pow, map_natCast, map_natCast], fun m _ => (norm_p_pow_I n).le⟩

theorem exists_chain_t : ∃ c : ℕ, ∀ M i : ℕ, 1 ≤ i → ∃ z : ℕ → ExtendedRobbaInterval p, z i = tI p ∧ IsChain M ((p : ℝ) ^ (c * i)) z := by
  obtain ⟨c, hc, -⟩ := exists_period_bound (p := p)
  have ht : ‖tI p‖ ≤ (p : ℝ) ^ c := hc _ tiltNorm_epsFlat_sub_one_le
  have ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  refine ⟨c + 1, fun M i hi => ⟨fun m => ((p : ℚ_[p]) ^ m * ((p : ℚ_[p]) ^ i)⁻¹) • tI p, ?_, fun m _ => ?_,
    fun m _ => ?_⟩⟩
  · simp only [mul_inv_cancel₀ (pow_ne_zero i ne), one_smul]
  · have : frob p (tI p) = (p : ℚ_[p]) • res p (tI p) := by
      rw [Algebra.smul_def, map_natCast]; exact frob_logTeichmuller tiltNorm_epsFlat_sub_one_le
    rw [map_smul, map_smul, this, smul_smul]
    congr 1; ring
  · refine (norm_smul_le _ _).trans ?_
    rw [norm_mul, norm_inv, norm_pow, norm_pow, Padic.norm_p, ← inv_pow, inv_inv]
    calc 𝐪 ^ m * (p : ℝ) ^ i * ‖tI p‖ ≤ 1 * (p : ℝ) ^ i * (p : ℝ) ^ (c * i) := by
          gcongr
          · exact q_pow_le_one m
          · exact ht.trans (p_pow_le (Nat.le_mul_of_pos_right c hi))
      _ = _ := by rw [one_mul, ← pow_add]; congr 1; ring
end

theorem trunc {K i N N' : ℕ} (hK : K + 1 ≤ 2 ^ (i / 2)) {z : ℕ → ExtendedRobbaInterval p} (h : IsChain (3 * i) ((p : ℝ) ^ N) z)
    (le : N ≤ N') : ∃ x, IsSmall x ∧
      IsApproximationInRobba K x ((p : ExtendedRobbaInterval p) ^ N' * ainfToRobbaInterval p (teichmuller p (rt (3 * i / 2) (epsF p) - 1)) * z i) := by
  have two : 2 ≤ p := (Fact.out : p.Prime).two_le
  have h₁ : IsChain (i + 2 * i) 1 fun m => (p : ExtendedRobbaInterval p) ^ N' * z m := by
    rw [show i + 2 * i = 3 * i by ring]
    refine chain_mono (chain_mul (chain_p N') h) ?_
    simpa using q_mul_p_le (p := p) (K := 0) (m := N') (n := N) (by simpa using le)
  have hK' : K + 1 ≤ p ^ (i / 2) := hK.trans (Nat.pow_le_pow_left two _)
  have pp : (0 : ℝ) < (p : ℝ) ^ (3 * i / 2) := pow_pos p_pos _
  have hs : nrm (rt (3 * i / 2) (epsF p) - 1) ≤ 𝐪 ^ ((p : ℝ) ^ (3 * i / 2))⁻¹ := by
    rw [tiltNorm_root_eps_sub_one]
    refine Real.rpow_le_rpow_of_exponent_ge q_pos q_le_one ?_
    have : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.2 one_lt_p
    rw [le_div_iff₀ (mul_pos this pp), mul_comm, mul_assoc, mul_inv_cancel₀ pp.ne']
    linarith
  have hb : (K : ℝ) ≤ ((p : ℝ) ^ (2 * i) - 1) * ((p : ℝ) ^ (3 * i / 2))⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ pp]
    have a₁ : (K : ℝ) + 1 ≤ (p : ℝ) ^ (i / 2) := by exact_mod_cast hK'
    have a₂ : (p : ℝ) ^ (i / 2) * (p : ℝ) ^ (3 * i / 2) ≤ (p : ℝ) ^ (2 * i) := by
      rw [← pow_add]; exact p_pow_le (by omega)
    have a₃ : (1 : ℝ) ≤ (p : ℝ) ^ (3 * i / 2) := one_le_pow₀ one_lt_p.le
    nlinarith
  obtain ⟨x, hx, near⟩ := h₁.exists_small (inv_pos.2 pp) hs
    (hK'.trans (Nat.pow_le_pow_right (by omega) (by omega))) hb
  refine ⟨x, hx, ?_⟩
  rw [IsApproximationInRobba, norm_sub_rev, mul_right_comm, mul_comm, map_mul, res_toInterval]
  exact near

theorem smul_p_pow (g : PadicAbsoluteGaloisGroup₃ p) (n : ℕ) : g • (p : ExtendedRobbaInterval p) ^ n = (p : ExtendedRobbaInterval p) ^ n := by
  rw [smul_eq_robbaIntervalMap, map_pow, map_natCast]

theorem inv_aux {K B : ℕ} {S S' Z Z' : ExtendedRobbaInterval p} (hS : ‖S‖ ≤ 1) (near : ‖res p (S' - S)‖ ≤ 𝐪 ^ K)
    (hZ : ‖Z'‖ ≤ (p : ℝ) ^ B) (hZ' : ‖Z' - Z‖ ≤ 𝐪 ^ (3 * K) * (p : ℝ) ^ B) :
    ‖res p ((p : ExtendedRobbaInterval p) ^ B * S' * Z' - (p : ExtendedRobbaInterval p) ^ B * S * Z)‖ ≤ 𝐪 ^ K := by
  have e : (p : ExtendedRobbaInterval p) ^ B * S' * Z' - (p : ExtendedRobbaInterval p) ^ B * S * Z =
      (S' - S) * ((p : ExtendedRobbaInterval p) ^ B * Z') + S * ((p : ExtendedRobbaInterval p) ^ B * (Z' - Z)) := by ring
  rw [e, map_add, map_mul]
  refine ultra_add ((mul_le near ((norm_res_le _).trans ?_)).trans_eq (mul_one _))
    ((norm_res_le _).trans ((mul_le hS ?_).trans_eq (one_mul _)))
  · exact (mul_le (norm_p_pow_I B).le hZ).trans ((q_mul_p_le (K := 0) (by omega)).trans_eq (pow_zero _))
  · refine (mul_le (norm_p_pow_I B).le hZ').trans ?_
    rw [← mul_assoc, ← pow_add]
    exact q_mul_p_le (by omega)

theorem small_aux {K m n l : ℕ} {S S' Z : ExtendedRobbaInterval p} (hS : ‖S‖ ≤ 1) (hS' : ‖S'‖ ≤ 1) (hZ : ‖Z‖ ≤ 𝐪 ^ n * (p : ℝ) ^ l)
    (le : K + l ≤ m + n) : ‖(p : ExtendedRobbaInterval p) ^ m * S * S' * Z‖ ≤ 𝐪 ^ K := by
  refine (mul_le (mul_le (mul_le (norm_p_pow_I m).le hS) hS') hZ).trans ?_
  rw [mul_one, mul_one, ← mul_assoc, ← pow_add]
  exact q_mul_p_le le

theorem norm_teich_sub {x y : Flat p} {K : ℕ} (h : PreTilt.coeff (2 * K) x = PreTilt.coeff (2 * K) y) :
    ‖ainfToRobbaField p (teichmuller p x - teichmuller p y)‖ ≤ 𝐪 ^ K := by
  have r0 : 0 < rad p := q_pos.trans inv_lt_rad
  rw [norm_toRobba_le_iff]
  intro n
  rcases le_or_gt K n with hn | hn
  · exact (mul_le_mul (q_pow_le hn) (Real.rpow_le_one (nrm_nonneg _) (nrm_le_one _) r0.le)
      (Real.rpow_nonneg (nrm_nonneg _) _) (pow_pos q_pos _).le).trans_eq (mul_one _)
  · have e : WittVector.map (PreTilt.coeff (O := PadicAlgClIntegers₃ p) (p := p) (2 * K))
        (teichmuller p x - teichmuller p y) = 0 := by
      rw [map_sub, map_teichmuller, map_teichmuller, h, sub_self]
    have e₁ : PreTilt.coeff (2 * K - n) (rt n ((teichmuller p x - teichmuller p y).coeff n)) = 0 := by
      rw [coeff_root₂, Nat.sub_add_cancel (by omega), ← map_coeff, e, zero_coeff]
    have e₂ := nrm_le_iff_coeff.2 e₁
    have e₃ : (𝐪 ^ p ^ (2 * K - n)) ^ rad p ≤ 𝐪 ^ K := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul q_pos.le, ← Real.rpow_natCast 𝐪 K]
      refine Real.rpow_le_rpow_of_exponent_ge q_pos q_le_one ?_
      have b₁ : (K : ℝ) ≤ (p : ℝ) ^ K := by
        exact_mod_cast (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
      have b₂ : (p : ℝ) ^ (K + 1) ≤ (p : ℝ) ^ (2 * K - n) := p_pow_le (by omega)
      calc (K : ℝ) ≤ (p : ℝ) ^ (K + 1) * 𝐪 := by
            rwa [pow_succ, mul_assoc, mul_inv_cancel₀ p_pos.ne', mul_one]
        _ ≤ _ := by
            rw [Nat.cast_pow]
            exact mul_le_mul b₂ inv_lt_rad.le q_pos.le (pow_pos p_pos _).le
    exact (mul_le_mul (q_pow_le_one n) ((Real.rpow_le_rpow (nrm_nonneg _) e₂ r0.le).trans e₃)
      (Real.rpow_nonneg (nrm_nonneg _) _) zero_le_one).trans_eq (one_mul _)

theorem norm_gal_sigma {g : PadicAbsoluteGaloisGroup₃ p} {K m : ℕ} (hm : m ≤ K) (hg : ‖cyclotomicCharSubOne g‖ ≤ 𝐪 ^ (3 * K)) :
    ‖res p (g • ainfToRobbaInterval p (teichmuller p (rt m (epsF p) - 1)) - ainfToRobbaInterval p (teichmuller p (rt m (epsF p) - 1)))‖ ≤ 𝐪 ^ K := by
  rw [smul_toInterval, ← map_sub, res_toInterval, galoisAinf, map_teichmuller]
  apply norm_teich_sub
  have e := (smul_eps_eq_iff g (2 * K + m)).2 (hg.trans (q_pow_le (by omega)))
  have e₁ := coeff_tiltMap (modMap p (MulSemiringAction.toRingHom (PadicAbsoluteGaloisGroup₃ p) (PadicAlgClIntegers₃ p) g)) (2 * K) (rt m (epsF p) - 1)
  refine e₁.trans ?_
  rw [map_sub, map_sub, map_one, map_one, coeff_root₂, epsF, coeff_flat]
  congr 1
  exact congrArg (Ideal.Quotient.mk _) e

theorem norm_gal_t_pow (g : PadicAbsoluteGaloisGroup₃ p) (hg : ‖cyclotomicCharSubOne g‖ ≤ 1) (a : ℕ) :
    ‖g • tI p ^ a - tI p ^ a‖ ≤ ‖cyclotomicCharSubOne g‖ * ‖tI p ^ a‖ := by
  have e : g • tI p ^ a - tI p ^ a = ((1 + cyclotomicCharSubOne g) ^ a - 1) • tI p ^ a := by
    rw [smul_pow', smul_period, smul_pow, sub_smul, one_smul]
  rw [e]
  refine (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  clear e
  have one : ‖1 + cyclotomicCharSubOne g‖ ≤ 1 := ultra_add norm_one.le hg
  induction a with
  | zero => simp
  | succ a ih =>
    rw [show (1 + cyclotomicCharSubOne g) ^ (a + 1) - 1 = ((1 + cyclotomicCharSubOne g) ^ a - 1) * (1 + cyclotomicCharSubOne g) + cyclotomicCharSubOne g by ring]
    exact ultra_add ((mul_le ih one).trans_eq (mul_one _)) le_rfl

theorem prod_sub_mem (K P i : ℕ) :
    (∏ j ∈ range (i + 1), ((p : Ainf p) - teichmuller p (pF p ^ p ^ j)) ^ P) - (p : Ainf p) ^ (P * (i + 1)) ∈
      modulus p K := by
  rw [← Ideal.Quotient.eq, map_prod, map_pow, pow_mul, ← card_range (i + 1), ← prod_const, card_range]
  refine prod_congr rfl fun j _ => ?_
  have : Ideal.Quotient.mk (modulus p K) (teichmuller p (pF p)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (by simp))
  rw [map_pow, map_sub, map_pow, map_pow, this, zero_pow (pow_pos (Fact.out : p.Prime).pos j).ne', sub_zero]

theorem exists_large {ε : ℝ} (pos : 0 < ε) : ∃ K₀ : ℕ, ∀ K, K₀ ≤ K → K + 1 ≤ 2 ^ (⌊ε * K⌋₊ / 2) := by
  obtain ⟨D, hD⟩ := exists_nat_gt ε⁻¹
  have one : 1 ≤ ε * D := by
    have := mul_le_mul_of_nonneg_left hD.le pos.le
    rwa [mul_inv_cancel₀ pos.ne'] at this
  refine ⟨2 * D * (4 * D + 2), fun K hK => ?_⟩
  have D0 : (0 : ℝ) < D := (inv_pos.2 pos).trans hD
  have a₁ : K < D * (⌊ε * K⌋₊ + 1) := by
    have h₁ := Nat.lt_floor_add_one (ε * K)
    have h₂ : (K : ℝ) < D * (⌊ε * K⌋₊ + 1) := by
      have : (0 : ℝ) ≤ K := Nat.cast_nonneg K
      nlinarith
    exact_mod_cast h₂
  generalize ⌊ε * K⌋₊ = i at a₁
  have a₂ : K < 2 * D * (i / 2 + 1) := by
    refine a₁.trans_le ?_
    rw [mul_comm 2 D, mul_assoc]
    exact Nat.mul_le_mul_left D (by omega)
  generalize i / 2 = j at a₂
  have a₃ : 4 * D + 2 < j + 1 := lt_of_mul_lt_mul_left (hK.trans_lt a₂) (Nat.zero_le _)
  obtain ⟨l, rfl⟩ : ∃ l, j = 2 * D + (l + 1) := ⟨j - 2 * D - 1, by omega⟩
  have b₁ : 2 * D < 2 ^ (2 * D) := Nat.lt_two_pow_self
  have b₂ : l < 2 ^ l := Nat.lt_two_pow_self
  rw [pow_add, pow_succ]
  exact (Nat.succ_le_of_lt a₂).trans (Nat.mul_le_mul b₁.le (by omega))

end DeRhamLocal.LocalMainAux
