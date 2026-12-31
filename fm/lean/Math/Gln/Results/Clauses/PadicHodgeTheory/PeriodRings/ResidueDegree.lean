import Gln.Results.Clauses.PadicHodgeTheory.PeriodRings.OperatorLaws

set_option autoImplicit false

noncomputable section

open PadicHodge Polynomial

namespace MainClauses.ArithmeticGeometry.Ring.Degree

variable {p : ℕ} [Fact p.Prime]

theorem closed_under_pow {z : Fl p} (h : IsFrobeniusPeriodic z) (n : ℕ) : IsFrobeniusPeriodic (z ^ n) := h.imp fun m k => ⟨k.1, by rw [← pow_mul, mul_comm, pow_mul, k.2]⟩

theorem near_iff (g : Γ p) (a b : ℕ) {y : Fl p} {x : Qp p} (h : (y.untilt : ℂ_[p]) = x) :
    nF (σF g y ^ p ^ b - y ^ p ^ a) < 1 ↔ ‖g x ^ p ^ b - x ^ p ^ a‖ < 1 := by
  have : ((σF g y).untilt : ℂ_[p]) = (g x : Qp p) := by rw [untilt_σF, ← σC_coe, ← h]; rfl
  rw [tiltNorm_sub_lt_one_iff_untilt, map_pow, map_pow, SubmonoidClass.coe_pow, SubmonoidClass.coe_pow, this, h, ← PadicComplex.norm_extends p (g x ^ p ^ b - x ^ p ^ a)]
  exact Iff.of_eq (congrArg (‖·‖ < 1) (by
    change _ = algebraMap (Qp p) ℂ_[p] (g x ^ p ^ b - x ^ p ^ a)
    rw [map_sub, map_pow, map_pow]; rfl))

theorem hasDegree_iff {g : Γ p} {a b : ℕ} : HasDegree g a b ↔ ∀ z, IsFrobeniusPeriodic z → σF g z ^ p ^ b = z ^ p ^ a := by
  have hp := (Fact.out : p.Prime)
  refine ⟨fun h z hz => (closed_under_pow (hz.σ g) _).eq (closed_under_pow hz _) ?_, fun h x hx => ?_⟩
  · obtain ⟨n, pos, e⟩ := hz
    obtain ⟨x, hx⟩ := exists_padicAlgClosure_coe_eq_of_isIntegral (a := (z.untilt : ℂ_[p])) ⟨X ^ p ^ n - X, (monic_X_pow _).sub_of_left (by
      rw [degree_X, degree_X_pow]; exact_mod_cast Nat.one_lt_pow pos.ne' hp.one_lt), by
        rw [eval₂_sub, eval₂_X_pow, eval₂_X, ← SubmonoidClass.coe_pow, ← map_pow, e, sub_self]⟩
    exact (near_iff g a b hx.symm).2 (h x (by rw [← PadicComplex.norm_extends p x, hx]; exact nOC _))
  · obtain ⟨y, hy⟩ := untilt_surj (p := p) ⟨x, (mem_padicComplexInt_iff_norm_le_one₃ _).2 (by rwa [PadicComplex.norm_extends])⟩
    obtain ⟨r, hr, near⟩ := exists_residue_rep_tiltNorm_sub_lt_one y
    refine (near_iff g a b (y := y) (congrArg Subtype.val hy)).1 ?_
    have : σF g y ^ p ^ b - y ^ p ^ a = σF g (y - r) ^ p ^ b - (y - r) ^ p ^ a := by
      rw [map_sub, sub_pow_char_pow, sub_pow_char_pow, h r hr]; ring
    rw [this]
    refine (tiltNorm_sub_le_max₂ _ _).trans_lt (max_lt ?_ ?_) <;> rw [tiltNorm_pow₃]
    · rw [tiltNorm_galois₃]; exact pow_lt_one₀ (tiltNorm_nonneg₄ _) near (pow_pos hp.pos _).ne'
    · exact pow_lt_one₀ (tiltNorm_nonneg₄ _) near (pow_pos hp.pos _).ne'

theorem mul {g h : Γ p} {a b c d : ℕ} (hg : HasDegree g a b) (hh : HasDegree h c d) : HasDegree (g * h) (a + c) (b + d) :=
  hasDegree_iff.2 fun z hz => by
    rw [σF_mul, pow_add, pow_mul, hasDegree_iff.1 hg _ (hz.σ h), ← pow_mul, mul_comm, pow_mul, hasDegree_iff.1 hh z hz, ← pow_mul, pow_add, mul_comm]

theorem inv {g : Γ p} {a b : ℕ} (hg : HasDegree g a b) : HasDegree g⁻¹ b a := hasDegree_iff.2 fun z hz => by
  rw [← hasDegree_iff.1 hg _ (hz.σ g⁻¹), ← σF_mul, mul_inv_cancel, σF_one]

theorem one : HasDegree (1 : Γ p) 0 0 := hasDegree_iff.2 fun z _ => by rw [σF_one]

theorem pow {g : Γ p} {a b : ℕ} (hg : HasDegree g a b) (k : ℕ) : HasDegree (g ^ k) (k * a) (k * b) := by
  induction k with
  | zero => simpa using one
  | succ k ih => rw [pow_succ, Nat.succ_mul, Nat.succ_mul]; exact mul ih hg

theorem add_iff {g : Γ p} {a b : ℕ} (c : ℕ) : HasDegree g (a + c) (b + c) ↔ HasDegree g a b := by
  simp only [hasDegree_iff, pow_add, pow_mul]
  exact forall₂_congr fun z _ => ⟨fun h => by simpa only [tiltRoot_apply_pow] using congrArg (rt c) h, fun h => by rw [h]⟩

theorem closure_eq : Subgroup.closure {g : Γ p | HasDegree g 0 0} = Z.InertiaSubgroup₂ p := (Z.InertiaSubgroup₂ p).closure_eq

theorem mem_unramifiedPart {K : PadicCoeffField p} {a : Qp p} : a ∈ unramifiedPart K ↔ a ∈ K ∧ ∀ g : Γ p, HasDegree g 0 0 → g a = a := by
  rw [unramifiedPart, closure_eq, IntermediateField.mem_inf, IntermediateField.mem_fixedField_iff]
  rfl

variable (K : PadicCoeffField p) [FiniteDimensional ℚ_[p] K]

theorem finite : FiniteDimensional ℚ_[p] (unramifiedPart K) :=
  .of_injective (IntermediateField.inclusion (inf_le_left : unramifiedPart K ≤ K)).toLinearMap (IntermediateField.inclusion_injective inf_le_left)

theorem fixing_eq : (unramifiedPart K).fixingSubgroup = K.fixingSubgroup ⊔ Z.InertiaSubgroup₂ p := by
  have : unramifiedPart K = IntermediateField.fixedField (K.fixingSubgroup ⊔ Z.InertiaSubgroup₂ p) := eq_of_forall_le_iff fun E => by
    rw [unramifiedPart, closure_eq, le_inf_iff, IntermediateField.le_iff_le, IntermediateField.le_iff_le, sup_le_iff,
      ← IntermediateField.le_iff_le K.fixingSubgroup, InfiniteGalois.fixedField_fixingSubgroup]
  rw [this]
  exact InfiniteGalois.fixingSubgroup_fixedField
    ⟨_, Subgroup.isClosed_of_isOpen _ (Subgroup.isOpen_mono le_sup_left K.fixingSubgroup_isOpen)⟩

theorem exists_conj (g : Γ p) {z : Fl p} (hz : IsFrobeniusPeriodic z) : ∃ k, σF g z = z ^ p ^ k := by
  obtain ⟨n, pos, e⟩ := hz
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  let P : (Fl p)[X] := ∏ i ∈ Finset.range (n + 1), (X - C (z ^ p ^ i))
  have frob : P.map (frobenius (Fl p) p) = P := by
    simp only [P, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, frobenius_def, ← pow_mul, ← pow_succ]
    rw [Finset.prod_range_succ, Finset.prod_range_succ', e, pow_zero, pow_one]
  have fixed : P.map (σF g) = P := Polynomial.ext fun i => by
    obtain ⟨c, hc⟩ := fix_dom (p := p) (x := P.coeff i) ((coeff_map _ _).symm.trans (congrArg (coeff · i) frob))
    rw [coeff_map, ← hc]
    exact RingHom.congr_fun (Subsingleton.elim ((σF g).comp (ZMod.castHom (dvd_refl p) _)) _) c
  have root : P.eval z = 0 := by
    rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_range.2 n.succ_pos) (by simp)
  have : P.eval (σF g z) = 0 := by rw [← fixed, eval_map, eval₂_hom, root, map_zero]
  rw [eval_prod, Finset.prod_eq_zero_iff] at this
  obtain ⟨k, -, h⟩ := this
  exact ⟨k, sub_eq_zero.1 (by simpa using h)⟩

theorem exists_pow {F : Γ p} (hF : HasDegree F 1 0) (g : Γ p) : ∃ k : ℕ, (F ^ k)⁻¹ * g ∈ (unramifiedPart K).fixingSubgroup := by
  have := finite K
  obtain ⟨Q, ζ, -, fb, -, h⟩ := Z.ex_zeta (unramifiedPart K).fixingSubgroup_isOpen (fixing_eq K ▸ le_sup_right)
  obtain ⟨k, hk⟩ := exists_conj g fb
  refine ⟨k, h _ ?_⟩
  have := hasDegree_iff.1 (pow hF k) ζ fb
  rw [mul_zero, pow_zero, pow_one, mul_one] at this
  rw [σF_mul, hk, ← this, ← σF_mul, inv_mul_cancel, σF_one]

theorem normal : (unramifiedPart K).fixingSubgroup.Normal := ⟨fun z hz g => by
  have : g * z * g⁻¹ * z⁻¹ ∈ Z.InertiaSubgroup₂ p := hasDegree_iff.2 fun y hy => by
    obtain ⟨a, ha⟩ := exists_conj g hy
    obtain ⟨b, hb⟩ := exists_conj z hy
    obtain ⟨c, hc⟩ := exists_conj (g⁻¹ * z⁻¹) hy
    have e : σF z (σF g (σF (g⁻¹ * z⁻¹) y)) = y := by rw [← σF_mul, ← σF_mul]; simp [σF_one]
    rw [mul_assoc (g * z), σF_mul, σF_mul]
    congr 1
    rw [hc] at e ⊢
    simp only [map_pow, ha, hb] at e ⊢
    rw [← pow_mul y (p ^ a), mul_comm (p ^ a), pow_mul y, e]
  simpa using mul_mem ((fixing_eq K).ge (Subgroup.mem_sup_right this)) hz⟩

theorem pow_mem_iff {F : Γ p} (hF : HasDegree F 1 0) (k : ℤ) :
    F ^ k ∈ (unramifiedPart K).fixingSubgroup ↔ (Module.finrank ℚ_[p] (unramifiedPart K) : ℤ) ∣ k := by
  have := normal K
  have top : Subgroup.zpowers (QuotientGroup.mk F : Γ p ⧸ (unramifiedPart K).fixingSubgroup) = ⊤ := eq_top_iff.2 fun q _ => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨k, hk⟩ := exists_pow K hF g
    exact ⟨k, by simpa using QuotientGroup.eq.2 hk⟩
  rw [IntermediateField.finrank_eq_fixingSubgroup_index, Subgroup.index, ← orderOf_eq_card_of_zpowers_eq_top top, orderOf_dvd_iff_zpow_eq_one,
    ← QuotientGroup.mk_zpow, QuotientGroup.eq_one_iff]

theorem degree {F : Γ p} (hF : HasDegree F 1 0) : (∃ g ∈ K.fixingSubgroup, HasDegree g 0 (Module.finrank ℚ_[p] (unramifiedPart K))) ∧
    ∀ g ∈ K.fixingSubgroup, ∀ a b, HasDegree g a b → (Module.finrank ℚ_[p] (unramifiedPart K) : ℤ) ∣ a - b := by
  refine ⟨?_, fun g hg a b h => (pow_mem_iff K hF _).1 ?_⟩
  · have := (pow_mem_iff K hF _).2 dvd_rfl
    rw [fixing_eq, zpow_natCast, ← SetLike.mem_coe, Subgroup.mul_normal] at this
    obtain ⟨g, hg, i, hi, e⟩ := this
    refine ⟨g⁻¹, inv_mem hg, inv ?_⟩
    have := mul (pow hF (Module.finrank ℚ_[p] (unramifiedPart K))) (inv (show HasDegree i 0 0 from hi))
    rw [← e] at this
    simpa using this
  · have one := mul (inv h) (mul (pow hF a) (inv (pow hF b)))
    have two : HasDegree (g⁻¹ * (F ^ a * (F ^ b)⁻¹)) 0 0 := (add_iff (a + b)).1 (by convert one using 1 <;> ring)
    have := mul_mem ((fixing_eq K).ge (Subgroup.mem_sup_left hg)) ((fixing_eq K).ge (Subgroup.mem_sup_right two))
    rwa [mul_inv_cancel_left, ← zpow_natCast, ← zpow_natCast, ← zpow_sub] at this

end MainClauses.ArithmeticGeometry.Ring.Degree
