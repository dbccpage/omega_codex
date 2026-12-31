import Gln.PadicHodgeTheory.PeriodRings.Tilt

open WittVector Polynomial
noncomputable section
namespace PeriodRingTheory

variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [Fact (¬ IsUnit (p : R))]
  {C : Type} [NormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [CharZero C]
  [Algebra R C] [IsC p R C]

theorem exists_root_near_tilt (n : ℕ) (P : (PreTilt R p)[X]) (hm : P.Monic)
    (hd : P.natDegree = n + 1) (t : PreTilt R p) :
    ∃ x, P.IsRoot x ∧ ‖sharp p R C (t - x)‖ ^ (n + 1) ≤ ‖sharp p R C (P.eval t)‖ := by
  have := isDomain_tilt (p := p) (R := R) C
  induction n generalizing P with
  | zero =>
    rw [hm.eq_X_add_C hd]
    exact ⟨-P.coeff 0, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨x, hx⟩ := exists_root_tilt C P hm (by omega)
    obtain ⟨Q, rfl⟩ := dvd_iff_isRoot.2 hx
    have hQ := (monic_X_sub_C x).of_mul_monic_left hm
    obtain ⟨y, hy, h⟩ := ih Q hQ (by
      rw [(monic_X_sub_C x).natDegree_mul hQ, natDegree_X_sub_C] at hd; omega)
    rw [eval_mul, eval_sub, eval_X, eval_C, map_mul, norm_mul]
    rcases le_total ‖sharp p R C (t - x)‖ ‖sharp p R C (t - y)‖ with h' | h'
    · exact ⟨x, hx, pow_succ' ‖sharp p R C (t - x)‖ _ ▸ mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ (norm_nonneg _) h' _).trans h) (norm_nonneg _)⟩
    · exact ⟨y, by simp [hy.eq_zero], by rw [pow_succ']; gcongr⟩

variable {S : Subring (PreTilt R p)} [PerfectRing S p]

variable (C S) in
def thetaS : WittVector p S →+* C := (theta p R C).comp (WittVector.map S.subtype)

theorem thetaS_teichmuller (x : S) : thetaS C S (teichmuller p x) = sharp p R C x := by
  simp [thetaS, sharp_def]

theorem norm_thetaS_sub (a : WittVector p S) :
    ‖thetaS C S a - sharp p R C (a.coeff 0)‖ ≤ ‖(p : C)‖ := norm_theta_sub_sharp _

variable (hdiv : ∀ x, ∀ y ∈ S, y ≠ 0 → y * x ∈ S → x ∈ S) {ξ : WittVector p S}
  (hξ : thetaS C S ξ = 0) (hξ0 : ‖sharp p R C (ξ.coeff 0)‖ = ‖(p : C)‖)
include hdiv

omit [PerfectRing S p] in
theorem dvd_of_norm_le_sub {x y : S} (hy : 0 < ‖sharp p R C y‖)
    (h : ‖sharp p R C x‖ ≤ ‖sharp p R C y‖) : y ∣ x := by
  obtain ⟨b, hb⟩ := dvd_of_norm_sharp_le h
  exact ⟨⟨b, hdiv b y y.2 (fun e => by simp [e, sharp_zero] at hy) (hb ▸ x.2)⟩, Subtype.ext hb⟩

include hξ hξ0

theorem exists_thetaS_eq_mul {a : WittVector p S} (h : ‖thetaS C S a‖ ≤ ‖(p : C)‖) :
    ∃ b, thetaS C S a = p * thetaS C S b := by
  obtain ⟨z, hz⟩ := dvd_of_norm_le_sub hdiv (x := a.coeff 0) (hξ0 ▸ norm_p_pos p C) (by
    simpa [hξ0] using norm_sub_le_of (c := (0 : C))
      ((norm_sub_rev _ _).trans_le (norm_thetaS_sub a)) (by simpa using h))
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.1 ((mem_span_p_iff_coeff_zero_eq_zero
    (a - ξ * teichmuller p z)).2 (by simp [← WittVector.constantCoeff_apply]; simp [hz]))
  exact ⟨b, by simpa [hξ] using congrArg (thetaS C S) hb⟩

theorem exists_eq_thetaS {c : C} (hc : ‖c‖ ≤ 1) {k : ℕ} {a : WittVector p S}
    (h : p ^ k * c = thetaS C S a) : ∃ b, c = thetaS C S b := by
  induction k generalizing a with
  | zero => exact ⟨a, by simpa using h⟩
  | succ k ih =>
    obtain ⟨b, hb⟩ := exists_thetaS_eq_mul hdiv hξ hξ0 (a := a) (by
      rw [← h, pow_succ', mul_assoc, norm_mul, norm_mul, norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg _) (mul_le_one₀
        (pow_le_one₀ (norm_nonneg _) (IsC.norm_p (R := R)).le) (norm_nonneg _) hc))
    exact ih (mul_left_cancel₀ (norm_pos_iff.1 (norm_p_pos p C)) (by rw [← hb, ← h]; ring))

theorem exists_thetaS_mul {a : WittVector p S} (h : thetaS C S a ≠ 0) :
    ∃ (j : ℕ) (b : WittVector p S), thetaS C S a * thetaS C S b = p ^ j := by
  have hp := norm_p_pos p C
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 h) (IsC.norm_p (p := p) (R := R) (C := C))
  induction m generalizing a with
  | zero => exact absurd (norm_theta_le _) (pow_zero ‖(p : C)‖ ▸ hm).not_ge
  | succ m ih =>
    rcases le_or_gt ‖thetaS C S a‖ ‖(p : C)‖ with h1 | h1
    · obtain ⟨a', ha⟩ := exists_thetaS_eq_mul hdiv hξ hξ0 h1
      rw [ha, norm_mul, pow_succ', mul_lt_mul_iff_right₀ hp] at hm
      obtain ⟨j, b, hb⟩ := ih (right_ne_zero_of_mul (ha ▸ h)) hm
      exact ⟨j + 1, b, by rw [ha, mul_assoc, hb, pow_succ']⟩
    have near {a : WittVector p S} (h : ‖(p : C)‖ < ‖thetaS C S a‖) :
        ‖sharp p R C (a.coeff 0)‖ = ‖thetaS C S a‖ := by
      simpa using IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := thetaS C S a)
        (y := sharp p R C (a.coeff 0) - thetaS C S a)
        (((norm_sub_rev _ _).trans_le (norm_thetaS_sub a)).trans_lt h).ne' |>.trans
        (max_eq_left (((norm_sub_rev _ _).trans_le (norm_thetaS_sub a)).trans h.le))
    obtain ⟨z, hz⟩ := dvd_of_norm_le_sub hdiv (x := ξ.coeff 0) (near h1 ▸ hp.trans h1)
      (near h1 ▸ hξ0 ▸ h1.le)
    have h2 : ‖thetaS C S (a * teichmuller p z)‖ = ‖(p : C)‖ := by
      rw [map_mul, norm_mul, thetaS_teichmuller, ← near h1, ← hξ0, hz, Subring.coe_mul, map_mul,
        norm_mul]
    obtain ⟨u, hu⟩ := exists_thetaS_eq_mul hdiv hξ hξ0 h2.le
    rw [hu, norm_mul, mul_eq_left₀ hp.ne'] at h2
    have h3 := (near (h2 ▸ IsC.norm_p (R := R))).trans h2
    obtain ⟨y, hy⟩ := dvd_of_norm_le_sub hdiv (x := 1) (h3 ▸ one_pos) (by simp [h3])
    obtain ⟨w, hw⟩ := (Ideal.isUnit_of_sub_one_mem_jacobson_bot (u * teichmuller p y)
      (IsAdicComplete.le_jacobson_bot _ ((mem_span_p_iff_coeff_zero_eq_zero _).2 (by
        simp [← WittVector.constantCoeff_apply]; simp [← hy])))).exists_right_inv
    refine ⟨1, teichmuller p z * (teichmuller p y * w), ?_⟩
    rw [map_mul, ← mul_assoc, ← map_mul, hu, mul_assoc, ← map_mul, ← mul_assoc, hw]
    simp

def untiltField : Subfield C where
  carrier := {c | ∃ (k : ℕ) (a : WittVector p S), p ^ k * c = thetaS C S a}
  zero_mem' := ⟨0, 0, by simp⟩
  one_mem' := ⟨0, 1, by simp⟩
  neg_mem' := fun ⟨k, a, h⟩ => ⟨k, -a, by simp [← h]⟩
  add_mem' := fun ⟨k, a, h⟩ ⟨l, b, h'⟩ => ⟨k + l, p ^ l * a + p ^ k * b, by simp [← h, ← h']; ring⟩
  mul_mem' := fun ⟨k, a, h⟩ ⟨l, b, h'⟩ => ⟨k + l, a * b, by simp [← h, ← h']; ring⟩
  inv_mem' c := fun ⟨k, a, h⟩ => by
    rcases eq_or_ne c 0 with rfl | hc
    · exact ⟨0, 0, by simp⟩
    obtain ⟨j, b, hb⟩ := exists_thetaS_mul hdiv hξ hξ0 (a := a)
      (h ▸ mul_ne_zero (pow_ne_zero _ (norm_pos_iff.1 (norm_p_pos p C))) hc)
    exact ⟨j, p ^ k * b, by simp [← hb, ← h]; field_simp⟩

local notation "F" => Subfield.topologicalClosure (untiltField hdiv hξ hξ0)

theorem thetaS_mem (a : WittVector p S) : thetaS C S a ∈ F :=
  Subfield.le_topologicalClosure _ ⟨0, a, by simp⟩

variable (hint : ∀ P : (PreTilt R p)[X], P.Monic → (∀ i, P.coeff i ∈ S) → ∀ x, P.IsRoot x → x ∈ S)
include hint

theorem exists_sharp_near (L : IntermediateField F C) [FiniteDimensional F L] {d : C} (hd : d ∈ L)
    (h1 : ‖d‖ ≤ 1) : ∃ x ∈ S, ‖d - sharp p R C x‖ ^ Module.finrank F L ≤ ‖(p : C)‖ := by
  have hp : ‖(p : C)‖ < 1 := IsC.norm_p (R := R)
  have : CompleteSpace F := (Subfield.isClosed_topologicalClosure _).completeSpace_coe
  let : NontriviallyNormedField F := .ofNormNeOne ⟨p, by simpa using (Fact.out : p.Prime).ne_zero,
    hp.ne⟩
  let : NormedAlgebra F L := ⟨fun a x => (norm_mul _ _).le⟩
  have hi := Algebra.IsIntegral.isIntegral (R := F) (⟨d, hd⟩ : L)
  set m := minpoly F (⟨d, hd⟩ : L)
  have hm (i) : ∃ x : S, ‖(m.coeff i : C) - sharp p R C x‖ ≤ ‖(p : C)‖ := by
    have h2 : ‖(m.coeff i : C)‖ ≤ 1 := (spectralValue_le_one_iff (minpoly.monic hi)).1
      ((NormedAlgebra.norm_eq_spectralNorm F (⟨d, hd⟩ : L)).symm.trans_le h1) i
    obtain ⟨c, ⟨k, a, hc⟩, h3⟩ := Metric.mem_closure_iff.1 (m.coeff i).2 _ (norm_p_pos p C)
    rw [dist_eq_norm] at h3
    obtain ⟨b, rfl⟩ := exists_eq_thetaS hdiv hξ hξ0 (by
      simpa using norm_sub_le_of (c := 0) ((norm_sub_rev _ _).trans_le (h3.trans hp).le)
        (by simpa using h2)) hc
    exact ⟨_, norm_sub_le_of h3.le (norm_thetaS_sub b)⟩
  choose x hx using hm
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (minpoly.natDegree_pos hi).ne'
  obtain ⟨t, rfl⟩ := exists_sharp (p := p) (R := R) d h1
  have := isDomain_tilt (p := p) (R := R) C
  have hlt := degree_sum_fin_lt (R := PreTilt R p) (n := n + 1) fun i => x i
  obtain ⟨y, hy, h⟩ := exists_root_near_tilt (C := C) n _ (monic_X_pow_add hlt)
    (natDegree_eq_of_degree_eq_some ((degree_add_eq_left_of_degree_lt
      (by rwa [degree_X_pow])).trans (degree_X_pow _))) t
  refine ⟨y, hint _ (monic_X_pow_add hlt) (fun i => ?_) y hy, ?_⟩
  · simp only [coeff_add, coeff_X_pow, finsetSum_coeff, coeff_C_mul]
    refine add_mem ?_ (sum_mem fun j _ => mul_mem (x j).2 ?_) <;> split_ifs <;> simp
  have h2 := norm_theta_sub_sharp (C := C) (teichmuller p t ^ (n + 1) +
    ∑ i : Fin (n + 1), teichmuller p (x i).1 * teichmuller p t ^ i.1)
  have h3 : sharp p R C t ^ (n + 1) + ∑ i : Fin (n + 1), (m.coeff i : C) * sharp p R C t ^ i.1 = 0 := by
    have := congrArg Subtype.val (minpoly.aeval F (⟨_, hd⟩ : L))
    rw [aeval_eq_sum_range, Finset.sum_range_succ, (minpoly.monic hi).coeff_natDegree, hn,
      Finset.sum_range] at this
    simpa [add_comm, Subfield.smul_def] using this
  simp only [map_add, map_sum, map_mul, map_pow, ← sharp_def, ← WittVector.constantCoeff_apply] at h2
  simp only [eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C] at h
  replace h := h.trans (sub_zero (sharp p R C _) ▸ norm_sub_le_of
    ((norm_sub_rev _ _).trans_le h2) (by
      rw [← h3, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => ?_
      rw [← sub_mul, norm_mul, norm_sub_rev, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) h1)).trans (hx i)))
  have h4 : ‖sharp p R C t - sharp p R C y‖ ≤ max ‖(p : C)‖ ‖sharp p R C (t - y)‖ := by
    refine norm_sub_le_of (b := sharp p R C (t - y) + sharp p R C y) (le_max_of_le_left ?_) (by simp)
    simpa using norm_sharp_add_sub' (C := C) (t - y) y
  refine (pow_le_pow_of_le_one (norm_nonneg _) (h4.trans (max_le hp.le (norm_sharp_le _)))
    (hn ▸ minpoly.natDegree_le _)).trans ?_
  rcases le_max_iff.1 h4 with h4 | h4 <;> refine (pow_le_pow_left₀ (norm_nonneg _) h4 _).trans ?_
  · exact pow_le_of_le_one (norm_nonneg _) hp.le n.succ_ne_zero
  · exact h

theorem mem_untilt_of_isIntegral {c : C} (hc : IsIntegral F c) (h1 : ‖c‖ ≤ 1) : c ∈ F := by
  have := IntermediateField.adjoin.finiteDimensional hc
  set L := IntermediateField.adjoin F {c}
  set n := Module.finrank F L
  have hq : rt n (ξ.coeff 0).1 ∈ S := hint (X ^ p ^ n - Polynomial.C (ξ.coeff 0).1)
    (monic_X_pow_sub_C _ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)) (fun i => by
      simp only [coeff_sub, coeff_X_pow, coeff_C]
      split_ifs <;> simp [sub_mem]) _ (by simp [tiltRoot_pow₃])
  have hS {x} (h : x ∈ S) : sharp p R C x ∈ F :=
    thetaS_teichmuller (C := C) ⟨x, h⟩ ▸ thetaS_mem hdiv hξ hξ0 _
  set s := sharp p R C (rt n (ξ.coeff 0).1)
  have hs : ‖s‖ ^ p ^ n = ‖(p : C)‖ := by rw [← norm_pow, ← map_pow, tiltRoot_pow₃, hξ0]
  have hs0 : 0 < ‖s‖ := norm_pos_iff.2 fun h => (norm_p_pos p C).ne' (by
    rw [← hs, h, norm_zero, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)])
  have hs1 : ‖s‖ < 1 := lt_of_pow_lt_pow_left₀ (p ^ n) zero_le_one
    (by rw [hs, one_pow]; exact IsC.norm_p (R := R))
  have step (m : ℕ) : ∃ y ∈ F, ‖c - y‖ ≤ ‖s‖ ^ m := by
    induction m with
    | zero => exact ⟨0, zero_mem _, by simpa using h1⟩
    | succ m ih =>
      obtain ⟨y, hy, h⟩ := ih
      obtain ⟨x, hx, h'⟩ := exists_sharp_near hdiv hξ hξ0 hint L (d := (c - y) / s ^ m)
        (div_mem (sub_mem (IntermediateField.mem_adjoin_simple_self _ c) (L.algebraMap_mem ⟨y, hy⟩))
          (pow_mem (L.algebraMap_mem ⟨s, hS hq⟩) m))
        (by rw [norm_div, norm_pow]; exact div_le_one_of_le₀ h (by positivity))
      refine ⟨y + s ^ m * sharp p R C x, add_mem hy (mul_mem (pow_mem (hS hq) m) (hS hx)), ?_⟩
      rw [← sub_sub, ← mul_div_cancel₀ (c - y) (pow_ne_zero m (norm_pos_iff.1 hs0)), ← mul_sub,
        norm_mul, norm_pow, pow_succ]
      refine mul_le_mul_of_nonneg_left (le_of_pow_le_pow_left₀ Module.finrank_pos.ne' hs0.le
        (h'.trans (hs ▸ pow_le_pow_of_le_one hs0.le hs1.le ?_))) (by positivity)
      exact (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  refine (Subfield.isClosed_topologicalClosure _).closure_subset
    (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε hs1
  obtain ⟨y, hy, h⟩ := step m
  exact ⟨y, hy, dist_eq_norm c y ▸ h.trans_lt hm⟩

end PeriodRingTheory
