import Gln.Results.Clauses.PadicHodgeTheory.PeriodRings.Steps

set_option autoImplicit false

noncomputable section

open PadicHodge PadicHodge.G Polynomial

namespace MainClauses.ArithmeticGeometry.Ring

namespace RingTranscendental

theorem of_translation {D G : Type} [CommRing D] [IsDomain D] [CharZero D] (T : Subring D) (σ : G → D →+* D) (u : D)
    (hi : ∀ g, Function.Injective (σ g)) (hT : ∀ g, ∀ x ∈ T, σ g x ∈ T) (hu : ∀ g, σ g u - u ∈ T)
    (hinv : ∀ a w, a ≠ 0 → (∀ g, a * σ g w = σ g a * w) → ∃ r ∈ T, w = r * a) (h1 : ∀ a ∈ T, a * u ∈ T → a = 0)
    (n : ℕ) : ∀ P : D[X], P ∈ liftsRing T.subtype → P.degree < n → P.eval u = 0 → P = 0 := by
  have co : ∀ P : D[X], P ∈ liftsRing T.subtype ↔ ∀ i, P.coeff i ∈ T := fun P => by
    rw [← lifts_iff_liftsRing, lifts_iff_coeff_lifts]; simp
  have hC : ∀ a ∈ T, C a ∈ liftsRing T.subtype := fun a h => ⟨C ⟨a, h⟩, by simp⟩
  induction n with
  | zero => intro P _ h _; simpa using h
  | succ n ih =>
    intro P hP hd h0
    by_contra hne
    have hn : P.natDegree = n := by
      rw [degree_eq_natDegree hne] at hd
      refine le_antisymm (Nat.lt_succ_iff.1 (by exact_mod_cast hd)) (not_lt.1 fun h => hne (ih P hP ?_ h0))
      rw [degree_eq_natDegree hne]; exact_mod_cast h
    have ha : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hne
    have haT : P.leadingCoeff ∈ T := (co P).1 hP _
    have hn0 : n ≠ 0 := by
      rintro rfl
      rw [eq_C_of_natDegree_eq_zero hn, eval_C] at h0
      exact hne (by rw [eq_C_of_natDegree_eq_zero hn, h0, C_0])
    have key : ∀ g, C P.leadingCoeff * taylor (σ g u - u) (P.map (σ g)) - C (σ g P.leadingCoeff) * P = 0 := fun g => by
      have e : (P.map (σ g)).natDegree = n := (natDegree_map_eq_of_injective (hi g) P).trans hn
      refine ih _ (sub_mem (mul_mem (hC _ haT) ?_) (mul_mem (hC _ (hT g _ haT)) hP)) ?_ ?_
      · obtain ⟨Q, hQ⟩ := (co (P.map (σ g))).2 fun i => by rw [coeff_map]; exact hT g _ ((co P).1 hP i)
        exact ⟨Q.comp (X + C ⟨_, hu g⟩), by rw [← hQ, taylor_apply]; simp [Polynomial.map_comp]⟩
      · rw [degree_lt_iff_coeff_zero]
        intro m hm
        rw [coeff_sub, coeff_C_mul, coeff_C_mul]
        rcases hm.eq_or_lt with rfl | h
        · have := coeff_taylor_natDegree (σ g u - u) (P.map (σ g))
          rw [e, leadingCoeff_map_of_injective (hi g)] at this
          rw [this, ← hn, coeff_natDegree]; ring
        · rw [coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_taylor, e]), coeff_eq_zero_of_natDegree_lt (by rwa [hn])]
          ring
      · rw [eval_sub, eval_mul, eval_mul, h0, taylor_eval, add_sub_cancel, eval_map, eval₂_hom, h0]; simp
    obtain ⟨r, hr, hw⟩ := hinv P.leadingCoeff (P.derivative.eval u) ha fun g => by
      have := congrArg (fun Q => (derivative Q).eval u) (key g)
      simp only [taylor_apply, derivative_sub, derivative_C_mul, derivative_comp, derivative_add, derivative_X, derivative_C,
        add_zero, one_mul, eval_sub, eval_mul, eval_C, eval_comp, eval_add, eval_X, add_sub_cancel, derivative_map,
        derivative_zero, eval_zero] at this
      rw [eval_map, eval₂_hom] at this
      exact sub_eq_zero.1 this
    have h2 : P.derivative - C (r * P.leadingCoeff) = 0 := by
      refine ih _ (sub_mem ((co _).2 fun i => ?_) (hC _ (mul_mem hr haT))) ?_ (by rw [eval_sub, eval_C, hw, sub_self])
      · rw [coeff_derivative]; exact mul_mem ((co P).1 hP _) (add_mem (natCast_mem _ _) (one_mem _))
      · refine (degree_sub_le _ _).trans_lt (max_lt ?_ (degree_C_le.trans_lt (by exact_mod_cast Nat.pos_of_ne_zero hn0)))
        have := degree_derivative_lt hne
        rwa [degree_eq_natDegree hne, hn] at this
    have h3 : P.natDegree ≤ 1 := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro m hm
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 + 1 := ⟨m - 2, by omega⟩
      have := congrArg (coeff · (k + 1)) h2
      simp only [coeff_sub, coeff_derivative, coeff_C_succ, sub_zero, coeff_zero] at this
      exact (mul_eq_zero.1 this).resolve_right (by exact_mod_cast Nat.succ_ne_zero (k + 1))
    have h4 : P.natDegree = 1 := by omega
    rw [eq_X_add_C_of_natDegree_le_one h3, eval_add, eval_mul, eval_C, eval_C, eval_X] at h0
    refine ha ?_
    rw [leadingCoeff, h4]
    exact h1 _ ((co P).1 hP 1) (by rw [eq_neg_of_add_eq_zero_left h0]; exact neg_mem ((co P).1 hP 0))

theorem not_fraction {D : Type} [CommRing D] (S : Subring D) (π b u : D) (hπ : IsUnit π) (hp : π ∈ S) (hb : b ∈ S)
    (sat : ∀ y, b * y ∈ S → y ∈ S) (cl : ∀ x, (∀ N, ∃ s ∈ S, b ^ N ∣ x - s) → x ∈ S)
    (sep : ∀ x, (∀ k, ∃ s ∈ S, x = π ^ k * s) → x = 0)
    (hu : ∀ c i : ℕ, ∃ (j q : ℕ) (e s d : D), c < j ∧ e ∈ S ∧ e * e = 1 ∧ s ∈ S ∧ π ^ j * u = π * s + e * b ^ q + b ^ (q + i + 1) * d)
    (a : D) (ha : a ∈ S) (c : ℕ) (h : π ^ c * (a * u) ∈ S) : a = 0 := by
  obtain ⟨ϖ, hϖ⟩ := hπ.exists_right_inv
  have satn : ∀ n y, b ^ n * y ∈ S → y ∈ S := fun n => by
    induction n with
    | zero => simp
    | succ n ih => exact fun y h => ih y (sat _ (by rwa [← mul_assoc, ← pow_succ']))
  have step : ∀ a ∈ S, ∀ c : ℕ, π ^ c * (a * u) ∈ S → ϖ * a ∈ S := fun a ha c h => by
    have : ∀ i, ∃ x ∈ S, ∃ y ∈ S, a = π * x + b ^ i * y := fun i => by
      induction i with
      | zero => exact ⟨0, zero_mem _, a, ha, by simp⟩
      | succ i ih =>
        obtain ⟨x, hx, y, hy, rfl⟩ := ih
        obtain ⟨j, q, e, s, d, hj, he, ee, hs, E⟩ := hu c i
        obtain ⟨k, rfl⟩ : ∃ k, j = c + k + 1 := ⟨j - c - 1, by omega⟩
        set a := π * x + b ^ i * y with hA
        have m : ϖ * (e * y + b * (d * a)) ∈ S := satn (q + i) _ (by
          have : b ^ (q + i) * (ϖ * (e * y + b * (d * a))) = π ^ k * (π ^ c * (a * u)) - a * s - x * (e * b ^ q) := by
            linear_combination (-ϖ * a) * E + (-ϖ * e * b ^ q) * hA +
              (π ^ k * (π ^ c * (a * u)) - a * s - x * (e * b ^ q)) * hϖ
          rw [this]
          exact sub_mem (sub_mem (mul_mem (pow_mem hp _) h) (mul_mem ha hs)) (mul_mem hx (mul_mem he (pow_mem hb _))))
        have e2 : b * -(e * (d * a)) = y - π * (e * (ϖ * (e * y + b * (d * a)))) := by
          linear_combination (e * (e * y + b * (d * a))) * hϖ + y * ee
        refine ⟨x + b ^ i * (e * (ϖ * (e * y + b * (d * a)))), add_mem hx (mul_mem (pow_mem hb _) (mul_mem he m)),
          -(e * (d * a)), sat _ (e2 ▸ sub_mem hy (mul_mem hp (mul_mem he m))), ?_⟩
        linear_combination hA - b ^ i * e2
    refine cl _ fun N => ?_
    obtain ⟨x, hx, y, -, e⟩ := this N
    exact ⟨x, hx, ϖ * y, by linear_combination ϖ * e + x * hϖ⟩
  refine sep a fun k => ⟨ϖ ^ k * a, ?_, by rw [← mul_assoc, ← mul_pow, hϖ, one_pow, one_mul]⟩
  induction k with
  | zero => simpa using ha
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    refine step _ ih (c + k) ?_
    have : π ^ (c + k) * (ϖ ^ k * a * u) = (π * ϖ) ^ k * (π ^ c * (a * u)) := by ring
    rwa [this, hϖ, one_pow, one_mul]

variable {p : ℕ} [Fact p.Prime]

theorem x0_ne : Z.x0 p ≠ 0 := fun h => xB_ne_zero (p := p) (neg_eq_zero.1 (by rw [← Z.p_x0, h, mul_zero]))

theorem xB_eq_x0_mul_neg : xiBdRPlus p = Z.x0 p * -p := by linear_combination Z.p_x0 (p := p)

theorem x0_dvd : Z.x0 p ∣ xiBdRPlus p := ⟨_, xB_eq_x0_mul_neg⟩

variable (p) in
def R : Subring (BdRPlus p) := Subring.closure (insert (Z.x0 p) (Set.range (aD p)))

theorem R_x0 : Z.x0 p ∈ R p := Subring.subset_closure (Set.mem_insert _ _)
theorem R_a (a : Ainf p) : aD p a ∈ R p := Subring.subset_closure (Set.mem_insert_of_mem _ ⟨a, rfl⟩)

theorem R_dec {s : BdRPlus p} (h : s ∈ R p) : ∃ a, ∃ y ∈ R p, s = aD p a + Z.x0 p * y := by
  induction h using Subring.closure_induction with
  | mem x h =>
    rcases h with rfl | ⟨a, rfl⟩
    · exact ⟨0, 1, one_mem _, by simp⟩
    · exact ⟨a, 0, zero_mem _, by simp⟩
  | zero => exact ⟨0, 0, zero_mem _, by simp⟩
  | one => exact ⟨1, 0, zero_mem _, by simp⟩
  | add _ _ _ _ h h' =>
    obtain ⟨a, y, hy, rfl⟩ := h
    obtain ⟨b, z, hz, rfl⟩ := h'
    exact ⟨a + b, y + z, add_mem hy hz, by rw [map_add]; ring⟩
  | neg _ _ h =>
    obtain ⟨a, y, hy, rfl⟩ := h
    exact ⟨-a, -y, neg_mem hy, by rw [map_neg]; ring⟩
  | mul _ _ _ _ h h' =>
    obtain ⟨a, y, hy, rfl⟩ := h
    obtain ⟨b, z, hz, rfl⟩ := h'
    exact ⟨a * b, aD p a * z + y * aD p b + Z.x0 p * (y * z),
      add_mem (add_mem (mul_mem (R_a a) hz) (mul_mem hy (R_a b))) (mul_mem R_x0 (mul_mem hy hz)), by rw [map_mul]; ring⟩

theorem R_σ (g : Γ p) {s : BdRPlus p} (h : s ∈ R p) : σDp g s ∈ R p := by
  refine (Subring.closure_le (t := (R p).comap (σDp g))).2 ?_ h
  rintro x (rfl | ⟨a, rfl⟩)
  · change σDp g _ ∈ R p
    rw [Z.x0_σ]; exact add_mem (add_mem (R_a _) R_x0) (mul_mem (R_a _) R_x0)
  · change σDp g _ ∈ R p
    rw [galois_ainfToBdRPlus]; exact R_a _

variable (p) in
def S : Subring (BdRPlus p) where
  carrier := {x | ∀ N, ∃ s ∈ R p, Z.x0 p ^ N ∣ x - s}
  zero_mem' := fun _ => ⟨0, zero_mem _, by simp⟩
  one_mem' := fun _ => ⟨1, one_mem _, by simp⟩
  add_mem' := fun {x y} h h' N => by
    obtain ⟨s, hs, d, e⟩ := h N
    obtain ⟨t, ht, d', e'⟩ := h' N
    exact ⟨s + t, add_mem hs ht, d + d', by linear_combination e + e'⟩
  neg_mem' := fun {x} h N => by
    obtain ⟨s, hs, d, e⟩ := h N
    exact ⟨-s, neg_mem hs, -d, by linear_combination -e⟩
  mul_mem' := fun {x y} h h' N => by
    obtain ⟨s, hs, d, e⟩ := h N
    obtain ⟨t, ht, d', e'⟩ := h' N
    exact ⟨s * t, mul_mem hs ht, d * y + s * d', by linear_combination y * e + s * e'⟩

theorem S_of_R {s : BdRPlus p} (h : s ∈ R p) : s ∈ S p := fun _ => ⟨s, h, by simp⟩

theorem S_closed (x : BdRPlus p) (h : ∀ N, ∃ s ∈ S p, Z.x0 p ^ N ∣ x - s) : x ∈ S p := fun N => by
  obtain ⟨s, hs, d, e⟩ := h N
  obtain ⟨t, ht, d', e'⟩ := hs N
  exact ⟨t, ht, d + d', by linear_combination e + e'⟩

theorem S_sat (y : BdRPlus p) (h : Z.x0 p * y ∈ S p) : y ∈ S p := fun N => by
  obtain ⟨s, hs, d, e⟩ := h (N + 1)
  obtain ⟨a, z, hz, rfl⟩ := R_dec hs
  obtain ⟨c, rfl⟩ := xi_dvd_of_xi_dvd_ainfToBdRPlus (r := a) (Z.x0_dvd.trans ⟨y - z - Z.x0 p ^ N * d, by linear_combination -e⟩)
  refine ⟨z - p * aD p c, sub_mem hz (mul_mem (natCast_mem _ _) (R_a c)), d, mul_left_cancel₀ x0_ne ?_⟩
  rw [map_mul] at e
  linear_combination e + aD p c * xB_eq_x0_mul_neg (p := p)

theorem S_norm {x : BdRPlus p} (h : x ∈ S p) : ‖thD p x‖ ≤ 1 := by
  obtain ⟨s, hs, d, e⟩ := h 1
  obtain ⟨a, z, -, rfl⟩ := R_dec hs
  have : thD p (x - aD p a) = 0 := (thetaBdR_eq_zero_iff_xi_dvd _).2 (Z.x0_dvd.trans ⟨z + d, by linear_combination e⟩)
  rw [map_sub, sub_eq_zero, thetaBdR_ainfToBdRPlus] at this
  rw [this]; exact (mem_padicComplexInt_iff_norm_le_one₃ _).1 (θ p a).2

theorem S_sep (x : BdRPlus p) (h : ∀ k, ∃ s ∈ S p, x = (p : BdRPlus p) ^ k * s) : x = 0 := by
  by_contra hx
  obtain ⟨n, u, rfl⟩ := D_fac hx
  obtain ⟨ϖ, hϖ⟩ := (G.isUnit_p_bdRPlus (p := p)).exists_right_inv
  have satn : ∀ n y, Z.x0 p ^ n * y ∈ S p → y ∈ S p := fun n => by
    induction n with
    | zero => simp
    | succ n ih => exact fun y h => ih y (S_sat _ (by rwa [← mul_assoc, ← pow_succ']))
  have hv : IsUnit ((-p : BdRPlus p) ^ n * u) := (G.isUnit_p_bdRPlus.neg.pow n).mul u.isUnit
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 ((G.D_unit _).1 hv)) (norm_p_lt (p := p))
  obtain ⟨s, hs, e⟩ := h k
  have e1 : (p : BdRPlus p) ^ k * ϖ ^ k = 1 := by rw [← mul_pow, hϖ, one_pow]
  have e2 : Z.x0 p ^ n * (ϖ ^ k * ((-p : BdRPlus p) ^ n * u)) = s := by
    rw [xB_eq_x0_mul_neg, mul_pow] at e
    linear_combination ϖ ^ k * e + s * e1
  have h1 := S_norm (satn n _ (e2 ▸ hs))
  refine hk.not_ge ?_
  have : (-p : BdRPlus p) ^ n * u = p ^ k * (ϖ ^ k * ((-p : BdRPlus p) ^ n * u)) := by rw [← mul_assoc, e1, one_mul]
  rw [this, map_mul, norm_mul, map_pow, map_natCast, norm_pow]
  exact mul_le_of_le_one_right (by positivity) h1

theorem S_σ (g : Γ p) {x : BdRPlus p} (h : x ∈ S p) : σDp g x ∈ S p := fun N => by
  obtain ⟨s, hs, e⟩ := h N
  refine ⟨_, R_σ g hs, ?_⟩
  have := map_dvd (σDp g) e
  rw [map_pow, map_sub] at this
  exact (pow_dvd_pow_of_dvd (x0_dvd.trans ((σDp_xi g).trans (map_dvd _ Z.x0_dvd))) N).trans this

theorem S_of_approx (N : ℕ) : ∀ x : BdRPlus p, (∀ m : ℕ, ∃ a : Ainf p, xiBdRPlus p ^ m ∣ (p : BdRPlus p) ^ m * x - aD p a) →
    ∃ s ∈ R p, Z.x0 p ^ N ∣ p * x - s := by
  induction N with
  | zero => exact fun x _ => ⟨0, zero_mem _, by simp⟩
  | succ N ih =>
    intro x h
    obtain ⟨a, y, e⟩ := h 1
    obtain ⟨s, hs, d, e'⟩ := ih y fun m => by
      obtain ⟨b, d, e'⟩ := h (m + 1)
      obtain ⟨c, hc⟩ := xi_dvd_of_xi_dvd_ainfToBdRPlus (r := b - (p : Ainf p) ^ m * a) ⟨(p : BdRPlus p) ^ m * y - xiBdRPlus p ^ m * d, by
        rw [map_sub, map_mul, map_pow, map_natCast]; linear_combination (p : BdRPlus p) ^ m * e - e'⟩
      have := congrArg (aD p) hc
      rw [map_sub, map_mul, map_mul, map_pow, map_natCast] at this
      exact ⟨c, d, mul_left_cancel₀ xB_ne_zero (by linear_combination this + e' - (p : BdRPlus p) ^ m * e)⟩
    exact ⟨aD p a - Z.x0 p * s, sub_mem (R_a a) (mul_mem R_x0 hs), -d, by
      linear_combination e - Z.x0 p * e' + y * xB_eq_x0_mul_neg (p := p)⟩

variable (p) in
def T : Subring (BdRPlus p) where
  carrier := {x | ∃ c : ℕ, (p : BdRPlus p) ^ c * x ∈ S p}
  zero_mem' := ⟨0, by simp⟩
  one_mem' := ⟨0, by simp⟩
  add_mem' := fun {x y} ⟨c, h⟩ ⟨d, h'⟩ => ⟨c + d, by
    have : (p : BdRPlus p) ^ (c + d) * (x + y) = p ^ d * (p ^ c * x) + p ^ c * (p ^ d * y) := by ring
    rw [this]
    exact add_mem (mul_mem (pow_mem (natCast_mem _ _) _) h) (mul_mem (pow_mem (natCast_mem _ _) _) h')⟩
  neg_mem' := fun {x} ⟨c, h⟩ => ⟨c, by rw [mul_neg]; exact neg_mem h⟩
  mul_mem' := fun {x y} ⟨c, h⟩ ⟨d, h'⟩ => ⟨c + d, by rw [pow_add, mul_mul_mul_comm]; exact mul_mem h h'⟩

theorem T_of_bounded {x : BdRPlus p} (h : Bounded x) : x ∈ T p := by
  obtain ⟨c, h⟩ := h
  refine ⟨c + 1, fun N => ?_⟩
  rw [pow_succ', mul_assoc]
  exact S_of_approx N _ fun m => by rw [← mul_assoc, ← pow_add, add_comm]; exact h m

theorem iR_surjective : Function.Surjective (iR p ℤ_[p]) := fun r => by
  obtain ⟨I, e, c, h, -⟩ := coord_ex (p := p) coef_padicInt₂
  have := coord_fin h (Algebra.linearMap ℤ_[p] ℚ_[p]) Subtype.val_injective
  have := Fintype.ofFinite I
  refine ⟨∑ i, c r i * algebraMap _ _ (e i), ?_⟩
  rw [map_sum]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (coord_sum h r).symm
  rw [map_mul, ← aR_alg]; rfl

theorem bounded_max (y : Z.B0 p) : Bounded (Z.ιp y) := by
  obtain ⟨c, z, hz⟩ := exists_p_pow_mul_eq_mB y
  refine ⟨c, fun m => ?_⟩
  obtain ⟨r, d, e⟩ := (isIota_bmaxToDeRham coef_padicInt₂).2 m ((p : Z.B0 p) ^ (c + m) * y) ⟨z, by rw [pow_add, mul_right_comm, hz, mul_comm]⟩
  obtain ⟨a, rfl⟩ := iR_surjective r
  refine ⟨a, ?_⟩
  have := (Z.dvd_ι m ((p : Z.B0 p) ^ (c + m) * y - rB p _ (iR p _ a))).2 ⟨d, by rw [map_sub, e, io_rB_eq_rD]; ring⟩
  rwa [map_sub, map_mul, map_pow, map_natCast, Z.ιp_i] at this

theorem quotient_int {j n : ℕ} (h0 : n ≠ 0) (h1 : n ≠ p ^ j) (h2 : n < 2 * p ^ j) : ∃ z : ℤ_[p], n * (p * z) = p ^ j := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd h0 p hp.ne_one
  have he : e < j := by
    by_contra h
    obtain ⟨k, hk⟩ := (pow_dvd_pow p (not_lt.1 h)).mul_right m
    rw [hk] at h0 h1 h2
    have : k < 2 := by rw [mul_comm 2] at h2; exact lt_of_mul_lt_mul_left h2 (Nat.zero_le _)
    interval_cases k <;> simp at h0 h1
  obtain ⟨k, rfl⟩ : ∃ k, j = e + k + 1 := ⟨j - e - 1, by omega⟩
  obtain ⟨w, hw⟩ := (PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2
    ((Nat.Prime.coprime_iff_not_dvd hp).2 hm)) : IsUnit (m : ℤ_[p])).exists_right_inv
  exact ⟨w * p ^ k, by push_cast; linear_combination (p : ℤ_[p]) ^ (e + k + 1) * hw⟩

theorem partial_sum (j n : ℕ) (h : n < 2 * p ^ j) : ∃ s ∈ S p, (p : BdRPlus p) ^ j * Z.sL n (Z.x0 p) =
    p * s + if p ^ j ≤ n then (-1) ^ (p ^ j - 1) * Z.x0 p ^ p ^ j else 0 := by
  have hq : 0 < p ^ j := pow_pos (Fact.out : p.Prime).pos _
  induction n with
  | zero =>
    have := Z.fac_sL 0 (Z.x0 p)
    rw [TruncatedLogSeries, Finset.range_zero, Finset.sum_empty, Nat.factorial_zero, Nat.cast_one, one_mul] at this
    exact ⟨0, zero_mem _, by rw [this, ite_eq_right hq.not_ge]; simp⟩
  | succ n ih =>
    obtain ⟨s, hs, e⟩ := ih (by omega)
    have e' := Z.sL_succ n (Z.x0 p)
    by_cases hn : n + 1 = p ^ j
    · rw [ite_eq_right (by omega)] at e
      refine ⟨s, hs, ?_⟩
      have c : ((n + 1 : ℕ) : BdRPlus p) = p ^ j := by rw [hn, Nat.cast_pow]
      rw [ite_eq_left hn.ge, ← hn, Nat.add_sub_cancel]
      rw [c] at e'
      linear_combination e' + e
    · obtain ⟨z, hz⟩ := quotient_int n.succ_ne_zero hn h
      have c := congrArg ((aD p).comp (algebraMap ℤ_[p] _)) hz
      rw [map_mul, map_mul, map_pow, map_natCast, map_natCast, RingHom.comp_apply] at c
      refine ⟨s + aD p (algebraMap _ _ z) * ((-1) ^ n * Z.x0 p ^ (n + 1)), add_mem hs (S_of_R (mul_mem (R_a _)
        (mul_mem (pow_mem (neg_mem (one_mem _)) _) (pow_mem R_x0 _)))), ?_⟩
      rw [if_congr (show p ^ j ≤ n + 1 ↔ p ^ j ≤ n by omega) rfl rfl]
      linear_combination e + p * aD p (algebraMap _ _ z) * e' - (Z.sL (n + 1) (Z.x0 p) - Z.sL n (Z.x0 p)) * c

theorem log_pole (j i : ℕ) (h : i < p ^ j) : ∃ s ∈ S p, ∃ d, (p : BdRPlus p) ^ j * logPFlatDivP p =
    p * s + (-1) ^ (p ^ j - 1) * Z.x0 p ^ p ^ j + Z.x0 p ^ (p ^ j + i + 1) * d := by
  obtain ⟨s, hs, e⟩ := partial_sum (p := p) j (p ^ j + i) (by omega)
  rw [ite_eq_left (Nat.le_add_right _ _)] at e
  obtain ⟨d, e'⟩ : Z.x0 p ^ (p ^ j + i + 1) ∣ logPFlatDivP p - Z.sL (p ^ j + i) (Z.x0 p) :=
    (pow_dvd_pow_of_dvd x0_dvd _).trans ((Z.ex_ell (p := p)).choose_spec.1 (p ^ j + i))
  exact ⟨s, hs, (p : BdRPlus p) ^ j * d, by linear_combination e + (p : BdRPlus p) ^ j * e'⟩

theorem log_not_fraction (a : BdRPlus p) (ha : a ∈ T p) (h : a * logPFlatDivP p ∈ T p) : a = 0 := by
  obtain ⟨c, ha⟩ := ha
  obtain ⟨d, h⟩ := h
  refine ((G.isUnit_p_bdRPlus (p := p)).pow c).mul_right_eq_zero.1 (not_fraction (S p) p (Z.x0 p) (logPFlatDivP p) G.isUnit_p_bdRPlus (natCast_mem _ _)
    (S_of_R R_x0) S_sat S_closed S_sep (fun c i => ?_) _ ha d ?_)
  · have h1 : c + i + 1 < p ^ (c + i + 1) := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
    obtain ⟨s, hs, d, e⟩ := log_pole (p := p) (c + i + 1) i (by omega)
    exact ⟨_, _, _, s, d, by omega, pow_mem (neg_mem (one_mem _)) _,
      by rw [← mul_pow, neg_mul_neg, one_mul, one_pow], hs, e⟩
  · have : (p : BdRPlus p) ^ d * (p ^ c * a * logPFlatDivP p) = p ^ c * (p ^ d * (a * logPFlatDivP p)) := by ring
    rw [this]; exact mul_mem (pow_mem (natCast_mem _ _) _) h

theorem invariant_fraction (a w : BdRPlus p) (ha : a ≠ 0) (h : ∀ g, a * σDp g w = σDp g a * w) : ∃ r ∈ T p, w = r * a := by
  have hu : IsUnit (W.dD p a) := by
    obtain ⟨n, u, rfl⟩ := D_fac ha
    rw [map_mul, map_pow]; exact (W.isUnit_dD_xB.pow n).mul (u.isUnit.map _)
  obtain ⟨b, hb⟩ := hu.exists_right_inv
  have hx : ∀ g, σD g (W.dD p w * b) = W.dD p w * b := fun g => by
    have h1 := congrArg (W.dD p) (h g)
    have h2 := congrArg (σD g) hb
    rw [map_mul, map_mul] at h1
    rw [map_mul, map_one, W.sD_d] at h2
    rw [map_mul, W.sD_d]
    linear_combination b * σD g b * h1 + W.dD p w * b * h2 - W.dD p (σDp g w) * σD g b * hb
  obtain ⟨α, hα⟩ := W.D_inv (H := ⊤) isOpen_univ _ fun g _ => hx g
  change _ = W.dD p (fD p α) at hα
  obtain ⟨r, hr⟩ := Z.D_inv 0 (x := fD p α) fun g => W.dD_injective (by rw [pow_zero, one_mul, ← W.sD_d, ← hα, hx])
  refine ⟨fD p α, ?_, W.dD_injective (by rw [map_mul, ← hα]; linear_combination -W.dD p w * hb)⟩
  rw [hr, pow_zero, mul_one, ← Z.ιp_q]
  exact T_of_bounded (bounded_max _)

end RingTranscendental

open RingTranscendental

variable (p : ℕ) [Fact p.Prime]

theorem transcendental : St_transcendental p := by
  refine ⟨bounded_max, fun P hP h => ?_⟩
  have : CharZero (BdRPlus p) := (thD p).charZero
  refine of_translation (T p) σDp (logPFlatDivP p) (fun g => ?_) (fun g x ⟨c, hx⟩ => ⟨c, ?_⟩) (fun g => ?_) invariant_fraction
    log_not_fraction (P.natDegree + 1) P ?_ (degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self _)) h
  · exact Function.LeftInverse.injective (g := σDp g⁻¹) fun x => by rw [← σDp_mul, inv_mul_cancel, σDp_one]
  · simpa using S_σ g hx
  · rw [show σDp g (logPFlatDivP p) = logPFlatDivP p + _ from (Z.ex_ell (p := p)).choose_spec.2 g, add_sub_cancel_left]
    exact T_of_bounded (bounded_max _)
  · rw [← lifts_iff_liftsRing, lifts_iff_coeff_lifts]
    exact fun i => ⟨⟨_, T_of_bounded (hP i)⟩, rfl⟩

theorem maxSt_injective :
    Function.Injective (eval₂RingHom (Z.κT (p := p)).toRingHom (algebraMap (BdRPlus p) (BdR p) (logPFlatDivP p))) := by
  refine (injective_iff_map_eq_zero _).2 fun P h => ?_
  have h1 := IsLocalization.integerNormalization_eval₂_eq_zero (Submonoid.powers (tB p ℤ_[p])) _ P h
  rw [show (Z.κT (p := p)).toRingHom.comp (algebraMap (Z.B0 p) _) = (W.dD p).comp Z.ιp from RingHom.ext Z.κT_b,
    ← eval₂_map, eval₂_hom, map_eq_zero_iff _ W.dD_injective] at h1
  have h2 := (transcendental p).2 _ (fun i => by rw [coeff_map]; exact bounded_max _) h1
  exact (IsLocalization.integerNormalization_eq_zero_iff (powers_le_nonZeroDivisors_of_noZeroDivisors Z.tBmax_ne_zero) P).1
    ((Polynomial.map_eq_zero_iff Z.ιp_inj).1 h2)

theorem toDR_injective_of_crisToDeRham (h : Function.Injective (crisToDeRham p)) : Function.Injective (semistableRingToDeRhamRing p) := by
  have hβ : Function.Injective (W.βT (p := p) ℤ_[p]).toRingHom := fun a b e => h (congrArg Z.κT e)
  refine fun x y e => Polynomial.map_injective _ hβ (maxSt_injective p ?_)
  rw [coe_eval₂RingHom, eval₂_map, eval₂_map]
  exact e

end MainClauses.ArithmeticGeometry.Ring
