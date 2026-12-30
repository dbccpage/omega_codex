import Gln.Reciprocity.AllWeights.RigidGeometry.DiscCover.Defs

noncomputable section

open DeRhamLocal

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹


variable (p) in
def piC : ℂ_[p] := zeta p 1 - 1

namespace RootsAux

section Ultra

variable {R : Type} [NormedCommRing R] [IsUltrametricDist R]

theorem add_le {x y : R} {B : ℝ} (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) : ‖x + y‖ ≤ B :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)

theorem sub_le {x y : R} {B : ℝ} (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) : ‖x - y‖ ≤ B := by
  rw [sub_eq_add_neg]
  exact add_le hx (by rwa [norm_neg])

omit [IsUltrametricDist R] in
theorem mul_le {x y : R} {B C : ℝ} (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ C) : ‖x * y‖ ≤ B * C :=
  (norm_mul_le x y).trans (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))

variable [NormOneClass R]

omit [IsUltrametricDist R] in
theorem pow_le {x : R} {B : ℝ} (hx : ‖x‖ ≤ B) (n : ℕ) : ‖x ^ n‖ ≤ B ^ n :=
  (norm_pow_le x n).trans (pow_le_pow_left₀ (norm_nonneg _) hx n)

theorem pow_sub_pow_le {y z : R} {M : ℝ} (hy : ‖y‖ ≤ M) (hz : ‖z‖ ≤ M) (n : ℕ) :
    ‖y ^ (n + 1) - z ^ (n + 1)‖ ≤ M ^ n * ‖y - z‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : y ^ (n + 1 + 1) - z ^ (n + 1 + 1) = y * (y ^ (n + 1) - z ^ (n + 1)) + z ^ (n + 1) * (y - z) := by ring
    rw [e]
    exact add_le ((mul_le hy ih).trans_eq (by ring)) (mul_le (pow_le hz _) le_rfl)

end Ultra

theorem pred_add_one : p - 1 + 1 = p := Nat.sub_add_cancel (Fact.out : p.Prime).pos

theorem pred_ne_zero : p - 1 ≠ 0 := by
  have := (Fact.out : p.Prime).two_le
  omega

theorem q_pos : (0 : ℝ) < 𝐪 := inv_pos.2 (Nat.cast_pos.2 (Fact.out : p.Prime).pos)

theorem q_lt_one : 𝐪 < 1 := inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)

theorem zeta_prim : IsPrimitiveRoot (zeta p 1) p := by
  have h := (eps_prim (p := p) 1).map_of_injective (f := toC p) toPadicComplex_injective
  rwa [pow_one] at h

theorem zeta_eq : zeta p 1 = 1 + piC p := by rw [piC]; ring

end RootsAux

open RootsAux

theorem norm_padicPi_pow : ‖piC p‖ ^ (p - 1) = 𝐪 := by
  have h := norm_primitiveRoot_sub_one (n := 0) (eps_prim (p := p) (0 + 1))
  have h1 : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  have h2 : (p : ℝ) - 1 ≠ 0 := by linarith
  change ‖piC p‖ = _ at h
  rw [h, ← Real.rpow_natCast, ← Real.rpow_mul RootsAux.q_pos.le, Nat.cast_pred (Fact.out : p.Prime).pos, pow_zero, mul_one,
    one_div_mul_cancel h2, Real.rpow_one]
theorem norm_padicPi_pos : 0 < ‖piC p‖ := by
  refine (norm_nonneg _).lt_of_ne' fun e => ?_
  have h := norm_padicPi_pow (p := p)
  rw [e, zero_pow pred_ne_zero] at h
  exact RootsAux.q_pos.ne h
theorem norm_padicPi_lt_one : ‖piC p‖ < 1 := by
  by_contra e
  have h : (1 : ℝ) ≤ ‖piC p‖ ^ (p - 1) := one_le_pow₀ (not_lt.1 e)
  rw [norm_padicPi_pow] at h
  exact RootsAux.q_lt_one.not_ge h
theorem le_norm_padicPi : 𝐪 ≤ ‖piC p‖ := by
  rw [← norm_padicPi_pow]
  exact pow_le_of_le_one (norm_nonneg _) norm_padicPi_lt_one.le pred_ne_zero

theorem RootsAux.padicPi_ne_zero : piC p ≠ 0 := norm_pos_iff.1 norm_padicPi_pos

theorem RootsAux.norm_zeta_le : ‖zeta p 1‖ ≤ 1 := norm_toPadicComplex_le_one _

theorem norm_zeta_pow_sub (j : ℕ) : ‖zeta p 1 ^ j - 1 - j * piC p‖ ≤ ‖piC p‖ ^ 2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : zeta p 1 ^ (j + 1) - 1 - (j + 1 : ℕ) * piC p =
        zeta p 1 * (zeta p 1 ^ j - 1 - j * piC p) + j * piC p ^ 2 := by
      rw [zeta_eq]; push_cast; ring
    rw [e]
    exact add_le ((mul_le norm_zeta_le ih).trans_eq (one_mul _))
      ((mul_le (IsUltrametricDist.norm_natCast_le_one _ j) (norm_pow _ _).le).trans_eq (one_mul _))

variable {A G : Type} [NormedCommRing A] [IsDomain A] [NormOneClass A] [IsUltrametricDist A] [NormedAlgebra ℂ_[p] A]
  [Group G] [MulSemiringAction G A] (𝒞 : Cover p A G)

variable (p) in
def wp (z : A) : A := (piC p ^ p)⁻¹ • ((1 + piC p • z) ^ p - 1)

namespace RootsAux

variable (p) in
def coef (i : ℕ) : ℂ_[p] := (piC p ^ p)⁻¹ * piC p ^ i * (p.choose i : ℂ_[p])

theorem norm_coef_le {k : ℕ} (h : k + 2 < p) : ‖coef p (k + 2)‖ ≤ ‖piC p‖ := by
  obtain ⟨c, hc⟩ := (Fact.out : p.Prime).dvd_choose_self (k := k + 2) (by omega) h
  have h0 := norm_padicPi_pos (p := p)
  have h1 : ‖piC p‖ ^ p = 𝐪 * ‖piC p‖ := by rw [← norm_padicPi_pow, ← pow_succ, pred_add_one]
  have h2 : ‖piC p‖ ^ k ≤ 1 := pow_le_one₀ h0.le norm_padicPi_lt_one.le
  have h3 : ‖(c : ℂ_[p])‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one _ c
  have h4 := q_pos (p := p)
  have e : ‖coef p (k + 2)‖ = ‖piC p‖ ^ k * ‖(c : ℂ_[p])‖ * ‖piC p‖ := by
    rw [coef, hc, Nat.cast_mul, norm_mul, norm_mul, norm_mul, norm_inv, norm_pow, norm_pow, h1, norm_p_C]
    generalize (p : ℝ)⁻¹ = q at h4 ⊢
    field_simp
    ring
  rw [e]
  exact mul_le_of_le_one_left h0.le (mul_le_one₀ h2 (norm_nonneg _) h3)

omit [IsDomain A] [NormOneClass A] [IsUltrametricDist A]

theorem binomial {n m : ℕ} (e : n = m + 2) (x : A) :
    (1 + x) ^ n - 1 = x ^ n + x * (n.choose 1 : A) + ∑ k ∈ Finset.range m, x ^ (k + 2) * (n.choose (k + 2) : A) := by
  subst e
  rw [add_comm 1 x, add_pow, Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one, pow_zero, Nat.choose_zero_right, zero_add, pow_one,
    show ∀ k : ℕ, k + 1 + 1 = k + 2 from fun _ => rfl]
  abel

theorem coef_smul (i : ℕ) (z : A) : (piC p ^ p)⁻¹ • ((piC p • z) ^ i * (p.choose i : A)) = coef p i • z ^ i := by
  simp only [coef, Algebra.smul_def, map_mul, map_natCast, mul_pow, map_pow (algebraMap ℂ_[p] A) _ i]
  ring

theorem wp_eq_sum (z : A) :
    wp p z = z ^ p + coef p 1 • z + ∑ k ∈ Finset.range (p - 2), coef p (k + 2) • z ^ (k + 2) := by
  have h1 := coef_smul (p := p) 1 z
  rw [pow_one, pow_one] at h1
  rw [wp, binomial (Nat.sub_add_cancel (Fact.out : p.Prime).two_le).symm, smul_add, smul_add, Finset.smul_sum, h1,
    smul_pow, inv_smul_smul₀ (pow_ne_zero _ padicPi_ne_zero)]
  simp only [coef_smul]

theorem coef_one : coef p 1 = -1 - ∑ k ∈ Finset.range (p - 2), coef p (k + 2) := by
  have h := wp_eq_sum (p := p) (1 : ℂ_[p])
  rw [wp, smul_eq_mul (piC p), mul_one, ← zeta_eq, zeta_prim.pow_eq_one, sub_self, smul_zero] at h
  simp only [one_pow, smul_eq_mul, mul_one] at h
  linear_combination -h

theorem wp_sub_eq (z : A) :
    wp p z - (z ^ p - z) = ∑ k ∈ Finset.range (p - 2), coef p (k + 2) • (z ^ (k + 2) - z) := by
  rw [wp_eq_sum, coef_one]
  simp only [smul_sub, sub_smul, Finset.sum_sub_distrib, Finset.sum_smul, neg_smul, one_smul]
  ring

theorem wp_zero : wp p (0 : A) = 0 := by simp [wp]

theorem wp_mem {S : Subalgebra ℂ_[p] A} {z : A} (h : z ∈ S) : wp p z ∈ S :=
  S.smul_mem (S.sub_mem (S.pow_mem (S.add_mem S.one_mem (S.smul_mem h _)) _) S.one_mem) _

theorem wp_of (v : A) : wp p ((piC p)⁻¹ • (v - 1)) = (piC p ^ p)⁻¹ • (v ^ p - 1) := by
  rw [wp, smul_inv_smul₀ padicPi_ne_zero, add_sub_cancel]

variable [NormOneClass A]

theorem norm_p : ‖(p : A)‖ = 𝐪 := by
  rw [← map_natCast (algebraMap ℂ_[p] A), norm_algebraMap', norm_p_C]

variable [IsUltrametricDist A]

theorem pow_p_sub_le {y z : A} {M : ℝ} (hy : ‖y‖ ≤ M) (hz : ‖z‖ ≤ M) : ‖y ^ p - z ^ p‖ ≤ M ^ (p - 1) * ‖y - z‖ := by
  have h := pow_sub_pow_le hy hz (p - 1)
  rwa [pred_add_one] at h

theorem frob_le {y z : A} {M : ℝ} (hy : ‖y‖ ≤ M) (hz : ‖z‖ ≤ M) : ‖(y + z) ^ p - y ^ p - z ^ p‖ ≤ 𝐪 * M ^ p := by
  rw [add_pow_prime_eq' (Fact.out : p.Prime), sub_sub, add_sub_cancel_left]
  refine mul_le norm_p.le (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (pow_nonneg ((norm_nonneg _).trans hy) _) fun k hk => ?_)
  refine (mul_le (mul_le (pow_le hy k) (pow_le hz _)) (IsUltrametricDist.norm_natCast_le_one _ _)).trans_eq ?_
  rw [mul_one, ← pow_add, Nat.add_sub_cancel' (Finset.mem_Ioo.1 hk).2.le]

theorem err_sub_le {y z : A} {M : ℝ} (one : 1 ≤ M) (hy : ‖y‖ ≤ M) (hz : ‖z‖ ≤ M) :
    ‖wp p y - (y ^ p - y) - (wp p z - (z ^ p - z))‖ ≤ ‖piC p‖ * (M ^ (p - 1) * ‖y - z‖) := by
  have h0 : 0 ≤ M := zero_le_one.trans one
  rw [wp_sub_eq, wp_sub_eq, ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k hk => ?_
  have hk' := Finset.mem_range.1 hk
  rw [← smul_sub, norm_smul, sub_sub_sub_comm]
  refine mul_le_mul (norm_coef_le (by omega)) (sub_le ?_ ?_) (norm_nonneg _) (norm_nonneg _)
  · exact (pow_sub_pow_le hy hz (k + 1)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one (by omega)) (norm_nonneg _))
  · exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ one)

end RootsAux

section

omit [IsDomain A]

theorem norm_wp_sub_pow {z : A} {M : ℝ} (one : 1 ≤ M) (h : ‖z‖ ≤ M) : ‖wp p z - (z ^ p - z)‖ ≤ ‖piC p‖ * M ^ p := by
  have h0 : 0 ≤ M := zero_le_one.trans one
  have e := err_sub_le (p := p) (z := 0) one h (by rwa [norm_zero])
  rw [wp_zero, zero_pow (Fact.out : p.Prime).ne_zero, sub_zero, sub_zero, sub_zero, sub_zero] at e
  refine e.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact (mul_le_mul_of_nonneg_left h (pow_nonneg h0 _)).trans_eq (by rw [← pow_succ, pred_add_one])
theorem norm_wp_le {z : A} {M : ℝ} (one : 1 ≤ M) (h : ‖z‖ ≤ M) : ‖wp p z‖ ≤ M ^ p := by
  rw [← sub_add_cancel (wp p z) (z ^ p - z)]
  refine add_le ((norm_wp_sub_pow one h).trans ?_) (sub_le (pow_le h p) ?_)
  · exact mul_le_of_le_one_left (pow_nonneg (zero_le_one.trans one) _) norm_padicPi_lt_one.le
  · exact h.trans (le_self_pow₀ one (Fact.out : p.Prime).ne_zero)
theorem norm_wp_add {y z : A} {M : ℝ} (one : 1 ≤ M) (hy : ‖y‖ ≤ M) (hz : ‖z‖ ≤ M) :
    ‖wp p (y + z) - wp p y - wp p z‖ ≤ ‖piC p‖ * M ^ p := by
  have e : wp p (y + z) - wp p y - wp p z = wp p (y + z) - ((y + z) ^ p - (y + z)) - (wp p y - (y ^ p - y))
      - (wp p z - (z ^ p - z)) + ((y + z) ^ p - y ^ p - z ^ p) := by ring
  rw [e]
  refine add_le (sub_le (sub_le (norm_wp_sub_pow one (add_le hy hz)) (norm_wp_sub_pow one hy)) (norm_wp_sub_pow one hz)) ?_
  exact (frob_le hy hz).trans (mul_le_mul_of_nonneg_right le_norm_padicPi (pow_nonneg (zero_le_one.trans one) _))
theorem norm_wp_sub_wp {y z : A} {M : ℝ} (one : 1 ≤ M) (hy : ‖y‖ ≤ M) (hz : ‖z‖ ≤ M) : ‖wp p y - wp p z‖ ≤ M ^ (p - 1) * ‖y - z‖ := by
  have h0 : 0 ≤ M := zero_le_one.trans one
  have e : wp p y - wp p z = wp p y - (y ^ p - y) - (wp p z - (z ^ p - z)) + (y ^ p - z ^ p) - (y - z) := by ring
  rw [e]
  refine sub_le (add_le ((err_sub_le one hy hz).trans ?_) (pow_p_sub_le hy hz)) ?_
  · exact mul_le_of_le_one_left (by positivity) norm_padicPi_lt_one.le
  · exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ one)
theorem norm_wp_intCast (j : ℤ) : ‖wp p (j : A)‖ ≤ ‖piC p‖ := by
  obtain ⟨c, hc⟩ := Int.prime_dvd_pow_self_sub (Fact.out : p.Prime) j
  have e : (j : A) ^ p - j = p * c := by exact_mod_cast congrArg (Int.cast : ℤ → A) hc
  rw [← sub_add_cancel (wp p (j : A)) (j ^ p - j)]
  refine add_le ((norm_wp_sub_pow le_rfl (IsUltrametricDist.norm_intCast_le_one _ j)).trans_eq (by simp)) ?_
  rw [e]
  exact (mul_le norm_p.le (IsUltrametricDist.norm_intCast_le_one _ c)).trans ((mul_one _).trans_le le_norm_padicPi)
omit [IsUltrametricDist A] in
theorem norm_intCast_lt {j : ℤ} : ‖(j : A)‖ < 1 ↔ (p : ℤ) ∣ j := by
  rw [← map_intCast (algebraMap ℂ_[p] A), norm_algebraMap', ← map_intCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap',
    Padic.norm_intCast_lt_one_iff]

end

omit [NormOneClass A] [IsUltrametricDist A] in
theorem exists_eq_zeta_pow_smul {u v : A} (h : u ^ p = v ^ p) : ∃ j : ℕ, u = zeta p 1 ^ j • v := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hz := (zeta_prim (p := p)).map_of_injective (f := algebraMap ℂ_[p] A) (algebraMap ℂ_[p] A).injective
  have e := hz.pow_sub_pow_eq_prod_sub_mul u v hp.pos
  rw [h, sub_self] at e
  obtain ⟨ξ, hξ, e⟩ := Finset.prod_eq_zero_iff.1 e.symm
  obtain ⟨j, -, rfl⟩ := hz.eq_pow_of_pow_eq_one ((Polynomial.mem_nthRootsFinset hp.pos 1).1 hξ)
  exact ⟨j, by rw [Algebra.smul_def, map_pow, sub_eq_zero.1 e]⟩

namespace RootsAux

omit [IsDomain A]

theorem exists_small {S : Subalgebra ℂ_[p] A} (hS : IsComplete (S : Set A)) {c : A} (mem : c ∈ S) {η : ℝ}
    (le : ‖piC p‖ ≤ η) (lt : η < 1) (h : ‖c‖ ≤ η) : ∃ z : A, ‖z‖ ≤ η ∧ wp p z = c := by
  have h0 : 0 ≤ η := (norm_nonneg _).trans h
  have lip : ∀ y z : A, ‖y‖ ≤ η → ‖z‖ ≤ η → ‖y + wp p y - c - (z + wp p z - c)‖ ≤ η * ‖y - z‖ := fun y z hy hz => by
    have e : y + wp p y - c - (z + wp p z - c) = wp p y - (y ^ p - y) - (wp p z - (z ^ p - z)) + (y ^ p - z ^ p) := by ring
    rw [e]
    refine add_le ((err_sub_le le_rfl (hy.trans lt.le) (hz.trans lt.le)).trans ?_) ((pow_p_sub_le hy hz).trans ?_)
    · rw [one_pow, one_mul]
      exact mul_le_mul_of_nonneg_right le (norm_nonneg _)
    · exact mul_le_mul_of_nonneg_right (pow_le_of_le_one h0 lt.le pred_ne_zero) (norm_nonneg _)
  have maps : ∀ y : A, ‖y‖ ≤ η → ‖y + wp p y - c‖ ≤ η := fun y hy => by
    have e := lip y 0 hy (by rwa [norm_zero])
    rw [wp_zero, add_zero, sub_sub_sub_cancel_right, sub_zero, sub_zero] at e
    exact sub_le (e.trans (mul_le_of_le_one_right h0 (hy.trans lt.le))) h
  have : CompleteSpace S := hS.completeSpace_coe
  let B : Set S := {z | ‖z‖ ≤ η}
  have hB : IsClosed B := isClosed_le continuous_norm continuous_const
  have : CompleteSpace B := hB.completeSpace_coe
  have : Nonempty B := ⟨⟨0, by simpa [B] using h0⟩⟩
  let Φ : B → B := fun z => ⟨⟨z.1.1 + wp p z.1.1 - c, S.sub_mem (S.add_mem z.1.2 (wp_mem z.1.2)) mem⟩, maps _ z.2⟩
  have hΦ : ContractingWith ⟨η, h0⟩ Φ := ⟨lt, LipschitzWith.of_dist_le_mul fun y z => by
    simp only [Subtype.dist_eq, dist_eq_norm]
    exact lip _ _ y.2 z.2⟩
  obtain ⟨z, hz⟩ : ∃ z, Φ z = z := ⟨_, hΦ.fixedPoint_isFixedPt⟩
  have e : z.1.1 + wp p z.1.1 - c = z.1.1 := congrArg (fun z : B => z.1.1) hz
  exact ⟨z.1.1, z.2, by linear_combination e⟩

include 𝒞 in
theorem norm_le_of_wp {z : A} {M : ℝ} (one : 1 ≤ M) (h : ‖wp p z‖ ≤ M ^ p) : ‖z‖ ≤ M := by
  by_contra lt
  rw [not_le] at lt
  have hp : p.Prime := Fact.out
  have h1 : 1 < ‖z‖ := one.trans_lt lt
  have e : z ^ p = wp p z + z - (wp p z - (z ^ p - z)) := by ring
  have h2 : ‖z‖ ^ p ≤ max (max (M ^ p) ‖z‖) (‖piC p‖ * ‖z‖ ^ p) := by
    refine (𝒞.norm_pow z p).ge.trans ((congrArg norm e).trans_le (sub_le (le_max_of_le_left ?_) (le_max_of_le_right ?_)))
    · exact add_le (le_max_of_le_left h) (le_max_right _ _)
    · exact norm_wp_sub_pow h1.le le_rfl
  refine h2.not_gt (max_lt (max_lt ?_ ?_) ?_)
  · exact pow_lt_pow_left₀ lt (zero_le_one.trans one) hp.ne_zero
  · exact lt_self_pow₀ h1 hp.one_lt
  · exact mul_lt_of_lt_one_left (pow_pos (zero_lt_one.trans h1) _) norm_padicPi_lt_one

end RootsAux

namespace Cover
include 𝒞

theorem smul_wp {h : G} (one : 𝒞.gal h = 1) (z : A) : h • wp p z = wp p (h • z) := by
  rw [wp, wp, 𝒞.smul_smul_of_one one, smul_sub h, smul_pow', smul_add, smul_one, 𝒞.smul_smul_of_one one]
omit [IsDomain A] in
theorem exists_inv {u : A} (h : ‖u - 1‖ < 1) : ∃ v, u * v = 1 ∧ ‖v - 1‖ = ‖u - 1‖ := by
  obtain ⟨S, mem, hS⟩ := 𝒞.complete u
  have : CompleteSpace S := hS.completeSpace_coe
  have hx : ‖(1 - ⟨u, mem⟩ : S)‖ < 1 := by
    change ‖1 - u‖ < 1
    rwa [norm_sub_rev]
  obtain ⟨w, hw⟩ := (isUnit_one_sub_of_norm_lt_one hx).exists_right_inv
  rw [sub_sub_cancel] at hw
  have e : u * w = 1 := congrArg Subtype.val hw
  generalize (w : A) = v at e
  have hu : ‖u‖ ≤ 1 := by
    rw [← sub_add_cancel u 1]
    exact add_le h.le norm_one.le
  have e1 : ‖v - 1‖ = ‖v * (u - 1)‖ := by rw [norm_sub_rev]; congr 1; linear_combination -e
  have e2 : ‖u - 1‖ = ‖u * (v - 1)‖ := by rw [norm_sub_rev]; congr 1; linear_combination -e
  have hv : ‖v‖ ≤ 1 := by
    by_contra lt
    rw [not_le] at lt
    have h1 := IsUltrametricDist.norm_add_le_max (v - 1) 1
    rw [sub_add_cancel, norm_one, e1] at h1
    exact h1.not_gt (max_lt ((norm_mul_le _ _).trans_lt (mul_lt_of_lt_one_right (zero_lt_one.trans lt) h)) lt)
  exact ⟨v, e, le_antisymm (e1.trans_le ((mul_le hv le_rfl).trans_eq (one_mul _)))
    (e2.trans_le ((mul_le hu le_rfl).trans_eq (one_mul _)))⟩
omit [IsDomain A] in
theorem norm_sub_one_le {v : A} {η : ℝ} (le : ‖piC p‖ ≤ η) (one : η ≤ 1) (h : ‖v ^ p - 1‖ ≤ η ^ p) : ‖v - 1‖ ≤ η := by
  have _ := one
  have h0 := norm_padicPi_pos (p := p)
  have h1 : ‖(piC p)⁻¹ • (v - 1)‖ ≤ ‖piC p‖⁻¹ * η := by
    refine norm_le_of_wp 𝒞 ((one_le_inv_mul₀ h0).2 le) ?_
    rw [wp_of, _root_.norm_smul, norm_inv, _root_.norm_pow, mul_pow, inv_pow]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  rw [_root_.norm_smul, norm_inv] at h1
  exact le_of_mul_le_mul_left h1 (inv_pos.2 h0)
theorem exists_wp_eq {f : A} {M : ℝ} (mem : f ∈ 𝒞.S) (one : 1 ≤ M) (lt : ‖piC p‖ * M < 1) (h : ‖f‖ ≤ M ^ p) :
    ∃ z ∈ 𝒞.S, wp p z = f ∧ ‖z‖ ≤ M := by
  have h0 : 0 ≤ M := zero_le_one.trans one
  obtain ⟨v, hv⟩ := 𝒞.root (1 + piC p ^ p • f)
  have vm : v ∈ 𝒞.S := by
    refine 𝒞.root_mem_S (hv ▸ 𝒞.S.add_mem 𝒞.S.one_mem (𝒞.S.smul_mem mem _)) ?_
    rw [hv, add_sub_cancel_left, _root_.norm_smul, _root_.norm_pow]
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_lt ?_
    rw [← mul_pow]
    exact pow_lt_one₀ (by positivity) lt (Fact.out : p.Prime).ne_zero
  have e : wp p ((piC p)⁻¹ • (v - 1)) = f := by
    rw [wp_of, hv, add_sub_cancel_left, inv_smul_smul₀ (pow_ne_zero _ padicPi_ne_zero)]
  exact ⟨_, 𝒞.S.smul_mem (𝒞.S.sub_mem vm 𝒞.S.one_mem) _, e, norm_le_of_wp 𝒞 one (by rwa [e])⟩
theorem exists_int_near {f : A} {η : ℝ} (le : ‖piC p‖ ≤ η) (lt : η < 1) (h : ‖wp p f‖ ≤ η) : ∃ j : ℤ, ‖f - j‖ ≤ η := by
  obtain ⟨S, mem, hS⟩ := 𝒞.complete (wp p f)
  obtain ⟨z, hz, e⟩ := exists_small hS mem le lt h
  have e1 : (1 + piC p • f) ^ p = (1 + piC p • z) ^ p :=
    (sub_left_injective (smul_right_injective A (inv_ne_zero (pow_ne_zero p padicPi_ne_zero)) e)).symm
  obtain ⟨j, hj⟩ := exists_eq_zeta_pow_smul e1
  refine ⟨j, le_of_mul_le_mul_left ?_ (norm_padicPi_pos (p := p))⟩
  have e2 : piC p • (f - ((j : ℤ) : A)) = (zeta p 1 ^ j - 1 - j * piC p) • (1 : A) + piC p • zeta p 1 ^ j • z := by
    simp only [Algebra.smul_def, map_sub, map_mul, map_one, map_natCast, Int.cast_natCast] at hj ⊢
    linear_combination hj
  rw [← _root_.norm_smul, e2]
  refine add_le ?_ ?_
  · rw [_root_.norm_smul, norm_one, mul_one]
    exact (norm_zeta_pow_sub j).trans ((sq _).trans_le (mul_le_mul_of_nonneg_left le (norm_nonneg _)))
  · rw [_root_.norm_smul, _root_.norm_smul, _root_.norm_pow]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ hz) (norm_nonneg _)
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) norm_zeta_le)
theorem exists_pow_near {f : A} (mem : f ∈ 𝒞.S) (le : ‖f‖ ≤ 1) : ∃ v ∈ 𝒞.S, ‖v‖ ≤ 1 ∧ ‖f - v ^ p‖ ≤ 𝐪 := by
  have hp : p.Prime := Fact.out
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (piC p) two_pos
  obtain ⟨ν, hν⟩ := IsAlgClosed.exists_pow_nat_eq μ hp.pos
  have n2 : ‖piC p‖ = ‖μ‖ ^ 2 := by rw [← hμ, _root_.norm_pow]
  have ne : μ ≠ 0 := fun e => padicPi_ne_zero (p := p) (by rw [← hμ, e, zero_pow two_ne_zero])
  have h0 : 0 < ‖μ‖ := norm_pos_iff.2 ne
  have h1 : ‖μ‖ < 1 := (pow_lt_one_iff_of_nonneg h0.le two_ne_zero).1 (n2 ▸ norm_padicPi_lt_one)
  have h2 : ‖ν‖ ≤ 1 := (pow_le_one_iff_of_nonneg (norm_nonneg _) hp.ne_zero).1 (by rw [← _root_.norm_pow, hν]; exact h1.le)
  have h3 : 1 ≤ ‖μ‖⁻¹ := (one_le_inv₀ h0).2 h1.le
  have step : ∀ f ∈ 𝒞.S, ‖f‖ ≤ 1 → ∃ v ∈ 𝒞.S, ‖v‖ ≤ 1 ∧ ‖f - v ^ p‖ ≤ ‖μ‖ := fun f mem le => by
    obtain ⟨z, zm, e, hz⟩ := 𝒞.exists_wp_eq (𝒞.S.smul_mem mem (μ ^ p)⁻¹) h3
      (by rwa [n2, sq, mul_inv_cancel_right₀ h0.ne']) (by
        rw [_root_.norm_smul, norm_inv, _root_.norm_pow, inv_pow]
        exact mul_le_of_le_one_right (by positivity) le)
    have hv : ‖μ‖ * ‖z‖ ≤ 1 := (mul_le_mul_of_nonneg_left hz h0.le).trans_eq (mul_inv_cancel₀ h0.ne')
    refine ⟨μ • z, 𝒞.S.smul_mem zm _, by rwa [_root_.norm_smul], ?_⟩
    have e1 : f - (μ • z) ^ p = μ ^ p • (wp p z - (z ^ p - z)) - μ ^ p • z := by
      rw [e, smul_sub, smul_sub, smul_inv_smul₀ (pow_ne_zero _ ne), smul_pow]
      ring
    rw [e1]
    refine sub_le ?_ ?_
    · rw [_root_.norm_smul, _root_.norm_pow]
      refine (mul_le_mul_of_nonneg_left (norm_wp_sub_pow h3 hz) (by positivity)).trans ?_
      rw [mul_left_comm, ← mul_pow, mul_inv_cancel₀ h0.ne', one_pow, mul_one, n2]
      exact pow_le_of_le_one h0.le h1.le two_ne_zero
    · have e2 : ‖μ‖ ^ p = ‖μ‖ ^ (p - 1) * ‖μ‖ := by rw [← pow_succ, pred_add_one]
      rw [_root_.norm_smul, _root_.norm_pow, e2, mul_assoc]
      exact (mul_le_of_le_one_right (by positivity) hv).trans (pow_le_of_le_one h0.le h1.le pred_ne_zero)
  have iter : ∀ k : ℕ, ∀ f ∈ 𝒞.S, ‖f‖ ≤ 1 → ∃ v ∈ 𝒞.S, ‖v‖ ≤ 1 ∧ ‖f - v ^ p‖ ≤ max 𝐪 (‖μ‖ ^ k) := fun k => by
    induction k with
    | zero =>
      refine fun f _ le => ⟨0, 𝒞.S.zero_mem, by simp, le_max_of_le_right ?_⟩
      rwa [zero_pow hp.ne_zero, sub_zero, pow_zero]
    | succ k ih =>
      intro f mem le
      obtain ⟨v, vm, hv, e⟩ := step f mem le
      obtain ⟨w, wm, hw, e'⟩ := ih (μ⁻¹ • (f - v ^ p)) (𝒞.S.smul_mem (𝒞.S.sub_mem mem (𝒞.S.pow_mem vm _)) _) (by
        rw [_root_.norm_smul, norm_inv]
        exact (inv_mul_le_one₀ h0).2 e)
      have hw' : ‖ν • w‖ ≤ 1 := by
        rw [_root_.norm_smul]
        exact mul_le_one₀ h2 (norm_nonneg _) hw
      refine ⟨v + ν • w, 𝒞.S.add_mem vm (𝒞.S.smul_mem wm _), add_le hv hw', ?_⟩
      have e1 : f - (v + ν • w) ^ p = μ • (μ⁻¹ • (f - v ^ p) - w ^ p) - ((v + ν • w) ^ p - v ^ p - (ν • w) ^ p) := by
        rw [smul_sub μ, smul_inv_smul₀ ne, smul_pow, hν]
        ring
      rw [e1]
      refine sub_le ?_ (le_max_of_le_left ((frob_le hv hw').trans_eq (by rw [one_pow, mul_one])))
      rw [_root_.norm_smul]
      refine (mul_le_mul_of_nonneg_left e' h0.le).trans ?_
      rw [mul_max_of_nonneg _ _ h0.le, ← pow_succ']
      exact max_le_max (mul_le_of_le_one_left RootsAux.q_pos.le h1.le) le_rfl
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (RootsAux.q_pos (p := p)) h1
  have h := iter k f mem le
  rwa [max_eq_left hk.le] at h

end Cover

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc
