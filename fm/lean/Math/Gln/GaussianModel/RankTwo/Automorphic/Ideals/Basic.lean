import Gln.GaussianModel.RankTwo.Automorphic.Defs

noncomputable section
namespace Automorphic
open NumberField IsDedekindDomain Finset ComplexConjugate
export GaussianFoundations.Ideles (one_lt_pnorm)
variable {F : Type} [Field F] [NumberField F] {v w : Place F} {𝔪 𝔫 𝔯 : Ideal (𝓞 F)} {S T : Finset (Place F)} {c d : Place F → ℕ → ℂ} {α β : ℂ}

theorem two_le_pnorm (v : Place F) : (2 : ℝ) ≤ pnorm v := mod_cast one_lt_pnorm v

theorem pnorm_pos (v : Place F) : (0 : ℝ) < pnorm v := two_pos.trans_le (two_le_pnorm v)

instance instCountablePlace_gaussianModel : Countable (Place F) := Set.countable_univ_iff.1 <|
  (Set.countable_iUnion fun n : ℕ => (primes F n).countable_toSet).mono fun v _ => Set.mem_iUnion.2 ⟨pnorm v, mem_primes.2 le_rfl⟩

theorem one_le_absNorm (h : 𝔫 ≠ ⊥) : (1 : ℝ) ≤ 𝔫.absNorm := mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 h)

theorem absNorm_pos (h : 𝔫 ≠ ⊥) : (0 : ℝ) < 𝔫.absNorm := one_pos.trans_le (one_le_absNorm h)

omit [NumberField F] in
theorem ne_bot_of_not_dvd (h : ¬𝔪 ∣ 𝔫) : 𝔫 ≠ ⊥ := fun e => h (e ▸ dvd_zero _)

@[simp] theorem place_dvd_iff : v.asIdeal ∣ w.asIdeal ↔ v = w := by
  rw [prime_dvd_prime_iff_eq v.prime w.prime, HeightOneSpectrum.ext_iff]

theorem isCoprime_place : IsCoprime v.asIdeal 𝔫 ↔ ¬v.asIdeal ∣ 𝔫 := by
  rw [Ideal.isCoprime_iff_sup_eq, Ideal.dvd_iff_le]
  exact ⟨fun h l => v.isMaximal.ne_top (by rwa [sup_eq_left.2 l] at h), fun h => v.isMaximal.out.2 _ (left_lt_sup.2 h)⟩

theorem finite_mult (v : Place F) (h : 𝔫 ≠ ⊥) : FiniteMultiplicity v.asIdeal 𝔫 := .of_prime_left v.prime h

theorem mult_mul (v : Place F) (h : 𝔪 ≠ ⊥) (k : 𝔫 ≠ ⊥) : multiplicity v.asIdeal (𝔪 * 𝔫) = multiplicity v.asIdeal 𝔪 + multiplicity v.asIdeal 𝔫 :=
  multiplicity_mul v.prime (finite_mult v (mul_ne_zero h k))

@[simp] theorem mult_pow (v : Place F) (k : ℕ) : multiplicity v.asIdeal (v.asIdeal ^ k) = k := multiplicity_pow_self_of_prime v.prime k

omit [NumberField F] in
theorem mult_eq_zero (h : ¬v.asIdeal ∣ 𝔫) : multiplicity v.asIdeal 𝔫 = 0 :=
  multiplicity_eq_of_emultiplicity_eq_some (emultiplicity_eq_zero.2 h)

theorem eq_of_dvd_pow {k : ℕ} (h : w.asIdeal ∣ v.asIdeal ^ k) : w = v := place_dvd_iff.1 (w.prime.dvd_of_dvd_pow h)

theorem mult_pow_mul (h : ¬v.asIdeal ∣ 𝔫) (k : ℕ) : multiplicity v.asIdeal (v.asIdeal ^ k * 𝔫) = k := by
  rw [mult_mul v (pow_ne_zero k v.ne_bot) (ne_bot_of_not_dvd h), mult_pow, mult_eq_zero h, add_zero]

theorem exists_pow_mul (v : Place F) (h : 𝔫 ≠ ⊥) : ∃ (k : ℕ) (𝔪 : _), ¬v.asIdeal ∣ 𝔪 ∧ 𝔫 = v.asIdeal ^ k * 𝔪 :=
  let ⟨𝔪, e, n⟩ := (finite_mult v h).exists_eq_pow_mul_and_not_dvd; ⟨_, 𝔪, n, e⟩

open Classical in
def primeFactors (𝔫 : Ideal (𝓞 F)) : Finset (Place F) := {v ∈ primes F 𝔫.absNorm | v.asIdeal ∣ 𝔫}

theorem absNorm_le_of_dvd (h : 𝔫 ≠ ⊥) (d : 𝔪 ∣ 𝔫) : (𝔪.absNorm : ℝ) ≤ 𝔫.absNorm :=
  mod_cast Nat.le_of_dvd (mod_cast absNorm_pos h) (map_dvd Ideal.absNorm d)

theorem mem_primeFactors (h : 𝔫 ≠ ⊥) : v ∈ primeFactors 𝔫 ↔ v.asIdeal ∣ 𝔫 := by
  simpa only [primeFactors, mem_filter, mem_primes, and_iff_right_iff_imp] using absNorm_le_of_dvd h

theorem prod_pow_mult (h : 𝔫 ≠ ⊥) (s : ∀ v : Place F, v.asIdeal ∣ 𝔫 → v ∈ S) : ∏ v ∈ S, v.asIdeal ^ multiplicity v.asIdeal 𝔫 = 𝔫 := by
  refine (finprod_eq_prod_of_mulSupport_subset _ fun v n => s v ?_).symm.trans (Ideal.finprod_heightOneSpectrum_pow_multiplicity h)
  by_contra k
  simp [mult_eq_zero k] at n

theorem prod_primeFactors (h : 𝔫 ≠ ⊥) : ∏ v ∈ primeFactors 𝔫, v.asIdeal ^ multiplicity v.asIdeal 𝔫 = 𝔫 :=
  prod_pow_mult h fun _ => (mem_primeFactors h).2

theorem not_dvd_prod (h : v ∉ S) (k : Place F → ℕ) : ¬v.asIdeal ∣ ∏ w ∈ S, w.asIdeal ^ k w := fun d =>
  let ⟨_, m, e⟩ := v.prime.exists_mem_finset_dvd d; h (eq_of_dvd_pow e ▸ m)

@[elab_as_elim] theorem ideal_induction {P : Ideal (𝓞 F) → Prop} (h : 𝔫 ≠ ⊥) (top : P ⊤)
    (step : ∀ (v : Place F) (k : ℕ) 𝔫, ¬v.asIdeal ∣ 𝔫 → P 𝔫 → P (v.asIdeal ^ k * 𝔫)) : P 𝔫 := by
  rw [← prod_primeFactors h]
  induction primeFactors 𝔫 using Finset.cons_induction with
  | empty => simpa
  | cons v S n ih => rw [prod_cons]; exact step _ _ _ (not_dvd_prod n _) ih

@[simp] theorem sym_zero : sym α β 0 = 1 := by simp [sym]

theorem sym_succ (k : ℕ) : sym α β (k + 1) = α * sym α β k + β ^ (k + 1) := by
  simp [sym, sum_range_succ' _ (k + 1), mul_sum, pow_succ' α, mul_assoc]

@[simp] theorem sym_one : sym α β 1 = α + β := by simp [sym_succ]

theorem sym_add_two (k : ℕ) : sym α β (k + 2) = (α + β) * sym α β (k + 1) - α * β * sym α β k := by simp only [sym_succ]; ring

theorem sym_two : sym α β 2 = (α + β) ^ 2 - α * β := by simp [sym_add_two, sq]

theorem sym_congr {α' β' : ℂ} (h : α + β = α' + β') (m : α * β = α' * β') : sym α β = sym α' β' := by
  ext k; induction k using Nat.twoStepInduction <;> simp [sym_add_two, *]

theorem sym_comm (α β : ℂ) : sym α β = sym β α := sym_congr (add_comm ..) (mul_comm ..)

@[simp] theorem sym_zero_right (k : ℕ) : sym α 0 k = α ^ k := by induction k <;> simp [sym_succ, pow_succ', *]

theorem sym_zero_zero (k : ℕ) : sym 0 0 k = if k = 0 then 1 else 0 := by rw [sym_zero_right, zero_pow_eq]

theorem sym_mul (z : ℂ) (k : ℕ) : sym (α * z) (β * z) k = sym α β k * z ^ k := by
  induction k with
  | zero => simp
  | succ k ih => simp only [sym_succ, ih]; ring

theorem conj_sym (k : ℕ) : conj (sym α β k) = sym (conj α) (conj β) k := by simp [sym]

theorem norm_sym_le {r : ℝ} (a : ‖α‖ ≤ r) (b : ‖β‖ ≤ r) (k : ℕ) : ‖sym α β k‖ ≤ (k + 1) * r ^ k := by
  have := (norm_nonneg _).trans a
  induction k with
  | zero => simp
  | succ k ih => grw [sym_succ, norm_add_le, norm_mul, norm_pow, ih, a, b]; push_cast; exact le_of_eq (by ring)

theorem norm_sym_le_succ (a : ‖α‖ ≤ 1) (b : ‖β‖ ≤ 1) (k : ℕ) : ‖sym α β k‖ ≤ k + 1 := by simpa using norm_sym_le a b k

section
variable (one : ∀ v, c v 0 = 1)
include one

omit [NumberField F] in
theorem euler_eq_prod (s : ∀ v : Place F, v.asIdeal ∣ 𝔫 → v ∈ S) : euler c 𝔫 = ∏ v ∈ S, c v (multiplicity v.asIdeal 𝔫) :=
  finprod_eq_prod_of_mulSupport_subset _ fun v n => s v (by by_contra k; simp [mult_eq_zero k, one] at n)

theorem euler_eq (h : 𝔫 ≠ ⊥) : euler c 𝔫 = ∏ v ∈ primeFactors 𝔫, c v (multiplicity v.asIdeal 𝔫) :=
  euler_eq_prod one fun _ => (mem_primeFactors h).2

theorem euler_pow (v : Place F) (k : ℕ) : euler c (v.asIdeal ^ k) = c v k := by
  simp [euler_eq_prod one (S := {v}) fun _ h => mem_singleton.2 (eq_of_dvd_pow (k := k) h)]

theorem euler_prime (v : Place F) : euler c v.asIdeal = c v 1 := by simpa using euler_pow one v 1

theorem euler_top : euler c ⊤ = 1 := euler_eq_prod one (S := ∅) fun v h => (v.prime.not_dvd_one (by simpa using h)).elim

theorem euler_mul (h : IsCoprime 𝔪 𝔫) : euler c (𝔪 * 𝔫) = euler c 𝔪 * euler c 𝔫 := by
  obtain rfl | m := eq_or_ne 𝔪 ⊥
  · simp [Ideal.isUnit_iff.1 (isCoprime_zero_left.1 h), euler_top one]
  obtain rfl | n := eq_or_ne 𝔫 ⊥
  · simp [Ideal.isUnit_iff.1 (isCoprime_zero_right.1 h), euler_top one]
  have s (v : Place F) := (mem_primeFactors (v := v) (mul_ne_zero m n)).2
  rw [euler_eq_prod one s, euler_eq_prod one fun v d => s v (d.mul_right 𝔫), euler_eq_prod one fun v d => s v (d.mul_left 𝔪), ← prod_mul_distrib]
  refine prod_congr rfl fun v _ => ?_
  obtain d | d := not_and_or.1 fun d => v.prime.not_isUnit (h.isUnit_of_dvd' (And.left d) d.2) <;> simp [mult_mul v m n, mult_eq_zero d, one]

theorem euler_pow_mul (h : ¬v.asIdeal ∣ 𝔫) (k : ℕ) : euler c (v.asIdeal ^ k * 𝔫) = c v k * euler c 𝔫 := by
  rw [euler_mul one (isCoprime_place.2 h).pow_left, euler_pow one]

theorem euler_prime_mul (h : ¬v.asIdeal ∣ 𝔫) : euler c (v.asIdeal * 𝔫) = c v 1 * euler c 𝔫 := by simpa using euler_pow_mul one h 1

theorem euler_mul_euler (one' : ∀ v, d v 0 = 1) (h : 𝔫 ≠ ⊥) : euler c 𝔫 * euler d 𝔫 = euler (fun v k => c v k * d v k) 𝔫 := by
  rw [euler_eq one h, euler_eq one' h, euler_eq (by simp [one, one']) h, prod_mul_distrib]

theorem euler_twist {H : Type} [FunLike H (Ideal (𝓞 F)) ℂ] [MonoidHomClass H (Ideal (𝓞 F)) ℂ] (χ : H) (h : 𝔫 ≠ ⊥) :
    euler (fun v k => c v k * χ v.asIdeal ^ k) 𝔫 = euler c 𝔫 * χ 𝔫 := by
  rw [euler_eq one h, euler_eq (by simp [one]) h, prod_mul_distrib]
  simp only [← map_pow, ← map_prod, prod_primeFactors h]

theorem norm_euler_pow (j : ℕ) (h : 𝔫 ≠ ⊥) : (‖euler c 𝔫‖ ^ j : ℝ) = euler (fun v k => (‖c v k‖ ^ j : ℝ)) 𝔫 := by
  rw [euler_eq one h, euler_eq (by simp [one]) h]; simp [prod_pow]

end

omit [NumberField F] in
theorem conj_euler : conj (euler c 𝔫) = euler (fun v k => conj (c v k)) 𝔫 :=
  MonoidHom.map_finprod_of_injective (starRingEnd ℂ).toMonoidHom star_injective _

omit [NumberField F] in
theorem euler_congr (one : ∀ v, c v 0 = d v 0) (h : ∀ v : Place F, v.asIdeal ∣ 𝔫 → c v = d v) : euler c 𝔫 = euler d 𝔫 :=
  finprod_congr fun v => by by_cases k : v.asIdeal ∣ 𝔫; exacts [by rw [h v k], by rw [mult_eq_zero k, one]]

theorem euler_sym_twist (α β : Place F → ℂ) (ψ : Hecke F) (h : 𝔫 ≠ ⊥) :
    euler (fun v => sym (α v * ψ.χ v.asIdeal) (β v * ψ.χ v.asIdeal)) 𝔫 = euler (fun v => sym (α v) (β v)) 𝔫 * ψ.χ 𝔫 := by
  simp only [← euler_twist (c := fun v => sym (α v) (β v)) (fun _ => sym_zero) ψ.χ h, ← sym_mul]

open Classical in
def without (S : Finset (Place F)) (c : Place F → ℕ → ℂ) (v : Place F) : ℕ → ℂ := if v ∈ S then sym 0 0 else c v

omit [NumberField F] in
theorem without_zero (one : ∀ v, c v 0 = 1) (v) : without S c v 0 = 1 := by unfold without; split <;> simp [one]

omit [NumberField F] in
@[simp] theorem without_of_notMem (h : v ∉ S) : without S c v = c v := ite_eq_right h

omit [NumberField F] in
@[simp] theorem without_of_mem (h : v ∈ S) : without S c v = sym 0 0 := ite_eq_left h

omit [NumberField F] in
@[simp] theorem without_empty : without ∅ c = c := by ext1; simp

omit [NumberField F] in
theorem without_without [DecidableEq (Place F)] : without S (without T c) = without (S ∪ T) c := by ext1; grind [without]

open Classical in
theorem euler_without (one : ∀ v, c v 0 = 1) (h : 𝔫 ≠ ⊥) : euler (without S c) 𝔫 = if ∀ v ∈ S, ¬v.asIdeal ∣ 𝔫 then euler c 𝔫 else 0 := by
  split_ifs with k
  · exact euler_congr (by simp [without_zero one, one]) fun v d => without_of_notMem (k v · d)
  push Not at k
  obtain ⟨v, s, d⟩ := k
  obtain ⟨_ | k, 𝔪, n, rfl⟩ := exists_pow_mul v h
  · exact (n (by simpa using d)).elim
  simp [euler_pow_mul (without_zero one) n, s]

theorem norm_euler_without (one : ∀ v, c v 0 = 1) (h : 𝔫 ≠ ⊥) : ‖euler (without S c) 𝔫‖ ≤ ‖euler c 𝔫‖ := by
  rw [euler_without one h]; split <;> simp

open Classical in
theorem euler_without_insert [DecidableEq (Place F)] (one : ∀ v, c v 0 = 1) (h : 𝔫 ≠ ⊥) :
    euler (without (insert v S) c) 𝔫 = if v.asIdeal ∣ 𝔫 then 0 else euler (without S c) 𝔫 := by
  simp only [euler_without one h, forall_mem_insert]; grind

theorem euler_without_pow_mul [DecidableEq (Place F)] (one : ∀ v, c v 0 = 1) (s : v ∉ S) (h : ¬v.asIdeal ∣ 𝔫) (k : ℕ) :
    euler (without S c) (v.asIdeal ^ k * 𝔫) = c v k * euler (without (insert v S) c) 𝔫 := by
  rw [euler_pow_mul (without_zero one) h, without_of_notMem s, euler_without_insert one (ne_bot_of_not_dvd h), ite_eq_right h]

def dilate (𝔯 : Ideal (𝓞 F)) (a : Ideal (𝓞 F) → ℂ) : Ideal (𝓞 F) → ℂ := Function.extend (𝔯 * ·) a 0

theorem dilate_mul (h : 𝔯 ≠ ⊥) (a : Ideal (𝓞 F) → ℂ) (𝔫) : dilate 𝔯 a (𝔯 * 𝔫) = a 𝔫 := (mul_right_injective₀ h).extend_apply ..

omit [NumberField F] in
theorem dilate_of_not_dvd (h : ¬𝔯 ∣ 𝔫) (a : Ideal (𝓞 F) → ℂ) : dilate 𝔯 a 𝔫 = 0 := Function.extend_apply' _ _ _ fun ⟨𝔪, e⟩ => h ⟨𝔪, e.symm⟩

theorem sum_ideals_mul {M : Type} [AddCommMonoid M] (h : 𝔯 ≠ ⊥) {g : Ideal (𝓞 F) → M} (z : ∀ 𝔫, ¬𝔯 ∣ 𝔫 → g 𝔫 = 0) (X : ℝ) :
    ∑ 𝔫 ∈ ideals F X, g 𝔫 = ∑ 𝔪 ∈ ideals F (X / 𝔯.absNorm), g (𝔯 * 𝔪) := by
  have e (𝔪) : 𝔯 * 𝔪 ∈ ideals F X ↔ 𝔪 ∈ ideals F (X / 𝔯.absNorm) := by simp [mem_ideals, h, le_div_iff₀' (absNorm_pos h)]
  exact (sum_of_injOn _ (mul_right_injective₀ h).injOn (fun 𝔪 => (e 𝔪).2)
    (fun 𝔫 m n => z 𝔫 fun ⟨𝔪, k⟩ => n ⟨𝔪, (e 𝔪).1 (k ▸ m), k.symm⟩) fun _ _ => rfl).symm

theorem sum_dilate (h : 𝔯 ≠ ⊥) (a g : Ideal (𝓞 F) → ℂ) (X : ℝ) :
    ∑ 𝔫 ∈ ideals F X, dilate 𝔯 a 𝔫 * g 𝔫 = ∑ 𝔪 ∈ ideals F (X / 𝔯.absNorm), a 𝔪 * g (𝔯 * 𝔪) := by
  rw [sum_ideals_mul h fun 𝔫 n => by simp [dilate_of_not_dvd n]]; simp only [dilate_mul h]

theorem euler_hecke (one : ∀ v, c v 0 = 1) (e : c v = sym α β) (h : 𝔫 ≠ ⊥) :
    euler c (v.asIdeal * 𝔫) = (α + β) * euler c 𝔫 - α * β * dilate v.asIdeal (euler c) 𝔫 := by
  obtain ⟨_ | k, 𝔪, n, rfl⟩ := exists_pow_mul v h
  · simp [euler_prime_mul one n, e, dilate_of_not_dvd n]
  rw [← mul_assoc, ← pow_succ', euler_pow_mul one n, euler_pow_mul one n, pow_succ', mul_assoc v.asIdeal, dilate_mul v.ne_bot,
    euler_pow_mul one n, e, sym_add_two]
  ring

theorem euler_without_eq [DecidableEq (Place F)] (one : ∀ v, c v 0 = 1) (s : v ∉ S) (e : c v = sym α β) (h : 𝔫 ≠ ⊥) :
    euler (without (insert v S) c) 𝔫 = euler (without S c) 𝔫 - (α + β) * dilate v.asIdeal (euler (without S c)) 𝔫 +
      α * β * dilate v.asIdeal (dilate v.asIdeal (euler (without S c))) 𝔫 := by
  rw [euler_without_insert one h]
  split_ifs with d
  · obtain ⟨𝔪, rfl⟩ := d
    rw [dilate_mul v.ne_bot, dilate_mul v.ne_bot, euler_hecke (without_zero one) ((without_of_notMem s).trans e) (right_ne_zero_of_mul h)]; ring
  simp [dilate_of_not_dvd d]

variable (f : Eigenform F)

theorem coeff_eq (S) : coeff f S = euler (without S fun v => sym (f.α v) (f.β v)) := rfl

@[simp] theorem coeff_top : coeff f S ⊤ = 1 := euler_top (without_zero fun _ => sym_zero)

theorem coeff_mul (h : IsCoprime 𝔪 𝔫) : coeff f S (𝔪 * 𝔫) = coeff f S 𝔪 * coeff f S 𝔫 := euler_mul (without_zero fun _ => sym_zero) h

theorem coeff_pow (h : v ∉ S) (k : ℕ) : coeff f S (v.asIdeal ^ k) = sym (f.α v) (f.β v) k := by
  rw [coeff_eq, euler_pow (without_zero fun _ => sym_zero), without_of_notMem h]

theorem coeff_prime (h : v ∉ S) : coeff f S v.asIdeal = f.α v + f.β v := by simpa using coeff_pow f h 1

theorem coeff_eq_zero (h : 𝔫 ≠ ⊥) (s : v ∈ S) (d : v.asIdeal ∣ 𝔫) : coeff f S 𝔫 = 0 := by
  rw [coeff_eq, euler_without (fun _ => sym_zero) h, ite_eq_right (· v s d)]

theorem coeff_insert [DecidableEq (Place F)] (s : v ∉ S) (h : 𝔫 ≠ ⊥) : coeff f (insert v S) 𝔫 =
    coeff f S 𝔫 - (f.α v + f.β v) * dilate v.asIdeal (coeff f S) 𝔫 + f.α v * f.β v * dilate v.asIdeal (dilate v.asIdeal (coeff f S)) 𝔫 :=
  euler_without_eq (c := fun v => sym (f.α v) (f.β v)) (fun _ => sym_zero) s rfl h

theorem coeff_pow_mul [DecidableEq (Place F)] (s : v ∉ S) (h : ¬v.asIdeal ∣ 𝔫) (k : ℕ) :
    coeff f S (v.asIdeal ^ k * 𝔫) = sym (f.α v) (f.β v) k * coeff f (insert v S) 𝔫 :=
  euler_without_pow_mul (c := fun v => sym (f.α v) (f.β v)) (fun _ => sym_zero) s h k

theorem eventually_not_dvd (h : 𝔫 ≠ ⊥) : ∀ᶠ v : Place F in .cofinite, ¬v.asIdeal ∣ 𝔫 := (Ideal.finite_factors h).eventually_cofinite_notMem

theorem eventually_outside {ι : Type} {p : ι → Prop} (h : ∀ᶠ v in .cofinite, p v) : ∀ᶠ S : Finset ι in .atTop, ∀ v ∉ S, p v :=
  (Filter.eventually_ge_atTop (Filter.eventually_cofinite.1 h).toFinset).mono fun _ s _ n => by_contra fun k => n (s (by simpa))

end Automorphic
