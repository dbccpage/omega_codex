import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.RankOneUnits.RadialExponents.Defs

namespace FormsAsCovers.Graph.Base
open Grand Real GraphBandOrders Filter Topology Finset
open FormsAsCovers.Tube (ι)
open scoped SchwartzMap
noncomputable section

variable {n : ℕ} {F G : 𝓢(Euc (Fin n), ℝ)} {R : Type} [CommRing R] [IsDomain R] [WfDvdMonoid R] {ϖ : R} {σ C : ℝ}

def sqLen (v : Fin n → ℤ) : ℕ := ∑ i, (v i).natAbs ^ 2

theorem cast_sqLen {A : Type} [CommRing A] (v : Fin n → ℤ) : (sqLen v : A) = ∑ i, (v i : A) ^ 2 := by
  rw [← Int.cast_natCast, show (sqLen v : ℤ) = ∑ i, v i ^ 2 by simp [sqLen]]; simp

theorem norm_sq_ι (v : Fin n → ℤ) : ‖ι v‖ ^ 2 = sqLen v := by simp [cast_sqLen, EuclideanSpace.norm_sq_eq, ι]

def weight (F : 𝓢(Euc (Fin n), ℝ)) (σ : ℝ) (v : Fin n → ℤ) : ℝ := F (node σ (.refl ℝ _) v)

theorem norm_sq_node (σ) (v : Fin n → ℤ) : ‖node σ (.refl ℝ _) v‖ ^ 2 = exp (-2 * σ / n) * sqLen v := by
  simp only [node, norm_smul, mul_pow, LinearIsometryEquiv.norm_map, norm_sq_ι, norm_eq_abs, sq_abs, ← exp_nat_mul]; congr 2; ring

theorem IsBalanced.weight_eq (h : IsBalanced F G) {s u v} (e : exp (-2 * σ / n) * sqLen u = exp (-2 * s / n) * sqLen v) : weight F σ u = weight F s v :=
  h.radial _ _ ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by rwa [norm_sq_node, norm_sq_node]))

theorem IsBalanced.weight_zero (h : IsBalanced F G) {v} (e : sqLen v = 0) : weight F σ v = 0 := by
  rw [weight, show node σ (.refl ℝ _) v = 0 by simpa [e] using norm_sq_node σ v, h.zero]

theorem eventually_factors {m : ℕ} (z : m ≠ 0) : ∀ᶠ S : Finset Nat.Primes in atTop, ∏ p ∈ S, (p : ℕ) ^ m.factorization p = m := by
  refine (eventually_ge_atTop (m.primeFactors.preimage _ Nat.Primes.coe_nat_injective.injOn)).mono fun S l => ?_
  refine (prod_image (s := S) (f := fun p => p ^ m.factorization p) Nat.Primes.coe_nat_injective.injOn).symm.trans
    ((Finsupp.prod_of_support_subset m.factorization (fun p k => ?_) (· ^ ·) (by simp)).symm.trans (Nat.prod_factorization_pow_eq_self z))
  exact mem_image.2 ⟨⟨p, Nat.prime_of_mem_primeFactors k⟩, l (mem_preimage.2 k), rfl⟩

theorem sum_factors_le (m : ℕ) (S : Finset Nat.Primes) : ∑ p ∈ S, m.factorization p * log (p : ℕ) ≤ m := by
  obtain rfl | z := eq_or_ne m 0; simp
  obtain ⟨T, e, l⟩ := ((eventually_factors z).and (eventually_ge_atTop S)).exists
  refine (sum_le_sum_of_subset_of_nonneg l fun _ _ _ => by positivity).trans (le_of_eq_of_le ?_ (log_le_self m.cast_nonneg))
  conv_rhs => rw [← e, Nat.cast_prod, log_prod fun p _ => by simp [p.2.ne_zero]]
  simp

theorem hasSum_multiplicity (prime : Prime ϖ) {f : R → ℝ} (z : f 0 = 0) (s : Summable fun k => |f k| * multiplicity ϖ k) :
    HasSum (fun j : ℕ => ∑' k, f (ϖ ^ (j + 1) * k)) (∑' k, f k * multiplicity ϖ k) := by
  have row (a : ℝ) (m : ℕ) : HasSum (fun j => if j < m then a else 0) (a * m) := by
    convert hasSum_sum_of_ne_finset_zero (s := range m) (f := fun j => if j < m then a else 0) (L := .unconditional _) (by simp +contextual) using 1
    rw [sum_ite_of_true (by simp)]; simp [mul_comm]
  let g (x : R × ℕ) := if x.2 < multiplicity ϖ x.1 then f x.1 else 0
  have k : Summable g := .of_abs ((summable_prod_of_nonneg fun _ => abs_nonneg _).2 (by
    simp only [g, apply_ite abs, abs_zero, (row ..).tsum_eq]; exact ⟨fun _ => (row ..).summable, s⟩))
  rw [(k.hasSum.prod_fiberwise fun k => row (f k) (multiplicity ϖ k)).tsum_eq]
  refine ((Equiv.prodComm ℕ R).hasSum_iff.2 k.hasSum).prod_fiberwise fun j => ?_
  have e k : g (k, j) = open Classical in if ϖ ^ (j + 1) ∣ k then f k else 0 := by
    obtain rfl | n := eq_or_ne k 0; simp [g, z]
    simp only [g, (FiniteMultiplicity.of_prime_left prime n).pow_dvd_iff_le_multiplicity, Nat.succ_le_iff]
  refine (k.prod_symm.prod_factor j).hasSum_iff.2 (((mul_right_injective₀ (pow_ne_zero (j + 1) prime.ne_zero)).tsum_eq fun k m => ?_).symm.trans (by simp [e]))
  obtain ⟨c, rfl⟩ : ϖ ^ (j + 1) ∣ k := by by_contra n; simp [e, n] at m
  exact ⟨c, rfl⟩

theorem multiplicity_cast [CharZero R] (prime : Prime ϖ) {p : Nat.Primes} (d : ϖ ∣ (p : ℕ)) {m : ℕ} (z : m ≠ 0) :
    multiplicity ϖ (m : R) = m.factorization p * multiplicity ϖ ((p : ℕ) : R) := by
  have e : (m : R) = (p : ℕ) ^ m.factorization p * (m / p ^ m.factorization p : ℕ) := mod_cast (Nat.ordProj_mul_ordCompl_eq_self m p).symm
  rw [e, multiplicity_mul prime (.of_prime_left prime (e ▸ mod_cast z)), (FiniteMultiplicity.of_prime_left prime (mod_cast p.2.ne_zero)).multiplicity_pow prime,
    add_eq_left, multiplicity_eq_zero (.of_prime_left prime (Nat.cast_ne_zero.2 (Nat.ordCompl_pos _ z).ne'))]
  exact fun k => prime.not_isUnit ((Nat.coprime_ordCompl p.2 z).cast.isUnit_of_dvd' d k)

theorem abs_le_of_hasSum {θ : ℝ → ℝ} (h : ∀ σ, |θ σ| ≤ C * exp (3 / 4 * σ)) {ℓ a} (l : log 2 ≤ ℓ) (s : HasSum (fun j : ℕ => θ (σ - (j + 1) * ℓ)) a) :
    |a| ≤ 5 * C * exp (3 / 4 * (σ - ℓ)) := by
  have c : 0 ≤ C := by simpa using (abs_nonneg _).trans (h 0)
  have q : exp (-(3 / 4 * ℓ)) ≤ 4 / 5 := by
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]; linarith [add_one_le_exp (3 / 4 * ℓ), log_two_gt_d9]
  refine (s.norm_le_of_bounded ((hasSum_geometric_of_lt_one (r := 4 / 5) (by norm_num) (by norm_num)).mul_left (C * exp (3 / 4 * (σ - ℓ)))) fun j => ?_).trans_eq (by ring)
  grw [norm_eq_abs, h, ← q, ← exp_nat_mul, mul_assoc, ← exp_add]; exact le_of_eq (by ring_nf)

variable [NeZero n]

theorem summable_weight (F : 𝓢(Euc (Fin n), ℝ)) (σ) : Summable fun v => |weight F σ v| * sqLen v := by
  have t := Function.hasTemperateGrowth_norm_sq (Euc (Fin n))
  obtain ⟨u, s, l⟩ := exists_summable (F := SchwartzMap.smulLeftCLM ℝ (fun x => ‖x‖ ^ 2) F) (by simp [t]) (.refl ℝ _) 0 σ
  refine (s.div_const (exp (-2 * σ / n))).of_nonneg_of_le (fun _ => by positivity) fun v => (le_div_iff₀ (exp_pos _)).2 ?_
  have := l σ le_rfl v
  simp [t, norm_sq_node] at this; simp only [weight, neg_mul]; linarith

theorem summable_order (F : 𝓢(Euc (Fin n), ℝ)) (σ p) : Summable fun v => |weight F σ v| * (sqLen v).factorization p :=
  (summable_weight F σ).of_nonneg_of_le (fun _ => by positivity) fun v => by
    gcongr; obtain z | z := eq_or_ne (sqLen v) 0
    exacts [by simp [z], (Nat.factorization_lt p z).le]

def orderSum (F : 𝓢(Euc (Fin n), ℝ)) (σ : ℝ) (p : ℕ) : ℝ := (∑' v, weight F σ v * (sqLen v).factorization p) / 2

theorem exists_gaussian (p : Nat.Primes) : ∃ ϖ : GaussianInt, Prime ϖ ∧ ϖ ∣ (p : ℕ) ∧
    if (p : ℕ) % 4 = 1 then ϖ.norm = (p : ℕ) ∧ multiplicity ϖ (p : ℕ) = 1 else (p : ℕ) ^ 2 ≤ 2 * ϖ.norm := by
  obtain ⟨p, prime⟩ := p; have := Fact.mk prime; have P := Nat.prime_iff_prime_int.1 prime
  obtain ⟨ϖ, i, d⟩ := WfDvdMonoid.exists_irreducible_factor (a := (p : GaussianInt)) (by simp [← Zsqrtd.norm_eq_one_iff, Int.natAbs_mul, prime.ne_one])
    (mod_cast prime.ne_zero)
  obtain ⟨m, e⟩ := Int.eq_ofNat_of_zero_le (GaussianInt.norm_nonneg ϖ)
  have one : m ≠ 1 := fun h => i.not_isUnit (Zsqrtd.norm_eq_one_iff.1 (by simp [e, h]))
  have dvd {x} (h : ϖ ∣ x) : (m : ℤ) ∣ x.norm := e ▸ map_dvd Zsqrtd.normMonoidHom h
  have sum : ϖ.re ^ 2 + ϖ.im ^ 2 = m := by simp [← e, Zsqrtd.norm, sq]
  refine ⟨ϖ, i.prime, d, ?_⟩; dsimp only; split_ifs with h
  · obtain ⟨a, b, s⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
    have k : (⟨a, b⟩ : GaussianInt).norm = p := by simp [← s, Zsqrtd.norm, sq]
    obtain rfl : m = p := (prime.eq_one_or_self_of_dvd m (Int.natCast_dvd_natCast.1 (by
      rcases i.prime.dvd_or_dvd (a := ⟨a, b⟩) (b := star ⟨a, b⟩) (by rwa [← Zsqrtd.norm_eq_mul_conj, k]) with h | h
      exacts [k ▸ dvd h, by simpa only [Zsqrtd.norm_conj, k] using dvd h]))).resolve_left one
    refine ⟨e, multiplicity_eq_of_dvd_of_not_dvd (by simpa) fun two => ?_⟩
    rw [← Int.cast_natCast, ← e, Zsqrtd.norm_eq_mul_conj, pow_succ, pow_one, mul_dvd_mul_iff_left i.ne_zero] at two
    have x : (m : ℤ) ∣ (2 * ϖ.re) ^ 2 := (dvd (dvd_add dvd_rfl two)).trans (dvd_of_eq (by simp [Zsqrtd.norm]; ring))
    replace x := (P.dvd_or_dvd (P.dvd_of_dvd_pow x)).resolve_left fun k => by have := Int.le_of_dvd two_pos k; omega
    have y := P.dvd_of_dvd_pow ((Int.dvd_add_right (dvd_pow x two_ne_zero)).1 sum.symm.dvd)
    have := Int.le_of_dvd (mod_cast prime.pos) ((dvd_add (pow_dvd_pow_of_dvd x 2) (pow_dvd_pow_of_dvd y 2)).trans sum.dvd)
    nlinarith [prime.two_le]
  obtain ⟨j, l, rfl⟩ := (Nat.dvd_prime_pow prime (m := 2) (i := m)).1 (Int.natCast_dvd_natCast.1 (by simpa [sq] using dvd d))
  rw [e]; interval_cases j
  · simp at one
  · obtain rfl | odd := prime.eq_two_or_odd; norm_num
    have := congrArg (Int.cast (R := ZMod 4)) sum
    push_cast at this; rw [pow_one, ← ZMod.natCast_mod, show p % 4 = 3 by omega] at this
    exact absurd this ((by decide : ∀ a b : ZMod 4, a ^ 2 + b ^ 2 ≠ (3 : ℕ)) _ _)
  push_cast; nlinarith

namespace IsBalanced
variable (h : IsBalanced F G)
include h

theorem decay (c : ℝ) : ∃ C, ∀ σ, |theta F σ (.refl ℝ (Euc (Fin n)))| ≤ C * exp (c * σ) := by
  obtain ⟨K, l⟩ := exists_nat_ge (|c| + 1)
  obtain ⟨A, a⟩ := exists_theta_le h.zero (.refl ℝ _) K; obtain ⟨B, b⟩ := exists_theta_le h.zero' (.refl ℝ _) K
  refine ⟨|A| + |B|, fun σ => ?_⟩
  obtain s | s := le_total σ 0
  · grw [a σ s]; gcongr ?_ * exp ?_; grind; nlinarith [le_abs_self c]
  grw [h.pair.theta_eq, abs_mul, abs_exp, b _ (neg_nonpos.2 s), mul_left_comm, ← exp_add]; gcongr ?_ * exp ?_; grind; nlinarith [neg_abs_le c]

variable [StarRing R] [CharZero R] (e : R ≃ (Fin n → ℤ)) (norm : ∀ k, (sqLen (e k) : R) = k * star k) {p : Nat.Primes} (prime : Prime ϖ) (d : ϖ ∣ (p : ℕ))

include norm prime d in
theorem hasSum_order (σ) : HasSum (fun j : ℕ => theta F (σ - (j + 1) * (n / 2 * log (sqLen (e ϖ)))) (.refl ℝ (Euc (Fin n))))
    (multiplicity ϖ ((p : ℕ) : R) * orderSum F σ p) := by
  have mul a b : sqLen (e (a * b)) = sqLen (e a) * sqLen (e b) := Nat.cast_injective (R := R) (by simp [norm]; ring)
  have pow j : sqLen (e (ϖ ^ j)) = sqLen (e ϖ) ^ j := Nat.cast_injective (R := R) (by simp [norm]; ring)
  have zero {k} : sqLen (e k) = 0 ↔ k = 0 := by rw [← Nat.cast_eq_zero (R := R), norm]; simp
  have bar k : weight F σ (e (star k)) = weight F σ (e k) := h.weight_eq (by congr 2; exact Nat.cast_injective (R := R) (by simp [norm, mul_comm]))
  have z : weight F σ (e 0) = 0 := h.weight_zero (zero.2 rfl)
  have key {k : R} (z : k ≠ 0) : (multiplicity ϖ k + multiplicity ϖ (star k) : ℝ) = (sqLen (e k)).factorization p * multiplicity ϖ ((p : ℕ) : R) := by
    norm_cast; rw [← multiplicity_cast prime d (zero.not.2 z), norm, multiplicity_mul prime (.of_prime_left prime (by simpa))]
  have s : Summable fun k => |weight F σ (e k)| * multiplicity ϖ k :=
    ((e.summable_iff.2 (summable_order F σ p)).mul_right (multiplicity ϖ ((p : ℕ) : R) : ℝ)).of_nonneg_of_le (fun _ => by positivity) fun k => by
      obtain rfl | n := eq_or_ne k 0; simp [z]
      rw [Function.comp, mul_assoc, ← key n]; gcongr; simp
  have t : Summable fun k => weight F σ (e k) * multiplicity ϖ k := .of_abs (by simpa using s)
  convert hasSum_multiplicity prime (f := fun k => weight F σ (e k)) z s using 1
  · refine funext fun j => (e.tsum_eq _).symm.trans (tsum_congr fun k => h.weight_eq ?_)
    have q : (0 : ℝ) < sqLen (e ϖ) := mod_cast Nat.pos_of_ne_zero (zero.not.2 prime.ne_zero)
    have : (n : ℝ) ≠ 0 := NeZero.ne _
    rw [mul, pow]; push_cast; rw [← mul_assoc (exp _), ← exp_log (pow_pos q (j + 1)), ← exp_add, log_pow]; congr 2; push_cast; field
  have u := t.hasSum.add ((star_involutive (R := R)).toPerm.hasSum_iff.2 t.hasSum)
  replace u : HasSum (fun k => weight F σ (e k) * (sqLen (e k)).factorization p * multiplicity ϖ ((p : ℕ) : R)) _ := u.congr_fun fun k => by
    obtain rfl | n := eq_or_ne k 0; simp [z]
    simp [bar, mul_assoc, ← key n, mul_add]
  have := u.tsum_eq
  rw [tsum_mul_right, e.tsum_eq fun v => weight F σ v * (sqLen v).factorization p] at this
  rw [orderSum]; linarith

include norm prime d in
theorem abs_order_le (b : ∀ σ, |theta F σ (.refl ℝ (Euc (Fin n)))| ≤ C * exp (3 / 4 * σ)) (S : Prop) [Decidable S]
    (k : if S then n / 2 * log (sqLen (e ϖ)) = log (p : ℕ) ∧ multiplicity ϖ ((p : ℕ) : R) = 1 else 2 * log (p : ℕ) ≤ log 2 + n / 2 * log (sqLen (e ϖ))) (σ) :
    |orderSum F σ p - if S then theta F (σ - log (p : ℕ)) (.refl ℝ (Euc (Fin n))) else 0| ≤ 5 * C * exp (3 / 4 * (σ + log 2 - 2 * log (p : ℕ))) := by
  have c : 0 ≤ C := by simpa using (abs_nonneg _).trans (b 0)
  have s := h.hasSum_order e norm prime d σ
  have two : log 2 ≤ log (p : ℕ) := log_le_log two_pos (mod_cast p.2.two_le)
  split_ifs at k ⊢
  · rw [k.1, k.2, ← hasSum_nat_add_iff' 1] at s
    grw [abs_le_of_hasSum b two (σ := σ - log (p : ℕ)) (a := orderSum F σ p - theta F (σ - log (p : ℕ)) (.refl ℝ (Euc (Fin n)))) (by convert s using 2 <;> simp; ring_nf)]
    gcongr _ * exp (_ * ?_); linarith [log_pos one_lt_two]
  have one : (1 : ℝ) ≤ multiplicity ϖ ((p : ℕ) : R) := mod_cast multiplicity_pos_of_dvd d (.of_prime_left prime (mod_cast p.2.ne_zero))
  refine le_trans ?_ ((abs_le_of_hasSum b (by linarith) s).trans (by gcongr _ * exp (_ * ?_); linarith))
  grw [sub_zero, abs_mul, Nat.abs_cast, ← one, one_mul]

theorem exists_order_le (two : n ≤ 2) : ∃ C, ∀ σ (p : Nat.Primes),
    |orderSum F σ p - if n = 1 ∨ (p : ℕ) % 4 = 1 then theta F (σ - log (p : ℕ)) (.refl ℝ (Euc (Fin n))) else 0| ≤ C * exp (3 / 4 * (σ + log 2 - 2 * log (p : ℕ))) := by
  obtain ⟨C, b⟩ := h.decay (3 / 4)
  refine ⟨5 * C, fun σ p => ?_⟩
  obtain rfl | rfl : n = 1 ∨ n = 2 := by have := NeZero.ne n; omega
  · exact h.abs_order_le (Equiv.funUnique (Fin 1) ℤ).symm (by simp [cast_sqLen, sq]) (Nat.prime_iff_prime_int.1 p.2) dvd_rfl b _
      (by simpa [cast_sqLen] using multiplicity_self (.of_prime_left (Nat.prime_iff_prime_int.1 p.2) (mod_cast p.2.ne_zero))) σ
  obtain ⟨ϖ, prime, d, k⟩ := exists_gaussian p
  have e (x : GaussianInt) : (sqLen ![x.re, x.im] : ℤ) = x.norm := by simp [cast_sqLen, Zsqrtd.norm, sq]
  obtain ⟨c, eq⟩ : ∃ c : GaussianInt ≃ (Fin 2 → ℤ), ∀ x, c x = ![x.re, x.im] :=
    ⟨⟨fun x => ![x.re, x.im], fun v => ⟨v 0, v 1⟩, fun _ => rfl, fun v => by ext i; fin_cases i <;> rfl⟩, fun _ => rfl⟩
  refine h.abs_order_le c (fun x => by rw [← Zsqrtd.norm_eq_mul_conj, ← e, eq]; rfl) prime d b _ ?_ σ
  simp only [← e, OfNat.ofNat_ne_one, false_or, eq] at k ⊢
  split_ifs at k ⊢
  · exact ⟨by simp [Nat.cast_inj.1 k.1], k.2⟩
  have l : ((p : ℕ) : ℝ) ^ 2 ≤ 2 * sqLen ![ϖ.re, ϖ.im] := mod_cast k
  have q := pow_pos (GaussianFoundations.Integers.prime_pos p) 2
  simpa [log_mul two_ne_zero (show (sqLen ![ϖ.re, ϖ.im] : ℝ) ≠ 0 by linarith)] using log_le_log q l

theorem exists_sum_le (two : n ≤ 2) : ∃ C, ∀ σ (S : Finset Nat.Primes), ∑ p ∈ S,
    |orderSum F σ p - if n = 1 ∨ (p : ℕ) % 4 = 1 then theta F (σ - log (p : ℕ)) (.refl ℝ (Euc (Fin n))) else 0| * log (p : ℕ) ≤ C * exp (3 / 4 * σ) := by
  obtain ⟨C, b⟩ := h.exists_order_le two
  have s := (Nat.Primes.summable_rpow (r := -(5 / 4))).2 (by norm_num)
  refine ⟨4 * |C| * exp (3 / 4 * log 2) * ∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-(5 / 4) : ℝ), fun σ S => ?_⟩
  grw [← s.sum_le_tsum S fun _ _ => by positivity, mul_sum, sum_mul]
  refine sum_le_sum fun p _ => ?_
  have l : log (p : ℕ) ≤ 4 * exp (log (p : ℕ) / 4) := by linarith [add_one_le_exp (log (p : ℕ) / 4)]
  refine (mul_le_mul ((b σ p).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (exp_pos _).le)) l (by positivity) (by positivity)).trans_eq ?_
  rw [rpow_def_of_pos (GaussianFoundations.Integers.prime_pos p), mul_left_comm]
  simp only [mul_assoc, ← exp_add]; ring_nf

end IsBalanced

theorem eventually_window (F : 𝓢(Euc (Fin n), ℝ)) (σ) : ∀ᶠ T : Finset (Fin n → ℤ) in atTop, ∀ S : Finset Nat.Primes,
    ∑ p ∈ S, |orderSum F σ p - (∑ v ∈ T, weight F σ v * (sqLen v).factorization p) / 2| * log (p : ℕ) ≤ 1 := by
  refine ((tendsto_tsum_compl_atTop_zero fun v => |weight F σ v| * sqLen v).eventually_le_const one_pos).mono fun T l S => le_trans ?_ l
  have s (p : Nat.Primes) := ((summable_order F σ p).subtype (· ∉ T)).hasSum.mul_right (log (p : ℕ))
  refine le_trans (sum_le_sum fun p _ => ?_) (hasSum_le (fun v => ?_) (hasSum_sum (s := S) fun p _ => s p) ((summable_weight F σ).subtype (· ∉ T)).hasSum)
  · have t : Summable fun v => weight F σ v * (sqLen v).factorization p := .of_abs (by simpa using summable_order F σ p)
    rw [orderSum, ← sub_div, ← t.sum_add_tsum_subtype_compl T, add_sub_cancel_left, abs_div, abs_two]
    gcongr
    exact (half_le_self (abs_nonneg _)).trans (tsum_of_norm_bounded (E := ℝ) ((summable_order F σ p).subtype (· ∉ T)).hasSum (by simp))
  simp only [Function.comp, mul_assoc, ← mul_sum]; grw [sum_factors_le]

end
end FormsAsCovers.Graph.Base
