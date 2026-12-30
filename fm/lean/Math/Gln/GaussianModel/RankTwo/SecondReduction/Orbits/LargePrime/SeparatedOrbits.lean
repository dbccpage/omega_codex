import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.LargePrime.IntegralNumbers

noncomputable section
namespace RankTwoForms.Points.Far
open GaussianFoundations Maass Planes Filter Polynomial Real
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {p : RayPrime} {a b w : Qbar}

theorem size_zpow {z} (f : W.infty.1 z = 0) (x : Qbar) (k : ℤ) : (W.size (x ^ k)).1 z = k * (W.size x).1 z := by
  obtain ⟨n, m⟩ := Motives.Fields.exists_mem_layer x
  let e := algebraMap (Motives.Fields.layer n) Qbar
  obtain ⟨v, h⟩ := (W.wide e).exists_place z
  have t := W.size_nonpos (x := e (2 : ℤ)) (z := z) (by rw [map_intCast]; exact isIntegral_intCast _) f
  rw [W.size_eq, h] at t
  rw [show x = e ⟨x, m⟩ from rfl, ← map_zpow₀, W.size_eq, W.size_eq, h, h]
  cases v with
  | some v => simp only [Logs.logs_apply, Spot.abs, map_zpow₀, log_zpow, mul_assoc]
  | none =>
    rw [(nonpos_of_mul_nonpos_right t (by
      rw [Logs.logs_apply, Spot.abs, NumberField.house_intCast]; exact log_pos (one_lt_pow₀ (by norm_num) Module.finrank_pos.ne'))).antisymm ((W.wide e).div_nonneg _ z)]
    simp

theorem abs_le_of_powers (h : Powers (W.Integral (W.primes.div p)) a) {z} (m : (W.primes.div p).1 z ≠ 0) : W.abs z a ≤ exp 0 := by
  refine (W.abs_le_exp ..).2 fun n => le_of_forall_gt_imp_ge_of_dense fun c l => ?_
  obtain ⟨i, k⟩ := ((h (Width.Linear.short (Q := .N τ))).le z m c l).exists
  have e := (W.abs_le_exp ..).1 k (pow_ne_zero _ n)
  rw [← zpow_natCast, size_zpow (AllFields.eq_zero_of_inf Fact.out m), mul_comm, Int.cast_natCast] at e
  exact le_of_mul_le_mul_right e (Nat.cast_pos.2 (τ.N_pos i))

theorem powers_inv_of_eq (h : Powers (W.Integral (W.primes.div p)) a) (k : Powers (W.Integral (W.primes.div p)) b) (e : a * w + b * (p : ℕ) = 1) :
    w ≠ 0 ∧ Powers (W.Integral (W.primes.div p)) w⁻¹ := by
  have key {z c} (m : (W.primes.div p).1 z ≠ 0) (l : W.abs z w ≤ exp c) : 0 ≤ c := by
    have s : (W.size (p : ℕ)).1 z < 0 := by
      rw [show ((p : ℕ) : Qbar) = (p.rat : ℕ) from rfl, W.size_prime]
      exact mul_neg_of_pos_of_neg (log_pos (mod_cast p.2.one_lt)) (sub_neg.2 ((AllFields.eq_zero_of_inf Fact.out m).trans_lt
        (pos_of_mul_pos_right (((W.primes.div_nonneg p z).lt_of_ne' m).trans_le (primes_div_le p z)) (Nat.cast_nonneg _))))
    have := W.abs_sum_le (z := z) (s := .univ) (x := ![a * w, b * (p : ℕ)]) (c := 1) (d := max c ((W.size (p : ℕ)).1 z))
      (by simpa [one_add_one_eq_two] using add_one_le_exp 1) (Fin.forall_fin_two.2
        ⟨fun _ => (W.abs_mul_le_exp (abs_le_of_powers h m) l).trans (by simp),
          fun _ => (W.abs_mul_le_exp (abs_le_of_powers k m) ((W.abs_le_exp ..).2 fun _ => le_rfl)).trans (by simp)⟩)
    simpa [e, AllFields.eq_zero_of_inf (Fact.out : W.infty ⊓ W.primes.div p = 0) m, s.not_ge] using this
  obtain ⟨z, m⟩ : ∃ z, (W.primes.div p).1 z ≠ 0 := by
    by_contra! n
    exact zero_ne_one ((map_zero _).symm.trans ((Subtype.ext (funext n) : W.primes.div p = 0) ▸ W.primes.divisorDegree_div p))
  refine ⟨fun o => (key (c := -1) m (by simp [o, exp_nonneg])).not_gt (by simp), .of_size fun z m => ?_⟩
  rw [← zpow_neg_one, size_zpow (AllFields.eq_zero_of_inf Fact.out m)]
  simpa using key m ((W.abs_le_exp ..).2 fun _ => le_rfl)

variable [Sheaves L] [Places L] {F : Far W} {a b α β : F.I → Qbar}

theorem Solves.apart (h : F.Solves a α) (k : F.Solves b β) (u : (α - β)⁻¹ ∈ F.integralSequences) (n : ∀ᶠ i in F.𝒰, α i ≠ β i) : F.Apart a b := by
  refine (Integers.Orbits.eventually_forall_of_choice (T := fun _ => FldInt × FldInt) (H := fun _ _ => True)
    (P := fun i j => Distinct (W.Integral (W.primes.div (F.p i))) (a i + intEmb j.1) (b i + intEmb j.2)) fun j _ => ?_).mono fun _ h x y => h (x, y) trivial
  have s := (h.add (.fld fun i => (j i).1)).sub (k.add (.fld fun i => (j i).2))
  filter_upwards [F.mem_integers_iff_eventually_powers_integral.1 s.1, F.mem_integers_iff_eventually_powers_integral.1 s.2, F.mem_integers_iff_eventually_powers_integral.1 u, n] with i x y u n
  refine And.imp_left sub_ne_zero.1 <| powers_inv_of_eq (u.mul ((C_mem_powerRing.1 (C_pow (R := Qbar) ▸ pow_mem x.mem (F.q i - 1 : ℕ))).sub .one)) (u.mul y).neg ?_
  have : ((F.q i : ℕ) : Qbar) ≠ 0 := by simp
  have := sub_ne_zero.2 n
  simp only [Pi.sub_apply, Pi.add_apply, Pi.inv_apply, add_zero, ← F.coe_q]
  rw [← pow_sub_one_mul (F.q i).ne_zero]; field_simp; ring

theorem solves_mul_origin (c : F.I → ℤ) (α : Qbar) : F.Solves (fun i => c i * F.origin α i) fun i => c i * α := (Solves.int c).mul (F.solves_origin α)

theorem apart_origin {c : F.I → ℤ} (h : ∀ᶠ i in F.𝒰, ¬((F.q i : ℕ) : ℤ) ∣ c i) {α β : Qbar} (n : α ≠ β) :
    F.Apart (fun i => c i * F.origin α i) fun i => c i * F.origin β i :=
  (solves_mul_origin c α).apart (solves_mul_origin c β) (by convert mul_mem (F.const_mem (α - β)⁻¹) (F.inv_mem h) using 1; ext; simp [← mul_sub])
    (h.mono fun _ h e => n (mul_left_cancel₀ (Int.cast_ne_zero.2 fun z : c _ = 0 => h (z ▸ dvd_zero _)) e))

theorem apart_multiples {c d : F.I → ℤ} (h : ∀ᶠ i in F.𝒰, ¬((F.q i : ℕ) : ℤ) ∣ c i - d i) {α : Qbar} (n : α ≠ 0) :
    F.Apart (fun i => c i * F.origin α i) fun i => d i * F.origin α i :=
  (solves_mul_origin c α).apart (solves_mul_origin d α) (by convert mul_mem (F.const_mem α⁻¹) (F.inv_mem h) using 1; ext; simp [← sub_mul])
    (h.mono fun _ h e => h (by simp [Int.cast_injective (mul_right_cancel₀ n e)]))

end RankTwoForms.Points.Far
