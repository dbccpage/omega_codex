import Gln.GaussianModel.RankTwo.Planes.Matrices.AdmissibleNumbers

noncomputable section
open GaussianFoundations Maass Filter NumberField IsDedekindDomain Module Real
open GaussianFoundations.Motives (Qbar)
open GaussianFoundations.Motives.Fields (layer layer_mono exists_mem_layer)
open GaussianFoundations.Motives.Fields.NumberFieldEmbedding (under weight)
open GaussianFoundations.Theta (ratPrimes)
variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]

namespace RankTwoForms.Planes.Logs

theorem abs_pos (v : Spot K) {y : K} (n : y ≠ 0) : 0 < v.abs y := by
  obtain _ | p := v
  exacts [pow_pos (norm_pos_iff.2 ((map_ne_zero _).2 n)) _, AbsoluteValue.pos _ n]

def logs (y : K) : Spot K →₀ ℝ := .ofSupportFinite (fun v => log (v.abs y)) <| by
  obtain rfl | n := eq_or_ne y 0
  · simp
  refine ((((FinitePlace.hasFiniteMulSupport n).preimage FinitePlace.equivHeightOneSpectrum.symm.injective.injOn).image some).insert none).subset ?_
  rintro (_ | p) h
  · simp
  refine .inr ⟨p, fun e => h ?_, rfl⟩
  simp only [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding] at e
  simp [Spot.abs, e]

@[simp] theorem logs_apply (y : K) (v) : logs y v = log (v.abs y) := rfl

theorem logs_map (f : K →+* F) (y) : logs (f y) = Adic.liftSize f (logs y) := by
  ext v : 1
  let _ := f.toAlgebra
  obtain ⟨k, e, l⟩ : ∃ k, weight v = weight (v.map (under f)) * k ∧ v.abs (f y) = Spot.abs (v.map (under f)) y ^ k := by
    obtain _ | w := v
    · refine ⟨finrank K F, (finrank_mul_finrank ℚ K F).symm, ?_⟩
      simp only [Option.map, Spot.abs, ← pow_mul, finrank_mul_finrank]
      exact congrArg (· ^ _) (le_antisymm ((canonicalEmbedding.norm_le_iff ..).2 fun σ => norm_embedding_le_house y (σ.comp f))
        ((canonicalEmbedding.norm_le_iff ..).2 fun σ => (congrArg _ (ComplexEmbedding.lift_algebraMap_apply (K := F) σ y)).ge.trans (norm_embedding_le_house ..)))
    have : w.asIdeal.LiesOver (under f w).asIdeal := ⟨rfl⟩
    refine ⟨_, Motives.Fields.NumberFieldEmbedding.weight_tower (under f w) w, ?_⟩
    simpa only [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding] using! FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap (under f w) w y
  simp [Adic.liftSize_apply, e, l, (Adic.weight_cast_pos _).ne']

theorem logs_le {y : K} (h : IsIntegral ℤ y) : logs y ≤ .single none (finrank ℚ K * log (house y))
  | none => by simp [Spot.abs]
  | some p => by
    simpa using log_nonpos (Spot.abs_nonneg (some p) y) (by simpa [Spot.abs, FinitePlace.norm_embedding] using! FinitePlace.norm_le_one K p (⟨_, h⟩ : 𝓞 K))

theorem abs_rat (y : ℚ) : Spot.abs none y = |(y : ℝ)| := by
  simp [Spot.abs, house, show canonicalEmbedding ℚ y = fun _ => (y : ℂ) from funext fun σ => eq_ratCast σ y]

theorem logs_mul {x y : ℚ} (h : x ≠ 0) (h' : y ≠ 0) : logs (x * y) = logs x + logs y := Finsupp.ext fun v => by
  simp only [logs_apply, Finsupp.add_apply, ← log_mul (abs_pos v h).ne' (abs_pos v h').ne']
  cases v
  · simp only [abs_rat, Rat.cast_mul, abs_mul]
  · simp [Spot.abs]

theorem logs_prime (p : Nat.Primes) : logs ((p : ℕ) : ℚ) = .single none (log p) - .single (some (ratPrimes p).1) (log p) := by
  have one (v : HeightOneSpectrum (𝓞 ℚ)) (n : v ≠ (ratPrimes p).1) : Spot.abs (some v) ((p : ℕ) : ℚ) = 1 := by
    have := Motives.Fields.NumberFieldEmbedding.under_rat (p := p) (𝔭 := v)
    rw [Subsingleton.elim (Rat.castHom ℚ) (.id ℚ)] at this
    simpa only [FinitePlace.norm_embedding] using! (FinitePlace.norm_eq_one_iff_notMem ℚ v (p.1 : 𝓞 ℚ)).2 (mt this.2 n)
  ext v : 1
  obtain _ | v := v
  · simp [abs_rat]
  obtain rfl | n := eq_or_ne v (ratPrimes p).1
  · have h := FinitePlace.prod_eq_inv_abs_norm (x := ((p : ℕ) : ℚ)) (mod_cast p.2.ne_zero)
    rw [← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm] at h
    simp only [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding] at h
    simp [(finprod_eq_single _ _ one).symm.trans h]
  · simp [one v n, n]

theorem logs_rat (c : ℚ) (p : Nat.Primes) : logs c (some (ratPrimes p).1) = -(padicValRat p c * log p) := by
  have := Fact.mk p.2
  have nat (n : ℕ) : logs (n : ℚ) (some (ratPrimes p).1) = -(padicValNat p n * log p) := by
    induction n using Nat.recOnMul with
    | zero | one => simp
    | prime q h =>
      obtain ⟨q, rfl⟩ : ∃ r : Nat.Primes, (r : ℕ) = q := ⟨⟨q, h⟩, rfl⟩
      have := Fact.mk q.2
      obtain rfl | n := eq_or_ne p q
      · simp [logs_prime, -logs_apply]
      · simp [logs_prime, -logs_apply, padicValNat_primes (Nat.Primes.coe_nat_injective.ne n), Subtype.val_injective.ne (ratPrimes.injective.ne n)]
    | mul a b h h' =>
      by_cases! z : a = 0 ∨ b = 0
      · simp [mul_eq_zero.2 z]
      · rw [Nat.cast_mul, logs_mul (mod_cast z.1) (mod_cast z.2), Finsupp.add_apply, h, h', padicValNat.mul z.1 z.2]; push_cast; ring
  obtain rfl | n := eq_or_ne c 0
  · simp
  have e := DFunLike.congr_fun (logs_mul n (y := c.den) (by simp)) (some (ratPrimes p).1)
  rw [Rat.mul_den_eq_num, show logs (c.num : ℚ) = logs (c.num.natAbs : ℚ) by ext v : 1; rcases abs_choice (c.num : ℚ) with h | h <;> simp [h],
    Finsupp.add_apply, nat, nat] at e
  simp only [padicValRat_def, padicValInt, Int.cast_sub, Int.cast_natCast]; linarith

end RankTwoForms.Planes.Logs

namespace Maass.AllFields
open RankTwoForms.Planes Logs
variable {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) (e : K →+* Qbar) (z : (Degrees.divisors L).P) (x y : Qbar)

theorem divisor_liftSize (f : F →+* K) (D) : (W.wide e).divisor (Adic.liftSize f D) = (W.wide (e.comp f)).divisor D := by
  rw [← W.restrict_wide, Wide.restrict_divisor]

theorem size_eq (y : K) : W.size (e y) = (W.wide e).divisor (logs y) := by
  obtain ⟨F, _, _, e', y', E, k, l, h⟩ : ∃ (F : Type) (_ : Field F) (_ : NumberField F) (e' : F →+* Qbar) (y' : F) (E : Spot F →₀ ℝ),
      e' y' = e y ∧ (∀ v, E v = log (Spot.abs v y')) ∧ (W.wide e').divisor E = W.size (e y) := 
    Classical.epsilon_spec (p := fun D => ∃ (F : Type) (_ : Field F) (_ : NumberField F) (e' : F →+* Qbar) (y' : F) (E : Spot F →₀ ℝ),
      e' y' = e y ∧ (∀ v, E v = log (Spot.abs v y')) ∧ (W.wide e').divisor E = D) ⟨_, K, _, _, e, y, logs y, rfl, fun _ => rfl, rfl⟩
  obtain rfl : E = logs y' := Finsupp.ext l
  obtain ⟨n, ⟨f, rfl⟩, f', rfl⟩ := ((Adm.eventually_layer e).and (Adm.eventually_layer e')).exists
  rw [← h, ← divisor_liftSize, ← divisor_liftSize, ← logs_map, ← logs_map, (algebraMap (layer n) Qbar).injective k]

theorem infty_nonneg : 0 ≤ W.infty := W.rat.div_nonneg _

@[simp] theorem degree_infty : ddeg W.infty = 1 := (W.rat.divisorDegree_div _).trans W.unit_rat

theorem infty_eq : W.infty = (finrank ℚ K : ℝ) • (W.wide e).div none := by
  have := W.sum_part e (Rat.castHom K) none
  rw [show Adic.placesAbove₂ _ _ = {none} by ext v : 1; simp, Subsingleton.elim (e.comp _) (Rat.castHom _)] at this
  simpa [part, weight] using! this.symm

theorem infty_inf_div (p) : W.infty ⊓ W.splitting.div p = 0 := W.rat.div_inf (by simp)

theorem size_le_house {y : K} (h : IsIntegral ℤ y) : W.size (e y) ≤ log (house y) • W.infty := by
  simpa [size_eq, W.infty_eq e, smul_smul, mul_comm, -Finsupp.single_mul] using (W.wide e).divisor_mono (logs_le h)

theorem size_int_le (c : ℤ) : W.size c ≤ Real.log |c| • W.infty := by simpa using W.size_le_house (Rat.castHom _) (y := c) (isIntegral_intCast _)

theorem size_rat (c : ℚ) : W.size c = W.rat.divisor (logs c) := W.size_eq (Rat.castHom _) c

@[simp] theorem size_one : W.size 1 = 0 := by simpa [show logs (1 : ℚ) = 0 from Finsupp.ext (by simp)] using W.size_rat 1

@[simp] theorem size_zero : W.size 0 = 0 := by simpa [show logs (0 : ℚ) = 0 from Finsupp.ext (by simp)] using W.size_rat 0

theorem size_rat_mul {a b : ℚ} (h : a ≠ 0) (h' : b ≠ 0) : W.size (a * b) = W.size a + W.size b := by
  rw [← Rat.cast_mul]; simp only [size_rat, logs_mul h h', map_add]

theorem size_rat_inv (c : ℚ) : W.size (c : Qbar)⁻¹ = -W.size c := by
  obtain rfl | n := eq_or_ne c 0
  · simp
  · simpa [n, eq_neg_iff_add_eq_zero] using (W.size_rat_mul (inv_ne_zero n) n).symm

theorem size_prime (p : Nat.Primes) : W.size (p : ℕ) = Real.log p • (W.infty - W.splitting.div p) := by
  simpa [logs_prime, smul_sub, infty] using W.size_rat (p : ℕ)

theorem size_rat_eq (c : ℚ) {S : Finset Nat.Primes} (h : ∀ p ∉ S, padicValRat p c = 0) :
    W.size c = log |(c : ℝ)| • W.infty - ∑ p ∈ S, (padicValRat p c * log p) • W.splitting.div p := by
  classical
  suffices logs c = .single none (log |(c : ℝ)|) - ∑ p ∈ S, .single (some (ratPrimes p).1) (padicValRat p c * log p) by
    simp [size_rat, this, infty, -Finsupp.single_mul]
  ext v : 1
  obtain _ | v := v
  · simp [abs_rat]
  obtain ⟨p, rfl⟩ : ∃ p, (ratPrimes p).1 = v := ⟨Rat.HeightOneSpectrum.primesEquiv v, Equiv.symm_apply_apply ..⟩
  rw [logs_rat]
  by_cases m : p ∈ S <;> simp [Finsupp.single_apply, Subtype.val_inj, -Finsupp.single_mul, m, h]

theorem degree_size_nat (n : ℕ) : ddeg (W.size n) = 0 := by
  induction n using Nat.recOnMul with
  | zero | one => simp
  | prime p h => simp [W.size_prime ⟨p, h⟩, W.splitting.divisorDegree_div ⟨p, h⟩]
  | mul a b h h' =>
    by_cases! z : a = 0 ∨ b = 0
    · simp [mul_eq_zero.2 z]
    · simpa [h, h'] using congrArg ddeg (W.size_rat_mul (a := a) (b := b) (mod_cast z.1) (mod_cast z.2))

theorem degree_size_rat_le (c : ℚ) : ddeg (W.size c ⊔ 0) ≤ Real.log (max |c.num| c.den) := by
  obtain rfl | n := eq_or_ne c 0
  · simp
  have le (k : ℤ) (n : k ≠ 0) (l : |(k : ℝ)| ≤ max |(c.num : ℝ)| c.den) : W.size k ≤ log (max |(c.num : ℝ)| c.den) • W.infty :=
    (W.size_int_le k).trans fun z => mul_le_mul_of_nonneg_right (log_le_log (by simpa) (by simpa using l)) (W.infty_nonneg z)
  have e := W.size_rat_mul n (b := c.den) (by simp)
  rw [← Rat.cast_mul, Rat.mul_den_eq_num, Rat.cast_intCast, Rat.cast_natCast] at e
  have : W.size c ⊔ 0 ≤ log (max |(c.num : ℝ)| c.den) • W.infty - W.size c.den :=
    sup_le (le_sub_iff_add_le.2 (e ▸ le _ (by simpa) (by simp))) (by simpa using le c.den (by simp) (by simp))
  simpa [degree_size_nat] using divisor_degree_mono this

theorem abs_nonneg : 0 ≤ W.abs z x := by unfold abs; positivity
@[simp] theorem abs_zero : W.abs z 0 = 0 := by simp [abs]
@[simp] theorem abs_one : W.abs z 1 = 1 := by simp [abs]
theorem abs_le_exp {c} : W.abs z x ≤ exp c ↔ (x ≠ 0 → (W.size x).1 z ≤ c) := by unfold abs; split <;> simp [*, exp_nonneg]

variable {W e z} in
theorem divisor_apply {v} (h : ((W.wide e).div v).1 z ≠ 0) (D) : ((W.wide e).divisor D).1 z = D v * ((W.wide e).div v).1 z := by
  obtain ⟨w, k⟩ := (W.wide e).exists_place z
  obtain rfl : v = w := by_contra fun n => h (by simpa [n] using k (.single v 1))
  exact k D

theorem abs_le_of_logs {y : K} {D : Spot K →₀ ℝ} (h : ∀ v, ((W.wide e).div v).1 z ≠ 0 → v.abs y ≤ exp (D v)) :
    W.abs z (e y) ≤ exp (((W.wide e).divisor D).1 z) := by
  obtain ⟨v, k⟩ := (W.wide e).exists_place z
  rw [abs_le_exp, size_eq, k, k, map_ne_zero]
  by_cases t : ((W.wide e).div v).1 z = 0
  · simp [t]
  · exact fun n => mul_le_mul_of_nonneg_right ((log_le_iff_le_exp (Logs.abs_pos v n)).2 (h v t)) ((W.wide e).div_nonneg v z)

variable {W e z} in
theorem abs_le_iff {v} (h : ((W.wide e).div v).1 z ≠ 0) {y : K} {c} : W.abs z (e y) ≤ exp c ↔ v.abs y ≤ exp (c / ((W.wide e).div v).1 z) := by
  obtain rfl | n := eq_or_ne y 0
  · simp [exp_nonneg]
  rw [abs_le_exp, size_eq, divisor_apply h, ← log_le_iff_le_exp (Logs.abs_pos v n), le_div_iff₀ (((W.wide e).div_nonneg v z).lt_of_ne' h)]
  simp [n]

private theorem exists_pair : ∃ (n : ℕ) (a b : layer n), algebraMap _ Qbar a = x ∧ algebraMap _ Qbar b = y :=
  let ⟨m, a⟩ := exists_mem_layer x; let ⟨n, b⟩ := exists_mem_layer y
  ⟨max m n, ⟨x, layer_mono le_sup_left a⟩, ⟨y, layer_mono le_sup_right b⟩, rfl, rfl⟩

@[simp] theorem size_neg : W.size (-x) = W.size x := by
  obtain ⟨n, a, -, rfl, -⟩ := exists_pair x 0
  rw [← map_neg, size_eq, size_eq]; exact congrArg _ (Finsupp.ext (by simp))

@[simp] theorem abs_neg : W.abs z (-x) = W.abs z x := by classical simp [abs]

variable {x y} in
theorem size_mul_le (h : x ≠ 0) (h' : y ≠ 0) : W.size (x * y) ≤ W.size x + W.size y := by
  obtain ⟨n, a, b, rfl, rfl⟩ := exists_pair x y
  rw [map_ne_zero] at h h'
  rw [← map_mul, size_eq, size_eq, size_eq, ← map_add]
  exact Wide.divisor_mono _ fun v => (log_le_log (Logs.abs_pos v (mul_ne_zero h h')) (v.abs_mul_le a b)).trans_eq (log_mul (Logs.abs_pos v h).ne' (Logs.abs_pos v h').ne')

theorem abs_mul_le : W.abs z (x * y) ≤ W.abs z x * W.abs z y := by
  by_cases! h : x = 0 ∨ y = 0
  · rcases h with rfl | rfl <;> simp
  · simpa [abs, h, ← exp_add] using W.size_mul_le h.1 h.2 z

variable {W z x y} in
theorem abs_mul_le_exp {a b} (h : W.abs z x ≤ exp a) (h' : W.abs z y ≤ exp b) : W.abs z (x * y) ≤ exp (a + b) :=
  exp_add a b ▸ (W.abs_mul_le z x y).trans (mul_le_mul h h' (W.abs_nonneg ..) (exp_nonneg _))

theorem abs_pow_le : ∀ n : ℕ, W.abs z (x ^ n) ≤ exp (n * (W.size x).1 z)
  | 0 => by simp
  | n + 1 => by simpa [pow_succ, add_mul] using abs_mul_le_exp (abs_pow_le n) ((W.abs_le_exp z x).2 fun _ => le_rfl)

theorem abs_sum_le {α : Type} {s : Finset α} {x : α → Qbar} {c d : ℝ} (l : s.card ≤ exp c) (h : ∀ a ∈ s, W.abs z (x a) ≤ exp d) :
    W.abs z (∑ a ∈ s, x a) ≤ exp (W.infty.1 z * c + d) := by
  obtain ⟨n, m⟩ := (s.eventually_all.2 fun a _ => let ⟨n, h⟩ := exists_mem_layer (x a); (eventually_ge_atTop n).mono fun _ l => layer_mono l h).exists
  let e := algebraMap (layer n) Qbar
  choose! y k using fun a h => (⟨⟨_, m a h⟩, rfl⟩ : ∃ y, e y = x a)
  replace h a m := k a m ▸ h a m
  rw [← Finset.sum_congr rfl k, ← map_sum]
  obtain ⟨v, p⟩ := (W.wide e).exists_place z
  rw [show W.infty = (W.wide e).divisor (.single none (finrank ℚ (layer n))) by simp [W.infty_eq e], p]
  by_cases t : ((W.wide e).div v).1 z = 0
  · simp only [abs_le_exp, size_eq, p, t, mul_zero, zero_mul, zero_add, map_ne_zero] at h ⊢
    exact fun n => let ⟨a, m, n⟩ := Finset.exists_ne_zero_of_sum_ne_zero n; h a m n
  · simp only [abs_le_iff t] at h ⊢
    exact (v.abs_sum_le s y l h).trans_eq (congrArg _ (by field))

theorem size_nonpos (h : IsIntegral ℤ x) (f : W.infty.1 z = 0) : (W.size x).1 z ≤ 0 := by
  obtain ⟨n, a, -, rfl, -⟩ := exists_pair x 0
  simpa [f] using W.size_le_house (algebraMap _ Qbar) ((isIntegral_algHom_iff (algebraMap (layer n) Qbar).toIntAlgHom (RingHom.injective _)).1 h) z

theorem exists_rat_le (D) : ∃ E, W.rat.divisor E ≤ (W.wide e).divisor D := by
  induction D using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add _ _ h h' => obtain ⟨⟨E, h⟩, E', h'⟩ := And.intro h h'; exact ⟨E + E', by simpa using add_le_add h h'⟩
  | single v c =>
    let u := v.map (under (Rat.castHom K))
    have p := Adic.weight_cast_pos u; have q := Adic.weight_cast_pos v
    refine ⟨-.single u (weight u / weight v * |c|), ?_⟩
    rw [rat, Subsingleton.elim (Rat.castHom Qbar) (e.comp (Rat.castHom K)), ← divisor_liftSize]
    refine Wide.divisor_mono _ fun w => ?_
    rw [Adic.liftSize_apply, Finsupp.neg_apply, mul_neg]
    obtain rfl | n := eq_or_ne w v
    · change -(_ / (weight u : ℝ) * Finsupp.single u _ u) ≤ _
      simp only [Finsupp.single_eq_same]; field_simp; exact neg_abs_le c
    · rw [Finsupp.single_eq_of_ne n, neg_nonpos]; exact mul_nonneg (by positivity) (Finsupp.single_nonneg.2 (by positivity) _)

theorem size_map {L' : Lin} [World L'] (φ : Ext L L') : (W.map φ).size x = φ.div (W.size x) := by
  obtain ⟨n, a, -, rfl, -⟩ := exists_pair x 0
  rw [size_eq, size_eq]; exact Wide.map_divisor ..

end Maass.AllFields
