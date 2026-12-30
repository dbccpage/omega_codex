import Gln.Reciprocity.FontaineMazur.Automorphy.Hecke.Global
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section

open NumberField IsDedekindDomain Filter Finset
open Real (exp log)
open scoped Classical

namespace FontaineMazurTheory.Automorphy.Hecke

variable {K : Type} [Field K] [NumberField K] {n N m : ℕ} {v : Place K} {g r r' : G K n} {e e' : Place K →₀ ℕ} {x : ℝ}

theorem log_q_pos (v : Place K) : 0 < log (RamanujanSelberg.q v) := Real.log_pos (one_lt_q v)

@[simp] theorem logNorm_zero : logNorm (0 : Place K →₀ ℕ) = 0 := Finsupp.sum_zero_index

@[simp] theorem logNorm_single : logNorm (.single v m) = m * log (RamanujanSelberg.q v) := Finsupp.sum_single_index (by simp)

@[simp] theorem logNorm_add (e e' : Place K →₀ ℕ) : logNorm (e + e') = logNorm e + logNorm e' :=
  Finsupp.sum_add_index' (by simp) (by simp [add_mul])

theorem logNorm_nonneg (e : Place K →₀ ℕ) : 0 ≤ logNorm e := sum_nonneg fun v _ => by positivity [log_q_pos v]

theorem exp_logNorm_step : exp (logNorm (.single v m + e)) = RamanujanSelberg.q v ^ m * exp (logNorm e) := by
  simp [Real.exp_add, Real.exp_nat_mul, Real.exp_log (q_pos v)]

@[elab_as_elim] theorem ideal_induction {P : (Place K →₀ ℕ) → Prop} (e : Place K →₀ ℕ) (zero : P 0)
    (step : ∀ v m e, e v = 0 → m ≠ 0 → P e → P (.single v m + e)) : P e :=
  Finsupp.induction e zero fun v m e h => step v m e (by simpa using h)

def ideal (e : Place K →₀ ℕ) : Ideal (𝓞 K) := (e.toMultiset.map (·.asIdeal)).prod

theorem ideal_injective : Function.Injective (ideal (K := K)) := fun e e' h => by
  have factors (e : Place K →₀ ℕ) : UniqueFactorizationMonoid.normalizedFactors (ideal e) = e.toMultiset.map (·.asIdeal) :=
    UniqueFactorizationMonoid.normalizedFactors_prod_of_prime (Multiset.forall_mem_map_iff.2 fun v _ => v.prime)
  exact Multiset.toFinsupp.symm.injective
    (Multiset.map_injective (fun _ _ => HeightOneSpectrum.ext) ((factors e).symm.trans (h ▸ factors e')))

theorem absNorm_ideal (e : Place K →₀ ℕ) : (Ideal.absNorm (ideal e) : ℝ) = exp (logNorm e) := by
  induction e using ideal_induction with
  | zero => simp [ideal]
  | step v m e _ _ ih => rw [exp_logNorm_step, ← ih]; simp [ideal, Multiset.nsmul_singleton, RamanujanSelberg.q]

private theorem finite_ideals (s : ℝ) : {I : Ideal (𝓞 K) | (Ideal.absNorm I : ℝ) ≤ s}.Finite :=
  (Ideal.finite_setOf_absNorm_le ⌊s⌋₊).subset fun _ h => Nat.le_floor h

variable (K) in
def below (x : ℝ) : Finset (Place K →₀ ℕ) := ((finite_ideals (exp x)).preimage ideal_injective.injOn).toFinset

@[simp] theorem mem_below : e ∈ below K x ↔ logNorm e ≤ x := by simp [below, absNorm_ideal]

variable (K) in
theorem exists_card_below_le : ∃ C : ℕ, ∀ x ≥ 0, #(below K x) ≤ exp (C * (x + 1)) := by
  obtain ⟨A, hA⟩ := (NumberField.Ideal.tendsto_norm_le_div_atTop K).isBoundedUnder_le
  obtain ⟨y, hy⟩ := eventually_atTop.1 (Real.tendsto_exp_atTop.eventually ((eventually_map.1 hA).and (eventually_ge_atTop A)))
  obtain ⟨c, hc⟩ := exists_nat_ge y
  refine ⟨2 * (c + 1), fun x hx => ?_⟩
  have c0 : (0 : ℝ) ≤ c := c.cast_nonneg
  obtain ⟨h1, h2⟩ := hy ((c + 1) * (x + 1)) (by nlinarith)
  refine le_trans (Nat.cast_le.2 ?_) (((div_le_iff₀ (Real.exp_pos _)).1 (h1.trans h2)).trans_eq
    (by rw [← Real.exp_add]; push_cast; ring_nf))
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn ideal (fun e he => ?_) ideal_injective.injOn (finite_ideals _)
  change (Ideal.absNorm (ideal e) : ℝ) ≤ _
  rw [absNorm_ideal, Real.exp_le_exp]; nlinarith [mem_below.1 he]

theorem finite_divides (hN : 0 < N) : {v : Place K | Divides v N}.Finite := by
  simpa only [Ideal.dvd_span_singleton] using! Ideal.finite_factors (I := Ideal.span {(N : 𝓞 K)}) (by simpa using hN.ne')

theorem prod_q_le (hN : 0 < N) {S : Finset (Place K)} (hS : ∀ v ∈ S, Divides v N) :
    ∏ v ∈ S, RamanujanSelberg.q v ≤ (N : ℝ) ^ Module.finrank ℚ K := by
  have d : ∏ v ∈ S, v.asIdeal ∣ Ideal.span {(N : 𝓞 K)} := by
    refine prod_dvd_of_coprime (fun v _ w _ h => ?_) fun v hv => Ideal.dvd_span_singleton.2 (hS v hv)
    simp only [Function.onFun]; exact v.isCoprime_of_ne w h
  replace d := map_dvd Ideal.absNorm d
  rw [Ideal.absNorm_span_singleton, ← map_natCast (algebraMap ℤ (𝓞 K)), Algebra.norm_algebraMap, RingOfIntegers.rank,
    map_prod, Int.natAbs_pow, Int.natAbs_natCast] at d
  unfold RamanujanSelberg.q; exact_mod_cast Nat.le_of_dvd (by positivity) d

theorem sum_antidiagonal_step {A : Type} [AddCommMonoid A] (he : e v = 0) (f : (Place K →₀ ℕ) × (Place K →₀ ℕ) → A) :
    ∑ p ∈ antidiagonal (.single v m + e), f p =
      ∑ i ∈ antidiagonal m, ∑ p ∈ antidiagonal e, f (.single v i.1 + p.1, .single v i.2 + p.2) := by
  rw [← sum_product']
  refine sum_nbij' (fun p => ((p.1 v, p.2 v), p.1.erase v, p.2.erase v))
    (fun x => (.single v x.1.1 + x.2.1, .single v x.1.2 + x.2.2)) ?_ ?_ ?_ ?_ ?_ <;>
    simp only [mem_product, HasAntidiagonal.mem_antidiagonal, Finsupp.single_add_erase, implies_true]
  · intro p h; rw [← Finsupp.add_apply, ← Finsupp.erase_add, h]; simp [he]
  · rintro x ⟨rfl, rfl⟩; rw [Finsupp.single_add]; abel
  · rintro x ⟨rfl, rfl⟩; simp only [Finsupp.add_apply, add_eq_zero] at he; simp [he]

theorem card_antidiagonal_le (e : Place K →₀ ℕ) : (#(antidiagonal e) : ℝ) ≤ exp (logNorm e) := by
  induction e using ideal_induction with
  | zero => simp
  | step v m e he _ ih => grw [cast_card, sum_antidiagonal_step he, exp_logNorm_step, ← succ_le_q_pow, ← ih]; simp

theorem prod_step {A : Type} [CommMonoid A] {f : Place K → ℕ → A} (hf : ∀ v, f v 0 = 1) (he : e v = 0) :
    (Finsupp.single v m + e).prod f = f v m * e.prod f := by
  rw [← Finsupp.mul_prod_erase' _ v f hf]; simp [he]

theorem sum_prod_mul_prod {f f' : Place K → ℕ → ℂ} (hf : ∀ v, f v 0 = 1) (hf' : ∀ v, f' v 0 = 1) (e : Place K →₀ ℕ) :
    ∑ p ∈ antidiagonal e, p.1.prod f * p.2.prod f' = e.prod fun v m => ∑ i ∈ antidiagonal m, f v i.1 * f' v i.2 := by
  induction e using ideal_induction with
  | zero => simp
  | step v m e he _ ih =>
    rw [sum_antidiagonal_step he, prod_step (by simp [hf, hf']) he, ← ih, sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun p hp => ?_
    rw [← mem_antidiagonal.1 hp, Finsupp.add_apply, add_eq_zero] at he
    simp only [prod_step hf he.1, prod_step hf' he.2]; ring

def power (b : Place K → ℂ) (e : Place K →₀ ℕ) : ℂ := e.prod fun v m => b v ^ m

theorem power_eq_zero {b : Place K → ℂ} (hb : b v = 0) (he : e v ≠ 0) : power b e = 0 :=
  prod_eq_zero (Finsupp.mem_support_iff.2 he) (by simp [hb, he])

theorem power_add (b : Place K → ℂ) (e e' : Place K →₀ ℕ) : power b (e + e') = power b e * power b e' :=
  Finsupp.prod_add_index' (by simp) (by simp [pow_add])

theorem norm_power_le {b : Place K → ℂ} (hb : ∀ v, ‖b v‖ ≤ 1) (e : Place K →₀ ℕ) : ‖power b e‖ ≤ 1 :=
  (norm_prod ..).trans_le (prod_le_one₀ (fun _ _ => norm_nonneg _) fun v _ => by grw [norm_pow, hb, one_pow])

variable (n) in
def shell (e : Place K →₀ ℕ) : Set (G K n) :=
  {r | infinite r = 1 ∧ ∀ v, component v r ∈ layer v n (e v) ∧ (e v = 0 → component v r = 1)}

theorem one_mem_layer : (1 : Local v n) ∈ layer v n 0 := mem_layer_zero.2 (one_mem _)

theorem one_mem_shell : (1 : G K n) ∈ shell n 0 := by simp [shell, one_mem_layer]

theorem mul_mem_shell (h : r ∈ shell n e) (h' : r' ∈ shell n e') : r * r' ∈ shell n (e + e') := by
  refine ⟨by simp [h.1, h'.1], fun v => ?_⟩
  rw [map_mul, Finsupp.add_apply, add_eq_zero]
  exact ⟨mul_mem_layer (h.2 v).1 (h'.2 v).1, fun z => by simp [(h.2 v).2 z.1, (h'.2 v).2 z.2]⟩

theorem single_mem_shell {y : Local v n} (hy : y ∈ layer v n m) (hm : m ≠ 0) : single v y ∈ shell n (.single v m) :=
  ⟨by simp, fun w => by rcases eq_or_ne w v with rfl | ne <;> simp [component_single_ne, one_mem_layer, *]⟩

theorem degree_of_mem_shell (h : r ∈ shell n e) : degree r = logNorm e := by
  have (v : Place K) := (h.2 v).1.2
  rw [degree_eq_sum h.1 (s := e.support) (by simp [this])]
  simp [this, logNorm, Finsupp.sum]

theorem integral_of_mem_shell (h : r ∈ shell n e) : IsIntegral r.val := fun v => (h.2 v).1.1

theorem away_of_mem_shell (h : r ∈ shell n e) (he : ∀ v, Divides v N → e v = 0) : r ∈ away K n N :=
  ⟨h.1, fun v hv => (h.2 v).2 (he v hv), e.support.eventually_cofinite_notMem.mono fun v hv => (h.2 v).2 (by simpa using hv)⟩

theorem mem_image_rep {y : Local v n} : y ∈ (layerCosets v n m).image rep ↔ y ∈ layer v n m ∧ rep (y : _ ⧸ RamanujanSelberg.KO v n) = y := by
  rw [← mem_layerCosets, mem_image]
  exact ⟨by rintro ⟨c, hc, rfl⟩; simpa, fun h => ⟨_, h⟩⟩

private def IsReps (e : Place K →₀ ℕ) (s : Finset (G K n)) : Prop :=
  ∀ r, r ∈ s ↔ infinite r = 1 ∧ ∀ v, component v r ∈ (layerCosets v n (e v)).image rep

private theorem image_rep_zero : (layerCosets v n 0).image rep = {1} := by simp [layerCosets_zero, rep_of_mem]

private theorem isReps_zero : IsReps (K := K) (n := n) 0 {1} := fun r => by
  simp only [Finsupp.zero_apply, image_rep_zero, mem_singleton]
  exact ⟨by rintro rfl; simp, fun h => ext_components (by simp [h]) (by simp [h])⟩

private theorem IsReps.component {s : Finset (G K n)} (h : IsReps e s) (he : e v = 0) (hr : r ∈ s) : component v r = 1 := by
  simpa only [he, image_rep_zero, mem_singleton] using ((h r).1 hr).2 v

private theorem IsReps.step {s : Finset (G K n)} (h : IsReps e s) (he : e v = 0) :
    IsReps (.single v m + e) ((layerCosets v n m ×ˢ s).image fun p => single v (rep p.1) * p.2) := fun r => by
  rw [mem_image]; constructor
  · rintro ⟨⟨c, r⟩, hp, rfl⟩
    obtain ⟨hc, hr⟩ := mem_product.1 hp
    refine ⟨by simpa using ((h _).1 hr).1, fun w => ?_⟩
    rcases eq_or_ne w v with rfl | ne
    · simpa [-mem_image, he, h.component he hr] using mem_image_of_mem rep hc
    · simpa [-mem_image, ne, component_single_ne] using ((h _).1 hr).2 w
  · obtain ⟨y, r, one, rfl⟩ := exists_single_mul v r
    rintro ⟨inf, mem⟩
    obtain ⟨c, hc, rfl⟩ : ∃ c ∈ layerCosets v n m, rep c = y := by simpa [he, one] using mem v
    refine ⟨(c, r), mem_product.2 ⟨hc, (h _).2 ⟨by simpa using inf, fun w => ?_⟩⟩, rfl⟩
    rcases eq_or_ne w v with rfl | ne
    · simp [he, image_rep_zero, one]
    · simpa [-mem_image, ne, component_single_ne] using mem w

private theorem exists_isReps (n : ℕ) (e : Place K →₀ ℕ) : ∃ s : Finset (G K n), IsReps e s :=
  ideal_induction e ⟨_, isReps_zero⟩ fun _ _ _ he _ ⟨_, h⟩ => ⟨_, h.step he⟩

variable (n) in
def cosetsOf (e : Place K →₀ ℕ) : Finset (G K n) := (exists_isReps n e).choose

private theorem isReps (e : Place K →₀ ℕ) : IsReps e (cosetsOf n e) := (exists_isReps n e).choose_spec

private theorem IsReps.eq {s : Finset (G K n)} (h : IsReps e s) : cosetsOf n e = s := ext fun r => (isReps e r).trans (h r).symm

theorem shell_of_mem_cosetsOf (h : r ∈ cosetsOf n e) : r ∈ shell n e :=
  have H := (isReps e r).1 h
  ⟨H.1, fun v => ⟨(mem_image_rep.1 (H.2 v)).1, fun he => (isReps e).component he h⟩⟩

theorem mem_cosets : r ∈ cosets K n ↔ ∃ e, r ∈ cosetsOf n e := by
  simp only [isReps _ r, mem_image_rep, cosets, Set.mem_setOf, displacement_eq_zero]
  refine ⟨fun ⟨int, inf, h⟩ => ?_, fun ⟨e, inf, h⟩ => ⟨fun v => (h v).1.1, inf, fun v => (h v).2⟩⟩
  choose e he using fun v => exists_mem_layer (g := component v r) (int v)
  exact ⟨.ofSupportFinite e (eventually_cofinite.1 ((eventually_component_mem r).mono fun v hv =>
    mod_cast (he v).2.symm.trans (mem_maximalCompact_iff_order_eq_zero.1 hv).2)), inf, fun v => ⟨he v, h v⟩⟩

variable (n) in
def sublattices (e : Place K →₀ ℕ) : Alg (G K n) :=
  (exp (-((n : ℝ) - 1) / 2 * logNorm e) : ℂ) • ∑ r ∈ cosetsOf n e, point r

@[simp] theorem sublattices_zero : sublattices (K := K) n 0 = 1 := by simp [sublattices, isReps_zero.eq]

theorem complete_eq : complete v n m = (exp (-((n : ℝ) - 1) / 2 * (m * log (RamanujanSelberg.q v))) : ℂ) • ∑ c ∈ layerCosets v n m, point (rep c) := by
  rcases n with _ | n
  · rcases eq_or_ne m 0 with rfl | hm <;> simp [complete, sum_layerCosets, *]
  rw [complete, root_eq_exp, ← Complex.ofReal_pow, ← Complex.ofReal_inv, ← Real.exp_nat_mul, ← Real.exp_neg]
  congr 3; push_cast; ring

theorem sublattices_step (he : e v = 0) :
    sublattices n (.single v m + e) = push (single v) (complete v n m) * sublattices n e := by
  rw [sublattices, sublattices, complete_eq, map_smul, smul_mul_smul_comm, ((isReps e).step he).eq, sum_image, sum_product,
    map_sum, sum_mul_sum]
  · simp only [logNorm_add, logNorm_single, mul_add, Real.exp_add, Complex.ofReal_mul, map_mul, push_point]
  rintro ⟨c, r⟩ h ⟨c', r'⟩ h' eq
  have := congrArg (fun g => (component v g : _ ⧸ RamanujanSelberg.KO v n)) eq
  simp only [map_mul, (isReps e).component he (mem_product.1 h).2, (isReps e).component he (mem_product.1 h').2, mul_one,
    component_single, mk_rep] at this
  subst this
  exact congrArg _ (mul_left_cancel eq)

theorem sublattices_single : sublattices n (.single v m) = push (single v) (complete v n m) := by
  simpa using sublattices_step (n := n) (v := v) (m := m) (e := 0) rfl

theorem sublattices_add (h : ∀ v, e v = 0 ∨ e' v = 0) : sublattices n (e + e') = sublattices n e * sublattices n e' := by
  induction e using ideal_induction with
  | zero => simp
  | step v m e he hm ih =>
    rw [add_assoc, sublattices_step (by simpa [he, hm] using h v), sublattices_step he,
      ih fun w => (h w).imp_left Nat.eq_zero_of_add_eq_zero_left, mul_assoc]

theorem sublattices_mem (h : ∀ v, Divides v N → e v = 0) : sublattices n e ∈ algebra K n N := by
  induction e using ideal_induction with
  | zero => simp
  | step v m e he hm ih =>
    rw [sublattices_step he]
    exact mul_mem (push_mem_algebra (by simpa [hm] using h v) complete_mem) (ih fun w hw => Nat.eq_zero_of_add_eq_zero_left (h w hw))

theorem hasMass_sublattices (e : Place K →₀ ℕ) : HasMass (shell n e) (exp (logNorm e) ^ (2 * n)) (sublattices n e) := by
  induction e using ideal_induction with
  | zero => simpa using HasMass.one one_mem_shell
  | step v m e he hm ih =>
    rw [sublattices_step he, exp_logNorm_step, mul_pow]
    exact (hasMass_complete.push (single v) fun _ h => single_mem_shell h hm).mul ih fun _ h _ => mul_mem_shell h

@[simp] theorem coeff_zero_eulerSeries {ι : Type} [Fintype ι] (z : ι → ℂ) : PowerSeries.constantCoeff (eulerSeries z) = 1 := by
  simp [eulerSeries]

theorem coefficient_eq {ι : Type} [Fintype ι] (a : Place K → ι → ℂ) (e : Place K →₀ ℕ) :
    coefficient a e = e.prod fun v m => PowerSeries.coeff m (eulerSeries (a v)) := rfl

theorem act_sublattices {β : Place K → Fin n → ℂ} {F : G K n → ℂ} (h : ∀ v, e v ≠ 0 → IsEigenAt v (β v) F) :
    act (sublattices n e) F = coefficient β e • F := by
  rw [coefficient_eq]
  induction e using ideal_induction with
  | zero => simp
  | step v m e he hm ih =>
    rw [sublattices_step he, map_mul, Module.End.mul_apply, ih fun w hw => h w (by simp [hw]), map_smul,
      (h v (by simp [hm])).act_complete, prod_step (by simp) he, smul_smul, mul_comm]

end FontaineMazurTheory.Automorphy.Hecke
