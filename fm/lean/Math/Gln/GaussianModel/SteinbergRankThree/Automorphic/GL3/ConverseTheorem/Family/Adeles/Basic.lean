import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Adeles.Defs

noncomputable section
namespace AutomorphicGLn.Family
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Converse NumberField IsDedekindDomain MeasureTheory Filter Topology
namespace RingAux end RingAux
open RingAux

variable {k : Type} [Field k] [NumberField k]
  {x y : Adele k} {q q' : ℕ} {v w : Place k}

theorem IsInt.add (h : IsInt x) (h' : IsInt y) : IsInt (x + y) := (intAdeles k).add_mem h h'
theorem IsInt.sub (h : IsInt x) (h' : IsInt y) : IsInt (x - y) := (intAdeles k).sub_mem h h'
theorem IsInt.neg (h : IsInt x) : IsInt (-x) := (intAdeles k).neg_mem h
theorem IsInt.mul (h : IsInt x) (h' : IsInt y) : IsInt (x * y) := (intAdeles k).mul_mem h h'
theorem IsInt.sum {ι : Type*} {s : Finset ι} {f : ι → Adele k} (h : ∀ i ∈ s, IsInt (f i)) : IsInt (∑ i ∈ s, f i) :=
  (intAdeles k).sum_mem h
theorem IsInt.prod {ι : Type*} {s : Finset ι} {f : ι → Adele k} (h : ∀ i ∈ s, IsInt (f i)) : IsInt (∏ i ∈ s, f i) :=
  (intAdeles k).prod_mem h
@[simp] theorem isInt_zero : IsInt (0 : Adele k) := (intAdeles k).zero_mem
@[simp] theorem isInt_one : IsInt (1 : Adele k) := (intAdeles k).one_mem
@[simp] theorem isInt_natCast (q : ℕ) : IsInt (q : Adele k) := natCast_mem (intAdeles k) q
@[simp] theorem isInt_intCast (q : ℤ) : IsInt (q : Adele k) := intCast_mem (intAdeles k) q
theorem IsMul.isInt (h : IsMul q x) : IsInt x := fun v => (h v).trans (isInt_natCast q v)
theorem IsMul.add (h : IsMul q x) (h' : IsMul q y) : IsMul q (x + y) := fun v => Valued.v.map_add_le (h v) (h' v)
theorem IsMul.sub (h : IsMul q x) (h' : IsMul q y) : IsMul q (x - y) := fun v => Valued.v.map_sub_le (h v) (h' v)
theorem IsMul.neg (h : IsMul q x) : IsMul q (-x) := fun v => (Valued.v.map_neg _).trans_le (h v)
theorem IsMul.mul_right (h : IsMul q x) (h' : IsInt y) : IsMul q (x * y) := fun v =>
  (Valued.v.map_mul _ _).trans_le (mul_le_of_le_of_le_one (h v) (h' v))
theorem IsMul.mul_left (h : IsMul q x) (h' : IsInt y) : IsMul q (y * x) := mul_comm x y ▸ h.mul_right h'
theorem IsMul.mul (h : IsMul q x) (h' : IsMul q' y) : IsMul (q * q') (x * y) := fun v => by
  simpa using mul_le_mul' (h v) (h' v)
@[simp] theorem isMul_zero (q : ℕ) : IsMul q (0 : Adele k) := fun v => by simp
@[simp] theorem isMul_self (q : ℕ) : IsMul q (q : Adele k) := fun _ => le_rfl
theorem IsMul.of_dvd (h : IsMul q x) (h' : q' ∣ q) : IsMul q' x := fun v => (h v).trans <| by
  obtain ⟨c, rfl⟩ := h'
  rw [Nat.cast_mul]; exact (isMul_self q').mul_right (isInt_natCast c) v
theorem IsMul.sum {ι : Type*} {s : Finset ι} {f : ι → Adele k} (h : ∀ i ∈ s, IsMul q (f i)) : IsMul q (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => IsMul.add) (isMul_zero q) h
@[simp] theorem isMul_one_iff : IsMul 1 x ↔ IsInt x := by simp [IsMul, IsInt]
theorem isInt_iff_divides : IsInt x ↔ ∀ v, Divides v 0 x := by simp [IsInt, Divides]

theorem val_principal (a : k) (v : Place k) : Valued.v ((principal k a).2 v) = v.valuation k a :=
  v.valuedAdicCompletion_eq_valuation' a

theorem RingAux.isInt_principal (b : 𝓞 k) : IsInt (principal k b) := fun v => (val_principal _ v).trans_le (v.valuation_le_one b)

theorem isInt_principal_iff {a : k} : IsInt (principal k a) ↔ ∃ b : 𝓞 k, (b : k) = a :=
  ⟨fun h => HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 k) k a fun v => val_principal a v ▸ h v,
    fun ⟨b, h⟩ => h ▸ isInt_principal b⟩

theorem isInt_ratCast_iff {a : ℚ} : IsInt (principal k a) ↔ ∃ b : ℤ, (b : ℚ) = a := by
  refine ⟨fun h => ?_, by rintro ⟨b, rfl⟩; simp⟩
  obtain ⟨b, hb⟩ := isInt_principal_iff.1 h
  have : IsIntegral ℤ (algebraMap ℚ k a) := by rw [eq_ratCast, ← hb]; exact b.2
  exact IsIntegrallyClosed.isIntegral_iff.1 ((isIntegral_algHom_iff (algebraMap ℚ k).toIntAlgHom (algebraMap ℚ k).injective).1 this)

theorem natCast_mem_iff : (q : 𝓞 k) ∈ v.asIdeal ↔ below v ∣ q := by
  refine ⟨fun h => Int.natCast_dvd_natCast.1 ?_, ?_⟩
  · exact Weights.Field.dvd_of_mem v.isPrime (prime_below v) (Weights.Field.below_mem v) (by simpa using h)
  · rintro ⟨c, rfl⟩
    rw [Nat.cast_mul]; exact Ideal.mul_mem_right _ _ (Weights.Field.below_mem v)

theorem RingAux.val_principal_int (a : 𝓞 k) (v : Place k) : Valued.v ((principal k a).2 v) = v.intValuation a :=
  (val_principal _ v).trans (v.valuation_of_algebraMap a)

theorem RingAux.natCast_eq_principal (q : ℕ) : (q : Adele k) = principal k (q : 𝓞 k) := by simp

theorem val_natCast_lt_one_iff : Valued.v ((q : Adele k).2 v) < 1 ↔ below v ∣ q := by
  rw [natCast_eq_principal, val_principal_int, v.intValuation_lt_one_iff_mem, natCast_mem_iff]

theorem val_natCast_eq_one_iff : Valued.v ((q : Adele k).2 v) = 1 ↔ ¬below v ∣ q := by
  rw [← val_natCast_lt_one_iff, (isInt_natCast q v).not_lt_iff_eq]

theorem val_natCast_ne_zero (hq : q ≠ 0) (v : Place k) : Valued.v ((q : Adele k).2 v) ≠ 0 := by
  rw [← map_natCast (principal k), val_principal]; simpa using hq

theorem RingAux.isMul_natCast_mul_iff (hq : q ≠ 0) : IsMul (q * q') ((q : Adele k) * x) ↔ IsMul q' x :=
  forall_congr' fun v => by
    simp only [Nat.cast_mul, Prod.snd_mul, fin_mul_apply, map_mul]
    exact mul_le_mul_iff_of_pos_left (zero_lt_iff.2 (val_natCast_ne_zero hq v))

theorem RingAux.natCast_mul_principal_inv (hq : q ≠ 0) : (q : Adele k) * principal k (q : k)⁻¹ = 1 := by
  rw [← map_natCast (principal k), ← map_mul, mul_inv_cancel₀ (by simpa), map_one]

theorem isMul_iff_exists (hq : q ≠ 0) : IsMul q x ↔ ∃ y : Adele k, IsInt y ∧ x = q * y := by
  refine ⟨fun h => ?_, fun ⟨y, h, e⟩ => e ▸ (isMul_self q).mul_right h⟩
  have e : x = q * (principal k (q : k)⁻¹ * x) := by rw [← mul_assoc, natCast_mul_principal_inv hq, one_mul]
  exact ⟨_, by rwa [← isMul_one_iff, ← isMul_natCast_mul_iff hq, ← e, mul_one], e⟩

theorem RingAux.isMul_principal_iff (hq : q ≠ 0) {a : k} : IsMul q (principal k a) ↔ ∃ b : 𝓞 k, a = q * b := by
  have h : (q : k) ≠ 0 := by simpa
  obtain ⟨a, rfl⟩ : ∃ b, a = q * b := ⟨a / q, by field_simp⟩
  have := isMul_natCast_mul_iff (q' := 1) (x := principal k a) hq
  rw [mul_one] at this
  rw [map_mul, map_natCast, this, isMul_one_iff, isInt_principal_iff]
  simp only [mul_right_inj' h, eq_comm]

variable (k) in
theorem exists_below {p : ℕ} (hp : p.Prime) : ∃ v : Place k, below v = p := Weights.Field.exists_below k hp

variable (k) in
theorem finite_below_dvd (hq : q ≠ 0) : {v : Place k | below v ∣ q}.Finite :=
  (Weights.Field.finite_le Weights.Field.tendsto_below q).subset fun _ h => Nat.le_of_dvd (Nat.pos_of_ne_zero hq) h

theorem divides_principal_iff {a : 𝓞 k} {l : ℕ} : Divides v l (principal k a) ↔ a ∈ v.asIdeal ^ l := by
  rw [Divides, val_principal_int, v.intValuation_le_pow_iff_mem]

theorem RingAux.divides_natCast_of_dvd {l : ℕ} (h : below v ^ l ∣ q) : Divides v l (q : Adele k) := by
  obtain ⟨c, rfl⟩ := h
  rw [natCast_eq_principal, divides_principal_iff, Nat.cast_mul, Nat.cast_pow]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (Weights.Field.below_mem v) l)

theorem RingAux.exists_divides_natCast_finset (s : Finset (Place k)) (e : Place k → ℕ) :
    ∃ q : ℕ, q ≠ 0 ∧ ∀ v ∈ s, Divides v (e v) (q : Adele k) :=
  ⟨∏ v ∈ s, below v ^ e v, Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (prime_below v).ne_zero,
    fun _ h => divides_natCast_of_dvd (Finset.dvd_prod_of_mem _ h)⟩

theorem exists_divides_natCast (e : Place k →₀ ℕ) : ∃ q : ℕ, q ≠ 0 ∧ ∀ v, Divides v (e v) (q : Adele k) := by
  obtain ⟨q, hq, h⟩ := exists_divides_natCast_finset e.support e
  refine ⟨q, hq, fun v => ?_⟩
  by_cases hv : e v = 0
  · exact hv ▸ isInt_iff_divides.1 (isInt_natCast q) v
  · exact h v (by simpa)

theorem exists_isInt_natCast_mul (x : Adele k) : ∃ q : ℕ, q ≠ 0 ∧ IsInt ((q : Adele k) * x) := by
  obtain ⟨q, hq, h⟩ := exists_divides_natCast_finset x.2.finite_valued_one_lt.toFinset
    fun v => (WithZero.log (Valued.v (x.2 v))).toNat
  refine ⟨q, hq, fun v => (Valued.v.map_mul _ _).trans_le ?_⟩
  rcases le_or_gt (Valued.v (x.2 v)) 1 with hv | hv
  · exact mul_le_one' (isInt_natCast q v) hv
  · refine (mul_le_mul' (h v (by simpa)) (WithZero.le_exp_log (x := Valued.v (x.2 v)))).trans ?_
    rw [← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp]; omega

theorem RingAux.exists_exp_neg_lt {γ : WithZero (Multiplicative ℤ)} (h : γ ≠ 0) : ∃ l : ℕ, WithZero.exp (-l : ℤ) < γ :=
  ⟨(-γ.log).toNat + 1, (WithZero.exp_lt_exp.2 (by omega)).trans_eq (WithZero.exp_log h)⟩

theorem RingAux.snd_eq_zero_of_isMul (h : ∀ q ≠ 0, IsMul q x) : x.2 = 0 := by
  refine DFunLike.ext _ _ fun v => not_not.1 fun hv => ?_
  obtain ⟨l, hl⟩ := exists_exp_neg_lt (Valued.v.ne_zero_iff.2 hv)
  exact hl.not_ge ((h _ (pow_ne_zero l (prime_below v).ne_zero) v).trans (divides_natCast_of_dvd dvd_rfl))

theorem adele_isUnit_iff : IsUnit x ↔ x.1 ≠ 0 ∧ (∀ v, x.2 v ≠ 0) ∧ ∀ᶠ v in cofinite, Valued.v (x.2 v) = 1 := by
  rw [Prod.isUnit_iff, isUnit_iff_ne_zero, FiniteAdeleRing.isUnit_iff]

theorem exists_unif (v : Place k) :
    ∃ t : (Adele k)ˣ, t.1.1 = 1 ∧ Valued.v (t.1.2 v) = WithZero.exp (-1 : ℤ) ∧ ∀ w ≠ v, t.1.2 w = 1 := by
  obtain ⟨a, ha⟩ := v.valuedAdicCompletion_surjective k (WithZero.exp (-1 : ℤ))
  have h : IsUnit (1 + singleAt v (a - 1)) := by
    refine adele_isUnit_iff.2 ⟨by simp, fun w => ?_, (eventually_cofinite_ne v).mono fun w h => by simp [h]⟩
    rcases eq_or_ne w v with rfl | h
    · rw [← Valued.v.ne_zero_iff]; simp [ha]
    · simp [h]
  exact ⟨h.unit, by simp, by simp [ha], fun w h => by simp [h]⟩

def unif (v : Place k) : (Adele k)ˣ := (exists_unif v).choose

@[simp] theorem unif_fst (v : Place k) : (unif v).1.1 = 1 := (exists_unif v).choose_spec.1
@[simp] theorem val_unif (v : Place k) : Valued.v ((unif v).1.2 v) = WithZero.exp (-1 : ℤ) := (exists_unif v).choose_spec.2.1
@[simp] theorem unif_of_ne (h : w ≠ v) : (unif v).1.2 w = 1 := (exists_unif v).choose_spec.2.2 w h

theorem RingAux.val_idele_ne_zero (t : (Adele k)ˣ) (v : Place k) : Valued.v (t.1.2 v) ≠ 0 :=
  Valued.v.ne_zero_iff.2 ((adele_isUnit_iff.1 t.isUnit).2.1 v)

theorem exists_ord (t : (Adele k)ˣ) : ∃ e : Place k →₀ ℤ, ∀ v, Valued.v (t.1.2 v) = WithZero.exp (-e v) := by
  refine ⟨.ofSupportFinite (fun v => -WithZero.log (Valued.v (t.1.2 v))) ?_, fun v => ?_⟩
  · exact (eventually_cofinite.1 (adele_isUnit_iff.1 t.isUnit).2.2).subset fun v h h' => h (by simp [h'])
  · rw [Finsupp.ofSupportFinite_coe, neg_neg, WithZero.exp_log (val_idele_ne_zero t v)]

def ideleOrd (t : (Adele k)ˣ) : Place k →₀ ℤ := (exists_ord t).choose

theorem val_eq_ideleOrd (t : (Adele k)ˣ) (v : Place k) : Valued.v (t.1.2 v) = WithZero.exp (-ideleOrd t v) :=
  (exists_ord t).choose_spec v

theorem RingAux.ideleOrd_eq_log (t : (Adele k)ˣ) (v : Place k) : ideleOrd t v = -WithZero.log (Valued.v (t.1.2 v)) := by
  rw [val_eq_ideleOrd, WithZero.log_exp, neg_neg]

theorem ideleOrd_mul (t t' : (Adele k)ˣ) : ideleOrd (t * t') = ideleOrd t + ideleOrd t' := by
  ext v
  simp only [Finsupp.add_apply, ideleOrd_eq_log, Units.val_mul, Prod.snd_mul, fin_mul_apply, map_mul]
  rw [WithZero.log_mul (val_idele_ne_zero t v) (val_idele_ne_zero t' v), neg_add]

theorem ideleOrd_unif (v : Place k) : ideleOrd (unif v) = Finsupp.single v 1 := by
  ext w
  rcases eq_or_ne w v with rfl | h
  · simp [ideleOrd_eq_log]
  · simp [ideleOrd_eq_log, h]

theorem RingAux.norm_of_val_eq {a : v.adicCompletion k} {l : ℤ} (h : Valued.v a = WithZero.exp l) : ‖a‖ = (ResidueFieldSize v : ℝ) ^ l := by
  rw [FinitePlace.norm_def, h, WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero, NNReal.coe_zpow]; rfl

theorem finNorm_eq_prod (t : (Adele k)ˣ) : ‖t.1.2‖ = (ideleOrd t).prod fun v l => (ResidueFieldSize v : ℝ) ^ (-l) := by
  rw [NumberField.FiniteAdeleRing.norm_def]
  simp only [norm_of_val_eq (val_eq_ideleOrd t _)]
  exact tprod_eq_prod fun v h => by simp [Finsupp.notMem_support_iff.1 h]

theorem finNorm_pos (t : (Adele k)ˣ) : 0 < ‖t.1.2‖ := by
  rw [finNorm_eq_prod]; exact Finset.prod_pos fun v _ => zpow_pos (placeNorm_pos₈ v) _

theorem RingAux.finNorm_cases (x : FiniteAdeleRing (𝓞 k) k) : (∀ y, ‖x * y‖ = 0) ∨ ∃ t : (Adele k)ˣ, t.1.2 = x := by
  by_cases h : IsUnit x
  · exact .inr ⟨(Prod.isUnit_iff (x := ((1 : ℂ), x)).2 ⟨isUnit_one, h⟩).unit, rfl⟩
  · exact .inl fun y => NumberField.FiniteAdeleRing.norm_eq_zero_of_not_isUnit (mt isUnit_of_mul_isUnit_left h)

theorem finNorm_nonneg (x : Adele k) : 0 ≤ ‖x.2‖ := by
  rcases finNorm_cases x.2 with h | ⟨t, h⟩
  · rw [← mul_one x.2, h]
  · exact h ▸ (finNorm_pos t).le

theorem finNorm_eq_one (h : ∀ v, Valued.v (x.2 v) = 1) : ‖x.2‖ = 1 := by
  simp [NumberField.FiniteAdeleRing.norm_def, norm_of_val_eq (l := 0) (h _)]

@[simp] theorem finNorm_one : ‖(1 : FiniteAdeleRing (𝓞 k) k)‖ = 1 := finNorm_eq_one (x := 1) (by simp)

theorem finNorm_mul (x y : FiniteAdeleRing (𝓞 k) k) : ‖x * y‖ = ‖x‖ * ‖y‖ := by
  rcases finNorm_cases x with h | ⟨t, rfl⟩
  · rw [h, ← mul_one x, h, zero_mul]
  rcases finNorm_cases y with h | ⟨t', rfl⟩
  · rw [mul_comm, h, ← mul_one y, h, mul_zero]
  refine (finNorm_eq_prod (t * t')).trans ?_
  rw [finNorm_eq_prod, finNorm_eq_prod, ideleOrd_mul]
  exact Finsupp.prod_add_index' (by simp) fun v a b => by rw [neg_add, zpow_add₀ (placeNorm_pos₈ v).ne']

theorem finNorm_prod {ι : Type*} (s : Finset ι) (f : ι → Adele k) : ‖(∏ i ∈ s, f i).2‖ = ∏ i ∈ s, ‖(f i).2‖ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [Finset.prod_cons, Finset.prod_cons, Prod.snd_mul, finNorm_mul, ih]

theorem finNorm_inv (t : (Adele k)ˣ) : ‖t⁻¹.1.2‖ = ‖t.1.2‖⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← finNorm_mul, ← Prod.snd_mul, Units.inv_mul]; simp)

theorem finNorm_unif (v : Place k) : ‖(unif v).1.2‖ = (ResidueFieldSize v : ℝ)⁻¹ := by
  rw [finNorm_eq_prod, ideleOrd_unif, Finsupp.prod_single_index] <;> simp

theorem IsInt.finNorm_le_of_divides (h : IsInt x) {l : ℕ} (hv : Divides v l x) : ‖x.2‖ ≤ ((ResidueFieldSize v : ℝ) ^ l)⁻¹ := by
  rcases finNorm_cases x.2 with e | ⟨t, e⟩
  · rw [← mul_one x.2, e]; positivity
  have key (w : Place k) (j : ℕ) (hw : Divides w j x) : (ResidueFieldSize w : ℝ) ^ (-ideleOrd t w) ≤ ((ResidueFieldSize w : ℝ) ^ j)⁻¹ := by
    rw [Divides, ← e, val_eq_ideleOrd, WithZero.exp_le_exp] at hw
    rw [← zpow_natCast, ← zpow_neg]
    exact zpow_le_zpow_right₀ (mod_cast one_le_two.trans (two_le_placeNorm₃ w)) hw
  rw [← e, finNorm_eq_prod, ← Finsupp.mul_prod_erase' _ v _ (by simp)]
  refine (mul_le_of_le_one_right (by positivity) ?_).trans (key v l hv)
  refine (Finset.prod_le_prod₀ (g := fun _ => 1) (fun _ _ => by positivity) fun w hw => ?_).trans (by simp)
  rw [Finsupp.erase_ne (by rintro rfl; simp at hw)]
  simpa using key w 0 (isInt_iff_divides.1 h w)

theorem IsInt.finNorm_le (h : IsInt x) : ‖x.2‖ ≤ 1 := by
  simpa using h.finNorm_le_of_divides (isInt_iff_divides.1 h (Classical.arbitrary _))

theorem ideleNorm_mul (x y : Adele k) : ideleNorm (x * y) = ideleNorm x * ideleNorm y := by
  simp only [ideleNorm, Prod.fst_mul, Prod.snd_mul, norm_mul, finNorm_mul]; ring

@[simp] theorem ideleNorm_one : ideleNorm (1 : Adele k) = 1 := by simp [ideleNorm]

theorem ideleNorm_pos (t : (Adele k)ˣ) : 0 < ideleNorm t.1 :=
  mul_pos (pow_pos (norm_pos_iff.2 (adele_isUnit_iff.1 t.isUnit).1) 2) (finNorm_pos t)

end AutomorphicGLn.Family
