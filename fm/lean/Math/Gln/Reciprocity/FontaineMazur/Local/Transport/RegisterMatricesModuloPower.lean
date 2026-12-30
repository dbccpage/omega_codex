import Gln.Reciprocity.FontaineMazur.Local.Transport.BoxGroups
import Gln.Reciprocity.FontaineMazur.Local.Transport.Hypotheses

noncomputable section

open NumberField Real Filter FontaineMazurTheory.Boxes FontaineMazurTheory.Fine FontaineMazurTheory.Traces

namespace FontaineMazurTheory.Local.Transport

variable (B : Base) (r k : ℕ)

abbrev Res := B.Adic ⧸ Ideal.span {B.gen ^ k}

def resEquiv : Res B k ≃ₗ[B.Adic] B.Digits k := Submodule.quotEquivOfEq _ _ <| by
  ext x
  simp [Ideal.mem_span_singleton, Submodule.mem_smul_pointwise_iff_exists, dvd_def, eq_comm]

instance : Finite (Res B k) := .of_equiv _ (resEquiv B k).symm.toEquiv

theorem log_card_res : log (Nat.card (Res B k)) = k * B.unit := by
  rw [Nat.card_congr (resEquiv B k).toEquiv, B.log_card_digits]

abbrev AdicReg := Matrix (Fin r) (Fin r) (Res B k)

theorem log_card_adicReg : log (Nat.card (AdicReg B r k)) = r ^ 2 * (k * B.unit) := by
  change log (Nat.card (Fin r → Fin r → Res B k)) = _
  simp [Nat.card_fun, log_card_res]; ring

abbrev NoDigits := Matrix (Fin r) (Fin r) (ZMod 1 × ZMod 1)

section

variable {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {T : Sites K Λ} {q : ℕ} (s : Situation T q)

instance : s.scale.Moderate (Res B) := s.moderate B.unit fun k => by rw [log_card_res]; linarith [B.unit_pos]

instance : s.scale.Moderate (AdicReg B r) := inferInstanceAs (s.scale.Moderate fun k => Fin r → Fin r → Res B k)

instance : s.scale.Moderate fun _ => NoDigits r := Scale.moderate_const

end

variable {B r} {Γ : Type} [Group Γ] (R : Γ →* Matrix (Fin r) (Fin r) B.Adic)

def acts (γ : Γ) : AdicReg B r k →+ AdicReg B r k := .mulLeft ((Ideal.Quotient.mk _).mapMatrix (R γ))

theorem acts_apply (γ m) : acts k R γ m = (Ideal.Quotient.mk _).mapMatrix (R γ) * m := rfl

@[simp] theorem acts_one (m) : acts k R 1 m = m := by simp only [acts_apply, map_one, one_mul]

theorem acts_acts (γ γ' m) : acts k R γ (acts k R γ' m) = acts k R (γ * γ') m := by
  simp only [acts_apply, map_mul, mul_assoc]

theorem acts_smul (γ) (a : B.Adic) (m) : acts k R γ (a • m) = a • acts k R γ m := by
  simp only [acts_apply, Matrix.mul_smul]

theorem bijective_acts (γ) : Function.Bijective (acts k R γ) :=
  Function.bijective_iff_has_inverse.2 ⟨acts k R γ⁻¹, fun _ => by simp [acts_acts], fun _ => by simp [acts_acts]⟩

variable {k}

theorem smul_mk (a x : B.Adic) : a • (Ideal.Quotient.mk _ x : Res B k) = Ideal.Quotient.mk _ (a * x) := rfl

theorem mk_eq_mk {x y : B.Adic} : (Ideal.Quotient.mk _ x : Res B k) = Ideal.Quotient.mk _ y ↔ B.gen ^ k ∣ x - y := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]

theorem log_card_le_of_multiples (e : ℕ) (X : AddSubgroup (AdicReg B r k)) (h : ∀ m ∈ X, ∀ i j, ∃ x, B.gen ^ e • x = m i j) :
    log (Nat.card X) ≤ r ^ 2 * ((k - e : ℕ) * B.unit) := by
  simp only [Ideal.Quotient.mk_surjective.exists] at h
  choose x hx using h
  rw [← log_card_adicReg]
  refine log_le_log (Nat.cast_pos.2 Nat.card_pos) (Nat.cast_le.2 (Nat.card_le_card_of_injective
    (fun m => .of fun i j => Ideal.Quotient.mk _ (x m m.2 i j)) fun m n eq => Subtype.ext (Matrix.ext fun i j => ?_)))
  rw [← hx m m.2, ← hx n n.2, smul_mk, smul_mk, mk_eq_mk, ← mul_sub]
  refine dvd_trans ?_ (mul_dvd_mul_left _ (mk_eq_mk.1 (congrFun₂ eq i j)))
  rw [← pow_add]
  exact pow_dvd_pow _ (by omega)

theorem exists_of_pow_smul_eq_zero {e : ℕ} {x : Res B k} (h : B.gen ^ e • x = 0) : ∃ y, B.gen ^ (k - e) • y = x := by
  obtain le | le := le_total k e
  · exact ⟨x, by simp [le]⟩
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [smul_mk, Ideal.Quotient.eq_zero_iff_dvd, ← pow_mul_pow_sub _ le] at h
  obtain ⟨y, rfl⟩ := (mul_dvd_mul_iff_left (pow_ne_zero e (algebraMap_ne_zero B B.ϖ_ne_zero))).1 h
  exact ⟨Ideal.Quotient.mk _ y, rfl⟩

variable {S : Scale ℕ} {P : ℕ → Points} {β : ∀ k, (P k).Pairing} (E : Elements S β) {e : ℕ → ℕ} {η : ℝ}

theorem noDigits_eq (x : E.El fun _ => NoDigits r) : x = 0 := by
  rw [← E.id_map x, E.map_congr (g := fun _ => 0) fun _ _ => Subsingleton.elim .., E.zero_map]

variable [S.Moderate (AdicReg B r)]

theorem rank_pow_le (rate : HasRate S e η) (le : η ≤ 1) :
    E.rank (times E (AdicReg B r) fun k => B.gen ^ e k) ≤ len E (r ^ 2 * ((1 - η) * B.unit)) := by
  have unit := B.unit_pos
  rw [times, E.rank_map]
  refine E.value_le_of_le (Scale.Small.const_mul rate (r ^ 2 * B.unit)) fun k =>
    (log_card_le_of_multiples (e k) _ (by rintro _ ⟨m, rfl⟩ i j; exact ⟨m i j, rfl⟩)).trans ?_
  have : ((k - e k : ℕ) : ℝ) ≤ (1 - η) * k + |e k - η * k| := by
    obtain h | h := le_total k (e k)
    · have := sub_nonneg.2 le
      rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]; positivity
    · rw [Nat.cast_sub h]; linarith [neg_abs_le (e k - η * k)]
  grw [this]; linarith

theorem eq_zero_of_small_pow (small : S.Small fun k => e k) {x : E.El (AdicReg B r)} (h : (fun k => B.gen ^ e k) • x = 0) :
    x = 0 := by
  have unit := B.unit_pos
  refine (AddSubgroup.eq_bot_iff_forall _).1 ((E.dim_nonpos_iff (times E (AdicReg B r) fun k => B.gen ^ e k).ker).1 ?_) x h
  rw [times, E.dim_ker_map]
  refine E.value_nonpos ((small.const_mul (r ^ 2 * B.unit)).mono fun k =>
    (log_card_le_of_multiples (k - e k) _ fun m (h : B.gen ^ e k • m = 0) i j =>
      exists_of_pow_smul_eq_zero (congrFun₂ h i j)).trans ?_)
  grw [show k - (k - e k) ≤ e k by omega]; linarith

theorem pow_smul_eq_zero_of_rate {e' : ℕ → ℕ} {η' : ℝ} (rate : HasRate S e η) (rate' : HasRate S e' η') (le : η ≤ η')
    {x : E.El (AdicReg B r)} (h : (fun k => B.gen ^ e k) • x = 0) : (fun k => B.gen ^ e' k) • x = 0 := by
  refine eq_zero_of_small_pow E (e := fun k => e k - e' k) ((Scale.Small.add rate rate').mono fun k => ?_) ?_
  · obtain h | h := le_total (e k) (e' k)
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]; positivity
    · rw [Nat.cast_sub h]
      linarith [neg_abs_le (e' k - η' * k), le_abs_self (e k - η * k), show η * k ≤ η' * k by gcongr]
  · rw [smul_smul]
    exact smul_eq_zero_of_dvd E (fun k => by rw [Pi.mul_apply, ← pow_add]; exact pow_dvd_pow _ (by omega)) h

end FontaineMazurTheory.Local.Transport
