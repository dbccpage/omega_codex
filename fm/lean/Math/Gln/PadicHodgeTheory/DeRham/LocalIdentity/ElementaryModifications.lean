import Gln.PadicHodgeTheory.DeRham.LocalIdentity.Statement
import Gln.PadicHodgeTheory.DeRham.PeriodRings.CyclotomicPeriod

noncomputable section

namespace DeRhamLocal

open WittVector

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

def leg (m : ℕ) : Ainf p →+* ExtendedRobbaInterval p := (ainfToRobbaInterval p).comp ((WittVector.frobenius : Ainf p →+* Ainf p) ^ m)

theorem frob_leg (m : ℕ) (a : Ainf p) : frob p (leg m a) = res p (leg (m + 1) a) := by
  simp only [leg, RingHom.comp_apply, frob_toInterval, res_toInterval, pow_succ', RingHom.coe_mul, Function.comp_apply]

namespace LegsAux

theorem leg_teichmuller (m : ℕ) (x : Flat p) :
    leg m (teichmuller p x) = ainfToRobbaInterval p (teichmuller p (x ^ p ^ m)) := by
  have : ((WittVector.frobenius : Ainf p →+* Ainf p) ^ m) (teichmuller p x) = teichmuller p (x ^ p ^ m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', RingHom.coe_mul, Function.comp_apply, ih, frobenius_eq_map_frobenius, map_teichmuller,
        frobenius_def, ← pow_mul, pow_succ]
  simp only [leg, RingHom.comp_apply, this]

theorem exists_leg_eq (m : ℕ) (u : Ainf p) : ∃ a, leg m a = ainfToRobbaInterval p u := by
  have : Function.Surjective ((WittVector.frobenius : Ainf p →+* Ainf p) ^ m) := by
    rw [RingHom.coe_pow]
    exact (frobenius_bijective p (Flat p)).2.iterate m
  obtain ⟨a, rfl⟩ := this u
  exact ⟨a, rfl⟩

theorem thetaI_eq_zero {b : ExtendedRobbaInterval p} : thetaI p b = 0 ↔ tI p ∣ b := by
  rw [thetaI_eq_zero_iff, associated_period_omega.dvd_iff_dvd_left]

theorem exists_theta_leg (m : ℕ) {c : ℂ_[p]} (h : ‖c‖ ≤ 1) : ∃ a, thetaI p (leg m a) = c := by
  obtain ⟨x, rfl⟩ := exists_sharp_eq h
  obtain ⟨a, e⟩ := exists_leg_eq m (teichmuller p x)
  exact ⟨a, by rw [e, thetaInterval_toInterval, theta_teichmuller]⟩

theorem exists_theta_leg_mul (m : ℕ) {c c' : ℂ_[p]} (h : ‖c‖ ≤ ‖c'‖) : ∃ a, thetaI p (leg m a) * c' = c := by
  by_cases z : c' = 0
  · refine ⟨0, ?_⟩
    rw [z, norm_zero, norm_le_zero_iff] at h
    simp [h]
  obtain ⟨a, e⟩ := exists_theta_leg m (c := c / c') (by rw [norm_div]; exact div_le_one_of_le₀ h (norm_nonneg _))
  exact ⟨a, by rw [e, div_mul_cancel₀ _ z]⟩

theorem q_pos : (0 : ℝ) < 𝐪 := inv_pos.2 (Nat.cast_pos.2 (Fact.out : p.Prime).pos)

theorem q_lt_one : 𝐪 < 1 := inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)

theorem norm_p_C : ‖(p : ℂ_[p])‖ = 𝐪 := by
  have h : theta p (omega p) = 0 := theta_eq_zero_iff.2 dvd_rfl
  rw [omega, map_sub, map_natCast, sub_eq_zero, theta_teichmuller] at h
  rw [← h]
  exact tiltNorm_pFlat

theorem tiltNorm_root_pFlat_pow (j : ℕ) : nrm (rt j (pF p)) ^ p ^ j = 𝐪 := by rw [← nrm_pow, root_pow₂, tiltNorm_pFlat]

theorem tiltNorm_root_pFlat_lt_one (j : ℕ) : nrm (rt j (pF p)) < 1 := by
  refine (nrm_le_one _).lt_of_ne fun h => ?_
  have := tiltNorm_root_pFlat_pow (p := p) j
  rw [h, one_pow] at this
  exact q_lt_one.ne this.symm

theorem tiltNorm_root_pFlat_pos (j : ℕ) : 0 < nrm (rt j (pF p)) := by
  refine (nrm_nonneg _).lt_of_ne fun h => ?_
  have := tiltNorm_root_pFlat_pow (p := p) j
  rw [← h, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)] at this
  exact q_pos.ne this

theorem le_norm_theta_xi {m j : ℕ} (h : j ≠ m) : ‖(p : ℂ_[p])‖ ≤ ‖thetaI p (leg m (xi p j))‖ := by
  rw [xi, map_sub, map_sub, map_natCast, map_natCast, leg_teichmuller, thetaInterval_toInterval, theta_teichmuller]
  have ne : ‖(p : ℂ_[p])‖ ≠ ‖-sharp p (rt j (pF p) ^ p ^ m)‖ := by
    rw [norm_neg, norm_p_C, ← tiltNorm_root_pFlat_pow j]
    change _ ≠ nrm _
    rw [nrm_pow]
    intro e
    exact h (Nat.pow_right_injective (Fact.out : p.Prime).two_le
      (pow_right_injective₀ (tiltNorm_root_pFlat_pos j) (tiltNorm_root_pFlat_lt_one j).ne e))
  rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm ne]
  exact le_max_left ..

theorem not_isUnit_iff {x : Flat p} : ¬ IsUnit x ↔ nrm x < 1 := by
  rw [flat_isUnit_iff]
  exact ⟨(nrm_le_one x).lt_of_ne, ne_of_lt⟩

theorem isLocalRing : IsLocalRing (Flat p) :=
  .of_nonunits_add fun a b ha hb => not_isUnit_iff.2 <|
    (nrm_add_le a b).trans_lt (max_lt (not_isUnit_iff.1 ha) (not_isUnit_iff.1 hb))

attribute [local instance] isLocalRing

theorem charP : CharP (IsLocalRing.ResidueField (Flat p)) p :=
  (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
    rw [← map_natCast (IsLocalRing.residue (Flat p)), CharP.cast_eq_zero, map_zero])

attribute [local instance] charP

def red : Ainf p →+* WittVector p (IsLocalRing.ResidueField (Flat p)) :=
  WittVector.map (IsLocalRing.residue (Flat p))

theorem isSmall_iff_red {a : Ainf p} : IsSmall a ↔ red a = 0 := by
  rw [WittVector.ext_iff]
  refine forall_congr' fun n => ?_
  rw [red, map_coeff, zero_coeff, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal,
    mem_nonunits_iff]

theorem red_teichmuller {x : Flat p} (h : ¬ IsUnit x) : red (teichmuller p x) = 0 := by
  rw [red, map_teichmuller, (IsLocalRing.residue_eq_zero_iff x).2 h, teichmuller_zero]

theorem red_xi (j : ℕ) : red (xi p j) = p := by
  rw [xi, map_sub, map_natCast, red_teichmuller (not_isUnit_iff.2 (tiltNorm_root_pFlat_lt_one j)), sub_zero]

theorem not_pow_dvd {n w : ℕ} (h : n < w) :
    ¬ (p : WittVector p (IsLocalRing.ResidueField (Flat p))) ^ w ∣ p ^ n := fun H => by
  have H' := (pow_dvd_pow _ h).trans H
  rw [pow_succ] at H'
  nth_rw 2 [← mul_one ((p : WittVector p (IsLocalRing.ResidueField (Flat p))) ^ n)] at H'
  have := map_dvd constantCoeff ((mul_dvd_mul_iff_left (pow_ne_zero n (p_nonzero p _))).1 H')
  rw [map_natCast, CharP.cast_eq_zero, map_one, zero_dvd_iff] at this
  exact one_ne_zero this

theorem exists_unit_part (w : ℕ) (a : Ainf p) (h : ¬ (p : WittVector p _) ^ w ∣ red a) :
    ∃ v < w, ∃ u : Ainf p, red (u * a) = p ^ v := by
  induction w generalizing a with
  | zero => simp at h
  | succ w ih =>
    obtain ⟨b, e, -⟩ := exists_eq_teichmuller_add a
    by_cases hu : IsUnit (a.coeff 0)
    · obtain ⟨y, hy⟩ := (hu.map (teichmuller p)).exists_left_inv
      have : IsUnit ((p : Ainf p) * (b * y) + 1) := Ideal.mem_jacobson_bot.1
        (IsAdicComplete.le_jacobson_bot (Ideal.span {(p : Ainf p)}) (Ideal.mem_span_singleton_self _)) _
      obtain ⟨z, hz⟩ := this.exists_left_inv
      refine ⟨0, w.succ_pos, z * y, ?_⟩
      have : z * y * a = 1 := by linear_combination z * y * e + z * hy + hz
      rw [this, map_one, pow_zero]
    · have e' : red a = p * red b := by
        rw [congrArg red e, map_add, red_teichmuller hu, zero_add, map_mul, map_natCast]
      obtain ⟨v, lt, u, hv⟩ := ih b fun H => h (by rw [e', pow_succ']; exact mul_dvd_mul_left _ H)
      refine ⟨v + 1, by omega, u, ?_⟩
      rw [map_mul] at hv ⊢
      rw [e', pow_succ', ← hv]
      ring

end LegsAux

open LegsAux

theorem leg_xi (m : ℕ) : leg m (xi p m) = - ainfToRobbaInterval p (omega p) := by
  rw [xi, omega, map_sub, map_sub, map_natCast, map_natCast, leg_teichmuller, root_pow₂, neg_sub]
theorem isSmall_iff {a : Ainf p} : IsSmall a ↔ ∀ n, nrm (a.coeff n) < 1 :=
  forall_congr' fun _ => not_isUnit_iff
theorem IsSmall.add {a b : Ainf p} (ha : IsSmall a) (hb : IsSmall b) : IsSmall (a + b) := by
  rw [isSmall_iff_red] at ha hb ⊢
  rw [map_add, ha, hb, add_zero]
theorem IsSmall.mul_left {a : Ainf p} (b : Ainf p) (ha : IsSmall a) : IsSmall (b * a) := by
  rw [isSmall_iff_red] at ha ⊢
  rw [map_mul, ha, mul_zero]
theorem IsSmall.frobenius {a : Ainf p} (ha : IsSmall a) : IsSmall (WittVector.frobenius a) := fun n h => by
  rw [coeff_frobenius_charP, isUnit_pow_iff (Fact.out : p.Prime).ne_zero] at h
  exact ha n h
theorem exists_period_pow_dvd_sub_toInterval (b : ExtendedRobbaInterval p) (P : ℕ) : ∃ (k : ℕ) (a : Ainf p), tI p ^ P ∣ p ^ k * b - ainfToRobbaInterval p a := by
  have one (b : ExtendedRobbaInterval p) : ∃ (k : ℕ) (a : Ainf p), ainfToRobbaInterval p (omega p) ∣ p ^ k * b - ainfToRobbaInterval p a := by
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (inv_pos.2 (add_pos_of_nonneg_of_pos (norm_nonneg (thetaI p b)) one_pos))
      (q_lt_one (p := p))
    have le : ‖(p : ℂ_[p]) ^ k * thetaI p b‖ ≤ 1 := by
      rw [norm_mul, norm_pow, norm_p_C]
      refine (mul_le_mul_of_nonneg_right hk.le (norm_nonneg _)).trans ?_
      exact inv_mul_le_one_of_le₀ (le_add_of_nonneg_right zero_le_one) (by positivity)
    obtain ⟨x, hx⟩ := exists_sharp_eq le
    refine ⟨k, teichmuller p x, thetaI_eq_zero_iff.1 ?_⟩
    rw [map_sub, map_mul, map_pow, map_natCast, thetaInterval_toInterval, theta_teichmuller, hx, sub_self]
  simp only [(associated_period_omega (p := p)).pow_pow.dvd_iff_dvd_left]
  induction P with
  | zero => exact ⟨0, 0, by simp⟩
  | succ P ih =>
    obtain ⟨k, a, b', e⟩ := ih
    obtain ⟨k', a', b'', e'⟩ := one b'
    refine ⟨k + k', p ^ k' * a + omega p ^ P * a', b'', ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, map_natCast]
    linear_combination (p : ExtendedRobbaInterval p) ^ k' * e + ainfToRobbaInterval p (omega p) ^ P * e'

namespace LegsAux

theorem period_t_dvd_leg_xi (m : ℕ) : tI p ∣ leg m (xi p m) := by
  rw [leg_xi, dvd_neg]
  exact associated_period_omega.dvd

theorem exists_sep (P : ℕ) {m j : ℕ} (h : j ≠ m) :
    ∃ x : Ainf p, tI p ^ P ∣ leg j x ∧ tI p ^ P ∣ p ^ (P * P) - leg m x := by
  obtain ⟨a, e⟩ := exists_theta_leg_mul m (le_norm_theta_xi (p := p) h)
  have h₁ : tI p ∣ leg m (p - a * xi p j) := by
    rw [← thetaI_eq_zero, map_sub, map_sub, map_mul, map_mul, e, map_natCast, map_natCast, sub_self]
  obtain ⟨y, hy⟩ := sub_dvd_pow_sub_pow (p : Ainf p) (p - a * xi p j) P
  have h₂ : tI p ^ P ∣ p ^ P - leg m (xi p j * (a * y)) := by
    have e : (p - a * xi p j) ^ P = p ^ P - xi p j * (a * y) := by linear_combination -hy
    have := pow_dvd_pow_of_dvd h₁ P
    rwa [← map_pow, e, map_sub, map_pow, map_natCast] at this
  refine ⟨(xi p j * (a * y)) ^ P, ?_, ?_⟩
  · rw [map_pow, map_mul]
    exact pow_dvd_pow_of_dvd ((period_t_dvd_leg_xi j).mul_right _) P
  · rw [map_pow, pow_mul]
    exact h₂.trans (sub_dvd_pow_sub_pow ..)

theorem exists_separator (P m : ℕ) (S : Finset ℕ) (h : m ∉ S) :
    ∃ x : Ainf p, (∀ j ∈ S, tI p ^ P ∣ leg j x) ∧ tI p ^ P ∣ p ^ (P * P * S.card) - leg m x := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by simp, by simp⟩
  | insert j S hj ih =>
    rw [Finset.mem_insert, not_or] at h
    obtain ⟨x, hx, hx'⟩ := ih h.2
    obtain ⟨y, hy, hy'⟩ := exists_sep (p := p) P (Ne.symm h.1)
    refine ⟨x * y, fun i hi => ?_, ?_⟩
    · rw [map_mul]
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact hy.mul_left _
      · exact (hx i hi).mul_right _
    · rw [Finset.card_insert_of_notMem hj, map_mul]
      convert (hx'.mul_right ((p : ExtendedRobbaInterval p) ^ (P * P))).add (hy'.mul_left (leg m x)) using 1
      ring

attribute [local instance] isLocalRing charP

variable {d : Type} [Fintype d] [DecidableEq d]

def Good (L : Submodule (Ainf p) (d → Ainf p)) (n : ℕ) : Prop :=
  ∃ M : Matrix d d (Ainf p), (∀ i, M i ∈ L) ∧ red M.det = p ^ n

def van (α β : ExtendedRobbaInterval p) (e k : d) (m s : ℕ) : Submodule (Ainf p) (d → Ainf p) where
  carrier := {R | tI p ^ s ∣ α * leg m (R e) - β * leg m (R k)}
  zero_mem' := by simp
  add_mem' {R S} hR hS := by
    have := dvd_add hR hS
    change tI p ^ s ∣ _
    convert this using 1
    simp only [Pi.add_apply, map_add]
    ring
  smul_mem' c R hR := by
    have := Dvd.dvd.mul_left hR (leg m c)
    change tI p ^ s ∣ _
    convert this using 1
    simp only [Pi.smul_apply, smul_eq_mul, map_mul]
    ring

omit [Fintype d] [DecidableEq d] in
theorem mem_van {α β : ExtendedRobbaInterval p} {e k : d} {m s : ℕ} {R : d → Ainf p} :
    R ∈ van α β e k m s ↔ tI p ^ s ∣ α * leg m (R e) - β * leg m (R k) := Iff.rfl

theorem Good.step {L : Submodule (Ainf p) (d → Ainf p)} {α β : ExtendedRobbaInterval p} {e k : d} {m s n : ℕ}
    (h : Good (L ⊓ van α β e k m s) n) : Good (L ⊓ van α β e k m (s + 1)) (n + 1) := by
  obtain ⟨M, hM, det⟩ := h
  choose b hb using fun i => mem_van.1 (hM i).2
  have : Nonempty d := ⟨k⟩
  obtain ⟨i₀, max⟩ := Finite.exists_max fun i => ‖thetaI p (b i)‖
  choose c hc using fun i => exists_theta_leg_mul m (max i)
  let M₁ : Matrix d d (Ainf p) := fun i => M i + (if i = i₀ then 0 else -c i) • M i₀
  have det₁ : M₁.det = M.det :=
    Matrix.det_eq_of_forall_row_eq_smul_add_const (fun i => if i = i₀ then 0 else -c i) i₀ (if_pos rfl)
      fun _ _ => rfl
  have mem (i : d) : M₁ i ∈ L ⊓ van α β e k m s := add_mem (hM i) (Submodule.smul_mem _ _ (hM i₀))
  refine ⟨M₁.updateRow i₀ (xi p m • M₁ i₀), fun i => ?_, ?_⟩
  · by_cases hi : i = i₀
    · rw [hi, Matrix.updateRow_self]
      refine ⟨Submodule.smul_mem _ _ (mem i₀).1, mem_van.2 ?_⟩
      have := mul_dvd_mul (mem_van.1 (mem i₀).2) (period_t_dvd_leg_xi m)
      rw [pow_succ]
      convert this using 1
      simp only [Pi.smul_apply, smul_eq_mul, map_mul]
      ring
    · rw [Matrix.updateRow_ne hi]
      refine ⟨(mem i).1, mem_van.2 ?_⟩
      have h₁ : tI p ∣ b i - leg m (c i) * b i₀ := by
        rw [← thetaI_eq_zero, map_sub, map_mul, hc, sub_self]
      have := mul_dvd_mul_left (tI p ^ s) h₁
      rw [pow_succ]
      convert this using 1
      simp only [M₁, if_neg hi, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, map_neg]
      linear_combination hb i - leg m (c i) * hb i₀
  · rw [Matrix.det_updateRow_smul, Matrix.updateRow_eq_self, det₁, map_mul, red_xi, det, pow_succ']

theorem Good.steps {L : Submodule (Ainf p) (d → Ainf p)} {n : ℕ} (h : Good L n) (α β : ExtendedRobbaInterval p) (e k : d) (m s : ℕ) :
    Good (L ⊓ van α β e k m s) (n + s) := by
  induction s with
  | zero =>
    obtain ⟨M, hM, det⟩ := h
    exact ⟨M, fun i => ⟨hM i, mem_van.2 (by simp)⟩, det⟩
  | succ s ih => exact ih.step

theorem good_inf (ω : d → ExtendedRobbaInterval p) (k : d) (Δ : ℕ) (S : Finset (ℕ × d)) :
    Good (S.inf fun x => van (ω k) (ω x.2) x.2 k x.1 Δ) (S.card * Δ) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by simp, by simp⟩
  | insert x S hx ih =>
    rw [Finset.inf_insert, inf_comm, Finset.card_insert_of_notMem hx, add_one_mul]
    exact ih.steps ..

theorem Good.exists_row [Nonempty d] {L : Submodule (Ainf p) (d → Ainf p)} {n : ℕ} (h : Good L n) :
    ∃ R ∈ L, ∃ (k : d) (v : ℕ), IsSmall (R k - (p : Ainf p) ^ v) ∧ Fintype.card d * v ≤ n := by
  obtain ⟨M, hM, det⟩ := h
  have pos : 0 < Fintype.card d := Fintype.card_pos
  have : ∃ i j, ¬ (p : WittVector p _) ^ (n / Fintype.card d + 1) ∣ red (M i j) := by
    by_contra! H
    choose N hN using H
    have e : red.mapMatrix M = (p : WittVector p (IsLocalRing.ResidueField (Flat p))) ^ (n / Fintype.card d + 1) •
        Matrix.of N := Matrix.ext fun i j => hN i j
    rw [RingHom.map_det, e, Matrix.det_smul, ← pow_mul] at det
    refine not_pow_dvd ?_ ⟨_, det.symm⟩
    rw [mul_comm]
    exact Nat.lt_mul_div_succ n pos
  obtain ⟨i, j, H⟩ := this
  obtain ⟨v, lt, u, hu⟩ := exists_unit_part _ _ H
  refine ⟨u • M i, L.smul_mem u (hM i), j, v, ?_, ?_⟩
  · rw [isSmall_iff_red, map_sub, map_pow, map_natCast, Pi.smul_apply, smul_eq_mul, hu, sub_self]
  · exact (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ lt)).trans (Nat.mul_div_le ..)

end LegsAux

theorem exists_chineseRemainder_legs (P : ℕ) : ∃ c : ℕ, ∀ (M : ℕ) (u : ℕ → Ainf p), ∃ y : Ainf p, ∀ m ≤ M,
    tI p ^ P ∣ leg m y - p ^ (c * M) * ainfToRobbaInterval p (u m) := by
  refine ⟨P * P, fun M u => ?_⟩
  choose x hx hx' using fun m =>
    exists_separator (p := p) P m ((Finset.range (M + 1)).erase m) (Finset.notMem_erase _ _)
  choose a ha using fun m => exists_leg_eq m (u m)
  refine ⟨∑ j ∈ Finset.range (M + 1), x j * a j, fun m le => ?_⟩
  have mem : m ∈ Finset.range (M + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le le)
  rw [← Finset.sum_erase_add _ _ mem, map_add, add_sub_assoc, map_sum]
  refine dvd_add (Finset.dvd_sum fun j hj => ?_) ?_
  · rw [map_mul]
    exact (hx j m (Finset.mem_erase.2 ⟨(Finset.ne_of_mem_erase hj).symm, mem⟩)).mul_right _
  · have := hx' m
    rw [Finset.card_erase_of_mem mem, Finset.card_range, Nat.add_sub_cancel, dvd_sub_comm] at this
    rw [map_mul, ha, ← sub_mul]
    exact this.mul_right _
theorem exists_modification {d : Type} [Fintype d] (ω : d → ExtendedRobbaInterval p) (k₀ : d) (Δ : ℕ) (T : Finset ℕ) :
    ∃ (R : d → Ainf p) (k : d) (v : ℕ), IsSmall (R k - (p : Ainf p) ^ v) ∧
      Fintype.card d * v + Δ * T.card ≤ Fintype.card d * (Δ * T.card) ∧
      ∀ m ∈ T, ∀ e, tI p ^ Δ ∣ ω k₀ * leg m (R e) - ω e * leg m (R k₀) := by
  classical
  have : Nonempty d := ⟨k₀⟩
  obtain ⟨R, hR, k, v, small, le⟩ := (good_inf ω k₀ Δ (T ×ˢ Finset.univ.erase k₀)).exists_row
  refine ⟨R, k, v, small, ?_, fun m hm e => ?_⟩
  · rw [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at le
    obtain ⟨D, hD⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := d)).ne'
    rw [hD] at le ⊢
    rw [Nat.succ_sub_one] at le
    refine (Nat.add_le_add_right le _).trans (le_of_eq ?_)
    rw [Nat.succ_eq_add_one]
    ring
  · by_cases he : e = k₀
    · simp [he]
    · exact mem_van.1 (Finset.inf_le (f := fun x : ℕ × d => van (ω k₀) (ω x.2) x.2 k₀ x.1 Δ) (b := (m, e))
        (Finset.mem_product.2 ⟨hm, Finset.mem_erase.2 ⟨he, Finset.mem_univ _⟩⟩) hR)

end DeRhamLocal
