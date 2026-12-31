import Gln.Reciprocity.FontaineMazur.WittVectors.Vectors
import Gln.Reciprocity.FontaineMazur.Local.Periods.PeriodRing
import Gln.ForMathlib.WittJet.Teichmuller

noncomputable section

open NumberField IsDedekindDomain FontaineMazurTheory.Local FontaineMazurTheory.Local.Periods

namespace FontaineMazurTheory.Witt

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {k : ℕ} {κ κ' : ℝ} {a b : PadicAlgClosureIntegers₄ ℓ} {J : Ideal (PadicAlgClosureIntegers₄ ℓ)} {X Y : WittVector ℓ (PadicAlgClosureIntegers₄ ℓ)}

section Conj
variable {Γ R : Type*} [Group Γ] [CommRing R] [MulSemiringAction Γ R] (g g' : Γ) (x : WittVector ℓ R)

abbrev conj : WittVector ℓ R →+* WittVector ℓ R := WittVector.map (MulSemiringAction.toRingHom Γ R g)

theorem conj_mul : conj (g * g') x = conj g (conj g' x) := by ext; simp [mul_smul]

@[simp] theorem conj_one : conj (1 : Γ) x = x := by ext; simp

end Conj

theorem isIntegral_iff_norm_le {x : PadicAlgCl ℓ} : IsIntegral ℤ_[ℓ] x ↔ ‖x‖ ≤ 1 := by
  have hm := minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℚ_[ℓ]) x)
  refine Iff.trans ⟨fun h n => ?_, fun h => ?_⟩ (spectralValue_le_one_iff hm).symm
  · rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ_[ℓ] h, Polynomial.coeff_map]
    exact PadicInt.norm_le_one _
  obtain ⟨q, hq, -, hq'⟩ := Polynomial.lifts_and_degree_eq_and_monic (f := algebraMap ℤ_[ℓ] ℚ_[ℓ])
    ((Polynomial.lifts_iff_coeff_lifts _).2 fun n => ⟨⟨_, h n⟩, rfl⟩) hm
  refine ⟨q, hq', ?_⟩
  rw [← Polynomial.aeval_def, ← Polynomial.aeval_map_algebraMap ℚ_[ℓ], hq]
  exact minpoly.aeval ℚ_[ℓ] x

theorem one_lt_ell : (1 : ℝ) < ℓ := Nat.one_lt_cast.2 hℓ.out.one_lt

theorem norm_ell : ‖(ℓ : PadicAlgCl ℓ)‖ = (ℓ : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[ℓ] _), norm_algebraMap', Padic.norm_p]

theorem norm_galois (g : PeriodRingTheory.GalK ℚ_[ℓ]) (x : PadicAlgCl ℓ) : ‖g x‖ = ‖x‖ := (spectralNorm_eq_of_equiv g x).symm

theorem dvd_iff_norm_le : a ∣ b ↔ ‖b.1‖ ≤ ‖a.1‖ := by
  refine ⟨fun ⟨c, eq⟩ => by simpa [eq] using mul_le_of_le_one_right (norm_nonneg a.1) (isIntegral_iff_norm_le.1 c.2), fun le => ?_⟩
  exact ⟨⟨b.1 / a.1, isIntegral_iff_norm_le.2 (norm_div b.1 _ ▸ div_le_one_of_le₀ le (norm_nonneg _))⟩,
    Subtype.ext (mul_div_cancel_of_imp' fun zero : a.1 = 0 => norm_le_zero_iff.1 (by rwa [zero, norm_zero] at le)).symm⟩

theorem dvd_or_dvd (a b : PadicAlgClosureIntegers₄ ℓ) : a ∣ b ∨ b ∣ a := by simpa only [dvd_iff_norm_le] using le_total ..

variable (ℓ) in
def ball (κ : ℝ) : Ideal (PadicAlgClosureIntegers₄ ℓ) where
  carrier := {a | ‖a.1‖ ≤ (ℓ : ℝ) ^ (-κ)}
  zero_mem' := by simp; positivity
  add_mem' {a b} ha hb := (IsUltrametricDist.norm_add_le_max a.1 b.1).trans (max_le ha hb)
  smul_mem' c a ha := (dvd_iff_norm_le.1 (dvd_mul_left a c)).trans ha

variable (ℓ) in
def openBall : Ideal (PadicAlgClosureIntegers₄ ℓ) where
  carrier := {a | ‖a.1‖ < 1}
  zero_mem' := by simp
  add_mem' {a b} ha hb := (IsUltrametricDist.norm_add_le_max a.1 b.1).trans_lt (max_lt ha hb)
  smul_mem' c a ha := (dvd_iff_norm_le.1 (dvd_mul_left a c)).trans_lt ha

theorem mem_ball : a ∈ ball ℓ κ ↔ ‖a.1‖ ≤ (ℓ : ℝ) ^ (-κ) := .rfl

theorem mem_openBall : a ∈ openBall ℓ ↔ ‖a.1‖ < 1 := .rfl

theorem mem_openBall_iff_not_isUnit : a ∈ openBall ℓ ↔ ¬IsUnit a := by simp [mem_openBall, isUnit_iff_dvd_one, dvd_iff_norm_le]

instance : (openBall ℓ).IsPrime :=
  ⟨by simp [Ideal.eq_top_iff_one, mem_openBall], by simp only [mem_openBall_iff_not_isUnit, IsUnit.mul_iff]; tauto⟩

theorem ball_anti (le : κ ≤ κ') : ball ℓ κ' ≤ ball ℓ κ := fun _ h =>
  h.out.trans (Real.rpow_le_rpow_of_exponent_le one_lt_ell.le (neg_le_neg le))

theorem ball_le_openBall (pos : 0 < κ) : ball ℓ κ ≤ openBall ℓ := fun _ h =>
  h.out.trans_lt (Real.rpow_lt_one_of_one_lt_of_neg one_lt_ell (neg_neg_of_pos pos))

theorem ball_one : ball ℓ 1 = .span {(ℓ : PadicAlgClosureIntegers₄ ℓ)} := by
  ext a
  simp [mem_ball, Ideal.mem_span_singleton, dvd_iff_norm_le, norm_ell, Real.rpow_neg_one]

theorem ell_mem_ball (le : κ ≤ 1) : (ℓ : PadicAlgClosureIntegers₄ ℓ) ∈ ball ℓ κ := ball_anti le (ball_one.ge (Ideal.mem_span_singleton_self _))

theorem pow_mem_ball {n : ℕ} (hn : n ≠ 0) : a ^ n ∈ ball ℓ κ ↔ a ∈ ball ℓ (κ / n) := by
  rw [mem_ball, mem_ball, ← pow_le_pow_iff_left₀ (norm_nonneg a.1) (by positivity) hn, ← Real.rpow_mul_natCast ℓ.cast_nonneg]
  simp [hn]

theorem smul_mem_ideal (g : PeriodRingTheory.GalK ℚ_[ℓ]) (h : a ∈ J) : g • a ∈ J := J.mem_of_dvd (dvd_iff_norm_le.2 (norm_galois g a).le) h

theorem vanishes_iff : Vanishes k J X ↔ ∃ π Y, π ^ ℓ ^ (k - 1) ∈ J ∧ X - WittVector.teichmuller ℓ π * Y ∈ inside ℓ k ⊥ := by
  have pow {i} (hi : i < k) (π : PadicAlgClosureIntegers₄ ℓ) : (π ^ ℓ ^ i) ^ ℓ ^ (k - 1 - i) = π ^ ℓ ^ (k - 1) := by rw [← pow_mul, pow_mul_pow_sub _ (by omega)]
  simp only [sub_mem_inside, Ideal.mem_bot, sub_eq_zero, WittVector.coeff_teichmuller_mul]
  refine ⟨fun h => ?_, fun ⟨π, Y, mem, eq⟩ i hi => by rw [eq i hi, mul_pow, pow hi]; exact J.mul_mem_right _ mem⟩
  suffices ∀ n ≤ k, ∃ π, π ^ ℓ ^ (k - 1) ∈ J ∧ ∀ i < n, π ^ ℓ ^ i ∣ X.coeff i by
    obtain ⟨π, mem, dvd⟩ := this k le_rfl
    choose! y hy using dvd
    exact ⟨π, .mk ℓ y, mem, hy⟩
  intro n le
  induction n with
  | zero => exact ⟨0, by simp [hℓ.out.ne_zero], by simp⟩
  | succ n ih =>
    obtain ⟨π, mem, dvd⟩ := ih (by omega)
    obtain ⟨s, hs⟩ : ∃ s, s ^ ℓ ^ n = X.coeff n := (IsAlgClosed.exists_pow_nat_eq (X.coeff n).1 (NeZero.pos (ℓ ^ n))).elim fun s hs =>
      ⟨⟨s, IsIntegral.of_pow (NeZero.pos (ℓ ^ n)) (by rw [hs]; exact (X.coeff n).2)⟩, Subtype.ext hs⟩
    simp only [Nat.forall_lt_succ_right, ← hs]
    obtain d | d := dvd_or_dvd π s
    · exact ⟨π, mem, dvd, pow_dvd_pow_of_dvd d _⟩
    · exact ⟨s, by rw [← pow le, hs]; exact h n le, fun i hi => (pow_dvd_pow_of_dvd d _).trans (dvd i hi), dvd_rfl⟩

def vanishing (k : ℕ) (J : Ideal (PadicAlgClosureIntegers₄ ℓ)) : Ideal (WittVector ℓ (PadicAlgClosureIntegers₄ ℓ)) where
  carrier := {X | Vanishes k J X}
  zero_mem' := vanishes_of_mem (zero_mem _)
  add_mem' {X X'} h h' := by
    obtain ⟨π, Y, mem, h⟩ := vanishes_iff.1 h
    obtain ⟨π', Y', mem', h'⟩ := vanishes_iff.1 h'
    obtain ⟨c, rfl⟩ | ⟨c, rfl⟩ := dvd_or_dvd π π'
    · exact vanishes_iff.2 ⟨π, Y + .teichmuller ℓ c * Y', mem, Ideal.mem_of_dvd _ (dvd_of_eq (by rw [map_mul]; ring)) (add_mem h h')⟩
    · exact vanishes_iff.2 ⟨π', Y' + .teichmuller ℓ c * Y, mem', Ideal.mem_of_dvd _ (dvd_of_eq (by rw [map_mul]; ring)) (add_mem h h')⟩
  smul_mem' c X h := by
    obtain ⟨π, Y, mem, h⟩ := vanishes_iff.1 h
    exact vanishes_iff.2 ⟨π, c * Y, mem, Ideal.mem_of_dvd _ ⟨c, by rw [smul_eq_mul]; ring⟩ h⟩

theorem mem_vanishing : X ∈ vanishing k J ↔ Vanishes k J X := .rfl

theorem vanishing_anti (le : κ ≤ κ') : vanishing k (ball ℓ κ') ≤ vanishing k (ball ℓ κ) := fun _ h => Vanishes.mono h (ball_anti le)

theorem conj_mem_vanishing (g : PeriodRingTheory.GalK ℚ_[ℓ]) (h : X ∈ vanishing k J) : conj g X ∈ vanishing k J := fun i hi => by
  simpa [smul_pow'] using smul_mem_ideal g (h i hi)

theorem conj_modEq (g : PeriodRingTheory.GalK ℚ_[ℓ]) (h : X ≡ Y [SMOD vanishing k J]) : conj g X ≡ conj g Y [SMOD vanishing k J] :=
  SModEq.sub_mem.2 (map_sub (conj g) X Y ▸ conj_mem_vanishing g (SModEq.sub_mem.1 h))

theorem modEq_of_coeff (le : κ ≤ 1) (h : ∀ i < k, X.coeff i - Y.coeff i ∈ ball ℓ 1) : X ≡ Y [SMOD vanishing k (ball ℓ κ)] :=
  SModEq.sub_mem.2 (vanishing_anti le (vanishes_of_mem (sub_mem_inside.2 h)))

theorem frobenius_mem_vanishing (mem : (ℓ : PadicAlgClosureIntegers₄ ℓ) ∈ J) (h : X ∈ vanishing k J) : X.frobenius ∈ vanishing k J :=
  Vanishes.congr (x := .mk ℓ (X.coeff · ^ ℓ)) (fun i hi => pow_right_comm (X.coeff i) .. ▸ J.pow_mem_of_mem (h i hi) ℓ hℓ.out.pos)
    fun i _ => coeff_frobenius_sub_mem mem X i

def ringOfIntegersToZbar {E : Type} [Field E] (j : E →+* PadicAlgCl ℓ) : 𝓞 E →+* PadicAlgClosureIntegers₄ ℓ :=
  (j.comp (algebraMap (𝓞 E) E)).codRestrict _ fun a => (map_isIntegral_int j a.isIntegral_coe).tower_top (A := ℤ_[ℓ])

@[simp] theorem coe_ringOfIntegersToZbar {E : Type} [Field E] (j : E →+* PadicAlgCl ℓ) (a : 𝓞 E) : (ringOfIntegersToZbar j a).1 = j a := rfl

theorem map_conj_restrict {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] (e : Ω →+* PadicAlgCl ℓ) (g : PeriodRingTheory.GalK ℚ_[ℓ])
    (b : WittVector ℓ (𝓞 Ω)) : WittVector.map (ringOfIntegersToZbar e) (conj (Periods.restrict e g) b) = conj g (WittVector.map (ringOfIntegersToZbar e) b) :=
  WittVector.ext fun i => Subtype.ext (Periods.restrict_apply e g (b.coeff i))

end FontaineMazurTheory.Witt
