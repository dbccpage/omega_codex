import Gln.Reciprocity.FontaineMazur.Boxes.Digits.Levels
import Gln.Reciprocity.FontaineMazur.Character.Lattice.AdicCompletion

noncomputable section

open NumberField Real Filter FontaineMazurTheory.Boxes

namespace FontaineMazurTheory.Local.Transport

variable {B : Base}

variable (B) in
abbrev Radii := InfinitePlace B.E → ℝ

def degree : Radii B →ₗ[ℝ] ℝ := ∑ w, (2 : ℝ) • LinearMap.proj w

theorem degree_apply (D : Radii B) : degree D = ∑ w, 2 * D w := by simp [degree]

@[simp] theorem degree_single (ι : InfinitePlace B.E) (h : ℝ) : degree (Pi.single ι h) = 2 * h := by
  simp [degree_apply, ← Finset.mul_sum]

def logs (a : 𝓞 B.E) : Radii B := fun w => log (w a)

theorem place_pos {a : 𝓞 B.E} (h : a ≠ 0) (w : InfinitePlace B.E) : 0 < w a :=
  InfinitePlace.pos_iff.2 (by simpa using h)

theorem exp_logs {a : 𝓞 B.E} (h : a ≠ 0) (w) : exp (logs a w) = w a := exp_log (place_pos h w)

theorem degree_logs {a : 𝓞 B.E} (h : a ≠ 0) : degree (logs a) = log (Nat.card (𝓞 B.E ⧸ Ideal.span {a})) := by
  simp [Character.Adic.log_card_quotient h, degree_apply, logs, IsTotallyComplex.mult_eq]

@[simp] theorem degree_logs_ϖ : degree (logs B.ϖ) = B.unit := degree_logs B.ϖ_ne_zero

theorem log_two_le_logs (w) : log 2 ≤ logs B.ϖ w := log_le_log two_pos (B.two_le w)

theorem logs_ϖ_pos (w) : 0 < logs B.ϖ w := (log_pos one_lt_two).trans_le (log_two_le_logs w)

theorem degree_logs_pos {a : 𝓞 B.E} (h : a ≠ 0) (unit : ¬IsUnit a) : 0 < degree (logs a) := by
  rw [degree_logs h]
  have h0 : Ideal.absNorm (Ideal.span {a}) ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
  have h1 : Ideal.absNorm (Ideal.span {a}) ≠ 1 := by rwa [Ne, Ideal.absNorm_eq_one_iff, Ideal.span_singleton_eq_top]
  exact log_pos (Nat.one_lt_cast.2 (show 1 < Ideal.absNorm (Ideal.span {a}) by omega))

structure Shrinking (α : B.Adic) (Δ H : Radii B) where
  factor : 𝓞 B.E
  room : ℕ
  isUnit : IsUnit (algebraMap _ B.Adic factor)
  factor_le : ∀ w : InfinitePlace B.E, w factor ≤ exp (H w)
  degree_pos : 0 < degree H
  exists_eq : ∀ j : ℕ, ∃ t₁ t₂ : 𝓞 B.E,
    B.gen ^ (room * j) = algebraMap _ _ factor ^ j * (algebraMap _ _ t₁ + algebraMap _ _ t₂ * α ^ j) ∧
    ∀ w : InfinitePlace B.E, w t₁ ≤ (1 + B.radius) * (w B.ϖ ^ room / exp (H w)) ^ j ∧
      w t₂ ≤ (1 + B.radius) * (w B.ϖ ^ room / exp (H w + Δ w)) ^ j

theorem eventually_le_pow_div (f H : Radii B) :
    ∀ᶠ C : ℕ in atTop, ∀ w : InfinitePlace B.E, f w ≤ w B.ϖ ^ C / exp (H w) :=
  eventually_all.2 fun w => ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two.trans_le (B.two_le w))).atTop_div_const
    (exp_pos _)).eventually_ge_atTop _

theorem exists_integer_near (z : B.Space) : ∃ t, ∀ w, ‖z w - B.emb t w‖ ≤ B.radius :=
  ⟨B.floor z, fun w => (norm_le_pi_norm (z - B.emb (B.floor z)) w).trans (B.norm_sub_floor_le z)⟩

variable (B) in
theorem radius_nonneg : 0 ≤ B.radius := (norm_nonneg _).trans (B.norm_sub_floor_le 0)

theorem shrinking_of_le {a : 𝓞 B.E} {Δ : Radii B} {ι : InfinitePlace B.E} {h : ℝ} (pos : 0 < h)
    (le : exp (h + Δ ι) ≤ ι a) : Nonempty (Shrinking (algebraMap _ _ a) Δ (Pi.single ι h)) := by
  set H : Radii B := Pi.single ι h with hH
  obtain ⟨C, h₁, h₂⟩ := ((eventually_le_pow_div (fun w => w a) H).and
    (eventually_le_pow_div (fun _ => 1) fun w => H w + Δ w)).exists
  have r := radius_nonneg B
  have ne : B.emb a ι ≠ 0 := norm_pos_iff.1 (by rw [B.norm_emb_apply]; exact (exp_pos _).trans_le le)
  refine ⟨1, C, by simp, fun w => by by_cases e : w = ι <;> simp [hH, e, pos.le], by simpa [hH], fun j => ?_⟩
  obtain ⟨z, hz⟩ : ∃ z : B.Space, ∀ w, ‖B.emb B.ϖ w ^ (C * j) - z w * B.emb a w ^ j‖ ≤ (w B.ϖ ^ C / exp (H w)) ^ j ∧
      ‖z w‖ ≤ (w B.ϖ ^ C / exp (H w + Δ w)) ^ j := by
    refine ⟨Pi.single ι ((B.emb B.ϖ ι ^ C / B.emb a ι) ^ j), fun w => ?_⟩
    by_cases e : w = ι
    · subst e
      simp only [Pi.single_eq_same, ← mul_pow, div_mul_cancel₀ _ ne, pow_mul, sub_self, norm_zero, norm_pow,
        norm_div, B.norm_emb_apply, hH]
      exact ⟨by positivity, by gcongr⟩
    · simp only [hH, Pi.single_eq_of_ne e, zero_mul, sub_zero, norm_pow, B.norm_emb_apply, exp_zero, div_one,
        pow_mul, le_refl, norm_zero, true_and]
      positivity
  obtain ⟨t, ht⟩ := exists_integer_near z
  refine ⟨B.ϖ ^ (C * j) - t * a ^ j, t, by simp, fun w => ⟨?_, ?_⟩⟩
  · have e : B.emb (B.ϖ ^ (C * j) - t * a ^ j) w =
        (B.emb B.ϖ w ^ (C * j) - z w * B.emb a w ^ j) + (z w - B.emb t w) * B.emb a w ^ j := by simp; ring
    rw [← B.norm_emb_apply, e, add_mul, one_mul]
    refine norm_add_le_of_le (hz w).1 ?_
    rw [norm_mul, norm_pow, B.norm_emb_apply]
    gcongr
    exacts [ht w, h₁ w]
  · rw [← B.norm_emb_apply, ← sub_sub_cancel (z w) (B.emb t w), add_mul, one_mul]
    exact norm_sub_le_of_le (hz w).2 ((ht w).trans (le_mul_of_one_le_right r (one_le_pow₀ (h₂ w))))

theorem shrinking_of_isCoprime {α : B.Adic} {a d : 𝓞 B.E} (ne : d ≠ 0) (unit : ¬IsUnit d) (coprime : IsCoprime d a)
    (eq : algebraMap _ _ d * α = algebraMap _ _ a) (Δ : Radii B) : Nonempty (Shrinking α Δ (logs d)) := by
  obtain ⟨C, h₁, h₂⟩ := ((eventually_le_pow_div (fun w => w a) (logs d)).and
    (eventually_le_pow_div (fun w => w d) fun w => logs d w + Δ w)).exists
  have r := radius_nonneg B
  refine ⟨d, C, (coprime.map (algebraMap _ B.Adic)).isUnit_of_dvd ⟨α, eq.symm⟩, fun w => (exp_logs ne w).ge,
    degree_logs_pos ne unit, fun j => ?_⟩
  obtain ⟨t₁, t₂, e, small⟩ : ∃ t₁ t₂, t₁ * d ^ j + t₂ * a ^ j = B.ϖ ^ (C * j) ∧
      ∀ w : InfinitePlace B.E, w t₂ ≤ B.radius * w d ^ j := by
    obtain ⟨u, v, e⟩ := coprime.pow (m := j) (n := j)
    obtain ⟨t, ht⟩ := exists_integer_near fun w => B.emb (v * B.ϖ ^ (C * j)) w / B.emb d w ^ j
    refine ⟨u * B.ϖ ^ (C * j) + t * a ^ j, v * B.ϖ ^ (C * j) - t * d ^ j, by linear_combination B.ϖ ^ (C * j) * e,
      fun w => le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (ht w) (by positivity))⟩
    have : B.emb d w ≠ 0 := norm_pos_iff.1 (by rw [B.norm_emb_apply]; exact place_pos ne w)
    rw [← B.norm_emb_apply, ← B.norm_emb_apply, ← norm_pow, ← norm_mul, sub_mul, div_mul_cancel₀ _ (pow_ne_zero _ this)]
    simp
  refine ⟨t₁, t₂, ?_, fun w => ⟨?_, (small w).trans (by gcongr; exacts [by linarith, h₂ w])⟩⟩
  · have := congrArg (algebraMap _ B.Adic) e
    simp only [map_add, map_mul, map_pow, ← eq, B.algebraMap_ϖ] at this
    rw [← this]; ring
  · have pos := place_pos ne w
    have le : w t₁ * w d ^ j ≤ w B.ϖ ^ (C * j) + w t₂ * w a ^ j := by
      simp only [← B.norm_emb_apply, ← norm_pow, ← norm_mul]
      refine le_trans (le_of_eq ?_) (norm_sub_le _ _)
      have := congrArg (B.emb · w) (eq_sub_of_add_eq e)
      simpa using congrArg norm this
    have big := h₁ w
    rw [exp_logs ne] at big ⊢
    refine le_of_mul_le_mul_right (le.trans ?_) (pow_pos pos j)
    grw [small w, big]
    refine le_of_eq ?_
    simp only [div_pow, pow_mul]
    field_simp

theorem exists_pow_eq_span {R : Type} [CommRing R] [IsDedekindDomain R] [Finite (ClassGroup R)] {I : Ideal R} (ne : I ≠ 0) :
    ∃ n, n ≠ 0 ∧ ∃ g, I ^ n = Ideal.span {g} := by
  have mem := mem_nonZeroDivisors_of_ne_zero ne
  obtain ⟨n, pos, e⟩ := (isOfFinOrder_of_finite (ClassGroup.mk0 ⟨I, mem⟩)).exists_pow_eq_one
  rw [← map_pow, SubmonoidClass.mk_pow, ClassGroup.mk0_eq_one_iff] at e
  exact ⟨n, pos.ne', e.1⟩

theorem exists_isCoprime {a d : 𝓞 B.E} (ne : d ≠ 0) (h : ¬d ∣ a) :
    ∃ (n : ℕ) (g a' d' : 𝓞 B.E), a ^ n = g * a' ∧ d ^ n = g * d' ∧ IsCoprime d' a' ∧ ¬IsUnit d' := by
  set I := Ideal.span {a} ⊔ Ideal.span {d} with hI
  have I0 : I ≠ 0 := fun e => ne (Ideal.span_singleton_eq_bot.1 (sup_eq_bot_iff.1 e).2)
  obtain ⟨A, hA⟩ : I ∣ Ideal.span {a} := Ideal.dvd_iff_le.2 le_sup_left
  obtain ⟨D, hD⟩ : I ∣ Ideal.span {d} := Ideal.dvd_iff_le.2 le_sup_right
  have coprime : IsCoprime D A := Ideal.isCoprime_iff_sup_eq.2 <| mul_left_cancel₀ I0 <| by
    rw [Ideal.mul_sup, ← hA, ← hD, Ideal.mul_top, sup_comm]
  obtain ⟨n, n0, g, hg⟩ := exists_pow_eq_span I0
  have part {x : 𝓞 B.E} {X} (e : Ideal.span {x} = I * X) : ∃ x', x ^ n = g * x' ∧ Ideal.span {x'} = X ^ n := by
    have e' : Ideal.span {x ^ n} = I ^ n * X ^ n := by rw [← Ideal.span_singleton_pow, e, mul_pow]
    obtain ⟨x', hx⟩ : g ∣ x ^ n := by
      rw [← Ideal.span_singleton_le_span_singleton, ← hg]; exact Ideal.le_of_dvd ⟨_, e'⟩
    refine ⟨x', hx, mul_left_cancel₀ (pow_ne_zero n I0) ?_⟩
    rw [← e', hg, hx, Ideal.span_singleton_mul_span_singleton]
  obtain ⟨a', ha, ea⟩ := part hA
  obtain ⟨d', hd, ed⟩ := part hD
  refine ⟨n, g, a', d', ha, hd, ?_, fun u => h ((IsIntegrallyClosed.pow_dvd_pow_iff n0).1 ?_)⟩
  · rw [← Ideal.isCoprime_span_singleton_iff, ea, ed]; exact coprime.pow
  · rw [ha, hd]; exact mul_dvd_mul_left g u.dvd

variable (B) in
theorem algebraMap_ne_zero {a : 𝓞 B.E} (ne : a ≠ 0) : algebraMap _ B.Adic a ≠ 0 := fun e => by
  obtain ⟨n, hn⟩ := FiniteMultiplicity.of_not_isUnit (a := B.ϖ) (fun u => B.not_isUnit_gen (u.map _)) ne
  exact hn (B.gen_pow_dvd_iff.1 (by simp [e]))

theorem exists_shrinking_pow {α : B.Adic} {a d : 𝓞 B.E} (ne : d ≠ 0) (h : ¬d ∣ a)
    (eq : algebraMap _ _ d * α = algebraMap _ _ a) : ∃ (n : ℕ) (H : Radii B), ∀ Δ, Nonempty (Shrinking (α ^ n) Δ H) := by
  obtain ⟨n, g, a', d', ha, hd, coprime, unit⟩ := exists_isCoprime ne h
  obtain ⟨g0, d0⟩ := mul_ne_zero_iff.1 (hd ▸ pow_ne_zero n ne)
  refine ⟨n, _, shrinking_of_isCoprime d0 unit coprime (mul_left_cancel₀ (algebraMap_ne_zero B g0) ?_)⟩
  rw [← mul_assoc, ← map_mul, ← map_mul, ← ha, ← hd, map_pow, map_pow, ← mul_pow, eq]

theorem exists_order {x : B.Adic} (ne : x ≠ 0) :
    ∃ T, B.gen ^ T ∣ x ∧ x ∣ B.gen ^ (T + 1) ∧ ∀ n, B.gen ^ n ∣ x → n ≤ T := by
  have fin := FiniteMultiplicity.of_not_isUnit B.not_isUnit_gen ne
  exact ⟨multiplicity B.gen x, pow_multiplicity_dvd _ _,
    (ValuationRing.dvd_total _ _).resolve_right (fin.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _)),
    fun _ => fin.le_multiplicity_of_pow_dvd⟩

theorem exists_small_value {α : B.Adic} (h : Transcendental ℤ α) (m : ℕ) : ∃ b : ℕ, ∀ n > 0, ∃ T, m * n ≤ T ∧
    ∃ c : Fin b → ℤ, (∀ i, |c i| ≤ 2 ^ n) ∧ B.gen ^ T ∣ ∑ i, c i * α ^ i.1 ∧ ∑ i, c i * α ^ i.1 ∣ B.gen ^ (T + 1) := by
  obtain ⟨b, hb⟩ := exists_lt_nsmul (log_pos one_lt_two) (m * B.unit)
  refine ⟨b, fun n pos => ?_⟩
  let f (c : Fin b → Fin (2 ^ n)) : B.Digits (m * n) := Submodule.Quotient.mk (∑ i, ((c i : ℕ) : B.Adic) * α ^ i.1)
  obtain ⟨x, y, e, ne⟩ := Function.not_injective_iff.1 (show ¬f.Injective from fun inj => by
    have := log_le_log (Nat.cast_pos.2 Nat.card_pos) (Nat.cast_le.2 (Nat.card_le_card_of_injective f inj))
    rw [B.log_card_digits] at this
    simp at this hb
    nlinarith [Nat.cast_pos (α := ℝ).2 pos])
  let c (i : Fin b) : ℤ := (x i : ℕ) - (y i : ℕ)
  have dvd : B.gen ^ (m * n) ∣ ∑ i, c i * α ^ i.1 := by
    obtain ⟨z, hz⟩ := B.mk_eq_zero.1 ((Submodule.Quotient.mk_sub _).trans (sub_eq_zero.2 e))
    exact ⟨z, by simpa [c, sub_mul] using hz.symm⟩
  obtain ⟨T, h₁, h₂, le⟩ := exists_order (B := B) (x := ∑ i, c i * α ^ i.1) fun zero => ne <| funext fun i => by
    have := congrArg (·.coeff i) (transcendental_iff.1 h (∑ i, Polynomial.monomial i.1 (c i)) (by simpa using zero))
    simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Fin.val_inj, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, Polynomial.coeff_zero, c] at this
    omega
  refine ⟨T, le _ dvd, c, fun i => ?_, h₁, h₂⟩
  have := (x i).2
  have := (y i).2
  have : ((2 ^ n : ℕ) : ℤ) = 2 ^ n := by simp
  simp only [c, abs_le]; omega

end FontaineMazurTheory.Local.Transport
