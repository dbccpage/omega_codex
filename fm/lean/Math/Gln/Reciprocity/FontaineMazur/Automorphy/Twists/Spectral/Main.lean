import Gln.Reciprocity.FontaineMazur.Automorphy.Twists.Lift.Main
import Gln.Reciprocity.FontaineMazur.Automorphy.Twists.Spectral.HeckeEigenvalue
import Gln.Reciprocity.FontaineMazur.Automorphy.Twists.Spectral.HeckeAction

noncomputable section

open NumberField MeasureTheory Matrix Filter Topology UnitaryLift
open SymplecticTransfer (UniT supA eA rt schur lastZ normalizedHaar qv FSmooth IsCasselmanShalika δnh)
open AdelicSymplecticBasics (Fv)
open scoped Classical

namespace FontaineMazurTheory.Automorphy.Twists.Outer

section

variable {E : Type} [Field E] [NumberField E] {n r : ℕ}

theorem prod_padded {ι : Type} [Fintype ι] (hr : n ≤ r) (b : Place E → Fin n → ℂ) (t : Place E → ι → ℂ) (w) (x : ℂ) :
    ∏ i, (1 - tensor (padded r b) t w i * x) = ∏ i, (1 - tensor b t w i * x) := by
  simp only [Fintype.prod_prod_type, tensor]
  refine (Fintype.prod_of_injective _ (Fin.castLE_injective hr) _ _ (fun i hi => ?_) fun i => by simp [padded]).symm
  have : ¬i < n := fun h => hi ⟨⟨i, h⟩, rfl⟩
  simp [padded, this]

def weight (r : ℕ) (F : ℂ → ℂ) (t₀ t : ℝ) : ℂ := Real.exp (-((r + 1) / 2 * t)) * lineIntegral F (farRight r) (t₀ + t)

theorem le_farRight (r : ℕ) : (r : ℝ) + 3 ≤ farRight r := by norm_cast; unfold farRight; omega

theorem exists_weight {F : ℂ → ℂ} (strip : ∀ A ≥ farRight r, ∃ C, OnStrip 2 A C F) (ne : F 2 ≠ 0) :
    ∃ t₀, IsWeight (farRight r) (weight r F t₀) := by
  have far := le_farRight r; have r0 := r.cast_nonneg (α := ℝ)
  have two : (2 : ℝ) ≤ farRight r := by linarith
  obtain ⟨C, h⟩ := strip _ le_rfl
  obtain ⟨t₀, ht⟩ := h.exists_ne_zero ⟨two, le_rfl⟩ ⟨le_rfl, two⟩ ne
  have := h.continuous ⟨two, le_rfl⟩
  refine ⟨t₀, by unfold weight; fun_prop, by simpa [weight], fun κ hκ => ?_⟩
  obtain ⟨C, h⟩ := strip κ hκ
  have hκ : (farRight r : ℝ) ≤ κ := mod_cast hκ
  have le := h.norm_lineIntegral_le (κ' := κ - (r + 1) / 2) ⟨two, hκ⟩ ⟨by linarith, by linarith⟩
  generalize C * _ = B at le
  refine ⟨B * Real.exp (-((κ - (r + 1) / 2) * t₀)), fun t => ?_⟩
  grw [weight, norm_mul, le, Complex.norm_of_nonneg (Real.exp_nonneg _), mul_left_comm, mul_assoc, ← Real.exp_add,
    ← Real.exp_add]
  exact le_of_eq (by ring_nf)

theorem integral_eq_weight (F : ℂ → ℂ) (t₀ x d : ℝ) :
    ∫ τ : ℝ, Real.exp ((r + 1) / 2 * x) * onLine F (farRight r) (t₀ - x) τ *
      Complex.exp (-(((farRight r : ℝ) + τ * Complex.I + (r + 1) / 2) * d)) = weight r F t₀ (d - x) := by
  rw [weight, lineIntegral, ← integral_const_mul, show t₀ + (d - x) = t₀ - x + d by ring]
  congr 1; ext τ
  rw [onLine_add, mul_assoc, mul_left_comm, mul_left_comm (Real.exp _ : ℂ)]
  simp only [Complex.ofReal_exp, ← Complex.exp_add]
  congr 2; push_cast; ring

variable [IsCMField E] {M N q₁ q : ℕ} {ψ : UnramifiedTraceCharacter E} {b : Place E → Fin n → ℂ} {f : ∀ v : V E, LocalOddUnitary r v → ℂ} {m : BorelRadicalQuotientMeasure E r}
  {κ : ℝ} {σ₀ : Sigma0 ψ r κ}

theorem Setting.exists_pair (S : Setting ψ M N q₁ q f (padded r b)) (hr : n ≤ r) (le : ∀ w i, ‖padded r b w i‖ ≤ 1)
    (hU : Unr E) (glob : UnitaryWhittaker.Glob ψ m) (h34 : UnitaryWhittaker.RealPlaceWhittakerVectorBound m σ₀ 0) (h35 : UnitaryWhittaker.UnfoldingIdentity m σ₀) (t : UnitaryWhittaker.ArchimedeanTestVectors σ₀) {Γ L : ℂ → ℂ}
    (hL : ∀ s : ℂ, 2 ≤ s.re → L s ≠ 0 ∧ HasProd (fun v => (asai (padded r b) s v)⁻¹) (L s)) {t₀ x η : ℝ} (hη : 0 ≤ η)
    (int : Integrable (onLine (Γ * L) (farRight r) (t₀ - x)))
    (bound : ∀ σ 𝒲, HasType m σ₀ M q₁ q σ 𝒲 → (∀ v, IsOver M v → ∃ W ∈ 𝒲 v, OddUnitaryWhittakerIntegral W (f v) ≠ 0) →
      ∃ τ F, HasParameters N 𝒲 τ ∧ ‖Real.exp ((r + 1) / 2 * x) * lineIntegral F (farRight r) (t₀ - x)‖ ≤ η ∧
        ∀ s : ℂ, 2 ≤ s.re → F s = Γ s * ∏' w, (∏ i, (1 - tensor b τ w i * (qv w : ℂ) ^ (-s)))⁻¹) :
    ∃ 𝒲₀ 𝒲, IsExtension M q₁ q (profile M t.w f) (cells ψ M 0) 𝒲₀ ∧ IsExtension M q₁ q (profile M t.w f)
      (fun y => weight r (Γ * L) t₀ (outerDegree M y - x) * cells ψ M (padded r b) y) 𝒲 ∧ Continuous (poincare 𝒲) ∧
      eLpNorm (poincare 𝒲) 2 (m.μ.restrict m.D) ≤ .ofReal η * eLpNorm (poincare 𝒲₀) 2 (m.μ.restrict m.D) := by
  obtain ⟨h₀, one⟩ : ∃ h₀ : ℝ → ℂ, ∫ τ, h₀ τ = 1 := ⟨(Set.Ioc 0 1).indicator fun _ => 1, by simp⟩
  have fw₀ : UnitaryWhittaker.IsLocalFunctionFamily ψ fun _ => family ψ M q₁ q f 0 0 :=
    (congrArg (UnitaryWhittaker.IsLocalFunctionFamily ψ) (funext₂ fun _ _ => S.zero.family_of_zero (fun _ => rfl) _)).mp S.zero.fw
  have ext₀ := S.zero.isExtension glob h34 t (s := fun _ => 0) fw₀ (h := h₀) (V := fun _ => 1) (by simpa)
  simp only [one_mul] at ext₀
  refine ⟨_, _, ext₀, S.isExtension glob h34 t S.fw (integral_eq_weight (Γ * L) t₀ x),
    eLpNorm_poincare_le hU glob h34 h35 t S.fw fw₀ (int.const_mul _) (.of_integral_ne_zero (by simp [one])) hη
      fun σ 𝒲 cusp generic comp contains => ?_⟩
  by_cases! meets : ∃ v, ∀ W ∈ 𝒲 v, ∀ s, OddUnitaryWhittakerIntegral W (family ψ M q₁ q f (padded r b) s v) = 0
  · obtain ⟨v, zero⟩ := meets
    refine ⟨0, by simpa, fun W hW mul _ => ?_⟩
    simp only [fun τ => UnitaryConverseTheorem.SectionFamilyProducts.tprod_zero (mul τ) (zero _ (hW v) _), mul_zero, zero_mul, integral_zero]
  choose X mem s ne using meets
  obtain ⟨τ, F, hτ, small, hF⟩ := bound σ 𝒲 ⟨cusp, generic, comp, contains, fun v hv =>
    (S.outer v hv).exists_fixed (s := s v) (comp.1 v) (mem v) (by simpa only [family, if_neg hv] using ne v)⟩
    fun v hv => ⟨_, mem v, by simpa only [family, if_pos hv] using ne v⟩
  refine ⟨_, small, fun W hW mul mul₀ => ?_⟩
  rw [integral_mul_const, one, one_mul, lineIntegral, ← integral_const_mul, ← integral_mul_const]
  congr 1; ext y
  have re : 3 ≤ ((farRight r : ℝ) + y * Complex.I).re := by
    simpa using (le_add_of_nonneg_left r.cast_nonneg).trans (le_farRight r)
  have re' := (by norm_num : (2 : ℝ) ≤ 3).trans re
  have eq := S.tprod_eq le comp.1 hτ hW re (hL _ re').1 (hL _ re').2 (mul y) (mul₀ 0)
  simp only [prod_padded hr] at eq
  simp only [onLine, Pi.mul_apply, hF _ re']
  generalize (farRight r : ℝ) + y * Complex.I = z at eq ⊢
  linear_combination (Real.exp ((r + 1) / 2 * x) * Γ z * Complex.exp (z ^ 2 - z * (t₀ - x : ℝ))) * eq

end

end Outer

open Outer

variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n M p : ℕ} {a : Place E → Fin n → ℂ}

theorem smallPoincare (bad : AreBadPrimes E M p) (ha : IsUnitary a) (ν : ℕ) :
    ∃ ν', ∀ r > n, TwistBound a M p r ν → SmallPoincare a M p r ν' := by
  refine ⟨20 * ν, fun r hr twists => ?_⟩
  obtain ⟨ψ, std⟩ := exists_standardPsi E
  obtain ⟨⟨m⟩, glob⟩ := UnitaryWhittaker.endGlob_all E r ψ bad.unramified (by omega)
  have odd (v : V E) := odd_of_not_isOver (v := v) std bad.two_dvd bad.discr_dvd
  have divides {w : Place E} {k} (d : k ∣ M * p) (h : Divides w k) : Divides w (M * p) :=
    Ideal.mem_of_dvd _ (Nat.cast_dvd_cast d) h
  have le (w i) : ‖padded r (off (M * p) a) w i‖ ≤ 1 := by
    unfold padded off; split_ifs <;> simp [ha _ _]
  have far := le_farRight r; have r0 := r.cast_nonneg (α := ℝ)
  have two : 2 ≤ farRight r := by unfold farRight; omega
  refine ⟨m, _, farRight r, isUnitCell odd std (by omega), fun A hA => ?_⟩
  obtain ⟨κ, σ₀, t, f, c₁, h34, h35, inner, prof, central, Γ, diff, Γne, bound⟩ := exists_inner bad std (by omega) twists m A
  obtain ⟨L, B, hL⟩ := exists_asai le
  have strip (A) (hA : A ≥ farRight r) : ∃ C, OnStrip 2 A C (Γ * L) := by
    obtain ⟨C, hC, -⟩ := bound A (two.trans hA)
    refine ⟨C * B, fun s hs => (diff.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (one_lt_two.trans_le hs.1))).mul (hL s hs.1).1, fun s hs => ?_⟩
    rw [mul_right_comm]
    exact norm_mul_le_of_le (hC s hs.1 hs.2) (hL s hs.1).2.2.1
  obtain ⟨t₀, hV⟩ := exists_weight strip (mul_ne_zero Γne (hL 2 (by simp)).2.1)
  obtain ⟨C, -, hC⟩ := bound (2 * A) (by omega)
  refine ⟨_, _, c₁, |C| * (Real.exp ((2 * A) ^ 2) * √(2 * Real.pi)) * Real.exp (2 * A * t₀), prof, hV, central,
    fun c hc x hx => ?_⟩
  have S : Setting ψ M (M * p) (p ^ c₁) (p ^ c) f (padded r (off (M * p) a)) :=
    { standard := std, two_dvd := bad.two_dvd, dvd := dvd_mul_right .., pos := Nat.mul_pos bad.pos bad.prime.pos, inner
      outer v hv := ⟨UnitaryLift.tOK E ψ bad.unramified v, odd v hv, pow_dvd_pow p hc, pow_ne_zero _ bad.prime.ne_zero,
        fun w => Finset.prod_eq_zero (Finset.mem_univ (⟨n, hr⟩ : Fin r)) (by simp [padded]), fun _ => le _⟩
      eq_zero w hw := by ext i; simp [padded, off, hw]
      unit v hv w := by
        rw [Nat.cast_pow, norm_pow, norm_natCast_eq_one fun h => hv ((isOver_iff w).2 (divides (dvd_mul_left ..) h)), one_pow] }
  rw [lower_cells std odd bad.discr_dvd hr (b := off (M * p) a) fun w hw => if_pos (divides (dvd_mul_right ..) hw)]
  refine S.exists_pair hr.le le bad.unramified (glob m) h34 h35 t (fun s hs => ⟨(hL s hs).2.1, (hL s hs).2.2.2⟩)
    (by positivity) ((strip _ le_rfl).choose_spec.integrable ⟨mod_cast two, le_rfl⟩ _) fun σ 𝒲 type meets => ?_
  obtain ⟨τ, hτ, F, entire, hF, small⟩ := hC c hc σ 𝒲 type meets
  refine ⟨τ, F, hτ, ?_, hF⟩
  have hA : (farRight r : ℝ) ≤ A := mod_cast hA
  have wide : OnStrip (-(2 * A)) (2 * A) (|C| * p ^ (20 * ν * c * A)) F := ⟨fun s _ => entire s, fun s hs => by
    grw [small s (by push_cast; exact abs_le.2 hs), ← le_abs_self C, show 10 * ν * c * (2 * A) = 20 * ν * c * A by ring]⟩
  grw [norm_mul, wide.norm_lineIntegral_le ⟨by linarith, by linarith⟩ ⟨le_rfl, by linarith⟩,
    Complex.norm_of_nonneg (Real.exp_nonneg _), neg_sq, mul_left_comm, ← Real.exp_add,
    show (r + 1) / 2 * x + -(-(2 * A) * (t₀ - x)) ≤ 2 * A * t₀ + -(A * x) by nlinarith, Real.exp_add]
  exact le_of_eq (by ring)

end FontaineMazurTheory.Automorphy.Twists
