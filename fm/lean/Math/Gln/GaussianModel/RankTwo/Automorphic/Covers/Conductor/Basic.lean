import Gln.GaussianModel.RankTwo.Automorphic.Covers.Conductor.LogarithmicDerivative
import Gln.GaussianModel.RankTwo.Automorphic.Covers.Conductor.PrimitiveCharacters
import Gln.GaussianModel.RankTwo.Automorphic.Covers.LocalFactors.HeckeCharacter

noncomputable section
namespace Automorphic.Conductor
open Complex Filter Topology Set MeasureTheory NumberField ComplexConjugate GaussianFoundations.Zeros.LFun GaussianFoundations.Motives.Conductors Local Module
variable {F G : Type} [Field F] [NumberField F] [Group G] [TopologicalSpace G] [MeasurableSpace G] {W : Weil F G} {d : ℕ} {f χ χ' : G → ℂ}
  {ψ φ : Hecke F} {𝔮 : Place F} {B : ℝ}

theorem symmetric_conj {Λ} (h : Λ ∈ symmetric) : conj ∘ Λ ∘ conj ∈ symmetric := by
  obtain ⟨d, n, ε, e⟩ := h
  exact ⟨fun s => by simpa using (d (conj s)).conj_conj, by simpa [map_ofNat], conj ε, fun s => by simp [e (conj s)]⟩

theorem hasScale_star {a c} (h : HasScale a c) : HasScale (star a) (conj c) := by
  obtain ⟨m, b, Λ, h, P, k, A, e⟩ := h
  refine ⟨continuous_star.measurable.comp m, by simpa, _, symmetric_conj h, _, symmetric_conj k, conj A, fun s l => ?_⟩
  have : conj (logLocalFactorProduct a (conj s)) = logLocalFactorProduct (star a) s := by
    rw [logLocalFactorProduct, map_add, LSeries, conj_tsum, arch, ← integral_conj]
    refine congr_arg₂ _ (tsum_congr fun n => ?_) (by simp [arch, k0, ← exp_conj, map_ofNat])
    have := conj_cpow n s (by simp [Real.pi_ne_zero.symm])
    rw [map_natCast] at this
    simp only [LSeries.term, apply_ite conj, map_zero, map_div₀, ← this, logCoeff, map_mul, conj_ofReal]; rfl
  simp [e (conj s) l, ← exp_conj, this]

variable (W) in
theorem conductor_star (h : IsChar d f) (y : ℝ) : W.conductor (star f) y = W.conductor f y := by
  have has {f} (h : IsChar d f) : HasScale (W.terms f) (W.scale f) := by
    obtain ⟨Λ, c⟩ := W.completed h
    exact ⟨c.measurable, ⟨_, W.norm_terms_le h.norm_le⟩, Λ, ⟨c.entire, c.eq 2 (by simp) ▸ mul_ne_zero (poles_mem _).2.1 (exp_ne_zero _),
      c.symm.imp fun _ => And.right⟩, _, poles_mem _, 0, by simpa only [add_zero] using! c.eq⟩
  have e : W.terms (star f) = star (W.terms f) := funext fun _ => integral_conj
  refine congr_arg₂ (· + ·) ((has h.star).rigid (hasScale_star (has h)) (by simp [e])).2.2 ?_
  rw [← conj_re, arch, ← integral_conj]; simp [e, arch, k1, ← exp_conj, map_ofNat]

variable (W) in
theorem measurable_terms (h : IsChar d f) : Measurable (W.terms f) := (W.completed h).choose_spec.measurable

variable (W) in
theorem abs_conductor_sub (h : IsChar d f) {s : ℂ} {R : ℝ} (p : 1 / 2 ≤ s.re) (two : 2 ≤ R) (le : ‖s‖ ≤ R) :
    |W.conductor f s - W.scale f| ≤ 36 * (d * finrank ℚ F) * Real.log R := by
  grw [LGroup.conductor, add_sub_cancel_left, abs_re_le_norm, norm_arch_le_mul_log (measurable_terms W h) (W.norm_terms_le h.norm_le) p two le]

theorem matches_star (h : W.Matches χ ψ) : W.Matches (star χ) ψ⁻¹ := ⟨h.1.star, h.2.mono fun _ e => congr_arg conj e⟩

variable (W) in
theorem matches_trivial : W.Matches 1 1 := ⟨isChar_one, .of_forall fun v => (GaussianFoundations.Statement.Hecke.one_χ v.ne_bot).symm⟩

variable (W) in
theorem matches_power (τ : ℝ) : W.Matches (fun g => exp (τ * W.pos g * I)) (.power τ ⊤ top_ne_bot) := by
  have := W.continuous_pos
  refine ⟨isChar_one_iff.2 ⟨by fun_prop, by simp [norm_exp], by simp [W.pos_mul, mul_add, add_mul, exp_add]⟩, .of_forall fun v => ?_⟩
  rw [GaussianFoundations.Statement.Hecke.power_χ, ite_eq_left ⟨v.ne_bot, GaussianFoundations.Statement.Hecke.coprime_top _⟩]
  exact .trans (by simp only [W.pos_Fr]; ring_nf) (GaussianFoundations.Statement.Hecke.ofReal_cpow_eq (pnorm_pos v) _).symm

variable (W) in
def Twist (𝔮 : Place F) (B : ℝ) (χ : G → ℂ) : Prop := ∃ ψ, Admissible 𝔮 B ψ ∧ W.Matches χ ψ

theorem within (h : Admissible 𝔮 B ψ) (two : 2 ≤ B) : Within ψ B := fun v => ⟨h.le v, by
  by_cases e : v = Units.dirichletUnitTheorem.w₀ <;> simp [e, h.odd, h.even] <;> linarith⟩

variable [W.HasLocal]

variable (W) in
theorem exists_hecke_le : ∃ C ≥ (0 : ℝ), ∀ {χ ψ} {R y : ℝ}, W.Matches χ ψ → ψ.Primitive → Within ψ R → 2 ≤ R → 4 ≤ y →
    |W.conductor χ y - W.conductor 1 y - Real.log ψ.𝔪.absNorm / 2| ≤ C * min (R / y) (Real.log (y * R)) := by
  obtain ⟨C, C0, h⟩ := exists_gamma_le F
  refine ⟨C, C0, fun {χ ψ R y} m p w two four => le_trans (le_of_eq ?_) ((abs_re_le_norm _).trans (h ψ R y two four w))⟩
  have y0 : 0 < (y : ℂ).re := four_pos.trans_le four
  have e (ψ : Hecke F) : Real.log ψ.level = Real.log (discr F).natAbs + Real.log ψ.𝔪.absNorm := by
    rw [GaussianFoundations.Statement.Hecke.level, Nat.cast_mul, Real.log_mul (by simp [discr_ne_zero]) (mod_cast ψ.absNorm_pos.ne')]
  rw [Weil.HasLocal.conductor_eq m p y0, Weil.HasLocal.conductor_eq (matches_trivial W) (GaussianFoundations.Statement.Hecke.primitive_of_top _ rfl) y0, e, e]
  congr 1; simp; ring

theorem tendsto_conductor (m : W.Matches χ ψ) (p : ψ.Primitive) :
    Tendsto (fun y : ℝ => W.conductor χ y - W.conductor 1 y) atTop (𝓝 (Real.log ψ.𝔪.absNorm / 2)) := by
  obtain ⟨C, C0, h⟩ := exists_hecke_le W
  obtain ⟨R, w, two⟩ := ((eventually_within ψ).and (eventually_ge_atTop 2)).exists
  refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' ?_ (tendsto_id.const_div_atTop (C * R)))
  filter_upwards [eventually_ge_atTop 4] with y four
  grw [Real.norm_eq_abs, h m p w two four, min_le_left, mul_div_assoc, id]

theorem constituent {α β α' β' : G → ℂ} (a : IsChar 1 α) (b : IsChar 1 β) (a' : IsChar 1 α') (b' : IsChar 1 β') (e : α + β = α' + β') :
    α' = α ∨ α' = β := by
  obtain rfl : β' = α + β - α' := by simp [e]
  have key (g h) : (α' g - α g) * (α' h - β h) + (α' g - β g) * (α' h - α h) = 0 := by
    have := b'.map_mul g h
    simp only [Pi.sub_apply, Pi.add_apply, a.map_mul, b.map_mul, a'.map_mul] at this; linear_combination -this
  refine or_iff_not_imp_left.2 fun n => funext fun h => ?_
  obtain ⟨g, n⟩ := Function.ne_iff.1 n
  have := key g g; have := key g h; clear key; grind

variable (W) in
theorem eventually_poles (h : IsChar 2 f) :
    ∀ᶠ 𝔮 : Place F in cofinite, ∀ χ ψ, W.Matches χ ψ → ψ.Primitive → ψ.𝔪 = 𝔮.asIdeal → W.poles (f * χ) = 0 := by
  let S (α) := {𝔮 : Place F | ∃ ψ, W.Matches α ψ ∧ ψ.Primitive ∧ ψ.𝔪 = 𝔮.asIdeal}
  have fin (α) : (S α).Finite := by
    obtain e | ⟨𝔮, ψ, m, p, e⟩ := (S α).eq_empty_or_nonempty
    · simp [e]
    refine (primes F (pnorm 𝔮)).finite_toSet.subset fun 𝔯 ⟨φ, m', p', e'⟩ => mem_primes.2 ((Real.log_le_log_iff (pnorm_pos _) (pnorm_pos _)).1 (le_of_eq ?_))
    simpa [e, e'] using tendsto_nhds_unique (tendsto_conductor m' p') (tendsto_conductor m p)
  have two : {α | IsChar 1 α ∧ IsChar 1 (f - α)}.Finite := by
    obtain e | ⟨α, a, b⟩ := eq_empty_or_nonempty {α | IsChar 1 α ∧ IsChar 1 (f - α)}
    · simp [e]
    exact (toFinite {α, f - α}).subset fun α' k => constituent a b k.1 k.2 (by simp)
  filter_upwards [(two.biUnion fun α _ => fin α).compl_mem_cofinite] with 𝔮 n χ ψ m p e
  refine Multiset.eq_zero_of_forall_notMem fun τ t => n ?_
  have k := matches_mul (matches_star m) (matches_power W τ)
  refine mem_biUnion ⟨k.1, ?_⟩ ⟨_, k, primitive_mul (primitive_inv p) (GaussianFoundations.Statement.Hecke.primitive_of_top _ rfl) (GaussianFoundations.Statement.Hecke.coprime_top _), by simpa⟩
  convert (W.pole (d := 1) (h.mul m.1) t).mul m.1.star using 1
  ext g; simp [sub_mul, mul_assoc (f g), mul_conj', m.1.norm_eq, mul_comm (conj _)]

theorem terms_sub_le [OpensMeasurableSpace G] (h : IsChar 2 f) (m : W.Matches χ ψ) (m' : W.Matches χ' φ) (e : ψ.n = φ.n) {η : ℝ} (p : 0 < η)
    (le : ∀ v, |ψ.t v - φ.t v| ≤ η) : ∀ᵐ ξ ∂volume.restrict (Ioi 0), ‖W.terms (f * χ) ξ - W.terms (f * χ') ξ‖ ≤ 2 * finrank ℚ F * η * ξ := by
  have k := matches_mul m (matches_star m')
  filter_upwards [Weil.HasLocal.terms_eq k, Weil.HasLocal.terms_eq (matches_trivial W), ae_restrict_mem measurableSet_Ioi] with ξ e₁ e₂ (ξ0 : 0 < ξ)
  have : IsFiniteMeasure (W.μ ξ) := ⟨(W.mass ξ).trans_lt (by simp)⟩
  have int {d f} (h : IsChar d f) : Integrable f (W.μ ξ) := .of_bound h.continuous.aestronglyMeasurable d (.of_forall h.norm_le)
  have sum (ψ : Hecke F) (g : ℂ → ℂ) : (ψ.shifts.map g).sum = ∑ v : InfinitePlace F, ∑ i ∈ .range v.mult, g (ψ.shift v + i) :=
    (map_sum (Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom g)) _ _).trans (by simp; rfl)
  have near : ∫ g, ((1 - χ * star χ' : G → ℂ) g).re ∂W.μ ξ ≤ finrank ℚ F * ((η * ξ) ^ 2 / 2) := by
    refine ((integral_re ((int isChar_one).sub (int k.1))).trans (congr_arg re (integral_sub (int isChar_one) (int k.1)))).trans_le ?_
    change (W.terms 1 ξ - W.terms _ ξ).re ≤ _
    simp only [e₁, e₂, sum, ← Finset.sum_sub_distrib, re_sum, ← InfinitePlace.sum_mult_eq, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun v _ => (Finset.sum_le_card_nsmul _ _ ((η * ξ) ^ 2 / 2) fun i _ => ?_).trans (by simp)
    have : 1 - Real.cos ((ψ.t v - φ.t v) / v.mult * ξ) ≤ (η * ξ) ^ 2 / 2 := by
      grw [← Real.one_sub_sq_div_two_le_cos, sub_sub_cancel, ← sq_abs, abs_mul, abs_div, le, Nat.abs_cast, div_le_self p.le v.one_le_mult, abs_of_pos ξ0]
    grw [← this, ← mul_le_of_le_one_left (sub_nonneg.2 (Real.cos_le_one _)) (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity : 0 ≤ i * ξ)))]
    refine le_of_eq ?_
    simp [GaussianFoundations.Statement.Hecke.shift, GaussianFoundations.Statement.Hecke.order, e, exp_re, neg_div, mul_sub, ← sub_eq_add_neg]
  have i : Integrable (fun g => ((1 - χ * star χ' : G → ℂ) g).re) (W.μ ξ) := ((int isChar_one).sub (int k.1)).re
  grw [LGroup.terms, LGroup.terms, ← integral_sub (int (h.mul m.1)) (int (h.mul m'.1)),
    norm_integral_le_of_norm_le ((integrable_const (η * ξ)).fun_add (i.const_mul (2 / (η * ξ))))]
  · grw [integral_add (integrable_const _) (i.const_mul _), integral_const, integral_const_mul, near, smul_eq_mul,
      show (W.μ ξ).real univ ≤ finrank ℚ F by simpa using! ENNReal.toReal_mono (by simp) (W.mass ξ)]
    field_simp; linarith
  refine .of_forall fun g => ?_
  have : ((1 - χ * star χ' : G → ℂ) g).re = ‖χ g - χ' g‖ ^ 2 / 2 := by
    rw [← normSq_eq_norm_sq, normSq_sub, normSq_eq_norm_sq, normSq_eq_norm_sq, m.1.norm_eq, m'.1.norm_eq]; simp; ring
  grw [this, Pi.mul_apply, Pi.mul_apply, ← mul_sub, norm_mul, h.norm_le]
  push_cast; field_simp; nlinarith [sq_nonneg (‖χ g - χ' g‖ - η * ξ)]

end Automorphic.Conductor
