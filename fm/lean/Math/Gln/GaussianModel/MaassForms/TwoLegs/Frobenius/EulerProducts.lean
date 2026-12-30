import Gln.GaussianModel.MaassForms.TwoLegs.Frobenius.InducedRepresentation
import Gln.GaussianModel.MaassForms.TwoLegs.Frobenius.QuadraticEulerFactors
import Gln.GaussianModel.Foundations.Motives.Conductors.CrossingMeasures
import Gln.GaussianModel.Foundations.Motives.Crossings.InertiaFrobenius

noncomputable section
namespace Maass.Legs.Frobenius
open GaussianFoundations GaussianFoundations.Integers Filter Topology MeasureTheory NumberField ComplexConjugate
open GaussianFoundations.Ideles (U pos Place pnorm primeClass)
open GaussianFoundations.Cross (classes)
open GaussianFoundations.Motives.Conductors (slice slice_univ exists_terms exists_completes completes_product vonMangoldt_pow)

variable {F : Type} [Field F] [NumberField F] {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} {ℓ p j M : ℕ}
  {A : Artin F N ℓ} {χ : Cl F →ₜ* Circle} {z w g : Z} {c : Cl F} {H : Subgroup Z} {κ : Measure Z} {t : ℝ} {𝔭 𝔮 : Place F}

theorem conj_mem_classes (m : z ∈ classes H t) (g : Z) : g * z * g⁻¹ ∈ classes H t := by
  obtain ⟨a, u, m, e, rfl⟩ := m
  exact ⟨g * a, u, m, e, by group⟩

theorem exists_conj_pow (a : z ∈ classes H t) (b : w ∈ classes H (j * t)) : ∃ g, ∃ i ∈ classes H 0, w = g * z ^ j * g⁻¹ * i := by
  obtain ⟨a, θ, m, e, rfl⟩ := a; obtain ⟨b, u, k, f, rfl⟩ := b
  exact ⟨b * a⁻¹, _, ⟨b, (θ ^ j)⁻¹ * u, mul_mem (inv_mem (pow_mem m j)) k, by simp [e, f], rfl⟩, by rw [conj_pow]; group⟩

variable (N) in
structure Decomposes (κ : Measure Z) (p : ℕ) (H : Subgroup Z) : Prop where
  fills : ∀ j > (0 : ℕ), ∀ᵐ z ∂slice κ p j, z ∈ classes H (j * Real.log p)
  periods (v : L.Place) : (¬∀ t, ∃ u ∈ N.act.periods v, Z.pos u = t) → ∀ z ∈ N.act.periods v, Z.pos z = Real.log p → z ∈ classes H (Real.log p)

variable (N) in
structure Setting (κ : Measure Z) : Prop where
  zeros : ∃ (𝓔 : Zeros.Energy Z) (S : Zeros.Spectrum Z), 𝓔.Crosses κ ∧ S.Gives 𝓔 ∧ S.Integral
  full : Zeros.Full κ
  small : ∀ V ∈ 𝓝 (1 : Z), ∀ᶠ p : ℕ in atTop, p.Prime → ∃ H, Decomposes N κ p H ∧ ∀ u ∈ H, Z.pos u = 0 → u ∈ V

namespace Setting
variable (s : Setting N κ)
include s

variable (A) in
theorem unramified (n : M ≠ 0) : ∀ᶠ p : ℕ in atTop, p.Prime → ∃ H, Decomposes N κ p H ∧ ∀ i ∈ classes H 0, ∃ c ∈ U F M, (i, c) ∈ A.rel := by
  obtain ⟨V, nhds, small⟩ := exists_small A n
  obtain ⟨r, pos, sub⟩ := Metric.mem_nhds_iff.1 nhds
  refine (s.small _ (Metric.ball_mem_nhds 1 pos)).mono fun p h hp => (h hp).imp fun H => And.imp_right fun near i ⟨g, u, m, z, e⟩ =>
    small _ (Subgroup.forall_mem_zpowers.2 fun k => sub ?_) i (Subgroup.mem_zpowers i)
  rw [← e, conj_zpow, Metric.mem_ball, Crossings.dist_conj]
  exact near _ (zpow_mem m k) (by simp [z])

theorem finite (hp : p.Prime) (pos : 0 < j) : IsFiniteMeasure (slice κ p j) := ⟨by simp [slice_univ s.full hp pos]⟩

theorem real_univ (hp : p.Prime) (pos : 0 < j) : (slice κ p j).real .univ = Real.log p := by simp [Measure.real, slice_univ s.full hp pos, hp.log_pos.le]

theorem integrable {E : Type} [NormedAddCommGroup E] {f : Z → E} (hp : p.Prime) (c : Continuous f) : Integrable f (slice κ p 1) := by
  have := s.finite hp one_pos
  obtain ⟨C, le⟩ := (Crossings.isCompact_level (Z := Z) ((1 : ℕ) * Real.log p)).exists_bound_of_continuousOn c.continuousOn
  exact .of_bound c.aestronglyMeasurable C (ae_restrict_of_forall_mem (Crossings.measurableSet_level _) le)

theorem eq_zero {f : Z → ℂ} (hp : p.Prime) (c : Continuous f) (n : ∀ z, 0 ≤ (f z).re) (e : ∫ z, f z ∂slice κ p 1 = 0) (m : z ∈ (slice κ p 1).support) :
    (f z).re = 0 :=
  Measure.support_subset_of_isClosed (t := {z | (f z).re = 0}) (isClosed_eq (by fun_prop) continuous_const)
    ((integral_eq_zero_iff_of_nonneg n (s.integrable hp (by fun_prop))).1 ((integral_re (s.integrable hp c)).trans (by simp [e]))) m

variable (two : Module.finrank ℚ F = 2)
include two

theorem large (h : Adapted A χ) {ψ : Statement.Hecke F} (same : ∀ᶠ v : Place F in cofinite, ψ.χ v.asIdeal = χ (primeClass v)) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ j > 0, ∀ᵐ z ∂slice κ p j, Real.log p * ind A (χ ·) z = ψ.mangoldt (p ^ j) := by
  obtain ⟨M, n, triv⟩ := Ideles.exists_U_le_ker χ
  filter_upwards [s.unramified A n, eventually_above (same.and (A.frob n)), eventually_splits two] with p dec frob cases hp j pos
  obtain ⟨H, dec, tame⟩ := dec hp
  replace frob {𝔭 : Place F} {f : ℕ} (nz : f ≠ 0) (e : pnorm 𝔭 = p ^ f) : ψ.χ 𝔭.asIdeal = χ (primeClass 𝔭) ∧
      ∃ z ∈ classes H (Real.log p), (z ∈ A.group ↔ f = 1) ∧ ∃ u ∈ U F M, (z ^ f, primeClass 𝔭 * u) ∈ A.rel := by
    obtain ⟨same, q, k, v, e', moves, z, m, pos, r⟩ := frob 𝔭 (e ▸ Nat.le_self_pow nz p)
    obtain rfl : p = q := (Nat.prime_dvd_prime_iff_eq hp q.2).1 (hp.dvd_of_dvd_pow (n := k) (e' ▸ e ▸ dvd_pow_self p nz))
    obtain rfl : f = k := Nat.pow_right_injective hp.two_le (e.symm.trans e')
    exact ⟨same, z, dec.periods v moves z m pos, r⟩
  suffices ∃ z ∈ classes H (Real.log p), Real.log p * ind A (χ ·) (z ^ j) = ψ.mangoldt (p ^ j) by
    obtain ⟨z, m, e⟩ := this
    filter_upwards [dec.fills j pos] with w mw
    obtain ⟨g, i, k, rfl⟩ := exists_conj_pow m mw
    rwa [h.ind_mul fun g => (tame _ (conj_mem_classes k g)).imp fun c r => ⟨r.2, triv c r.1⟩, h.ind_conj]
  obtain ⟨𝔭, 𝔮, ne, a, b⟩ | ⟨𝔭, a⟩ := cases hp
  · obtain ⟨e, z, m, -, u, mu, r⟩ := frob one_ne_zero (a.trans (pow_one p).symm)
    obtain ⟨e', z', m', -, u', mu', r'⟩ := frob one_ne_zero (b.trans (pow_one p).symm)
    obtain ⟨g, i, k, rfl⟩ := exists_conj_pow (j := 1) (w := z') m (by simpa)
    obtain ⟨c, mc, k⟩ := tame i k
    rw [pow_one] at r
    replace r' : (g * z * g⁻¹, primeClass 𝔮 * u' / c) ∈ A.rel := by simpa using div_mem r' k
    have out : g ∉ A.group := fun m => one_ne_zero (Ideles.independent (N := 1) (m := 1) (n := 1) ne (by
      convert mul_mem (units_le (div_mem_units A (rel_conj A m r) r')) (Ideles.U_le (one_dvd M) (div_mem (div_mem mu' mc) mu)) using 1
      rw [mul_div_assoc _ u', mul_div_mul_comm, mul_assoc, div_mul_div_cancel, div_self', mul_one, zpow_one, zpow_one])).1
    refine ⟨z, m, ?_⟩
    rw [mangoldt_split two hp ψ pos ne a b, h.ind_eq (z := z ^ j) (c := (primeClass 𝔭 * u) ^ j) (c' := (primeClass 𝔮 * u' / c) ^ j) out (pow_mem r j)
      (by rw [← conj_pow]; exact pow_mem r' j)]
    simp [e, e', triv _ mu, triv _ mu', triv _ mc]
  · obtain ⟨e, z, m, out, u, mu, r⟩ := frob two_ne_zero a
    replace out : z ∉ A.group := by simp [out]
    refine ⟨z, m, ?_⟩
    have r k : (z ^ (2 * k), (primeClass 𝔭 * u) ^ k) ∈ A.rel := by rw [pow_mul]; exact pow_mem r k
    rw [mangoldt_inert two hp ψ pos a]
    obtain ⟨k, rfl | rfl⟩ := j.even_or_odd'
    · rw [h.ind_eq out (r k) (by rw [(Commute.self_pow z _).eq, mul_inv_cancel_right]; exact r k), ← two_mul]
      simp [e, triv _ mu]
    · rw [ind_off A _ (by simp [pow_succ, mul_mem_group, out, A.mem_group.2 ⟨_, r k⟩])]; simp

variable [Zeros.Riemann] (hp : p.Prime) (ne : 𝔭 ≠ 𝔮) (a : pnorm 𝔭 = p) (b : pnorm 𝔮 = p)
include hp ne a b

theorem integral_ind (h : Adapted A χ) (triv : ∀ u ∈ units F p, χ u = 1) :
    ∫ z, ind A (χ ·) z ∂slice κ p 1 = Real.log p * (χ (primeClass 𝔭) + χ (primeClass 𝔮)) := by
  obtain ⟨𝓔, S, crosses, gives, int⟩ := s.zeros
  obtain ⟨ψ, m, Λ, xi, same, unram⟩ := exists_xi χ h.eq_zero
  obtain ⟨ι, _, ρ, irr, sum⟩ := h.rep.char_eq_sum
  obtain ⟨α, n, obeys, -, terms⟩ := exists_terms crosses gives int h.rep (fun i => ⟨_, irr i, rfl⟩) sum
  obtain ⟨β, c, terms'⟩ := exists_completes xi
  rw [h.rep.integral_char] at obeys
  rw [h.char_rep] at terms
  obtain ⟨e, -⟩ := (completes_product obeys.formula).rigid c (by
    filter_upwards [s.large two h same] with p t hp j pos
    refine mul_left_cancel₀ (a := (Real.log p * Real.log p : ℂ)) (mod_cast (mul_pos hp.log_pos hp.log_pos).ne') ?_
    have := integral_congr_ae (t hp j pos)
    rw [integral_const_mul, integral_const, s.real_univ hp pos, terms p hp j pos, ← terms', vonMangoldt_pow hp pos] at this
    simpa only [mul_assoc, Complex.real_smul] using this)
  rw [terms p hp 1 one_pos, e _ (hp.isPrimePow.pow one_ne_zero), terms', mangoldt_split two hp ψ one_pos ne a b,
    unram p triv 𝔭 (mem_of_eq (j := 1) (by simpa)), unram p triv 𝔮 (mem_of_eq (j := 1) (by simpa)), pow_one, pow_one]

variable (A) in
theorem of_support (m : g * z * g⁻¹ ∈ (slice κ p 1).support) : ∃ 𝔯 : Place F, pnorm 𝔯 = p ∧ ∃ u ∈ unitsAt F p, (z, primeClass 𝔯 * u) ∈ A.rel := by
  let X : Submonoid (Cl F → ℂ) := ⟨⟨{P | ∃ χ, Adapted A χ ∧ (∀ u ∈ units F p, χ u = 1) ∧ P = fun c => (χ c : ℂ)}, by
    rintro _ _ ⟨χ, h, k, rfl⟩ ⟨η, h', k', rfl⟩
    exact ⟨χ * η, fun t c r => by simp [h t c r, h' t c r], fun u m => by simp [k u m, k' u m], rfl⟩⟩, 1, fun _ _ _ => rfl, fun _ _ => rfl, rfl⟩
  have key {P} (m : P ∈ Algebra.adjoin ℂ (X : Set (Cl F → ℂ))) : Continuous (ind A P) ∧ ind A P (g * z * g⁻¹) = ind A P z ∧
      ∫ z, ind A P z ∂slice κ p 1 = Real.log p * (P (primeClass 𝔭) + P (primeClass 𝔮)) := by
    rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, Submonoid.closure_eq] at m
    induction m using Submodule.span_induction with
    | mem P m =>
      obtain ⟨χ, h, k, rfl⟩ := m
      exact ⟨h.char_rep ▸ h.rep.continuous_char, h.ind_conj g z, s.integral_ind two hp ne a b h k⟩
    | zero => simp [show ind A 0 = 0 by ext; simp [ind, value], continuous_zero]
    | add P Q _ _ h k =>
      rw [show ind A (P + Q) = ind A P + ind A Q by ext; simp only [ind, value, Pi.add_apply]; split_ifs <;> ring]
      exact ⟨h.1.add k.1, by simp [h.2.1, k.2.1], by simp only [Pi.add_apply, integral_add (s.integrable hp h.1) (s.integrable hp k.1), h.2.2, k.2.2]; ring⟩
    | smul c P _ h =>
      rw [show ind A (c • P) = c • ind A P by ext; simp only [ind, value, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring]
      exact ⟨h.1.const_smul c, by simp [h.2.1], by simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul, h.2.2]; ring⟩
  have ex : ∃ c, (z, c) ∈ A.rel := A.mem_group.1 (by_contra fun no => by
    obtain ⟨c, e, int⟩ := key (one_mem _)
    have := s.eq_zero (f := fun z => 2 - ind A 1 z) hp (by fun_prop) (fun z => by simp only [ind, value]; split_ifs <;> norm_num)
      (by rw [integral_sub (s.integrable hp continuous_const) (s.integrable hp c), int, integral_const, s.real_univ hp one_pos]; norm_num) m
    simp [e, ind_off A _ no] at this)
  by_contra! no
  have far {𝔯 : Place F} (e : pnorm 𝔯 = p) : ∃ f : Cl F → ℝ, (fun c => (f c : ℂ)) ∈ Algebra.adjoin ℂ (X : Set (Cl F → ℂ)) ∧ (∀ c, 0 ≤ f c) ∧
      f (primeClass 𝔯) = 0 ∧ 0 < f ex.choose := by
    have zero : pos (ex.choose / primeClass 𝔯) = 0 := by
      have : Z.pos (g * z * g⁻¹) = _ := (Crossings.isCompact_level _).isClosed.closure_subset (Measure.support_restrict_subset m).1
      simpa [e, ← A.pos_eq ex.choose_spec, sub_eq_zero] using this
    obtain ⟨η, triv, n⟩ := exists_separating (p := p) (q := ℓ) zero fun m => by
      obtain ⟨u, mu, v, mv, eq⟩ := Subgroup.mem_sup.1 m
      exact no 𝔯 e u mu (by simpa [eq_div_of_mul_eq' eq, ← mul_div_assoc] using div_mem ex.choose_spec (A.ker.2 mv))
    obtain ⟨χ, h, same⟩ := exists_adapted A fun u m => triv u (Subgroup.mem_sup_right m)
    have k u (m : u ∈ units F p) : χ u = 1 := (same u (Ideles.pos_of_U (units_le m))).trans (triv u (Subgroup.mem_sup_left m))
    refine ⟨fun c => Complex.normSq (χ c - χ (primeClass 𝔯)), ?_, fun _ => Complex.normSq_nonneg _, by simp,
      Complex.normSq_pos.2 (sub_ne_zero.2 fun e => n (by rw [← same _ zero, map_div, Circle.ext e, div_self']))⟩
    have sub P (m : P ∈ X) := sub_mem (Algebra.subset_adjoin (R := ℂ) m) (Subalgebra.algebraMap_mem _ (P (primeClass 𝔯)))
    convert mul_mem (sub _ ⟨χ, h, k, rfl⟩) (sub (fun c => conj (χ c : ℂ)) ⟨χ⁻¹, fun t c r => inv_eq_one.2 (h t c r), fun u m => inv_eq_one.2 (k u m),
      funext fun c => (Circle.coe_inv_eq_conj _).symm⟩) using 1
    ext c; simp [← Complex.mul_conj]
  obtain ⟨f, mf, nf, zf, pf⟩ := far a; obtain ⟨k, mk, nk, zk, pk⟩ := far b
  obtain ⟨c, e, int⟩ := key (P := fun c => (f c : ℂ) * k c) (mul_mem mf mk)
  have nonneg w : 0 ≤ (value A (fun c => (f c : ℂ) * k c) w).re := by unfold value; split_ifs <;> simp [mul_nonneg (nf _) (nk _)]
  have := s.eq_zero hp c (fun _ => add_nonneg (nonneg _) (nonneg _)) (by simp [int, zf, zk]) m
  rw [e] at this
  exact (add_pos_of_pos_of_nonneg (by simpa [value, ex] using mul_pos pf pk) (nonneg _)).ne' this

end Setting
end Maass.Legs.Frobenius
