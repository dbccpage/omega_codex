import Gln.Results.Clauses.AutomorphicForms.CuspFormCorrespondence.Steps
import Gln.Reciprocity.LocalLanglands.GodementJacquet.Measure
import Gln.Reciprocity.LocalLanglands.GodementJacquet.Germs
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Main

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Complex MeasureTheory Polynomial
open scoped Classical ComplexConjugate

namespace MainClauses.ArithmeticGeometry.Dict
open WeilDeligneTheory GeneralLinearForms.MainStatements₂
open GeneralLinearForms.SatakeSystemBackground (eulerFactorPolynomial qs)

namespace Zeta

theorem eq_of_far {q : ℝ} (pos : 0 < q) {f g : ℂ → ℂ} (hf : LocalFactorsTheory.IsLaurentPolynomialInPower q f) (hg : LocalFactorsTheory.IsLaurentPolynomialInPower q g) (h : ∀ᶠ s in LocalLanglandsTheory.Germ.far, f s = g s) : f = g := by
  have q0 : (q : ℂ) ≠ 0 := ofReal_ne_zero.2 pos.ne'
  have ne (s : ℂ) : (q : ℂ) ^ s ≠ 0 := fun e => q0 ((cpow_eq_zero_iff _ _).1 e).1
  have d : Differentiable ℂ fun s : ℂ => (q : ℂ) ^ s := differentiable_id.const_cpow (.inl q0)
  have ent {f : ℂ → ℂ} (hf : LocalFactorsTheory.IsLaurentPolynomialInPower q f) : AnalyticOnNhd ℂ f Set.univ := by
    obtain ⟨P, N, e⟩ := hf
    have : f = fun s => P.eval ((q : ℂ) ^ s) / ((q : ℂ) ^ s) ^ N := funext fun s => eq_div_of_mul_eq (pow_ne_zero _ (ne s)) (e s)
    rw [this, analyticOnNhd_univ_iff_differentiable]
    exact (P.differentiable.comp d).div (d.pow N) fun s => pow_ne_zero _ (ne s)
  obtain ⟨x, hx⟩ := LocalLanglandsTheory.Germ.far_iff.1 h
  refine (ent hf).eq_of_eventuallyEq (ent hg) (z₀ := (x + 1 : ℝ)) ?_
  exact Filter.mem_of_superset ((isOpen_lt continuous_const continuous_re).mem_nhds (show x < ((x + 1 : ℝ) : ℂ).re by rw [ofReal_re]; exact lt_add_one x)) hx

theorem eval_eulP (β : Multiset ℂ) (z : ℂ) : (AutomorphicTensorProduct.eulerPolynomial₂ β).eval z = eulerFactorPolynomial β z := by
  simp [AutomorphicTensorProduct.eulerPolynomial₂, eulerFactorPolynomial, eval_multiset_prod]

variable {K : Type} [Field K] [NumberField K] {v : RamanujanSelberg.Pl K} {n : ℕ}

theorem quot_unique {P : ℂ[X]} {Z e e' : ℂ → ℂ} (h : AutomorphicRepresentationsGL.Quot v P Z e) (h' : AutomorphicRepresentationsGL.Quot v P Z e') : e = e' :=
  eq_of_far (SymplecticTransfer.residueCard_pos₃ v) h.1 h'.1 (((LocalLanglandsTheory.Germ.far_iff.2 h.2).and (LocalLanglandsTheory.Germ.far_iff.2 h'.2)).mono fun _ b => b.1.trans b.2.symm)

theorem laurent1 {F : ℂ → ℂ} (h : F ∈ laurent v) : LocalFactorsTheory.IsLaurentPolynomialInPower (SymplecticTransfer.qv v) F := by
  have q0 : (SymplecticTransfer.qv v : ℂ) ≠ 0 := ofReal_ne_zero.2 (SymplecticTransfer.residueCard_pos₃ v).ne'
  have ne (s : ℂ) : (SymplecticTransfer.qv v : ℂ) ^ s ≠ 0 := fun e => q0 ((cpow_eq_zero_iff _ _).1 e).1
  have e (s : ℂ) : qs v s = ((SymplecticTransfer.qv v : ℂ) ^ s)⁻¹ := cpow_neg _ _
  induction h using Submodule.span_induction with
  | mem F m =>
    obtain ⟨j, rfl⟩ := m
    obtain ⟨j, rfl | rfl⟩ := j.eq_nat_or_neg
    · exact ⟨1, j, fun s => by simp only [e, zpow_natCast, inv_pow, eval_one]; exact inv_mul_cancel₀ (pow_ne_zero _ (ne s))⟩
    · exact ⟨X ^ j, 0, fun s => by simp [e]⟩
  | zero => exact ⟨0, 0, fun s => by simp⟩
  | add f g _ _ p p' =>
    obtain ⟨P, N, p⟩ := p
    obtain ⟨P', N', p'⟩ := p'
    refine ⟨P * X ^ N' + P' * X ^ N, N + N', fun s => ?_⟩
    simp only [eval_add, eval_mul, eval_pow, eval_X, ← p s, ← p' s, Pi.add_apply]
    ring
  | smul c f _ p =>
    obtain ⟨P, N, p⟩ := p
    exact ⟨C c * P, N, fun s => by rw [eval_mul, eval_C, ← p s, Pi.smul_apply, smul_eq_mul, mul_assoc]⟩

attribute [local instance 100000] GeneralLinearForms.MainStatements₂.borelLocal

variable {μ : Measure (v.adicCompletion K)} {β : Multiset ℂ} {Φ : LocalMatrix v n → ℂ} {c : GeneralLinearAtPlace v n → ℂ} {F : ℂ → ℂ}

theorem integrand_eq (Φ : LocalMatrix v n → ℂ) (c : GeneralLinearAtPlace v n → ℂ) (s : ℂ) : integrand Φ c s = Φ * WeightedShifting.weighted c s :=
  funext fun x => (congrArg (· * _) (mul_comm _ _)).trans (mul_assoc _ _ _)

theorem integrable (h : IsQuotient μ β Φ c F) : ∀ᶠ s in LocalLanglandsTheory.Germ.far, Integrable (Φ * WeightedShifting.weighted c s) (WeightedShifting.mat μ n) :=
  LocalLanglandsTheory.Germ.far_iff.2 ⟨_, fun s hs => integrand_eq Φ c s ▸ (h.2 s hs.le).1⟩

theorem quot (h : IsQuotient μ β Φ c F) : AutomorphicRepresentationsGL.Quot v (AutomorphicTensorProduct.eulerPolynomial₂ β) (fun s => WeightedShifting.zeta μ Φ (WeightedShifting.weighted c s)) F :=
  ⟨laurent1 h.1, _, fun s hs => by
    rw [(h.2 s hs.le).2, eval_eulP, integrand_eq, mul_comm]
    rfl⟩

theorem genL_of_isLFactor [μ.IsAddHaarMeasure] {S : Set (GeneralLinearAtPlace v n → ℂ)} (h : IsLFactor β S) :
    AutomorphicRepresentationsGL.GeneratesLFactorIdeal v {Z | ∃ Φ, WeightedShifting.IsTest Φ ∧ ∃ c ∈ S, Z = fun s => WeightedShifting.zeta μ Φ (WeightedShifting.weighted c s)} (AutomorphicTensorProduct.eulerPolynomial₂ β) := by
  obtain ⟨all, span⟩ := h.2 μ
  refine ⟨by simp [eval_eulP, eulerFactorPolynomial], ?_, ?_⟩
  · rintro _ ⟨Φ, t, c, m, rfl⟩
    exact (all Φ t c m).imp fun _ => quot
  have one : (1 : ℂ → ℂ) ∈ laurent v := Submodule.subset_span ⟨0, funext fun s => zpow_zero _⟩
  have cover (F : ℂ → ℂ) (hF : F ∈ Submodule.span ℂ {F | ∃ Φ, IsTest Φ ∧ ∃ c ∈ S, IsQuotient μ β Φ c F}) :
      ∃ Z ∈ Submodule.span ℂ {Z | ∃ Φ, WeightedShifting.IsTest Φ ∧ ∃ c ∈ S, Z = fun s => WeightedShifting.zeta μ Φ (WeightedShifting.weighted c s)},
        ∀ᶠ s in LocalLanglandsTheory.Germ.far, F s = Z s * (AutomorphicTensorProduct.eulerPolynomial₂ β).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) := by
    induction hF using Submodule.span_induction with
    | mem F m =>
      obtain ⟨Φ, t, c, m, q⟩ := m
      exact ⟨_, Submodule.subset_span ⟨Φ, t, c, m, rfl⟩, LocalLanglandsTheory.Germ.far_iff.2 (quot q).2⟩
    | zero => exact ⟨0, Submodule.zero_mem _, .of_forall fun _ => (zero_mul _).symm⟩
    | add f g _ _ p p' =>
      obtain ⟨Z, m, p⟩ := p
      obtain ⟨Z', m', p'⟩ := p'
      exact ⟨Z + Z', Submodule.add_mem _ m m', (p.and p').mono fun s b => by rw [Pi.add_apply, Pi.add_apply, b.1, b.2, add_mul]⟩
    | smul a f _ p =>
      obtain ⟨Z, m, p⟩ := p
      exact ⟨a • Z, Submodule.smul_mem _ _ m, p.mono fun s b => by rw [Pi.smul_apply, Pi.smul_apply, b, smul_eq_mul, smul_eq_mul, mul_assoc]⟩
  obtain ⟨Z, m, p⟩ := cover 1 (span ▸ one)
  exact ⟨Z, m, laurent1 one, LocalLanglandsTheory.Germ.far_iff.1 p⟩

variable {ψ : AddChar (v.adicCompletion K) ℂ} {δ : (v.adicCompletion K)ˣ}

theorem radius_eq (sd : WeightedShifting.IsSelfDual μ ψ δ) (same : ∀ x, psiAt v x = ψ x) : radius v = ‖δ.val‖ := by
  have iff (y : v.adicCompletion K) : (∀ x, ‖x‖ ≤ 1 → psiAt v (y * x) = 1) ↔ ‖y‖ ≤ ‖δ.val‖ := by
    simp only [same, mul_comm y]
    exact sd.ker y
  refine IsGreatest.csSup_eq ⟨⟨δ, (iff _).2 le_rfl, rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact (iff y).1 hy

theorem equation (sd : WeightedShifting.IsSelfDual μ ψ δ) (same : ∀ x, psiAt v x = ψ x) {a : ℤ} {w : ℂ} {S : Set (GeneralLinearAtPlace v n → ℂ)} (h : IsEpsilon β a w S)
    (t : WeightedShifting.IsTest Φ) (m : c ∈ S) {e e' : ℂ → ℂ} (q : AutomorphicRepresentationsGL.Quot v (AutomorphicTensorProduct.eulerPolynomial₂ β) (fun s => WeightedShifting.zeta μ Φ (WeightedShifting.weighted c s)) e)
    (q' : AutomorphicRepresentationsGL.Quot v (AutomorphicTensorProduct.eulerPolynomial₂ (β.map conj)) (fun s => WeightedShifting.zeta μ (WeightedShifting.transform μ ψ Φ) (WeightedShifting.weighted (WeightedShifting.inverted c) s)) e') (s : ℂ) :
    e' (1 - s) = w * ((RamanujanSelberg.q v ^ a * radius v ^ n : ℝ) : ℂ) ^ (1 / 2 - s) * e s := by
  have := sd.haar
  obtain ⟨F, F', p, p', eq⟩ := h μ Φ t c m
  have tr : transform μ Φ = WeightedShifting.transform μ ψ Φ := funext fun y => congrArg (integral _) (funext fun x => congrArg (Φ x * ·) (same _))
  have vol : μ.real {x | ‖x‖ ≤ 1} * √(radius v) = 1 := by
    have b := sd.ball 1
    rw [Units.val_one, norm_one] at b
    rw [b, radius_eq sd same, div_mul_cancel₀ _ (Real.sqrt_pos.2 (norm_pos_iff.2 δ.ne_zero)).ne']
  rw [tr] at p'
  rw [quot_unique q (quot p), quot_unique q' (quot p'), eq, vol, one_pow, ofReal_one, one_mul]

end Zeta

open Zeta in
theorem s_zeta : St_zeta := fun k _ ch v n ρ β a w L L' E => by
  obtain ⟨δ, sd⟩ := (LocalLanglandsTheory.j_measure (ptV k v) _ (WeilDeligneTheory.monodromy_and_kummer_and_steinberg.2.2.2.2.2.2.2.2.1.std _).2).1
  have haar := sd.haar
  have inv {c : GeneralLinearAtPlace v n → ℂ} (m : c ∈ WeightedShifting.coeffs (F := v.adicCompletion k) (n := n) ρ.π) :
      WeightedShifting.inverted c ∈ {f : GeneralLinearAtPlace v n → ℂ | (fun h => f h⁻¹) ∈ WeightedShifting.coeffs (F := v.adicCompletion k) (n := n) ρ.π} := by
    have : (fun h => WeightedShifting.inverted c h⁻¹) = c := funext fun h => congrArg c (inv_inv h)
    exact this.symm ▸ m
  refine ⟨fun Φ t c m => ?_, @genL_of_isLFactor _ _ _ v n _ _ haar _ L, ?_, fun Φ t c m e e' q q' => equation (v := v) sd (ch v).1 E t m q q'⟩
  · obtain ⟨F, p⟩ := (@L.2 _ haar).1 Φ t c m
    obtain ⟨F', p'⟩ := (@L'.2 _ haar).1 Φ t _ (inv m)
    exact (integrable p).and (integrable p')
  · have g := @genL_of_isLFactor _ _ _ v n _ _ haar _ L'
    refine cast (congrArg (AutomorphicRepresentationsGL.GeneratesLFactorIdeal v · _) (Set.ext fun Z => exists_congr fun Φ => and_congr_right fun _ => ⟨?_, ?_⟩)) g
    · rintro ⟨f, m, rfl⟩
      have : WeightedShifting.inverted (fun h => f h⁻¹) = f := funext fun h => congrArg f (inv_inv h)
      exact ⟨_, m, congrArg (fun c s => WeightedShifting.zeta _ Φ (WeightedShifting.weighted c s)) this.symm⟩
    · rintro ⟨c, m, rfl⟩
      exact ⟨_, inv m, rfl⟩

end MainClauses.ArithmeticGeometry.Dict
