import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.SpectralSide.PoincareSeries
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.SpectralSide.CuspidalSpace
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.SpectralSide.TestFunction.Average
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Hecke

noncomputable section
namespace AutomorphicGLn.Family.Spectral
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Converse NumberField MeasureTheory ComplexConjugate

variable {k : Type} [Field k] [NumberField k] [IsImaginaryQuadratic k] {n p₀ p₁ : ℕ} {ψ : AddChar (Adele k) Circle}

namespace Test
variable {q : ℕ} {f : G k n → ℂ} {B : Poly k}

theorem poincare_sum (hψ : IsChar p₀ ψ) (hn : 3 ≤ n) {ι : Type} (s : Finset ι) {f : ι → G k n → ℂ} (h : ∀ i, IsSeed ψ (f i)) :
    poincare (∑ i ∈ s, f i) = ∑ i ∈ s, poincare (f i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using poincare_smul 0 (0 : G k n → ℂ)
  | cons i s _ ih =>
    rw [Finset.sum_cons, Finset.sum_cons, poincare_add hψ hn (h i)
      (Finset.sum_induction _ _ (fun _ _ => .add) .zero fun i _ => h i), ih]

theorem period_sum {ι : Type} (s : Finset ι) {f : ι → G k n → ℂ} (h : ∀ i, f i ∈ cusp k n) :
    period (∑ i ∈ s, f i) = ∑ i ∈ s, period (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp [period]
  | cons i s _ ih => rw [Finset.sum_cons, Finset.sum_cons, period_add (h i) ((cuspSpace k n).sum_mem fun i _ => h i), ih]

omit [IsImaginaryQuadratic k] in
variable (n) in
theorem act_eq_sum_right (B : Poly k) : ∃ (S : Finset (G k n)) (c : G k n → ℂ), ∀ f, act B f = ∑ a ∈ S, c a • right a⁻¹ f := by
  obtain ⟨S, c, h, -⟩ := act_eq_sum n B
  exact ⟨S, c, fun f => funext fun g => by simp [h, right]⟩

theorem poincare_act (hψ : IsChar p₀ ψ) (hn : 3 ≤ n) (h : IsSeed ψ f) : poincare (act B f) = act B (poincare f) := by
  obtain ⟨S, c, e⟩ := act_eq_sum_right n B
  rw [e, e, poincare_sum hψ hn S fun a => (h.right _).smul _]
  simp only [poincare_smul, poincare_right]

theorem act_mem_cusp (h : f ∈ cusp k n) : act B f ∈ cusp k n := by
  obtain ⟨S, c, e⟩ := act_eq_sum_right n B
  rw [e]
  exact (cuspSpace k n).sum_mem fun a _ => Submodule.smul_mem _ _ (right_mem_cusp h _)

omit [IsImaginaryQuadratic k] in
theorem cut_act (hB : ∀ x ∈ B.vars, ¬below x.1 ∣ q) : cut q (act B f) = act B (cut q f) := by
  obtain ⟨S, c, e, mem, -⟩ := act_eq_sum n B
  ext g
  have key (a) (ha : a ∈ S) : IsRealMod q (g * a⁻¹) ↔ IsRealMod q g := isRealMod_congr fun i j _ v hv => by
    have h := agree_some_iff.1 ((mem a ha).1 (some v) fun ⟨x, hx, e⟩ => hB x hx (Option.some.inj e ▸ hv))
    exact (agree_some_iff (a := g * a⁻¹) (b := g) (v := v)).2 (by simp [h]) i j
  rw [e]
  by_cases hg : g ∈ {g | IsRealMod q g}
  · rw [cut, Set.indicator_of_mem hg, e]
    exact Finset.sum_congr rfl fun a ha => congrArg _ (Set.indicator_of_mem (s := {g | IsRealMod q g}) ((key a ha).2 hg) f).symm
  · rw [cut, Set.indicator_of_notMem hg, Finset.sum_eq_zero]
    exact fun a ha => mul_eq_zero_of_right _ (Set.indicator_of_notMem (s := {g | IsRealMod q g}) (mt (key a ha).1 hg) f)

theorem period_act_right (hψ : IsChar p₀ ψ) (h₀ : Splits k p₀) (hn : 3 ≤ n) (hq : ¬p₀ ∣ q) (hf : IsArch ψ f)
    (hB : ∀ x ∈ B.vars, ¬below x.1 ∣ p₀ ^ 2 * q) {c : G k n} (hc : c ∈ RealIntegralMatrices k n) :
    period (act B (poincare (right c (f * simple ψ p₀ q)))) = period (act B (poincare (f * simple ψ p₀ q))) := by
  let S : Set (Option (Place k)) := {v | under v ∣ p₀ ^ 2 * q}
  have m := part_mem_principalCongruenceAdelic Sᶜ hc.2
  obtain ⟨m', one⟩ := mem_iwahori_of_mem_principalCongruenceAdelic (q := q) hψ hn (a := part Sᶜ c) ⟨m.1, m.2.1, fun i j v => by
    by_cases h : below v ∣ p₀ ^ 2 * q
    · have : (((part Sᶜ c).1 - 1) i j).2 v = 0 := sub_eq_zero.2 (agree_part_one (S := Sᶜ) (w := some v) (not_not.2 h) c i j)
      rw [this]
      simp
    · rw [val_natCast_eq_one_iff.2 h]
      exact isInt_sub_one m i j v⟩
  have e : right c (f * simple ψ p₀ q) = right (part S c) (right (part Sᶜ c) (f * simple ψ p₀ q)) := by
    ext g
    simp only [right, mul_assoc, part_mul_part_compl]
  rw [e, hf.right_mul_simple hψ hn m', one, one_smul, poincare_right,
    act_right _ _ fun x hx => agree_part_one (S := S) (w := some x.1) (hB x hx) c]
  exact period_right (by omega) (act_mem_cusp (hf.poincare_mem_cusp hψ h₀ hn hq))
    ⟨part_mem_real (fun v hv w e => e.dvd.trans hv) hc.1, part_mem_maximalCompact _ (principalCongruence_le_maximalCompact _ hc.2)⟩

end Test

theorem exists_test (hψ : IsChar p₀ ψ) (h₀ : Splits k p₀) (h₁ : Splits k p₁) (ne : p₀ ≠ p₁) (hn : 3 ≤ n) :
    ∃ C : ℕ, ∀ φ : G k n → ℂ, IsArch ψ φ → Fixed (real k n ⊓ Kmax k n : Subgroup (G k n)) φ →
      ∫ x : Fin n → ℝ, φ (torus fun i => realUnit k (x i) 1) * (∏ i, Real.exp (x i) ^ (2 * i.1 + 1 - n : ℤ) : ℝ) = 1 →
      ∃ f : G k n → ℂ, IsTest p₀ ψ 0 f ∧ flickerIntegral₂ f = 1 ∧ (∀ d A, Tame d A φ → Tame d (C * A) f) ∧
        ∀ j : ℕ, ∃ t : ℂ, ‖t‖ ≤ C * ((p₁ : ℝ) ^ j) ^ C ∧ ∀ B : Poly k, (∀ x ∈ B.vars, below x.1 ≠ p₀ ∧ below x.1 ≠ p₁) →
          period (poincare (cut (p₁ ^ j) (act B f))) = t * period (act B (poincare (φ * simple ψ p₀ (p₁ ^ j)))) := by
  have hp := hψ.prime
  have hp₁ : p₁.Prime := by obtain ⟨v, rfl, -⟩ := h₁; exact prime_below v
  obtain ⟨s, hs, -⟩ := exists_realReps k n hp.ne_zero one_ne_zero
  refine ⟨p₀ ^ (n * n), fun φ hφ hK one => ?_⟩
  have test := hs.isTest hψ hn hφ hK
  refine ⟨_, test, (hs.flicker_eq hψ hn test).trans one, fun d A h => ?_, fun j => ?_⟩
  · rw [mul_comm φ]
    exact h.mul_of_fixed (fun g c => simpleSum_mul_atInfinity hψ hn g c hs) fun g =>
      (hs.norm_le hψ hn g).trans (Nat.one_le_cast.2 (pow_pos hp.pos _))
  have hq := pow_ne_zero j hp₁.ne_zero
  obtain ⟨s', hs', card⟩ := exists_realReps k n hp.ne_zero hq
  refine ⟨s'.card, ?_, fun B hB => ?_⟩
  · rw [mul_pow] at card
    exact_mod_cast card.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq.bot_lt (Nat.lt_pow_self hp.one_lt).le))
  have not_dvd {p p' : ℕ} (h : p.Prime) (h' : p'.Prime) (ne : p ≠ p') (j) : ¬p ∣ p' ^ j := fun e =>
    ne ((Nat.prime_dvd_prime_iff_eq h h').1 (h.dvd_of_dvd_pow e))
  have hB₁ (x) (hx : x ∈ B.vars) := not_dvd (prime_below x.1) hp₁ (hB x hx).2 j
  have hB₂ (x) (hx : x ∈ B.vars) := (prime_below x.1).not_dvd_mul (not_dvd (prime_below x.1) hp (hB x hx).1 2) (hB₁ x hx)
  have seed (c) := (hφ.isSeed hψ hn hq).right c
  have e : cut (p₁ ^ j) (φ * simpleSum ψ p₀ 1 s) = φ * simpleSum ψ p₀ (p₁ ^ j) s' := by
    rw [← hs.cut_eq hψ hn h₁ ne hs']
    exact funext fun g => Set.indicator_mul_right _ φ _
  rw [Test.cut_act hB₁, e, hs'.mul_eq_sum hφ,
    Test.poincare_act hψ hn (Finset.sum_induction _ _ (fun _ _ => .add) .zero fun c _ => seed c),
    Test.poincare_sum hψ hn _ seed, act_sum_right, Test.period_sum,
    Finset.sum_congr rfl fun c hc => Test.period_act_right hψ h₀ hn (not_dvd hp hp₁ ne j) hφ hB₂ (hs'.mem c hc),
    Finset.sum_const, nsmul_eq_mul]
  intro c
  rw [poincare_right]
  exact Test.act_mem_cusp (right_mem_cusp (hφ.poincare_mem_cusp hψ h₀ hn (not_dvd hp hp₁ ne j)) c)

end AutomorphicGLn.Family.Spectral
