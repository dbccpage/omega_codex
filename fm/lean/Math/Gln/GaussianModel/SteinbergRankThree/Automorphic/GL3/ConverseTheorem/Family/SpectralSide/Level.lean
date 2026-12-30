import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.SpectralSide.Expansion
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.SpectralSide.FiniteTestFunction

noncomputable section
namespace AutomorphicGLn.Family.Spectral
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Converse NumberField MeasureTheory ComplexConjugate

variable {k : Type} [Field k] [NumberField k] [IsImaginaryQuadratic k] {n p₀ p₁ : ℕ} {ψ : AddChar (Adele k) Circle}
  {F : Forms k} {V : ∀ n, F.Form → Submodule ℂ (G k n → ℂ)} {pr : F.Form → Module.End ℂ (G k n → ℂ)}
  {φ : G k n → ℂ} {σ : F.Form} {v : Place k} {p j : ℕ}

namespace Expansion

omit [IsImaginaryQuadratic k] in
theorem prime_of_splits (h : Splits k p) : p.Prime := have ⟨v, e, _⟩ := h; e ▸ prime_below v

theorem bar_ne_of_splits (h : Splits k p) (e : below v = p) : bar v ≠ v := by
  obtain ⟨w, rfl, ne⟩ := h
  obtain rfl | rfl := eq_or_eq_bar e
  · exact ne
  · rw [bar_bar]; exact ne.symm

theorem val_pow_of_splits (h : Splits k p) (j : ℕ) :
    Valued.v (((p ^ j : ℕ) : Adele k).2 v) = WithZero.exp (-(if below v = p then j else 0 : ℕ) : ℤ) := by
  split_ifs with e
  · rw [Nat.cast_pow, show ((p : Adele k) ^ j).2 v = (p : Adele k).2 v ^ j from map_pow (compAt v) _ j, map_pow, ← e,
      val_below_of_unramified (not_dvd_discr_of_split (bar_ne_of_splits h e)), ← WithZero.exp_nsmul]
    simp
  · exact val_natCast_eq_one_iff.2 fun d => e (Nat.prime_eq_prime_of_dvd_pow (prime_below v) (prime_of_splits h) d)

variable (n) in
theorem exists_level (h₀ : Splits k p₀) (h₁ : Splits k p₁) : ∃ c : ℕ, ∀ j : ℕ, ∃ e : Place k →₀ ℕ,
    (∀ v, e v = (if below v = p₀ then 2 else 0) + if below v = p₁ then j else 0) ∧
    PrincipalCongruenceAdelic k n (p₀ ^ 2 * p₁ ^ j) = Cong k n .univ e ∧ levelNorm e ≤ ((p₀ : ℝ) ^ 2 * p₁ ^ j) ^ c := by
  have pos₀ := (prime_of_splits h₀).pos
  have pos₁ := (prime_of_splits h₁).pos
  have fin := finite_below_dvd (k := k) (q := p₀ * p₁) (by positivity)
  refine ⟨fin.toFinset.card, fun j => ⟨.onFinset fin.toFinset
    (fun v => (if below v = p₀ then 2 else 0) + if below v = p₁ then j else 0) fun v ne => ?_, fun _ => rfl,
    principalCongruenceAdelic_eq_Cong fun v => ?_, ?_⟩⟩
  · rw [Set.Finite.mem_toFinset]
    by_cases e : below v = p₀
    · exact dvd_mul_of_dvd_left e.dvd _
    · exact dvd_mul_of_dvd_right (Eq.dvd (by by_contra e'; simp [e, e'] at ne)) _
  · rw [Nat.cast_mul, show ∀ x y : Adele k, (x * y).2 v = x.2 v * y.2 v from fun _ _ => rfl, map_mul, val_pow_of_splits h₀,
      val_pow_of_splits h₁, ← WithZero.exp_add, Finsupp.onFinset_apply, Nat.cast_add, neg_add]
  · rw [levelNorm, Finsupp.onFinset_prod _ fun _ => pow_zero _]
    norm_cast
    refine Finset.prod_le_pow_card _ _ _ fun v _ => ?_
    have le {p} (h : Splits k p) (j) : ResidueFieldSize v ^ (if below v = p then j else 0) ≤ p ^ j := by
      split_ifs with e
      · rw [norm_eq_below_of_split (bar_ne_of_splits h e), e]
      · exact Nat.one_le_pow _ _ (prime_of_splits h).pos
    rw [pow_add]
    exact Nat.mul_le_mul (le h₀ 2) (le h₁ j)

def IsAffine (ψ : AddChar (Adele k) Circle) (p₀ q : ℕ) (φ : G k n → ℂ) : Prop :=
  ∀ a ∈ iwahori k n p₀ q, right a φ = affine ψ p₀ a • φ

omit [IsImaginaryQuadratic k] in
theorem IsAffine.fixed {q} (h : IsAffine ψ p₀ q φ) {H : Set (G k n)} (hH : ∀ a ∈ H, a ∈ iwahori k n p₀ q ∧ affine ψ p₀ a = 1) :
    Fixed H φ := fun a ha g => by
  simpa [(hH a ha).2, right] using congrFun (h a (hH a ha).1) g

theorem absNorm_cond_dvd (hV : Adelic.AdelicCuspFormHypotheses F V) (hψ : IsChar p₀ ψ) (h₀ : Splits k p₀) (h₁ : Splits k p₁) (ne : p₀ ≠ p₁)
    (hn : 3 ≤ n) (hσ : φ ∈ V n σ) (ne' : φ ≠ 0) (h : IsAffine ψ p₀ (p₁ ^ j) φ) (bot : F.cond σ ≠ ⊥) :
    Ideal.absNorm (F.cond σ) ∣ (p₀ ^ (n * 2) * p₁ ^ j) ^ 2 := by
  obtain ⟨e, he, level, -⟩ := (exists_level n h₀ h₁).choose_spec j
  have key (v : Place k) (l : ℕ) (d : v.asIdeal ^ l ∣ F.cond σ) : below v ^ l ∣ p₀ ^ (n * 2) * p₁ ^ j := by
    have le {m : ℕ} (no : ¬v.asIdeal ^ (m + 1) ∣ F.cond σ) : l ≤ m :=
      Nat.le_of_not_lt fun lt => no ((pow_dvd_pow v.asIdeal (Nat.add_one_le_of_lt lt)).trans d)
    by_cases e₁ : below v = p₁
    · subst e₁
      exact (pow_dvd_pow _ (le ((hV.meaning n σ).cond_lastRow v j φ hσ ne'
        (h.fixed fun _ => mem_iwahori_of_mem_lastRow hψ hn (bar_ne_of_splits h₁ rfl) ne.symm)))).mul_left _
    have := le ((hV.meaning n σ).cond_level v e φ hσ ne' (h.fixed fun a ha => mem_iwahori_of_mem_principalCongruenceAdelic hψ hn (level ▸ ha)))
    by_cases e₀ : below v = p₀
    · exact e₀ ▸ (pow_dvd_pow _ (by simpa [he, e₀, ne] using this)).mul_right _
    · simp [show l = 0 by simpa [he, e₀, e₁] using this]
  generalize p₀ ^ (n * 2) * p₁ ^ j = M at key
  have : F.cond σ ∣ Ideal.span {(M : 𝓞 k)} := by
    refine (UniqueFactorizationMonoid.dvd_iff_emultiplicity_le bot).2 fun P hP => emultiplicity_le_emultiplicity_iff.2 fun l d => ?_
    let v : Place k := ⟨P, Ideal.isPrime_of_prime hP, hP.ne_zero⟩
    obtain ⟨m, rfl⟩ := key v l d
    rw [Ideal.dvd_span_singleton, Nat.cast_mul, Nat.cast_pow]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow ((natCast_mem_iff (v := v)).2 dvd_rfl) l)
  have := map_dvd Ideal.absNorm this
  rwa [Ideal.absNorm_span_natCast, RingOfIntegers.rank, IsImaginaryQuadratic.degree] at this

end Expansion

end AutomorphicGLn.Family.Spectral
