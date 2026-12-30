import Gln.GaussianModel.SteinbergForms.Leaf.Affinoid.UniformLimits
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Finiteness.Conductor

noncomputable section

namespace SteinbergForms.Leaf.Rigid

open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl Coef)
open Filter
open scoped NNReal Topology

theorem exists_torsion {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A) (x : A) : ∃ c : ℕ, ∀ (m : ℕ) a, x ^ m * a ∈ I → x ^ c * a ∈ I := by
  let J : ℕ →o Ideal A := ⟨fun m => Submodule.comap (LinearMap.mulLeft A (x ^ m)) I, fun i j l a m => I.mem_of_dvd (mul_dvd_mul_right (pow_dvd_pow x l) a) m⟩
  obtain ⟨c, h⟩ := monotone_stabilizes_iff_noetherian.2 ‹_› J
  exact ⟨c, fun m a k => (h _ (le_max_left c m)).ge (J.2 (le_max_right ..) k)⟩

variable [SteinbergRankThree.Datum] (𝕜 : Coef) {A : Type} [CommRing A] [Algebra 𝕜.int A] [Algebra.FiniteType 𝕜.int A]

variable (A) in
theorem uniform_domain [IsDomain A] : ∃ c : ℕ, ∀ (a : A) (m : ℕ), (∀ φ : A →ₐ[𝕜.int] Cl, (∀ x, ‖φ x‖₊ ≤ 1) → ‖φ a‖₊ ≤ (ℓ : ℝ≥0)⁻¹ ^ m) → (ℓ : A) ^ m ∣ ℓ ^ c * a := by
  obtain e | o := eq_or_ne (ℓ : A) 0; · exact ⟨1, by simp [e]⟩
  have := 𝕜.faithfulSMul o
  have := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective 𝕜.int A)
  have := Algebra.FiniteType.isNoetherianRing 𝕜.int A
  obtain ⟨d, p, h⟩ := SteinbergRankThree.Half.exists_conductor 𝕜 A
  refine (exists_torsion (.span {d}) (ℓ : A)).imp fun c k a m l => ?_
  simp only [Ideal.mem_span_singleton] at k
  obtain ⟨u, e⟩ := h a _ (pow_ne_zero m o) (by simpa using l)
  obtain ⟨b, e⟩ := (IsCoprime.pow_left ⟨u, 1, by ring⟩).dvd_of_dvd_mul_left (mul_assoc _ d a ▸ e)
  exact (k m b ⟨a, e.symm⟩).imp fun v f => mul_left_cancel₀ p (by linear_combination ℓ ^ c * e + ℓ ^ m * f)

theorem uniform {I : Ideal A} (h : I.IsRadical) : ∃ c : ℕ, ∀ (a : A) (m : ℕ),
    (∀ φ : A →ₐ[𝕜.int] Cl, (∀ x, ‖φ x‖₊ ≤ 1) → (∀ x ∈ I, φ x = 0) → ‖φ a‖₊ ≤ (ℓ : ℝ≥0)⁻¹ ^ m) → ∃ b, ℓ ^ c * a - ℓ ^ m * b ∈ I := by
  have := Algebra.FiniteType.isNoetherianRing 𝕜.int A
  obtain ⟨T, f, p, rfl⟩ : ∃ T : Set (Ideal A), T.Finite ∧ (∀ P ∈ T, P.IsPrime) ∧ sInf T = I :=
    ⟨_, I.finite_minimalPrimes_of_isNoetherianRing, fun _ h => h.1.1, Ideal.sInf_minimalPrimes.trans h.radical⟩
  clear h
  induction T, f using Set.Finite.induction_on with
  | empty => simp
  | @insert P T _ _ H =>
  have := p P (.inl rfl)
  obtain ⟨⟨⟨i, x⟩, j, y⟩, c, k⟩ := And.intro (And.intro (uniform_domain 𝕜 (A ⧸ P)) (H fun Q m => p Q (.inr m))) (exists_torsion (P ⊔ sInf T) (ℓ : A))
  rw [sInf_insert]; refine ⟨c + i + j, fun a m l => ?_⟩
  obtain ⟨u, x⟩ := x a m fun φ b => l (φ.comp (Ideal.Quotient.mkₐ _ P)) (fun _ => b _) fun x m => by simp [Ideal.Quotient.eq_zero_iff_mem.2 m.1]
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective u
  have x : ℓ ^ i * a - ℓ ^ m * u ∈ P := Ideal.Quotient.eq.1 x
  obtain ⟨v, y⟩ := y a m fun φ b e => l φ b fun x m => e x m.2
  obtain ⟨r, R, s, S, e⟩ := Submodule.mem_sup.1 (k m (ℓ ^ i * v - ℓ ^ j * u) (by
    convert Submodule.sub_mem_sup (P.mul_mem_left (ℓ ^ j) x) (Ideal.mul_mem_left _ (ℓ ^ i : A) y) using 1; ring))
  refine ⟨ℓ ^ (c + j) * u + r, Ideal.mem_inf.2 ⟨?_, ?_⟩⟩
  · convert sub_mem (P.mul_mem_left (ℓ ^ (c + j)) x) (P.mul_mem_left (ℓ ^ m) R) using 1; ring
  · convert add_mem (Ideal.mul_mem_left _ (ℓ ^ (c + i) : A) y) (Ideal.mul_mem_left _ (ℓ ^ m : A) S) using 1; linear_combination (-ℓ ^ m : A) * e

end SteinbergForms.Leaf.Rigid
