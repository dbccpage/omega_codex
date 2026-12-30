import Gln.Motives.AbelianVarieties.Shtukas.Abelian.ReferenceVariety.ClassicalStatements

noncomputable section
namespace ShtukaTheory.Abelian.Reference.Approx
open Filter MvPolynomial

variable {σ : Type}

def large : Filter AlgebraicPrime := atTop.comap AlgebraicPrime.p

theorem large_iff {P : AlgebraicPrime → Prop} : (∀ᶠ v in large, P v) ↔ ∃ b, ∀ v : AlgebraicPrime, b ≤ v.p → P v := by
  simp [large, (atTop_basis.comap AlgebraicPrime.p).eventually_iff, -eventually_comap]

theorem large_le (n : ℕ) : ∀ᶠ v in large, n ≤ v.p := large_iff.2 ⟨n, fun _ h => h⟩

theorem large_prime : ∀ᶠ v in large, v.p.Prime := (large_le 1).mono fun v h => v.zero_or_prime.resolve_left (by omega)

theorem large_abs_le (a : Qbar) : ∀ᶠ v in large, v.abs a ≤ 1 := by
  obtain ⟨n, h, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ Qbar).2 (Algebra.IsAlgebraic.isAlgebraic a)).exists_integral_multiple
  filter_upwards [large_prime, large_le (n.natAbs + 1)] with v p l
  have := AlgebraicPrime.abs_intCast_eq_one p (n := n) fun d => by have := Int.natAbs_le_of_dvd_ne_zero d h; omega
  simpa [this] using AlgebraicPrime.abs_le_one p i

theorem large_abs_eq {a : Qbar} (h : a ≠ 0) : ∀ᶠ v in large, v.abs a = 1 := by
  filter_upwards [large_abs_le a, large_abs_le a⁻¹] with v x y
  exact x.antisymm ((inv_le_one₀ (v.abs.pos h)).1 (by simpa using y))

theorem large_aeval {R : Type} [CommRing R] [Algebra R Qbar] (f : MvPolynomial σ R) : ∀ᶠ v in large, ∀ x y : σ → Qbar,
    Near v.abs x y → v.abs (aeval x f) ≤ 1 ∧ v.abs (aeval x f - aeval y f) < 1 := by
  induction f using MvPolynomial.induction_on with
  | C a => exact (large_abs_le (algebraMap R Qbar a)).mono fun v h _ _ _ => by simpa using h
  | add f g a b =>
    filter_upwards [a, b, large_prime] with v a b p x y n
    rw [map_add (aeval x), map_add (aeval y), add_sub_add_comm]
    exact ⟨(AlgebraicPrime.isNonarchimedean p _ _).trans (max_le (a x y n).1 (b x y n).1),
      (AlgebraicPrime.isNonarchimedean p _ _).trans_lt (max_lt (a x y n).2 (b x y n).2)⟩
  | mul_X f i a =>
    filter_upwards [a, large_prime] with v a p x y n
    have hy : v.abs (y i) ≤ 1 := by simpa using (AlgebraicPrime.abs_sub_le_max p _ _).trans (max_le (n i).1 (n i).2.le)
    simp only [map_mul, aeval_X]
    refine ⟨(mul_le_of_le_one_left (v.abs.nonneg _) (a x y n).1).trans (n i).1,
      AlgebraicPrime.abs_sub_lt_trans p (y := aeval x f * y i) ?_ ?_⟩
    · rw [← mul_sub, map_mul]; exact (mul_le_of_le_one_left (v.abs.nonneg _) (a x y n).1).trans_lt (n i).2
    · rw [← sub_mul, map_mul]; exact (mul_le_of_le_one_right (v.abs.nonneg _) hy).trans_lt (a x y n).2

theorem exists_modEq {q r : ℕ} (h : q.Coprime r) (a b : σ → ℤ) :
    ∃ c : σ → ℤ, ∀ i, c i ≡ a i [ZMOD q] ∧ c i ≡ b i [ZMOD r] := by
  obtain ⟨x, y, e⟩ := Nat.isCoprime_iff_coprime.2 h
  refine ⟨fun i => a i * (y * r) + b i * (x * q), fun i => ⟨Int.modEq_iff_dvd.2 ⟨x * (a i - b i), ?_⟩,
    Int.modEq_iff_dvd.2 ⟨y * (b i - a i), ?_⟩⟩⟩
  · linear_combination -a i * e
  · linear_combination -b i * e

def classes (σ : Type) : Filter (σ → ℤ) where
  sets := {s | ∀ n : ℕ, 0 < n → ∃ (q : ℕ) (a : σ → ℤ), 0 < q ∧ q.Coprime n ∧ ∀ t : σ → ℤ, (∀ i, t i ≡ a i [ZMOD q]) → t ∈ s}
  univ_sets _ _ := ⟨1, 0, by simp⟩
  sets_of_superset h l n p := let ⟨q, a, x, y, z⟩ := h n p; ⟨q, a, x, y, fun t m => l (z t m)⟩
  inter_sets h k n p := by
    obtain ⟨q, a, q0, qn, ha⟩ := h n p
    obtain ⟨r, b, r0, rn, hb⟩ := k (n * q) (by positivity)
    rw [Nat.coprime_mul_iff_right] at rn
    obtain ⟨c, hc⟩ := exists_modEq rn.2.symm a b
    exact ⟨q * r, c, by positivity, qn.mul_left rn.1, fun t m =>
      ⟨ha t fun i => (Int.ModEq.of_mul_right r (m i)).trans (hc i).1, hb t fun i => (Int.ModEq.of_mul_left q (m i)).trans (hc i).2⟩⟩

theorem classes_iff {P : (σ → ℤ) → Prop} : (∀ᶠ t in classes σ, P t) ↔
    ∀ n : ℕ, 0 < n → ∃ (q : ℕ) (a : σ → ℤ), 0 < q ∧ q.Coprime n ∧ ∀ t : σ → ℤ, (∀ i, t i ≡ a i [ZMOD q]) → P t := .rfl

def EmptyFibre : Prop := ∀ g : Polynomial (Polynomial Qbar), g.Monic → Irreducible g → 2 ≤ g.natDegree →
  ∀ N : Subgroup GalQ, IsOpen (N : Set GalQ) →
    ∃ᶠ v in large, ∃ s : ℤ, ∀ a : Qbar, (∀ τ ∈ N, τ a = a) → v.abs a ≤ 1 → 1 ≤ v.abs (g.evalEval s a)

def Hilbert : Prop := ∀ (σ ι B : Type) [Finite σ] [Finite ι] [CommRing B] [IsDomain B] [Algebra Qbar B] (u : σ → B) (x : ι → B),
  (∀ k, (aeval (R := Qbar) u).toRingHom.IsIntegralElem (x k)) → ∀ N : Subgroup GalQ, IsOpen (N : Set GalQ) →
    ∀ᶠ t in classes σ, ∀ φ ψ : B →ₐ[Qbar] Qbar, (∀ i, φ (u i) = t i) → (∀ i, ψ (u i) = t i) → ∃ τ ∈ N, ∀ k, τ (φ (x k)) = ψ (x k)

variable {m e : ℕ} (I : Ideal (MvPolynomial (Fin m) ℚ)) (h : Fin e → MvPolynomial (Fin m) ℚ) {K : Type} [CommRing K] [Algebra ℚ K]

def IsCommonZero (x : Fin m → K) : Prop := ∀ f ∈ I, aeval x f = 0

abbrev Par (e m : ℕ) := Fin e ⊕ Fin e × Fin m

def through (M : Fin e × Fin m → K) (x : Fin m → K) : Par e m → K := Sum.elim (fun j => aeval x (h j) + ∑ k, M (j, k) * x k) M

def Fibre (t : Par e m → K) (x : Fin m → K) : Prop := IsCommonZero I x ∧ through h (t ∘ .inr) x = t

def Integral : Prop := ∀ k, ∃ P : Polynomial (MvPolynomial (Par e m) ℚ), P.Monic ∧
  ∀ (K : Type) [CommRing K] [Algebra ℚ K] (t : Par e m → K) x, Fibre I h t x → P.eval₂ (aeval t).toRingHom (x k) = 0

structure Discriminants (D : Finset (MvPolynomial (Par e m) ℤ)) (v : AlgebraicPrime) : Prop where
  unique {Δ} {t : Par e m → ℤ} {x y : Fin m → Qbar} : Δ ∈ D → ¬ (v.p : ℤ) ∣ eval t Δ →
    Fibre I h (fun i => (t i : Qbar)) x → Fibre I h (fun i => (t i : Qbar)) y → Near v.abs x y → x = y
  cover {y : Fin m → Qbar} : IsCommonZero I y → (∀ k, v.abs (y k) ≤ 1) →
    ∃ M : Fin e × Fin m → ℤ, ∃ Δ ∈ D, 1 ≤ v.abs (aeval (through h (fun i => (M i : Qbar)) y) Δ)

end ShtukaTheory.Abelian.Reference.Approx
