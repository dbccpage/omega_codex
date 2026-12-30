import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.SpectralSide.Phase.Weight

noncomputable section
namespace AutomorphicGLn.Family.Spectral
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Converse NumberField MeasureTheory ComplexConjugate

variable {k : Type} [Field k] [NumberField k] [IsImaginaryQuadratic k] {n p₀ p₁ : ℕ} {ψ : AddChar (Adele k) Circle}
  {F : Forms k} {V : ∀ n, F.Form → Submodule ℂ (G k n → ℂ)} {pr : F.Form → Module.End ℂ (G k n → ℂ)}
open Phase
open scoped ComplexOrder

theorem Phase.exists_places (hψ : IsChar p₀ ψ) (h₀ : Splits k p₀) (h₁ : Splits k p₁) (j : ℕ) : ∃ T, IsUnramifiedOutside ψ T ∧
    (∀ v : Place k, some v ∉ T ∨ bar v = v → ¬below v ∣ p₀ ^ 2 * p₁ ^ j) ∧
    ∀ v : Place k, some v ∈ T → bar v = v → (below v : ℤ) ∣ discr k := by
  have prime {p} (h : Splits k p) : p.Prime := h.elim fun v h => h.1 ▸ prime_below v
  have nd {p} (h : Splits k p) (v : Place k) (hb : bar v = v) (l : ℕ) : ¬below v ∣ p ^ l := fun d => by
    have e := (Nat.prime_dvd_prime_iff_eq (prime_below v) (prime h)).1 ((prime_below v).dvd_of_dvd_pow d)
    obtain ⟨w, rfl, hw⟩ := h
    obtain rfl : w = v := by simpa [hb] using eq_or_eq_bar e.symm
    exact hw hb
  have nd' (v : Place k) (hb : bar v = v) : ¬below v ∣ p₀ ^ 2 * p₁ ^ j := fun d =>
    ((prime_below v).dvd_mul.1 d).elim (nd h₀ v hb _) (nd h₁ v hb _)
  have ne : p₀ ^ 2 * p₁ ^ j * (discr k).natAbs ≠ 0 := by simp [(prime h₀).ne_zero, (prime h₁).ne_zero, discr_ne_zero]
  have mem (v : Place k) : some v ∈ Finset.insertNone (finite_below_dvd k ne).toFinset ↔
      below v ∣ p₀ ^ 2 * p₁ ^ j ∨ (below v : ℤ) ∣ discr k := by
    rw [Finset.some_mem_insertNone, Set.Finite.mem_toFinset, Int.natCast_dvd]
    exact (prime_below v).dvd_mul
  refine ⟨Finset.insertNone (finite_below_dvd k ne).toFinset, ⟨hψ.continuous, hψ.global, hψ.real, by simp, ?_,
    fun v hv d => hv ((mem v).2 (.inr d)),
    fun v hv => Phase.isUnramChar hψ fun d => hv ((mem v).2 (.inl ((d.pow two_ne_zero).mul_right _)))⟩,
    fun v h => h.elim (fun hv d => hv ((mem v).2 (.inl d))) (nd' v), fun v hv hb => ((mem v).1 hv).resolve_left (nd' v hb)⟩
  rintro v hv (_ | w) e
  · simp
  cases v with
  | none => exact ((prime_below w).ne_zero e).elim
  | some v => rwa [mem, show below w = below v from e, ← mem]

theorem exists_phase (hF : F.ImaginaryQuadraticCuspFormHypotheses) (hV : Adelic.AdelicCuspFormHypotheses F V) (hpr : IsDecomposition F V n pr) (hψ : IsChar p₀ ψ)
    (h₀ : Splits k p₀) (h₁ : Splits k p₁) (ne : p₀ ≠ p₁) (hn : 3 ≤ n) {f : G k n → ℂ} (hf : IsArch ψ f) (j : ℕ)
    (A : Multiset (ℤ × ℂ)) : ∃ ζ : ℂ, ∀ σ, F.IsRegular σ → F.arch σ = A →
      ∃ w : ℝ, 0 ≤ w ∧ period (pr σ (poincare (f * simple ψ p₀ (p₁ ^ j)))) = ζ * w := by
  have hq : ¬p₀ ∣ p₁ ^ j := fun d => ne <|
    (Nat.prime_dvd_prime_iff_eq hψ.prime (h₁.elim fun v h => h.1 ▸ prime_below v)).1 (hψ.prime.dvd_of_dvd_pow d)
  obtain ⟨T, hT, level, ram⟩ := Phase.exists_places hψ h₀ h₁ j
  obtain ⟨𝒜, models⟩ := hV.models n ψ T hT
  obtain ⟨Λ, hΛ⟩ := exists_functional hψ h₀ hn hq hf
  have hP := hf.poincare_mem_cusp hψ h₀ hn hq
  have he (σ) : pr σ (poincare (f * simple ψ p₀ (p₁ ^ j))) ∈ eqv ψ p₀ (p₁ ^ j) .univ := fun a ha _ g => by
    have := hpr.right σ a _ hP
    rw [← poincare_right, hf.right_mul_simple hψ hn ha, poincare_smul, map_smul] at this
    exact (congrFun this g).symm
  generalize poincare (f * simple ψ p₀ (p₁ ^ j)) = P at *
  have key (σ) (hσ : F.IsRegular σ) (hA : F.arch σ = A) (nz : period (pr σ P) ≠ 0) :
      (∀ W ∈ 𝒜 A, Integrable W (periodMeasure 0)) ∧ IsHilbert none (𝒜 A) ∧ ∃ (m : ℕ) (W : Fin m → G k n → ℂ),
      (∀ i, W i ∈ 𝒜 A) ∧ ∀ z, (fun i => ∫ g, W i g ∂periodMeasure 0, z) ∈ Submodule.span ℂ (pairings none (𝒜 A) Λ W) →
        ∃ w : ℂ, 0 ≤ w ∧ period (pr σ P) = z * w := by
    have mem := hpr.mem σ P hP
    have dist : Distinguished F V n σ := ⟨_, mem, nz⟩
    have ne : pr σ P ≠ 0 := fun e => nz (by simp [e, period])
    obtain ⟨𝒲, inf, model⟩ := models σ hσ dist ⟨_, mem.2, ne, fun a ha g => by
      obtain ⟨i, one⟩ := mem_iwahori_of_mem_principalCongruenceAdelic hψ hn (Cong_le_principalCongruenceAdelic (fun v hv => level v (.inl hv)) ha)
      rw [he σ a i (mem_At_univ a), one, one_mul]⟩
    have S : Setting p₀ (p₁ ^ j) ψ F V σ T 𝒲 :=
      ⟨hψ, hn, hV.meaning n σ, fun _ => mem_cusp_of_distinguished hV dist, model, hT, level⟩
    rw [← hA, ← inf]
    refine ⟨fun W => S.integrable_single hT.infinite S.fibre_none, S.exists_weight hF hσ ram Λ mem.2 (he σ) ne fun χ hχ e => ?_⟩
    rw [petersson_projection hpr hP (S.cusp _ hχ) hχ, ← hΛ χ (S.cusp _ hχ) e, conj_petersson]
  by_cases! zero : ∀ σ, F.IsRegular σ → F.arch σ = A → period (pr σ P) = 0
  · exact ⟨0, fun σ hσ hA => ⟨0, le_rfl, by simp [zero σ hσ hA]⟩⟩
  obtain ⟨τ, hτ, hA, nz⟩ := zero
  obtain ⟨int, hilb, m, W, hW, weight⟩ := key τ hτ hA nz
  refine ⟨period (pr τ P), fun σ hσ hA => ?_⟩
  by_cases z : period (pr σ P) = 0
  · exact ⟨0, le_rfl, by simp [z]⟩
  obtain ⟨-, -, m', W', hW', weight'⟩ := key σ hσ hA z
  obtain ⟨l, e, -, pair⟩ := hilb.exists_pairing int Λ (Sum.elim W W') (Sum.rec hW hW')
  obtain ⟨w, hw, eq⟩ := weight _ (pair _ Sum.inl)
  obtain ⟨w', hw', eq'⟩ := weight' _ (pair _ Sum.inr)
  have w0 : w ≠ 0 := right_ne_zero_of_mul (eq ▸ nz)
  obtain ⟨t, ht, e⟩ : ∃ t : ℝ, 0 ≤ t ∧ (t : ℂ) = w' / w := RCLike.nonneg_iff_exists_ofReal.1 (div_nonneg hw' hw)
  exact ⟨t, ht, by rw [e, eq, eq']; field_simp⟩

end AutomorphicGLn.Family.Spectral
