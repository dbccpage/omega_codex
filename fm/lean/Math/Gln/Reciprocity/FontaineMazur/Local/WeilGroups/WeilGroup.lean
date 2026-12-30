import Gln.Reciprocity.FontaineMazur.Local.Tower
import Gln.Reciprocity.FontaineMazur.Local.WeilGroups.InvariantMeasure
import Gln.Reciprocity.FontaineMazur.Local.WeilGroups.OnePrime

open MeasureTheory Set Real NumberField IsDedekindDomain

namespace FontaineMazurTheory.Local

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω]
  {Λ : DepthSpace} {G : Ground Λ} {q j : ℕ} {κ : Measure (Pt K)}

theorem IsPrimeKernel.mem_of_ae_ofDegree (h : IsPrimeKernel q κ) (pos : 0 < j) {A : Set (Pt K)} (closed : IsClosed A)
    (ae : ∀ᵐ ψ ∂κ, ψ ∈ ofDegree q j → ψ ∈ A) {φ : Pt K} (mem : φ ∈ localSet κ) (u : φ.u = j * log q) : φ ∈ A := by
  refine mem_of_mem_localSet (A := {ψ | |ψ.u - φ.u| < log q → ψ ∈ A})
    (isClosed_imp (isOpen_lt (by fun_prop) continuous_const) closed) ?_ mem
    (fun e => (isAway_ofDegree (K := K) h.one_lt pos).2 (e ▸ u)) (by simpa using h.log_pos)
  filter_upwards [ae, ae_mem_localSet κ] with ψ hA hψ near using hA ((h.u_eq mem hψ near).trans u)

theorem IsPrimeKernel.exists_one_prime (h : IsPrimeKernel q κ) (hq : q.Prime) (gal : K →* Gal(Ω/ℚ))
    (each : ∀ φ ∈ localSet κ, ∀ j : ℕ, 0 < j → φ.u = j * log q →
      ∃ 𝔔 : Ideal (𝓞 Ω), 𝔔.IsMaximal ∧ (q : 𝓞 Ω) ∈ 𝔔 ∧ IsFrobeniusPow 𝔔 q j (gal φ.sheet)) :
    ∃ 𝔔 : Ideal (𝓞 Ω), 𝔔.IsMaximal ∧ (q : 𝓞 Ω) ∈ 𝔔 ∧
      ∀ φ ∈ localSet κ, ∀ j : ℕ, φ.u = j * log q → IsFrobeniusPow 𝔔 q j (gal φ.sheet) := by
  obtain ⟨ψ, hψ, one⟩ := h.exists_mem 1
  obtain ⟨𝔔, max, mem, first⟩ := each ψ hψ 1 one_pos one
  have positive (φ) (hφ : φ ∈ localSet κ) (j : ℕ) (pos : 0 < j) (u : φ.u = j * log q) : IsFrobeniusPow 𝔔 q j (gal φ.sheet) := by
    obtain ⟨𝔔', max', mem', second⟩ := each φ hφ j pos u
    rwa [Groups.prime_eq_of_products hq max max' mem mem' one_pos pos first second fun a b ha => by
      simpa using each _ (h.mul_mem (h.pow_mem hψ a) (h.pow_mem hφ b)) (a + j * b) (by positivity)
        (by simp [one, u]; ring)] at second
  exact ⟨𝔔, max, mem, fun φ hφ j u => first.of_mul <| by
    simpa using positive _ (h.mul_mem hψ hφ) (1 + j) (by positivity) (by simp [one, u]; ring)⟩

theorem Tower.ae_exists_prime_of_terms (T : Tower K Ω G) (hq : q.Prime)
    (every : ∀ (N : Level Ω) (j : ℕ), 0 < j → ∀ᵐ φ ∂T.total, φ.u = j * log q →
      ∃ (i : ℕ) (Q : HeightOneSpectrum (𝓞 N.Fixed)), Q.residueChar = q ∧ ActsAsPow (N.res (T.gal φ.sheet))⁻¹ (q ^ i) Q)
    (good : ∀ N : Level Ω, q ∉ Primes.ramified N.Fixed → ∀ j : ℕ, 0 < j → ∀ᵐ φ ∂T.total, φ.u = j * log q →
      frobeniusVonMangoldt N.Fixed (N.res (T.gal φ.sheet))⁻¹ (q ^ j) ≠ 0) :
    ∀ᵐ v, IsPrimeKernel q (T.kernel v) → ∃ 𝔔 : Ideal (𝓞 Ω), 𝔔.IsMaximal ∧ (q : 𝓞 Ω) ∈ 𝔔 ∧
      ∀ φ ∈ localSet (T.kernel v), ∀ j : ℕ, φ.u = j * log q → IsFrobeniusPow 𝔔 q j (T.gal φ.sheet) := by
  have support (j) : ∀ᵐ φ ∂T.total, φ ∈ ofDegree q j → φ ∈ (T.total.restrict (ofDegree q j)).support :=
    ae_imp_of_ae_restrict Measure.support_mem_ae
  filter_upwards [ae_all_iff.2 fun j => Measure.ae_ae_of_ae_bind T.measurable_kernel.aemeasurable (support j)] with v hv h
  refine h.exists_one_prime hq T.gal fun φ mem j pos u => ?_
  have holds (N : Level Ω) (P : Gal(N.Fixed/ℚ) → Prop) (ae : ∀ᵐ φ : Pt K ∂T.total, φ.u = j * log q → P (N.res (T.gal φ.sheet))) :
      P (N.res (T.gal φ.sheet)) :=
    Measure.support_subset_of_isClosed
      ((isClosed_discrete {g | P g}).preimage (N.continuous_res.comp (T.continuous_gal.comp TowerGroup.continuous_sheet)))
      ((ae_restrict_iff' (isCompact_ofDegree q j).measurableSet).2 ae)
      (h.mem_of_ae_ofDegree pos Measure.isClosed_support (hv j) mem u)
  exact Groups.exists_isFrobeniusPow hq
    (fun N => holds N (fun g => ∃ (i : ℕ) (Q : HeightOneSpectrum (𝓞 N.Fixed)), Q.residueChar = q ∧ ActsAsPow g⁻¹ (q ^ i) Q)
      (every N j pos))
    fun N h => holds N (fun g => frobeniusVonMangoldt N.Fixed g⁻¹ (q ^ j) ≠ 0) (good N h j pos)

end FontaineMazurTheory.Local
