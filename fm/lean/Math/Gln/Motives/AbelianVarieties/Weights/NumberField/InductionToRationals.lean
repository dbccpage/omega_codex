import Gln.Motives.AbelianVarieties.Weights.NumberField.GaloisGroup
import Gln.Motives.AbelianVarieties.Weights.NumberField.FrobeniusReciprocity

noncomputable section
namespace Weights.Field
open Weights.Statement NumberField Filter

variable {K : Type} [Field K] [NumberField K] {ℓ : ℕ} [Fact ℓ.Prime]

theorem eventually_below {P : Place K → Prop} (h : ∀ᶠ v in cofinite, P v) : ∀ᶠ p : ℕ in atTop, ∀ v, below v = p → P v := by
  rw [← Nat.cofinite_eq_atTop]
  filter_upwards [((eventually_cofinite.1 h).image below).eventually_cofinite_notMem] with p hp v hv
  exact by_contra fun n => hp ⟨v, n, hv⟩

variable (K) in
theorem eventually_not_dvd_discr : ∀ᶠ p : ℕ in atTop, ¬ (p : ℤ) ∣ NumberField.discr K :=
  (eventually_gt_atTop (NumberField.discr K).natAbs).mono fun _ lt d =>
    lt.not_ge (Nat.le_of_dvd (Int.natAbs_pos.2 (discr_ne_zero K)) (Int.natCast_dvd.1 d))

section
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]

def ind (ρ : Representation k (NumberFieldGaloisGroup K) V) : Representation k AbsoluteGaloisGroupOfRationals (Cosets K → V) := induce toQ_injective ρ

theorem exists_corner_ind (ρ : Representation k (NumberFieldGaloisGroup K) V) : ∃ (j : V →ₗ[k] Cosets K → V) (π : (Cosets K → V) →ₗ[k] V),
    (∀ σ x, π (ind ρ (toQ K σ) (j x)) = ρ σ x) ∧ ∀ γ ∉ (toQ K).range, ∀ x, π (ind ρ γ (j x)) = 0 := by
  obtain ⟨j, π, -, h⟩ := exists_corner toQ_injective ρ
  exact ⟨j, π, fun σ x => by rw [ind, h, byZero_apply toQ_injective],
    fun γ hγ x => by rw [ind, h, byZero_of_notMem ρ hγ, LinearMap.zero_apply]⟩

theorem exists_into_ind (ρ : Representation k (NumberFieldGaloisGroup K) V) :
    ∃ j : V →ₗ[k] Cosets K → V, Function.Injective j ∧ ∀ σ x, ind ρ (toQ K σ) (j x) = j (ρ σ x) := by
  obtain ⟨j, π, h1, h2⟩ := exists_corner toQ_injective ρ
  exact ⟨j, Function.LeftInverse.injective (g := π) fun x => by simpa [byZero_one toQ_injective] using h2 1 x, h1⟩

theorem ind_inertia {ρ : Representation k (NumberFieldGaloisGroup K) V} {p : ℕ} (hp : p.Prime) (hd : ¬ (p : ℤ) ∣ NumberField.discr K)
    (h : ∀ v : Place K, below v = p → ∀ σ, IsInertiaAt v σ → ρ σ = 1) (τ) (hτ : IsInertia p τ) : ind ρ τ = 1 :=
  induce_eq_one _ _ fun y => by
    obtain ⟨σ, hσ⟩ := inertia_mem_range hp hd (isInertia_conj hτ y)
    obtain ⟨v, hv, hi⟩ := of_isInertia_toQ hp (hσ ▸ isInertia_conj hτ y)
    exact ⟨σ, hσ, h v hv σ hi⟩

theorem trace_ind [FiniteDimensional k V] (ρ : Representation k (NumberFieldGaloisGroup K) V) {p : ℕ} (hp : p.Prime)
    (hd : ¬ (p : ℤ) ∣ NumberField.discr K) {F : AbsoluteGaloisGroupOfRationals} (hF : IsFrobenius p F) :
    ∃ s : Place K → NumberFieldGaloisGroup K, (∀ v, ResidueFieldSize v = p → IsFrobeniusAt v (s v)) ∧
      LinearMap.trace k _ (ind ρ F) = ∑ v ∈ ofNorm K p, LinearMap.trace k V (ρ (s v)) := by
  classical
  have := Fintype.ofFinite (Cosets K)
  obtain ⟨pl, bij, h⟩ := exists_bijOn hp hd hF
  let t (c : Cosets K) := Function.invFun (toQ K) (c.out⁻¹ * F * c.out)
  have ht (c : Cosets K) (hc : F • c = c) : toQ K (t c) = c.out⁻¹ * F * c.out :=
    Function.invFun_eq ((out_mem_iff F c c).2 hc.symm)
  refine ⟨fun v => t (Function.invFunOn pl {c | F • c = c} v), fun v hv => ?_, ?_⟩
  · obtain ⟨c, hc, rfl⟩ := bij.surjOn hv
    simp only [bij.injOn.leftInvOn_invFunOn hc]
    exact h c _ (by rw [ht c hc]; group)
  · rw [ind, trace_induce, ← Finset.sum_filter_of_ne (p := fun c => F • c = c) fun c _ ne => by_contra fun n =>
      ne (by rw [byZero_of_notMem ρ ((out_mem_iff F c c).not.2 (Ne.symm n)), map_zero])]
    refine Finset.sum_nbij pl (fun c hc => mem_ofNorm.2 (bij.mapsTo (Finset.mem_filter.1 hc).2))
      (by simpa using bij.injOn) (fun v hv => by simpa using bij.surjOn (mem_ofNorm.1 hv)) fun c hc => ?_
    replace hc := (Finset.mem_filter.1 hc).2
    simp only [bij.injOn.leftInvOn_invFunOn hc]
    rw [← ht c hc, byZero_apply toQ_injective]

variable [TopologicalSpace k] {ρ : Representation k (NumberFieldGaloisGroup K) V}

theorem isContinuous_ind [IsTopologicalRing k] (h : IsNumberFieldGaloisRepresentation ρ) : IsContinuous (ind ρ) :=
  isContinuous_induce _ _ (isOpenEmbedding_toQ K) h.continuous

theorem unramified_ind (h : IsNumberFieldGaloisRepresentation ρ) : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ σ, IsInertia p σ → ind ρ σ = 1 := by
  filter_upwards [eventually_below h.unramified, eventually_not_dvd_discr K] with p h1 h2 hp
  exact ind_inertia hp h2 h1
end

section
variable {V : Type} [AddCommGroup V] [Module ℚ_[ℓ] V] {ρ : Representation ℚ_[ℓ] (NumberFieldGaloisGroup K) V}

theorem isGaloisRep_ind (h : IsNumberFieldGaloisRepresentation ρ) : IsGaloisRep (ind ρ) := ⟨isContinuous_ind h, unramified_ind h⟩

theorem mostlySmall_ind [FiniteDimensional ℚ_[ℓ] V] {θ : ℝ} (h : MostlySmallOverNumberField ρ θ) : MostlySmall (ind ρ) θ := by
  obtain ⟨hθ, C, h⟩ := h
  refine ⟨hθ, Module.finrank ℚ K * |C|, densityOne_mono tendsto_primeVal (densityOne_primes h) ?_⟩
  filter_upwards [tendsto_primeVal.eventually (eventually_not_dvd_discr K)] with p hd hp F hF
  obtain ⟨s, hs, e⟩ := trace_ind ρ p.2 hd hF
  choose! a h1 h2 using fun v hv => hp v hv _ (hs v hv)
  refine ⟨∑ v ∈ ofNorm K p.val, a v, ?_, ?_⟩ <;> push_cast
  · exact e.trans (Finset.sum_congr rfl fun v hv => h1 v (mem_ofNorm.1 hv))
  · refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_card_nsmul _ _ (|C| * (p.val : ℝ) ^ θ) fun v hv => (h2 v (mem_ofNorm.1 hv)).trans ?_).trans ?_)
    · rw [mem_ofNorm.1 hv]
      gcongr
      exact le_abs_self C
    · rw [nsmul_eq_mul, mul_assoc]
      gcongr
      exact card_ofNorm _

theorem good_ind {p₀ : ℕ} {v : Place K} (h : IsLargeUnramifiedPlace ℓ p₀ ρ v) : Good p₀ (ind ρ) (below v) := by
  obtain ⟨p, hp, le, ne, mem, hd, h⟩ := h
  rw [(natCast_mem_iff hp v).1 mem]
  exact ⟨hp, le, ne, ind_inertia hp hd fun v hv => h v ((natCast_mem_iff hp v).2 hv)⟩
end

end Weights.Field
