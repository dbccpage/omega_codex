import Gln.Reciprocity.RegularWeight.Algebra.LiftingAlgebra.Defs

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing FramedDeformation

namespace ChangeOfWeight.KrullIntersectionThickenedPoints
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem isNilpotent_ker_lift_maximalIdeal_pow {L : Type} [CommRing L] [IsLocalRing L] [Algebra (OE E) L] (ρL : L →ₐ[OE E] Ql l) (k : ℕ)
    (h : ∀ a ∈ maximalIdeal L ^ (k + 1), ρL a = 0) :
    IsNilpotent (RingHom.ker (Ideal.Quotient.liftₐ (maximalIdeal L ^ (k + 1)) ρL h)) := by
  have hL : ∀ z : L, ρL z = 0 → z ∈ maximalIdeal L := fun z hz => by
    by_contra hn
    have := ((IsLocalRing.notMem_maximalIdeal).1 hn).map ρL
    rw [hz] at this; exact not_isUnit_zero this
  have hk : RingHom.ker (Ideal.Quotient.liftₐ (maximalIdeal L ^ (k + 1)) ρL h) ≤
      (maximalIdeal L).map (Ideal.Quotient.mk (maximalIdeal L ^ (k + 1))) := by
    intro z hz
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact Ideal.mem_map_of_mem _ (hL w hz)
  refine ⟨k + 1, ?_⟩
  rw [Ideal.zero_eq_bot, eq_bot_iff]
  refine le_trans (Ideal.pow_right_mono hk (k + 1)) ?_
  rw [← Ideal.map_pow, Ideal.map_quotient_self]

theorem krullL {L : Type} [CommRing L] [IsLocalRing L] [IsNoetherianRing L] [Algebra (OE E) L]
    (ρL : L →ₐ[OE E] Ql l) (hm : maximalIdeal L ≤ RingHom.ker ρL) (hl : IsUnit (l : L)) (z : L)
    (H : ∀ (C : Type) [CommRing C] [Algebra (OE E) C] (π : C →ₐ[OE E] Ql l), IsUnit (l : C) →
      IsNilpotent (RingHom.ker π) → ∀ φ : L →ₐ[OE E] C, π.comp φ = ρL → φ z = 0) : z = 0 := by
  have key : ∀ k : ℕ, z ∈ maximalIdeal L ^ (k + 1) := by
    intro k
    have h : ∀ a ∈ maximalIdeal L ^ (k + 1), ρL a = 0 := fun a ha =>
      hm (Ideal.pow_le_self (Nat.succ_ne_zero k) ha)
    have := H _ (Ideal.Quotient.liftₐ (maximalIdeal L ^ (k + 1)) ρL h)
      (by simpa using hl.map (Ideal.Quotient.mk (maximalIdeal L ^ (k + 1)))) (isNilpotent_ker_lift_maximalIdeal_pow ρL k h)
      (Ideal.Quotient.mkₐ (OE E) _) (AlgHom.ext fun _ => rfl)
    exact Ideal.Quotient.eq_zero_iff_mem.1 this
  have := Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal L) (Ideal.IsMaximal.ne_top inferInstance)
  rw [← Ideal.mem_bot, ← this, Ideal.mem_iInf]
  intro i
  rcases i with _ | i
  · simp
  · exact key i

theorem krullS {S : Type} [CommRing S] [IsDomain S] [IsNoetherianRing S] [Algebra (OE E) S]
    (ρ : S →ₐ[OE E] Ql l) (s : S)
    (H : ∀ (C : Type) [CommRing C] [Algebra (OE E) C] (π : C →ₐ[OE E] Ql l), IsUnit (l : C) →
      IsNilpotent (RingHom.ker π) → ∀ φ : S →ₐ[OE E] C, π.comp φ = ρ → φ s = 0) : s = 0 := by
  have hp : (RingHom.ker ρ).IsPrime := RingHom.ker_isPrime ρ
  have hu : ∀ y : (RingHom.ker ρ).primeCompl, IsUnit (ρ y) := fun y => isUnit_iff_ne_zero.2 y.2
  have hρL : ∀ t, IsLocalization.liftAlgHom (S := Localization.AtPrime (RingHom.ker ρ)) hu
      (algebraMap S _ t) = ρ t := fun t => IsLocalization.lift_eq hu t
  have hm : maximalIdeal (Localization.AtPrime (RingHom.ker ρ)) ≤
      RingHom.ker (IsLocalization.liftAlgHom (S := Localization.AtPrime (RingHom.ker ρ)) hu) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_le_iff_le_comap]
    intro t ht
    simp only [Ideal.mem_comap, RingHom.mem_ker]
    rw [hρL]; exact ht
  have hl : IsUnit (l : Localization.AtPrime (RingHom.ker ρ)) := by
    have : (l : S) ∈ (RingHom.ker ρ).primeCompl := by
      show ρ (l : S) ≠ 0
      rw [map_natCast]; exact_mod_cast (Fact.out : l.Prime).ne_zero
    simpa using IsLocalization.map_units (Localization.AtPrime (RingHom.ker ρ)) (⟨_, this⟩ : (RingHom.ker ρ).primeCompl)
  have h5 := krullL _ hm hl (algebraMap S _ s) fun C _ _ π h1 h2 φ h3 => by
    refine H C π h1 h2 (φ.comp (IsScalarTower.toAlgHom (OE E) S _)) ?_
    ext t
    have := AlgHom.congr_fun h3 (algebraMap S _ t)
    simp only [AlgHom.comp_apply] at this ⊢
    rw [IsScalarTower.coe_toAlgHom', this, hρL]
  have inj : Function.Injective (algebraMap S (Localization.AtPrime (RingHom.ker ρ))) :=
    IsLocalization.injective (Localization.AtPrime (RingHom.ker ρ))
      (Ideal.primeCompl_le_nonZeroDivisors (RingHom.ker ρ))
  exact inj (h5.trans (map_zero _).symm)

theorem krull {R : CompleteNoetherianLocalAlgebra E} (ξ : OPt R) (𝔮 𝔮' : Ideal R.R) [hq' : 𝔮'.IsPrime] (h0 : 𝔮' ≤ RingHom.ker ξ)
    (H : ∀ (C : Type) [CommRing C] [Algebra (OE E) C] (π : C →ₐ[OE E] Ql l), IsUnit (l : C) →
      IsNilpotent (RingHom.ker π) → ∀ ψ : R.R →ₐ[OE E] C, π.comp ψ = ξ.pt → 𝔮' ≤ RingHom.ker ψ →
      𝔮 ≤ RingHom.ker ψ) : 𝔮 ≤ 𝔮' := by
  have hz : ∀ a ∈ 𝔮', ξ.pt a = 0 := fun a ha => by
    have : ξ a = 0 := h0 ha
    simp [OPt.pt, this]
  intro a ha
  refine Ideal.Quotient.eq_zero_iff_mem.1 (krullS (Ideal.Quotient.liftₐ 𝔮' ξ.pt hz) _ fun C _ _ π h1 h2 φ h3 => ?_)
  refine H C π h1 h2 (φ.comp (Ideal.Quotient.mkₐ (OE E) 𝔮')) ?_ (fun r hr => ?_) ha
  · ext r
    have := AlgHom.congr_fun h3 (Ideal.Quotient.mk 𝔮' r)
    exact this
  · show φ (Ideal.Quotient.mk 𝔮' r) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hr, map_zero]

end ChangeOfWeight.KrullIntersectionThickenedPoints
