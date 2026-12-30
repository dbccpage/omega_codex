import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.TowerOfCovers.GaloisCovers

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Cv
open ShtukaTheory.Abelian Pre
open scoped PowerSeries nonZeroDivisors

variable {R : Type} [CommRing R] {n g : ℕ} {M : Pre R n} {ℓ : ℕ} [Fact ℓ.Prime]

namespace RealModel

theorem le_one_of_residue {v : AbsoluteValue Qbar ℝ} {k : Type} [Field k] (ρ : integers v →+* k) (h : ∀ a, ρ a = 0 ↔ v a < 1)
    (a : integers v) : v a ≤ 1 := by
  by_contra ha
  rw [not_le] at ha
  have h0 : (a : Qbar) ≠ 0 := fun e => by rw [e, map_zero] at ha; exact absurd ha (by norm_num)
  have h1 : v (a : Qbar)⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ ha
  let b : integers v := ⟨(a : Qbar)⁻¹, Subring.subset_closure h1.le⟩
  have : a * b = 1 := Subtype.ext (mul_inv_cancel₀ h0)
  have := congrArg ρ this
  rw [map_mul, (h b).2 h1, mul_zero, map_one] at this
  exact zero_ne_one this

theorem rep_ker (hM : M.IsModel g) {S k L : Type} [CommRing S] [CommRing k] {φ : R →+* S} (ρ : S →+* k)
    (hρ : Function.Surjective ρ) {l} {μ : L → V n R} {N : ℕ} (B : M.Rep φ l μ N) (B' : M.Rep (ρ.comp φ) l μ N) :
    ∃ γ : B.B →+* B'.B, RingHom.ker γ = (RingHom.ker ρ).map (algebraMap S B.B) := by
  obtain ⟨γ, ⟨e, hγ⟩, -⟩ := B.univ B'.B ((algebraMap k B'.B).comp ρ) _ B'.Q B'.p rfl B'.fits
  refine ⟨γ, le_antisymm (fun x hx => ?_) (Ideal.map_le_iff_le_comap.2 fun a ha => ?_)⟩
  · let π := Ideal.Quotient.mk ((RingHom.ker ρ).map (algebraMap S B.B))
    let ψ := ρ.liftOfSurjective hρ ⟨π.comp (algebraMap S B.B), fun a ha =>
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ ha)⟩
    have hψ : ψ.comp ρ = π.comp (algebraMap S B.B) := ρ.liftOfRightInverse_comp _ _ _
    have m := maps_map (α := π) rfl B.Q
    obtain ⟨δ, ⟨e', hδ⟩, -⟩ := B'.univ _ ψ _ _ _ (by rw [← RingHom.comp_assoc, hψ]; rfl) (hM.fits_map (m.nsmul N) B.fits)
    have := hM.rep_ext B (by rw [RingHom.comp_assoc, e, ← RingHom.comp_assoc, e', hψ]) (hγ.comp hδ) m
    apply Ideal.Quotient.eq_zero_iff_mem.1
    change π x = 0
    rw [← this, RingHom.comp_apply, RingHom.mem_ker.1 hx, map_zero]
  · have := RingHom.congr_fun e a
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.mem_ker.1 ha, map_zero] at this
    exact this

theorem rep_generic (hB : RepBasic M) {S K L : Type} [CommRing S] [Field K] [Algebra S K] [IsFractionRing S K] {φ : R →+* S}
    {ω : R →+* K} (h : (algebraMap S K).comp φ = ω) {l} {μ : L → V n R} {N : ℕ} (B : M.Rep φ l μ N) (B' : M.Rep ω l μ N)
    [Module.Flat S B.B] : ∃ γ : B.B →+* B'.B, γ.comp (algebraMap S _) = (algebraMap K _).comp (algebraMap S K) ∧
      M.Maps γ B.Q B'.Q ∧ Function.Injective γ ∧ ∀ f, ∃ (x : B.B) (c : S), c ≠ 0 ∧ f * γ (algebraMap S _ c) = γ x := by
  obtain ⟨γ, ⟨e, hγ⟩, -⟩ := B.univ B'.B ((algebraMap K B'.B).comp (algebraMap S K)) _ B'.Q B'.p
    (by rw [RingHom.comp_assoc, h]) B'.fits
  let _ := γ.toAlgebra
  let _ := ((algebraMap K B'.B).comp (algebraMap S K)).toAlgebra
  have : IsScalarTower S K B'.B := .of_algebraMap_eq' rfl
  have : IsScalarTower S B.B B'.B := .of_algebraMap_eq' e.symm
  have := (Algebra.isLocalization_iff_isPushout S⁰ K).2 (hB.base B B' h hγ).symm
  have := (algebraMap S K).domain_nontrivial
  refine ⟨γ, e, hγ, IsLocalization.injective B'.B (M := Algebra.algebraMapSubmonoid B.B S⁰) ?_, fun f => ?_⟩
  · rintro _ ⟨c, hc, rfl⟩
    refine mem_nonZeroDivisors_iff_left.2 fun x hx => Module.Flat.isSMulRegular_of_nonZeroDivisors (M := B.B) hc ?_
    simpa [Algebra.smul_def] using hx
  · obtain ⟨⟨x, _, c, hc, rfl⟩, hx⟩ := IsLocalization.surj (Algebra.algebraMapSubmonoid B.B S⁰) f
    exact ⟨x, c, nonZeroDivisors.ne_zero hc, hx⟩

end RealModel
open RealLevel RealModel

theorem realModel_of (hV : LValuation) (hX : LExpansionPrinciple) (hM : M.IsModel g) (hB : RepBasic M) (hF : PencilFinite M g)
    (hE : PencilEtale M g) (hT : PencilExpand M g) (hD : CurveDomain M g) (hL : RealLevel M g ℓ) : RealModel M g ℓ := by
  intro s p v φ ω tor C c j B hp hpl hω
  obtain ⟨-, _, hu, k, _, _, ρ, hρ, -, hρv⟩ := hV p v hp
  have hN : IsUnit ((ℓ ^ j : ℕ) : integers v) := hu _ fun h =>
    hpl ((Nat.prime_dvd_prime_iff_eq hp.prime Fact.out).1 (hp.prime.dvd_of_dvd_pow h))
  have hNk : IsUnit ((ℓ ^ j : ℕ) : k) := map_natCast ρ _ ▸ hN.map ρ
  have := ((hE _ _ _ s.pencil _ φ _ hN).2 B).1
  obtain ⟨B'⟩ := hB.nonempty ω s.σ s.υ (ℓ ^ j) (isUnit_level j)
  obtain ⟨γ, e, hγ, hinj, hsurj⟩ := rep_generic hB (K := Qbar) hω B B'
  have := hD s Qbar ω _ (isUnit_level j) B'
  have : IsDomain B.B := hinj.isDomain γ
  obtain ⟨α', hα'⟩ := level_exists_algHom B' rfl (level_fits c.lim j)
  have hlev := hL s ω tor C c j B' α' hα'
  let α : B.B →ₐ[integers v] C.A := ⟨α'.toRingHom.comp γ, fun a =>
    (congrArg α' (RingHom.congr_fun e a)).trans (α'.commutes _)⟩
  have hα : M.Maps α.toRingHom B.Q (c.Q j) := hγ.comp hα'
  have hαi : Function.Injective α := (c.lim.inj j B' α' hα').comp hinj
  have hprime : ((Ideal.span {a : integers v | v a < 1}).map (algebraMap _ B.B)).IsPrime := by
    obtain ⟨B₀⟩ := hB.nonempty (ρ.comp φ) s.σ s.υ (ℓ ^ j) hNk
    have := hD s k _ _ hNk B₀
    obtain ⟨γ₀, h⟩ := rep_ker hM ρ hρ B B₀
    have e₀ : {a : integers v | v a < 1} = RingHom.ker ρ := Set.ext fun a => (hρv a).symm
    rw [e₀, Ideal.span_eq, ← h]
    exact RingHom.ker_isPrime γ₀
  have ho := hM.origin_fits s φ
  have ho' : M.Fits s.σ s.υ (ℓ ^ j • (0 : M.Pt φ)) (φ ∘ s.o) := by rw [smul_zero]; exact ho.1
  obtain ⟨χ, ⟨eχ, hχ⟩, -⟩ := B.univ _ (RingHom.id _) φ 0 _ rfl ho'
  have hχt : χ (B.fn s.τ) = 0 := (hM.rep_fn B hχ ho'.1 ho'.2.1 _).trans ho.2
  have eχ' : ∀ a, χ (algebraMap _ _ a) = a := RingHom.congr_fun eχ
  obtain ⟨b, ⟨b1, b2, b3⟩, -⟩ := (((hT _ _ _ s.pencil _ φ _ hN) (integers v)).2 B).1 χ hχt
  have hC : ∀ a : integers v, C.taylor (α (algebraMap _ _ a)) = PowerSeries.C (a : Qbar) := fun a => by
    rw [α.commutes]; exact C.taylor.commutes _
  have hb : (PowerSeries.map (integers v).subtype).comp b = C.taylor.toRingHom.comp α.toRingHom := by
    refine ((((hT _ _ _ s.pencil _ φ _ hN) Qbar).2 B).1 ((integers v).subtype.comp χ) (by simp [hχt])).unique
      ⟨?_, by simp [b2], fun a => by simp [b3]⟩ ⟨?_, ?_, fun a => (hC a).trans (by simp [eχ'])⟩
    · rw [← b1]
      ext x
      simp only [RingHom.comp_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map]
    · refine hM.rep_ext B (RingHom.ext fun a => ?_) (hα.comp (c.taylor_zero j)) (hχ.comp (Maps.zero hω))
      exact (congrArg PowerSeries.constantCoeff (hC a)).trans (by simp [eχ'])
    · rw [RingHom.comp_apply, hM.rep_fn B hα (level_fits c.lim j).1 (level_fits c.lim j).2.1, ← c.taylor_t, Tower.t, c.y]
      rfl
  have hb' : ∀ x m, (C.taylor (α x)).coeff m = ((b x).coeff m : integers v) := fun x m =>
    (congrArg (PowerSeries.coeff m) (RingHom.congr_fun hb x)).symm.trans (PowerSeries.coeff_map (integers v).subtype m (b x))
  have hr : α.range = C.model v j := by
    refine le_antisymm ?_ (Algebra.adjoin_le ?_)
    · rintro _ ⟨x, rfl⟩
      refine Algebra.subset_adjoin ⟨hlev ▸ ⟨γ x, rfl⟩, fun m => ?_⟩
      exact (congrArg v (hb' x m)).trans_le (le_one_of_residue ρ hρv _)
    · rintro f ⟨h1, h2⟩
      rw [← hlev] at h1
      obtain ⟨f', hf'⟩ := h1
      obtain ⟨x, a, ha, hx⟩ := hsurj f'
      have hx' : f * α (algebraMap _ _ a) = α x := by
        rw [← hf']
        exact (map_mul α' _ _).symm.trans (congrArg α' hx)
      obtain ⟨y, rfl⟩ := hX p v hp B.B (B.fn s.τ) ⟨b, fun a => (b3 a).trans (by rw [eχ']; rfl)⟩ b2
        ((hF _ _ _ s.pencil _ φ _ hN).2 B).1 hprime x a ha fun m => ⟨⟨_, Subring.subset_closure (h2 m)⟩, Subtype.ext (by
          refine (hb' x m).symm.trans ?_
          rw [← hx', map_mul, hC, PowerSeries.coeff_mul_C, mul_comm]
          rfl)⟩
      have hunit : IsUnit (α (algebraMap _ _ a)) := by
        rw [α.commutes]
        exact (IsUnit.mk0 (a : Qbar) fun h => ha (Subtype.ext h)).map (algebraMap Qbar C.A)
      rw [map_mul, mul_comm] at hx'
      exact ⟨y, (hunit.mul_left_cancel hx').symm⟩
  exact ⟨(AlgEquiv.ofInjective α hαi).trans (Subalgebra.equivOfEq _ _ hr), hα.congr (RingHom.ext fun _ => rfl)⟩

end AbelianMotives.ClassicalResults₂.Cv
