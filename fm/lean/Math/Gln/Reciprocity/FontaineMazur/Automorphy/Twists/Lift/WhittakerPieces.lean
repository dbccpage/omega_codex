import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.WeakIntegrals

open NumberField IsDedekindDomain Matrix MeasureTheory UnitaryLift UnitaryLift.S0 SymplecticTransfer LocalHarmonicAnalysis.Jac
open AdelicSymplecticBasics (Pl Fv)

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}

structure FontaineMazurTheory.Automorphy.Twists.Lift.IsCuspidalKernel (m₀ : LocalOddUnitary n v → ℂ) : Prop where
  locallyConstant : IsLocallyConstant m₀
  support : HasCompactSupport m₀
  cuspidal : ∀ j, 1 ≤ j → j ≤ n → ∀ ν : Measure (UQ n j (SemilocalCompletion v)), ν.IsHaarMeasure → ∀ x y, ∫ u, m₀ (x * u.1 * y) ∂ν = 0

structure FontaineMazurTheory.Automorphy.Twists.Lift.IsTestFor (ψ : Psi v) (m₀ f : LocalOddUnitary n v → ℂ) : Prop where
  smooth : FSmooth f
  whittaker : ∀ x ∈ OddUnitaryBorelRadical n (SemilocalCompletion v), ∀ g, f (x * g) = semilocalAddChar₂ ψ (UnitaryLift.whittakerArgument x) * f g
  support : ∃ C, IsCompact C ∧ ∀ g, f g ≠ 0 → ∃ x ∈ OddUnitaryBorelRadical n (SemilocalCompletion v), x⁻¹ * g ∈ C
  reproduces : ∀ g, ∫ x, m₀ x * f (g * x) ∂haarAny (LocalOddUnitary n v) = f g

namespace UnitaryLift.S0

open FontaineMazurTheory.Automorphy.Twists.Lift in
theorem _root_.FontaineMazurTheory.Automorphy.Twists.Lift.exists_pieces (hok : IsUnramifiedAdditiveDatum ψ) (w : Ov v) (ρ : AutomorphicComparison.Rp (GL (Fin (2 * n + 1)) (Fv E w.1)))
    (hw : cP w.1 ≠ w.1) (hρ : AutomorphicRepresentationsGL.SC ρ) :
    ∃ (F : ℤ → LocalOddUnitary n v → ℂ) (m₀ : LocalOddUnitary n v → ℂ), F 0 ≠ 0 ∧ IsCuspidalKernel m₀ ∧ (∀ k, IsTestFor ψ m₀ (F k)) ∧
      ∀ (k : ℤ) 𝒲, IsUnitaryWhittakerModel ψ 𝒲 → ∀ W ∈ 𝒲,
        ((∀ y : ℂ, AutomorphicRepresentationsGL.IsIsomorphicRep (ρ.tw y) ρ → (qv w.1 : ℂ) ^ (-(k * y)) = 1) →
          ∀ y, IsIsomorphicViaPlace w 𝒲 (ρ.tw y) → OddUnitaryWhittakerIntegral W (F k) = (qv w.1 : ℂ) ^ (-(k * y)) * OddUnitaryWhittakerIntegral W (F 0)) ∧
        ((∀ y, ¬IsIsomorphicViaPlace w 𝒲 (ρ.tw y)) → OddUnitaryWhittakerIntegral W (F k) = 0) := by
  have hs : Smooth ρ.π := hρ.2.1.1
  have hi : Irred ρ.π := hρ.2.1.2
  haveI := hi.1
  let ρ' : Representation ℂ (LocalOddUnitary n v) ρ.Y := ρ.π.comp (toGL w)
  obtain ⟨ip, χ, U, csj⟩ := uni_of (n := n) hw hρ
  haveI : (haarAny (LocalOddUnitary n v)).IsInvInvariant := localOddUnitary_isInvInvariant hw _
  obtain ⟨a, ha⟩ := exists_ne (0 : ρ.Y)
  obtain ⟨c, hc, u, hu0, hu⟩ := exists_u (μ := haarAny (LocalOddUnitary n v)) U ha
  have H : Hyp (dG w) ρ' (ip u) := U.hyp u (csj u)
  obtain ⟨z, hzc, hdz, cρ, hcρ, hρz⟩ := centre (n := n) hw hs hi
  have hP : 0 < 2 * n + 1 := by omega
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ (2 * n + 1) := ⟨_, Complex.isPrimitiveRoot_exp _ (by omega)⟩
  have hζ0 := hζ.ne_zero hP.ne'
  have hb1 : (1 : ℂ) ^ (2 * n + 1) = cρ / cρ := by rw [one_pow, div_self hcρ]
  have hFρ : ∀ v' : ρ.Y, ∀ j, ScaledFourierCoefficient (normalizedHaar (LocalOddUnitary n v) (OddUnitaryIntegralPoints n v)) H (U.sm v') 1 (j + (2 * n + 1 : ℕ)) =
      ScaledFourierCoefficient (normalizedHaar (LocalOddUnitary n v) (OddUnitaryIntegralPoints n v)) H (U.sm v') 1 j := fun v' j =>
    scaledFourierCoefficient_add_period H (U.sm v') hdz hcρ hρz hρz one_ne_zero hb1 j
  have hI := irr_of (n := n) hw hi
  obtain ⟨Λ, hΛ0, hΛ⟩ := exists_whittakerFunctional_supercuspidal (n := n) hok hw hρ
  have hpos : Φ (normalizedHaar (LocalOddUnitary n v) (OddUnitaryIntegralPoints n v)) (dG w) ρ' (ip u) ρ' u 0 u ≠ 0 := fun e =>
    U.pos_int (μ := normalizedHaar (LocalOddUnitary n v) (OddUnitaryIntegralPoints n v)) hu0 (by rw [← Φ_spec H (U.sm u), e, map_zero])
  have h0 : ScaledFourierCoefficient (normalizedHaar (LocalOddUnitary n v) (OddUnitaryIntegralPoints n v)) H (U.sm u) 1 0 ≠ 0 := fun e => hpos (by
    have := congrArg (· u) e
    simpa [scaledFourierCoefficient_apply] using this)
  obtain ⟨l, -, hl⟩ := dft_ne hP hζ (hFρ u) h0
  have ht0 : ζ ^ l ≠ 0 := pow_ne_zero _ hζ0
  have htP : (ζ ^ l) ^ (2 * n + 1) = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  set T := twS (2 * n + 1) (ScaledFourierCoefficient (normalizedHaar (LocalOddUnitary n v) (OddUnitaryIntegralPoints n v)) H (U.sm u) 1) (ζ ^ l) with hTdef
  have hTw := Ψ_tw H (U.sm u) (hFρ u) ht0 htP one_ne_zero
  have hsurj : Function.Surjective T := by
    rcases hI.2 (LinearMap.range T) (fun g y hy => by
      obtain ⟨b, rfl⟩ := hy
      refine ⟨((ζ ^ l / 1) ^ (dG w g))⁻¹ • ρ' g b, ?_⟩
      rw [map_smul, hTw, smul_smul, inv_mul_cancel₀ (zpow_ne_zero _ (by simpa using ht0)), one_smul]) with e | e
    · exact absurd (LinearMap.range_eq_bot.1 e) hl
    · exact LinearMap.range_eq_top.1 e
  obtain ⟨y1, hy1⟩ : ∃ y, Λ y ≠ 0 := by by_contra! H'; exact hΛ0 (LinearMap.ext H')
  obtain ⟨x, rfl⟩ := hsurj y1
  obtain ⟨j0, hj0⟩ := core_c H (U.sm u) Λ (ζ ^ l) x hy1
  let m : ℤ → LocalOddUnitary n v → ℂ := fun j => cf (dG w) ρ' (ip u) x j
  have hWF := fun j => stWF E n v ψ hok (m j) (U.lc _ x j) (csj u x j)
  obtain ⟨J, hJ, hJm⟩ := exists_isOpen_cf_mul_right_invariant U u
  let Wf : LocalOddUnitary n v → ℂ := fun g => Λ (ρ' g u)
  have hWfc : Continuous Wf := ((U.sm u).comp Λ).continuous
  have hWfw : ∀ y ∈ OddUnitaryBorelRadical n (SemilocalCompletion v), ∀ g, Wf (y * g) = (semilocalAddChar₂ ψ (whittakerArgument y))⁻¹ * Wf g := fun y hy g => by
    simp only [Wf, map_mul, Module.End.mul_apply]; exact hΛ y hy _
  have hA : wF ψ (m j0) ≠ 0 := fun e => hj0 (by
    have h1 := (hWF j0).2.2.2.1 Wf hWfc hWfw
    rw [e, oddUnitaryWhittakerIntegral_zero] at h1
    rw [Φ_spec H (U.sm u)]
    exact Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun g => mul_comm _ _)) h1.symm)
  refine ⟨fun k => wF ψ (m (j0 + k)), m0 (dG w) ρ' ip c a, by simpa only [add_zero] using hA,
    ⟨m0_lc U c a, m0_cs U c a, fun j' hj1 hjn ν hν x' y' =>
      m0_cusp U (isClosed_unitaryUnipotentRadical _) (fun q hq => dG_eq_zero_of_mem_UQ hjn hq) ν c a (mem_span_parabolicRadical_sub_self hw hρ hj1 hjn) x' y'⟩,
    fun k => ⟨(hWF _).2.2.1 ⟨J, hJ, fun g k hk => hJm x _ g k hk⟩, (hWF _).1, ⟨_, csj u x _, (hWF _).2.1⟩,
      (hWF _).2.2.2.2 _ (m0_lc U c a) (m0_cs U c a) (matrix_coefficient_reproducing U hc hu x _)⟩, fun k 𝒲 hW W hWm => ?_⟩
  simp only [add_zero]
  · have hWc : Continuous W := (hW.1.2.2.1 W hWm).isLocallyConstant.continuous
    have hZG : ∀ j, OddUnitaryWhittakerIntegral W (wF ψ (m j)) = ∫ g, W g * m j g ∂normalizedHaar (LocalOddUnitary n v) (OddUnitaryIntegralPoints n v) :=
      fun j => (hWF j).2.2.2.1 W hWc (hW.2.1 W hWm)
    refine ⟨fun hk y ⟨T', Ti, Tr, Te⟩ => ?_, fun hno => ?_⟩
    · obtain ⟨a', rfl⟩ : W ∈ LinearMap.range T' := Tr ▸ hWm
      let L : ρ.Y →ₗ[ℂ] ℂ := LinearMap.proj 1 ∘ₗ T'
      have key : ∀ j, ∫ g, T' a' g * m j g ∂normalizedHaar (LocalOddUnitary n v) (OddUnitaryIntegralPoints n v) =
          ((qv w.1 : ℂ) ^ (-y)) ^ j * L (Φ (normalizedHaar (LocalOddUnitary n v) (OddUnitaryIntegralPoints n v)) (dG w) ρ' (ip u) ρ' a' j x) := fun j => by
        rw [Φ_spec H (U.sm a'), ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
        dsimp only
        have e1 : T' a' g = ((‖(toGL w g).val.det‖ : ℝ) : ℂ) ^ y * L (ρ' g a') := by
          have h1 := congrFun (Te g a') 1
          simp only [rt, one_mul] at h1
          have e2 : T' ((ρ.tw y).π (toGL w g) a') = ((‖(toGL w g).val.det‖ : ℝ) : ℂ) ^ y • T' (ρ.π (toGL w g) a') :=
            T'.map_smul _ _
          rw [← h1, e2]; rfl
        rw [e1, norm_det_cpow]
        simp only [m, cf]
        split_ifs with hg
        · rw [show detValuation (toGL w g) = j from hg]; ring
        · simp
      have Hk : ∀ t : ℂ, t ≠ 0 → t ^ (2 * n + 1) = 1 → t ^ k ≠ 1 → ∀ T'' : ρ.Y →ₗ[ℂ] ρ.Y,
          (∀ h x, T'' (ρ' h x) = (t / 1) ^ (dG w h) • ρ' h (T'' x)) → T'' = 0 := fun t ht _ htk T'' hT'' => by
        by_contra hT0
        obtain ⟨y', hy', hr⟩ := exists_twist_iso_self_of_endomorphism (n := n) hw hi ht T'' hT0 (fun g x => by
          have := hT'' g x; rw [div_one] at this; exact this)
        have := hk y' hr
        rw [show -((k : ℂ) * y') = (k : ℂ) * (-y') by ring, Complex.cpow_int_mul, hy'] at this
        exact htk this
      have hper := core_a H (U.sm a') hP hζ (hFρ a') one_ne_zero k Hk j0
      have hper' : Φ (normalizedHaar (LocalOddUnitary n v) (OddUnitaryIntegralPoints n v)) (dG w) ρ' (ip u) ρ' a' (j0 + k) x =
          Φ (normalizedHaar (LocalOddUnitary n v) (OddUnitaryIntegralPoints n v)) (dG w) ρ' (ip u) ρ' a' j0 x := by
        have := congrArg (· x) hper
        change (1 : ℂ) ^ (-(j0 + k)) • Φ (normalizedHaar (LocalOddUnitary n v) (OddUnitaryIntegralPoints n v)) (dG w) ρ' (ip u) ρ' a' (j0 + k) x =
          (1 : ℂ) ^ (-j0) • Φ (normalizedHaar (LocalOddUnitary n v) (OddUnitaryIntegralPoints n v)) (dG w) ρ' (ip u) ρ' a' j0 x at this
        rwa [_root_.one_zpow, _root_.one_zpow, one_smul, one_smul] at this
      rw [hZG, hZG, key, key, hper', show -((k : ℂ) * y) = (k : ℂ) * (-y) by ring, Complex.cpow_int_mul,
        zpow_add₀ (cpow_ne y)]
      ring
    · obtain ⟨cσ, hσz⟩ := exists_rep_eq_smul_one_of_central hW.1 hzc
      have h𝒲 := Submodule.nontrivial_iff_ne_bot.2 hW.1.2.1
      have hcσ : cσ ≠ 0 := fun c0 => by
        obtain ⟨ξ, hξ⟩ := exists_ne (0 : 𝒲)
        refine hξ ?_
        have e : hW.1.1.rep z (hW.1.1.rep z⁻¹ ξ) = ξ := by
          rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
        rw [← e, hσz, c0, zero_smul]; rfl
      obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (cσ / cρ) hP
      have hb0 : b ≠ 0 := fun e => div_ne_zero hcσ hcρ (by rw [← hb, e, zero_pow hP.ne'])
      have hσsm : ∀ ξ : 𝒲, IsLocallyConstant fun g => hW.1.1.rep g ξ := WhittakerFunctionals.smooth_lc (smooth_rep_of_irrAdmFn hW.1)
      have vanish : ∀ j, ∫ g, W g * m j g ∂normalizedHaar (LocalOddUnitary n v) (OddUnitaryIntegralPoints n v) = 0 := fun j => by
        by_contra hne
        let L' : 𝒲 →ₗ[ℂ] ℂ := LinearMap.proj 1 ∘ₗ 𝒲.subtype
        have h0 : Φ (normalizedHaar (LocalOddUnitary n v) (OddUnitaryIntegralPoints n v)) (dG w) ρ' (ip u) hW.1.1.rep ⟨W, hWm⟩ j x ≠ 0 := fun e => hne (by
          have := Φ_spec (μ := normalizedHaar (LocalOddUnitary n v) (OddUnitaryIntegralPoints n v)) H (hσsm ⟨W, hWm⟩) j x L'
          rw [e, map_zero] at this
          rw [this]
          refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
          simp [L', IsRightInvariantSpace.rep_val, rt, mul_comm, m])
        obtain ⟨c', hc', T'', hT0, hT⟩ := core_b H (hσsm ⟨W, hWm⟩) hP hζ
          (scaledFourierCoefficient_add_period H (hσsm ⟨W, hWm⟩) hdz hcρ hρz hσz hb0 hb) hb0 h0
        obtain ⟨y, hy⟩ := exists_twist_iso_whittakerModel (n := n) hw hi hW.1 hc' T'' hT0 hT
        exact hno y hy
      rw [hZG, vanish]

end UnitaryLift.S0
