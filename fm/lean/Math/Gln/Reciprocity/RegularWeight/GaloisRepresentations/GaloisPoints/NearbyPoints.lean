import Gln.Reciprocity.RegularWeight.GaloisRepresentations.GaloisPoints.PointIdeals
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.GaloisPoints.RepeatedRootDiscriminant
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.GaloisPoints.TorsionToGalois
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.GaloisPoints.TorsionPointLimits
import Gln.Reciprocity.RegularWeight.Algebra.Patching.FirstOrderDeterminant
section

open scoped Matrix Classical NumberField
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open ArithmeticGroupCohomology (GLa)
open FramedDeformation (Trc HasRepresentativeNear TaylorWilesPrimes)

noncomputable section
namespace NormFunctor.GcD

theorem galStepD_holds : NormFunctor.C.GalStepD := by
  intro L _ _ m l _ E D R' 𝒯 C₀ J S q s θ' ε' Kf b Q Y 𝔍 Iw Cw U δ₀ Dn ix ixc hOk hnp hL hF
    hblk hTrT hExistsGaloisClosureFrobenius hV hU hb hlev hDn hne ε₀ K₀ hε₀ hε₀1 hε₀c hK₀ hε'0 z hz hzn hza hzv hzη i hT
  subst hL
  obtain ⟨E', hE, z', t, hfd, hz', ht, htor⟩ := hT
  have hClos' : LimitClosureCondition (bothBlocksCondition 𝒯) C₀ D.pol D.F D.L (fun g => D.a g) := by rw [eq_false hnp]; exact hExistsGaloisClosureFrobenius
  set η : Fin q → OE E' := fun i => z' (constantLevelPolyPiHom Y (etaVariable E i)) with hηdef
  set xg : (ℕ → G) → OE E' := fun γ => z' fun n => ix n (γ n) with hxgdef
  set thg : (ℕ → G) → ℕ → OE E' := fun γ i => z' fun n => ixc n (γ n) i with hthgdef
  have hnull : ∀ f, (∀ᶠ n in (U : Filter ℕ), f n = 0) → z' f = 0 := fun f hf =>
    Subtype.ext ((hz' f).trans (hzn f hf))
  have hbk : ∀ k, ∀ᶠ n in (U : Filter ℕ), k ≤ b n := fun k => hU (hb.eventually (eventually_ge_atTop k))
  have hesy : ∀ᶠ n in (U : Filter ℕ), ∀ zz : Fin q × Fin m,
      ‖((elementarySymmetricValue (fun a => (t (zz.1, a) : OE E')) (zz.2.val + 1) : OE E') : Ql l) - θ' ((Y n).sph zz)‖ ≤ ε' ε₀ := by
    refine eventually_all.2 fun zz => ?_
    filter_upwards [hzv zz] with n hn
    rw [← ht zz, hz']; exact hn
  have hdel : ∀ zz : Fin q × Fin m, ‖((1 + η zz.1 * ((t zz)⁻¹ : (OE E')ˣ) : OE E') : Ql l) - 1‖ ≤ ε' ε₀ := by
    intro zz
    have h1 : ‖((η zz.1 : OE E') : Ql l)‖ ≤ ε' ε₀ := by rw [hηdef, hz']; exact hzη _
    have h2 : ‖((((t zz)⁻¹ : (OE E')ˣ) : OE E') : Ql l)‖ ≤ 1 :=
      (InjectivityOfNearRoots.mem_padicClosureIntegers_iff _).1 (Subring.mem_inf.1 (((t zz)⁻¹ : (OE E')ˣ) : OE E').2).2
    have e : ((1 + η zz.1 * ((t zz)⁻¹ : (OE E')ˣ) : OE E') : Ql l) - 1 =
        ((η zz.1 : OE E') : Ql l) * ((((t zz)⁻¹ : (OE E')ˣ) : OE E') : Ql l) := by
      push_cast; ring
    rw [e, norm_mul]
    calc _ ≤ ε' ε₀ * 1 := mul_le_mul h1 h2 (norm_nonneg _) hε'0
      _ = ε' ε₀ := mul_one _
  have lev : ∀ K', ∃ S' ∈ U, ∃ x : ∀ n ∈ S', (Y n).T₁ →+* IntegersModPrimePow E' (max (Kf ε₀ K') K'),
      (∀ a : ∀ n, (Y n).I, ∀ᶠ n in (U : Filter ℕ), ∀ hn : n ∈ S',
        x n hn (X (Sum.inl (a n))) = Ideal.Quotient.mk _ (z' fun n => X (Sum.inl (a n)))) ∧
      ∀ᶠ n in (U : Filter ℕ), ∃ hn : n ∈ S', ∃ ρ : G → Matrix (Fin m) (Fin m) (Trc E' K'),
        TorsionRepOfLevel D.L D.T R' 𝒯 (Q n) ε₀ (fun z => mkT E' K' (t z : OE E'))
          (fun z => mkT E' K' (1 + η z.1 * ((t z)⁻¹ : (OE E')ˣ))) ρ ∧
        ∀ a P φ, ((Y n).inj a).1.1 ∈ Cw n → TameTaylorWilesSystems.Ov ((Y n).inj a).1.1 P → IsFrob D.L P φ →
          Cmn (((GaloisPointCoefficients.signedTriangularPow (Ideal.absNorm ((Y n).inj a).1.1.asIdeal) ((Y n).inj a).2.val : ℤ) : Trc E' (max (Kf ε₀ K') K')) *
            x n hn (X (Sum.inl a))) ((ρ φ⁻¹).charpoly.coeff (m - (((Y n).inj a).2.val + 1))) := by
    intro K'
    obtain ⟨S', hS', x, hx1, hx2⟩ := htor (max (Kf ε₀ K') K')
    refine ⟨S', hS', x, hx2, ?_⟩
    have hall : ∀ᶠ n in (U : Filter ℕ), ∀ a : (Y n).I, ∀ hn : n ∈ S',
        HasRepresentativeNear (ε' ε₀) (x n hn (X (Sum.inl a))) (θ' ((Y n).inj a)) := by
      refine UltrafilterUniformChoice.all_good U hne (fun n a => ∀ hn : n ∈ S', HasRepresentativeNear (ε' ε₀) (x n hn (X (Sum.inl a)))
        (θ' ((Y n).inj a))) fun a => ?_
      filter_upwards [hx2 a, hza a] with n hn1 hn2 hn
      exact ⟨z' fun n => X (Sum.inl (a n)), (hn1 hn).symm, by rw [hz']; exact hn2⟩
    filter_upwards [hS', hall, hesy, hbk (max (Kf ε₀ K') K')] with n hnS hna hne' hnb
    obtain ⟨hJ, hC, hd, hu⟩ := hx1 n hnS
    obtain ⟨ρ, hρ, hc⟩ := (hlev n).2.2.1 i ε₀ (max (Kf ε₀ K') K') K' E' hE (x n hnS)
      (fun z => (t z : OE E')) (fun z => 1 + η z.1 * ((t z)⁻¹ : (OE E')ˣ)) hε₀ (le_max_left _ _) hnb hfd hJ hC
      (fun z => (t z).isUnit) hd hu (fun a => hna a hnS) hdel hne'
    exact ⟨hnS, ρ, hρ, fun a P φ h1 h2 h3 => by rw [GaloisPointCoefficients.signedTriangularPow_cast]; exact hc a P φ h1 h2 h3⟩
  have hinj : ∀ i, Function.Injective fun s => t (i, s) := by
    intro j
    obtain ⟨S', hS', x, hxa, hev⟩ := lev K₀
    obtain ⟨n, hnS, ρ, hρ, -⟩ := hev.exists
    have hφ := ((hlev n).2.2.2 j).2.1
    have hφG : (Q n).φ j ∈ Gal D.L := hφ.1
    have hφi : ((Q n).φ j)⁻¹ ∈ Gal D.L := inv_mem hφG
    refine InjectivityOfNearRoots.inj_of_near hOk.pos E' (R' ((Q n).φ j)) (ρ ((Q n).φ j)) (ρ ((Q n).φ j)⁻¹) (fun s => t (j, s)) ε₀
      hε₀c ?_ (fun a c => hρ.near _ hφG a c) (hρ.frob j) (hK₀.trans_le ((hlev n).2.2.2 j).2.2)
    rw [← hρ.hom _ hφG _ hφi, mul_inv_cancel, hρ.one]
  have hK : ∀ K, ∃ r : ℕ → G → FramedDeformation.BlockMatrix₃ m (Trc E' K), (∀ᶠ n in (U : Filter ℕ), TorsionPointOfLevel D (bothBlocksCondition 𝒯) (Q n) ε₀ hE
      (fun s => mkT E' K (t s)) (fun s => mkT E' K (1 + η s.1 * ((t s)⁻¹ : (OE E')ˣ))) (r n)) ∧
      ∀ γ : ℕ → G, (∀ n, γ n ∈ Dn n) → ∀ᶠ n in (U : Filter ℕ), (r n (γ n)).toBlocks₁₁.trace = mkT E' K (xg γ) ∧
        ∀ i, (r n (γ n)).toBlocks₁₁.charpoly.coeff i = mkT E' K (thg γ i) := by
    intro K
    obtain ⟨S', hS', x, hxa, hev⟩ := lev K
    have hr : ∀ n, ∃ r : G → FramedDeformation.BlockMatrix₃ m (Trc E' K), (∃ hn : n ∈ S', ∃ ρ : G → Matrix (Fin m) (Fin m) (Trc E' K),
        TorsionRepOfLevel D.L D.T R' 𝒯 (Q n) ε₀ (fun z => mkT E' K (t z : OE E'))
          (fun z => mkT E' K (1 + η z.1 * ((t z)⁻¹ : (OE E')ˣ))) ρ ∧
        ∀ a P φ, ((Y n).inj a).1.1 ∈ Cw n → TameTaylorWilesSystems.Ov ((Y n).inj a).1.1 P → IsFrob D.L P φ →
          Cmn (((GaloisPointCoefficients.signedTriangularPow (Ideal.absNorm ((Y n).inj a).1.1.asIdeal) ((Y n).inj a).2.val : ℤ) : Trc E' (max (Kf ε₀ K) K)) *
            x n hn (X (Sum.inl a))) ((ρ φ⁻¹).charpoly.coeff (m - (((Y n).inj a).2.val + 1)))) →
        TorsionPointOfLevel D (bothBlocksCondition 𝒯) (Q n) ε₀ hE (fun s => mkT E' K (t s))
          (fun s => mkT E' K (1 + η s.1 * ((t s)⁻¹ : (OE E')ˣ))) r ∧
        ∀ hn : n ∈ S', ∀ g ∈ Gal D.L, ∀ a P, ((Y n).inj a).1.1 ∈ Cw n → TameTaylorWilesSystems.Ov ((Y n).inj a).1.1 P →
          IsFrob D.L P g⁻¹ →
          Cmn (((GaloisPointCoefficients.signedTriangularPow (Ideal.absNorm ((Y n).inj a).1.1.asIdeal) ((Y n).inj a).2.val : ℤ) : Trc E' (max (Kf ε₀ K) K)) *
            x n hn (X (Sum.inl a))) ((r g).toBlocks₁₁.charpoly.coeff (m - (((Y n).inj a).2.val + 1))) := by
      intro n
      by_cases h : ∃ hn : n ∈ S', ∃ ρ : G → Matrix (Fin m) (Fin m) (Trc E' K),
          TorsionRepOfLevel D.L D.T R' 𝒯 (Q n) ε₀ (fun z => mkT E' K (t z : OE E'))
            (fun z => mkT E' K (1 + η z.1 * ((t z)⁻¹ : (OE E')ˣ))) ρ ∧
          ∀ a P φ, ((Y n).inj a).1.1 ∈ Cw n → TameTaylorWilesSystems.Ov ((Y n).inj a).1.1 P → IsFrob D.L P φ →
            Cmn (((GaloisPointCoefficients.signedTriangularPow (Ideal.absNorm ((Y n).inj a).1.1.asIdeal) ((Y n).inj a).2.val : ℤ) : Trc E' (max (Kf ε₀ K) K)) *
              x n hn (X (Sum.inl a))) ((ρ φ⁻¹).charpoly.coeff (m - (((Y n).inj a).2.val + 1)))
      · obtain ⟨hn, ρ, hρ, hc⟩ := h
        obtain ⟨r, hr1, hr2⟩ := NormFunctor.C.grIndM l E m q n D R' 𝒯 (Q n) ε₀ E' hE K _ _ ρ hOk hnp hF (hlev n).1 hTrT hblk hρ
        refine ⟨r, fun _ => ⟨hr1, fun hn' g hg a P hcw hov hfr => ?_⟩⟩
        rw [hr2 g hg]
        have := hc a P g⁻¹ hcw hov hfr
        rwa [inv_inv] at this
      · exact ⟨0, fun h' => absurd h' h⟩
    choose r hr using hr
    refine ⟨r, hev.mono fun n hn => (hr n hn).1, fun γ hγ => ?_⟩
    choose w P a hw hov hfr hinj hix0 hixc hm1 hgt using fun n => hDn n (γ n) (hγ n)
    have hm : 0 < m := hOk.pos
    have hcoef : ∀ k : Fin m, ∀ᶠ n in (U : Filter ℕ), (r n (γ n)).toBlocks₁₁.charpoly.coeff (m - (k.val + 1)) =
        ((GaloisPointCoefficients.signedTriangularPow (Ideal.absNorm (w n).asIdeal) k.val : ℤ) : Trc E' K) *
          mkT E' K (z' fun n => X (Sum.inl (a n k))) := by
      intro k
      filter_upwards [hxa (fun n => a n k), hev] with n hn1 hn2
      have hgL : γ n ∈ Gal D.L := by simpa using inv_mem (hfr n).1
      have hc := (hr n hn2).2 hn2.1 (γ n) hgL (a n k) (P n) (by rw [(hinj n k).1]; exact hw n)
        (by rw [(hinj n k).1]; exact hov n) (hfr n)
      rw [(hinj n k).1, (hinj n k).2] at hc
      exact GaloisPointCoefficients.coef_step (le_max_right _ _) _ _ _ _ (hn1 hn2.1) hc
    have hthg : ∀ k : Fin m, ∀ᶠ n in (U : Filter ℕ), (r n (γ n)).toBlocks₁₁.charpoly.coeff (m - (k.val + 1)) =
        mkT E' K (thg γ (m - (k.val + 1))) := by
      intro k
      obtain ⟨r0, hr0, hmk⟩ := GaloisPointCoefficients.seq_mul U z' hnull (fun n => GaloisPointCoefficients.signedTriangularPow (Ideal.absNorm (w n).asIdeal) k.val)
        (fun n => X (Sum.inl (a n k))) K
      have hfun : (fun n => ixc n (γ n) (m - (k.val + 1))) =
          fun n => ((GaloisPointCoefficients.signedTriangularPow (Ideal.absNorm (w n).asIdeal) k.val : ℤ) : (Y n).PP) * X (Sum.inl (a n k)) :=
        funext fun n => by rw [hixc n k, GaloisPointCoefficients.signedTriangularPow_cast]
      filter_upwards [hcoef k, hr0] with n hn1 hn2
      rw [hn1, hn2, hthgdef]
      simp only
      rw [hfun, hmk]
    filter_upwards [hcoef ⟨0, hm⟩, eventually_all.2 hthg] with n hn1 hn2
    refine ⟨?_, fun i => ?_⟩
    · have e0 : ((⟨0, hm⟩ : Fin m).val) = 0 := rfl
      rw [GaloisPointCoefficients.signedTriangularPow_zero, Int.cast_neg, Int.cast_one] at hn1
      rw [GaloisPointCoefficients.trace_step hm _ _ hn1]
      show _ = mkT E' K (z' fun n => ix n (γ n))
      rw [show (fun n => ix n (γ n)) = fun n => X (Sum.inl (a n ⟨0, hm⟩)) from funext fun n => hix0 n _ e0]
    · rcases lt_trichotomy i m with hi | hi | hi
      · have := hn2 ⟨m - 1 - i, by omega⟩
        have e : m - ((⟨m - 1 - i, by omega⟩ : Fin m).val + 1) = i := by simp only; omega
        rwa [e] at this
      · have hf1 : (fun n => ixc n (γ n) m) = 1 := funext fun n => hm1 n
        rw [hi, GaloisPointCoefficients.coeff_dim]
        show (1 : Trc E' K) = mkT E' K (z' fun n => ixc n (γ n) m)
        rw [hf1, map_one, map_one]
      · have hf0 : (fun n => ixc n (γ n) i) = 0 := funext fun n => hgt n i hi
        rw [GaloisPointCoefficients.coeff_gt hi]
        show (0 : Trc E' K) = mkT E' K (z' fun n => ixc n (γ n) i)
        rw [hf0, map_zero, map_zero]
  have key := CharpolyCoefficientReduction.galOfC NormFunctor.C.tame_commutation_holds NormFunctor.C.twLinM E m q D (bothBlocksCondition 𝒯) C₀ U Q Dn ε₀ E' hE t η xg thg hOk hfd hU
    (fun n => (hlev n).1) hε₀1 hClos' hV hinj hK
  obtain ⟨y, hy⟩ := key
  have e1 : (fun i (_ : Fin 1) => ((η i : OE E') : Ql l)) = fun i _ => z (constantLevelPolyPiHom Y (etaVariable E i)) := by
    funext i _; exact hz' _
  have e2 : (fun γ => ((xg γ : OE E') : Ql l)) = fun γ => z fun n => ix n (γ n) := by
    funext γ; exact hz' _
  have e3 : (fun γ i => ((thg γ i : OE E') : Ql l)) = fun γ i => z fun n => ixc n (γ n) i := by
    funext γ i; exact hz' _
  rw [e1, e2, e3] at hy
  exact ⟨y, hy⟩

end NormFunctor.GcD
end
end
section

noncomputable section
namespace NormFunctor.C

theorem nearbyPointsGalois_holds : NormFunctor.C.GalStepD := NormFunctor.GcD.galStepD_holds

theorem degreeShiftingWeakening_holds : NormFunctor.C.DegreeShiftingWeakening := by
  intro h m A
  obtain ⟨lo, hi, hle, H⟩ := h m A
  refine ⟨lo, hi, hle, ?_⟩
  intro L _ _ l _ ι wt J S E₀ R' π' hm hmu hA hF hG hJ hwt hcsd hatt hspan hprin hfix hfrob M u hh δ₀ h1 h2 h3
    h4 h5 h6
  obtain ⟨E₂, h', Kn, c₀, a1, a2, a3, a4, H2⟩ :=
    H L l ι wt J S E₀ R' π' hm hmu hA hF hG hJ hwt hcsd hatt hspan hprin hfix hfrob M u hh δ₀ h1 h2 h3 h4 h5 h6
  refine ⟨E₂, h', Kn, c₀, a1, a2, a3, a4, ?_⟩
  intro c hc E hE fdE hR V _ _ ρC d W θ' T q ιq hwt' hlat hTV hout
  obtain ⟨s, N₁, cg, ε', Kf, hε', H3⟩ := H2 c hc E hE fdE hR V ρC d W θ' T q ιq hwt' hlat hTV hout
  refine ⟨s, N₁, cg, ε', Kf, hε', fun n b Q Y hbn hQ hφ hTw => ?_⟩
  obtain ⟨g, 𝔍, hd⟩ := H3 n b Q Y hbn hQ hφ hTw
  exact ⟨g, 𝔍, NormFunctor.DegreeShiftingLevelRestriction.degreeShiftingLevel_of_charpoly (by omega) W θ' T _ R' N₁ cg ε' Kf _ _ b Q Y g 𝔍 Set.subset_union_left hd⟩

end NormFunctor.C

end
end
