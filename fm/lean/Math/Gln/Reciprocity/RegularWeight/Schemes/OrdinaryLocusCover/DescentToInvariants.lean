import Gln.Reciprocity.RegularWeight.Schemes.OrdinaryLocusCover.Defs
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.IntegralReduced.ReducedOfSmooth
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Smooth.StalkNormal
section
open TensorProduct
noncomputable section
namespace UnitaryCusps
open UniformisedCompactification (IsRingBaseChange invariantSubring₂)

theorem rDesc : LiftDescendsToInvariants := by
  intro Δ A D T C F _ _ _ _ _ _ _ H aC aF π G p₁ p₂ ι c f₁ f₂ hι hr hH hp₁ hfl hsD hgD hsF hf₁ hf₂ hL
  let _ : Algebra A D := π.toAlgebra
  let _ : Algebra A T := p₁.toAlgebra
  have _ : Module.Flat A T := RingHom.flat_algebraMap_iff.mp hp₁
  let e : T →+* T ⊗[A] D := Algebra.TensorProduct.includeLeftRingHom
  let d₁ : D →+* T ⊗[A] D := (Algebra.TensorProduct.includeRight : D →ₐ[A] T ⊗[A] D).toRingHom
  have hE : IsRingBaseChange p₁ π e d₁ := CommRingCat.isPushout_tensorProduct A T D
  obtain ⟨θ, θe, θd⟩ := SeparationGluingBaseChange.baseChangeRing_exists_desc hE (c.comp ι) f₁ hf₁.symm
  have eg : ∀ g, e (p₁ g) = algebraMap A (T ⊗[A] D) g := fun g => rfl
  have θeg : ∀ t, θ (e t) = c (ι t) := RingHom.congr_fun θe
  have hinj : ∀ x, θ x = 0 → x = 0 := by
    intro x hx
    apply SeparationGluingBaseChange.isSeparatedForCover_tensorProduct (T := T) G hsD
    intro g hg
    obtain ⟨N, hN⟩ := (SeparationGluingBaseChange.locInv H aC aF π p₁ ι c f₁ g hι hr (fun δ hδ => ⟨(hH δ hδ).1, (hH δ hδ).2.1⟩)
      (hfl g hg) hf₁ (hL g hg).1 e d₁ hE θ θe θd).1 x hx
    exact ⟨N, hN⟩
  have hinj' : Function.Injective θ := (injective_iff_map_eq_zero θ).2 hinj
  have hθinv : ∀ δ ∈ H, ∀ x, aF δ (θ x) = θ x := by
    intro δ hδ
    have : (aF δ).comp θ = θ := by
      apply SeparationGluingBaseChange.baseChangeRing_hom_ext hE
      · ext t
        show aF δ (θ (e t)) = θ (e t)
        rw [θeg, ← RingHom.comp_apply (aF δ) c, (hH δ hδ).1, RingHom.comp_apply,
          SeparationGluingBaseChange.memInv.1 (hr ▸ ⟨t, rfl⟩) δ hδ]
      · ext z
        show aF δ (θ (d₁ z)) = θ (d₁ z)
        rw [show θ (d₁ z) = f₁ z from RingHom.congr_fun θd z]
        exact RingHom.congr_fun (hH δ hδ).2.1 z
    exact RingHom.congr_fun this
  have hsurj : ∀ y, (∀ δ ∈ H, aF δ y = y) → ∃ x, θ x = y := by
    intro y hy
    classical
    have loc1 := fun g (hg : g ∈ G) => (SeparationGluingBaseChange.locInv H aC aF π p₁ ι c f₁ g hι hr
      (fun δ hδ => ⟨(hH δ hδ).1, (hH δ hδ).2.1⟩) (hfl g hg) hf₁ (hL g hg).1 e d₁ hE θ θe θd).2 y hy
    choose! N x hx using loc1
    obtain ⟨N₀, hN₀⟩ : ∃ N₀, N₀ = ∑ g ∈ G, N g := ⟨_, rfl⟩
    have hle : ∀ g ∈ G, N g ≤ N₀ := fun g hg => hN₀ ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) hg
    obtain ⟨x', hx'd⟩ : ∃ x' : A → T ⊗[A] D, x' = fun g => e (p₁ g) ^ (N₀ - N g) * x g := ⟨_, rfl⟩
    have hx' : ∀ g ∈ G, θ (x' g) = c (ι (p₁ g)) ^ N₀ * y := by
      intro g hg
      simp only [hx'd, map_mul, map_pow, θeg, hx g hg]
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (hle g hg)]
    obtain ⟨x₀, hx₀⟩ := SeparationGluingBaseChange.hasFractionGluing_tensorProduct (T := T) G hgD N₀ x' (by
      intro g hg g' hg'
      refine ⟨0, ?_⟩
      rw [pow_zero, one_mul]
      apply hinj
      rw [map_sub, map_mul, map_mul, map_pow, map_pow, ← eg, ← eg, θeg, θeg, hx' g hg, hx' g' hg']
      ring)
    refine ⟨x₀, ?_⟩
    have h0 : θ x₀ - y = 0 := hsF (θ x₀ - y) (by
      intro g hg
      obtain ⟨M, hM⟩ := hx₀ g hg
      refine ⟨M + N₀, ?_⟩
      have h1 := congrArg θ hM
      rw [map_mul, map_pow, map_sub, map_mul, map_pow, ← eg, θeg, hx' g hg, map_zero] at h1
      show c (ι (p₁ g)) ^ (M + N₀) * (θ x₀ - y) = 0
      rw [pow_add, mul_assoc, mul_sub]
      exact h1)
    exact sub_eq_zero.1 h0
  have hmem : ∀ z, f₂ z ∈ θ.range := fun z => by
    obtain ⟨x, hx⟩ := hsurj (f₂ z) (fun δ hδ => RingHom.congr_fun (hH δ hδ).2.2 z)
    exact ⟨x, hx⟩
  let eqv : T ⊗[A] D ≃+* θ.range := RingEquiv.ofBijective θ.rangeRestrict
    ⟨fun a b h => hinj' (congrArg Subtype.val h), θ.rangeRestrict_surjective⟩
  let d₂ : D →+* T ⊗[A] D := eqv.symm.toRingHom.comp (f₂.codRestrict θ.range hmem)
  have θd₂ : ∀ z, θ (d₂ z) = f₂ z := by
    intro z
    exact congrArg Subtype.val (eqv.apply_symm_apply (f₂.codRestrict θ.range hmem z))
  have hd₂π : d₂.comp π = e.comp p₂ := RingHom.ext fun a => hinj' (by
    rw [RingHom.comp_apply, θd₂, RingHom.comp_apply, θeg]
    exact RingHom.congr_fun hf₂ a)
  refine ⟨T ⊗[A] D, inferInstance, e, d₁, d₂, hE, hd₂π, fun g hg => ⟨hd₂π, ?_⟩⟩
  intro E₂ _ e₂ d₂' hB θ' θ'e θ'd
  have L := SeparationGluingBaseChange.locInv H aC aF π p₂ ι c f₂ g hι hr (fun δ hδ => ⟨(hH δ hδ).1, (hH δ hδ).2.2⟩) (hfl g hg) hf₂
    (hL g hg).2 e₂ d₂' hB (θ.comp θ') (by rw [RingHom.comp_assoc, θ'e, θe]) (by
      ext z
      show θ (θ' (d₂' z)) = f₂ z
      rw [show θ' (d₂' z) = d₂ z from RingHom.congr_fun θ'd z, θd₂])
  constructor
  · intro y
    obtain ⟨N, x, hx⟩ := L.2 (θ y) (fun δ hδ => hθinv δ hδ y)
    refine ⟨N, x, hinj' ?_⟩
    rw [map_mul, map_pow, θeg]
    exact hx
  · intro x hx
    exact L.1 x (by simp [hx])
end UnitaryCusps
end
end
section
open CategoryTheory Limits AlgebraicGeometry
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ IsQuasiCompactSeparated)
open TopologicalSpace
noncomputable section
namespace UnitaryCusps
namespace IntegralClosureFiniteCriterion

theorem aff_sep {X : Scheme} [IsReduced X] {V : X.Opens} (hV : IsAffineOpen V) (y : Γ(X, V))
    (hy : ∀ p : PrimeSpectrum Γ(X, V), p.asIdeal ∈ minimalPrimes Γ(X, V) → hV.fromSpec p ∉ X.basicOpen y) :
    y = 0 := by
  have hmem : y ∈ sInf (minimalPrimes Γ(X, V)) := by
    refine Submodule.mem_sInf.2 fun (p : Ideal Γ(X, V)) hp => ?_
    have hpr : p.IsPrime := Ideal.IsMinimalPrime.isPrime hp
    have := hy ⟨p, hpr⟩ hp
    have h2 : (⟨p, hpr⟩ : PrimeSpectrum Γ(X, V)) ∉ PrimeSpectrum.basicOpen y := by
      rw [← hV.fromSpec_preimage_basicOpen]; exact this
    rw [PrimeSpectrum.mem_basicOpen, not_not] at h2
    exact h2
  have h3 : y ∈ (⊥ : Ideal Γ(X, V)).radical := by
    rw [← Ideal.sInf_minimalPrimes]; exact hmem
  exact IsNilpotent.eq_zero h3

theorem aff_gen {X : Scheme} {V : X.Opens} (hV : IsAffineOpen V) (p : PrimeSpectrum Γ(X, V))
    (hp : p.asIdeal ∈ minimalPrimes Γ(X, V)) (z : X) (hz : z ⤳ hV.fromSpec p) : z = hV.fromSpec p := by
  have hpV : hV.fromSpec p ∈ (V : Set X) := hV.range_fromSpec ▸ ⟨p, rfl⟩
  have hzV : z ∈ (V : Set X) := hz.mem_open V.isOpen hpV
  rw [← hV.range_fromSpec] at hzV
  obtain ⟨q, rfl⟩ := hzV
  have hqp : q ⤳ p := hV.fromSpec.isOpenEmbedding.isInducing.specializes_iff.1 hz
  have hle : q.asIdeal ≤ p.asIdeal := (PrimeSpectrum.le_iff_specializes q p).2 hqp
  have hm : Minimal (fun r : Ideal Γ(X, V) => r.IsPrime ∧ ⊥ ≤ r) p.asIdeal := hp
  have : q.asIdeal = p.asIdeal := hm.eq_of_le ⟨q.isPrime, bot_le⟩ hle
  rw [PrimeSpectrum.ext this]

section geo
variable {κ : Type} [Field κ] {Z Y : SmallScheme₂} [IsQuasiCompactSeparated Z] (h : Z ⟶ Sp κ) [Smooth h] {π : Y ⟶ Z} {U₀ U : Z.Opens}
  {G : Finset Γ(Z, U)}

abbrev evU (π : Y ⟶ Z) (U : Z.Opens) (η : Y) (hη : η ∈ π ⁻¹ᵁ U) :
    Γ(Y, π ⁻¹ᵁ U) →+* Y.residueField η :=
  (Y.evaluation (π ⁻¹ᵁ U) η hη).hom

include h in
theorem cpt (hc : CovOf π U₀) (hq : UniformisedCompactification.IsAffineBasicOpenCover U G) (hN : IsNoetherianRing Γ(Z, U)) :
    IsCompact (π ⁻¹ᵁ U : Set Y) := by
  haveI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian h
  have hUs : (U : Set Z) = ⋃ g ∈ G, (Z.basicOpen g : Set Z) := by
    conv_lhs => rw [← hq.2]
    simp
  have hK : IsCompact ((U : Set Z) ∩ U₀) := by
    rw [hUs, Set.iUnion₂_inter]
    refine G.isCompact_biUnion fun g hg => ?_
    haveI := IsLocallyNoetherian.component_noetherian ⟨Z.basicOpen g, hq.1 g hg⟩
    haveI := noetherianSpace_of_isAffineOpen (Z.basicOpen g) (hq.1 g hg)
    have := (NoetherianSpace.isCompact (Subtype.val ⁻¹' (U₀ : Set Z) : Set (Z.basicOpen g))).image
      continuous_subtype_val
    have e2 : (Z.basicOpen g : Set Z) ∩ U₀ =
        Subtype.val '' (Subtype.val ⁻¹' (U₀ : Set Z) : Set (Z.basicOpen g)) := by
      refine Set.ext fun x => ⟨fun hx => ⟨⟨x, hx.1⟩, hx.2, rfl⟩, fun hx => ?_⟩
      obtain ⟨y, hy, e⟩ := hx
      subst e
      exact ⟨y.2, hy⟩
    rw [e2]; exact this
  have hK' : IsCompact (U₀.ι ⁻¹' (U : Set Z)) := by
    have e : U₀.ι ⁻¹' (U : Set Z) = U₀.ι ⁻¹' ((U : Set Z) ∩ U₀) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_inter_iff, iff_self_and]
      intro _
      exact (Scheme.Opens.range_ι U₀).le ⟨x, rfl⟩
    rw [e, U₀.ι.isOpenEmbedding.isInducing.isCompact_preimage_iff (by
      rw [Scheme.Opens.range_ι]; exact Set.inter_subset_right)]
    exact hK
  haveI := hc.fin
  have h3 := ((π ∣_ U₀).isCompact_preimage (U := U₀.ι ⁻¹ᵁ U) hK').image (π ⁻¹ᵁ U₀).ι.base.hom.continuous
  have e : π ⁻¹ᵁ U = (π ⁻¹ᵁ U₀).ι ''ᵁ ((π ∣_ U₀) ⁻¹ᵁ (U₀.ι ⁻¹ᵁ U)) := by
    rw [image_morphismRestrict_preimage, Scheme.Hom.image_preimage_eq_opensRange_inf,
      Scheme.Opens.opensRange_ι, Scheme.Hom.preimage_inf, hc.rng, top_inf_eq]
  rw [e, Scheme.Hom.coe_image]; exact h3

include h in
theorem gens (hc : CovOf π U₀) (hq : UniformisedCompactification.IsAffineBasicOpenCover U G) (hN : IsNoetherianRing Γ(Z, U)) :
    ∃ (n : ℕ) (η : Fin n → Y) (hη : ∀ j, η j ∈ π ⁻¹ᵁ U), (∀ j, ∀ x : Y, x ⤳ η j → x = η j) ∧
      ∀ y : Γ(Y, π ⁻¹ᵁ U), (∀ j, evU π U (η j) (hη j) y = 0) → y = 0 := by
  classical
  haveI := hc.et
  haveI : IsReduced Y := isReduced_of_smooth_of_field (π ≫ h)
  haveI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (π ≫ h)
  let ι := {V : Y.Opens // IsAffineOpen V ∧ V ≤ π ⁻¹ᵁ U}
  obtain ⟨t, ht⟩ := (cpt h hc hq hN).elim_finite_subcover (fun i : ι => (i.1 : Set Y)) (fun i => i.1.isOpen)
    (by
      intro x hx
      obtain ⟨V, hV, hxV, hVW⟩ := exists_isAffineOpen_mem_and_subset (U := π ⁻¹ᵁ U) hx
      exact Set.mem_iUnion.2 ⟨⟨V, hV, hVW⟩, hxV⟩)
  let S : Set Y := ⋃ i ∈ t, (fun p : PrimeSpectrum Γ(Y, i.1) => i.2.1.fromSpec p) ''
    {p | p.asIdeal ∈ minimalPrimes Γ(Y, i.1)}
  have hSf : S.Finite := Set.Finite.biUnion t.finite_toSet fun i _ => Set.Finite.image _ (by
    haveI := IsLocallyNoetherian.component_noetherian ⟨i.1, i.2.1⟩
    exact (minimalPrimes.finite_of_isNoetherianRing _).preimage (fun a _ b _ e => PrimeSpectrum.ext e))
  have hS : ∀ x ∈ S, ∃ i ∈ t, ∃ p : PrimeSpectrum Γ(Y, i.1), p.asIdeal ∈ minimalPrimes Γ(Y, i.1) ∧
      i.2.1.fromSpec p = x := by
    intro x hx
    simp only [S, Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq] at hx
    obtain ⟨i, hi, p, hp, rfl⟩ := hx
    exact ⟨i, hi, p, hp, rfl⟩
  have hSW : ∀ x ∈ S, x ∈ π ⁻¹ᵁ U := by
    intro x hx
    obtain ⟨i, -, p, -, rfl⟩ := hS x hx
    exact i.2.2 (show i.2.1.fromSpec p ∈ (i.1 : Set Y) from i.2.1.range_fromSpec ▸ ⟨p, rfl⟩)
  have hSg : ∀ x ∈ S, ∀ z : Y, z ⤳ x → z = x := by
    intro x hx z hz
    obtain ⟨i, -, p, hp, rfl⟩ := hS x hx
    exact aff_gen i.2.1 p hp z hz
  have hsep : ∀ y : Γ(Y, π ⁻¹ᵁ U), (∀ x ∈ S, x ∉ Y.basicOpen y) → y = 0 := by
    intro y hy
    refine (basicOpen_eq_bot_iff y).1 (eq_bot_iff.2 fun z hz => ?_)
    have hzW : z ∈ (π ⁻¹ᵁ U : Set Y) := Y.basicOpen_le y hz
    obtain ⟨i, hi, hzi⟩ := Set.mem_iUnion₂.1 (ht hzW)
    have hres : Y.presheaf.map (homOfLE i.2.2).op y = 0 := aff_sep i.2.1 _ fun p hp hmem => by
      rw [Scheme.basicOpen_res] at hmem
      exact hy _ (Set.mem_iUnion₂.2 ⟨i, hi, ⟨p, hp, rfl⟩⟩) hmem.2
    have hz' : z ∈ Y.basicOpen (Y.presheaf.map (homOfLE i.2.2).op y) := by
      rw [Scheme.basicOpen_res]; exact ⟨hzi, hz⟩
    rw [hres, Scheme.basicOpen_zero] at hz'
    exact hz'
  let l := hSf.toFinset.toList
  have hl : ∀ x, x ∈ l ↔ x ∈ S := fun x => by simp [l]
  refine ⟨l.length, fun j => l.get j, fun j => hSW _ ((hl _).1 (l.get_mem j)), fun j z hz =>
    hSg _ ((hl _).1 (l.get_mem j)) z hz, fun y hy => hsep y fun x hx hxb => ?_⟩
  obtain ⟨j, rfl⟩ := List.mem_iff_get.1 ((hl x).2 hx)
  exact (Scheme.evaluation_eq_zero_iff_notMem_basicOpen _ _ _ y).1 (hy j) hxb

end geo
end IntegralClosureFiniteCriterion
end UnitaryCusps
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ IsQuasiCompactSeparated)
noncomputable section
namespace UnitaryCusps
namespace GenericPointResidueFinite

section aff
variable {Z : SmallScheme₂} {W : Z.Opens} (hW : IsAffineOpen W)
include hW

theorem memD (y : PrimeSpectrum Γ(Z, W)) (a : Γ(Z, W)) :
    hW.fromSpec y ∈ Z.basicOpen a ↔ a ∉ y.asIdeal := by
  change y ∈ hW.fromSpec ⁻¹ᵁ Z.basicOpen a ↔ _
  rw [hW.fromSpec_preimage_basicOpen a]
  exact PrimeSpectrum.mem_basicOpen _ _

theorem mem_primeIdealOf_iff_not_mem_basicOpen (x : Z) (hx : x ∈ W) (a : Γ(Z, W)) :
    a ∈ (hW.primeIdealOf ⟨x, hx⟩).asIdeal ↔ x ∉ Z.basicOpen a := by
  have h := memD hW (hW.primeIdealOf ⟨x, hx⟩) a
  rw [hW.fromSpec_primeIdealOf] at h
  rw [h, not_not]

theorem specializes_of_basicOpen (x y : Z) (hy : y ∈ W)
    (H : ∀ a : Γ(Z, W), y ∈ Z.basicOpen a → x ∈ Z.basicOpen a) : x ⤳ y := by
  rw [specializes_iff_forall_open]
  intro s hs hys
  obtain ⟨f, hf1, hf2⟩ := hW.exists_basicOpen_le (V := ⟨s, hs⟩) ⟨y, hys⟩ hy
  exact hf1 (H f hf2)

end aff

section geo
variable {κ : Type} [Field κ] {Z : SmallScheme₂} (h : Z ⟶ Sp κ) [Smooth h]
include h

theorem isLocallyNoetherian_holds : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian h

theorem stDom (x : Z) : IsDomain (Z.presheaf.stalk x) ∧ IsIntegrallyClosed (Z.presheaf.stalk x) := by
  let e := (Scheme.ΓSpecIso (.of κ)).commRingCatIsoToRingEquiv
  have : IsDomain Γ(Sp κ, ⊤) := e.toMulEquiv.isDomain
  have : IsIntegrallyClosed Γ(Sp κ, ⊤) := IsIntegrallyClosed.of_equiv e.symm
  exact Smooth.isDomain_and_isIntegrallyClosed_stalk h x

theorem openV {U : Z.Opens} {G : Finset Γ(Z, U)} (hq : UniformisedCompactification.IsAffineBasicOpenCover U G) (ζ : Z) (hg : ∀ z : Z, z ⤳ ζ → z = ζ)
    (z : Z) (hz : z ∈ U) (hζz : ζ ⤳ z) : ∃ O : Z.Opens, z ∈ O ∧ O ≤ U ∧ ∀ w ∈ O, ζ ⤳ w := by
  classical
  have := isLocallyNoetherian_holds h
  have hzU : z ∈ ⨆ g ∈ G, Z.basicOpen g := by rw [hq.2]; exact hz
  simp only [TopologicalSpace.Opens.mem_iSup] at hzU
  obtain ⟨g, hgG, hzg⟩ := hzU
  have hW : IsAffineOpen (Z.basicOpen g) := hq.1 g hgG
  have hWU : Z.basicOpen g ≤ U := Z.basicOpen_le g
  have : IsNoetherianRing Γ(Z, Z.basicOpen g) := IsLocallyNoetherian.component_noetherian ⟨_, hW⟩
  have hζW : ζ ∈ Z.basicOpen g := hζz.mem_open (Z.basicOpen g).isOpen hzg
  have := (stDom h z).1
  let _ : Algebra Γ(Z, Z.basicOpen g) (Z.presheaf.stalk z) :=
    TopCat.Presheaf.algebra_section_stalk Z.presheaf ⟨z, hzg⟩
  have := hW.isLocalization_stalk ⟨z, hzg⟩
  set q := (hW.primeIdealOf ⟨z, hzg⟩).asIdeal with hqdef
  set p := (hW.primeIdealOf ⟨ζ, hζW⟩).asIdeal with hpdef
  set r := RingHom.ker (algebraMap Γ(Z, Z.basicOpen g) (Z.presheaf.stalk z)) with hrdef
  have hr : r.IsPrime := RingHom.ker_isPrime _
  have hrle : ∀ m : Ideal Γ(Z, Z.basicOpen g), m.IsPrime → m ≤ q → r ≤ m := by
    intro m hm hmq a ha
    obtain ⟨s, hs⟩ := (IsLocalization.map_eq_zero_iff q.primeCompl (Z.presheaf.stalk z) a).1 ha
    exact (hm.mem_or_mem (hs ▸ m.zero_mem)).resolve_left (fun h' => s.2 (hmq h'))
  have hpq : p ≤ q := fun a ha => by
    rw [mem_primeIdealOf_iff_not_mem_basicOpen hW] at ha ⊢
    exact fun h' => ha (hζz.mem_open (Z.basicOpen a).isOpen h')
  have hrp : r ≤ p := hrle p (hW.primeIdealOf _).2 hpq
  have hpr : p ≤ r := by
    have hy := memD hW ⟨r, hr⟩
    have hyW : hW.fromSpec ⟨r, hr⟩ ∈ Z.basicOpen g := by
      rw [← SetLike.mem_coe, ← hW.range_fromSpec]; exact ⟨_, rfl⟩
    have hsp : hW.fromSpec ⟨r, hr⟩ ⤳ ζ := specializes_of_basicOpen hW _ _ hζW fun a ha => by
      rw [hy]; intro har; exact (mem_primeIdealOf_iff_not_mem_basicOpen hW ζ hζW a).1 (hrp har) ha
    have he := hg _ hsp
    intro a ha
    rw [mem_primeIdealOf_iff_not_mem_basicOpen hW] at ha
    by_contra har
    have h2 := (hy a).2 har
    rw [he] at h2
    exact ha h2
  have hmin : ∀ m ∈ minimalPrimes Γ(Z, Z.basicOpen g), m ≠ r → ¬ m ≤ q := by
    intro m hm hne hmq
    have h1 := hrle m hm.1.1 hmq
    exact hne (le_antisymm (hm.2 ⟨hr, bot_le⟩ h1) h1)
  let S := (minimalPrimes.finite_of_isNoetherianRing Γ(Z, Z.basicOpen g)).toFinset.filter (· ≠ r)
  have hJ : ¬ S.inf id ≤ q := by
    rw [Ideal.IsPrime.inf_le' (hW.primeIdealOf _).2]
    rintro ⟨m, hm, hmq⟩
    rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hm
    exact hmin m hm.1 hm.2 hmq
  obtain ⟨t, htJ, htq⟩ := Set.not_subset.1 hJ
  refine ⟨Z.basicOpen t, ?_, (Z.basicOpen_le t).trans hWU, fun w hw => ?_⟩
  · by_contra hc
    exact htq ((mem_primeIdealOf_iff_not_mem_basicOpen hW z hzg t).2 hc)
  · have hwW : w ∈ Z.basicOpen g := Z.basicOpen_le t hw
    obtain ⟨m, hm, hmw⟩ := Ideal.exists_minimalPrimes_le (I := ⊥)
      (J := (hW.primeIdealOf ⟨w, hwW⟩).asIdeal) bot_le
    have hmr : m = r := by
      by_contra hne
      have : t ∈ m := Finset.inf_le (f := id)
        (Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 hm, hne⟩) htJ
      exact (mem_primeIdealOf_iff_not_mem_basicOpen hW w hwW t).1 (hmw this) hw
    exact specializes_of_basicOpen hW ζ w hwW fun a ha => by
      by_contra hc
      exact (mem_primeIdealOf_iff_not_mem_basicOpen hW w hwW a).1 (hmw (hmr ▸ hpr ((mem_primeIdealOf_iff_not_mem_basicOpen hW ζ hζW a).2 hc))) ha

end geo

section main
variable {κ : Type} [Field κ] {Z : SmallScheme₂} (h : Z ⟶ Sp κ) [Smooth h]
include h

theorem germ_zero {U : Z.Opens} (V : Z.Opens) (hVU : V ≤ U) (ζ : Z) (hζ : ζ ∈ U)
    (hV : ∀ w ∈ V, ζ ⤳ w) (c : Γ(Z, U)) (w : Z) (hw : w ∈ V) :
    Z.presheaf.germ U w (hVU hw) c = 0 ↔ (Z.evaluation U ζ hζ).hom c = 0 := by
  have evz : (Z.evaluation U ζ hζ).hom c = 0 ↔ ζ ∉ Z.basicOpen c :=
    Z.evaluation_eq_zero_iff_notMem_basicOpen ζ hζ c
  rw [evz]
  constructor
  · intro h0
    obtain ⟨O, hwO, iU, iV, he⟩ := Z.presheaf.germ_eq w (hVU hw) (hVU hw) c 0 (by rw [h0, map_zero])
    have hζO : ζ ∈ O := (hV w hw).mem_open O.isOpen hwO
    rw [Scheme.mem_basicOpen _ _ _ hζ]
    have h1 : Z.presheaf.germ U ζ hζ c = 0 := by
      rw [← Z.presheaf.germ_res_apply iU ζ hζO, he, map_zero, map_zero]
    have := (stDom h ζ).1
    rw [h1]; exact not_isUnit_zero
  · intro h0
    have : IsReduced Z := by
      have : ∀ x : Z, _root_.IsReduced (Z.presheaf.stalk x) := fun x => by
        have := (stDom h x).1; infer_instance
      exact isReduced_of_isReduced_stalk Z
    have hb : Z.basicOpen (Z.presheaf.map (homOfLE hVU).op c) = ⊥ := by
      rw [eq_bot_iff]; intro v hv
      have hvV : v ∈ V := Z.basicOpen_le _ hv
      have hζ' := (hV v hvV).mem_open (Z.basicOpen _).isOpen hv
      rw [Scheme.basicOpen_res] at hζ'
      exact absurd hζ'.2 h0
    rw [AlgebraicGeometry.basicOpen_eq_bot_iff] at hb
    rw [← Z.presheaf.germ_res_apply (homOfLE hVU) w hw, hb, map_zero]

end main

section loc
variable {Z : SmallScheme₂}

theorem locSec {U : Z.Opens} (V : Z.Opens) (hVU : V ≤ U) (a b : Γ(Z, U)) (w : Z) (hw : w ∈ V)
    (y : Z.presheaf.stalk w) (hy : y * Z.presheaf.germ U w (hVU hw) b = Z.presheaf.germ U w (hVU hw) a) :
    ∃ (W : Z.Opens) (hWV : W ≤ V) (_ : w ∈ W) (s : Γ(Z, W)), ∀ v (hv : v ∈ W),
      Z.presheaf.germ W v hv s * Z.presheaf.germ U v (hVU (hWV hv)) b =
        Z.presheaf.germ U v (hVU (hWV hv)) a := by
  obtain ⟨W₁, hw₁, s₁, hs₁⟩ := Z.presheaf.exists_germ_eq y
  have hw₂ : w ∈ W₁ ⊓ V := ⟨hw₁, hw⟩
  let i₁ : W₁ ⊓ V ⟶ W₁ := homOfLE inf_le_left
  let iU : W₁ ⊓ V ⟶ U := homOfLE (inf_le_right.trans hVU)
  have hg : Z.presheaf.germ (W₁ ⊓ V) w hw₂ (Z.presheaf.map i₁.op s₁ * Z.presheaf.map iU.op b) =
      Z.presheaf.germ (W₁ ⊓ V) w hw₂ (Z.presheaf.map iU.op a) := by
    rw [map_mul, Z.presheaf.germ_res_apply, Z.presheaf.germ_res_apply, Z.presheaf.germ_res_apply, hs₁, hy]
  obtain ⟨W₃, hw₃, j₁, j₂, he⟩ := Z.presheaf.germ_eq w hw₂ hw₂ _ _ hg
  refine ⟨W₃, j₁.le.trans inf_le_right, hw₃, Z.presheaf.map (j₁ ≫ i₁).op s₁, fun v hv => ?_⟩
  have := congrArg (Z.presheaf.germ W₃ v hv) he
  simp only [map_mul, TopCat.Presheaf.germ_res_apply] at this ⊢
  exact this

end loc

section main2
variable {κ : Type} [Field κ] {Z : SmallScheme₂} (h : Z ⟶ Sp κ) [Smooth h]
include h

theorem stalkInt {U : Z.Opens} (V : Z.Opens) (hVU : V ≤ U) (ζ : Z) (hζ : ζ ∈ U)
    (hV : ∀ w ∈ V, ζ ⤳ w) (a b : Γ(Z, U))
    (hbb : Ideal.Quotient.mk (RingHom.ker (Z.evaluation U ζ hζ).hom) b ∈ nonZeroDivisors _)
    (hx : IsIntegral (Γ(Z, U) ⧸ RingHom.ker (Z.evaluation U ζ hζ).hom)
      (IsLocalization.mk' (FractionRing (Γ(Z, U) ⧸ RingHom.ker (Z.evaluation U ζ hζ).hom))
        (Ideal.Quotient.mk _ a) (⟨_, hbb⟩ : nonZeroDivisors _)))
    (w : Z) (hw : w ∈ V) :
    ∃ y : Z.presheaf.stalk w, y * Z.presheaf.germ U w (hVU hw) b = Z.presheaf.germ U w (hVU hw) a := by
  set P := RingHom.ker (Z.evaluation U ζ hζ).hom with hP
  have hPp : P.IsPrime := RingHom.ker_isPrime _
  obtain ⟨hd, hic⟩ := stDom h w
  have gz := fun c => germ_zero h V hVU ζ hζ hV c w hw
  let φ : Γ(Z, U) ⧸ P →+* Z.presheaf.stalk w :=
    Ideal.Quotient.lift P (Z.presheaf.germ U w (hVU hw)).hom (fun c hc => (gz c).2 (RingHom.mem_ker.1 hc))
  have hφ : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective u
    exact Ideal.Quotient.eq_zero_iff_mem.2 (RingHom.mem_ker.2 ((gz c).1 hu))
  let F := FractionRing (Z.presheaf.stalk w)
  have hinj : Function.Injective ((algebraMap (Z.presheaf.stalk w) F).comp φ) :=
    (IsFractionRing.injective _ F).comp hφ
  have hunit : ∀ u : nonZeroDivisors (Γ(Z, U) ⧸ P),
      IsUnit (((algebraMap (Z.presheaf.stalk w) F).comp φ) u) := fun u =>
    isUnit_iff_ne_zero.2 ((map_ne_zero_iff _ hinj).2 (nonZeroDivisors.ne_zero u.2))
  let ψ : FractionRing (Γ(Z, U) ⧸ P) →+* F := IsLocalization.lift hunit
  have hψ : (algebraMap (Z.presheaf.stalk w) F).comp φ =
      ψ.comp (algebraMap (Γ(Z, U) ⧸ P) (FractionRing (Γ(Z, U) ⧸ P))) :=
    (IsLocalization.lift_comp hunit).symm
  obtain ⟨y, hy⟩ := (isIntegrallyClosed_iff F).1 hic (hx.map_of_comp_eq φ ψ hψ)
  refine ⟨y, IsFractionRing.injective _ F ?_⟩
  have e1 : ∀ c, ψ (algebraMap _ _ (Ideal.Quotient.mk P c)) =
      algebraMap _ F (Z.presheaf.germ U w (hVU hw) c) := fun c => (RingHom.congr_fun hψ _).symm
  have hs := congrArg ψ (IsLocalization.mk'_spec (FractionRing (Γ(Z, U) ⧸ P)) (Ideal.Quotient.mk P a)
    (⟨_, hbb⟩ : nonZeroDivisors _))
  rw [map_mul, e1, e1] at hs
  rw [map_mul, hy]
  exact hs

end main2

section fin
variable {κ : Type} [Field κ] {Z : SmallScheme₂} (h : Z ⟶ Sp κ) [Smooth h]
include h

theorem isIntegrallyClosed_quotient_ker_evaluation₂ {U : Z.Opens} {G : Finset Γ(Z, U)} (hq : UniformisedCompactification.IsAffineBasicOpenCover U G) (_hN : IsNoetherianRing Γ(Z, U)) (ζ : Z)
    (hζ : ζ ∈ U) (hg : ∀ z : Z, z ⤳ ζ → z = ζ) :
    IsIntegrallyClosed (Γ(Z, U) ⧸ RingHom.ker (Z.evaluation U ζ hζ).hom) := by
  classical
  set P := RingHom.ker (Z.evaluation U ζ hζ).hom with hP
  have hPp : P.IsPrime := RingHom.ker_isPrime _
  let V : Z.Opens := ⟨{w | w ∈ U ∧ ζ ⤳ w}, isOpen_iff_forall_mem_open.2 fun w hw => by
      obtain ⟨O, hwO, hOU, hO⟩ := openV h hq ζ hg w hw.1 hw.2
      exact ⟨O, fun v hv => ⟨hOU hv, hO v hv⟩, O.isOpen, hwO⟩⟩
  have hVU : V ≤ U := fun w hw => hw.1
  have hVs : ∀ w ∈ V, ζ ⤳ w := fun w hw => hw.2
  let V' : Z.Opens := U ⊓ ⟨(closure {ζ})ᶜ, isClosed_closure.isOpen_compl⟩
  have hV'U : V' ≤ U := inf_le_left
  have hV's : ∀ w ∈ V', ¬ ζ ⤳ w := fun w hw hs =>
    (TopologicalSpace.Opens.mem_inf.1 hw).2 (specializes_iff_mem_closure.1 hs)
  rw [isIntegrallyClosed_iff (FractionRing (Γ(Z, U) ⧸ P))]
  intro x hx
  obtain ⟨⟨ab, ⟨bb, hbb⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (Γ(Z, U) ⧸ P)) x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective ab
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective bb
  have hbP : (Z.evaluation U ζ hζ).hom b ≠ 0 := fun h0 =>
    nonZeroDivisors.ne_zero hbb (Ideal.Quotient.eq_zero_iff_mem.2 (RingHom.mem_ker.2 h0))
  have loc : ∀ w (hw : w ∈ V), ∃ (W : Z.Opens) (hWV : W ≤ V) (_ : w ∈ W) (s : Γ(Z, W)), ∀ v (hv : v ∈ W),
      Z.presheaf.germ W v hv s * Z.presheaf.germ U v (hVU (hWV hv)) b =
        Z.presheaf.germ U v (hVU (hWV hv)) a := fun w hw => by
    obtain ⟨y, hy⟩ := stalkInt h V hVU ζ hζ hVs a b hbb hx w hw
    exact locSec V hVU a b w hw y hy
  choose Wf hWV hwW sf hsf using loc
  let Wi : Option V → Z.Opens := fun i => i.elim V' (fun w => Wf w.1 w.2)
  let Si : ∀ i, Γ(Z, Wi i) := fun i => Option.rec (motive := fun i => Γ(Z, Wi i)) 0 (fun w => sf w.1 w.2) i
  have hWU : ∀ i, Wi i ≤ U := fun i => match i with
    | none => hV'U
    | some w => (hWV w.1 w.2).trans hVU
  let Gd : ∀ v : Z, v ∈ U → Z.presheaf.stalk v → Prop := fun v hv y =>
    (ζ ⤳ v → y * Z.presheaf.germ U v hv b = Z.presheaf.germ U v hv a) ∧ (¬ ζ ⤳ v → y = 0)
  have uniq : ∀ v (hv : v ∈ U) y₁ y₂, Gd v hv y₁ → Gd v hv y₂ → y₁ = y₂ := by
    intro v hv y₁ y₂ h₁ h₂
    by_cases hs : ζ ⤳ v
    · have hvV : v ∈ V := ⟨hv, hs⟩
      have := (stDom h v).1
      have hb0 : Z.presheaf.germ U v hv b ≠ 0 := fun h0 =>
        hbP ((germ_zero h V hVU ζ hζ hVs b v hvV).1 h0)
      exact mul_right_cancel₀ hb0 ((h₁.1 hs).trans (h₂.1 hs).symm)
    · rw [h₁.2 hs, h₂.2 hs]
  have good : ∀ i v (hv : v ∈ Wi i), Gd v (hWU i hv) (Z.presheaf.germ (Wi i) v hv (Si i)) := by
    intro i v hv
    cases i with
    | none => exact ⟨fun hs => absurd hs (hV's v hv), fun _ => map_zero _⟩
    | some w => exact ⟨fun _ => hsf w.1 w.2 v hv, fun hs => absurd (hWV w.1 w.2 hv).2 hs⟩
  have hcompat : TopCat.Presheaf.IsCompatible Z.sheaf.1 Wi Si := by
    intro i j
    apply TopCat.Presheaf.section_ext Z.sheaf
    intro v hv
    have hv' := TopologicalSpace.Opens.mem_inf.1 hv
    have e1 := uniq v (hWU i hv'.1) _ _ (good i v hv'.1) (good j v hv'.2)
    exact (Z.presheaf.germ_res_apply _ v hv _).trans (e1.trans (Z.presheaf.germ_res_apply _ v hv _).symm)
  have hcover : U ≤ iSup Wi := by
    intro z hz
    rw [TopologicalSpace.Opens.mem_iSup]
    by_cases hs : ζ ⤳ z
    · exact ⟨some ⟨z, hz, hs⟩, hwW z ⟨hz, hs⟩⟩
    · exact ⟨none, TopologicalSpace.Opens.mem_inf.2 ⟨hz, fun hc => hs (specializes_iff_mem_closure.2 hc)⟩⟩
  obtain ⟨s, hs⟩ : ∃ s : Γ(Z, U), ∀ i, Z.presheaf.map (homOfLE (hWU i)).op s = Si i := by
    obtain ⟨s, hs, -⟩ :=
      TopCat.Sheaf.existsUnique_gluing' Z.sheaf Wi U (fun i => homOfLE (hWU i)) hcover Si hcompat
    exact ⟨s, hs⟩
  have hζV : ζ ∈ V := ⟨hζ, specializes_rfl⟩
  have hgζ := good (some ⟨ζ, hζV⟩) ζ (hwW ζ hζV)
  have e2 : Z.presheaf.germ (Wi (some ⟨ζ, hζV⟩)) ζ (hwW ζ hζV) (Si (some ⟨ζ, hζV⟩)) =
      Z.presheaf.germ U ζ hζ s := by
    rw [← hs (some ⟨ζ, hζV⟩)]
    exact TopCat.Presheaf.germ_res_apply _ _ _ _ _
  have hgs := hgζ.1 specializes_rfl
  rw [e2] at hgs
  refine ⟨Ideal.Quotient.mk P s, (IsLocalization.eq_mk'_iff_mul_eq).2 ?_⟩
  have hq' : Ideal.Quotient.mk P s * Ideal.Quotient.mk P b = Ideal.Quotient.mk P a := by
    rw [← map_mul, Ideal.Quotient.eq, RingHom.mem_ker]
    change (Z.residue ζ).hom (Z.presheaf.germ U ζ hζ (s * b - a)) = 0
    rw [map_sub, map_mul, hgs, sub_self, map_zero]
  exact (map_mul _ _ _).symm.trans (congrArg _ hq')

end fin

end GenericPointResidueFinite
end UnitaryCusps
end
end
section
open CategoryTheory Limits AlgebraicGeometry
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ IsQuasiCompactSeparated)
noncomputable section
namespace UnitaryCusps
namespace GenericPointResidueFinite

theorem ev_res {Z : SmallScheme₂} {U V : Z.Opens} (i : V ⟶ U) (ζ : Z) (hζ : ζ ∈ V) (hζU : ζ ∈ U) (a : Γ(Z, U)) :
    (Z.evaluation V ζ hζ).hom (Z.presheaf.map i.op a) = (Z.evaluation U ζ hζU).hom a := by
  rw [← Scheme.germ_residue, ← Scheme.germ_residue, CommRingCat.comp_apply, CommRingCat.comp_apply,
    TopCat.Presheaf.germ_res_apply]

theorem fracAff {Z : SmallScheme₂} {V : Z.Opens} (hV : IsAffineOpen V) (ζ : Z) (hζ : ζ ∈ V) (c : Z.residueField ζ) :
    ∃ a b : Γ(Z, V), (Z.evaluation V ζ hζ).hom b ≠ 0 ∧
      c * (Z.evaluation V ζ hζ).hom b = (Z.evaluation V ζ hζ).hom a := by
  let _ : Algebra Γ(Z, V) (Z.presheaf.stalk ζ) := (Z.presheaf.germ V ζ hζ).hom.toAlgebra
  have := hV.isLocalization_stalk ⟨ζ, hζ⟩
  obtain ⟨s, rfl⟩ := Z.residue_surjective ζ c
  obtain ⟨⟨a, ⟨b, hb⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (S := Z.presheaf.stalk ζ)
    (hV.primeIdealOf ⟨ζ, hζ⟩).asIdeal.primeCompl s
  have hu : IsUnit (algebraMap Γ(Z, V) (Z.presheaf.stalk ζ) b) :=
    IsLocalization.map_units _ (⟨b, hb⟩ : (hV.primeIdealOf ⟨ζ, hζ⟩).asIdeal.primeCompl)
  have hspec := IsLocalization.mk'_spec (Z.presheaf.stalk ζ) a
    (⟨b, hb⟩ : (hV.primeIdealOf ⟨ζ, hζ⟩).asIdeal.primeCompl)
  refine ⟨a, b, ?_, ?_⟩
  · change (Z.residue ζ).hom (algebraMap Γ(Z, V) (Z.presheaf.stalk ζ) b) ≠ 0
    exact (hu.map (Z.residue ζ).hom).ne_zero
  · change (Z.residue ζ).hom _ * (Z.residue ζ).hom (algebraMap Γ(Z, V) (Z.presheaf.stalk ζ) b) =
      (Z.residue ζ).hom (algebraMap Γ(Z, V) (Z.presheaf.stalk ζ) a)
    rw [← map_mul, hspec]

theorem exists_fraction_evaluation {κ : Type} [Field κ] {Z : SmallScheme₂} [IsQuasiCompactSeparated Z] (h : Z ⟶ Sp κ) [Smooth h] {U : Z.Opens}
    {G : Finset Γ(Z, U)} (hq : UniformisedCompactification.IsAffineBasicOpenCover U G) (ζ : Z) (hζ : ζ ∈ U) :
    ∀ c : Z.residueField ζ, ∃ a b : Γ(Z, U), (Z.evaluation U ζ hζ).hom b ≠ 0 ∧
      c * (Z.evaluation U ζ hζ).hom b = (Z.evaluation U ζ hζ).hom a := by
  intro c
  have hζ' := hζ
  rw [← hq.2] at hζ'
  simp only [TopologicalSpace.Opens.mem_iSup] at hζ'
  obtain ⟨g, hg, hζg⟩ := hζ'
  have hU : IsCompact (U : Set Z) := by
    rw [← hq.2]
    simp only [TopologicalSpace.Opens.coe_iSup]
    exact G.isCompact_biUnion fun g hg => (hq.1 g hg).isCompact
  have hU' : IsQuasiSeparated (U : Set Z) := IsQuasiSeparated.of_quasiSeparatedSpace _
  obtain ⟨a, b, hb, hc⟩ := fracAff (hq.1 g hg) ζ hζg c
  obtain ⟨n, a', ha'⟩ := exists_eq_pow_mul_of_isCompact_of_isQuasiSeparated Z U hU hU' g a
  obtain ⟨m, b', hb'⟩ := exists_eq_pow_mul_of_isCompact_of_isQuasiSeparated Z U hU hU' g b
  have e1 := congrArg (Z.evaluation _ ζ hζg).hom ha'
  have e2 := congrArg (Z.evaluation _ ζ hζg).hom hb'
  dsimp only [TopCat.Presheaf.restrictOpenCommRingCat_apply] at e1 e2
  simp only [map_mul, map_pow] at e1 e2
  rw [ev_res _ ζ hζg hζ, ev_res _ ζ hζg hζ] at e1 e2
  have hg0 : (Z.evaluation U ζ hζ).hom g ≠ 0 :=
    (Scheme.evaluation_ne_zero_iff_mem_basicOpen Z ζ hζ g).2 hζg
  refine ⟨a' * g ^ m, b' * g ^ n, ?_, ?_⟩
  · rw [map_mul, map_pow, e2]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hg0) hb) (pow_ne_zero _ hg0)
  · rw [map_mul, map_pow, map_mul, map_pow, e1, e2]
    linear_combination ((Z.evaluation U ζ hζ).hom g ^ m * (Z.evaluation U ζ hζ).hom g ^ n) * hc

theorem resFin {Z Y : SmallScheme₂} {π : Y ⟶ Z} {U₀ : Z.Opens} (hc : CovOf π U₀) (η : Y) :
    (π.residueFieldMap η).hom.Finite := by
  have := hc.et
  algebraize [(π.stalkMap η).hom]
  have : IsLocalHom (algebraMap (Z.presheaf.stalk (π η)) (Y.presheaf.stalk η)) :=
    inferInstanceAs <| IsLocalHom (π.stalkMap η).hom
  have : Algebra.EssFiniteType (Z.presheaf.stalk (π η)) (Y.presheaf.stalk η) := by
    rw [← RingHom.essFiniteType_algebraMap, RingHom.algebraMap_toAlgebra]
    exact LocallyOfFiniteType.stalkMap π η
  have : Algebra.FormallyUnramified (Z.presheaf.stalk (π η)) (Y.presheaf.stalk η) := by
    rw [← RingHom.formallyUnramified_algebraMap, RingHom.algebraMap_toAlgebra]
    exact FormallyUnramified.stalkMap π η
  have hfin : Module.Finite (IsLocalRing.ResidueField (Z.presheaf.stalk (π η)))
      (IsLocalRing.ResidueField (Y.presheaf.stalk η)) := inferInstance
  have h2 := RingHom.finite_algebraMap.mpr hfin
  have heq : (π.residueFieldMap η).hom = algebraMap (IsLocalRing.ResidueField (Z.presheaf.stalk (π η)))
      (IsLocalRing.ResidueField (Y.presheaf.stalk η)) := by
    refine RingHom.ext fun x => ?_
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective x
    rfl
  rw [heq]
  exact h2

end GenericPointResidueFinite
end UnitaryCusps
end
end
section
open CategoryTheory Limits AlgebraicGeometry
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ IsQuasiCompactSeparated)
noncomputable section
namespace UnitaryCusps
namespace IntegralClosureFiniteCriterion

theorem fd_sep {A k L : Type} [CommRing A] [Field k] [Field L] (e : A →+* k) (r : k →+* L) (hfin : r.Finite)
    (hsep : ∀ x : L, ∃ p : Polynomial k, p.Separable ∧ p.eval₂ r x = 0)
    (hfr : ∀ c : k, ∃ a b : A, e b ≠ 0 ∧ c * e b = e a) :
    haveI := RingHom.ker_isPrime (r.comp e)
    letI := (IsFractionRing.lift (K := FractionRing (A ⧸ RingHom.ker (r.comp e)))
      (RingHom.kerLift_injective (r.comp e))).toAlgebra
    FiniteDimensional (FractionRing (A ⧸ RingHom.ker (r.comp e))) L ∧
      Algebra.IsSeparable (FractionRing (A ⧸ RingHom.ker (r.comp e))) L := by
  classical
  haveI := RingHom.ker_isPrime (r.comp e)
  let K := FractionRing (A ⧸ RingHom.ker (r.comp e))
  let ι : K →+* L := IsFractionRing.lift (RingHom.kerLift_injective (r.comp e))
  have hι : ∀ x : K, ∃ c, r c = ι x := fun x => by
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (A ⧸ RingHom.ker (r.comp e))) x
    obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b', hb'⟩ := Ideal.Quotient.mk_surjective (s : A ⧸ RingHom.ker (r.comp e))
    refine ⟨e a' / e b', ?_⟩
    rw [IsFractionRing.lift_mk', ← hb', map_div₀]
    rfl
  choose σf hσf using hι
  have hinj := r.injective
  let σ : K →+* k :=
    { toFun := σf
      map_one' := hinj (by rw [hσf, map_one, map_one])
      map_mul' := fun x y => hinj (by rw [hσf, map_mul, map_mul, hσf, hσf])
      map_zero' := hinj (by rw [hσf, map_zero, map_zero])
      map_add' := fun x y => hinj (by rw [hσf, map_add, map_add, hσf, hσf]) }
  have hcomp : r.comp σ = ι := RingHom.ext hσf
  have hsurj : Function.Surjective σ := fun c => by
    obtain ⟨a, b, hb, hc⟩ := hfr c
    have hb0 : (Ideal.Quotient.mk (RingHom.ker (r.comp e)) b) ≠ 0 := by
      rw [Ne, Ideal.Quotient.eq_zero_iff_mem, RingHom.mem_ker, RingHom.comp_apply]
      exact (map_ne_zero r).2 hb
    refine ⟨IsLocalization.mk' K (Ideal.Quotient.mk _ a) ⟨_, mem_nonZeroDivisors_of_ne_zero hb0⟩, hinj ?_⟩
    change r (σf _) = r c
    rw [hσf, IsFractionRing.lift_mk']
    change r (e a) / r (e b) = r c
    rw [← hc, map_mul, mul_div_assoc, div_self ((map_ne_zero r).2 hb), mul_one]
  letI : Algebra K L := ι.toAlgebra
  have hfin' : ι.Finite := hcomp ▸ hfin.comp (RingHom.Finite.of_surjective σ hsurj)
  refine ⟨hfin', ⟨fun x => ?_⟩⟩
  obtain ⟨p, hp, hpx⟩ := hsep x
  obtain ⟨q, rfl⟩ := Polynomial.map_surjective σ hsurj p
  have hq : q.Separable := (Polynomial.separable_map σ).1 hp
  refine hq.of_dvd (minpoly.dvd K x ?_)
  rw [Polynomial.aeval_def]
  change q.eval₂ ι x = 0
  rw [← hcomp, ← Polynomial.eval₂_map]
  exact hpx

section geo
variable {κ : Type} [Field κ] {Z Y : SmallScheme₂} [IsQuasiCompactSeparated Z] (h : Z ⟶ Sp κ) [Smooth h] {π : Y ⟶ Z} {U₀ U : Z.Opens}
  {G : Finset Γ(Z, U)}

theorem ker_eq (η : Y) (hη : η ∈ π ⁻¹ᵁ U) :
    RingHom.ker ((evU π U η hη).comp (π.app U).hom) = RingHom.ker (Z.evaluation U (π η) hη).hom := by
  ext a
  simp only [RingHom.mem_ker, RingHom.comp_apply]
  have e := Scheme.evaluation_naturality_apply π η (show π η ∈ U from hη) a
  rw [show (Y.evaluation (π ⁻¹ᵁ U) η hη).hom ((π.app U).hom a) = _ from e.symm]
  exact map_eq_zero_iff _ (π.residueFieldMap η).hom.injective

theorem gen_img (hc : CovOf π U₀) (η : Y) (hg : ∀ x : Y, x ⤳ η → x = η) : ∀ z : Z, z ⤳ π η → z = π η := by
  intro z hz
  haveI := hc.et
  obtain ⟨x, hx, rfl⟩ := Flat.generalizingMap π hz
  rw [hg x hx]

include h in
theorem isIntegrallyClosed_sections_quotient_ker_evaluation (hq : UniformisedCompactification.IsAffineBasicOpenCover U G) (hN : IsNoetherianRing Γ(Z, U)) (ζ : Z) (hζ : ζ ∈ U)
    (hg : ∀ z : Z, z ⤳ ζ → z = ζ) : IsIntegrallyClosed (Γ(Z, U) ⧸ RingHom.ker (Z.evaluation U ζ hζ).hom) := by
  exact UnitaryCusps.GenericPointResidueFinite.isIntegrallyClosed_quotient_ker_evaluation₂ h hq hN ζ hζ hg

include h in
theorem exists_evaluation_fraction_eq (hq : UniformisedCompactification.IsAffineBasicOpenCover U G) (ζ : Z) (hζ : ζ ∈ U) :
    ∀ c : Z.residueField ζ, ∃ a b : Γ(Z, U), (Z.evaluation U ζ hζ).hom b ≠ 0 ∧
      c * (Z.evaluation U ζ hζ).hom b = (Z.evaluation U ζ hζ).hom a := by
  exact UnitaryCusps.GenericPointResidueFinite.exists_fraction_evaluation h hq ζ hζ

theorem resFin (hc : CovOf π U₀) (η : Y) : (π.residueFieldMap η).hom.Finite := by
  exact UnitaryCusps.GenericPointResidueFinite.resFin hc η

theorem residueFieldMap_finite_separable (hc : CovOf π U₀) (η : Y) : (π.residueFieldMap η).hom.Finite ∧
    ∀ x : Y.residueField η, ∃ p : Polynomial (Z.residueField (π η)), p.Separable ∧
      p.eval₂ (π.residueFieldMap η).hom x = 0 := by
  refine ⟨resFin hc η, fun x => ?_⟩
  haveI := hc.et
  letI : Algebra (Z.residueField (π η)) (Y.residueField η) := (π.residueFieldMap η).hom.toAlgebra
  haveI : Algebra.IsSeparable (Z.residueField (π η)) (Y.residueField η) := inferInstance
  exact ⟨minpoly _ x, Algebra.IsSeparable.isSeparable _ x, minpoly.aeval _ x⟩

include h in
theorem norm (hc : CovOf π U₀) (hq : UniformisedCompactification.IsAffineBasicOpenCover U G) (hN : IsNoetherianRing Γ(Z, U)) (η : Y)
    (hη : η ∈ π ⁻¹ᵁ U) (hg : ∀ x : Y, x ⤳ η → x = η) :
    IsIntegrallyClosed (Γ(Z, U) ⧸ RingHom.ker ((evU π U η hη).comp (π.app U).hom)) := by
  rw [ker_eq]
  exact isIntegrallyClosed_sections_quotient_ker_evaluation h hq hN (π η) hη (gen_img hc η hg)

include h in
theorem ext (hc : CovOf π U₀) (hq : UniformisedCompactification.IsAffineBasicOpenCover U G) (hN : IsNoetherianRing Γ(Z, U)) (η : Y)
    (hη : η ∈ π ⁻¹ᵁ U) (hg : ∀ x : Y, x ⤳ η → x = η) :
    haveI := RingHom.ker_isPrime ((evU π U η hη).comp (π.app U).hom)
    letI := (IsFractionRing.lift (K := FractionRing (Γ(Z, U) ⧸ RingHom.ker ((evU π U η hη).comp (π.app U).hom)))
      (RingHom.kerLift_injective ((evU π U η hη).comp (π.app U).hom))).toAlgebra
    FiniteDimensional (FractionRing (Γ(Z, U) ⧸ RingHom.ker ((evU π U η hη).comp (π.app U).hom)))
        (Y.residueField η) ∧
      Algebra.IsSeparable (FractionRing (Γ(Z, U) ⧸ RingHom.ker ((evU π U η hη).comp (π.app U).hom)))
        (Y.residueField η) := by
  have hf : (evU π U η hη).comp (π.app U).hom =
      (π.residueFieldMap η).hom.comp (Z.evaluation U (π η) hη).hom :=
    RingHom.ext fun a => (Scheme.evaluation_naturality_apply π η (show π η ∈ U from hη) a).symm
  rw [hf]
  obtain ⟨h1, h2⟩ := residueFieldMap_finite_separable hc η
  exact fd_sep _ _ h1 h2 (exists_evaluation_fraction_eq h hq (π η) hη)

end geo
end IntegralClosureFiniteCriterion
end UnitaryCusps
end
end
section
open CategoryTheory Limits AlgebraicGeometry
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ IsQuasiCompactSeparated)
noncomputable section
namespace UnitaryCusps
namespace IntegralClosureFiniteCriterion

theorem fin_of_traces {A D : Type} [CommRing A] [CommRing D] (φ : A →+* D) (hN : IsNoetherianRing A) (n : ℕ)
    (τ : Fin n → icl φ → A) (hadd : ∀ j x y, τ j (x + y) = τ j x + τ j y)
    (hmul : ∀ j a x, τ j (toIntegralClosure₂ φ a * x) = a * τ j x) (hsep : ∀ x, (∀ j, τ j x = 0) → x = 0) :
    (toIntegralClosure₂ φ).Finite := by
  algebraize [toIntegralClosure₂ φ]
  let ψ : Fin n → icl φ →ₗ[A] A := fun j =>
    { toFun := τ j
      map_add' := hadd j
      map_smul' := fun a x => by
        simp only [RingHom.id_apply, smul_eq_mul, Algebra.smul_def]
        exact hmul j a x }
  have hΨ : Function.Injective (LinearMap.pi ψ) := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    exact hsep b fun j => congrFun hb j
  exact Module.Finite.of_injective (LinearMap.pi ψ) hΨ


theorem core {A D : Type} [CommRing A] [CommRing D] (φ : A →+* D) (hN : IsNoetherianRing A) (n : ℕ)
    (R : Fin n → Type) [∀ j, CommRing (R j)] [∀ j, IsDomain (R j)] [∀ j, IsIntegrallyClosed (R j)]
    [∀ j, IsNoetherianRing (R j)] (L : Fin n → Type) [∀ j, Field (L j)] [∀ j, Algebra (R j) (L j)]
    [∀ j, Algebra (FractionRing (R j)) (L j)] [∀ j, IsScalarTower (R j) (FractionRing (R j)) (L j)]
    [∀ j, FiniteDimensional (FractionRing (R j)) (L j)] [∀ j, Algebra.IsSeparable (FractionRing (R j)) (L j)]
    (α : ∀ j, A →+* R j) (hα : ∀ j, (α j).Finite) (β : ∀ j, D →+* L j)
    (hc : ∀ j, (β j).comp φ = (algebraMap (R j) (L j)).comp (α j))
    (hsep : ∀ y ∈ icl φ, (∀ j, β j y = 0) → y = 0) : (toIntegralClosure₂ φ).Finite := by
  classical
  let C := fun j => integralClosure (R j) (L j)
  have hC : ∀ j, (algebraMap (R j) (C j)).Finite := fun j => by
    have := IsIntegralClosure.finite (R j) (FractionRing (R j)) (L j) (C j)
    exact RingHom.finite_algebraMap.mpr this
  let _ : ∀ j, Algebra A (C j) := fun j => ((algebraMap (R j) (C j)).comp (α j)).toAlgebra
  have hfin : ∀ j, Module.Finite A (C j) := fun j => (hC j).comp (hα j)
  have hmem : ∀ j (y : icl φ), β j y.1 ∈ C j := fun j y => by
    obtain ⟨p, hp, hpy⟩ := y.2
    refine ⟨p.map (α j), hp.map _, ?_⟩
    rw [Polynomial.eval₂_map, ← hc j, ← Polynomial.hom_eval₂]
    exact (congrArg (β j) hpy).trans (map_zero _)
  algebraize [toIntegralClosure₂ φ]
  let ψ : ∀ j, icl φ →ₗ[A] C j := fun j =>
    { toFun := fun y => ⟨β j y.1, hmem j y⟩
      map_add' := fun x y => Subtype.ext (map_add (β j) x.1 y.1)
      map_smul' := fun a x => Subtype.ext (by
        change β j (φ a * x.1) = algebraMap (R j) (L j) (α j a) * β j x.1
        rw [map_mul]
        exact congrArg (· * β j x.1) (congrFun (congrArg DFunLike.coe (hc j)) a)) }
  have hΨ : Function.Injective (LinearMap.pi ψ) := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    exact Subtype.ext (hsep y.1 y.2 fun j => congrArg Subtype.val (congrFun hy j))
  exact Module.Finite.of_injective (LinearMap.pi ψ) hΨ

theorem assemble {A D : Type} [CommRing A] [CommRing D] (φ : A →+* D) (hN : IsNoetherianRing A) (n : ℕ)
    (L : Fin n → Type) [∀ j, Field (L j)] (β : ∀ j, D →+* L j)
    (hsep : ∀ y, (∀ j, β j y = 0) → y = 0)
    (hnorm : ∀ j, IsIntegrallyClosed (A ⧸ RingHom.ker ((β j).comp φ)))
    (hext : ∀ j, haveI := RingHom.ker_isPrime ((β j).comp φ)
      letI := (IsFractionRing.lift (K := FractionRing (A ⧸ RingHom.ker ((β j).comp φ)))
        (RingHom.kerLift_injective ((β j).comp φ))).toAlgebra
      FiniteDimensional (FractionRing (A ⧸ RingHom.ker ((β j).comp φ))) (L j) ∧
        Algebra.IsSeparable (FractionRing (A ⧸ RingHom.ker ((β j).comp φ))) (L j)) :
    (toIntegralClosure₂ φ).Finite := by
  haveI : ∀ j, (RingHom.ker ((β j).comp φ)).IsPrime := fun j => RingHom.ker_isPrime ((β j).comp φ)
  let R := fun j => A ⧸ RingHom.ker ((β j).comp φ)
  letI : ∀ j, Algebra (R j) (L j) := fun j => (RingHom.kerLift ((β j).comp φ)).toAlgebra
  letI : ∀ j, Algebra (FractionRing (R j)) (L j) := fun j =>
    (IsFractionRing.lift (K := FractionRing (R j)) (RingHom.kerLift_injective ((β j).comp φ))).toAlgebra
  haveI : ∀ j, IsScalarTower (R j) (FractionRing (R j)) (L j) := fun j =>
    IsScalarTower.of_algebraMap_eq fun x => (IsFractionRing.lift_algebraMap _ x).symm
  haveI : ∀ j, FiniteDimensional (FractionRing (R j)) (L j) := fun j => (hext j).1
  haveI : ∀ j, Algebra.IsSeparable (FractionRing (R j)) (L j) := fun j => (hext j).2
  haveI : ∀ j, IsIntegrallyClosed (R j) := hnorm
  haveI : ∀ j, IsNoetherianRing (R j) := fun j => Ideal.Quotient.isNoetherianRing _
  refine core φ hN n R L (fun j => Ideal.Quotient.mk _) (fun j => RingHom.Finite.of_surjective _
    Ideal.Quotient.mk_surjective) β (fun j => ?_) (fun y _ hy => hsep y hy)
  ext a
  rfl

end IntegralClosureFiniteCriterion

theorem sFin : CoverIntegralClosureFinite := by
  intro κ _ Z Y _ h _ π U₀ U G hc hq hN
  obtain ⟨n, η, hη, hg, hsep⟩ := IntegralClosureFiniteCriterion.gens h hc hq hN
  exact IntegralClosureFiniteCriterion.assemble (π.app U).hom hN n (fun j => Y.residueField (η j)) (fun j => IntegralClosureFiniteCriterion.evU π U (η j) (hη j))
    hsep (fun j => IntegralClosureFiniteCriterion.norm h hc hq hN (η j) (hη j) (hg j)) (fun j => IntegralClosureFiniteCriterion.ext h hc hq hN (η j) (hη j) (hg j))
end UnitaryCusps
end
end
