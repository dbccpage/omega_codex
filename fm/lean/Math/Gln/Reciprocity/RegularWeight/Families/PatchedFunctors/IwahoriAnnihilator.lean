import Gln.Reciprocity.RegularWeight.Families.Patching.UltraproductAnnihilation
import Gln.Reciprocity.RegularWeight.Families.PatchedFunctors.AnnihilatorVanishing
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.IwahoriMonoid
import Gln.Reciprocity.RegularWeight.Families.Patching.AutomorphicDataStatements
section

open Classicality ChangeOfWeight

noncomputable section
namespace ReciprocityAssembly
namespace IwahoriBiinvariantAtOne

theorem eq_one_of_iwahori_biinvariant {O O' : Type} [CommRing O] [CommRing O'] (LB : LocalDataAtP O) (nv : LB.IwahoriTorusMonoid → O')
    (hIw : ∀ k δ k' : LB.IwahoriTorusMonoid, k.1 ∈ LB.IwahoriSet₂ → k'.1 ∈ LB.IwahoriSet₂ → nv (k * δ * k') = nv δ) (hnv1 : nv 1 = 1)
    (δ : LB.IwahoriTorusMonoid) (hc : LB.cls δ = 1) : nv δ = 1 := by
  have hc' : Quot.mk LB.DcR δ = Quot.mk LB.DcR 1 := hc
  have hq := Quot.eqvGen_exact hc'
  suffices H : ∀ a b, Relation.EqvGen LB.DcR a b → nv a = nv b from (H _ _ hq).trans hnv1
  intro a b hab
  induction hab with
  | rel x y hxy =>
    obtain ⟨k₁, hk₁, k₂, hk₂, hy⟩ := hxy
    have := hIw ⟨k₁, Submonoid.subset_closure (Set.mem_union_left _ hk₁)⟩ x
      ⟨k₂, Submonoid.subset_closure (Set.mem_union_left _ hk₂)⟩ hk₁ hk₂
    rw [show y = ⟨k₁, Submonoid.subset_closure (Set.mem_union_left _ hk₁)⟩ * x *
      ⟨k₂, Submonoid.subset_closure (Set.mem_union_left _ hk₂)⟩ from Subtype.ext hy, this]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

theorem annihilator_smul_eq_zero_of_anchored {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}
    (𝔇 : PatchedFunctor A Δ Tp U) (p : ℕ) (𝒦 : DeltaFunctor (𝔇.Tr p) (ProfiniteCoefficientModule A Δ)) (hA : IsAnchoredToPlainComplexes 𝔇 p 𝒦) (M : ProfiniteCoefficientModule A Δ)
    (b : ∀ n, 𝔇.H n) (hb : b ∈ 𝔇.PatchedCohomologyAnnihilator₂ M) (j : ℕ) (v : 𝒦.K j M) :
    algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) b • v = 0 := by
  obtain ⟨eK⟩ := hA M j
  apply eK.injective
  rw [map_smul, map_zero]
  exact AnchoredKilling.localized_plainLimit_smul_eq_zero 𝔇 p M j b (AnnihilatorPullback.smul_eq_zero_of_mem_annP 𝔇 M b hb j) (eK v)

end IwahoriBiinvariantAtOne
end ReciprocityAssembly
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter MvPolynomial
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅)
open IwahoriModel (Rank)
set_option linter.unusedVariables false

noncomputable section
namespace ReciprocityAssembly

set_option maxHeartbeats 1000000 in
theorem cohomologyAnnihilator_holds : ChangeOfWeight.CharpolyCoefficientIndex.KillingIwahoriToIwahori := by
  intro _ l _ E L _ _ q U Λ 𝒬 J hA _ O' _ _ LB 𝔇 W J' K' T lam V V₂ 𝒦₀ j z _ _ _ _ _ hL hA0 hz _ hK0
  obtain ⟨V', ev, nv, e₂, hF1, hMi, hnv, hIw, hnv1, -, -, hF2, hV₂⟩ := hL
  have hKK : ∀ k, k ∈ T.P.K → k ∈ W.P.K := fun k hk => by rw [W.kk, ← hK0, ← T.hK]; exact hk
  have hKK' : ∀ k, k ∈ W.P.K → k ∈ T.P.K := fun k hk => by rw [T.hK, hK0, ← W.kk]; exact hk
  obtain ⟨gI, hgI, hgIw, -⟩ := W.pat.grp
  have hnvK : ∀ k (hk : k ∈ W.P.K), nv (W.e ⟨k, W.P.le k hk⟩) = 1 := by
    intro k hk
    obtain ⟨δ', hc, hδ'⟩ := 𝔇.iwahori_surjective (gI k) ((hgIw k).2 hk)
    have e1 : δ' = W.e ⟨k, W.P.le k hk⟩ := by
      have h1 := hgI (W.e.symm δ')
      rw [MulEquiv.apply_symm_apply, hδ'] at h1
      have h2 : ((W.e.symm δ' : W.P.Δ) : W.LA.G LB.m) = k := (gI.injective h1).symm
      rw [← MulEquiv.apply_symm_apply W.e δ']
      exact congrArg W.e (Subtype.ext h2)
    rw [W.cls, e1] at hc
    exact IwahoriBiinvariantAtOne.eq_one_of_iwahori_biinvariant LB nv hIw hnv1 _ hc
  have hact : ∀ k (hk : k ∈ T.P.K) x, (ev.trans e₂) (V.act (W.e ⟨k, W.P.le k (hKK k hk)⟩) x) =
      V₂.act ((MulEquiv.refl T.P.Δ) ⟨k, T.P.le k hk⟩) ((ev.trans e₂) x) := by
    intro k hk x
    have hc : ∀ v a b, (((⟨k, T.P.le k hk⟩ : T.P.Δ) : W.LA.G LB.m) v).val a b =
        (W.D.op (((W.e ⟨k, W.P.le k (hKK k hk)⟩ : LB.IwahoriTorusMonoid) : LB.IntegralMatrix₂) a b) v : W.LA.K v) := by
      intro v a b
      have h0 := W.D.φ_eq (W.e ⟨k, W.P.le k (hKK k hk)⟩) v a b
      rw [W.he] at h0
      exact h0
    have h1 := hV₂ ⟨k, T.P.le k hk⟩ ⟨_, hMi (W.e ⟨k, W.P.le k (hKK k hk)⟩)⟩ hc (ev x)
    have h2 := hnv (W.e ⟨k, W.P.le k (hKK k hk)⟩) (hMi _) x
    have h3 : algebraMap O' (PS E hA) (nv (W.e ⟨k, W.P.le k (hKK k hk)⟩)) = 1 := by
      rw [hnvK k (hKK k hk)]; exact (algebraMap O' (PS E hA)).map_one
    have h4 := h2.trans ((congrArg (fun c : PS E hA => c • ev (V.act (W.e ⟨k, W.P.le k (hKK k hk)⟩) x)) h3).trans
      (one_smul (PS E hA) _))
    show e₂ (ev (V.act _ x)) = V₂.act ⟨k, T.P.le k hk⟩ (e₂ (ev x))
    exact (h1.trans (congrArg e₂ h4)).symm
  intro r hr
  have hb := ReciprocityAssembly.IwahoriAnnihilator.mem_annP_iwahori_of_mem_annP W.Pk.𝒟 W.P T.P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp W.e (MulEquiv.refl _)
    (W.generalLinearAtP₂.iot.trans T.generalLinearAtP₂.iot.symm) hKK hKK' 𝔇 T.𝔇 W.φ T.φ W.ε T.ε W.pat T.pat V V₂ (ev.trans e₂)
    (fun i x => (hF2 i (ev x)).trans (hF1 i x)) hact r hr
  exact hz _ (IwahoriBiinvariantAtOne.annihilator_smul_eq_zero_of_anchored 𝔇 l 𝒦₀ hA0 V _ hb j)

end ReciprocityAssembly

end
end
