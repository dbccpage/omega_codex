import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.OpenPoints
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.PushPullCalculus
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.ArrowCategory
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.OffDiagonal
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.AffineSpace
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace UnitaryCusps
namespace SpecialFibrePurityFactorisation
open NearbyCycles IntegralModel₂ MiddleDegreeVanishing
variable (Λ : Type) [CommRing Λ] (l : ℕ)
def GammaThomClassFactorisation : Prop := ∀ (k : ℕ) [Coef Λ l k], ForallTraits l fun O K _ _ _ _ => ∀ (A : IntegralModel₂ O K) (γ : WeightedCorrespondence A A) (n : ℕ)
  (s : TruncationPiece A.M) (Z : Set A.M) [SmoothOfRelativeDimension n (s.Y.ι ≫ A.f)], PieceStandingHypotheses Λ A γ s Z →
  ∀ ⦃N : D Λ A.M⦄ (ι : DerivedArrowOver (𝟙 A.M) 0 (s.ob (A.Ψ Λ)) N), IsUnivY Λ s.Y Z ι →
  ∀ (V V' : A.M.Opens), V ≤ s.Y → V' ≤ s.Y → IsAffineOpen V → IsAffineOpen V' →
  ∀ (L : LocalCompactificationData (Λ := Λ) A γ V V') (S : SpecialFibreData Λ l A γ Z L k),
  ∀ (ω : DerivedArrowOver (𝟙 s.Y.toScheme) 0 ((derivedEtalePullback Λ s.Y.ι).obj (s.ob (A.Ψ Λ))) (done Λ s.Y.toScheme)),
    IsRes (s.Y.ι.base ⁻¹' A.sp) ω →
  ∀ (q : (γ.Γo V' V).toScheme ⟶ s.Y.toScheme) (hq : q ≫ s.Y.ι = (γ.Γo V' V).ι ≫ γ.c₁)
    (β : DerivedArrowOver (𝟙 (γ.Γo V' V).toScheme) 0 ((derivedEtalePullback Λ (γ.Γo V' V).ι).obj ((derivedEtalePullback Λ γ.c₁).obj (s.ob (A.Ψ Λ))))
      (done Λ (γ.Γo V' V).toScheme))
    (τ : DerivedArrowOver q 0 ((derivedEtalePullback Λ (γ.Γo V' V).ι).obj ((derivedEtalePullback Λ γ.c₁).obj (s.ob (A.Ψ Λ)))) ((derivedEtalePullback Λ s.Y.ι).obj (s.ob (A.Ψ Λ)))),
    τ.comp (DerivedArrowOver.cartesianArrow s.Y.ι (s.ob (A.Ψ Λ))) ((γ.Γo V' V).ι ≫ γ.c₁) 0 hq =
      (DerivedArrowOver.cartesianArrow (γ.Γo V' V).ι _).comp (DerivedArrowOver.cartesianArrow γ.c₁ (s.ob (A.Ψ Λ))) ((γ.Γo V' V).ι ≫ γ.c₁) 0 →
    τ.comp ω q 0 = β.comp (DerivedArrowOver.u q) q 0 →
  ∀ ⦃M' : D Λ S.Γs⦄ (σ : DerivedArrowOver S.iΓ 0 M' ((derivedEtalePullback Λ (γ.Γo V' V).ι).obj ((derivedEtalePullback Λ γ.c₁).obj (s.ob (A.Ψ Λ))))), σ.IsCartesianOfDegree →
  ∀ (ωs : DerivedArrowOver (𝟙 S.Γs) 0 M' (done Λ S.Γs)), ωs.comp (DerivedArrowOver.u S.iΓ) S.iΓ 0 = σ.comp β S.iΓ 0 →
  ∃ b : DerivedArrowOver S.iΓ (-2) S.QΓ ((derivedEtalePullback Λ (γ.Γo V' V).ι).obj ((derivedEtalePullback Λ γ.c₁).obj N)),
    σ.comp (pullbackArrow₃ (γ.Γo V' V).ι (pullbackArrow₃ γ.c₁ ι)) S.iΓ 0 =
      ωs.comp ((kummerGysinArrow (l ^ k) S.hζΓ (fn S.q₁s S.t') S.hρΓ).comp b S.iΓ 0) S.iΓ 0
theorem csPur_of (hG : GammaThomClassFactorisation Λ l) : ThomClassFactorization Λ l := by
  intro k _ O K _ _ _ _ _ hl hL A γ n s Z _ hY N ι hU V V' hV hV' hVa hVa' L S JF e he κ hκ ω hω q hq β τ hτ1 hτ2 ρ hρ
    Cs g p hgp jC _ hg hp hsq e₁ he₁ he₁' Q₁ eQ₁ heQ₁ θG₁ hθ
  have hχ := DerivedArrowOver.cart_isCartesianOfDegree jC ((derivedEtalePullback Λ g).obj ((derivedEtalePullback Λ γ.c₁).obj (s.ob (A.Ψ Λ))))
  obtain ⟨σ, hσ⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree (γ.Γo V' V).ι ((derivedEtalePullback Λ γ.c₁).obj (s.ob (A.Ψ Λ)))).bij S.iΓ (jC ≫ g) hg.symm 0 0
    (by simp) _).2 ((DerivedArrowOver.cartesianArrow jC _).comp (DerivedArrowOver.cartesianArrow g ((derivedEtalePullback Λ γ.c₁).obj (s.ob (A.Ψ Λ)))) (jC ≫ g) 0)
  have hσc : σ.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (hσ ▸ DerivedArrowOver.IsCartesianOfDegree.comp hχ (DerivedArrowOver.cart_isCartesianOfDegree _ _) _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  obtain ⟨ωs, hωs⟩ := ((DerivedArrowOver.cst_isCartesianOfDegree (f := S.iΓ) (ModuleCat.of Λ Λ)).bij (𝟙 S.Γs) S.iΓ (by simp) 0 0 (by simp) _).2
    (σ.comp β S.iΓ 0)
  obtain ⟨b, hb⟩ := hG k O K hl hL A γ n s Z hY ι hU V V' hV hV' hVa hVa' L S ω hω q hq β τ hτ1 hτ2 σ hσc ωs hωs
  obtain ⟨a, ha, -⟩ := he.bij hsq eQ₁ heQ₁.1 (-2) b
  obtain ⟨c, hc⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree g JF).bij (𝟙 Cs) g (by simp) (-2) (-2) (by simp) Q₁).2 a
  refine ⟨c, ?_⟩
  have e2 := congrArg DerivedArrowOver.ce hσ
  have e3 := congrArg DerivedArrowOver.ce hρ
  have e4 := congrArg DerivedArrowOver.ce hωs
  have e5 := congrArg DerivedArrowOver.ce he₁'
  have eκ := congrArg DerivedArrowOver.ce hκ
  have eθ := congrArg DerivedArrowOver.ce hθ
  have ea := congrArg DerivedArrowOver.ce ha
  have ec := congrArg DerivedArrowOver.ce hc
  have eb := congrArg DerivedArrowOver.ce hb
  have f0 := congrArg DerivedArrowOver.ce (PushPullArrowCalculus.pullbackMap_comp_cart g ρ)
  have f1 := congrArg DerivedArrowOver.ce (PushPullArrowCalculus.pullbackMap_comp_cart g ((pullbackArrow₃ γ.c₁ ι).comp κ (𝟙 _) 0))
  have f2 := congrArg DerivedArrowOver.ce (PushPullArrowCalculus.pullbackMap_comp_cart (γ.Γo V' V).ι (pullbackArrow₃ γ.c₁ ι))
  simp only [DerivedArrowOver.comp_ce] at e2 e3 e4 e5 eκ eθ ea ec eb f0 f1 f2
  have hR : (DerivedArrowOver.cartesianArrow jC _).comp (pullbackArrow₃ g ρ) jC 0 = ωs.comp e₁ jC 0 := by
    apply (DerivedArrowOver.cart_isCartesianOfDegree g L.JC).cancel
    simp only [DerivedArrowOver.comp_ce, Category.assoc]
    rw [f0, ← reassoc_of% e2, e3, ← reassoc_of% e4, e5]
  have eR := congrArg DerivedArrowOver.ce hR
  simp only [DerivedArrowOver.comp_ce] at eR
  apply ((DerivedArrowOver.cart_isCartesianOfDegree g JF).bij (𝟙 Cs) g (by simp) 0 0 (by simp) _).1
  dsimp only
  apply (he.bij hsq (DerivedArrowOver.cartesianArrow jC _) hχ 0 (σ.comp (pullbackArrow₃ (γ.Γo V' V).ι (pullbackArrow₃ γ.c₁ ι)) S.iΓ 0)).unique
  · apply DerivedArrowOver.eq_of_ce_eq
    simp only [DerivedArrowOver.comp_ce, Category.assoc]
    rw [f1, ← reassoc_of% e2, ← reassoc_of% f2, eκ]
  · apply DerivedArrowOver.eq_of_ce_eq
    simp only [DerivedArrowOver.comp_ce, Category.assoc]
    rw [ec, reassoc_of% eR, ← reassoc_of% eθ, ea, reassoc_of% eb]
end SpecialFibrePurityFactorisation
end UnitaryCusps
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace UnitaryCusps
namespace SpecialFibrePurityFactorisation
open NearbyCycles IntegralModel₂ MiddleDegreeVanishing
variable (Λ : Type) [CommRing Λ] (l : ℕ)
def SpecialFibreThomClassFactorisation : Prop := ∀ (k : ℕ) [Coef Λ l k], ForallTraits l fun O K _ _ _ _ => ∀ (A : IntegralModel₂ O K) (γ : WeightedCorrespondence A A) (n : ℕ)
  (s : TruncationPiece A.M) (Z : Set A.M) [SmoothOfRelativeDimension n (s.Y.ι ≫ A.f)], PieceStandingHypotheses Λ A γ s Z →
  ∀ ⦃N : D Λ A.M⦄ (ι : DerivedArrowOver (𝟙 A.M) 0 (s.ob (A.Ψ Λ)) N), IsUnivY Λ s.Y Z ι →
  ∀ (V V' : A.M.Opens), V ≤ s.Y → V' ≤ s.Y → IsAffineOpen V → IsAffineOpen V' →
  ∀ (L : LocalCompactificationData (Λ := Λ) A γ V V') (S : SpecialFibreData Λ l A γ Z L k),
  ∀ (ω : DerivedArrowOver (𝟙 s.Y.toScheme) 0 ((derivedEtalePullback Λ s.Y.ι).obj (s.ob (A.Ψ Λ))) (done Λ s.Y.toScheme)),
    IsRes (s.Y.ι.base ⁻¹' A.sp) ω →
  ∀ (y' : S.Vs' ⟶ s.Y.toScheme), y' ≫ s.Y.ι = S.specialOpenToSecondOpen ≫ V'.ι →
  ∀ ⦃Q' : D Λ S.Vs'⦄ (ρ' : DerivedArrowOver (𝟙 S.Vs') 0 Q' (done Λ S.Vs')) (hρ' : IsRes (SectionZeroSet S.t') ρ')
    {ζ' : Γ(S.Vs', ⊤)} (hζ' : Prim (l ^ k) ζ'),
  ∀ ⦃M'' : D Λ S.Vs'⦄ (σ' : DerivedArrowOver y' 0 M'' ((derivedEtalePullback Λ s.Y.ι).obj (s.ob (A.Ψ Λ)))), σ'.IsCartesianOfDegree →
  ∀ (ωs' : DerivedArrowOver (𝟙 S.Vs') 0 M'' (done Λ S.Vs')), ωs'.comp (DerivedArrowOver.u y') y' 0 = σ'.comp ω y' 0 →
  ∃ c : DerivedArrowOver (y' ≫ s.Y.ι) (-2) Q' N,
    σ'.comp ((DerivedArrowOver.cartesianArrow s.Y.ι (s.ob (A.Ψ Λ))).comp ι s.Y.ι 0) (y' ≫ s.Y.ι) 0 =
      ωs'.comp ((kummerGysinArrow (l ^ k) hζ' S.t' hρ').comp c (y' ≫ s.Y.ι) 0) (y' ≫ s.Y.ι) 0
end SpecialFibrePurityFactorisation
end UnitaryCusps
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace UnitaryCusps
namespace SpecialFibrePurityFactorisation
open NearbyCycles IntegralModel₂ MiddleDegreeVanishing
variable (Λ : Type) [CommRing Λ] (l : ℕ)

theorem gammaThomClassFactorisation_of (hP : SpecialFibreThomClassFactorisation Λ l) : GammaThomClassFactorisation Λ l := by
  intro k _ O K _ _ _ _ _ hl hL A γ n s Z _ hY N ι hU V V' hV hV' hVa hVa' L S ω hω q hq β τ hτ1 hτ2 M' σ hσ ωs hωs
  obtain ⟨y', hy'd⟩ : ∃ y' : S.Vs' ⟶ s.Y.toScheme, y' = S.specialOpenToSecondOpen ≫ A.M.homOfLE hV' := ⟨_, rfl⟩
  have hy' : y' ≫ s.Y.ι = S.specialOpenToSecondOpen ≫ V'.ι := by rw [hy'd]; simp
  have hkey : S.iΓ ≫ (γ.Γo V' V).ι ≫ γ.c₁ = S.q₁s ≫ y' ≫ s.Y.ι := by
    rw [hy', reassoc_of% S.firstProjection_comm, L.hq₁]
  have hqq : S.iΓ ≫ q = S.q₁s ≫ y' := by
    rw [← cancel_mono s.Y.ι, Category.assoc, hq, Category.assoc, hkey]
  obtain ⟨J₀, Q', R, -, hρ', -, -⟩ := exists_res_tri (Λ := Λ) (isClosed_sectionZeroSet S.t') (done Λ S.Vs')
  have hζ' := (S.hζ.map (residue O)).cn (S.js' ≫ S.fs')
  have e₁ : cn (S.q₁s ≫ S.js' ≫ S.fs') (residue O S.ζ) = fn S.q₁s (cn (S.js' ≫ S.fs') (residue O S.ζ)) := by
    simp only [cn, fn_comp_g1]
  have hσ' := DerivedArrowOver.cart_isCartesianOfDegree y' ((derivedEtalePullback Λ s.Y.ι).obj (s.ob (A.Ψ Λ)))
  obtain ⟨ωs', hωs'⟩ := ((DerivedArrowOver.cst_isCartesianOfDegree (f := y') (ModuleCat.of Λ Λ)).bij (𝟙 S.Vs') y' (by simp) 0 0 (by simp) _).2
    ((DerivedArrowOver.cartesianArrow y' _).comp ω y' 0)
  obtain ⟨c, hc⟩ := hP k O K hl hL A γ n s Z hY ι hU V V' hV hV' hVa hVa' L S ω hω y' hy' R.b hρ' hζ'
    (DerivedArrowOver.cartesianArrow y' _) hσ' ωs' hωs'
  obtain ⟨ψ, hψ, -⟩ := EtaleCohomologyTheory.IsRes.lift (DerivedArrowOver.u S.q₁s) S.hρΓ hρ' (isClosed_sectionZeroSet _) (sectionZeroSet_subset_preimage rfl)
  have hbn := bet_naturality hζ' (DerivedArrowOver.u S.q₁s) ψ hψ S.hζΓ e₁ rfl S.hρΓ hρ'
  have hcN := DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cart_isCartesianOfDegree (γ.Γo V' V).ι ((derivedEtalePullback Λ γ.c₁).obj N)) (DerivedArrowOver.cart_isCartesianOfDegree γ.c₁ N)
    (fg := (γ.Γo V' V).ι ≫ γ.c₁) (k := 0) rfl rfl
  obtain ⟨b, hb⟩ := (hcN.bij S.iΓ (S.q₁s ≫ y' ≫ s.Y.ι) hkey (-2) (-2) (by simp) S.QΓ).2
    (ψ.comp c (S.q₁s ≫ y' ≫ s.Y.ι) (-2))
  have hcW := DerivedArrowOver.IsCartesianOfDegree.comp hσ' (DerivedArrowOver.cart_isCartesianOfDegree s.Y.ι (s.ob (A.Ψ Λ))) (fg := y' ≫ s.Y.ι) (k := 0) rfl rfl
  obtain ⟨χq, hχq⟩ := (hcW.bij S.q₁s (S.q₁s ≫ y' ≫ s.Y.ι) rfl 0 0 (by simp) M').2
    (σ.comp ((DerivedArrowOver.cartesianArrow (γ.Γo V' V).ι ((derivedEtalePullback Λ γ.c₁).obj (s.ob (A.Ψ Λ)))).comp (DerivedArrowOver.cartesianArrow γ.c₁ (s.ob (A.Ψ Λ)))
      ((γ.Γo V' V).ι ≫ γ.c₁) 0) (S.q₁s ≫ y' ≫ s.Y.ι) 0 hkey)
  refine ⟨b, ?_⟩
  have E_χ := congrArg DerivedArrowOver.ce hχq
  have E_τ1 := congrArg DerivedArrowOver.ce hτ1
  have E_τ2 := congrArg DerivedArrowOver.ce hτ2
  have E_ωs := congrArg DerivedArrowOver.ce hωs
  have E_ωs' := congrArg DerivedArrowOver.ce hωs'
  have E_c := congrArg DerivedArrowOver.ce hc
  have E_b := congrArg DerivedArrowOver.ce hb
  have E_bn := congrArg DerivedArrowOver.ce hbn
  have E_u1 := congrArg DerivedArrowOver.ce (DerivedArrowOver.cst_comp (f := S.q₁s) (g := y') (ModuleCat.of Λ Λ) (rfl : S.q₁s ≫ y' = _))
  have E_u2 := congrArg DerivedArrowOver.ce (DerivedArrowOver.cst_comp (f := S.iΓ) (g := q) (ModuleCat.of Λ Λ) hqq)
  have P1 := congrArg DerivedArrowOver.ce (PushPullArrowCalculus.pullbackMap_comp_cart (γ.Γo V' V).ι (pullbackArrow₃ γ.c₁ ι))
  have P2 := congrArg DerivedArrowOver.ce (PushPullArrowCalculus.pullbackMap_comp_cart γ.c₁ ι)
  simp only [DerivedArrowOver.comp_ce] at E_χ E_τ1 E_τ2 E_ωs E_ωs' E_c E_b E_bn E_u1 E_u2 P1 P2
  have H1 : σ.comp τ (S.q₁s ≫ y') 0 hqq = χq.comp (DerivedArrowOver.cartesianArrow y' _) (S.q₁s ≫ y') 0 := by
    apply (DerivedArrowOver.cart_isCartesianOfDegree s.Y.ι (s.ob (A.Ψ Λ))).cancel
    simp only [DerivedArrowOver.comp_ce, Category.assoc]
    rw [E_τ1, E_χ]
  have E_H1 := congrArg DerivedArrowOver.ce H1
  simp only [DerivedArrowOver.comp_ce] at E_H1
  have H2 : ωs.comp (DerivedArrowOver.u S.q₁s) S.q₁s 0 = χq.comp ωs' S.q₁s 0 := by
    apply (DerivedArrowOver.cst_isCartesianOfDegree (f := y') (ModuleCat.of Λ Λ)).cancel
    simp only [DerivedArrowOver.comp_ce, Category.assoc]
    rw [E_u1, ← E_u2, reassoc_of% E_ωs, E_ωs', ← E_τ2, reassoc_of% E_H1]
  have E_H2 := congrArg DerivedArrowOver.ce H2
  simp only [DerivedArrowOver.comp_ce] at E_H2
  apply (hcN.bij S.iΓ (S.q₁s ≫ y' ≫ s.Y.ι) hkey 0 0 (by simp) M').1
  dsimp only
  apply DerivedArrowOver.eq_of_ce_eq
  simp only [DerivedArrowOver.comp_ce, Category.assoc]
  rw [reassoc_of% P1, P2, E_b, reassoc_of% E_bn, ← reassoc_of% E_χ, E_c, reassoc_of% E_H2]
end SpecialFibrePurityFactorisation
end UnitaryCusps
end
end
