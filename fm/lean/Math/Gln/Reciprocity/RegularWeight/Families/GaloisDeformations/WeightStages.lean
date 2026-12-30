import Gln.Reciprocity.RegularWeight.Statements.WeightChange.OneParameterDatum
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.CoefficientFunctor
import Gln.Reciprocity.RegularWeight.Families.Patching.KonigLemma
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements

noncomputable section
namespace ChangeOfWeight
namespace GaloisRingLocalization
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {ex : Fin k → ℕ}
  {Q : ℕ → TaylorWilesPrimes q} {Dn : ℕ → Set G} {A' : CompleteNoetherianLocalAlgebra E} {Δ Tp : Type} [Monoid Δ] [One Tp] {Wt : Type}
  {V : Wt → ProfiniteCoefficientModule A'.R Δ} {J : Wt → Ideal D.R₀.R} {Ref : Wt → Pt D.R₀ → (Tp → Ql l) → Prop}
  {x₀ : (ℕ → G) → Ql l} {r : ℕ} (W : OneParameterSetting E m q k D U ex Q Dn A'.R Δ Tp Wt V J Ref x₀ r)

theorem αUnit : IsUnit (W.α ((l : ℕ) : W.PP)) := by
  rw [map_natCast]
  have h := IsLocalization.Away.algebraMap_isUnit (S := W.𝒜.𝔇.Tr l) ((l : ℕ) : ∀ n, W.𝒜.𝔇.H n)
  simpa using h
def αT : W.TT →+* W.𝒜.𝔇.Tr l := IsLocalization.Away.lift ((l : ℕ) : W.PP) (αUnit W)
def βT : W.TT →+* W.𝓔l :=
  IsLocalization.Away.lift ((l : ℕ) : W.PP) (g := (algebraMap W.𝓔.R W.𝓔l).comp W.β) (by
    simpa using IsLocalization.Away.algebraMap_isUnit (S := W.𝓔l) ((l : ℕ) : W.𝓔.R))
def pe (ξ : OPt W.𝓔) : W.𝓔l →+* Ql l :=
  IsLocalization.Away.lift ((l : ℕ) : W.𝓔.R) (g := (OPt.pt ξ : W.𝓔.R →+* Ql l)) (by
    rw [map_natCast]; exact isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Fact.out : l.Prime).ne_zero))
def constantInLocalization (x : A'.R) : W.TT := algebraMap W.PP W.TT (MvPolynomial.C x)
def ep (s : Fin 2) : Fin r → A'.R := if s = 0 then W.L.e₀ else W.L.e₁
def pre (a : Fin r → A'.R) (t : ℕ) (h : t ≤ r) : Fin t → A'.R := fun i => a ⟨i, lt_of_lt_of_le i.2 h⟩
def StageModule (s : Fin 2) (t : ℕ) : ProfiniteCoefficientModule A'.R Δ := if h : t ≤ r then W.L.Dp t (pre (ep W s) t h) else W.L.Dp 0 Fin.elim0
def xk (s : Fin 2) (t : ℕ) : W.TT := if h : t < r then constantInLocalization W (W.L.σ ⟨t, h⟩ - ep W s ⟨t, h⟩) else 0
def StageGaloisIdeal (s : Fin 2) (t : ℕ) : Ideal W.𝓔l :=
  ((W.J₁ ⊔ Ideal.span {x | ∃ i : Fin r, (i : ℕ) < t ∧ x = W.σR i - algebraMap (OE E) W.Rt.R (W.dg s (W.σR i))}).map
    W.f').map (algebraMap W.𝓔.R W.𝓔l)
def IsRestrictScalarsDeltaFunctor (𝒦' : DeltaFunctor W.TT (ProfiniteCoefficientModule A'.R Δ)) : Prop :=
  𝒦'.D = W.𝒜.𝒦.D ∧ (∀ a b c, 𝒦'.Ses a b c ↔ W.𝒜.𝒦.Ses a b c) ∧
    (∀ x a c, W.𝒜.𝒦.SesX (αT W x) a c → 𝒦'.SesX x a c) ∧
    ∀ j a, ∃ e : 𝒦'.K j a ≃+ W.𝒜.𝒦.K j a, ∀ (t : W.TT) v, e (t • v) = αT W t • e v

abbrev WeightStageHypotheses (δ : ℕ) (c₀ : G) (hc : ∀ g ∈ Gal D.L, c₀ * g * c₀⁻¹ ∈ Gal D.L) (a : (ℕ → G) → OE E) (ε₀ : ℝ) : Prop :=
  W.Hyp δ c₀ hc a ε₀
end GaloisRingLocalization

namespace T
def CsFin : Prop := ∀ {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {ex : Fin k → ℕ}
  {Q : ℕ → TaylorWilesPrimes q} {Dn : ℕ → Set G} {A' : CompleteNoetherianLocalAlgebra E} {Δ Tp : Type} [Monoid Δ] [One Tp] {Wt : Type}
  {V : Wt → ProfiniteCoefficientModule A'.R Δ} {J : Wt → Ideal D.R₀.R} {Ref : Wt → Pt D.R₀ → (Tp → Ql l) → Prop}
  {x₀ : (ℕ → G) → Ql l} {r : ℕ} (W : OneParameterSetting E m q k D U ex Q Dn A'.R Δ Tp Wt V J Ref x₀ r) (δ : ℕ) (c₀ : G) (hc : ∀ g ∈ Gal D.L, c₀ * g * c₀⁻¹ ∈ Gal D.L) (a : (ℕ → G) → OE E) (ε₀ : ℝ) (𝒦' : DeltaFunctor W.TT (ProfiniteCoefficientModule A'.R Δ)), GaloisRingLocalization.WeightStageHypotheses W δ c₀ hc a ε₀ → GaloisRingLocalization.IsRestrictScalarsDeltaFunctor W 𝒦' → DimCatC → DimLoc → DResLen →
  ∀ (s : Fin 2) (t : ℕ), t < r → ∃ I : Ideal W.TT, IsFiniteKilledBy 𝒦' I (GaloisRingLocalization.StageModule W s t) ∧ IsFiniteKilledBy 𝒦' I (GaloisRingLocalization.StageModule W s (t + 1)) ∧
    DimensionFormulaAlongPrimes I (GaloisRingLocalization.xk W s t)
def StageShortExactSequence : Prop := ∀ {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {ex : Fin k → ℕ}
  {Q : ℕ → TaylorWilesPrimes q} {Dn : ℕ → Set G} {A' : CompleteNoetherianLocalAlgebra E} {Δ Tp : Type} [Monoid Δ] [One Tp] {Wt : Type}
  {V : Wt → ProfiniteCoefficientModule A'.R Δ} {J : Wt → Ideal D.R₀.R} {Ref : Wt → Pt D.R₀ → (Tp → Ql l) → Prop}
  {x₀ : (ℕ → G) → Ql l} {r : ℕ} (W : OneParameterSetting E m q k D U ex Q Dn A'.R Δ Tp Wt V J Ref x₀ r) (δ : ℕ) (c₀ : G) (hc : ∀ g ∈ Gal D.L, c₀ * g * c₀⁻¹ ∈ Gal D.L) (a : (ℕ → G) → OE E) (ε₀ : ℝ) (𝒦' : DeltaFunctor W.TT (ProfiniteCoefficientModule A'.R Δ)), GaloisRingLocalization.WeightStageHypotheses W δ c₀ hc a ε₀ → GaloisRingLocalization.IsRestrictScalarsDeltaFunctor W 𝒦' →
  ∀ (s : Fin 2) (t : ℕ), t < r → 𝒦'.SesX (GaloisRingLocalization.xk W s t) (GaloisRingLocalization.StageModule W s t) (GaloisRingLocalization.StageModule W s (t + 1)) ∧
    Kills 𝒦' (GaloisRingLocalization.xk W s t) (GaloisRingLocalization.StageModule W s (t + 1))
def CsPar : Prop := ∀ {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {ex : Fin k → ℕ}
  {Q : ℕ → TaylorWilesPrimes q} {Dn : ℕ → Set G} {A' : CompleteNoetherianLocalAlgebra E} {Δ Tp : Type} [Monoid Δ] [One Tp] {Wt : Type}
  {V : Wt → ProfiniteCoefficientModule A'.R Δ} {J : Wt → Ideal D.R₀.R} {Ref : Wt → Pt D.R₀ → (Tp → Ql l) → Prop}
  {x₀ : (ℕ → G) → Ql l} {r : ℕ} (W : OneParameterSetting E m q k D U ex Q Dn A'.R Δ Tp Wt V J Ref x₀ r) (δ : ℕ) (c₀ : G) (hc : ∀ g ∈ Gal D.L, c₀ * g * c₀⁻¹ ∈ Gal D.L) (a : (ℕ → G) → OE E) (ε₀ : ℝ) (𝒦' : DeltaFunctor W.TT (ProfiniteCoefficientModule A'.R Δ)), GaloisRingLocalization.WeightStageHypotheses W δ c₀ hc a ε₀ → GaloisRingLocalization.IsRestrictScalarsDeltaFunctor W 𝒦' →
  ∀ (s : Fin 2) (c' : ℕ) (ξ : OPt W.𝓔) (t : ℕ), ξ ∈ W.DiagonalGaloisPoints s c' → t < r → GaloisRingLocalization.pe W ξ (GaloisRingLocalization.βT W (GaloisRingLocalization.xk W s t)) = 0
def CsClAt : Prop := ∀ {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {ex : Fin k → ℕ}
  {Q : ℕ → TaylorWilesPrimes q} {Dn : ℕ → Set G} {A' : CompleteNoetherianLocalAlgebra E} {Δ Tp : Type} [Monoid Δ] [One Tp] {Wt : Type}
  {V : Wt → ProfiniteCoefficientModule A'.R Δ} {J : Wt → Ideal D.R₀.R} {Ref : Wt → Pt D.R₀ → (Tp → Ql l) → Prop}
  {x₀ : (ℕ → G) → Ql l} {r : ℕ} (W : OneParameterSetting E m q k D U ex Q Dn A'.R Δ Tp Wt V J Ref x₀ r) (δ : ℕ) (c₀ : G) (hc : ∀ g ∈ Gal D.L, c₀ * g * c₀⁻¹ ∈ Gal D.L) (a : (ℕ → G) → OE E) (ε₀ : ℝ) (𝒦' : DeltaFunctor W.TT (ProfiniteCoefficientModule A'.R Δ)), GaloisRingLocalization.WeightStageHypotheses W δ c₀ hc a ε₀ → GaloisRingLocalization.IsRestrictScalarsDeltaFunctor W 𝒦' → GenVan → DResLen →
  ∀ (s : Fin 2) (c' : ℕ) (ξ : OPt W.𝓔), W.c - W.b ≤ c' → ξ ∈ W.DiagonalGaloisPoints s c' →
    ClAt 𝒦' (GaloisRingLocalization.StageModule W s r) (if s = 0 then W.L.V₀ else W.L.V₁) (RingHom.ker ((GaloisRingLocalization.pe W ξ).comp (GaloisRingLocalization.βT W)))
def CsStart : Prop := ∀ {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {ex : Fin k → ℕ}
  {Q : ℕ → TaylorWilesPrimes q} {Dn : ℕ → Set G} {A' : CompleteNoetherianLocalAlgebra E} {Δ Tp : Type} [Monoid Δ] [One Tp] {Wt : Type}
  {V : Wt → ProfiniteCoefficientModule A'.R Δ} {J : Wt → Ideal D.R₀.R} {Ref : Wt → Pt D.R₀ → (Tp → Ql l) → Prop}
  {x₀ : (ℕ → G) → Ql l} {r : ℕ} (W : OneParameterSetting E m q k D U ex Q Dn A'.R Δ Tp Wt V J Ref x₀ r) (δ : ℕ) (c₀ : G) (hc : ∀ g ∈ Gal D.L, c₀ * g * c₀⁻¹ ∈ Gal D.L) (a : (ℕ → G) → OE E) (ε₀ : ℝ) (𝒦' : DeltaFunctor W.TT (ProfiniteCoefficientModule A'.R Δ)), GaloisRingLocalization.WeightStageHypotheses W δ c₀ hc a ε₀ → GaloisRingLocalization.IsRestrictScalarsDeltaFunctor W 𝒦' → DResLen → ∀ (z₀ : W.𝒜.𝔇.Tr l →+* Ql l) (ξ : OPt W.𝓔), ξ ∈ W.DiagonalGaloisPoints 0 W.c →
  W.HeckeGaloisLinked z₀ (OPt.pt ξ) → Good W.𝒜.𝒦 W.L.V₀ (RingHom.ker z₀) δ → Good 𝒦' W.L.V₀ (RingHom.ker ((GaloisRingLocalization.pe W ξ).comp (GaloisRingLocalization.βT W))) δ
def CsBack : Prop := ∀ {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {ex : Fin k → ℕ}
  {Q : ℕ → TaylorWilesPrimes q} {Dn : ℕ → Set G} {A' : CompleteNoetherianLocalAlgebra E} {Δ Tp : Type} [Monoid Δ] [One Tp] {Wt : Type}
  {V : Wt → ProfiniteCoefficientModule A'.R Δ} {J : Wt → Ideal D.R₀.R} {Ref : Wt → Pt D.R₀ → (Tp → Ql l) → Prop}
  {x₀ : (ℕ → G) → Ql l} {r : ℕ} (W : OneParameterSetting E m q k D U ex Q Dn A'.R Δ Tp Wt V J Ref x₀ r) (δ : ℕ) (c₀ : G) (hc : ∀ g ∈ Gal D.L, c₀ * g * c₀⁻¹ ∈ Gal D.L) (a : (ℕ → G) → OE E) (ε₀ : ℝ) (𝒦' : DeltaFunctor W.TT (ProfiniteCoefficientModule A'.R Δ)), GaloisRingLocalization.WeightStageHypotheses W δ c₀ hc a ε₀ → GaloisRingLocalization.IsRestrictScalarsDeltaFunctor W 𝒦' → DResLen → ∀ (ξ : OPt W.𝓔), ξ ∈ W.DiagonalGaloisPoints 1 (W.c - W.b) →
  Good 𝒦' W.L.V₁ (RingHom.ker ((GaloisRingLocalization.pe W ξ).comp (GaloisRingLocalization.βT W))) δ → ∃ z₁ : W.𝒜.𝔇.Tr l →+* Ql l, W.HeckeGaloisLinked z₁ (OPt.pt ξ) ∧ Good W.𝒜.𝒦 W.L.V₁ (RingHom.ker z₁) δ
def StageFamilyPrimeProperty : Prop := ∀ {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {ex : Fin k → ℕ}
  {Q : ℕ → TaylorWilesPrimes q} {Dn : ℕ → Set G} {A' : CompleteNoetherianLocalAlgebra E} {Δ Tp : Type} [Monoid Δ] [One Tp] {Wt : Type}
  {V : Wt → ProfiniteCoefficientModule A'.R Δ} {J : Wt → Ideal D.R₀.R} {Ref : Wt → Pt D.R₀ → (Tp → Ql l) → Prop}
  {x₀ : (ℕ → G) → Ql l} {r : ℕ} (W : OneParameterSetting E m q k D U ex Q Dn A'.R Δ Tp Wt V J Ref x₀ r) (δ : ℕ) (c₀ : G) (hc : ∀ g ∈ Gal D.L, c₀ * g * c₀⁻¹ ∈ Gal D.L) (a : (ℕ → G) → OE E) (ε₀ : ℝ) (𝒦' : DeltaFunctor W.TT (ProfiniteCoefficientModule A'.R Δ)), GaloisRingLocalization.WeightStageHypotheses W δ c₀ hc a ε₀ → GaloisRingLocalization.IsRestrictScalarsDeltaFunctor W 𝒦' → 
  ∀ (s : Fin 2) (ξ : OPt W.𝓔) (t : ℕ), ξ ∈ W.DiagonalGaloisPoints s (if s = 0 then W.c else W.c - W.b) → t < r →
  ∀ (P : Ideal W.TT) (_ : P.IsPrime), P ≤ RingHom.ker ((GaloisRingLocalization.pe W ξ).comp (GaloisRingLocalization.βT W)) → GaloisRingLocalization.xk W s t ∉ P →
    𝒦'.Fin P (GaloisRingLocalization.StageModule W s t) → 𝒦'.chi P (GaloisRingLocalization.StageModule W s t) ≠ 0 →
    ((δ + (r - t) : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (W.TT ⧸ P) →
    ∃ (𝔮 : Ideal W.𝓔l) (_ : 𝔮.IsPrime), GaloisRingLocalization.StageGaloisIdeal W s t ≤ 𝔮 ∧ 𝔮.comap (GaloisRingLocalization.βT W) = P ∧
      𝔮 ≤ RingHom.ker (GaloisRingLocalization.pe W ξ) ∧ ((δ + (r - t) + W.fr : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (W.𝓔l ⧸ 𝔮)
def CsFibEnd : Prop := ∀ {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {ex : Fin k → ℕ}
  {Q : ℕ → TaylorWilesPrimes q} {Dn : ℕ → Set G} {A' : CompleteNoetherianLocalAlgebra E} {Δ Tp : Type} [Monoid Δ] [One Tp] {Wt : Type}
  {V : Wt → ProfiniteCoefficientModule A'.R Δ} {J : Wt → Ideal D.R₀.R} {Ref : Wt → Pt D.R₀ → (Tp → Ql l) → Prop}
  {x₀ : (ℕ → G) → Ql l} {r : ℕ} (W : OneParameterSetting E m q k D U ex Q Dn A'.R Δ Tp Wt V J Ref x₀ r) (δ : ℕ) (c₀ : G) (hc : ∀ g ∈ Gal D.L, c₀ * g * c₀⁻¹ ∈ Gal D.L) (a : (ℕ → G) → OE E) (ε₀ : ℝ) (𝒦' : DeltaFunctor W.TT (ProfiniteCoefficientModule A'.R Δ)), GaloisRingLocalization.WeightStageHypotheses W δ c₀ hc a ε₀ → GaloisRingLocalization.IsRestrictScalarsDeltaFunctor W 𝒦' → GenVan → DResLen →
  ∀ (s : Fin 2) (c' : ℕ) (ξ : OPt W.𝓔), W.c - W.b ≤ c' → ξ ∈ W.DiagonalGaloisPoints s c' →
  ∀ (P : Ideal W.TT) (_ : P.IsPrime), P ≤ RingHom.ker ((GaloisRingLocalization.pe W ξ).comp (GaloisRingLocalization.βT W)) →
    𝒦'.Sup P (GaloisRingLocalization.StageModule W s r) → ringKrullDim (W.TT ⧸ P) ≤ (δ : WithBot ℕ∞)
def CsFibre : Prop := ∀ {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {ex : Fin k → ℕ}
  {Q : ℕ → TaylorWilesPrimes q} {Dn : ℕ → Set G} {A' : CompleteNoetherianLocalAlgebra E} {Δ Tp : Type} [Monoid Δ] [One Tp] {Wt : Type}
  {V : Wt → ProfiniteCoefficientModule A'.R Δ} {J : Wt → Ideal D.R₀.R} {Ref : Wt → Pt D.R₀ → (Tp → Ql l) → Prop}
  {x₀ : (ℕ → G) → Ql l} {r : ℕ} (W : OneParameterSetting E m q k D U ex Q Dn A'.R Δ Tp Wt V J Ref x₀ r) (δ : ℕ) (c₀ : G) (hc : ∀ g ∈ Gal D.L, c₀ * g * c₀⁻¹ ∈ Gal D.L) (a : (ℕ → G) → OE E) (ε₀ : ℝ) (𝒦' : DeltaFunctor W.TT (ProfiniteCoefficientModule A'.R Δ)), GaloisRingLocalization.WeightStageHypotheses W δ c₀ hc a ε₀ → GaloisRingLocalization.IsRestrictScalarsDeltaFunctor W 𝒦' → DimCatC → DimLoc → DResLen → GenVan →
  ∀ (s : Fin 2) (c' : ℕ) (ξ : OPt W.𝓔) (t : ℕ), W.c - W.b ≤ c' → ξ ∈ W.DiagonalGaloisPoints s c' → t < r →
  ∀ (P : Ideal W.TT) (_ : P.IsPrime), P ≤ RingHom.ker ((GaloisRingLocalization.pe W ξ).comp (GaloisRingLocalization.βT W)) → GaloisRingLocalization.xk W s t ∈ P →
    𝒦'.Sup P (GaloisRingLocalization.StageModule W s (t + 1)) → ringKrullDim (W.TT ⧸ P) ≤ ((δ + (r - (t + 1)) : ℕ) : WithBot ℕ∞)
def CsCut : Prop := ∀ (T : Type) [CommRing T] (Ob : Type 1) (𝒦 : DeltaFunctor T Ob) (I : Ideal T) (D Dx : Ob) (x : T)
  (P : Ideal T) [P.IsPrime], IsFiniteKilledBy 𝒦 I D → 𝒦.SesX x D Dx → x ∈ P → 𝒦.Sup P D → 𝒦.Sup P Dx
def CsEng : Prop := ∀ {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {ex : Fin k → ℕ}
  {Q : ℕ → TaylorWilesPrimes q} {Dn : ℕ → Set G} {A' : CompleteNoetherianLocalAlgebra E} {Δ Tp : Type} [Monoid Δ] [One Tp] {Wt : Type}
  {V : Wt → ProfiniteCoefficientModule A'.R Δ} {J : Wt → Ideal D.R₀.R} {Ref : Wt → Pt D.R₀ → (Tp → Ql l) → Prop}
  {x₀ : (ℕ → G) → Ql l} {r : ℕ} (W : OneParameterSetting E m q k D U ex Q Dn A'.R Δ Tp Wt V J Ref x₀ r), PathPropagationExists → DimLoc → W.Ok → ∀ (ξ : OPt W.𝓔), ξ ∈ W.DiagonalGaloisPoints 0 W.c →
  ∀ (𝔮 : Ideal W.𝓔l) (_ : 𝔮.IsPrime), GaloisRingLocalization.StageGaloisIdeal W 0 0 ≤ 𝔮 → 𝔮 ≤ RingHom.ker (GaloisRingLocalization.pe W ξ) →
    ((W.dT + r + W.G₀ : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (W.𝓔l ⧸ 𝔮) →
    ∃ ξ₁ ∈ W.DiagonalGaloisPoints 1 (W.c - W.b), 𝔮 ≤ RingHom.ker (GaloisRingLocalization.pe W ξ₁)
def CsUniq : Prop := ∀ {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {ex : Fin k → ℕ}
  {Q : ℕ → TaylorWilesPrimes q} {Dn : ℕ → Set G} {A' : CompleteNoetherianLocalAlgebra E} {Δ Tp : Type} [Monoid Δ] [One Tp] {Wt : Type}
  {V : Wt → ProfiniteCoefficientModule A'.R Δ} {J : Wt → Ideal D.R₀.R} {Ref : Wt → Pt D.R₀ → (Tp → Ql l) → Prop}
  {x₀ : (ℕ → G) → Ql l} {r : ℕ} (W : OneParameterSetting E m q k D U ex Q Dn A'.R Δ Tp Wt V J Ref x₀ r), BigPrimeUniqueness → DimLoc → W.Ok → ∀ (ξ : OPt W.𝓔) (t : ℕ), ξ ∈ W.DiagonalGaloisPoints 1 (W.c - W.b) → t ≤ r →
  ∀ (𝔮 𝔮' : Ideal W.𝓔l) (_ : 𝔮.IsPrime) (_ : 𝔮'.IsPrime), GaloisRingLocalization.StageGaloisIdeal W 1 t ≤ 𝔮 → GaloisRingLocalization.StageGaloisIdeal W 1 t ≤ 𝔮' →
    𝔮 ≤ RingHom.ker (GaloisRingLocalization.pe W ξ) → 𝔮' ≤ RingHom.ker (GaloisRingLocalization.pe W ξ) →
    ((W.dT + (r - t) + W.G₀ : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (W.𝓔l ⧸ 𝔮) →
    ((W.dT + (r - t) + W.G₀ : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (W.𝓔l ⧸ 𝔮') → 𝔮 = 𝔮'
def CsDimF : Prop := ∀ {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {ex : Fin k → ℕ}
  {Q : ℕ → TaylorWilesPrimes q} {Dn : ℕ → Set G} {A' : CompleteNoetherianLocalAlgebra E} {Δ Tp : Type} [Monoid Δ] [One Tp] {Wt : Type}
  {V : Wt → ProfiniteCoefficientModule A'.R Δ} {J : Wt → Ideal D.R₀.R} {Ref : Wt → Pt D.R₀ → (Tp → Ql l) → Prop}
  {x₀ : (ℕ → G) → Ql l} {r : ℕ} (W : OneParameterSetting E m q k D U ex Q Dn A'.R Δ Tp Wt V J Ref x₀ r), PrimeDimensionBound₂ → DimLoc → W.Ok → ∀ (ξ : OPt W.𝓔) (t : ℕ), ξ ∈ W.DiagonalGaloisPoints 1 (W.c - W.b) → t < r →
  ∀ (𝔮 : Ideal W.𝓔l) (_ : 𝔮.IsPrime), GaloisRingLocalization.StageGaloisIdeal W 1 (t + 1) ≤ 𝔮 → 𝔮 ≤ RingHom.ker (GaloisRingLocalization.pe W ξ) →
    ringKrullDim (W.𝓔l ⧸ 𝔮) ≤ ((W.dT + (r - (t + 1)) + W.G₀ : ℕ) : WithBot ℕ∞)
end T
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements

noncomputable section
namespace ChangeOfWeight
namespace GaloisRingLocalization
section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {ex : Fin k → ℕ}
  {Q : ℕ → TaylorWilesPrimes q} {Dn : ℕ → Set G} {A' : CompleteNoetherianLocalAlgebra E} {Δ Tp : Type} [Monoid Δ] [One Tp] {Wt : Type}
  {V : Wt → ProfiniteCoefficientModule A'.R Δ} {J : Wt → Ideal D.R₀.R} {Ref : Wt → Pt D.R₀ → (Tp → Ql l) → Prop}
  {x₀ : (ℕ → G) → Ql l} {r : ℕ} (W : OneParameterSetting E m q k D U ex Q Dn A'.R Δ Tp Wt V J Ref x₀ r)

theorem localizedAlpha_coeff_eq_alg (x : A'.R) : αT W (constantInLocalization W x) = W.𝒜.𝔇.alg l x := by
  unfold αT constantInLocalization
  rw [IsLocalization.Away.lift, IsLocalization.lift_eq]
  simp [OneParameterSetting.α]

theorem βT_alg (p : W.PP) : βT W (algebraMap W.PP W.TT p) = algebraMap W.𝓔.R W.𝓔l (W.β p) := by
  unfold βT
  rw [IsLocalization.Away.lift, IsLocalization.lift_eq]
  rfl

theorem localizedPoint_algebraMap (ξ : OPt W.𝓔) (y : W.𝓔.R) : pe W ξ (algebraMap W.𝓔.R W.𝓔l y) = OPt.pt ξ y := by
  unfold pe
  rw [IsLocalization.Away.lift, IsLocalization.lift_eq]
  rfl

theorem pre_adm (s : Fin 2) (t : ℕ) (h : t ≤ r) : ∀ i, pre (ep W s) t h i ∈ W.L.Adm := by
  intro i
  unfold pre ep
  split_ifs
  exacts [W.L.adm₀ _, W.L.adm₁ _]
end
end GaloisRingLocalization

theorem stageShortExactSequence_holds : T.StageShortExactSequence := by
  intro l _ E m q k D U ex Q Dn A' Δ Tp _ _ Wt V J Ref x₀ r W δ c₀ hc a ε₀ 𝒦' C hR s t ht
  have hf := W.L.fibR t ht (GaloisRingLocalization.pre (GaloisRingLocalization.ep W s) (t + 1) (Nat.succ_le_of_lt ht))
    (GaloisRingLocalization.pre_adm W s (t + 1) (Nat.succ_le_of_lt ht))
  obtain ⟨h1, h2⟩ := C.mul _ _ _ hf
  simp only [GaloisRingLocalization.StageModule, GaloisRingLocalization.xk, dif_pos ht, dif_pos ht.le, dif_pos (Nat.succ_le_of_lt ht)]
  refine ⟨hR.2.2.1 _ _ _ (by rw [GaloisRingLocalization.localizedAlpha_coeff_eq_alg]; exact h1), ?_⟩
  intro j v
  obtain ⟨e, he⟩ := hR.2.2.2 j (W.L.Dp (t + 1) (GaloisRingLocalization.pre (GaloisRingLocalization.ep W s) (t + 1) (Nat.succ_le_of_lt ht)))
  apply e.injective
  rw [he, GaloisRingLocalization.localizedAlpha_coeff_eq_alg, map_zero]
  exact h2 j (e v)

theorem csParHolds : T.CsPar := by
  intro l _ E m q k D U ex Q Dn A' Δ Tp _ _ Wt V J Ref x₀ r W δ c₀ hc a ε₀ 𝒦' C hR s c' ξ t hξ ht
  simp only [GaloisRingLocalization.xk, dif_pos ht, GaloisRingLocalization.constantInLocalization, GaloisRingLocalization.βT_alg, GaloisRingLocalization.localizedPoint_algebraMap]
  have hσ := C.ok.aσ ⟨t, ht⟩
  have he := C.ok.ae s ⟨t, ht⟩
  have hd := hξ.1
  simp only [OneParameterSetting.β, MvPolynomial.eval₂Hom_C, map_sub, hσ]
  have he' : W.aE (GaloisRingLocalization.ep W s ⟨t, ht⟩) = algebraMap (OE E) W.𝓔.R (W.dg s (W.σR ⟨t, ht⟩)) := by
    rw [← he]; unfold GaloisRingLocalization.ep; split_ifs <;> rfl
  rw [he']
  have h3 : ξ (W.f' (W.σR ⟨t, ht⟩)) = W.dg s (W.σR ⟨t, ht⟩) := by rw [← hd]; rfl
  simp [OPt.pt, h3]

theorem csCutHolds : T.CsCut := fun _ _ _ 𝒦 I D Dx x P _ hI hs hx hsup => GaloisRingLocalization.cut_sup 𝒦 I D Dx x P hI hs hx hsup

theorem csFibreOf (hFE : T.CsFibEnd) (hFin : T.CsFin) : T.CsFibre := by
  intro l _ E m q k D U ex Q Dn A' Δ Tp _ _ Wt V J Ref x₀ r W δ c₀ hc a ε₀ 𝒦' C hR hDC hDL hDRL hGV
    s c' ξ t hc' hξ ht P hP hPm hx hs
  have hm : (RingHom.ker ((GaloisRingLocalization.pe W ξ).comp (GaloisRingLocalization.βT W))).IsPrime := RingHom.ker_isPrime _
  exact GaloisRingLocalization.fibre_down 𝒦' (GaloisRingLocalization.StageModule W s) (GaloisRingLocalization.xk W s) (RingHom.ker ((GaloisRingLocalization.pe W ξ).comp (GaloisRingLocalization.βT W))) r δ
    (fun t ht => hFin W δ c₀ hc a ε₀ 𝒦' C hR hDC hDL hDRL s t ht)
    (fun t ht => (stageShortExactSequence_holds W δ c₀ hc a ε₀ 𝒦' C hR s t ht).1)
    (fun t ht => by rw [RingHom.mem_ker]; exact csParHolds W δ c₀ hc a ε₀ 𝒦' C hR s c' ξ t hξ ht)
    (fun _ P hP hPm _ hs => hFE W δ c₀ hc a ε₀ 𝒦' C hR hGV hDRL s c' ξ hc' hξ P hP hPm hs)
    t ht P hP hPm hx hs
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements

noncomputable section
namespace ChangeOfWeight
namespace GaloisRingLocalization
section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {ex : Fin k → ℕ}
  {Q : ℕ → TaylorWilesPrimes q} {Dn : ℕ → Set G} {A' : CompleteNoetherianLocalAlgebra E} {Δ Tp : Type} [Monoid Δ] [One Tp] {Wt : Type}
  {V : Wt → ProfiniteCoefficientModule A'.R Δ} {J : Wt → Ideal D.R₀.R} {Ref : Wt → Pt D.R₀ → (Tp → Ql l) → Prop}
  {x₀ : (ℕ → G) → Ql l} {r : ℕ} (W : OneParameterSetting E m q k D U ex Q Dn A'.R Δ Tp Wt V J Ref x₀ r)

theorem lUnitA : IsUnit (((algebraMap W.PP W.TT).comp MvPolynomial.C) ((l : ℕ) : A'.R)) := by
  rw [map_natCast]
  have h := IsLocalization.Away.algebraMap_isUnit (S := W.TT) ((l : ℕ) : W.PP)
  simpa using h
def ψA : Localization.Away ((l : ℕ) : A'.R) →+* W.TT := IsLocalization.Away.lift ((l : ℕ) : A'.R) (lUnitA W)

theorem ψA_alg (a : A'.R) : ψA W (algebraMap A'.R _ a) = constantInLocalization W a := by
  unfold ψA constantInLocalization
  rw [IsLocalization.Away.lift, IsLocalization.lift_eq]
  rfl
end
end GaloisRingLocalization

theorem csFinHolds : T.CsFin := by
  intro l _ E m q k D U ex Q Dn A' Δ Tp _ _ Wt V J Ref x₀ r W δ c₀ hc a ε₀ 𝒦' C hR hDC hDL hDRL s t ht
  classical
  have hRn : IsNoetherianRing (Localization.Away ((l : ℕ) : A'.R)) :=
    IsLocalization.isNoetherianRing (Submonoid.powers ((l : ℕ) : A'.R)) _ inferInstance
  letI : Algebra (Localization.Away ((l : ℕ) : A'.R)) W.TT := (GaloisRingLocalization.ψA W).toAlgebra
  letI mR : ∀ j a, Module (Localization.Away ((l : ℕ) : A'.R)) (𝒦'.K j a) :=
    fun j a => Module.compHom _ (GaloisRingLocalization.ψA W)
  haveI tR : ∀ j a, IsScalarTower (Localization.Away ((l : ℕ) : A'.R)) W.TT (𝒦'.K j a) :=
    fun j a => ⟨fun r x v => mul_smul (GaloisRingLocalization.ψA W r) x v⟩
  have hfinK : ∀ (u : ℕ) (hu : u ≤ r) j,
      Module.Finite (Localization.Away ((l : ℕ) : A'.R)) (𝒦'.K j (W.L.Dp u (GaloisRingLocalization.pre (GaloisRingLocalization.ep W s) u hu))) := by
    intro u hu j
    obtain ⟨sF, hsF⟩ := C.finA _ (W.L.finD u _ (GaloisRingLocalization.pre_adm W s u hu)) j
    obtain ⟨e, he⟩ := hR.2.2.2 j (W.L.Dp u (GaloisRingLocalization.pre (GaloisRingLocalization.ep W s) u hu))
    refine ⟨⟨sF.image e.symm, ?_⟩⟩
    rw [eq_top_iff]
    intro v _
    obtain ⟨N, c, hcN⟩ := hsF (e v)
    have key : (algebraMap A'.R (Localization.Away ((l : ℕ) : A'.R)) (((l : ℕ) : A'.R) ^ N)) • v ∈
        Submodule.span (Localization.Away ((l : ℕ) : A'.R)) (↑(sF.image e.symm) : Set (𝒦'.K j _)) := by
      have h1 : (algebraMap A'.R (Localization.Away ((l : ℕ) : A'.R)) (((l : ℕ) : A'.R) ^ N)) • v =
          ∑ y ∈ sF, (algebraMap A'.R (Localization.Away ((l : ℕ) : A'.R)) (c y)) • e.symm y := by
        apply e.injective
        show e (GaloisRingLocalization.ψA W (algebraMap A'.R _ (((l : ℕ) : A'.R) ^ N)) • v) =
          e (∑ y ∈ sF, GaloisRingLocalization.ψA W (algebraMap A'.R _ (c y)) • e.symm y)
        rw [map_sum, he]
        simp only [he, GaloisRingLocalization.ψA_alg, GaloisRingLocalization.localizedAlpha_coeff_eq_alg, AddEquiv.apply_symm_apply, map_pow, map_natCast]
        exact hcN
      rw [h1]
      exact Submodule.sum_mem _ (fun y hy => Submodule.smul_mem _ _
        (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy))))
    have hu' : IsUnit (algebraMap A'.R (Localization.Away ((l : ℕ) : A'.R)) (((l : ℕ) : A'.R) ^ N)) := by
      rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit _).pow N
    obtain ⟨w, hw⟩ := hu'
    rw [← hw] at key
    have h2 := Submodule.smul_mem _ ((w⁻¹ : (Localization.Away ((l : ℕ) : A'.R))ˣ) : Localization.Away ((l : ℕ) : A'.R)) key
    rwa [← mul_smul, Units.inv_mul, one_smul] at h2
  have hD1 : GaloisRingLocalization.StageModule W s t = W.L.Dp t (GaloisRingLocalization.pre (GaloisRingLocalization.ep W s) t ht.le) := by rw [GaloisRingLocalization.StageModule, dif_pos ht.le]
  have hD2 : GaloisRingLocalization.StageModule W s (t + 1) = W.L.Dp (t + 1) (GaloisRingLocalization.pre (GaloisRingLocalization.ep W s) (t + 1) (Nat.succ_le_of_lt ht)) := by
    rw [GaloisRingLocalization.StageModule, dif_pos (Nat.succ_le_of_lt ht)]
  have hf1 : ∀ j, Module.Finite (Localization.Away ((l : ℕ) : A'.R)) (𝒦'.K j (GaloisRingLocalization.StageModule W s t)) := by
    intro j; rw [hD1]; exact hfinK t ht.le j
  have hf2 : ∀ j, Module.Finite (Localization.Away ((l : ℕ) : A'.R)) (𝒦'.K j (GaloisRingLocalization.StageModule W s (t + 1))) := by
    intro j; rw [hD2]; exact hfinK (t + 1) (Nat.succ_le_of_lt ht) j
  have := hf1
  have := hf2
  let Pm := (∀ j : Fin (𝒦'.D + 1), 𝒦'.K j (GaloisRingLocalization.StageModule W s t)) × (∀ j : Fin (𝒦'.D + 1), 𝒦'.K j (GaloisRingLocalization.StageModule W s (t + 1)))
  have hfinQ : Module.Finite (Localization.Away ((l : ℕ) : A'.R)) (W.TT ⧸ Module.annihilator W.TT Pm) :=
    GaloisRingLocalization.fin_quot_ann (Localization.Away ((l : ℕ) : A'.R)) W.TT Pm
  have hnoeth : IsNoetherianRing (W.TT ⧸ Module.annihilator W.TT Pm) :=
    isNoetherian_of_tower (Localization.Away ((l : ℕ) : A'.R)) inferInstance
  have hk1 : ∀ f ∈ Module.annihilator W.TT Pm, ∀ j (v : 𝒦'.K j (GaloisRingLocalization.StageModule W s t)), f • v = 0 := by
    intro f hf j v
    by_cases hj : j ≤ 𝒦'.D
    · let x : Pm := ((Pi.single (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (𝒦'.D + 1)) v :
          ∀ j : Fin (𝒦'.D + 1), 𝒦'.K j (GaloisRingLocalization.StageModule W s t)), 0)
      have h := (Module.mem_annihilator.mp hf) x
      have h3 : f • v = (f • x).1 ⟨j, Nat.lt_succ_of_le hj⟩ := by
        show f • v = f • (Pi.single (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (𝒦'.D + 1)) v :
          ∀ j : Fin (𝒦'.D + 1), 𝒦'.K j (GaloisRingLocalization.StageModule W s t)) ⟨j, Nat.lt_succ_of_le hj⟩
        rw [Pi.single_eq_same]
      rw [h3, h]; rfl
    · haveI := 𝒦'.top j (GaloisRingLocalization.StageModule W s t) (by omega); exact Subsingleton.elim _ _
  have hk2 : ∀ f ∈ Module.annihilator W.TT Pm, ∀ j (v : 𝒦'.K j (GaloisRingLocalization.StageModule W s (t + 1))), f • v = 0 := by
    intro f hf j v
    by_cases hj : j ≤ 𝒦'.D
    · let x : Pm := (0, (Pi.single (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (𝒦'.D + 1)) v :
          ∀ j : Fin (𝒦'.D + 1), 𝒦'.K j (GaloisRingLocalization.StageModule W s (t + 1))))
      have h := (Module.mem_annihilator.mp hf) x
      have h3 : f • v = (f • x).2 ⟨j, Nat.lt_succ_of_le hj⟩ := by
        show f • v = f • (Pi.single (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (𝒦'.D + 1)) v :
          ∀ j : Fin (𝒦'.D + 1), 𝒦'.K j (GaloisRingLocalization.StageModule W s (t + 1))) ⟨j, Nat.lt_succ_of_le hj⟩
        rw [Pi.single_eq_same]
      rw [h3, h]; rfl
    · haveI := 𝒦'.top j (GaloisRingLocalization.StageModule W s (t + 1)) (by omega); exact Subsingleton.elim _ _
  refine ⟨Module.annihilator W.TT Pm, ⟨hnoeth, fun j => ⟨Module.Finite.of_restrictScalars_finite
      (Localization.Away ((l : ℕ) : A'.R)) W.TT _, fun f hf => hk1 f hf j⟩⟩,
    ⟨hnoeth, fun j => ⟨Module.Finite.of_restrictScalars_finite (Localization.Away ((l : ℕ) : A'.R)) W.TT _,
      fun f hf => hk2 f hf j⟩⟩, ?_⟩
  exact GaloisRingLocalization.catenary_of_module_finite hDC E A' C.ok.fd W.TT (Module.annihilator W.TT Pm) hfinQ (GaloisRingLocalization.xk W s t)
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements

noncomputable section
namespace ChangeOfWeight
namespace LocalizedEulerCharacteristic
section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {ex : Fin k → ℕ}
  {Q : ℕ → TaylorWilesPrimes q} {Dn : ℕ → Set G} {A' : CompleteNoetherianLocalAlgebra E} {Δ Tp : Type} [Monoid Δ] [One Tp] {Wt : Type}
  {V : Wt → ProfiniteCoefficientModule A'.R Δ} {J : Wt → Ideal D.R₀.R} {Ref : Wt → Pt D.R₀ → (Tp → Ql l) → Prop}
  {x₀ : (ℕ → G) → Ql l} {r : ℕ} (W : OneParameterSetting E m q k D U ex Q Dn A'.R Δ Tp Wt V J Ref x₀ r)

theorem localizedAlpha_algebraMap (x : W.PP) : GaloisRingLocalization.αT W (algebraMap W.PP W.TT x) = W.α x :=
  IsLocalization.Away.lift_eq _ _ _

theorem localizedBeta_algebraMap (x : W.PP) : GaloisRingLocalization.βT W (algebraMap W.PP W.TT x) = algebraMap W.𝓔.R W.𝓔l (W.β x) :=
  IsLocalization.Away.lift_eq _ _ _

theorem peAlg (ξ : OPt W.𝓔) (x : W.𝓔.R) : GaloisRingLocalization.pe W ξ (algebraMap W.𝓔.R W.𝓔l x) = OPt.pt ξ x :=
  IsLocalization.Away.lift_eq _ _ _

theorem hecke_eq_of_comp_eq (z : W.𝒜.𝔇.Tr l →+* Ql l) (ξ : OPt W.𝓔)
    (h : z.comp (GaloisRingLocalization.αT W) = (GaloisRingLocalization.pe W ξ).comp (GaloisRingLocalization.βT W)) (x : W.PP) : z (W.α x) = OPt.pt ξ (W.β x) := by
  have := RingHom.congr_fun h (algebraMap W.PP W.TT x)
  simpa [localizedAlpha_algebraMap, localizedBeta_algebraMap, peAlg] using this

theorem linked_of_comp_eq (z : W.𝒜.𝔇.Tr l →+* Ql l) (ξ : OPt W.𝓔)
    (h : z.comp (GaloisRingLocalization.αT W) = (GaloisRingLocalization.pe W ξ).comp (GaloisRingLocalization.βT W)) : W.HeckeGaloisLinked z (OPt.pt ξ) := by
  refine ⟨fun x => ?_, fun s => ?_, fun a => ?_⟩
  · simpa [OneParameterSetting.α, OneParameterSetting.β] using hecke_eq_of_comp_eq W z ξ h (MvPolynomial.X (Sum.inl x))
  · simpa [OneParameterSetting.α, OneParameterSetting.β] using hecke_eq_of_comp_eq W z ξ h (MvPolynomial.X (Sum.inr s))
  · simpa [OneParameterSetting.α, OneParameterSetting.β] using hecke_eq_of_comp_eq W z ξ h (MvPolynomial.C a)

theorem comp_eq_of_linked (z : W.𝒜.𝔇.Tr l →+* Ql l) (ξ : OPt W.𝓔) (h : W.HeckeGaloisLinked z (OPt.pt ξ)) :
    z.comp (GaloisRingLocalization.αT W) = (GaloisRingLocalization.pe W ξ).comp (GaloisRingLocalization.βT W) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers ((l : ℕ) : W.PP))
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [RingHom.coe_comp, Function.comp_apply, localizedAlpha_algebraMap, localizedBeta_algebraMap, peAlg]
    simpa [OneParameterSetting.α, OneParameterSetting.β] using h.2.2 a
  · intro i
    simp only [RingHom.coe_comp, Function.comp_apply, localizedAlpha_algebraMap, localizedBeta_algebraMap, peAlg]
    rcases i with x | s
    · simpa [OneParameterSetting.α, OneParameterSetting.β] using h.1 x
    · simpa [OneParameterSetting.α, OneParameterSetting.β] using h.2.1 s

end
end LocalizedEulerCharacteristic
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements

noncomputable section
namespace ChangeOfWeight
namespace LocalizedEulerCharacteristic

theorem leKer {T T' K : Type} [CommRing T] [CommRing T'] [CommRing K] (f : T' →+* T) (I P : Ideal T)
    (ξ' : Ideal T') (φ : T' →+* K) (z : T →+* K) (hz : z.comp f = φ) (hIz : I ≤ RingHom.ker z)
    (hξ' : ξ' ≤ RingHom.ker φ) (hPa : ∀ a ∈ P, ∃ t ∈ ξ', f t - a ∈ I) : P ≤ RingHom.ker z := by
  intro a ha
  obtain ⟨t, ht, hd⟩ := hPa a ha
  have h1 : z (f t) = 0 := by
    rw [← RingHom.comp_apply, hz]
    exact hξ' ht
  have h2 : z (f t - a) = 0 := hIz hd
  rw [RingHom.mem_ker]
  rw [map_sub, h1, zero_sub, neg_eq_zero] at h2
  exact h2

section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {ex : Fin k → ℕ}
  {Q : ℕ → TaylorWilesPrimes q} {Dn : ℕ → Set G} {A' : CompleteNoetherianLocalAlgebra E} {Δ Tp : Type} [Monoid Δ] [One Tp] {Wt : Type}
  {V : Wt → ProfiniteCoefficientModule A'.R Δ} {J : Wt → Ideal D.R₀.R} {Ref : Wt → Pt D.R₀ → (Tp → Ql l) → Prop}
  {x₀ : (ℕ → G) → Ql l} {r : ℕ} (W : OneParameterSetting E m q k D U ex Q Dn A'.R Δ Tp Wt V J Ref x₀ r)

theorem mk_annihilator_comp_localizedAlpha_surjective (M₁ M₂ : ProfiniteCoefficientModule A'.R Δ)
    (h : ∀ f : W.𝒜.𝔇.Tr l, ∃ (g : W.PP) (n : ℕ),
      (∀ j (v : W.𝒜.𝒦.K j M₁), (((l : ℕ) : W.𝒜.𝔇.Tr l) ^ n * f - W.α g) • v = 0) ∧
      ∀ j (v : W.𝒜.𝒦.K j M₂), (((l : ℕ) : W.𝒜.𝔇.Tr l) ^ n * f - W.α g) • v = 0) :
    Function.Surjective ((Ideal.Quotient.mk (jointAnnihilator W.𝒜.𝒦 M₁ M₂)).comp (GaloisRingLocalization.αT W)) := by
  intro y
  obtain ⟨f0, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨g, n, h1, h2⟩ := h f0
  have hmem : ((l : ℕ) : W.𝒜.𝔇.Tr l) ^ n * f0 - W.α g ∈ jointAnnihilator W.𝒜.𝒦 M₁ M₂ :=
    (mem_jointAnnihilator _ _ _ _).2 fun j => ⟨h1 j, h2 j⟩
  set u : W.TT := IsLocalization.Away.invSelf ((l : ℕ) : W.PP)
  have hu : ((l : ℕ) : W.𝒜.𝔇.Tr l) * GaloisRingLocalization.αT W u = 1 := by
    have := congrArg (GaloisRingLocalization.αT W) (IsLocalization.Away.mul_invSelf (S := W.TT) ((l : ℕ) : W.PP))
    rw [map_mul, map_one, localizedAlpha_algebraMap, map_natCast] at this
    exact this
  have hpow : ((l : ℕ) : W.𝒜.𝔇.Tr l) ^ n * GaloisRingLocalization.αT W u ^ n = 1 := by
    rw [← mul_pow, hu, one_pow]
  refine ⟨algebraMap W.PP W.TT g * u ^ n, ?_⟩
  simp only [RingHom.coe_comp, Function.comp_apply]
  apply Ideal.Quotient.eq.2
  have he : GaloisRingLocalization.αT W (algebraMap W.PP W.TT g * u ^ n) - f0 =
      -(GaloisRingLocalization.αT W u ^ n) * (((l : ℕ) : W.𝒜.𝔇.Tr l) ^ n * f0 - W.α g) := by
    rw [map_mul, map_pow, localizedAlpha_algebraMap]
    linear_combination f0 * hpow
  rw [he]
  exact Ideal.mul_mem_left _ _ hmem

end
end LocalizedEulerCharacteristic
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements

noncomputable section
namespace ChangeOfWeight
namespace LocalizedEulerCharacteristic
section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {ex : Fin k → ℕ}
  {Q : ℕ → TaylorWilesPrimes q} {Dn : ℕ → Set G} {A' : CompleteNoetherianLocalAlgebra E} {Δ Tp : Type} [Monoid Δ] [One Tp] {Wt : Type}
  {V : Wt → ProfiniteCoefficientModule A'.R Δ} {J : Wt → Ideal D.R₀.R} {Ref : Wt → Pt D.R₀ → (Tp → Ql l) → Prop}
  {x₀ : (ℕ → G) → Ql l} {r : ℕ} (W : OneParameterSetting E m q k D U ex Q Dn A'.R Δ Tp Wt V J Ref x₀ r)

theorem clCore (𝒦' : DeltaFunctor W.TT (ProfiniteCoefficientModule A'.R Δ))
    (hR : ∀ j a, ∃ e : 𝒦'.K j a ≃+ W.𝒜.𝒦.K j a, ∀ (t : W.TT) v, e (t • v) = GaloisRingLocalization.αT W t • e v)
    (hGV : ChangeOfWeight.T.GenVan) (hDL : ChangeOfWeight.T.DResLen) (hses : ∀ a b c, W.𝒜.𝒦.Ses a b c ↔ ProfiniteCoefficientModule.ShortExactExists a b c)
    (hsmall : ∀ N, SmallSl W.𝒜.𝔇 W.𝒜.t W.𝒜.u l N → ∀ j, Subsingleton (W.𝒜.𝒦.K j N))
    (ξ : OPt W.𝓔) (Di Vs K : ProfiniteCoefficientModule A'.R Δ) (bad : W.L.ι → Prop) (hK : ProfiniteCoefficientModule.ShortExactExists K Di Vs)
    (hgen : Gen (fun M => SmallSl W.𝒜.𝔇 W.𝒜.t W.𝒜.u l M ∨ ∃ i, bad i ∧ M = W.L.Bad i) K)
    (hbad : ∀ z : W.𝒜.𝔇.Tr l →+* Ql l, W.HeckeGaloisLinked z (OPt.pt ξ) → ∀ i, bad i →
      W.𝒜.𝒦.Van (RingHom.ker z) (W.L.Bad i))
    (hs : Function.Surjective ((Ideal.Quotient.mk (jointAnnihilator W.𝒜.𝒦 Di Vs)).comp (GaloisRingLocalization.αT W))) :
    ClAt 𝒦' Di Vs (RingHom.ker ((GaloisRingLocalization.pe W ξ).comp (GaloisRingLocalization.βT W))) := by
  intro ξ' _ hξ' j
  by_cases hKer : RingHom.ker ((Ideal.Quotient.mk (jointAnnihilator W.𝒜.𝒦 Di Vs)).comp (GaloisRingLocalization.αT W)) ≤ ξ'
  · obtain ⟨z, hz, hIz⟩ := liftPt (GaloisRingLocalization.αT W) _ hs ((GaloisRingLocalization.pe W ξ).comp (GaloisRingLocalization.βT W)) (hKer.trans hξ')
    have hlk := linked_of_comp_eq W z ξ hz
    obtain ⟨P, hP, hPc, hIP, hPa⟩ := primeUp (GaloisRingLocalization.αT W) _ hs ξ' hKer
    have hPz : P ≤ RingHom.ker z := leKer (GaloisRingLocalization.αT W) _ P ξ' _ z hz hIz hξ' hPa
    have hvan : W.𝒜.𝒦.Van (RingHom.ker z) K := by
      refine hGV A'.R Δ _ W.𝒜.𝒦 (RingHom.ker z) _ hses ?_ K hgen
      intro M hM
      rcases hM with hM | ⟨i, hi, rfl⟩
      · intro j
        have := hsmall M hM j
        exact CoefficientFunctorAuxiliary.localLength_eq_zero_of_subsingleton₂ _ _
      · exact hbad z hlk i hi
    have hcl : ClAt W.𝒜.𝒦 Di Vs (RingHom.ker z) :=
      CoefficientFunctorAuxiliary.clAt_of W.𝒜.𝒦 K Di Vs (RingHom.ker z) ((hses _ _ _).2 hK) fun ξ _ hξ j =>
        CoefficientFunctorAuxiliary.localLength_eq_zero_of_le hξ _ (hvan j)
    subst hPc
    rw [localLength_comap_eq_left (GaloisRingLocalization.αT W) W.𝒜.𝒦 𝒦' hR Di Vs hs hDL P hIP j,
      localLength_comap_eq_right (GaloisRingLocalization.αT W) W.𝒜.𝒦 𝒦' hR Di Vs hs hDL P hIP j]
    exact hcl P hP hPz j
  · obtain ⟨t, htK, htξ⟩ := SetLike.not_le_iff_exists.1 hKer
    have hk := killAB (GaloisRingLocalization.αT W) W.𝒜.𝒦 𝒦' hR Di Vs t htK j
    rw [localLength_eq_zero_of_smul_eq_zero ξ' t htξ hk.1, localLength_eq_zero_of_smul_eq_zero ξ' t htξ hk.2]

end
end LocalizedEulerCharacteristic
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements

noncomputable section
namespace ChangeOfWeight

theorem csClAtHolds : ChangeOfWeight.T.CsClAt := by
  intro l _ E m q k D U ex Q Dn A' Δ Tp _ _ Wt V J Ref x₀ r W δ c₀ hc a ε₀ 𝒦' hC hrel hGV hDL s c' ξ hc' hξ
  have hDi : GaloisRingLocalization.StageModule W s r = W.L.Dp r (GaloisRingLocalization.ep W s) := by
    unfold GaloisRingLocalization.StageModule
    rw [dif_pos le_rfl]
    rfl
  have hadm : ∀ i, GaloisRingLocalization.ep W s i ∈ W.L.Adm := by
    intro i
    unfold GaloisRingLocalization.ep
    split_ifs
    · exact W.L.adm₀ i
    · exact W.L.adm₁ i
  have hM₁ : GaloisRingLocalization.StageModule W s r = W.L.V₀ ∨ GaloisRingLocalization.StageModule W s r = W.L.V₁ ∨
      ∃ (j : ℕ) (a' : Fin j → A'.R), (∀ i, a' i ∈ W.L.Adm) ∧ GaloisRingLocalization.StageModule W s r = W.L.Dp j a' :=
    Or.inr (Or.inr ⟨r, GaloisRingLocalization.ep W s, hadm, hDi⟩)
  have hR := hrel.2.2.2
  have hs0 : s = 0 ∨ s = 1 := by fin_cases s <;> simp
  rcases hs0 with rfl | rfl
  · simp only [↓reduceIte]
    have hs := LocalizedEulerCharacteristic.mk_annihilator_comp_localizedAlpha_surjective W _ _ (hC.sur _ _ hM₁ (Or.inl rfl))
    obtain ⟨K, hK, hgen⟩ := W.L.cl₀
    have hep : GaloisRingLocalization.ep W 0 = W.L.e₀ := by simp [GaloisRingLocalization.ep]
    rw [hDi, hep] at hs ⊢
    refine LocalizedEulerCharacteristic.clCore W 𝒦' hR hGV hDL hC.ses hC.small ξ _ _ K W.L.bad₀ hK hgen ?_ hs
    intro z hz i hi
    exact hC.bad_modules_vanish 0 c' z ξ hc' hξ hz i (by simpa using hi)
  · have h10 : ¬ ((1 : Fin 2) = 0) := by decide
    simp only [if_neg h10]
    have hs := LocalizedEulerCharacteristic.mk_annihilator_comp_localizedAlpha_surjective W _ _ (hC.sur _ _ hM₁ (Or.inr (Or.inl rfl)))
    obtain ⟨K, hK, hgen⟩ := W.L.cl₁
    have hep : GaloisRingLocalization.ep W 1 = W.L.e₁ := by simp [GaloisRingLocalization.ep]
    rw [hDi, hep] at hs ⊢
    refine LocalizedEulerCharacteristic.clCore W 𝒦' hR hGV hDL hC.ses hC.small ξ _ _ K W.L.bad₁ hK hgen ?_ hs
    intro z hz i hi
    exact hC.bad_modules_vanish 1 c' z ξ hc' hξ hz i (by simpa [h10] using hi)

theorem csStartHolds : ChangeOfWeight.T.CsStart := by
  intro l _ E m q k D U ex Q Dn A' Δ Tp _ _ Wt V J Ref x₀ r W δ c₀ hc a ε₀ 𝒦' hC hrel hDL z₀ ξ _ hlk hgood
  obtain ⟨P, hP, hPz, hdim, hfin, hchi⟩ := hgood
  have hR := hrel.2.2.2
  have hs := LocalizedEulerCharacteristic.mk_annihilator_comp_localizedAlpha_surjective W _ _ (hC.sur W.L.V₀ W.L.V₀ (Or.inl rfl) (Or.inl rfl))
  have hIP : LocalizedEulerCharacteristic.jointAnnihilator W.𝒜.𝒦 W.L.V₀ W.L.V₀ ≤ P := fun x hx =>
    LocalizedEulerCharacteristic.memOfChi W.𝒜.𝒦 P W.L.V₀ x (fun j => ((LocalizedEulerCharacteristic.mem_jointAnnihilator _ _ _ x).1 hx j).1) hchi
  refine ⟨P.comap (GaloisRingLocalization.αT W), Ideal.comap_isPrime _ _, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have h1 : z₀ (GaloisRingLocalization.αT W t) = 0 := hPz ht
    rw [RingHom.mem_ker, ← LocalizedEulerCharacteristic.comp_eq_of_linked W z₀ ξ hlk, RingHom.comp_apply]
    exact h1
  · rw [LocalizedEulerCharacteristic.dimEq (GaloisRingLocalization.αT W) _ hs P hIP]
    exact hdim
  · exact (LocalizedEulerCharacteristic.finiteLength_comap_iff (GaloisRingLocalization.αT W) W.𝒜.𝒦 𝒦' hR _ _ hs hDL P hIP).2 hfin
  · rw [LocalizedEulerCharacteristic.eulerChar_comap_eq (GaloisRingLocalization.αT W) W.𝒜.𝒦 𝒦' hR _ _ hs hDL hrel.1 P hIP]
    exact hchi

theorem csBackHolds : ChangeOfWeight.T.CsBack := by
  intro l _ E m q k D U ex Q Dn A' Δ Tp _ _ Wt V J Ref x₀ r W δ c₀ hc a ε₀ 𝒦' hC hrel hDL ξ _ hgood
  obtain ⟨ξ', _, hle, hdim, hfin, hchi⟩ := hgood
  have hR := hrel.2.2.2
  have hs := LocalizedEulerCharacteristic.mk_annihilator_comp_localizedAlpha_surjective W _ _ (hC.sur W.L.V₁ W.L.V₁ (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)))
  have hKer : RingHom.ker ((Ideal.Quotient.mk (LocalizedEulerCharacteristic.jointAnnihilator W.𝒜.𝒦 W.L.V₁ W.L.V₁)).comp (GaloisRingLocalization.αT W)) ≤ ξ' :=
    fun t ht => LocalizedEulerCharacteristic.memOfChi 𝒦' ξ' W.L.V₁ t
      (fun j => (LocalizedEulerCharacteristic.killAB (GaloisRingLocalization.αT W) W.𝒜.𝒦 𝒦' hR _ _ t ht j).1) hchi
  obtain ⟨z, hz, hIz⟩ := LocalizedEulerCharacteristic.liftPt (GaloisRingLocalization.αT W) _ hs ((GaloisRingLocalization.pe W ξ).comp (GaloisRingLocalization.βT W)) (hKer.trans hle)
  obtain ⟨P, hP, hPc, hIP, hPa⟩ := LocalizedEulerCharacteristic.primeUp (GaloisRingLocalization.αT W) _ hs ξ' hKer
  have hPz : P ≤ RingHom.ker z := LocalizedEulerCharacteristic.leKer (GaloisRingLocalization.αT W) _ P ξ' _ z hz hIz hle hPa
  subst hPc
  refine ⟨z, LocalizedEulerCharacteristic.linked_of_comp_eq W z ξ hz, P, hP, hPz, ?_, ?_, ?_⟩
  · rw [← LocalizedEulerCharacteristic.dimEq (GaloisRingLocalization.αT W) _ hs P hIP]
    exact hdim
  · exact (LocalizedEulerCharacteristic.finiteLength_comap_iff (GaloisRingLocalization.αT W) W.𝒜.𝒦 𝒦' hR _ _ hs hDL P hIP).1 hfin
  · rw [LocalizedEulerCharacteristic.eulerChar_comap_eq (GaloisRingLocalization.αT W) W.𝒜.𝒦 𝒦' hR _ _ hs hDL hrel.1 P hIP] at hchi
    exact hchi

end ChangeOfWeight

end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements

noncomputable section
namespace ChangeOfWeight

theorem csFibEndOf (hCl : T.CsClAt) : T.CsFibEnd := by
  intro l _ E m q k D U ex Q Dn A' Δ Tp _ _ Wt V J Ref x₀ r W δ c₀ hc a ε₀ 𝒦' hC hrel hGV hDL s c' ξ hc' hξ
    P hP hPm hsup
  have hcl := hCl W δ c₀ hc a ε₀ 𝒦' hC hrel hGV hDL s c' ξ hc' hξ
  have hsupV : 𝒦'.Sup P (if s = 0 then W.L.V₀ else W.L.V₁) := by
    obtain ⟨j, hj⟩ := hsup
    exact ⟨j, by rw [← hcl P hP hPm j]; exact hj⟩
  have hR := hrel.2.2.2
  have hM : (if s = 0 then W.L.V₀ else W.L.V₁) = W.L.V₀ ∨ (if s = 0 then W.L.V₀ else W.L.V₁) = W.L.V₁ ∨
      ∃ (j : ℕ) (a' : Fin j → A'.R), (∀ i, a' i ∈ W.L.Adm) ∧ (if s = 0 then W.L.V₀ else W.L.V₁) = W.L.Dp j a' := by
    by_cases h : s = 0
    · exact Or.inl (if_pos h)
    · exact Or.inr (Or.inl (if_neg h))
  have hs := LocalizedEulerCharacteristic.mk_annihilator_comp_localizedAlpha_surjective W _ _ (hC.sur _ _ hM hM)
  have hKer : RingHom.ker ((Ideal.Quotient.mk (LocalizedEulerCharacteristic.jointAnnihilator W.𝒜.𝒦 (if s = 0 then W.L.V₀ else W.L.V₁)
      (if s = 0 then W.L.V₀ else W.L.V₁))).comp (GaloisRingLocalization.αT W)) ≤ P := by
    intro t ht
    obtain ⟨j, hj⟩ := hsupV
    exact GaloisRingLocalization.mem_of_kills 𝒦' P _ t (fun j' v => (LocalizedEulerCharacteristic.killAB (GaloisRingLocalization.αT W) W.𝒜.𝒦 𝒦' hR _ _ t ht j').1 v) j hj
  obtain ⟨z, hz, hIz⟩ := LocalizedEulerCharacteristic.liftPt (GaloisRingLocalization.αT W) _ hs ((GaloisRingLocalization.pe W ξ).comp (GaloisRingLocalization.βT W)) (hKer.trans hPm)
  obtain ⟨P', hP', hPc, hIP, hPa⟩ := LocalizedEulerCharacteristic.primeUp (GaloisRingLocalization.αT W) _ hs P hKer
  have hPz : P' ≤ RingHom.ker z := LocalizedEulerCharacteristic.leKer (GaloisRingLocalization.αT W) _ P' P _ z hz hIz hPm hPa
  subst hPc
  have hsup' : W.𝒜.𝒦.Sup P' (if s = 0 then W.L.V₀ else W.L.V₁) := by
    obtain ⟨j, hj⟩ := hsupV
    exact ⟨j, by rw [← LocalizedEulerCharacteristic.localLength_comap_eq_left (GaloisRingLocalization.αT W) W.𝒜.𝒦 𝒦' hR _ _ hs hDL P' hIP j]; exact hj⟩
  have exists_place_above₆ := hC.fib s c' z ξ hc' hξ (LocalizedEulerCharacteristic.linked_of_comp_eq W z ξ hz) P' hP' hPz hsup'
  rw [LocalizedEulerCharacteristic.dimEq (GaloisRingLocalization.αT W) _ hs P' hIP]
  exact exists_place_above₆

end ChangeOfWeight
end
end
