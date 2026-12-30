import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.Defs
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.FunctionSpaces
import Gln.Reciprocity.RegularWeight.Families.Classicality.StrictMapsAndIsogenies
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CochainTowers.Statements
section

open ChangeOfWeight Filter CategoryTheory

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
section
variable {A Δ Δ' : Type} [CommRing A] [Monoid Δ] [Monoid Δ']
def restrictFiniteModule₂ (φ : Δ' →* Δ) (a : FiniteCoefficientModule A Δ) : FiniteCoefficientModule A Δ' where
  X := a.X
  fin := a.fin
  act := a.act.comp φ
end
structure IsPatchedFunctor {A Γ 𝒢 Δ Tp Y : Type} [CommRing A] [Group Γ] [Group 𝒢] [Monoid Δ] [One Tp] [MulAction Γ Y] {U : Ultrafilter ℕ}
    {R : ℕ → Type} [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 Tp) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (e : P.Δ ≃* Δ) (𝔇 : PatchedFunctor A Δ Tp U)
    (φ : ∀ n, MvPolynomial Tp (R n) ≃+* 𝔇.H n)
    (ε : ∀ n (a : FiniteCoefficientModule A Δ) j, (cyC 𝒜 ℬ (indRep P (𝒳.F n) (restrictFiniteModule₂ e.toMonoidHom a))).X j ≃+ (𝔇.D n a).X j) : Prop where
  s : ∀ n x, 𝔇.s n x = φ n (MvPolynomial.C (𝒳.s n x))
  ut : ∀ n t, 𝔇.ut n t = φ n (MvPolynomial.X t)
  h0 : ∀ n x, x ∈ 𝔇.H0 n ↔ ∃ r, x = φ n (MvPolynomial.C r)
  I : 𝔇.I = 𝒳.I
  κ : 𝔇.κ = 𝒳.κ
  cls : ∀ (δ : P.Δ) t, 𝔇.cls (e δ) = t ↔ ∃ k ∈ P.K, ∃ k' ∈ P.K, (δ : 𝒢) = k * P.t t * k'
  grp : ∃ g : 𝒢 ≃* 𝔇.Gp, (∀ δ : P.Δ, 𝔇.emb (e δ) = g δ) ∧ (∀ x, g x ∈ 𝔇.IwG ↔ x ∈ P.K) ∧
    ∀ n a b ψ h hf j (v : (cyC 𝒜 ℬ (indRep P (𝒳.F n) (restrictFiniteModule₂ e.toMonoidHom a))).X j) y x,
      (show IndS P (𝒳.F n) (restrictFiniteModule₂ e.toMonoidHom b) from ((ε n b j).symm (𝔇.hk n a b ψ h hf j (ε n a j v))).1 y).1 x =
        ∑ᶠ c : 𝒢 ⧸ P.K, fm (𝒳.F n) (ψ (g c.out)) ((show IndS P (𝒳.F n) (restrictFiniteModule₂ e.toMonoidHom a) from v.1 y).1 (x * c.out))
  lin : ∀ n a j c v, ε n a j (c • v) = φ n c • ε n a j v
  dif : ∀ n a j v, ε n a (j + 1) ((cyC 𝒜 ℬ _).d j v) = (𝔇.D n a).d j (ε n a j v)
  nat : ∀ n (a b : FiniteCoefficientModule A Δ) (f : FiniteCoefficientModule.Hom a b) j v, ε n b j ((coefficientChangeMap 𝒜 ℬ (indMap P (𝒳.F n) (M := restrictFiniteModule₂ e.toMonoidHom a)
    (M' := restrictFiniteModule₂ e.toMonoidHom b) ⟨f.1, fun δ w => f.2 _ w⟩)).f j v) = (𝔇.map n f).f j (ε n a j v)
namespace T
def SmFin : Prop := ∀ (O ι : Type) [CommRing O] [Fintype ι] [DecidableEq ι] (p : ℕ) (K H : Subgroup (GL ι O)), p.Prime →
  IsAdicComplete (Ideal.span {(p : O)}) O → (∀ g : GL ι O, (∀ i j, (p : O) ∣ (g.val - 1) i j) → g ∈ K) → H.relIndex K ≠ 0 →
  ∃ m : ℕ, ∀ g : GL ι O, (∀ i j, (p : O) ^ m ∣ (g.val - 1) i j) → g ∈ H
def BrF : Prop := ForallTowerSetting fun A Γ 𝒢 σ Y _ _ _ _ U R _ 𝒳 P 𝒜 ℬ => (∀ D, FinAll 𝒳 P 𝒜 ℬ D → 𝒳.HasBoundedCohomology P 𝒜 ℬ D) ∧
  ∀ j b, KillsAllFiniteCohomology 𝒳 P 𝒜 ℬ j b → 𝒳.Van P 𝒜 ℬ j (cR σ b)
def PatchedFunctorExists : Prop := ∀ (A Γ 𝒢 Δ Tp Y : Type) [CommRing A] [Group Γ] [Group 𝒢] [Monoid Δ] [One Tp] [MulAction Γ Y] (U : Ultrafilter ℕ)
  (R : ℕ → Type) [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 Tp) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (e : P.Δ ≃* Δ) (D : ℕ),
  (∀ δ : P.Δ, ∃! t, ∃ k ∈ P.K, ∃ k' ∈ P.K, (δ : 𝒢) = k * P.t t * k') → (P.t 1 : 𝒢) = 1 →
  (∀ a : FiniteCoefficientModule A Δ, ∃ k, (𝒳.I ^ k • ⊤ : Submodule A a.X) = ⊥) → 𝒳.HasBoundedCohomology P 𝒜 ℬ D →
  (∀ n (a : FiniteCoefficientModule A P.Δ) j, (𝒳.I ^ 𝒳.κ n • ⊤ : Submodule A a.X) = ⊥ → D < j → Subsingleton (ComplexCohomology (cyC 𝒜 ℬ (indRep P (𝒳.F n) a)) j)) →
  ∃ (𝔇 : PatchedFunctor A Δ Tp U) (φ : _) (ε : _), IsPatchedFunctor 𝒳 P 𝒜 ℬ e 𝔇 φ ε ∧ 𝔇.TopDegree = D
def PatchedFunctorToTowerLimit : Prop := ∀ (A Γ 𝒢 Δ Tp Y : Type) [CommRing A] [Group Γ] [Group 𝒢] [Monoid Δ] [One Tp] [MulAction Γ Y] (U : Ultrafilter ℕ)
  (R : ℕ → Type) [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 Tp) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (e : P.Δ ≃* Δ) (𝔇 : PatchedFunctor A Δ Tp U) φ ε
  (t : Tp) (u : A) (p : ℕ) (𝒦 : DeltaFunctor (𝔇.Tr p) (ProfiniteCoefficientModule A Δ)) (M : ProfiniteCoefficientModule A Δ) (z : Ideal (𝔇.Tr p)) [z.IsPrime],
  IsPatchedFunctor 𝒳 P 𝒜 ℬ e 𝔇 φ ε → (∀ j, Nonempty (𝒦.K j M ≃ₗ[𝔇.Tr p]
    LocalizedModule (Submonoid.powers ((p : ℕ) : ∀ n, 𝔇.H n)) (Pk.FiniteSlopeCohomologyLimit 𝔇 t u M j))) →
  (𝒦.Van z M ↔ ∀ j, ZeroAt (z.comap ((algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p)).comp (RingEquiv.piCongrRight φ).toRingHom))
    (((𝒳.cy P 𝒜 ℬ (resP e.toMonoidHom M)).cone (𝒳.th t u)).L U j))
def FibNz : Prop := TwOf → TwLaw → NakayamaUniform → Classicality.ForallPatchedHeckeData fun A _ _ σ _ _ _ _ _ U R _ 𝒳 P 𝒜 ℬ D => ∀ [IsNoetherianRing A] (p : ℕ) (l : List A)
  (M : ProfiniteCoefficientModule A P.Δ) (θ : ∀ n, MvPolynomial σ (R n)) (z : Ideal (∀ n, MvPolynomial σ (R n))) [z.IsPrime],
  (p : ∀ n, MvPolynomial σ (R n)) ∉ z → IsTopologicallyNilpotentOn 𝒳.I M → (∀ x ∈ l, 𝒳.al σ x ∈ z) →
  (∀ (l₁ : List A) x l₂, l = l₁ ++ x :: l₂ → IsContinuouslyRegular (l₁.foldl filteredQuotientSMul M) x ∧ ∀ j, IsFiniteUpToPower (𝒳.al σ) p (((𝒳.cy P 𝒜 ℬ (l₁.foldl filteredQuotientSMul M)).cone θ).L U j)) →
  ((∀ j, ZeroAt z (((𝒳.cy P 𝒜 ℬ (l.foldl filteredQuotientSMul M)).cone θ).L U j)) ↔ ∀ j, ZeroAt z (((𝒳.cy P 𝒜 ℬ M).cone θ).L U j))
def PowerSeriesTowerSupport : Prop := TwLaw → TwDep → NakayamaUniform → ForallRingSeqUltrafilter fun R _ U => ∀ (A : Type) [CommRing A] [IsNoetherianRing A] (α : A →+* ∀ n, R n)
  (R₀ : ∀ n, Subring (R n)) (T T₀ : ComplexTower₂ R) (Y : ∀ n, R n) (w : ComplexTower₂.Pow U R₀ T T₀ Y) (p q : ℕ), T.Bdd U → T₀.Bdd U → Classicality.Spl R₀ Y →
  Function.Surjective (w.e0.lm U q) ∧ ∀ (z : Ideal (∀ n, R n)) [z.IsPrime], (p : ∀ n, R n) ∉ z → Y ∈ z → IsFiniteUpToPower α p (T.L U q) →
    (ZeroAt z (T.L U q) ↔ ZeroAt z (T₀.L U q))
end T
end Classicality
end
end
section

open ChangeOfWeight Filter

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
def FactorsThroughEquivariantly {A Δ : Type} [CommRing A] [Monoid Δ] (t : Δ) (M M₀ : ProfiniteCoefficientModule A Δ) : Prop :=
  ∃ (ι : ProfiniteCoefficientModule.Hom M M₀) (ψ : M₀.X →ₗ[A] M.X), (∀ i, ∃ k, ∀ v ∈ M₀.F k, ψ v ∈ M.F i) ∧ (∀ v, ψ (ι.1 v) = M.act t v) ∧
    ∀ δ₁ δ₂ δ₃ δ₄ : Δ, δ₁ * t * δ₂ = δ₃ * t * δ₄ → ∀ v, M.act δ₁ (ψ (M₀.act δ₂ v)) = M.act δ₃ (ψ (M₀.act δ₄ v))
namespace T
def VanishingTransferOfFactorisation : Prop := TwOf → TwLaw → Classicality.ForallPatchedHeckeData fun A _ 𝒢 σ _ _ _ _ _ U R _ 𝒳 P 𝒜 ℬ D => ∀ (M M₀ : ProfiniteCoefficientModule A P.Δ) (a b : σ) (e : ℕ) (u : A)
  (z : Ideal (∀ n, MvPolynomial σ (R n))) [z.IsPrime], 𝒳.al σ u ∉ z → FactorsThroughEquivariantly (P.t b) M M₀ →
  (∀ n (N : FiniteCoefficientModule A P.Δ) (f : Ind P (𝒳.F n) N), (MvPolynomial.X b : MvPolynomial σ (R n)) • f =
    (MvPolynomial.X a ^ e : MvPolynomial σ (R n)) • f) →
  ∀ j, ZeroAt z (((𝒳.cy P 𝒜 ℬ M₀).cone (𝒳.th a u)).L U j) → ZeroAt z (((𝒳.cy P 𝒜 ℬ M).cone (𝒳.th a u)).L U j)
end T
end Classicality
end
end
section

open ChangeOfWeight Filter CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
section
variable {O A B : Type} [CommRing O] [CommRing A] [CommRing B] [Algebra O A] [Algebra O B] (R₀ : ℕ → Type) [∀ n, CommRing (R₀ n)]
  [∀ n, Algebra O (R₀ n)] (σ : Type)
def TensorExtensionRing.mapA (R₀ : Type) [CommRing R₀] [Algebra O R₀] (g : A →ₐ[O] B) : TensorExtensionRing O A R₀ →+* TensorExtensionRing O B R₀ :=
  (Algebra.TensorProduct.map (AlgHom.id O R₀) g).toRingHom
def chB (g : A →ₐ[O] B) : (∀ n, MvPolynomial σ (TensorExtensionRing O A (R₀ n))) →+* ∀ n, MvPolynomial σ (TensorExtensionRing O B (R₀ n)) :=
  RingHom.pi fun n => (MvPolynomial.map (TensorExtensionRing.mapA (R₀ n) g)).comp (Pi.evalRingHom _ n)
def piPolynomialAugmentation (ε : A →ₐ[O] O) : (∀ n, MvPolynomial σ (TensorExtensionRing O A (R₀ n))) →+* ∀ n, MvPolynomial σ (R₀ n) :=
  RingHom.pi fun n => (MvPolynomial.map (TensorExtensionRing.aug (R₀ n) ε)).comp (Pi.evalRingHom _ n)
def piPolynomialInclusion (A : Type) [CommRing A] [Algebra O A] : (∀ n, MvPolynomial σ (R₀ n)) →+* ∀ n, MvPolynomial σ (TensorExtensionRing O A (R₀ n)) :=
  RingHom.pi fun n => (MvPolynomial.map (TensorExtensionRing.inl O A (R₀ n))).comp (Pi.evalRingHom _ n)
end
def IsSemilinearlyEquiv {A B Δ : Type} [CommRing A] [CommRing B] [Monoid Δ] (g : A →+* B) (M : ProfiniteCoefficientModule A Δ) (M' : ProfiniteCoefficientModule B Δ) : Prop :=
  ∃ e : M.X ≃+ M'.X, (∀ a v, e (a • v) = g a • e v) ∧ (∀ δ v, e (M.act δ v) = M'.act δ (e v)) ∧
    (∀ i, ∃ k, ∀ v ∈ M.F k, e v ∈ M'.F i) ∧ ∀ i, ∃ k, ∀ v, e v ∈ M'.F k → v ∈ M.F i
def IsFirstVariableInclusion {O : Type} [CommRing O] {h : ℕ} (f : PowerSeries O →+* MvPowerSeries (Fin (h + 1)) O) : Prop :=
  ∀ φ d, MvPowerSeries.coeff d (f φ) = if d = Finsupp.single 0 (d 0) then PowerSeries.coeff (d 0) φ else 0
namespace T
def ForallBaseHeckeData (Φ : ∀ (O Γ 𝒢 σ Y : Type) [CommRing O] [Group Γ] [Group 𝒢] [MulAction Γ Y] (U : Ultrafilter ℕ) (R₀ : ℕ → Type)
    [∀ n, CommRing (R₀ n)] [∀ n, Algebra O (R₀ n)], PrimeToPFunctor O Γ U R₀ → HeckeMonoidDatum Γ 𝒢 σ → IntegralDuality.InvariantDownwardFamily Γ Y → IntegralDuality.InvariantDownwardFamily Γ Y → Prop) : Prop :=
  ∀ (O Γ 𝒢 σ Y : Type) [CommRing O] [Group Γ] [Group 𝒢] [MulAction Γ Y] (U : Ultrafilter ℕ) (R₀ : ℕ → Type) [∀ n, CommRing (R₀ n)]
    [∀ n, Algebra O (R₀ n)] (𝒳₀ : PrimeToPFunctor O Γ U R₀) (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y), Φ O Γ 𝒢 σ Y U R₀ 𝒳₀ P 𝒜 ℬ
def ExtExB : Prop := ∀ (O A Γ : Type) [CommRing O] [CommRing A] [Algebra O A] [Group Γ] (U : Ultrafilter ℕ) (R₀ : ℕ → Type)
  [∀ n, CommRing (R₀ n)] [∀ n, Algebra O (R₀ n)] (𝒳₀ : PrimeToPFunctor O Γ U R₀) (I : Ideal A), (∀ n, 𝒳₀.s n = algebraMap O (R₀ n)) →
  𝒳₀.I.map (algebraMap O A) ≤ I → ∃ (𝒳 : PrimeToPFunctor A Γ U fun n => TensorExtensionRing O A (R₀ n)) (e : _), 𝒳.I = I ∧ IsExt 𝒳₀ 𝒳 e ∧
    ∀ n X, Function.Bijective (e n X)
def TowerBaseRingChange : Prop := TwLaw → ForallBaseHeckeData fun O Γ _ σ _ _ _ _ _ U R₀ _ _ 𝒳₀ P 𝒜 ℬ => ∀ (A : Type) [CommRing A] [Algebra O A]
  (𝒳 : PrimeToPFunctor A Γ U fun n => TensorExtensionRing O A (R₀ n)) e (M : ProfiniteCoefficientModule A P.Δ), IsExt 𝒳₀ 𝒳 e → (∀ n X, Function.Bijective (e n X)) → IsTopologicallyNilpotentOn 𝒳.I M →
  (∀ D, FinAll 𝒳₀ P 𝒜 ℬ D → FinAll 𝒳 P 𝒜 ℬ D) ∧ (∀ j b, KillsAllFiniteCohomology 𝒳₀ P 𝒜 ℬ j b → KillsAllFiniteCohomology 𝒳 P 𝒜 ℬ j fun n => TensorExtensionRing.inl O A (R₀ n) (b n)) ∧
  (∀ (B : Type) [CommRing B] [Algebra O B] (g : A →ₐ[O] B) (𝒴 : PrimeToPFunctor B Γ U fun n => TensorExtensionRing O B (R₀ n)) e' (M' : ProfiniteCoefficientModule B P.Δ),
    IsExt 𝒳₀ 𝒴 e' → (∀ n X, Function.Bijective (e' n X)) → IsTopologicallyNilpotentOn 𝒴.I M' → IsSemilinearlyEquiv (g : A →+* B) M M' → ∀ θ j, ∃ E : ((𝒳.cy P 𝒜 ℬ M).cone θ).L U j ≃+
      ((𝒴.cy P 𝒜 ℬ M').cone (chB R₀ σ g θ)).L U j, ∀ b x, E (b • x) = chB R₀ σ g b • E x) ∧
  ∀ (ε : A →ₐ[O] O) (M' : ProfiniteCoefficientModule O P.Δ), IsTopologicallyNilpotentOn 𝒳₀.I M' → IsSemilinearlyEquiv (ε : A →+* O) M M' → ∀ θ j, ∃ E : ((𝒳.cy P 𝒜 ℬ M).cone θ).L U j ≃+
      ((𝒳₀.cy P 𝒜 ℬ M').cone (piPolynomialAugmentation R₀ σ ε θ)).L U j, ∀ b x, E (b • x) = piPolynomialAugmentation R₀ σ ε b • E x
def PowOfE : Prop := ForallBaseHeckeData fun O Γ _ σ _ _ _ _ _ U R₀ _ _ 𝒳₀ P 𝒜 ℬ => ∀ (B₀ A₀ A Mo : Type) [CommRing B₀] [CommRing A₀] [CommRing A]
  [IsLocalRing A] [Algebra O A₀] [Algebra O A] (φ : PowerSeries A₀ ≃ₐ[O] A) (𝒳 : PrimeToPFunctor A Γ U fun n => TensorExtensionRing O A (R₀ n)) e (ϖ : B₀)
  (deg : Mo → ℕ) (C : ℕ) (𝔞 : MonoidActionMatrices B₀ P.Δ Mo ϖ deg C) (f₀ : B₀ →+* A₀) (M : ProfiniteCoefficientModule A P.Δ) (xs : List A₀), IsExt 𝒳₀ 𝒳 e → (∀ n X, Function.Bijective (e n X)) →
  𝒳.I = maximalIdeal A → CompleteLocalCoefficient A (φ (PowerSeries.C (f₀ ϖ))) → IsMono 𝔞 ((φ : PowerSeries A₀ →+* A).comp (PowerSeries.C.comp f₀)) Set.univ M →
  let M' := (xs.map fun x => φ (PowerSeries.C x)).foldl filteredQuotientSMul M
  ∃ S : ∀ n, Subring (MvPolynomial σ (TensorExtensionRing O A (R₀ n))), (∀ b n, piPolynomialInclusion R₀ σ A b n ∈ S n) ∧ (∀ a n, 𝒳.al σ (φ (PowerSeries.C a)) n ∈ S n) ∧
    Spl S (𝒳.al σ (φ PowerSeries.X)) ∧
    Nonempty (ComplexTower₂.Pow U S (𝒳.cy P 𝒜 ℬ M') (𝒳.cy P 𝒜 ℬ (filteredQuotientSMul M' (φ PowerSeries.X))) (𝒳.al σ (φ PowerSeries.X)))
def ForallMonomialFamilies (Φ : ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (ϖ : OE E) (Γ 𝒢 σ Mo : Type) [Group Γ] [Group 𝒢] (U : Ultrafilter ℕ) (R₀ : ℕ → Type)
    [∀ n, CommRing (R₀ n)] [∀ n, Algebra (OE E) (R₀ n)] [IsLocalRing (PS E 2)] (𝒳₀ : PrimeToPFunctor (OE E) Γ U R₀) (P : HeckeMonoidDatum Γ 𝒢 σ) (deg : Mo → ℕ) (C : ℕ),
    MonoidActionMatrices (PowerSeries (OE E)) P.Δ Mo (PowerSeries.C ϖ) deg C → (PrimeToPFunctor (PS E 2) Γ U fun n => TensorExtensionRing (OE E) (PS E 2) (R₀ n)) →
    ProfiniteCoefficientModule (PS E 2) P.Δ → σ → ((∀ n, MvPolynomial σ (R₀ n)) →+* Ql l) → (PS E 2 →ₐ[OE E] OE E) → Prop) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (ϖ : OE E) (Γ 𝒢 σ Mo : Type) [Group Γ] [Group 𝒢] (U : Ultrafilter ℕ) (R₀ : ℕ → Type)
    [∀ n, CommRing (R₀ n)] [∀ n, Algebra (OE E) (R₀ n)] [IsLocalRing (PS E 2)] (𝒳₀ : PrimeToPFunctor (OE E) Γ U R₀) (P : HeckeMonoidDatum Γ 𝒢 σ) (deg : Mo → ℕ) (C : ℕ)
    (𝔞 : MonoidActionMatrices (PowerSeries (OE E)) P.Δ Mo (PowerSeries.C ϖ) deg C) (𝒳 : PrimeToPFunctor (PS E 2) Γ U fun n => TensorExtensionRing (OE E) (PS E 2) (R₀ n)) e
    (f : PowerSeries (OE E) →+* PS E 2) (M : ProfiniteCoefficientModule (PS E 2) P.Δ) (a : σ) (ζ : (∀ n, MvPolynomial σ (R₀ n)) →+* Ql l)
    (ε : PS E 2 →ₐ[OE E] OE E), FiniteDimensional ℚ_[l] E → Irreducible ϖ → 𝒳₀.I = Ideal.span {ϖ} → IsExt 𝒳₀ 𝒳 e → (∀ n X, Function.Bijective (e n X)) →
    𝒳.I = maximalIdeal (PS E 2) → IsFirstVariableInclusion f → IsMono 𝔞 f Set.univ M → (∀ j i, j ≠ i → 𝔞.a (P.t a) j i = 0) →
    (∀ j, PowerSeries.C ϖ ^ deg j ∣ 𝔞.a (P.t a) j j) → (∀ o, ζ (𝒳₀.al σ o) = o) → (∀ x, ε x = MvPowerSeries.constantCoeff x) →
    Φ l E ϖ Γ 𝒢 σ Mo U R₀ 𝒳₀ P deg C 𝔞 𝒳 M a ζ ε
def GeneralLinearDegreeWindow : Prop := ForallMonomialFamilies fun l _ E ϖ Γ 𝒢 σ Mo _ _ U R₀ _ _ _ 𝒳₀ P deg C 𝔞 𝒳 M a ζ ε => ∀ (Y₀ : Type) [MulAction Γ Y₀] [Nonempty Y₀]
  [IsLocalRing (OE E)] (r D : ℕ) (ν : Γ →* Multiplicative (Fin r → ℤ)) (M₀ : ProfiniteCoefficientModule (OE E) P.Δ) (u : OE E), u ≠ 0 → Function.Surjective ν →
  FinAll (Y := Y₀) 𝒳₀ P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp D → FinAll (Y := Y₀) (𝒳₀.sub ν.ker) (P.sub ν.ker) IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp D →
  IsMono 𝔞 PowerSeries.constantCoeff Set.univ M₀ →
  (∃ q, ¬ ZeroAt (RingHom.ker ζ) (((𝒳₀.cy (Y := Y₀) P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp M₀).cone (𝒳₀.th a u)).L U q)) →
  ∃ c, c + r ≤ D + 4 ∧ ∀ q, c ≤ q → q + 3 ≤ c + r → ∀ (Z Z' : ∀ n, MvPolynomial σ (R₀ n)) (c₀ η : (OE E)ˣ), ζ Z = (c₀ : OE E) →
    (∀ n (N : FiniteCoefficientModule (OE E) P.Δ) (x : Ind P (𝒳₀.F n) N), (Z * Z') n • x = x) →
    ¬ ZeroAt (RingHom.ker (ζ.comp (piPolynomialAugmentation R₀ σ ε))) (((𝒳.cy (Y := Y₀) P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp M).cone
      (𝒳.al σ (MvPowerSeries.C (η : OE E)) * ((fun _ => MvPolynomial.X a) * piPolynomialInclusion R₀ σ (PS E 2) Z -
        𝒳.al σ (MvPowerSeries.C (u * c₀) * (1 + MvPowerSeries.X 1))))).L U q)
def UnitaryGroupPart : Prop := ForallMonomialFamilies fun l _ E ϖ Γ 𝒢 σ Mo _ _ U R₀ _ _ _ 𝒳₀ P deg C 𝔞 𝒳 M a ζ ε => ∀ (Y₀ : Type) [MulAction Γ Y₀] (𝒮 : IntegralDuality.InvariantDownwardFamily Γ Y₀)
  (D D₀ : ℕ) (u : OE E) (g : ∀ n, R₀ n) (S Pc Pw : Type) [CommRing S] [AddCommGroup Pc] [Module S Pc] [AddCommGroup Pw] [Module S Pw]
  (ρ₀ : (∀ n, MvPolynomial σ (TensorExtensionRing (OE E) (PS E 2) (R₀ n))) →+* S) (z₂ : Ideal S) [z₂.IsPrime] (κ : Pc →ₗ[S] Pw),
  let θ := 𝒳.th a (MvPowerSeries.C u * (1 + MvPowerSeries.X 1))
  let z := RingHom.ker (ζ.comp (piPolynomialAugmentation R₀ σ ε))
  let s : PS E 2 := MvPowerSeries.X 0
  let int := fun M' : ProfiniteCoefficientModule (PS E 2) P.Δ => (((𝒳.tw P M').rel (𝒜 := IntegralDuality.InvariantDownwardFamily.all) (ℬ := 𝒮) (𝒜' := IntegralDuality.InvariantDownwardFamily.all) (ℬ' := IntegralDuality.InvariantDownwardFamily.emp)
    (fun _ x => x) fun _ _ x => False.elim x).cone θ).lm U (D₀ + 1)
  u ≠ 0 → FinAll (Y := Y₀) 𝒳₀ P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp D → FinAll 𝒳₀ P IntegralDuality.InvariantDownwardFamily.all 𝒮 D →
  (∀ j < D₀, KillsAllFiniteCohomology (Y := Y₀) 𝒳₀ P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp j g) → (∀ j > D₀, KillsAllFiniteCohomology 𝒳₀ P IntegralDuality.InvariantDownwardFamily.all 𝒮 j g) → ζ (cR σ g) ≠ 0 →
  z₂.comap ρ₀ = z → SiegelStratumModuleData (Nc' := ((𝒳.cy P IntegralDuality.InvariantDownwardFamily.all 𝒮 M).cone θ).L U (D₀ + 2)) ρ₀ (int M) κ →
  (∀ x : Pc, ∃ b ∉ z, ∃ i : ℕ, ρ₀ (b * 𝒳.al σ s ^ i) • x = 0) → ¬ ZeroAt z₂ Pw → ZeroAt z₂ (Pw ⧸ LinearMap.range κ) →
  (∀ k : ℕ, 0 < k → IsFiniteUpToPower (𝒳.al σ) l (((𝒳.cy (Y := Y₀) P IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp (filteredQuotientSMul M (s - (l : PS E 2) ^ k))).cone θ).L U (D₀ + 1))) ∧
  ∃ 𝔮 : Ideal (∀ n, MvPolynomial σ (TensorExtensionRing (OE E) (PS E 2) (R₀ n))), 𝔮.IsPrime ∧ 𝔮 ≤ z ∧ 𝒳.al σ s ∉ 𝔮 ∧
    ((Ideal.Quotient.mk 𝔮).comp (𝒳.al σ)).Finite ∧
    ∀ᶠ k in atTop, ∀ y : Ideal (∀ n, MvPolynomial σ (TensorExtensionRing (OE E) (PS E 2) (R₀ n))), y.IsPrime → 𝔮 ≤ y →
      (l : ∀ n, MvPolynomial σ (TensorExtensionRing (OE E) (PS E 2) (R₀ n))) ∉ y → 𝒳.al σ (s - (l : PS E 2) ^ k) ∈ y →
      ¬ ZeroAt y (LinearMap.range (int (filteredQuotientSMul M (s - (l : PS E 2) ^ k))))
def SiegelStratumAtPrime : Prop := TwMaps → TowerLongExactSequence → TwLaw → ForallRingSeqUltrafilter fun R _ U => ∀ (R' : ℕ → Type) [∀ n, CommRing (R' n)] (ρ : ∀ n, R n →+* R' n)
  (Γ Y : Type) [Group Γ] [MulAction Γ Y] (𝒩 : RepTower R Γ) (ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (TG TB : ComplexTower₂ R') (θ b : ∀ n, R n) (k q : ℕ)
  (z : Ideal (∀ n, R' n)) [z.IsPrime], (fun n => ρ n (b n) : ∀ n, R' n) ∉ z →
  (∀ i i' (h : i ≤ i'), ∀ᶠ n in (U : Filter ℕ), Function.Surjective (𝒩.tr n h).hom) →
  (𝒩.cy IntegralDuality.InvariantDownwardFamily.all ℬ).Bdd U → (𝒩.cy (Y := Y) IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp).Bdd U → (𝒩.cy ℬ IntegralDuality.InvariantDownwardFamily.emp).Bdd U →
  ConeIsogenousShift U θ b (𝒩.cy (Y := Y) IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp) (TG.res ρ) k → ConeIsogenousShift U θ b (𝒩.cy ℬ IntegralDuality.InvariantDownwardFamily.emp) (TB.res ρ) k →
  ¬ ZeroAt z ((TG.cone fun n => ρ n (θ n)).L U q) →
  (∀ j, ∃ c : ∀ n, R n, (fun n => ρ n (c n) : ∀ n, R' n) ∉ z ∧ ∀ x : (TB.cone fun n => ρ n (θ n)).L U j, (fun n => ρ n (c n) : ∀ n, R' n) • x = 0) →
  let z' := z.comap (RingHom.pi fun n => (ρ n).comp (Pi.evalRingHom R n))
  ¬ ZeroAt z' (((𝒩.cy (Y := Y) IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp).cone θ).L U (q + k)) ∧
  ZeroAt z' (((𝒩.cy (Y := Y) IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp).cone θ).L U (q + k) ⧸ LinearMap.range (((𝒩.rel (𝒜 := IntegralDuality.InvariantDownwardFamily.all) (ℬ := ℬ)
    (𝒜' := IntegralDuality.InvariantDownwardFamily.all) (ℬ' := IntegralDuality.InvariantDownwardFamily.emp) (fun _ x => x) fun _ _ x => False.elim x).cone θ).lm U (q + k)))
end T
end Classicality
end
end
