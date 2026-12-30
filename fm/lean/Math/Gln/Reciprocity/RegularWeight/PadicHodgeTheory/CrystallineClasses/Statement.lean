import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.Statement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineComparison.EtaleCohomology
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PoincareLemma.ChartLifts
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PrimitiveComparison.TiltMaximalIdeal
import Gln.Functoriality.SmallRank.EtaleCohomology.SheavesToFunctors.LocallyConstantFunctions
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineComparison.IntegralBase
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.TowerCohomology
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PerfectRings.Defs
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry Ideal PadicHodge PerfectRingCohomology
open scoped TensorProduct Matrix Classical
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori
variable {p : ℕ} [Fact p.Prime]
def HoldsOnIdempotentPieces (c : PerfectTestObject p) (P : ∀ c' : PerfectTestObject p, (c ⟶ c') → Prop) : Prop :=
  ∃ (k : ℕ) (e : Fin k → c.A), CompleteOrthogonalIdempotents e ∧ ∀ i (c' : PerfectTestObject p) (v : c ⟶ c'), v.g (e i) = 1 → P c' v
def IsPiecewiseZero (N : Fab (PerfectTestObject p)) : Prop := ∀ (c : PerfectTestObject p) (x : N.obj c), HoldsOnIdempotentPieces c fun c' v => N.map v x = 0
abbrev LHh (h : PerfectTestObject p ⥤ Type) (i n : ℕ) : Type 2 := FunctorExtGroup (ZZ h.Elements) (CategoryOfElements.π h ⋙ Lam p n) i
abbrev MHh (h : PerfectTestObject p ⥤ Type) (i n : ℕ) : Type 2 := FunctorExtGroup (ZZ h.Elements) (onE h (AmaxModPowFunctor p n)) i
variable {h h' : PerfectTestObject p ⥤ Type}
def pbL (η : h' ⟶ h) (i n : ℕ) : LHh h i n →ₗ[ℤ_[p]] LHh h' i n :=
  FunctorExtGroup.res (P := ZZ h.Elements) (F := CategoryOfElements.π h ⋙ Lam p n) (CategoryOfElements.map η)
def pbM (η : h' ⟶ h) (i n : ℕ) : MHh h i n →ₗ[AmaxRing p] MHh h' i n :=
  FunctorExtGroup.res (P := ZZ h.Elements) (F := onE h (AmaxModPowFunctor p n)) (CategoryOfElements.map η)
theorem frob_mem_ideal_of_mem (B : Pf p) : ∀ x ∈ B.tI, B.frob.toRingHom x ∈ B.tI := fun x hx =>
  pow_mem_of_mem _ hx _ (Fact.out : p.Prime).pos
def phA (h : PerfectTestObject p ⥤ Type) (n : ℕ) : (ab (AmaxRing p)).obj (onE h (AmaxModPowFunctor p n)) ⟶ (ab (AmaxRing p)).obj (onE h (AmaxModPowFunctor p n)) where
  app c := AddCommGrpCat.ofHom ((AddEquiv.ulift (α := c.1.toPf.AmaxModPow n)).symm.toAddMonoidHom.comp
    ((Pf.amaxQuotientMap c.1.toPf.frob.toRingHom (frob_mem_ideal_of_mem c.1.toPf) n).toAddMonoidHom.comp
      (AddEquiv.ulift (α := c.1.toPf.AmaxModPow n)).toAddMonoidHom))
  naturality c c' a := AddCommGrpCat.ext fun x => congrArg ULift.up (by
    obtain ⟨x⟩ := x
    obtain ⟨y, rfl⟩ := c.1.toPf.amaxQuotientMk_surjective n x
    refine congrArg (c'.1.toPf.mq n) ?_
    have e : c'.1.toPf.frob.toRingHom.comp a.1.f.f = a.1.f.f.comp c.1.toPf.frob.toRingHom :=
      RingHom.ext fun t => (map_pow a.1.f.f t p).symm
    have h1 : ∀ x ∈ c.1.toPf.tI, (c'.1.toPf.frob.toRingHom.comp a.1.f.f) x ∈ c'.1.toPf.tI := fun x hx =>
      frob_mem_ideal_of_mem _ _ (a.1.f.tI x hx)
    have h2 : ∀ (s t : c.1.toPf.T →+* c'.1.toPf.T) (_ : s = t) hs ht, Pf.mM s hs y = Pf.mM t ht y := by
      rintro _ _ rfl _ _; rfl
    exact (Pf.amaxMap_comp _ _ a.1.f.tI (frob_mem_ideal_of_mem _) h1 y).trans ((h2 _ _ e h1 (e ▸ h1)).trans
      (Pf.amaxMap_comp _ _ (frob_mem_ideal_of_mem _) a.1.f.tI (e ▸ h1) y).symm))
def phM (h : PerfectTestObject p ⥤ Type) (i n : ℕ) : MHh h i n →+ MHh h i n := (Ext.mk₀ (phA h n)).postcomp _ (add_zero i)
def frobeniusAmax (p : ℕ) [Fact p.Prime] : AmaxRing p →+* AmaxRing p := Pf.mM (Pf.O p).frob.toRingHom (frob_mem_ideal_of_mem (Pf.O p))
def FrPt {A : Type} [CommRing A] {X : Scheme.{0}} (p k : ℕ) (x : UnitarySimilitudeShimura.Sp A ⟶ X) (z : UnitarySimilitudeShimura.Sp (A ⧸ span {(p : A)}) ⟶ X) : Prop :=
  ∃ σ : A →+* A ⧸ span {(p : A)}, (∀ a, σ a = Ideal.Quotient.mk _ (a ^ p ^ k)) ∧ z = UnitarySimilitudeShimura.spectrumMap₂ σ ≫ x
section
variable {R₀ : Type} [CommRing R₀] (ι : R₀ →+* PadicComplexIntegers₃ p) {X : Scheme.{0}} (f : X ⟶ UnitarySimilitudeShimura.Sp R₀)
def FrobeniusPointRelation {J : Type} [Fintype J] (η : J → (h' ⟶ pt ι f)) (m : J → ℤ) (k : J → ℕ) : Prop :=
  ∀ (c : PerfectTestObject p) (y : h'.obj c), HoldsOnIdempotentPieces c fun c' v => ∀ z,
    ∑ a, (if FrPt p (k a) ((η a).app c' (h'.map v y)).1 z then m a else 0) = 0
def Gd (f₀ : ℕ) {i n : ℕ} (y : AmaxModPowCohomology ι f i n) : Prop := ∀ (h' : PerfectTestObject p ⥤ Type) (J : Type) [Fintype J] (η : J → (h' ⟶ pt ι f))
  (m : J → ℤ) (k : J → ℕ), (∀ a, f₀ ∣ k a) → FrobeniusPointRelation ι f η m k →
  ∑ a, m a • pbM (η a) i n ((phM (pt ι f) i n)^[k a] y) = 0
def CrystallineClassesWith (Gd : ∀ i n, AmaxModPowCohomology ι f i n → Prop) : Prop := ∀ i, ∃ b : AmaxRing p, b ≠ 0 ∧ ∀ x : ∀ n, AmaxModPowCohomology ι f i n,
  (∀ n m (h : m ≤ n), AmaxModPowCohomology.r ι f i h (x n) = x m) →
  ∃ (J : Type) (e : J → AmaxRing p) (y : J → ∀ n, AmaxModPowCohomology ι f i n),
    (∀ j n m (h : m ≤ n), AmaxModPowCohomology.r ι f i h (y j n) = y j m) ∧ (∀ j n g, AmaxModPowCohomology.act ι f g i n (y j n) = y j n) ∧
    (∀ j n, Gd i n (y j n)) ∧ ∀ n, ∃ F : Finset J, b • x n = ∑ j ∈ F, e j • y j n
end
variable (p)
def LocallyZeroVanishing : Prop := ∀ (N : Fab (PerfectTestObject p)) (n q : ℕ), IsPiecewiseZero N → ∀ x : FunctorExtGroup N (PerfectTestObject.pf p ⋙ AmaxModPowFunctor p n) q, x = 0
def Inj : Prop := ∀ (h h' : PerfectTestObject p ⥤ Type) (η : h' ⟶ h) (Δ : Type) [Group Δ] [Fintype Δ] (t : Δ → (h' ⟶ h')),
  (∀ g g', t (g * g') = t g ≫ t g') → (∀ g, t g ≫ η = η) → (∀ c, Function.Surjective (η.app c)) →
  (∀ c (y y' : h'.obj c), η.app c y = η.app c y' → HoldsOnIdempotentPieces c fun c' v => ∃ g, h'.map v y' = (t g).app c' (h'.map v y)) →
  ∀ i n (x : MHh h i n), pbM η i n x = 0 → Fintype.card Δ • x = 0
def CrystallineClassesSatisfyRelations : Prop := ∀ {R₀ : Type} [CommRing R₀] (ι : R₀ →+* PadicComplexIntegers₃ p) {X : Scheme.{0}} (f : X ⟶ UnitarySimilitudeShimura.Sp R₀) (d f₀ : ℕ),
  Base ι → UnitarySimilitudeShimura.SP d f → ResidueFieldDegreeDivides (Fix ι) f₀ → CrystallineClassesWith ι f fun i n => Gd ι f f₀
structure Nat : Prop where
  prim : ∀ {R₀ : Type} [CommRing R₀] (ι : R₀ →+* PadicComplexIntegers₃ p) {X : Scheme.{0}} (f : X ⟶ UnitarySimilitudeShimura.Sp R₀) (d : ℕ), Base ι → UnitarySimilitudeShimura.SP d f →
    ∃ P : T.Prim ι f, ∀ i n x, P.u i n x = (Q.uD (pt ι f)).U i n x
  u_pullback : ∀ (h h' : PerfectTestObject p ⥤ Type) (η : h' ⟶ h) i n x, pbM η i n ((Q.uD h).U i n x) = (Q.uD h').U i n (pbL η i n x)
  frobenius_u : ∀ (h : PerfectTestObject p ⥤ Type) i n x, phM h i n ((Q.uD h).U i n x) = (Q.uD h).U i n x
  frobeniusSmul : ∀ (h : PerfectTestObject p ⥤ Type) i n (a : AmaxRing p) x, phM h i n (a • x) = frobeniusAmax p a • phM h i n x
  al : ∀ {R₀ : Type} [CommRing R₀] {ι : R₀ →+* PadicComplexIntegers₃ p} {X Y : Scheme.{0}} (f : X ⟶ UnitarySimilitudeShimura.Sp R₀) (g : Y ⟶ UnitarySimilitudeShimura.Sp R₀)
    {φ₀ : R₀ →+* CharactersWithLocalConditions.Qb} (J : EtaleSheafToFunctor.Emb ι φ₀) (η : pt ι g ⟶ pt ι f) (a : EtaleSheafToFunctor.GeometricFibre₂ g φ₀ ⟶ EtaleSheafToFunctor.GeometricFibre₂ f φ₀),
    (∀ c : TestObjectOverScheme ι g, EtaleSheafToFunctor.y J (f := f) (CategoryTheory.Functor.elementsMk (PerfectRingCohomology.pt ι f) c.1 (η.app c.1 c.2)) = EtaleSheafToFunctor.y J c ≫ a) →
    ∀ i n x, EtaleSheafToFunctor.alpha g J i n (EtaleCohomologyModPower.pb a x) = pbL η i n (EtaleSheafToFunctor.alpha f J i n x)
universe u
def CrystallineRelationsToDcris : Prop := ∀ {R₀ : Type} [CommRing R₀] (ι : R₀ →+* PadicComplexIntegers₃ p) {X : Scheme.{0}} (f : X ⟶ UnitarySimilitudeShimura.Sp R₀) (i f₀ : ℕ)
  (P : T.Prim ι f) (φ : ∀ n, AmaxModPowCohomology ι f i n →+ AmaxModPowCohomology ι f i n) (Gd : ∀ i n, AmaxModPowCohomology ι f i n → Prop), Base ι → ResidueFieldDegreeDivides (Fix ι) f₀ →
  CrystallineClassesWith ι f Gd → (∀ n x, φ n (P.u i n x) = P.u i n x) → (∀ n (a : AmaxRing p) x, φ n (a • x) = frobeniusAmax p a • φ n x) →
  ∀ (V : Type) [AddCommGroup V] [Module ℚ_[p] V] (r : ℕ) (b : Module.Basis (Fin r) ℚ_[p] V)
    (W : Γ p → Module.End ℚ_[p] V) (τ : LRep p r) (N : Type) [AddCommGroup N] [Module ℤ_[p] N]
    (q : N →ₛₗ[algebraMap ℤ_[p] ℚ_[p]] V) (ν : Fix ι → N → N) (α : ∀ n, N →ₗ[ℤ_[p]] ZModPowCohomology ι f i n),
    (∀ g ∈ Fix ι, (τ g).val = (LinearMap.toMatrix b b (W g)).map (algebraMap _ _)) →
    Submodule.span ℚ_[p] (Set.range q) = ⊤ → (∀ g x, q (ν g x) = W g (q x)) →
    (∀ n m (h : m ≤ n) x, ZModPowCohomology.r ι f i h (α n x) = α m x) → (∀ g n x, α n (ν g x) = ZModPowCohomology.act ι f g i n (α n x)) →
    (∀ x, q x = 0 ↔ ∃ k : ℕ, ∀ n, (p : ℤ_[p]) ^ k • α n x = 0) →
  ∀ (M' : ℕ → Type 2) [∀ n, AddCommGroup (M' n)] [∀ n, Module (AmaxRing p) (M' n)] (J : Type) [Fintype J]
    (B₀ : ∀ n, AmaxModPowCohomology ι f i n →ₗ[AmaxRing p] M' n) (B : J → ∀ n, AmaxModPowCohomology ι f i n →ₗ[AmaxRing p] M' n) (m : J → ℤ) (e : J → ℕ) (E s c : ℕ)
    (T : ℕ → Module.End ℚ_[p] V), c ≠ 0 → (∀ a, e a < E) → (∀ n y, B₀ n y = 0 → c • y = 0) →
    (∀ n y, Gd i n y → ∑ a, m a • B a n ((φ n)^[f₀ * e a + s] y) = 0) →
    (∀ j < E, ∀ (x x' : N) (k : ℕ), q x' = (p : ℚ_[p]) ^ k • T j (q x) → ∃ k' : ℕ, ∀ n,
      p ^ k' • B₀ n (P.u i n (α n x')) = p ^ (k' + k) • ∑ a, (if e a = j then m a else 0) • B a n (P.u i n (α n x))) →
    MatrixFrobeniusSumKills (Fix ι) τ f₀ E fun j => (LinearMap.toMatrix b b (T j)).map (algebraMap _ _)
end EichlerShimuraIwahori
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain UnitarySimilitudeShimura Polynomial
open scoped TensorProduct Matrix Classical
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori
section
variable {k : Fld} {w : HeightOneSpectrum (𝓞 k)} {X : SmallScheme₃}
structure Dat (f : X ⟶ Sp (LocalizedIntegers w)) where
  XK : SmallScheme₃
  fK : XK ⟶ Sp k
  jX : XK ⟶ X
  pbX : IsPullback jX fK f (spectrumMap₂ (LocalizedIntegers.toK w))
  S : SmallScheme₃
  b : S ⟶ XK
  fe : IsFiniteEtale b
  c₀ : IntegralCorrespondence f
  j₀ : S ⟶ c₀.C
  pb₀ : IsPullback j₀ (b ≫ fK) c₀.g (spectrumMap₂ (LocalizedIntegers.toK w))
  ov₀ : j₀ ≫ c₀.c₂ = b ≫ jX
  J : Type
  [finJ : Fintype J]
  c : J → IntegralCorrespondence f
  j : ∀ a, S ⟶ (c a).C
  ov : ∀ a, j a ≫ (c a).c₂ = b ≫ jX
  Δ : Type
  [grp : Group Δ]
  [finΔ : Fintype Δ]
  t : Δ → (S ⟶ S)
  t_mul : ∀ g g', t (g * g') = t g ≫ t g'
  t_over : ∀ g, t g ≫ b = b
  surj : ∀ x : Pts fK (algebraMap k Qb), ∃ y : Pts (b ≫ fK) (algebraMap k Qb), y.1 ≫ b = x.1
  trans : ∀ y y' : Pts (b ≫ fK) (algebraMap k Qb), y.1 ≫ b = y'.1 ≫ b → ∃ g, y'.1 = y.1 ≫ t g
  m : J → ℤ
  e : J → ℕ
  perm : ∀ y y' : Pts (b ≫ fK) (algebraMap k Qb), y.1 ≫ b = y'.1 ≫ b → ∃ σ : J ≃ J, ∀ a,
    y'.1 ≫ j (σ a) ≫ (c (σ a)).c₁ = y.1 ≫ j a ≫ (c a).c₁ ∧ m (σ a) = m a ∧ e (σ a) = e a
attribute [instance] Dat.finJ Dat.grp Dat.finΔ
variable {f : X ⟶ Sp (LocalizedIntegers w)} (D : Dat f)
def Dat.Rel (v : Over k w) : Prop := (∀ z : Pts f v.toRes, ∃ x, v.Red x z) ∧
  ∀ (y : Pts (D.b ≫ D.fK) (algebraMap k Qb)) (x : D.J → Pts f (LocalizedIntegers.toQ w))
  (z : D.J → Pts f v.toRes), (∀ a, (x a).1 = y.1 ≫ D.j a ≫ (D.c a).c₁ ∧ v.Red (x a) (z a)) →
  ∀ z', ∑ a, (if v.Fr (D.e a) (z a) z' then D.m a else 0) = 0
end
def Match : Prop := ∀ b d : ℕ, ∃ M : ℕ, ∀ (A : Type) [CommRing A] (w u : A) (N : ℕ) (S S' : Type) [Fintype S] [Fintype S']
  (l : S → Fin b → A) (l' : S' → Fin b → A), PerfectRingCohomology.IsAdicTotallyDisconnectedClosed w → u ∣ w → w ∣ u ^ N → Fintype.card S ≤ d → Fintype.card S' ≤ d →
  (MvPolynomial.C u : MvPolynomial (Option (Fin b)) A) ∣
    ∏ s, (MvPolynomial.X none - ∑ i, MvPolynomial.C (l s i) * MvPolynomial.X (some i)) -
    ∏ s, (MvPolynomial.X none - ∑ i, MvPolynomial.C (l' s i) * MvPolynomial.X (some i)) →
  ∃ (k : ℕ) (e : Fin k → A), CompleteOrthogonalIdempotents e ∧
    ∀ r, e r = 0 ∨ ∃ σ : S ≃ S', ∀ s i, u ∣ e r * (l s i - l' (σ s) i) ^ M
def ForAllCongruenceData (P : ∀ (p : ℕ) [Fact p.Prime] (k : Fld) [NumberField k] (w : HeightOneSpectrum (𝓞 k)) (v : Over k w) (X : SmallScheme₃)
    (f : X ⟶ Sp (LocalizedIntegers w)) (_ : ℕ), Dat f → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Fld) [NumberField k] (w : HeightOneSpectrum (𝓞 k)) (v : Over k w) (X : SmallScheme₃)
    (f : X ⟶ Sp (LocalizedIntegers w)) (d : ℕ) (D : Dat f), SP d f → (p : Zb) ∈ v.P → P p k w v X f d D
def RelationSpreadsOut : Prop := ForAllCongruenceData fun p _ k _ w v X f d D => D.Rel v → ∀ f₀, qw w = p ^ f₀ → ∃ s : ℕ,
  ∀ (A : Type) [CommRing A] (y : Sp (Localization.Away (p : A)) ⟶ D.S) (x₀ : Sp A ⟶ X) (x : D.J → (Sp A ⟶ X)), PerfectRingCohomology.IsAdicTotallyDisconnectedClosed (p : A) →
    spectrumMap₂ (algebraMap A _) ≫ x₀ = y ≫ D.b ≫ D.jX → (∀ a, spectrumMap₂ (algebraMap A _) ≫ x a = y ≫ D.j a ≫ (D.c a).c₁) →
    ∃ (r : ℕ) (e : Fin r → A), CompleteOrthogonalIdempotents e ∧ ∀ i (A' : Type) [CommRing A'] (g : A →+* A'), g (e i) = 1 →
      ∀ z, ∑ a, (if FrPt p (f₀ * D.e a + f₀ * s) (spectrumMap₂ g ≫ x a) z then D.m a else 0) = 0
def Lies {p : ℕ} [Fact p.Prime] {R₀ : Type} [CommRing R₀] {ι : R₀ →+* PadicHodge.PadicComplexIntegers₃ p} {X Y : SmallScheme₃} {f : X ⟶ Sp R₀} {g : Y ⟶ Sp R₀}
    {φ₀ : R₀ →+* Qb} (J : PerfectRingCohomology.EtaleSheafToFunctor.Emb ι φ₀) (η : PerfectRingCohomology.pt ι g ⟶ PerfectRingCohomology.pt ι f) (a : bc g φ₀ ⟶ bc f φ₀) : Prop :=
  ∀ c : PerfectRingCohomology.TestObjectOverScheme ι g, PerfectRingCohomology.EtaleSheafToFunctor.y J (f := f) (CategoryTheory.Functor.elementsMk (PerfectRingCohomology.pt ι f) c.1 (η.app c.1 c.2)) = PerfectRingCohomology.EtaleSheafToFunctor.y J c ≫ a
def Geo : Prop := ForAllCongruenceData fun p _ k _ w v X f d D => ∀ (j : Qb →+* PadicHodge.Qp p) (hj : PadicHodge.Ind j v.P),
  ∃ (η₀ : PerfectRingCohomology.pt (PerfectRingCohomology.Z.io v hj) D.c₀.g ⟶ PerfectRingCohomology.pt (PerfectRingCohomology.Z.io v hj) f) (η : D.J → (PerfectRingCohomology.pt (PerfectRingCohomology.Z.io v hj) D.c₀.g ⟶ PerfectRingCohomology.pt (PerfectRingCohomology.Z.io v hj) f))
    (τ : D.Δ → (PerfectRingCohomology.pt (PerfectRingCohomology.Z.io v hj) D.c₀.g ⟶ PerfectRingCohomology.pt (PerfectRingCohomology.Z.io v hj) D.c₀.g)),
    (∀ g g', τ (g * g') = τ g ≫ τ g') ∧ (∀ g, τ g ≫ η₀ = η₀) ∧ (∀ c, Function.Surjective (η₀.app c)) ∧
    (∀ c y y', η₀.app c y = η₀.app c y' → HoldsOnIdempotentPieces c fun c' u => ∃ g,
      (PerfectRingCohomology.pt _ D.c₀.g).map u y' = (τ g).app c' ((PerfectRingCohomology.pt _ D.c₀.g).map u y)) ∧
    Lies (PerfectRingCohomology.Z.emb v hj) η₀ (bcMap (LocalizedIntegers.toQ w) D.c₀.c₂ D.c₀.h₂) ∧
    (∀ (κ : bc D.c₀.g (LocalizedIntegers.toQ w) ⟶ D.S) a (γ : bc D.c₀.g (LocalizedIntegers.toQ w) ⟶ bc f (LocalizedIntegers.toQ w)), κ ≫ D.j₀ = pullback.fst _ _ →
      γ ≫ pullback.fst _ _ = κ ≫ D.j a ≫ (D.c a).c₁ → γ ≫ pullback.snd _ _ = pullback.snd _ _ → Lies (PerfectRingCohomology.Z.emb v hj) (η a) γ) ∧
    ∀ c y, ∃ y' : Sp (Localization.Away (p : c.A)) ⟶ D.S,
      spectrumMap₂ (algebraMap c.A _) ≫ (η₀.app c y).1 = y' ≫ D.b ≫ D.jX ∧
      ∀ a, spectrumMap₂ (algebraMap c.A _) ≫ ((η a).app c y).1 = y' ≫ D.j a ≫ (D.c a).c₁
variable {l : ℕ} [Fact l.Prime]
def EtT (W : Coh l) : Prop := ∃ q : ∀ X i, PerfectRingCohomology.EtaleCohomologyLimit l X i →ₛₗ[algebraMap ℤ_[l] ℚ_[l]] W.H X i,
  (∀ X i, Submodule.span ℚ_[l] (Set.range (q X i)) = ⊤) ∧ (∀ X i x, q X i x = 0 → ∃ k : ℕ, (l : ℤ_[l]) ^ k • x = 0) ∧
  ∀ {X Y : SmallScheme₃} (a : X ⟶ Y) i (y : PerfectRingCohomology.EtaleCohomologyLimit l Y i), ∃ x : PerfectRingCohomology.EtaleCohomologyLimit l X i,
    (∀ n, x.1 n = PerfectRingCohomology.EtaleCohomologyModPower.pb a (y.1 n)) ∧ q X i x = W.pull a i (q Y i y)
def IsSubquotientWithOperators {V : Type} [AddCommGroup V] [Module ℚ_[l] V] (H : Subgroup G) (ρ : G → Module.End ℚ_[l] V) (U : Submodule ℚ_[l] V)
    (E : ℕ) (h : ℕ → Module.End ℚ_[l] V) {n : ℕ} (r : Rep n (Ql l)) (T : ℕ → Matrix (Fin n) (Fin n) (Ql l)) : Prop :=
  ∃ (A : Submodule (Ql l) (TensorProduct ℚ_[l] (Ql l) V)) (π : A →ₗ[Ql l] (Fin n → Ql l)),
    A ≤ U.baseChange (Ql l) ∧ Function.Surjective π ∧
    (∀ g ∈ H, ∀ x : A, ∃ hx : (ρ g).baseChange (Ql l) x ∈ A, π ⟨_, hx⟩ = (r g).val *ᵥ π x) ∧
    ∀ e < E, ∀ x : A, ∃ hx : (h e).baseChange (Ql l) x ∈ A, π ⟨_, hx⟩ = T e *ᵥ π x
def EST {n : ℕ} {k : Fld} [NumberField k] {w : HeightOneSpectrum (𝓞 k)} (v : Over k w) (r : Rep n (Ql l)) (E : ℕ)
    (T : ℕ → Matrix (Fin n) (Fin n) (Ql l)) : Prop := ∀ j : Qb →+* Ql l, PadicHodge.Ind j v.P → ∀ f, qw w = l ^ f →
  MatrixFrobeniusSumKills (PadicHodge.localGaloisComap j k v.P) (fun γ => r (PadicHodge.res j γ)) f E T
def FrobeniusSumKillsDcrisAt {n : ℕ} {k : Fld} [NumberField k] {w : HeightOneSpectrum (𝓞 k)} (v : Over k w) (r : Rep n (Ol l)) (E : ℕ)
    (a : ℕ → Ql l) : Prop := ∀ j : Qb →+* Ql l, PadicHodge.Ind j v.P → ∀ f, qw w = l ^ f →
  ScalarFrobeniusSumKills (PadicHodge.localGaloisComap j k v.P) (PadicHodge.localPullbackRep j r) f E a
def PolynomialKillsDcrisAt {n : ℕ} (ι : Ql l ≃+* ℂ) {k : Fld} [NumberField k] {w : HeightOneSpectrum (𝓞 k)} (v : Over k w) (r : Rep n (Ol l))
    (H : ℂ[X]) : Prop := ∀ j : Qb →+* Ql l, PadicHodge.Ind j v.P → ∀ f, qw w = l ^ f →
  PolynomialKillsDcris (PadicHodge.localGaloisComap j k v.P) (PadicHodge.localPullbackRep j r) f (H.map ι.symm.toRingHom)
def RDw : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : Fld) [NumberField k] (w : HeightOneSpectrum (𝓞 k)) (v : Over k w),
  (l : Zb) ∈ v.P → (∃ f, qw w = l ^ f) ∧ ∀ (j : Qb →+* Ql l), PadicHodge.Ind j v.P → ∀ f, qw w = l ^ f →
    ResidueFieldDegreeDivides (PadicHodge.localGaloisComap j k v.P) f ∧ ∃ g ∈ PadicHodge.localGaloisComap j k v.P, PadicHodge.Deg g 0 f ∧ IsFrob k v.P (PadicHodge.res j g)⁻¹
def PointRelationTransfer (W : Coh l) : Prop := ∀ (k : Fld) [NumberField k] (w : HeightOneSpectrum (𝓞 k)) (v : Over k w) (X : SmallScheme₃)
  (f : X ⟶ Sp (LocalizedIntegers w)) (d : ℕ) (D : Dat f), SP d f → (l : Zb) ∈ v.P → D.Rel v →
  ∀ (i E : ℕ) (κ : bc D.c₀.g (LocalizedIntegers.toQ w) ⟶ D.S) (γ : D.J → (bc D.c₀.g (LocalizedIntegers.toQ w) ⟶ bc f (LocalizedIntegers.toQ w)))
    (T : ℕ → Module.End ℚ_[l] (W.H (bc f (LocalizedIntegers.toQ w)) i)), κ ≫ D.j₀ = pullback.fst _ _ →
    (∀ a, γ a ≫ pullback.fst _ _ = κ ≫ D.j a ≫ (D.c a).c₁ ∧ γ a ≫ pullback.snd _ _ = pullback.snd _ _) → (∀ a, D.e a < E) →
    (∀ e < E, W.pull (bcMap (LocalizedIntegers.toQ w) D.c₀.c₂ D.c₀.h₂) i ∘ₗ T e = ∑ a, (if D.e a = e then D.m a else 0) • W.pull (γ a) i) →
    ∀ (n : ℕ) (r : Rep n (Ql l)) (Tm : ℕ → Matrix (Fin n) (Fin n) (Ql l)),
      IsSubquotientWithOperators (loc k v.P) (W.gal f (LocalizedIntegers.toQ w) i) ⊤ E T r Tm → EST v r E Tm
def CrystallineRelationsImplication : Prop := RelationSpreadsOut → Geo → RDw → ∀ (l : ℕ) [Fact l.Prime] (W : Coh l), Inj l → CrystallineClassesSatisfyRelations l → Nat l → CrystallineRelationsToDcris l → SubQ l →
  WeilCoh W → PerfectRingCohomology.EtIn W → EtT W → PointRelationTransfer W
def SpreadingOfMatching : Prop := Match → RelationSpreadsOut
end EichlerShimuraIwahori
end
end
