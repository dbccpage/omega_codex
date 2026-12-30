import Gln.Reciprocity.RegularWeight.Algebra.Patching.Ultrapatching
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.Defs
import Gln.Reciprocity.RegularWeight.Algebra.Patching.PowerSeriesIdealPowers
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
section

open scoped Classical NumberField Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing IsDedekindDomain Filter MvPolynomial
open DerivedPatching (Cx cc)
open TameTaylorWilesSystems (Fv Gv firstS)
open ArithmeticGroupCohomology (Level Fn)
set_option linter.unusedVariables false

noncomputable section
namespace NormFunctor
def latticeRepBaseChange {S Γ : Type} [CommRing S] [Group Γ] {d : ℕ} (W : Γ →* Matrix (Fin d) (Fin d) S) (A : Type) [CommRing A]
    [Algebra S A] : Representation S Γ (Fin d → A) where
  toFun γ := (Matrix.toLin' ((W γ).map (algebraMap S A))).restrictScalars S
  map_one' := by ext; simp
  map_mul' x y := by ext; simp [Matrix.map_mul]
def opS (S : Type) [CommRing S] {𝒢 : Type} [Group 𝒢] (X : Multiset 𝒢) : MonoidAlgebra S 𝒢 :=
  (X.map fun x => MonoidAlgebra.single x (1 : S)).sum
def IsSys {S 𝒢 I : Type} [CommRing S] [Group 𝒢] {K : Subgroup 𝒢} (a : (Level.triv S K).Act (MvPolynomial I S))
    (X : I → Multiset 𝒢) : Prop := ∀ i, a.op (MvPolynomial.X i) - opS S (X i) ∈ (Level.triv S K).ideal
def AnnihilatesLatticeCohomology {S 𝒢 Γ T : Type} [CommRing S] [Group 𝒢] [Group Γ] [CommRing T] [Algebra S T] {L : Level S 𝒢} (a : L.Act T)
    (ι : Γ →* 𝒢) {d : ℕ} (W : Γ →* Matrix (Fin d) (Fin d) S) (A : Type) [CommRing A] [Algebra S A] (j : ℕ) (f : T) : Prop :=
  ∀ x : AutomorphicCohomology.coefficientCohomology a (latticeRepBaseChange W A) ι j, f • x = 0
def elementarySymmetricValue {R : Type} [CommRing R] {m : ℕ} (t : Fin m → R) (k : ℕ) : R := ∑ S ∈ Finset.univ.powersetCard k, ∏ l ∈ S, t l

section lev
variable {F : Type} [Field F] [NumberField F] {q : ℕ} (w : Fin q → HeightOneSpectrum (𝓞 F)) (m : ℕ)
structure HyperspecialFactorData (𝒢 : Type) [Group 𝒢] (K : Subgroup 𝒢) : Type where
  j : GQ w m →* 𝒢
  p : 𝒢 →* GQ w m
  pj : ∀ h, p (j h) = h
  cm : ∀ g h, p g = 1 → Commute g (j h)
  pK : ∀ u ∈ K, p u ∈ MaximalCompactAtQ w m
  jK : ∀ h ∈ MaximalCompactAtQ w m, j h ∈ K
variable {w m} {𝒢 : Type} [Group 𝒢] {K : Subgroup 𝒢} (D : HyperspecialFactorData w m 𝒢 K)
def HyperspecialFactorData.lev (J : Subgroup (GQ w m)) : Subgroup 𝒢 := K ⊓ J.comap D.p
def HyperspecialFactorData.IsDoubleCosetList (J : Subgroup (GQ w m)) (g : GQ w m) (X : Multiset 𝒢) : Prop :=
  ∃ Z : Finset (GQ w m), X = Z.val.map D.j ∧ (∀ z ∈ Z, ∃ c ∈ J, ∃ c' ∈ J, z = c * g * c') ∧
    ∀ c ∈ J, ∃! z, z ∈ Z ∧ z⁻¹ * (c * g) ∈ J
end lev

variable {l : ℕ} [Fact l.Prime]
abbrev IntegersModPrimePow (E : Cf l) (b : ℕ) : Type := OE E ⧸ Ideal.span {(l : OE E) ^ b}
abbrev IntegersModMaximalPow (E : Cf l) (r : ℕ) : Type := OE E ⧸ DerivedPatching.maximalIdealExtension₂ E (OE E) ^ r
def incO {E E' : Cf l} (h : E ≤ E') : OE E →+* OE E' := Subring.inclusion (inf_le_inf_right _ h)
abbrev etaVariable (E : Cf l) {q : ℕ} (i : Fin q) : PS E (q * 1) := MvPowerSeries.X (finProdFinEquiv (i, (0 : Fin 1)))

structure TaylorWilesLevelData (E : Cf l) (F : Type) [Field F] [NumberField F] (m q n : ℕ) (𝒢 : Type) [Group 𝒢] (K : Subgroup 𝒢)
    {I₀ : Type} (X₀ : I₀ → Multiset 𝒢) : Type 1 where
  w : Fin q → HeightOneSpectrum (𝓞 F)
  ϖ : ∀ i, (Fv (w i))ˣ
  u : ∀ i, (Fv (w i))ˣ
  tw : ∀ i, TaylorWilesLocalData₂ (l ^ n) (ϖ i) (u i)
  D : HyperspecialFactorData w m 𝒢 K
  I : Type
  inj : I → I₀
  sph : Fin q × Fin m → I₀
  away : ∀ i, ∀ x ∈ X₀ (inj i), D.p x = 1
  hsph : ∀ z, D.IsDoubleCosetList (MaximalCompactAtQ w m) (piQ ϖ z.1 (firstS m (z.2.val + 1))) (X₀ (sph z))
  sys : ∀ (S : Type) [CommRing S], ∃ a : (Level.triv S (D.lev ⊥)).Act (MvPolynomial I S), IsSys a (X₀ ∘ inj)
  XU : Fin q × Fin m → Multiset 𝒢
  hU : ∀ z, D.IsDoubleCosetList (IwahoriPowerSubgroupPi w m (l ^ n)) (piQ ϖ z.1 (firstS m (z.2.val + 1))) (XU z)
  a₁ : (Level.triv (OE E) (D.lev (IwahoriPowerSubgroupPi w m (l ^ n)))).Act
    (MvPolynomial (I ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin m)) (OE E))
  sys₁ : IsSys a₁ (Sum.elim (X₀ ∘ inj) (Sum.elim (fun z => {D.j (diamondElementPi u z)}) XU))
section
variable {E : Cf l} {F : Type} [Field F] [NumberField F] {m q n : ℕ} {𝒢 : Type} [Group 𝒢] {K : Subgroup 𝒢}
  {I₀ : Type} {X₀ : I₀ → Multiset 𝒢} (Y : TaylorWilesLevelData E F m q n 𝒢 K X₀)
abbrev TaylorWilesLevelData.T₁ : Type := MvPolynomial (Y.I ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin m)) (OE E)
abbrev TaylorWilesLevelData.PP : Type := MvPolynomial (Y.I ⊕ Fin q × Fin m) (PS E (q * 1))
def TaylorWilesLevelData.β : Y.PP →+* MvPolynomial I₀ (OE E) :=
  eval₂Hom (C.comp (cc E (q * 1))) (Sum.elim (fun i => X (Y.inj i)) fun z => X (Y.sph z))
def TaylorWilesLevelData.up : MvPolynomial Y.I (OE E) →+* Y.PP :=
  eval₂Hom (C.comp (MvPowerSeries.C : OE E →+* PS E (q * 1))) fun i => X (Sum.inl i)
end
def FinAt (E : Cf l) {𝒢 Γ : Type} [Group 𝒢] [Group Γ] (ι : Γ →* 𝒢) {d : ℕ} (W : Γ →* Matrix (Fin d) (Fin d) (OE E))
    (K' : Subgroup 𝒢) (D : ℕ) : Prop := ∀ j,
  Finite (AutomorphicCohomology.coefficientCohomology (Level.triv (OE E) K').scalarHeckeAction (latticeRepBaseChange W (IntegersModMaximalPow E 1)) ι j) ∧
    (D < j → Subsingleton (AutomorphicCohomology.coefficientCohomology (Level.triv (OE E) K').scalarHeckeAction (latticeRepBaseChange W (IntegersModMaximalPow E 1)) ι j))

namespace C
def PointsWithFiniteIdealFamilies : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (h : ℕ) [IsLocalRing (PS E h)] (U : Ultrafilter ℕ)
  (W : Type) [Group W] [Finite W] (R : ℕ → Type) [∀ n, CommRing (R n)] [∀ n, MulSemiringAction W (R n)]
  (s : ∀ n, PS E h →+* FixedPoints.subring (R n) W) (𝔄 : Ideal (∀ n, FixedPoints.subring (R n) W))
  (κ : Type) [Fintype κ] [Nonempty κ] (𝔍 : κ → ∀ n, Ideal (R n)) (G : ℕ) (γ : ∀ n, Fin G → R n) (P : Type) [CommRing P]
  (σ : PS E h →+* P) (α : P →+* ∀ n, FixedPoints.subring (R n) W) (g : P) (z : P →+* Ql l), FiniteDimensional ℚ_[l] E →
  α.comp σ = RingHom.pi s → ((Ideal.Quotient.mk 𝔄).comp (RingHom.pi s)).Finite → Intl U s 𝔄 →
  (∀ n, Submodule.span (FixedPoints.subring (R n) W) (Set.range (γ n)) = ⊤) →
  (∀ b : κ → ∀ n, FixedPoints.subring (R n) W, (∀ i n, (b i n : R n) ∈ 𝔍 i n) →
    ∃ c : ℕ, c ≠ 0 ∧ c * (α g * ∏ i, b i) ∈ 𝔄.radical) →
  (∀ o : OE E, z (σ (MvPowerSeries.C o)) = o) → 𝔄.comap α ≤ RingHom.ker z → z g ≠ 0 →
  ∃ (i : κ) (E' : Cf l) (zz : (∀ n, R n) →+* OE E'), E ≤ E' ∧ FiniteDimensional ℚ_[l] E' ∧
    (∀ f, (zz (fun n => (α f n : R n)) : Ql l) = z f) ∧
    ∀ k : ℕ, ∃ S ∈ U, ∃ x : ∀ n ∈ S, R n →+* OE E' ⧸ Ideal.span {(l : OE E') ^ k},
      (∀ n hn, 𝔍 i n ≤ RingHom.ker (x n hn)) ∧
      ∀ f, ∀ᶠ n in (U : Filter ℕ), ∀ hn : n ∈ S, x n hn (f n) = Ideal.Quotient.mk _ (zz f)
def LevelDiamondHeckeModule : Prop := ∀ q m : ℕ, ∃ G : ℕ, ∀ (F : Type) [Field F] [NumberField F] (w : Fin q → HeightOneSpectrum (𝓞 F))
  (l n : ℕ) (ϖ u : ∀ i, (Fv (w i))ˣ) (T N : Type) [CommRing T] [AddCommGroup N] [Module T N]
  (ρ : Representation T (GQ w m) N) (Γ : Type) [Group Γ] (ρΓ : Representation T Γ N) (A : Type) [CommRing A] [Finite A]
  (a : A →+* T), l.Prime → (∀ i, TaylorWilesLocalData₂ (l ^ n) (ϖ i) (u i)) → 0 < m → (l : A) ^ n = 0 → Coind ρ a (MaximalCompactAtQ w m) →
  (∀ γ g x, ρΓ γ (ρ g x) = ρ g (ρΓ γ x)) → letI := weylProductAction q m
  ∃ (R : Type) (_ : CommRing R) (_ : MulSemiringAction (WQ q m) R) (α : MvPolynomial (Fin q × Fin m) T →+* R)
    (δ t : Fin q × Fin m → Rˣ) (L : IwahoriLevelModule A R (MvPolynomial (Fin q × Fin m) T) (Fin q × Fin m) (WQ q m) Γ (C.comp a) α (l ^ n) δ)
    (e₁ : L.M₁ ≃+ fixedVectors₂ ρ (IwahoriPowerSubgroupPi w m (l ^ n))) (e₀ : L.M₀ ≃+ fixedVectors₂ ρ (MaximalCompactAtQ w m)) (γ : Fin G → R),
    Submodule.span (FixedPoints.subring R (WQ q m)) (Set.range γ) = ⊤ ∧
    (∀ (σ : WQ q m) z, σ • (t z : R) = t (σ • z)) ∧ (∀ z, α (X z) = elementarySymmetricValue (fun i => (t (z.1, i) : R)) (z.2.val + 1)) ∧
    (∀ c x, e₁ (α (C c) • x) = c • e₁ x) ∧ (∀ z x, (e₁ ((δ z : R) • x) : N) = ρ (diamondElementPi u z) (e₁ x)) ∧
    (∀ (z : Fin q × Fin m) x, (e₁ ((∏ i ∈ firstS m (z.2.val + 1), (t (z.1, i) : R)) • x) : N) =
      hkG ρ (IwahoriPowerSubgroupPi w m (l ^ n)) (IwahoriPowerSubgroupPi w m (l ^ n)) (piQ ϖ z.1 (firstS m (z.2.val + 1))) (e₁ x)) ∧
    (∀ g x, (e₁ (L.ρ₁ g x) : N) = ρΓ g (e₁ x)) ∧
    (∀ (c : T) y, e₀ ((C c : MvPolynomial (Fin q × Fin m) T) • y) = c • e₀ y) ∧
    (∀ z y, (e₀ ((X z : MvPolynomial (Fin q × Fin m) T) • y) : N) =
      hkG ρ (MaximalCompactAtQ w m) (MaximalCompactAtQ w m) (piQ ϖ z.1 (firstS m (z.2.val + 1))) (e₀ y)) ∧
    ∀ g y, (e₀ (L.ρ₀ g y) : N) = ρΓ g (e₀ y)
def FnQ : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (w : Fin q → HeightOneSpectrum (𝓞 F)) (m : ℕ)
  (𝒢 : Type) [Group 𝒢] (K : Subgroup 𝒢) (D : HyperspecialFactorData w m 𝒢 K) (S I : Type) [CommRing S] (X : I → Multiset 𝒢)
  (a : (Level.triv S (D.lev ⊥)).Act (MvPolynomial I S)) (d : ℕ), IsSys a X → (∀ i, ∀ x ∈ X i, D.p x = 1) →
  ∃ ρ : Representation (MvPolynomial I S) (GQ w m) (Fn a (Fin d → S)),
    (∀ g f x, (ρ g f).val x = f.val (x * D.j g)) ∧ Coind ρ (C : S →+* MvPolynomial I S) (MaximalCompactAtQ w m) ∧
    (∀ J ≤ MaximalCompactAtQ w m, ∀ f : 𝒢 → Fin d → S, (∀ k ∈ D.lev J, ∀ x, f (x * k) = f x) ↔ ∃ f' ∈ fixedVectors₂ ρ J, f'.val = f) ∧
    ∀ J g Z, J ≤ MaximalCompactAtQ w m → D.IsDoubleCosetList J g Z → Finite (J ⧸ TameTaylorWilesSystems.cap J J g) → ∀ f ∈ fixedVectors₂ ρ J,
      (hkG ρ J J g f).val = ArithmeticGroupCohomology.transl _ (opS S Z) f.val
end C
end NormFunctor
end
end
section

open scoped Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing Filter MvPolynomial
open DerivedPatching (Cx cc)
open TameTaylorWilesSystems (firstS)
set_option linter.unusedVariables false

noncomputable section
namespace NormFunctor
variable {l : ℕ} [Fact l.Prime]
abbrev PPa (E : Cf l) (q m : ℕ) (I : Type) : Type := MvPolynomial (I ⊕ Fin q × Fin m) (PS E (q * 1))
abbrev TTa (E : Cf l) (q m : ℕ) (I : Type) : Type := MvPolynomial (I ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin m)) (OE E)
def upA (E : Cf l) (q m : ℕ) (I : Type) : MvPolynomial I (OE E) →+* PPa E q m I :=
  eval₂Hom (C.comp (MvPowerSeries.C : OE E →+* PS E (q * 1))) fun i => X (Sum.inl i)
def LevOut (E : Cf l) (m q D G k : ℕ) [IsLocalRing (PS E (q * 1))] (I : Type) (H₀ : ℕ → Type)
    (K₀ : ℕ → ℕ → PPa E q m I → Prop) (K₁ : TTa E q m I → Prop) : Prop :=
  ∃ (R : Type) (_ : CommRing R) (_ : MulSemiringAction (WQ q m) R) (α : PPa E q m I →+* FixedPoints.subring R (WQ q m))
    (ψ : TTa E q m I →+* R) (t : Fin q × Fin m → Rˣ) (𝔷 : Ideal R) (γ : Fin G → R) (Dc : Cx (FixedPoints.subring R (WQ q m))),
    Submodule.span (FixedPoints.subring R (WQ q m)) (Set.range γ) = ⊤ ∧
    (∀ o, ψ (C o) = α (C (MvPowerSeries.C o))) ∧ (∀ i, ψ (X (Sum.inl i)) = α (X (Sum.inl i))) ∧
    (∀ s, ψ (X (Sum.inr (Sum.inl s))) - (1 + (α (C (etaVariable E s.1)) : R) * ((t s)⁻¹ : Rˣ)) ∈ 𝔷) ∧
    (∀ s : Fin q × Fin m, ψ (X (Sum.inr (Sum.inr s))) = ∏ i ∈ firstS m (s.2.val + 1), (t (s.1, i) : R)) ∧
    (∀ s : Fin q × Fin m, (α (X (Sum.inr s)) : R) = elementarySymmetricValue (fun i => (t (s.1, i) : R)) (s.2.val + 1)) ∧
    TermsFreeOverQuotient Dc (α.comp C) (maximalIdeal (PS E (q * 1)) ^ k) ∧
    (∀ j, Nonempty (Dc.H ((maximalIdeal (PS E (q * 1))).map (α.comp C)) j ≃ H₀ j)) ∧
    (∀ r ≤ k, ∀ j f, α f ∈ Dc.QuotientCohomologyAnnihilator ((augmentationSupMaximalPow E (q * 1) r).map (α.comp C)) j ↔ K₀ r j f) ∧
    ∀ 𝔞 : Ideal (TTa E q m I), (∀ f ∈ 𝔞, K₁ f) → ∀ x : FixedPoints.subring R (WQ q m),
      (x : R) ∈ 𝔞.map ψ ⊔ 𝔷 → ∀ j, (Fintype.card (WQ q m) : FixedPoints.subring R (WQ q m)) * x ^ (D + 1) ∈ Dc.QuotientCohomologyAnnihilator ⊥ j
section
variable {E : Cf l} {m q : ℕ} {I : ℕ → Type}
def constantPolyPiHom (E : Cf l) (q m : ℕ) (I : ℕ → Type) : PS E (q * 1) →+* ∀ n, PPa E q m (I n) := RingHom.pi fun _ => C
def OccursAlongUltrafilter (U : Ultrafilter ℕ) (K₀ : ∀ n, ℕ → ℕ → PPa E q m (I n) → Prop) (y : (∀ n, PPa E q m (I n)) →+* Ql l) (j : ℕ) : Prop :=
  ∀ f : ∀ n, PPa E q m (I n), (∀ r, ∀ᶠ n in (U : Filter ℕ), K₀ n r j (f n)) → y f = 0
def TorPtA (U : Ultrafilter ℕ) (J : ∀ n, Ideal (TTa E q m (I n))) (z : (∀ n, PPa E q m (I n)) →+* Ql l) : Prop :=
  ∃ (E' : Cf l) (hE : E ≤ E') (z' : (∀ n, PPa E q m (I n)) →+* OE E') (t : Fin q × Fin m → (OE E')ˣ),
    FiniteDimensional ℚ_[l] E' ∧ (∀ f, (z' f : Ql l) = z f) ∧
    (∀ s : Fin q × Fin m, z' (fun n => X (Sum.inr s)) = elementarySymmetricValue (fun i => (t (s.1, i) : OE E')) (s.2.val + 1)) ∧
    ∀ k : ℕ, ∃ S ∈ U, ∃ x : ∀ n ∈ S, TTa E q m (I n) →+* IntegersModPrimePow E' k,
      (∀ n hn, J n ≤ RingHom.ker (x n hn) ∧ (∀ o, x n hn (C o) = Ideal.Quotient.mk _ (incO hE o)) ∧
        (∀ s, x n hn (X (Sum.inr (Sum.inl s))) =
          Ideal.Quotient.mk _ (1 + z' (constantPolyPiHom E q m I (etaVariable E s.1)) * ((t s)⁻¹ : (OE E')ˣ))) ∧
        ∀ s : Fin q × Fin m, x n hn (X (Sum.inr (Sum.inr s))) =
          Ideal.Quotient.mk _ (∏ i ∈ firstS m (s.2.val + 1), (t (s.1, i) : OE E'))) ∧
      ∀ i : ∀ n, I n, ∀ᶠ n in (U : Filter ℕ), ∀ hn : n ∈ S,
        x n hn (X (Sum.inl (i n))) = Ideal.Quotient.mk _ (z' fun n => X (Sum.inl (i n)))
end
namespace C
def MidA : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m q D G N₁ : ℕ) [IsLocalRing (PS E (q * 1))] (I : ℕ → Type)
  (H₀ : ℕ → Type) (K₀ : ∀ n, ℕ → ℕ → PPa E q m (I n) → Prop) (K₁ : ∀ n, ℕ → TTa E q m (I n) → Prop)
  (U : Ultrafilter ℕ) (κ : Type) [Fintype κ] [Nonempty κ] (g : ∀ n, ℕ → MvPolynomial (I n) (OE E))
  (J : κ → ∀ n, ℕ → Ideal (TTa E q m (I n))), FiniteDimensional ℚ_[l] E → (U : Filter ℕ) ≤ atTop →
  (∀ j, Finite (H₀ j) ∧ Nonempty (H₀ j) ∧ (D < j → Subsingleton (H₀ j))) →
  (∀ k > 0, ∃ b₀, ∀ b ≥ b₀, ∃ n₀, ∀ n ≥ n₀, LevOut E m q D G k (I n) H₀ (K₀ n) (K₁ n b)) →
  (∀ n, ∀ b ≤ n, ∀ f ∈ (Ideal.span {rename Sum.inl (g n b)} * ∏ i, J i n b) ^ N₁, K₁ n b f) →
  ∃ (b : ℕ → ℕ) (𝔓 : Ideal (∀ n, PPa E q m (I n))), Tendsto b atTop atTop ∧ (∀ n, b n ≤ n) ∧
    RingHom.Finite (A := PS E (q * 1)) (B := (∀ n, PPa E q m (I n)) ⧸ 𝔓) ((Ideal.Quotient.mk 𝔓).comp (constantPolyPiHom E q m I)) ∧
    (∀ y, AugPt (constantPolyPiHom E q m I) y → 𝔓 ≤ RingHom.ker y → ∃ j, OccursAlongUltrafilter U K₀ y j) ∧
    (∀ y (a d₀ : ℕ), AugPt (constantPolyPiHom E q m I) y → (∃ j, OccursAlongUltrafilter U K₀ y j) → (∀ j, OccursAlongUltrafilter U K₀ y j → a ≤ j ∧ j ≤ a + d₀) →
      ∃ x : Ideal (∀ n, PPa E q m (I n)), x.IsPrime ∧ x ≤ RingHom.ker y ∧ 𝔓 ≤ x ∧
        ((q * 1 - d₀ + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim ((∀ n, PPa E q m (I n)) ⧸ x)) ∧
    (∀ f : ∀ n, PPa E q m (I n), (∀ᶠ n in (U : Filter ℕ), f n = 0) → f ∈ 𝔓) ∧
    ∀ z : (∀ n, PPa E q m (I n)) →+* Ql l, (∀ o : OE E, z (constantPolyPiHom E q m I (MvPowerSeries.C o)) = o) → 𝔓 ≤ RingHom.ker z →
      z (fun n => upA E q m (I n) (g n (b n))) ≠ 0 → ∃ i, TorPtA U (fun n => J i n (b n)) z
end C
end NormFunctor
end
end
section

open scoped Classical NumberField Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing IsDedekindDomain Filter MvPolynomial
open DerivedPatching (Cx cc)
open TameTaylorWilesSystems (Fv Gv firstS)
open ArithmeticGroupCohomology (Level Fn)
set_option linter.unusedVariables false

noncomputable section
namespace NormFunctor
variable {l : ℕ} [Fact l.Prime]
section
variable {E : Cf l} {F : Type} [Field F] [NumberField F] {m q : ℕ} {𝒢 Γ : Type} [Group 𝒢] [Group Γ] {K : Subgroup 𝒢}
  {I₀ : Type} {X₀ : I₀ → Multiset 𝒢} (Y : ∀ n, TaylorWilesLevelData E F m q n 𝒢 K X₀)
  (a₀ : (Level.triv (OE E) K).Act (MvPolynomial I₀ (OE E))) (ι : Γ →* 𝒢) {d : ℕ} (W : Γ →* Matrix (Fin d) (Fin d) (OE E))
def constantLevelPolyPiHom : PS E (q * 1) →+* ∀ n, (Y n).PP := RingHom.pi fun _ => C
def OccursInLevelCohomology (U : Ultrafilter ℕ) (y : (∀ n, (Y n).PP) →+* Ql l) (j : ℕ) : Prop :=
  ∀ f : ∀ n, (Y n).PP, (∀ r, ∀ᶠ n in (U : Filter ℕ), AnnihilatesLatticeCohomology a₀ ι W (IntegersModMaximalPow E r) j ((Y n).β (f n))) → y f = 0
def TorPt (U : Ultrafilter ℕ) (J : ∀ n, Ideal (Y n).T₁) (z : (∀ n, (Y n).PP) →+* Ql l) : Prop :=
  ∃ (E' : Cf l) (hE : E ≤ E') (z' : (∀ n, (Y n).PP) →+* OE E') (t : Fin q × Fin m → (OE E')ˣ),
    FiniteDimensional ℚ_[l] E' ∧ (∀ f, (z' f : Ql l) = z f) ∧
    (∀ s : Fin q × Fin m, z' (fun n => X (Sum.inr s)) = elementarySymmetricValue (fun i => (t (s.1, i) : OE E')) (s.2.val + 1)) ∧
    ∀ k : ℕ, ∃ S ∈ U, ∃ x : ∀ n ∈ S, (Y n).T₁ →+* IntegersModPrimePow E' k,
      (∀ n hn, J n ≤ RingHom.ker (x n hn) ∧ (∀ o, x n hn (C o) = Ideal.Quotient.mk _ (incO hE o)) ∧
        (∀ s, x n hn (X (Sum.inr (Sum.inl s))) =
          Ideal.Quotient.mk _ (1 + z' (constantLevelPolyPiHom Y (etaVariable E s.1)) * ((t s)⁻¹ : (OE E')ˣ))) ∧
        ∀ s : Fin q × Fin m, x n hn (X (Sum.inr (Sum.inr s))) =
          Ideal.Quotient.mk _ (∏ i ∈ firstS m (s.2.val + 1), (t (s.1, i) : OE E'))) ∧
      ∀ i : ∀ n, (Y n).I, ∀ᶠ n in (U : Filter ℕ), ∀ hn : n ∈ S,
        x n hn (X (Sum.inl (i n))) = Ideal.Quotient.mk _ (z' fun n => X (Sum.inl (i n)))
end

namespace C
def OneLev : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m q D : ℕ) [IsLocalRing (PS E (q * 1))],
  FiniteDimensional ℚ_[l] E → 0 < m → ∃ G : ℕ, ∀ k > 0, ∃ b₀, ∀ b ≥ b₀, ∃ n₀, ∀ n ≥ n₀,
  ∀ (F : Type) [Field F] [NumberField F] (𝒢 Γ : Type) [Group 𝒢] [Group Γ] (K : Subgroup 𝒢) (I₀ : Type) (X₀ : I₀ → Multiset 𝒢)
  (Y : TaylorWilesLevelData E F m q n 𝒢 K X₀) (a₀ : (Level.triv (OE E) K).Act (MvPolynomial I₀ (OE E))) (ι : Γ →* 𝒢) (d : ℕ)
  (W : Γ →* Matrix (Fin d) (Fin d) (OE E)), IsSys a₀ X₀ → FinAt E ι W K D → FinAt E ι W (Y.D.lev (IwQ Y.w m)) D →
  ∃ (R : Type) (_ : CommRing R) (_ : MulSemiringAction (WQ q m) R) (α : Y.PP →+* FixedPoints.subring R (WQ q m))
    (ψ : Y.T₁ →+* R) (t : Fin q × Fin m → Rˣ) (𝔷 : Ideal R) (γ : Fin G → R) (Dc : Cx (FixedPoints.subring R (WQ q m))),
    Submodule.span (FixedPoints.subring R (WQ q m)) (Set.range γ) = ⊤ ∧
    (∀ o, ψ (C o) = α (C (MvPowerSeries.C o))) ∧ (∀ i, ψ (X (Sum.inl i)) = α (X (Sum.inl i))) ∧
    (∀ s, ψ (X (Sum.inr (Sum.inl s))) - (1 + (α (C (etaVariable E s.1)) : R) * ((t s)⁻¹ : Rˣ)) ∈ 𝔷) ∧
    (∀ s : Fin q × Fin m, ψ (X (Sum.inr (Sum.inr s))) = ∏ i ∈ firstS m (s.2.val + 1), (t (s.1, i) : R)) ∧
    (∀ s : Fin q × Fin m, (α (X (Sum.inr s)) : R) = elementarySymmetricValue (fun i => (t (s.1, i) : R)) (s.2.val + 1)) ∧
    TermsFreeOverQuotient Dc (α.comp C) (maximalIdeal (PS E (q * 1)) ^ k) ∧
    (∀ j, Nonempty (Dc.H ((maximalIdeal (PS E (q * 1))).map (α.comp C)) j ≃
      AutomorphicCohomology.coefficientCohomology (Level.triv (OE E) K).scalarHeckeAction (latticeRepBaseChange W (IntegersModMaximalPow E 1)) ι j)) ∧
    (∀ r ≤ k, ∀ j f, α f ∈ Dc.QuotientCohomologyAnnihilator ((augmentationSupMaximalPow E (q * 1) r).map (α.comp C)) j ↔ AnnihilatesLatticeCohomology a₀ ι W (IntegersModMaximalPow E r) j (Y.β f)) ∧
    ∀ 𝔞 : Ideal Y.T₁, (∀ f ∈ 𝔞, ∀ j, AnnihilatesLatticeCohomology Y.a₁ ι W (IntegersModPrimePow E b) j f) → ∀ x : FixedPoints.subring R (WQ q m),
      (x : R) ∈ 𝔞.map ψ ⊔ 𝔷 → ∀ j, (Fintype.card (WQ q m) : FixedPoints.subring R (WQ q m)) * x ^ (D + 1) ∈ Dc.QuotientCohomologyAnnihilator ⊥ j
def Mid : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (F : Type) [Field F] [NumberField F] (m q D N₁ : ℕ) (𝒢 Γ : Type)
  [Group 𝒢] [Group Γ] (K : Subgroup 𝒢) (I₀ : Type) (X₀ : I₀ → Multiset 𝒢) (Y : ∀ n, TaylorWilesLevelData E F m q n 𝒢 K X₀)
  (a₀ : (Level.triv (OE E) K).Act (MvPolynomial I₀ (OE E))) (ι : Γ →* 𝒢) (d : ℕ) (W : Γ →* Matrix (Fin d) (Fin d) (OE E))
  (U : Ultrafilter ℕ) (κ : Type) [Fintype κ] [Nonempty κ] (g : ∀ n, ℕ → MvPolynomial (Y n).I (OE E))
  (J : κ → ∀ n, ℕ → Ideal (Y n).T₁), FiniteDimensional ℚ_[l] E → 0 < m → (U : Filter ℕ) ≤ atTop → IsSys a₀ X₀ →
  FinAt E ι W K D → (∀ n, FinAt E ι W ((Y n).D.lev (IwQ (Y n).w m)) D) →
  (∀ n, ∀ b ≤ n, ∀ f ∈ (Ideal.span {rename Sum.inl (g n b)} * ∏ i, J i n b) ^ N₁, ∀ j, AnnihilatesLatticeCohomology (Y n).a₁ ι W (IntegersModPrimePow E b) j f) →
  ∃ (b : ℕ → ℕ) (𝔓 : Ideal (∀ n, (Y n).PP)), Tendsto b atTop atTop ∧ (∀ n, b n ≤ n) ∧
    RingHom.Finite (A := PS E (q * 1)) (B := (∀ n, (Y n).PP) ⧸ 𝔓) ((Ideal.Quotient.mk 𝔓).comp (constantLevelPolyPiHom Y)) ∧
    (∀ y, AugPt (constantLevelPolyPiHom Y) y → 𝔓 ≤ RingHom.ker y → ∃ j, OccursInLevelCohomology Y a₀ ι W U y j) ∧
    (∀ y (a d₀ : ℕ), AugPt (constantLevelPolyPiHom Y) y → (∃ j, OccursInLevelCohomology Y a₀ ι W U y j) → (∀ j, OccursInLevelCohomology Y a₀ ι W U y j → a ≤ j ∧ j ≤ a + d₀) →
      ∃ x : Ideal (∀ n, (Y n).PP), x.IsPrime ∧ x ≤ RingHom.ker y ∧ 𝔓 ≤ x ∧
        ((q * 1 - d₀ + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim ((∀ n, (Y n).PP) ⧸ x)) ∧
    (∀ f : ∀ n, (Y n).PP, (∀ᶠ n in (U : Filter ℕ), f n = 0) → f ∈ 𝔓) ∧
    ∀ z : (∀ n, (Y n).PP) →+* Ql l, (∀ o : OE E, z (constantLevelPolyPiHom Y (MvPowerSeries.C o)) = o) → 𝔓 ≤ RingHom.ker z →
      z (fun n => (Y n).up (g n (b n))) ≠ 0 → ∃ i, TorPt Y U (fun n => J i n (b n)) z
def LimitHeckeSystemsComparison : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (F : Type) [Field F] [NumberField F] (m q D : ℕ) (𝒢 Γ : Type)
  [Group 𝒢] [Group Γ] (K : Subgroup 𝒢) (I₀ : Type) (X₀ : I₀ → Multiset 𝒢) (Y : ∀ n, TaylorWilesLevelData E F m q n 𝒢 K X₀)
  (a₀ : (Level.triv (OE E) K).Act (MvPolynomial I₀ (OE E))) (ι : Γ →* 𝒢) (d : ℕ) (W : Γ →* Matrix (Fin d) (Fin d) (OE E))
  (U : Ultrafilter ℕ) (j : ℕ), FiniteDimensional ℚ_[l] E → FinAt E ι W K D →
  (∀ y, AugPt (constantLevelPolyPiHom Y) y → OccursInLevelCohomology Y a₀ ι W U y j → ∃ θ : MvPolynomial I₀ (OE E) →+* Ql l, (∀ o, θ (C o) = o) ∧
    (∀ f, (∀ r, AnnihilatesLatticeCohomology a₀ ι W (IntegersModMaximalPow E r) j f) → θ f = 0) ∧ ∀ f t, (∀ᶠ n in (U : Filter ℕ), (Y n).β (f n) = t) → θ t = y f) ∧
  ∀ θ : MvPolynomial I₀ (OE E) →+* OE E, (∀ o, θ (C o) = o) →
    (∀ f, (∀ r, AnnihilatesLatticeCohomology a₀ ι W (IntegersModMaximalPow E r) j f) → θ f = 0) → ∃ y : (∀ n, (Y n).PP) →+* OE E,
      (∀ f, Tendsto (fun n => (θ ((Y n).β (f n)) : Ql l)) (U : Filter ℕ) (nhds (y f : Ql l))) ∧
      OccursInLevelCohomology Y a₀ ι W U ((OE E).subtype.comp y) j
end C
end NormFunctor
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing Filter
open DerivedPatching (Cx)

noncomputable section
namespace NormFunctor.PatchedHeckeIdealProducts

theorem mulSup {R : Type} [CommRing R] {A B Z : Ideal R} {a b : R} (ha : a ∈ A ⊔ Z) (hb : b ∈ B ⊔ Z) :
    a * b ∈ A * B ⊔ Z := by
  obtain ⟨a₁, ha₁, z₁, hz₁, rfl⟩ := Submodule.mem_sup.1 ha
  obtain ⟨b₁, hb₁, z₂, hz₂, rfl⟩ := Submodule.mem_sup.1 hb
  exact Submodule.mem_sup.2 ⟨a₁ * b₁, Ideal.mul_mem_mul ha₁ hb₁, a₁ * z₂ + z₁ * (b₁ + z₂),
    Z.add_mem (Z.mul_mem_left _ hz₂) (Z.mul_mem_right _ hz₁), by ring⟩

theorem prodSup {R T κ : Type} [CommRing R] [CommRing T] (ψ : T →+* R) (s : Finset κ) (J : κ → Ideal T)
    (Z : Ideal R) (b : κ → R) (h : ∀ i ∈ s, b i ∈ (J i).map ψ ⊔ Z) :
    ∏ i ∈ s, b i ∈ (∏ i ∈ s, J i).map ψ ⊔ Z := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Ideal.one_eq_top, Ideal.map_top]; exact Ideal.mem_sup_left Submodule.mem_top
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Ideal.map_mul]
    exact mulSup (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem powSup {R : Type} [CommRing R] {A Z : Ideal R} {x : R} (hx : x ∈ A ⊔ Z) (N : ℕ) : x ^ N ∈ A ^ N ⊔ Z := by
  induction N with
  | zero => simp
  | succ N ih => rw [pow_succ, pow_succ]; exact mulSup ih hx

theorem mul_mem_cohomologyAnnihilator {T : Type} [CommRing T] (C : Cx T) (𝔟 : Ideal T) (j : ℕ) {f : T} (g : T) (hf : f ∈ C.QuotientCohomologyAnnihilator 𝔟 j) :
    g * f ∈ C.QuotientCohomologyAnnihilator 𝔟 j := fun v hv => by
  rw [mul_smul]; exact Submodule.smul_mem _ g (hf v hv)

theorem cohomologyAnnihilator_zero {T : Type} [CommRing T] (C : Cx T) (𝔟 : Ideal T) (j : ℕ) : (0 : T) ∈ C.QuotientCohomologyAnnihilator 𝔟 j := fun v _ => by
  rw [zero_smul]; exact Submodule.zero_mem _

def greatestIndexLe (N : ℕ → ℕ) (n : ℕ) : ℕ := Nat.findGreatest (fun k => 0 < k ∧ N k ≤ n) n

theorem kapNSpec (N : ℕ → ℕ) (n : ℕ) (h : 0 < greatestIndexLe N n) : N (greatestIndexLe N n) ≤ n :=
  (Nat.findGreatest_of_ne_zero (P := fun k => 0 < k ∧ N k ≤ n) rfl h.ne').2

theorem kapNTend (N : ℕ → ℕ) : Tendsto (greatestIndexLe N) atTop atTop := by
  refine tendsto_atTop.2 fun k => eventually_atTop.2 ⟨max (k + 1) (N (k + 1)), fun n hn => ?_⟩
  have h1 : k + 1 ≤ n := le_trans (le_max_left _ _) hn
  have h2 : N (k + 1) ≤ n := le_trans (le_max_right _ _) hn
  exact Nat.le_of_succ_le (Nat.le_findGreatest (P := fun k => 0 < k ∧ N k ≤ n) h1 ⟨Nat.succ_pos k, h2⟩)

def bLev (B N : ℕ → ℕ) (n : ℕ) : ℕ := if 0 < greatestIndexLe N n then B (greatestIndexLe N n) else 0

theorem bLevLe (B N : ℕ → ℕ) (h : ∀ k, B k ≤ N k) (n : ℕ) : bLev B N n ≤ n := by
  unfold bLev; split_ifs with hk
  · exact (h _).trans (kapNSpec N n hk)
  · exact Nat.zero_le n

theorem bLevTend (B N : ℕ → ℕ) (h : ∀ k, k ≤ B k) : Tendsto (bLev B N) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (kapNTend N)
  filter_upwards [(kapNTend N).eventually_ge_atTop 1] with n hn
  simp only [bLev, if_pos (show 0 < greatestIndexLe N n by omega)]
  exact h _

theorem map_esymm_fin₃ {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {m : ℕ} (t : Fin m → R) (k : ℕ) :
    φ (elementarySymmetricValue t k) = elementarySymmetricValue (fun i => φ (t i)) k := by
  simp [elementarySymmetricValue, map_sum, map_prod]

variable {l : ℕ} [Fact l.Prime]
theorem homEq {E : Cf l} (fd : FiniteDimensional ℚ_[l] E) (k : ℕ) : ∃ T : Finset (OE E),
    ∀ (A : Type) [CommRing A] (φ φ' : OE E →+* A), (l : A) ^ k = 0 → (∀ t ∈ T, φ t = φ' t) → φ = φ' := by
  have hne : (((l : OE E) ^ k : OE E) : Ql l) ≠ 0 := by
    push_cast; exact pow_ne_zero _ l_ne
  obtain ⟨T, hT⟩ := net fd (norm_pos_iff.2 hne)
  refine ⟨T, fun A _ φ φ' hl h => RingHom.ext fun o => ?_⟩
  obtain ⟨t, ht, h'⟩ := hT o
  obtain ⟨c, hc⟩ := dvd_of_norm hne h'.le
  have e : o = t + (l : OE E) ^ k * c := by rw [← hc]; ring
  rw [e, map_add, map_add, map_mul, map_mul, map_pow, map_pow, map_natCast, map_natCast, hl, h t ht]
  simp
end NormFunctor.PatchedHeckeIdealProducts
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing Filter MvPolynomial
open DerivedPatching (Cx cc)
open ArithmeticGroupCohomology (Level)
set_option linter.unusedVariables false

noncomputable section
namespace NormFunctor.TowerOccurrenceComparison

theorem finComap {A P H : Type} [CommRing A] [IsNoetherianRing A] [CommRing P] [CommRing H] (σ : A →+* P)
    (s : A →+* H) (φ : P →+* H) (hs : φ.comp σ = s) (𝔄 : Ideal H) (hf : ((Ideal.Quotient.mk 𝔄).comp s).Finite) :
    ((Ideal.Quotient.mk (𝔄.comap φ).radical).comp σ).Finite := by
  have h1 : ((Ideal.Quotient.mk (𝔄.comap φ)).comp σ).Finite := by
    let _ := ((Ideal.Quotient.mk (𝔄.comap φ)).comp σ).toAlgebra
    let _ := ((Ideal.Quotient.mk 𝔄).comp s).toAlgebra
    have : Module.Finite A (H ⧸ 𝔄) := hf
    have : IsNoetherian A (H ⧸ 𝔄) := isNoetherian_of_isNoetherianRing_of_finite A _
    let L : (P ⧸ 𝔄.comap φ) →ₗ[A] (H ⧸ 𝔄) :=
      { toFun := Ideal.quotientMap 𝔄 φ le_rfl
        map_add' := map_add _
        map_smul' := fun a x => by
          simp only [Algebra.smul_def, RingHom.algebraMap_toAlgebra, map_mul, RingHom.comp_apply,
            Ideal.quotientMap_mk, RingHom.id_apply, ← hs] }
    exact Module.Finite.of_injective L (Ideal.quotientMap_injective)
  have e : (Ideal.Quotient.mk (𝔄.comap φ).radical).comp σ =
      (Ideal.Quotient.factor (Ideal.le_radical : 𝔄.comap φ ≤ _)).comp ((Ideal.Quotient.mk (𝔄.comap φ)).comp σ) :=
    RingHom.ext fun _ => rfl
  rw [e]
  refine RingHom.Finite.comp (RingHom.Finite.of_surjective _ fun x => ?_) h1
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨Ideal.Quotient.mk _ p, rfl⟩

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F : Type} [Field F] [NumberField F] {m q D : ℕ} {𝒢 Γ : Type}
  [Group 𝒢] [Group Γ] {K : Subgroup 𝒢} {I₀ : Type} {X₀ : I₀ → Multiset 𝒢} {Y : ∀ n, TaylorWilesLevelData E F m q n 𝒢 K X₀}
  {a₀ : (Level.triv (OE E) K).Act (MvPolynomial I₀ (OE E))} {ι : Γ →* 𝒢} {d : ℕ}
  {W : Γ →* Matrix (Fin d) (Fin d) (OE E)} {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)]
  [∀ n, MulSemiringAction (WQ q m) (R n)] (α : ∀ n, (Y n).PP →+* FixedPoints.subring (R n) (WQ q m))
  (Dc : ∀ n, Cx (FixedPoints.subring (R n) (WQ q m))) (kapN : ℕ → ℕ)

def aProd : (∀ n, (Y n).PP) →+* ∀ n, FixedPoints.subring (R n) (WQ q m) :=
  RingHom.pi fun n => (α n).comp (Pi.evalRingHom _ n)

def normComplexTower (hU : (U : Filter ℕ) ≤ atTop) (hk : Tendsto kapN atTop atTop) (hfin : FinAt E ι W K D)
    (hF : ∀ n, 0 < kapN n → TermsFreeOverQuotient (Dc n) ((α n).comp C) (maximalIdeal (PS E (q * 1)) ^ kapN n))
    (hH : ∀ n, 0 < kapN n → ∀ j, Nonempty ((Dc n).H ((maximalIdeal (PS E (q * 1))).map ((α n).comp C)) j ≃
      AutomorphicCohomology.coefficientCohomology (Level.triv (OE E) K).scalarHeckeAction (latticeRepBaseChange W (IntegersModMaximalPow E 1)) ι j)) :
    Tower E (q * 1) D U (fun n => FixedPoints.subring (R n) (WQ q m)) (fun n => (α n).comp C) where
  κ := kapN
  c j := Nat.card (AutomorphicCohomology.coefficientCohomology (Level.triv (OE E) K).scalarHeckeAction (latticeRepBaseChange W (IntegersModMaximalPow E 1)) ι j)
  C := Dc
  lim := hk.mono_left hU
  good := by
    filter_upwards [hU (hk.eventually_ge_atTop 1)] with n hn
    refine ⟨hF n hn, fun j => ?_, fun j hj => ?_⟩
    · obtain ⟨e⟩ := hH n hn j
      have := (hfin j).1
      exact ⟨Finite.of_equiv _ e.symm, Nat.card_congr e⟩
    · have := (hfin j).2 hj
      exact Nat.card_of_subsingleton 0

theorem occurs_iff_occursInLevelCohomology (hU : (U : Filter ℕ) ≤ atTop) (hk : Tendsto kapN atTop atTop) (hfin : FinAt E ι W K D)
    (hF : ∀ n, 0 < kapN n → TermsFreeOverQuotient (Dc n) ((α n).comp C) (maximalIdeal (PS E (q * 1)) ^ kapN n))
    (hH : ∀ n, 0 < kapN n → ∀ j, Nonempty ((Dc n).H ((maximalIdeal (PS E (q * 1))).map ((α n).comp C)) j ≃
      AutomorphicCohomology.coefficientCohomology (Level.triv (OE E) K).scalarHeckeAction (latticeRepBaseChange W (IntegersModMaximalPow E 1)) ι j))
    (hA : ∀ n, 0 < kapN n → ∀ r ≤ kapN n, ∀ j f, α n f ∈ (Dc n).QuotientCohomologyAnnihilator ((augmentationSupMaximalPow E (q * 1) r).map ((α n).comp C)) j ↔
      AnnihilatesLatticeCohomology a₀ ι W (IntegersModMaximalPow E r) j ((Y n).β f)) (y : (∀ n, (Y n).PP) →+* Ql l) (j : ℕ) :
    (normComplexTower α Dc kapN hU hk hfin hF hH).OccursInFibre (aProd α) y j ↔ OccursInLevelCohomology Y a₀ ι W U y j := by
  unfold Tower.OccursInFibre Tower.Kill OccursInLevelCohomology
  refine forall_congr' fun f => imp_congr_left (forall_congr' fun r => Filter.eventually_congr ?_)
  filter_upwards [hU (hk.eventually_ge_atTop (max r 1))] with n hn
  exact hA n (by omega) r (by omega) j (f n)

theorem exists_ideal_normComplexTower_mem_radical (h2 : C.AbstractAutomorphicPatching) (hE : FiniteDimensional ℚ_[l] E) (hU : (U : Filter ℕ) ≤ atTop)
    (hk : Tendsto kapN atTop atTop) (hfin : FinAt E ι W K D)
    (hF : ∀ n, 0 < kapN n → TermsFreeOverQuotient (Dc n) ((α n).comp C) (maximalIdeal (PS E (q * 1)) ^ kapN n))
    (hH : ∀ n, 0 < kapN n → ∀ j, Nonempty ((Dc n).H ((maximalIdeal (PS E (q * 1))).map ((α n).comp C)) j ≃
      AutomorphicCohomology.coefficientCohomology (Level.triv (OE E) K).scalarHeckeAction (latticeRepBaseChange W (IntegersModMaximalPow E 1)) ι j))
    (hA : ∀ n, 0 < kapN n → ∀ r ≤ kapN n, ∀ j f, α n f ∈ (Dc n).QuotientCohomologyAnnihilator ((augmentationSupMaximalPow E (q * 1) r).map ((α n).comp C)) j ↔
      AnnihilatesLatticeCohomology a₀ ι W (IntegersModMaximalPow E r) j ((Y n).β f)) :
    ∃ 𝔄 : Ideal (∀ n, FixedPoints.subring (R n) (WQ q m)),
    ((Ideal.Quotient.mk 𝔄).comp (RingHom.pi fun n => (α n).comp C)).Finite ∧ Intl U (fun n => (α n).comp C) 𝔄 ∧
    (∀ f : ∀ n, FixedPoints.subring (R n) (WQ q m), (∀ᶠ n in (U : Filter ℕ), ∀ j, f n ∈ (Dc n).QuotientCohomologyAnnihilator ⊥ j) →
      f ∈ 𝔄.radical) ∧
    RingHom.Finite (A := PS E (q * 1)) (B := (∀ n, (Y n).PP) ⧸ (𝔄.comap (aProd α)).radical)
      ((Ideal.Quotient.mk (𝔄.comap (aProd α)).radical).comp (constantLevelPolyPiHom Y)) ∧
    (∀ y, AugPt (constantLevelPolyPiHom Y) y → (𝔄.comap (aProd α)).radical ≤ RingHom.ker y → ∃ j, OccursInLevelCohomology Y a₀ ι W U y j) ∧
    (∀ y (a d₀ : ℕ), AugPt (constantLevelPolyPiHom Y) y → (∃ j, OccursInLevelCohomology Y a₀ ι W U y j) →
      (∀ j, OccursInLevelCohomology Y a₀ ι W U y j → a ≤ j ∧ j ≤ a + d₀) →
      ∃ x : Ideal (∀ n, (Y n).PP), x.IsPrime ∧ x ≤ RingHom.ker y ∧ (𝔄.comap (aProd α)).radical ≤ x ∧
        ((q * 1 - d₀ + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim ((∀ n, (Y n).PP) ⧸ x)) ∧
    (∀ f : ∀ n, (Y n).PP, (∀ᶠ n in (U : Filter ℕ), f n = 0) → f ∈ (𝔄.comap (aProd α)).radical) := by
  obtain ⟨𝔄, hfi, hin, hrad, hP⟩ := h2 l E (q * 1) D U (fun n => FixedPoints.subring (R n) (WQ q m))
    (fun n => (α n).comp C) (normComplexTower α Dc kapN hU hk hfin hF hH) hE
  have hs : (aProd α).comp (constantLevelPolyPiHom Y) = RingHom.pi fun n => (α n).comp C := RingHom.ext fun _ => rfl
  obtain ⟨hocc, hdep⟩ := hP ((n : ℕ) → (Y n).PP) (constantLevelPolyPiHom Y) (aProd α) hs
  have io := occurs_iff_occursInLevelCohomology α Dc kapN hU hk hfin hF hH hA
  have : IsNoetherianRing (PS E (q * 1)) := (LocalLiftingRing.A.mvPowerSeriesCompleteLocal hE (Fin (q * 1))).noeth
  refine ⟨𝔄, hfi, hin, hrad, finComap _ _ _ hs 𝔄 hfi, fun y hy hle => ?_, fun y a d₀ hy he hr => ?_,
    fun f hf => ?_⟩
  · obtain ⟨j, hj⟩ := hocc y hy (Ideal.le_radical.trans hle)
    exact ⟨j, (io y j).1 hj⟩
  · obtain ⟨x, hx, h1, h3, h4⟩ := hdep y a d₀ hy (he.imp fun j h => (io y j).2 h) fun j h => hr j ((io y j).1 h)
    exact ⟨x, hx, h1, hx.radical_le_iff.2 h3, h4⟩
  · rw [← Ideal.comap_radical]
    refine hrad _ ?_
    filter_upwards [hf] with n hn j
    show α n (f n) ∈ _
    rw [hn, map_zero]
    exact PatchedHeckeIdealProducts.cohomologyAnnihilator_zero _ _ _
end NormFunctor.TowerOccurrenceComparison
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing Filter MvPolynomial
open DerivedPatching (Cx cc)
set_option linter.unusedVariables false

noncomputable section
namespace NormFunctor.ProductTowerCondition
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q D : ℕ} {I : ℕ → Type} {H₀ : ℕ → Type}
  {K₀ : ∀ n, ℕ → ℕ → PPa E q m (I n) → Prop} {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)]
  [∀ n, MulSemiringAction (WQ q m) (R n)] (α : ∀ n, PPa E q m (I n) →+* FixedPoints.subring (R n) (WQ q m))
  (Dc : ∀ n, Cx (FixedPoints.subring (R n) (WQ q m))) (kapN : ℕ → ℕ)

def aProd : (∀ n, PPa E q m (I n)) →+* ∀ n, FixedPoints.subring (R n) (WQ q m) :=
  RingHom.pi fun n => (α n).comp (Pi.evalRingHom _ n)

def complexTower (hU : (U : Filter ℕ) ≤ atTop) (hk : Tendsto kapN atTop atTop)
    (hfin : ∀ j, Finite (H₀ j) ∧ Nonempty (H₀ j) ∧ (D < j → Subsingleton (H₀ j)))
    (hF : ∀ n, 0 < kapN n → TermsFreeOverQuotient (Dc n) ((α n).comp C) (maximalIdeal (PS E (q * 1)) ^ kapN n))
    (hH : ∀ n, 0 < kapN n → ∀ j, Nonempty ((Dc n).H ((maximalIdeal (PS E (q * 1))).map ((α n).comp C)) j ≃ H₀ j)) :
    Tower E (q * 1) D U (fun n => FixedPoints.subring (R n) (WQ q m)) (fun n => (α n).comp C) where
  κ := kapN
  c j := Nat.card (H₀ j)
  C := Dc
  lim := hk.mono_left hU
  good := by
    filter_upwards [hU (hk.eventually_ge_atTop 1)] with n hn
    refine ⟨hF n hn, fun j => ?_, fun j hj => ?_⟩
    · obtain ⟨e⟩ := hH n hn j
      have := (hfin j).1
      exact ⟨Finite.of_equiv _ e.symm, Nat.card_congr e⟩
    · have := (hfin j).2.2 hj
      exact Nat.card_of_subsingleton (hfin j).2.1.some

theorem occurs_iff_occursAlongUltrafilter (hU : (U : Filter ℕ) ≤ atTop) (hk : Tendsto kapN atTop atTop)
    (hfin : ∀ j, Finite (H₀ j) ∧ Nonempty (H₀ j) ∧ (D < j → Subsingleton (H₀ j)))
    (hF : ∀ n, 0 < kapN n → TermsFreeOverQuotient (Dc n) ((α n).comp C) (maximalIdeal (PS E (q * 1)) ^ kapN n))
    (hH : ∀ n, 0 < kapN n → ∀ j, Nonempty ((Dc n).H ((maximalIdeal (PS E (q * 1))).map ((α n).comp C)) j ≃ H₀ j))
    (hA : ∀ n, 0 < kapN n → ∀ r ≤ kapN n, ∀ j f, α n f ∈ (Dc n).QuotientCohomologyAnnihilator ((augmentationSupMaximalPow E (q * 1) r).map ((α n).comp C)) j ↔
      K₀ n r j f) (y : (∀ n, PPa E q m (I n)) →+* Ql l) (j : ℕ) :
    (complexTower α Dc kapN hU hk hfin hF hH).OccursInFibre (aProd α) y j ↔ OccursAlongUltrafilter U K₀ y j := by
  unfold Tower.OccursInFibre Tower.Kill OccursAlongUltrafilter
  refine forall_congr' fun f => imp_congr_left (forall_congr' fun r => Filter.eventually_congr ?_)
  filter_upwards [hU (hk.eventually_ge_atTop (max r 1))] with n hn
  exact hA n (by omega) r (by omega) j (f n)

theorem exists_ideal_complexTower_mem_radical (h2 : C.AbstractAutomorphicPatching) (hE : FiniteDimensional ℚ_[l] E) (hU : (U : Filter ℕ) ≤ atTop)
    (hk : Tendsto kapN atTop atTop) (hfin : ∀ j, Finite (H₀ j) ∧ Nonempty (H₀ j) ∧ (D < j → Subsingleton (H₀ j)))
    (hF : ∀ n, 0 < kapN n → TermsFreeOverQuotient (Dc n) ((α n).comp C) (maximalIdeal (PS E (q * 1)) ^ kapN n))
    (hH : ∀ n, 0 < kapN n → ∀ j, Nonempty ((Dc n).H ((maximalIdeal (PS E (q * 1))).map ((α n).comp C)) j ≃ H₀ j))
    (hA : ∀ n, 0 < kapN n → ∀ r ≤ kapN n, ∀ j f, α n f ∈ (Dc n).QuotientCohomologyAnnihilator ((augmentationSupMaximalPow E (q * 1) r).map ((α n).comp C)) j ↔
      K₀ n r j f) :
    ∃ 𝔄 : Ideal (∀ n, FixedPoints.subring (R n) (WQ q m)),
    ((Ideal.Quotient.mk 𝔄).comp (RingHom.pi fun n => (α n).comp C)).Finite ∧ Intl U (fun n => (α n).comp C) 𝔄 ∧
    (∀ f : ∀ n, FixedPoints.subring (R n) (WQ q m), (∀ᶠ n in (U : Filter ℕ), ∀ j, f n ∈ (Dc n).QuotientCohomologyAnnihilator ⊥ j) →
      f ∈ 𝔄.radical) ∧
    RingHom.Finite (A := PS E (q * 1)) (B := (∀ n, PPa E q m (I n)) ⧸ (𝔄.comap (aProd α)).radical)
      ((Ideal.Quotient.mk (𝔄.comap (aProd α)).radical).comp (constantPolyPiHom E q m I)) ∧
    (∀ y, AugPt (constantPolyPiHom E q m I) y → (𝔄.comap (aProd α)).radical ≤ RingHom.ker y → ∃ j, OccursAlongUltrafilter U K₀ y j) ∧
    (∀ y (a d₀ : ℕ), AugPt (constantPolyPiHom E q m I) y → (∃ j, OccursAlongUltrafilter U K₀ y j) →
      (∀ j, OccursAlongUltrafilter U K₀ y j → a ≤ j ∧ j ≤ a + d₀) →
      ∃ x : Ideal (∀ n, PPa E q m (I n)), x.IsPrime ∧ x ≤ RingHom.ker y ∧ (𝔄.comap (aProd α)).radical ≤ x ∧
        ((q * 1 - d₀ + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim ((∀ n, PPa E q m (I n)) ⧸ x)) ∧
    (∀ f : ∀ n, PPa E q m (I n), (∀ᶠ n in (U : Filter ℕ), f n = 0) → f ∈ (𝔄.comap (aProd α)).radical) := by
  obtain ⟨𝔄, hfi, hin, hrad, hP⟩ := h2 l E (q * 1) D U (fun n => FixedPoints.subring (R n) (WQ q m))
    (fun n => (α n).comp C) (complexTower α Dc kapN hU hk hfin hF hH) hE
  have hs : (aProd α).comp (constantPolyPiHom E q m I) = RingHom.pi fun n => (α n).comp C := RingHom.ext fun _ => rfl
  obtain ⟨hocc, hdep⟩ := hP ((n : ℕ) → PPa E q m (I n)) (constantPolyPiHom E q m I) (aProd α) hs
  have io := occurs_iff_occursAlongUltrafilter α Dc kapN hU hk hfin hF hH hA
  have : IsNoetherianRing (PS E (q * 1)) := (LocalLiftingRing.A.mvPowerSeriesCompleteLocal hE (Fin (q * 1))).noeth
  refine ⟨𝔄, hfi, hin, hrad, TowerOccurrenceComparison.finComap _ _ _ hs 𝔄 hfi, fun y hy hle => ?_, fun y a d₀ hy he hr => ?_,
    fun f hf => ?_⟩
  · obtain ⟨j, hj⟩ := hocc y hy (Ideal.le_radical.trans hle)
    exact ⟨j, (io y j).1 hj⟩
  · obtain ⟨x, hx, h1, h3, h4⟩ := hdep y a d₀ hy (he.imp fun j h => (io y j).2 h) fun j h => hr j ((io y j).1 h)
    exact ⟨x, hx, h1, hx.radical_le_iff.2 h3, h4⟩
  · rw [← Ideal.comap_radical]
    refine hrad _ ?_
    filter_upwards [hf] with n hn j
    show α n (f n) ∈ _
    rw [hn, map_zero]
    exact PatchedHeckeIdealProducts.cohomologyAnnihilator_zero _ _ _

theorem upEq (ψ : ∀ n, TTa E q m (I n) →+* R n) (e1 : ∀ n o, ψ n (C o) = α n (C (MvPowerSeries.C o)))
    (e2 : ∀ n i, ψ n (X (Sum.inl i)) = α n (X (Sum.inl i))) (n : ℕ) (p : MvPolynomial (I n) (OE E)) :
    ψ n (rename Sum.inl p) = (α n (upA E q m (I n) p) : R n) := by
  have h := MvPolynomial.ringHom_ext (f := (ψ n).comp (rename Sum.inl).toRingHom)
    (g := (FixedPoints.subring (R n) (WQ q m)).subtype.comp ((α n).comp (upA E q m (I n))))
    (fun o => by simp [upA, e1]) (fun i => by simp [upA, e2])
  exact RingHom.congr_fun h p

theorem bCond (ψ : ∀ n, TTa E q m (I n) →+* R n) (K₁ : ∀ n, ℕ → TTa E q m (I n) → Prop) (b : ℕ → ℕ) {N₁ : ℕ}
    {κ : Type} [Fintype κ] (hU : (U : Filter ℕ) ≤ atTop) (hk : Tendsto kapN atTop atTop) (hb : ∀ n, b n ≤ n)
    (g : ∀ n, ℕ → MvPolynomial (I n) (OE E)) (J : κ → ∀ n, ℕ → Ideal (TTa E q m (I n)))
    (hkill : ∀ n, ∀ b ≤ n, ∀ f ∈ (Ideal.span {rename Sum.inl (g n b)} * ∏ i, J i n b) ^ N₁, K₁ n b f)
    (𝔷 : ∀ n, Ideal (R n)) (e1 : ∀ n o, ψ n (C o) = α n (C (MvPowerSeries.C o)))
    (e2 : ∀ n i, ψ n (X (Sum.inl i)) = α n (X (Sum.inl i)))
    (hK : ∀ n, 0 < kapN n → ∀ 𝔞 : Ideal (TTa E q m (I n)), (∀ f ∈ 𝔞, K₁ n (b n) f) →
      ∀ x : FixedPoints.subring (R n) (WQ q m), (x : R n) ∈ 𝔞.map (ψ n) ⊔ 𝔷 n → ∀ j,
        (Fintype.card (WQ q m) : FixedPoints.subring (R n) (WQ q m)) * x ^ (D + 1) ∈ (Dc n).QuotientCohomologyAnnihilator ⊥ j)
    (𝔄 : Ideal (∀ n, FixedPoints.subring (R n) (WQ q m)))
    (hrad : ∀ f : ∀ n, FixedPoints.subring (R n) (WQ q m), (∀ᶠ n in (U : Filter ℕ), ∀ j, f n ∈ (Dc n).QuotientCohomologyAnnihilator ⊥ j) →
      f ∈ 𝔄.radical)
    (bs : κ → ∀ n, FixedPoints.subring (R n) (WQ q m))
    (hbs : ∀ i n, (bs i n : R n) ∈ (J i n (b n)).map (ψ n) ⊔ 𝔷 n) :
    ∃ c : ℕ, c ≠ 0 ∧ c * (aProd α (fun n => upA E q m (I n) (g n (b n))) * ∏ i, bs i) ∈ 𝔄.radical := by
  refine ⟨Fintype.card (WQ q m), Fintype.card_ne_zero, ?_⟩
  set y := aProd α (fun n => upA E q m (I n) (g n (b n))) * ∏ i, bs i
  have hf : ((Fintype.card (WQ q m) : ℕ) : ∀ n, FixedPoints.subring (R n) (WQ q m)) * y ^ (N₁ * (D + 1)) ∈
      𝔄.radical := by
    refine hrad _ ?_
    filter_upwards [hU (hk.eventually_ge_atTop 1)] with n hn j
    have hyn : (y n : R n) = ψ n (rename Sum.inl (g n (b n))) * ∏ i, (bs i n : R n) := by
      rw [upEq α ψ e1 e2]
      simp [y, aProd, Finset.prod_apply]
    have hmem : ((y n ^ N₁ : FixedPoints.subring (R n) (WQ q m)) : R n) ∈
        ((Ideal.span {rename Sum.inl (g n (b n))} * ∏ i, J i n (b n)) ^ N₁).map (ψ n) ⊔ 𝔷 n := by
      have h1 : ψ n (rename Sum.inl (g n (b n))) ∈ (Ideal.span {rename Sum.inl (g n (b n))}).map (ψ n) ⊔ 𝔷 n :=
        Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _))
      have h2 : ∏ i, (bs i n : R n) ∈ (∏ i, J i n (b n)).map (ψ n) ⊔ 𝔷 n :=
        PatchedHeckeIdealProducts.prodSup (ψ n) Finset.univ (fun i => J i n (b n)) (𝔷 n) (fun i => (bs i n : R n)) fun i _ => hbs i n
      have h3 := PatchedHeckeIdealProducts.powSup (PatchedHeckeIdealProducts.mulSup h1 h2) N₁
      rw [← Ideal.map_mul, ← Ideal.map_pow, ← hyn, ← SubmonoidClass.coe_pow] at h3
      exact h3
    have := hK n hn _ (hkill n (b n) (hb n)) _ hmem j
    simpa [pow_mul] using this
  refine (Ideal.radical_isRadical 𝔄) ⟨N₁ * (D + 1) + 1, ?_⟩
  have e : ((Fintype.card (WQ q m) : ℕ) * y : ∀ n, FixedPoints.subring (R n) (WQ q m)) ^ (N₁ * (D + 1) + 1) =
      ((Fintype.card (WQ q m) : ℕ) : ∀ n, FixedPoints.subring (R n) (WQ q m)) ^ (N₁ * (D + 1)) * y *
        (((Fintype.card (WQ q m) : ℕ) : ∀ n, FixedPoints.subring (R n) (WQ q m)) * y ^ (N₁ * (D + 1))) := by
    ring
  rw [e]
  exact 𝔄.radical.mul_mem_left _ hf
end NormFunctor.ProductTowerCondition
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing Filter MvPolynomial
open TameTaylorWilesSystems (firstS)
set_option linter.unusedVariables false

noncomputable section
namespace NormFunctor.PatchedTorsionPoint
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q : ℕ} {I : ℕ → Type}
  {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)] [∀ n, MulSemiringAction (WQ q m) (R n)]
  (α : ∀ n, PPa E q m (I n) →+* FixedPoints.subring (R n) (WQ q m)) (ψ : ∀ n, TTa E q m (I n) →+* R n)

theorem torPt (hE : FiniteDimensional ℚ_[l] E) {κ : Type} (b : ℕ → ℕ) (J : κ → ∀ n, ℕ → Ideal (TTa E q m (I n)))
    (t : ∀ n, Fin q × Fin m → (R n)ˣ) (𝔷 : ∀ n, Ideal (R n))
    (e1 : ∀ n o, ψ n (C o) = α n (C (MvPowerSeries.C o)))
    (e2 : ∀ n i, ψ n (X (Sum.inl i)) = α n (X (Sum.inl i)))
    (e3 : ∀ n s, ψ n (X (Sum.inr (Sum.inl s))) - (1 + (α n (C (etaVariable E s.1)) : R n) * ((t n s)⁻¹ : (R n)ˣ)) ∈ 𝔷 n)
    (e4 : ∀ n (s : Fin q × Fin m), ψ n (X (Sum.inr (Sum.inr s))) =
      ∏ i ∈ firstS m (s.2.val + 1), (t n (s.1, i) : R n))
    (e5 : ∀ n (s : Fin q × Fin m), (α n (X (Sum.inr s)) : R n) = elementarySymmetricValue (fun i => (t n (s.1, i) : R n)) (s.2.val + 1))
    (z : (∀ n, PPa E q m (I n)) →+* Ql l) (hz0 : ∀ o : OE E, z (constantPolyPiHom E q m I (MvPowerSeries.C o)) = o) (i : κ)
    (E' : Cf l) (zz : (∀ n, R n) →+* OE E') (hEE : E ≤ E') (fd' : FiniteDimensional ℚ_[l] E')
    (hzz : ∀ f, (zz (fun n => (ProductTowerCondition.aProd α f n : R n)) : Ql l) = z f)
    (hx : ∀ k : ℕ, ∃ S ∈ U, ∃ x : ∀ n ∈ S, R n →+* OE E' ⧸ Ideal.span {(l : OE E') ^ k},
      (∀ n hn, (J i n (b n)).map (ψ n) ⊔ 𝔷 n ≤ RingHom.ker (x n hn)) ∧
      ∀ f, ∀ᶠ n in (U : Filter ℕ), ∀ hn : n ∈ S, x n hn (f n) = Ideal.Quotient.mk _ (zz f)) :
    TorPtA U (fun n => J i n (b n)) z := by
  let AR : (∀ n, PPa E q m (I n)) →+* ∀ n, R n :=
    RingHom.pi fun n => (FixedPoints.subring (R n) (WQ q m)).subtype.comp ((α n).comp (Pi.evalRingHom _ n))
  let tt : Fin q × Fin m → (∀ n, R n)ˣ := fun s =>
    ⟨fun n => t n s, fun n => ((t n s)⁻¹ : (R n)ˣ), funext fun n => (t n s).mul_inv, funext fun n => (t n s).inv_mul⟩
  let tU : Fin q × Fin m → (OE E')ˣ := fun s => Units.map zz.toMonoidHom (tt s)
  refine ⟨E', hEE, zz.comp AR, tU, fd', hzz, fun s => ?_, fun k => ?_⟩
  · have h1 : AR (fun n => X (Sum.inr s)) = elementarySymmetricValue (fun i => ((tt (s.1, i) : (∀ n, R n)ˣ) : ∀ n, R n)) (s.2.val + 1) :=
      funext fun n => by
        have h2 := PatchedHeckeIdealProducts.map_esymm_fin₃ (Pi.evalRingHom R n) (fun i => ((tt (s.1, i) : (∀ n, R n)ˣ) : ∀ n, R n)) (s.2.val + 1)
        rw [Pi.evalRingHom_apply] at h2
        rw [h2]
        exact e5 n s
    rw [RingHom.comp_apply, h1, PatchedHeckeIdealProducts.map_esymm_fin₃]
    rfl
  obtain ⟨S, hS, x, hJ, hev⟩ := hx k
  obtain ⟨T, hT⟩ := PatchedHeckeIdealProducts.homEq hE k
  have A1 : ∀ᶠ n in (U : Filter ℕ), ∀ hn : n ∈ S, ∀ o ∈ T,
      x n hn (ψ n (C o)) = Ideal.Quotient.mk _ (incO hEE o) := by
    have := (Filter.eventually_all_finset T).2 fun o _ => hev (AR (constantPolyPiHom E q m I (MvPowerSeries.C o)))
    filter_upwards [this] with n hn hS' o ho
    have e : zz (AR (constantPolyPiHom E q m I (MvPowerSeries.C o))) = incO hEE o := Subtype.ext ((hzz _).trans (hz0 o))
    rw [e1, ← e]
    exact hn o ho hS'
  have A2 : ∀ᶠ n in (U : Filter ℕ), ∀ hn : n ∈ S, ∀ s, x n hn (ψ n (X (Sum.inr (Sum.inl s)))) =
      Ideal.Quotient.mk _ (1 + (zz.comp AR) (constantPolyPiHom E q m I (etaVariable E s.1)) * ((tU s)⁻¹ : (OE E')ˣ)) := by
    have := Filter.eventually_all.2 fun s : Fin q × Fin m =>
      hev (1 + AR (constantPolyPiHom E q m I (etaVariable E s.1)) * (((tt s)⁻¹ : (∀ n, R n)ˣ) : ∀ n, R n))
    filter_upwards [this] with n hn hS' s
    have h0 := hJ n hS' (Ideal.mem_sup_right (e3 n s))
    rw [RingHom.mem_ker, map_sub, sub_eq_zero] at h0
    rw [h0]
    have h1 := hn s hS'
    simp only [map_add, map_one, map_mul] at h1
    simp only [RingHom.comp_apply]
    exact h1
  have A3 : ∀ᶠ n in (U : Filter ℕ), ∀ hn : n ∈ S, ∀ s : Fin q × Fin m, x n hn (ψ n (X (Sum.inr (Sum.inr s)))) =
      Ideal.Quotient.mk _ (∏ i ∈ firstS m (s.2.val + 1), (tU (s.1, i) : OE E')) := by
    have := Filter.eventually_all.2 fun s : Fin q × Fin m =>
      hev (∏ i ∈ firstS m (s.2.val + 1), ((tt (s.1, i) : (∀ n, R n)ˣ) : ∀ n, R n))
    filter_upwards [this] with n hn hS' s
    have h1 := hn s hS'
    rw [map_prod, Finset.prod_apply] at h1
    rw [e4]
    exact h1
  let S' : Set ℕ := {n | ∃ hn : n ∈ S, (∀ o ∈ T, x n hn (ψ n (C o)) = Ideal.Quotient.mk _ (incO hEE o)) ∧
    (∀ s, x n hn (ψ n (X (Sum.inr (Sum.inl s)))) =
      Ideal.Quotient.mk _ (1 + (zz.comp AR) (constantPolyPiHom E q m I (etaVariable E s.1)) * ((tU s)⁻¹ : (OE E')ˣ))) ∧
    ∀ s : Fin q × Fin m, x n hn (ψ n (X (Sum.inr (Sum.inr s)))) =
      Ideal.Quotient.mk _ (∏ i ∈ firstS m (s.2.val + 1), (tU (s.1, i) : OE E'))}
  have hS' : S' ∈ U := by
    filter_upwards [hS, A1, A2, A3] with n h0 h1 h2 h3 using ⟨h0, h1 h0, h2 h0, h3 h0⟩
  have hlk : ((l : OE E' ⧸ Ideal.span {(l : OE E') ^ k})) ^ k = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk _), ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  refine ⟨S', hS', fun n hn => (x n hn.1).comp (ψ n), fun n hn => ⟨fun f hf => ?_, fun o => ?_,
    hn.2.2.1, hn.2.2.2⟩, fun i' => ?_⟩
  · exact hJ n hn.1 (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hf))
  · have := hT _ ((x n hn.1).comp ((ψ n).comp C)) ((Ideal.Quotient.mk _).comp (incO hEE)) hlk
      fun o ho => hn.2.1 o ho
    exact RingHom.congr_fun this o
  · filter_upwards [hev (AR fun n => X (Sum.inl (i' n)))] with n h hn
    rw [RingHom.comp_apply, e2]
    exact h hn.1
end NormFunctor.PatchedTorsionPoint
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing
open DerivedPatching (cc maximalIdealExtension₂)

set_option linter.unusedSectionVars false
noncomputable section
namespace NormFunctor.UniformizerQuotient
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem lam_eq : maximalIdealExtension₂ E (OE E) = maximalIdeal (OE E) := by
  apply le_antisymm
  · rw [maximalIdealExtension₂, Ideal.span_le]; rintro _ ⟨o, h, rfl⟩; exact mem_lam.2 h
  · intro o ho; exact Ideal.subset_span ⟨o, mem_lam.1 ho, by simp⟩

theorem exists_uniformizer_span_prime_eq_span_pow (fd : FiniteDimensional ℚ_[l] E) : ∃ ϖ : OE E,
    (‖(ϖ : Ql l)‖ < 1 ∧ ∀ o : OE E, ‖(o : Ql l)‖ < 1 → ϖ ∣ o) ∧
    ∃ e : ℕ, 0 < e ∧ Ideal.span {(l : OE E)} = Ideal.span {ϖ ^ e} := by
  obtain ⟨ϖ, h0, h1, h2⟩ := unif fd
  obtain ⟨-, -, hn, -⟩ := oEx l E fd
  have nf : ¬ IsField (OE E) := fun h => by
    have e := IsLocalRing.isField_iff_maximalIdeal_eq.1 h
    have a : ϖ ∈ maximalIdeal (OE E) := mem_lam.2 h1
    rw [e, Ideal.mem_bot] at a
    exact h0 (by simp [a])
  have mp : maximalIdeal (OE E) = Ideal.span {ϖ} := le_antisymm
    (fun o ho => Ideal.mem_span_singleton.2 (h2 o (mem_lam.1 ho)))
    ((Ideal.span_singleton_le_iff_mem _).2 (mem_lam.2 h1))
  have mp' : (maximalIdeal (OE E)).IsPrincipal := ⟨ϖ, mp⟩
  have d : IsDiscreteValuationRing (OE E) := ((IsDiscreteValuationRing.TFAE (OE E) nf).out 1 5).2 mp'
  have hirr : Irreducible ϖ := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).2 mp
  have hl0 : (l : OE E) ≠ 0 := fun h => l_ne (l := l) (by simpa using congrArg Subtype.val h)
  obtain ⟨e, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hl0 hirr
  refine ⟨ϖ, ⟨h1, h2⟩, e, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos e with rfl | h
    · exfalso
      have : IsUnit (l : OE E) := by rw [hu, pow_zero, mul_one]; exact u.isUnit
      exact unit_iff.1 this norm_natCast_coefficientRing_lt_one
    · exact h
  · rw [hu, Ideal.span_singleton_mul_left_unit u.isUnit]

variable {h : ℕ} [IsLocalRing (PS E h)]

theorem mem_maximalIdeal_powerSeries_iff {f : PS E h} : f ∈ maximalIdeal (PS E h) ↔ cc E h f ∈ maximalIdeal (OE E) := by
  rw [mem_maximalIdeal, mem_nonunits_iff, mem_maximalIdeal, mem_nonunits_iff,
    MvPowerSeries.isUnit_iff_constantCoeff]; rfl

theorem augmentationIdeal_one_eq_maximalIdeal : augmentationSupMaximalPow E h 1 = maximalIdeal (PS E h) := by
  rw [augmentationSupMaximalPow, pow_one]
  refine sup_eq_right.2 (Ideal.span_le.2 ?_)
  rintro _ ⟨i, rfl⟩
  exact mem_maximalIdeal_powerSeries_iff.2 (by simp [cc])

variable (E h) in
def powerSeriesReduction (r : ℕ) : PS E h →+* IntegersModMaximalPow E r := (Ideal.Quotient.mk _).comp (cc E h)

omit [IsLocalRing (PS E h)] in
theorem powerSeriesReduction_surjective (r : ℕ) : Function.Surjective (powerSeriesReduction E h r) := fun x => by
  obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨MvPowerSeries.C o, by simp [powerSeriesReduction, cc]⟩

theorem ker_powerSeriesReduction (r : ℕ) : RingHom.ker (powerSeriesReduction E h r) = augmentationSupMaximalPow E h r := by
  apply le_antisymm
  · intro f hf
    rw [RingHom.mem_ker, powerSeriesReduction, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, lam_eq] at hf
    have e : f = (f - MvPowerSeries.C (cc E h f)) + MvPowerSeries.C (cc E h f) := by ring
    rw [e]
    refine Submodule.add_mem_sup (NormFunctor.FiB.mem_span_X_of_constantCoeff_eq_zero (by simp [cc])) ?_
    have h1 : MvPowerSeries.C (cc E h f) ∈ (maximalIdeal (OE E) ^ r).map (MvPowerSeries.C : OE E →+* PS E h) :=
      Ideal.mem_map_of_mem _ hf
    rw [Ideal.map_pow] at h1
    refine Ideal.pow_right_mono ?_ r h1
    rw [Ideal.map_le_iff_le_comap]
    intro o ho
    exact mem_maximalIdeal_powerSeries_iff.2 (by simpa [cc] using ho)
  · refine sup_le (Ideal.span_le.2 ?_) ?_
    · rintro _ ⟨i, rfl⟩
      simp [powerSeriesReduction, cc]
    · have h1 : maximalIdeal (PS E h) ≤ (maximalIdealExtension₂ E (OE E)).comap (cc E h) := fun f hf => by
        rw [lam_eq]; exact mem_maximalIdeal_powerSeries_iff.1 hf
      refine (Ideal.pow_right_mono h1 r).trans ((Ideal.le_comap_pow _ r).trans ?_)
      intro f hf
      rw [RingHom.mem_ker, powerSeriesReduction, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact hf

theorem ker_lift {R B : Type} [CommRing R] [CommRing B] (I : Ideal R) (f : R →+* B) (H : ∀ a ∈ I, f a = 0) :
    RingHom.ker (Ideal.Quotient.lift I f H) = (RingHom.ker f).map (Ideal.Quotient.mk I) := by
  ext x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [RingHom.mem_ker, Ideal.Quotient.lift_mk, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
  constructor
  · intro hy; exact ⟨y, hy, rfl⟩
  · rintro ⟨z, hz, e⟩
    rw [Ideal.Quotient.eq] at e
    have := H _ e
    rw [map_sub, hz, zero_sub, neg_eq_zero] at this
    exact this

theorem levelIdeal_le_augmentationIdeal {ϖ : OE E} (hϖ : ϖ ∈ maximalIdeal (OE E)) {b k r : ℕ} (hr : r ≤ b) (hk : 0 < k) :
    uniformizerVariablesPowIdeal ϖ h b k ≤ augmentationSupMaximalPow E h r := by
  refine sup_le ?_ (le_sup_of_le_left (Ideal.pow_le_self hk.ne'))
  rw [Ideal.span_le, Set.singleton_subset_iff]
  exact Ideal.mem_sup_right (Ideal.pow_le_pow_right hr (Ideal.pow_mem_pow (mem_maximalIdeal_powerSeries_iff.2 (by simpa [cc] using hϖ)) b))

variable (E h) in
def levelQuotientReduction (ϖ : OE E) (b k r : ℕ) (hle : uniformizerVariablesPowIdeal ϖ h b k ≤ augmentationSupMaximalPow E h r) : PS E h ⧸ uniformizerVariablesPowIdeal ϖ h b k →+* IntegersModMaximalPow E r :=
  Ideal.Quotient.lift _ (powerSeriesReduction E h r) fun x hx => by rw [← RingHom.mem_ker, ker_powerSeriesReduction]; exact hle hx

theorem ker_levelQuotientReduction {ϖ : OE E} {b k r : ℕ} (hle : uniformizerVariablesPowIdeal ϖ h b k ≤ augmentationSupMaximalPow E h r) :
    RingHom.ker (levelQuotientReduction E h ϖ b k r hle) = (augmentationSupMaximalPow E h r).map (Ideal.Quotient.mk _) := by
  rw [levelQuotientReduction, ker_lift, ker_powerSeriesReduction]

theorem levelQuotientReduction_surjective {ϖ : OE E} {b k r : ℕ} (hle : uniformizerVariablesPowIdeal ϖ h b k ≤ augmentationSupMaximalPow E h r) :
    Function.Surjective (levelQuotientReduction E h ϖ b k r hle) := fun x => by
  obtain ⟨y, rfl⟩ := powerSeriesReduction_surjective (E := E) (h := h) r x
  exact ⟨Ideal.Quotient.mk _ y, rfl⟩

theorem levelQuotientReduction_mk_C {ϖ : OE E} {b k r : ℕ} (hle : uniformizerVariablesPowIdeal ϖ h b k ≤ augmentationSupMaximalPow E h r) (o : OE E) :
    levelQuotientReduction E h ϖ b k r hle (Ideal.Quotient.mk _ (MvPowerSeries.C o : PS E h)) = Ideal.Quotient.mk _ o := by
  simp [levelQuotientReduction, powerSeriesReduction, cc]

theorem maxA {ϖ : OE E} {b k : ℕ} (hle : uniformizerVariablesPowIdeal ϖ h b k ≤ augmentationSupMaximalPow E h 1) [IsLocalRing (PS E h ⧸ uniformizerVariablesPowIdeal ϖ h b k)] :
    maximalIdeal (PS E h ⧸ uniformizerVariablesPowIdeal ϖ h b k) = (augmentationSupMaximalPow E h 1).map (Ideal.Quotient.mk _) := by
  rw [← ker_levelQuotientReduction hle]
  have : (maximalIdealExtension₂ E (OE E) ^ 1).IsMaximal := by rw [pow_one, lam_eq]; infer_instance
  let _ : Field (IntegersModMaximalPow E 1) := Ideal.Quotient.field _
  exact (IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _ (levelQuotientReduction_surjective hle))).symm

def doubleQuotEquivOfLe {R : Type} [CommRing R] (I J : Ideal R) (hIJ : I ≤ J) : (R ⧸ I) ⧸ J.map (Ideal.Quotient.mk I) ≃+* R ⧸ J :=
  (DoubleQuot.quotQuotEquivQuotSup I J).trans (Ideal.quotEquivOfEq (sup_eq_right.2 hIJ))

theorem doubleQuotEquivOfLe_mk_mk {R : Type} [CommRing R] (I J : Ideal R) (hIJ : I ≤ J) (x : R) :
    doubleQuotEquivOfLe I J hIJ (Ideal.Quotient.mk _ (Ideal.Quotient.mk _ x)) = Ideal.Quotient.mk _ x := by
  show Ideal.quotEquivOfEq (sup_eq_right.2 hIJ) (DoubleQuot.quotQuotEquivQuotSup I J (DoubleQuot.quotQuotMk I J x)) = _
  rw [DoubleQuot.quotQuotEquivQuotSup_quotQuotMk, Ideal.quotEquivOfEq_mk]

end NormFunctor.UniformizerQuotient

end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing
open DerivedPatching (Cx cc maximalIdealExtension₂)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace NormFunctor.CohomologyAnnihilatorReduction

section
def cohomologyAnnIdeal {T : Type} [CommRing T] (C : Cx T) (𝔟 : Ideal T) (j : ℕ) : Ideal T where
  carrier := C.QuotientCohomologyAnnihilator 𝔟 j
  add_mem' {f g} hf hg v hv := by rw [add_smul]; exact Submodule.add_mem _ (hf v hv) (hg v hv)
  zero_mem' v hv := by rw [zero_smul]; exact Submodule.zero_mem _
  smul_mem' c f hf v hv := by rw [smul_eq_mul, mul_smul]; exact Submodule.smul_mem _ c (hf v hv)

theorem mem_annihilator_of_mem_ideal {T : Type} [CommRing T] {C : Cx T} {𝔟 : Ideal T} {f : T} (hf : f ∈ 𝔟) (j : ℕ) : f ∈ C.QuotientCohomologyAnnihilator 𝔟 j :=
  fun v _ => Submodule.mem_sup_right (Submodule.smul_mem_smul hf Submodule.mem_top)

theorem freeQuotient_comp_of_ringEquiv {T A B : Type} [CommRing T] [CommRing A] [CommRing B] (C : Cx T) (s : A →+* T) (𝔞 : Ideal A)
    (π : B →+* A) (𝔞' : Ideal B) (ε : (A ⧸ 𝔞) ≃+* (B ⧸ 𝔞'))
    (hε : ∀ x, ε (Ideal.Quotient.mk _ (π x)) = Ideal.Quotient.mk _ x) (h : TermsFreeOverQuotient C s 𝔞) : TermsFreeOverQuotient C (s.comp π) 𝔞' := by
  intro j
  obtain ⟨ι, u, hu⟩ := h j
  refine ⟨ι, u.trans (Finsupp.mapRange.addEquiv ε.toAddEquiv), fun a v => ?_⟩
  ext i
  simp only [AddEquiv.trans_apply, RingHom.comp_apply, hu, Finsupp.mapRange.addEquiv_apply, Finsupp.mapRange_apply,
    Finsupp.smul_apply, RingEquiv.toAddEquiv_eq_coe, RingEquiv.coe_toAddEquiv]
  rw [Algebra.smul_def, Algebra.smul_def, map_mul]
  congr 1
  exact hε a

theorem smul_inv_u {W R ι : Type} [Monoid W] [CommRing R] [MulSemiringAction W R] [MulAction W ι] (t : ι → Rˣ)
    (ht : ∀ (w : W) i, w • (t i : R) = t (w • i)) (w : W) (i : ι) :
    w • ((t i)⁻¹ : Rˣ).val = ((t (w • i))⁻¹ : Rˣ).val := by
  have h : w • ((t i)⁻¹ : Rˣ).val * (t (w • i) : R) = 1 := by rw [← ht, ← smul_mul', Units.inv_mul, smul_one]
  calc _ = w • ((t i)⁻¹ : Rˣ).val * (t (w • i) : R) * ((t (w • i))⁻¹ : Rˣ).val := by
        rw [mul_assoc, Units.mul_inv, mul_one]
    _ = _ := by rw [h, one_mul]

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {h : ℕ}

theorem prime_pow_eq_zero_in_levelQuotient {ϖ : OE E} {e : ℕ} (hle : Ideal.span {(l : OE E)} = Ideal.span {ϖ ^ e}) (b k : ℕ) :
    ((l : PS E h ⧸ uniformizerVariablesPowIdeal ϖ h (e * b) k)) ^ b = 0 := by
  have h1 : (l : OE E) ^ b ∈ Ideal.span {ϖ ^ (e * b)} := by
    rw [pow_mul, ← Ideal.span_singleton_pow, ← hle, Ideal.span_singleton_pow]; exact Ideal.mem_span_singleton_self _
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 h1
  have : ((l : PS E h)) ^ b = MvPowerSeries.C c * MvPowerSeries.C ϖ ^ (e * b) := by
    rw [← map_pow, ← map_mul, hc, map_pow, map_natCast]
  rw [← map_natCast (Ideal.Quotient.mk (uniformizerVariablesPowIdeal ϖ h (e * b) k)), ← map_pow, Ideal.Quotient.eq_zero_iff_mem, this]
  exact Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))

theorem alg_eq (I : Ideal (PS E h)) (o : OE E) :
    algebraMap (OE E) (PS E h ⧸ I) o = Ideal.Quotient.mk I (MvPowerSeries.C o) := rfl

theorem nuEx {ϖ : OE E} {e b k N : ℕ} (hle : Ideal.span {(l : OE E)} = Ideal.span {ϖ ^ e})
    (ν₀ : (PS E h ⧸ uniformizerVariablesPowIdeal ϖ h (e * b) k) ≃+ (Fin N → OE E ⧸ Ideal.span {ϖ ^ (e * b)}))
    (hν₀ : ∀ (o : OE E) x, ν₀ (Ideal.Quotient.mk _ (MvPowerSeries.C o) * x) = o • ν₀ x) :
    ∃ ν : (PS E h ⧸ uniformizerVariablesPowIdeal ϖ h (e * b) k) ≃+ (Fin N → IntegersModPrimePow E b),
      ∀ (o : OE E) x, ν (algebraMap (OE E) _ o * x) = o • ν x := by
  have hI : Ideal.span {ϖ ^ (e * b)} = Ideal.span {(l : OE E) ^ b} := by
    rw [pow_mul, ← Ideal.span_singleton_pow, ← hle, Ideal.span_singleton_pow]
  let ε := Ideal.quotEquivOfEq hI
  refine ⟨ν₀.trans (AddEquiv.piCongrRight fun _ => ε.toAddEquiv), fun o x => funext fun i => ?_⟩
  simp only [AddEquiv.trans_apply, AddEquiv.piCongrRight_apply, alg_eq, hν₀, Pi.smul_apply,
    RingEquiv.toAddEquiv_eq_coe, RingEquiv.coe_toAddEquiv]
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (ν₀ x i)
  rw [← hy, Algebra.smul_def, Algebra.smul_def, map_mul]
  show ε (Ideal.Quotient.mk _ o) * _ = _
  rw [Ideal.quotEquivOfEq_mk]
  rfl

end

section
theorem mem_map_ringEquiv_iff_symm_mem {A B : Type} [CommRing A] [CommRing B] (ε : A ≃+* B) (J : Ideal A) (x : B) :
    x ∈ J.map ε ↔ ε.symm x ∈ J := by
  rw [← Ideal.comap_symm, Ideal.mem_comap]

theorem map_sup_span_singleton_ringEquiv {A B : Type} [CommRing A] [CommRing B] (ε : A ≃+* B) (J : Ideal A) (y : A) :
    (J ⊔ Ideal.span {y}).map ε = J.map ε ⊔ Ideal.span {ε y} := by
  rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton]

def filtMap {A B : Type} [CommRing A] [CommRing B] (ε : A ≃+* B) {𝔫 : Ideal A} {ϖ : A} {v r b : ℕ}
    (f : Filt 𝔫 ϖ v r b) : Filt (𝔫.map ε) (ε ϖ) v r b where
  F i := (f.F i).map ε
  μ i := ε (f.μ i)
  top := by rw [f.top, Ideal.map_top]
  bot := by rw [f.bot, Ideal.map_bot]
  step i hi := by rw [f.step i hi, map_sup_span_singleton_ringEquiv]
  mul i hi a ha := by
    rw [mem_map_ringEquiv_iff_symm_mem] at ha ⊢
    rw [map_mul, RingEquiv.symm_apply_apply]
    exact f.mul i hi _ ha
  sat i hi c a h := by
    rw [← map_pow, ← map_sup_span_singleton_ringEquiv, mem_map_ringEquiv_iff_symm_mem, map_mul, RingEquiv.symm_apply_apply] at h
    rw [← map_pow, ← map_sup_span_singleton_ringEquiv, mem_map_ringEquiv_iff_symm_mem]
    exact f.sat i hi c _ h
  zero := by rw [← map_pow, f.zero, map_zero]
  two c a hc h := by
    rw [← map_pow, ← map_sup_span_singleton_ringEquiv, mem_map_ringEquiv_iff_symm_mem, map_mul, map_ofNat] at h
    rw [← map_pow, ← map_sup_span_singleton_ringEquiv, mem_map_ringEquiv_iff_symm_mem]
    exact f.two c _ hc h

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {h : ℕ}

def powerSeriesQuotEquiv {A : Type} [CommRing A] (I : Ideal (PS E h)) (σ : PS E h →+* A) (hs : Function.Surjective σ)
    (hk : RingHom.ker σ = I) : (PS E h ⧸ I) ≃+* A :=
  (Ideal.quotEquivOfEq hk.symm).trans (RingHom.quotientKerEquivOfSurjective hs)

theorem powerSeriesQuotEquiv_mk {A : Type} [CommRing A] (I : Ideal (PS E h)) (σ : PS E h →+* A) (hs : Function.Surjective σ)
    (hk : RingHom.ker σ = I) (x : PS E h) : powerSeriesQuotEquiv I σ hs hk (Ideal.Quotient.mk I x) = σ x := by
  simp [powerSeriesQuotEquiv, Ideal.quotEquivOfEq_mk, RingHom.quotientKerEquivOfSurjective_apply_mk]

theorem powerSeriesQuotEquiv_symm_apply {A : Type} [CommRing A] (I : Ideal (PS E h)) (σ : PS E h →+* A) (hs : Function.Surjective σ)
    (hk : RingHom.ker σ = I) (x : PS E h) : (powerSeriesQuotEquiv I σ hs hk).symm (σ x) = Ideal.Quotient.mk I x := by
  rw [RingEquiv.symm_apply_eq, powerSeriesQuotEquiv_mk]

theorem map_map_powerSeriesQuotEquiv {A : Type} [CommRing A] (I : Ideal (PS E h)) (σ : PS E h →+* A) (hs : Function.Surjective σ)
    (hk : RingHom.ker σ = I) (J : Ideal (PS E h)) :
    (J.map (Ideal.Quotient.mk I)).map (powerSeriesQuotEquiv I σ hs hk) = J.map σ := by
  change Ideal.map ((powerSeriesQuotEquiv I σ hs hk : (PS E h ⧸ I) →+* A)) _ = _
  rw [Ideal.map_map]
  congr 1

variable [IsLocalRing (PS E h)] {A : Type} [CommRing A] {ϖ : OE E} {b k r : ℕ}
  (hle : uniformizerVariablesPowIdeal ϖ h b k ≤ augmentationSupMaximalPow E h r) (σ : PS E h →+* A) (hs : Function.Surjective σ) (hk : RingHom.ker σ = uniformizerVariablesPowIdeal ϖ h b k)

def quotientAlgebraReduction : A →+* IntegersModMaximalPow E r := (UniformizerQuotient.levelQuotientReduction E h ϖ b k r hle).comp (powerSeriesQuotEquiv _ σ hs hk).symm.toRingHom

theorem quotientAlgebraReduction_apply (x : PS E h) : quotientAlgebraReduction hle σ hs hk (σ x) = Ideal.Quotient.mk _ (cc E h x) := by
  simp only [quotientAlgebraReduction, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, powerSeriesQuotEquiv_symm_apply]
  rfl

theorem quotientAlgebraReduction_surjective : Function.Surjective (quotientAlgebraReduction hle σ hs hk) := fun y => by
  obtain ⟨x, rfl⟩ := UniformizerQuotient.levelQuotientReduction_surjective hle y
  exact ⟨powerSeriesQuotEquiv _ σ hs hk x, by simp [quotientAlgebraReduction]⟩

theorem ker_quotientAlgebraReduction : RingHom.ker (quotientAlgebraReduction hle σ hs hk) = (augmentationSupMaximalPow E h r).map σ := by
  ext x
  rw [← map_map_powerSeriesQuotEquiv _ σ hs hk, mem_map_ringEquiv_iff_symm_mem, ← UniformizerQuotient.ker_levelQuotientReduction hle, RingHom.mem_ker, RingHom.mem_ker]
  rfl

include hs hk in
theorem maxX (hle1 : uniformizerVariablesPowIdeal ϖ h b k ≤ augmentationSupMaximalPow E h 1) [IsLocalRing A] : maximalIdeal A = (augmentationSupMaximalPow E h 1).map σ := by
  rw [← ker_quotientAlgebraReduction hle1 σ hs hk]
  have : (maximalIdealExtension₂ E (OE E) ^ 1).IsMaximal := by rw [pow_one, UniformizerQuotient.lam_eq]; infer_instance
  let _ : Field (IntegersModMaximalPow E 1) := Ideal.Quotient.field _
  exact (IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _ (quotientAlgebraReduction_surjective hle1 σ hs hk))).symm

end

end NormFunctor.CohomologyAnnihilatorReduction

end
end
section

open scoped Classical
open MvPolynomial

noncomputable section
namespace NormFunctor.DiamondLaurentRing

variable (T ι : Type) [CommRing T] (M : ℕ)

abbrev DiamondLaurentExponent : Type := (ι → ZMod M) × (ι → ℤ)
abbrev DiamondLaurentAlgebra : Type := AddMonoidAlgebra T (DiamondLaurentExponent ι M)

variable {T ι M}

@[reducible] def weylPositionAction (q m : ℕ) : MulAction (WQ q m) (Fin q × Fin m) := weylProductAction q m

def diamondLaurentDeltaUnit (z : ι) : (DiamondLaurentAlgebra T ι M)ˣ where
  val := AddMonoidAlgebra.single (Pi.single z 1, 0) 1
  inv := AddMonoidAlgebra.single (-Pi.single z 1, 0) 1
  val_inv := by rw [AddMonoidAlgebra.single_mul_single]; simp [AddMonoidAlgebra.one_def]; rfl
  inv_val := by rw [AddMonoidAlgebra.single_mul_single]; simp [AddMonoidAlgebra.one_def]; rfl

def tUnit (z : ι) : (DiamondLaurentAlgebra T ι M)ˣ where
  val := AddMonoidAlgebra.single (0, Pi.single z 1) 1
  inv := AddMonoidAlgebra.single (0, -Pi.single z 1) 1
  val_inv := by rw [AddMonoidAlgebra.single_mul_single]; simp [AddMonoidAlgebra.one_def]; rfl
  inv_val := by rw [AddMonoidAlgebra.single_mul_single]; simp [AddMonoidAlgebra.one_def]; rfl

section act
variable (W : Type) [Group W] [MulAction W ι]
def exponentPermEquiv (w : W) : DiamondLaurentExponent ι M ≃+ DiamondLaurentExponent ι M where
  toFun p := (fun y => p.1 (w⁻¹ • y), fun y => p.2 (w⁻¹ • y))
  invFun p := (fun y => p.1 (w • y), fun y => p.2 (w • y))
  left_inv p := by ext y <;> simp
  right_inv p := by ext y <;> simp
  map_add' p p' := rfl

def actHom : W →* (DiamondLaurentAlgebra T ι M ≃ₐ[T] DiamondLaurentAlgebra T ι M) where
  toFun w := AddMonoidAlgebra.domCongr T T (exponentPermEquiv W w)
  map_one' := by
    refine AlgEquiv.ext fun x => ?_
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add f g hf hg => simp_all [map_add]
    | single p c =>
      rw [AddMonoidAlgebra.domCongr_single]; congr 1
      ext y <;> simp [exponentPermEquiv]
  map_mul' w w' := by
    refine AlgEquiv.ext fun x => ?_
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add f g hf hg => simp_all [map_add]
    | single p c =>
      rw [AlgEquiv.mul_apply, AddMonoidAlgebra.domCongr_single, AddMonoidAlgebra.domCongr_single,
        AddMonoidAlgebra.domCongr_single]
      congr 1
      ext y <;> simp [exponentPermEquiv, mul_smul]

@[instance_reducible] def rAct : MulSemiringAction W (DiamondLaurentAlgebra T ι M) where
  smul w x := actHom (T := T) (ι := ι) (M := M) W w x
  one_smul x := by
    show actHom W 1 x = x
    rw [map_one]; rfl
  mul_smul w w' x := by
    show actHom W (w * w') x = actHom W w (actHom W w' x)
    rw [map_mul]; rfl
  smul_zero w := map_zero _
  smul_add w := map_add _
  smul_one w := map_one _
  smul_mul w := map_mul _

attribute [local instance] rAct

theorem smul_single (w : W) (p : DiamondLaurentExponent ι M) (c : T) :
    w • AddMonoidAlgebra.single p c = AddMonoidAlgebra.single (exponentPermEquiv W w p) c := by
  exact AddMonoidAlgebra.domCongr_single _ _ _
theorem eqv_del (w : W) (z : ι) : exponentPermEquiv (M := M) W w (Pi.single z 1, 0) = (Pi.single (w • z) 1, 0) := by
  ext y
  · simp only [exponentPermEquiv, AddEquiv.coe_mk, Equiv.coe_fn_mk, Pi.single_apply, inv_smul_eq_iff]
  · rfl

theorem eqv_t (w : W) (z : ι) : exponentPermEquiv (M := M) W w (0, Pi.single z 1) = (0, Pi.single (w • z) 1) := by
  ext y
  · rfl
  · simp only [exponentPermEquiv, AddEquiv.coe_mk, Equiv.coe_fn_mk, Pi.single_apply, inv_smul_eq_iff]

theorem smul_del (w : W) (z : ι) :
    w • ((diamondLaurentDeltaUnit z : (DiamondLaurentAlgebra T ι M)ˣ) : DiamondLaurentAlgebra T ι M) = ((diamondLaurentDeltaUnit (w • z) : (DiamondLaurentAlgebra T ι M)ˣ) : DiamondLaurentAlgebra T ι M) := by
  show w • AddMonoidAlgebra.single _ _ = _
  rw [smul_single, eqv_del]; rfl

theorem smul_t (w : W) (z : ι) :
    w • ((tUnit z : (DiamondLaurentAlgebra T ι M)ˣ) : DiamondLaurentAlgebra T ι M) = ((tUnit (w • z) : (DiamondLaurentAlgebra T ι M)ˣ) : DiamondLaurentAlgebra T ι M) := by
  show w • AddMonoidAlgebra.single _ _ = _
  rw [smul_single, eqv_t]; rfl

theorem smul_alg (w : W) (c : T) :
    w • (algebraMap T (DiamondLaurentAlgebra T ι M) c) = algebraMap T (DiamondLaurentAlgebra T ι M) c := by
  show w • AddMonoidAlgebra.single _ _ = _
  rw [smul_single]; congr 1
end act

theorem esymm_comp_perm₂ {R : Type} [CommRing R] {m : ℕ} (t : Fin m → R) (π : Equiv.Perm (Fin m)) (k : ℕ) :
    elementarySymmetricValue (fun i => t (π i)) k = elementarySymmetricValue t k := by
  unfold elementarySymmetricValue
  refine Finset.sum_nbij' (fun S => S.map π.toEmbedding) (fun S => S.map π.symm.toEmbedding) ?_ ?_ ?_ ?_ ?_
  · intro S hS; simp only [Finset.mem_powersetCard] at hS ⊢
    simpa using hS
  · intro S hS; simp only [Finset.mem_powersetCard] at hS ⊢
    simpa using hS
  · intro S _; ext; simp
  · intro S _; ext; simp
  · intro S _; simp [Finset.prod_map]

section fq
variable (q m : ℕ)
attribute [local instance] weylPositionAction rAct

def alpha : MvPolynomial (Fin q × Fin m) T →+* DiamondLaurentAlgebra T (Fin q × Fin m) M :=
  (aeval fun z : Fin q × Fin m => elementarySymmetricValue (fun i => ((tUnit (z.1, i) : (DiamondLaurentAlgebra T (Fin q × Fin m) M)ˣ) : DiamondLaurentAlgebra T (Fin q × Fin m) M)) (z.2.val + 1)).toRingHom

theorem alpha_X (z : Fin q × Fin m) :
    alpha (T := T) (M := M) q m (X z) = elementarySymmetricValue (fun i => ((tUnit (z.1, i) : (DiamondLaurentAlgebra T (Fin q × Fin m) M)ˣ) : DiamondLaurentAlgebra T (Fin q × Fin m) M)) (z.2.val + 1) := by
  simp [alpha]

theorem alpha_C (c : T) : alpha (T := T) (M := M) q m (C c) = algebraMap T _ c := by
  simp [alpha]

theorem alpha_fix (σ : WQ q m) (f : MvPolynomial (Fin q × Fin m) T) :
    σ • alpha (T := T) (M := M) q m f = alpha q m f := by
  have : (MulSemiringAction.toRingHom (WQ q m) _ σ).comp (alpha (T := T) (M := M) q m) = alpha q m := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp only [RingHom.comp_apply, alpha_C, MulSemiringAction.toRingHom_apply]
      exact smul_alg _ σ c
    · intro z
      rw [RingHom.comp_apply, alpha_X]
      unfold elementarySymmetricValue
      simp only [map_sum, map_prod, MulSemiringAction.toRingHom_apply]
      have h := esymm_comp_perm₂ (fun i => ((tUnit (z.1, i) : (DiamondLaurentAlgebra T (Fin q × Fin m) M)ˣ) : DiamondLaurentAlgebra T (Fin q × Fin m) M)) (σ z.1) (z.2.val + 1)
      unfold elementarySymmetricValue at h
      rw [← h]
      refine Finset.sum_congr rfl fun S _ => Finset.prod_congr rfl fun i _ => ?_
      rw [smul_t]; rfl
  exact congrArg (fun g => g f) this
end fq

theorem sub_top [Fintype ι] [NeZero M] (S : Subalgebra T (DiamondLaurentAlgebra T ι M)) (hd : ∀ z, ((diamondLaurentDeltaUnit z : (DiamondLaurentAlgebra T ι M)ˣ) : DiamondLaurentAlgebra T ι M) ∈ S)
    (ht : ∀ z, ((tUnit z : (DiamondLaurentAlgebra T ι M)ˣ) : DiamondLaurentAlgebra T ι M) ∈ S) (hi : ∀ z, ((tUnit z)⁻¹ : (DiamondLaurentAlgebra T ι M)ˣ).val ∈ S) : S = ⊤ := by
  let P : AddSubmonoid (DiamondLaurentExponent ι M) :=
    { carrier := {p | AddMonoidAlgebra.single p (1 : T) ∈ S}
      add_mem' := fun {p p'} hp hp' => by
        simp only [Set.mem_ofPred_eq] at hp hp' ⊢
        have := S.mul_mem hp hp'
        rwa [AddMonoidAlgebra.single_mul_single, one_mul] at this
      zero_mem' := by
        simp only [Set.mem_ofPred_eq]
        exact S.one_mem }
  have h1 : ∀ z (c : ZMod M), ((Pi.single z c, 0) : DiamondLaurentExponent ι M) ∈ P := by
    intro z c
    have e : ((Pi.single z c, 0) : DiamondLaurentExponent ι M) = c.val • (Pi.single z 1, 0) := by
      ext y
      · simp only [Prod.smul_fst]
        rw [← Pi.single_smul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
      · simp
    rw [e]; exact AddSubmonoid.nsmul_mem _ (hd z) _
  have h2 : ∀ z (b : ℤ), ((0, Pi.single z b) : DiamondLaurentExponent ι M) ∈ P := by
    intro z b
    have e : ((0, Pi.single z b) : DiamondLaurentExponent ι M) = b.toNat • (0, Pi.single z 1) + (-b).toNat • (0, -Pi.single z 1) := by
      ext y
      · simp
      · simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.single_apply]
        split_ifs <;> simp <;> omega
    rw [e]
    refine P.add_mem (AddSubmonoid.nsmul_mem _ (ht z) _) (AddSubmonoid.nsmul_mem _ (hi z) _)
  have hall : ∀ p : DiamondLaurentExponent ι M, p ∈ P := by
    intro p
    have e : p = ∑ z, (((Pi.single z (p.1 z), 0) : DiamondLaurentExponent ι M) + (0, Pi.single z (p.2 z))) := by
      rw [Finset.sum_add_distrib]
      ext y
      · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
      · simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    rw [e]
    exact AddSubmonoid.sum_mem _ fun z _ => P.add_mem (h1 z _) (h2 z _)
  suffices hx : ∀ x, x ∈ S from eq_top_iff.2 fun x _ => hx x
  intro x
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => exact S.zero_mem
  | add f g hf hg => exact S.add_mem hf hg
  | single p c =>
    have e : AddMonoidAlgebra.single p c = algebraMap T _ c * AddMonoidAlgebra.single p 1 := by
      rw [show algebraMap T (DiamondLaurentAlgebra T ι M) c = AddMonoidAlgebra.single 0 c from rfl,
        AddMonoidAlgebra.single_mul_single]
      simp
    rw [e]
    exact S.mul_mem (S.algebraMap_mem c) (hall p)

def sHom (A : Type) [CommRing A] (a : A →+* T) : AddMonoidAlgebra A (ι → ZMod M) →+* DiamondLaurentAlgebra T ι M :=
  AddMonoidAlgebra.liftNCRingHom ((algebraMap T _).comp a)
    { toFun := fun x => AddMonoidAlgebra.single (Multiplicative.toAdd x, 0) 1
      map_one' := rfl
      map_mul' := fun x y => by rw [AddMonoidAlgebra.single_mul_single]; simp }
    (fun _ _ => Commute.all _ _)

theorem sHom_alg (A : Type) [CommRing A] (a : A →+* T) (x : A) :
    sHom (ι := ι) (M := M) A a (algebraMap A _ x) = algebraMap T _ (a x) := by
  show AddMonoidAlgebra.liftNC _ _ (AddMonoidAlgebra.single 0 x) = _
  rw [AddMonoidAlgebra.liftNC_single]
  simp [AddMonoidAlgebra.one_def]
  rfl

theorem sHom_del (A : Type) [CommRing A] (a : A →+* T) (l : ι) :
    sHom (ι := ι) (M := M) A a (AddMonoidAlgebra.single (Pi.single l 1) 1) = ((diamondLaurentDeltaUnit l : (DiamondLaurentAlgebra T ι M)ˣ) : DiamondLaurentAlgebra T ι M) := by
  show AddMonoidAlgebra.liftNC _ _ (AddMonoidAlgebra.single _ 1) = _
  rw [AddMonoidAlgebra.liftNC_single]
  simp
  rfl

theorem normIdeal_le_diamondAugmentationIdeal {R ι : Type} [CommRing R] (M : ℕ) (δ : ι → Rˣ) (h : (M : R) = 0) : ratioNormIdeal M δ ≤ diamondAugmentationIdeal δ := by
  refine Ideal.span_le.2 ?_
  rintro x ⟨l, l', rfl⟩
  set y : R := ((δ l * (δ l')⁻¹ : Rˣ) : R)
  have hy : y - 1 ∈ diamondAugmentationIdeal δ := by
    have e : y - 1 = (((δ l')⁻¹ : Rˣ) : R) * (((δ l : R) - 1) - ((δ l' : R) - 1)) := by
      simp only [y, Units.val_mul]
      have := (δ l').inv_mul
      linear_combination this
    rw [e]
    exact Ideal.mul_mem_left _ _ (Ideal.sub_mem _ (Ideal.subset_span ⟨l, rfl⟩) (Ideal.subset_span ⟨l', rfl⟩))
  have hi : ∀ i : ℕ, y ^ i - 1 ∈ diamondAugmentationIdeal δ := by
    intro i
    rw [← geom_sum_mul]
    exact Ideal.mul_mem_left _ _ hy
  have e2 : ∑ i ∈ Finset.range M, y ^ i = ∑ i ∈ Finset.range M, (y ^ i - 1) + (M : R) := by
    simp [Finset.sum_sub_distrib]
  show ∑ i ∈ Finset.range M, y ^ i ∈ diamondAugmentationIdeal δ
  rw [e2, h, add_zero]
  exact Ideal.sum_mem _ fun i _ => hi i
end NormFunctor.DiamondLaurentRing
end
end
section

open scoped NumberField
open IsDedekindDomain
open ArithmeticGroupCohomology (Level Fn)
set_option linter.unusedVariables false

noncomputable section
namespace NormFunctor.TaylorWilesProductRep

variable {S 𝒢 : Type} [CommRing S] [Group 𝒢]

theorem mem_triv {N : Type} [AddCommGroup N] [Module S N] {K' : Subgroup 𝒢} {f : 𝒢 → N} :
    f ∈ (Level.triv S K').sub N ↔ ∀ k ∈ K', ∀ g, f (g * k) = f g := by
  constructor
  · intro h k hk g
    have := h ⟨k, hk⟩ g
    rw [show (Level.triv S K').χ ⟨k, hk⟩ = 1 from rfl, Units.val_one, one_smul] at this
    exact this
  · intro h k g
    rw [show (Level.triv S K').χ k = 1 from rfl, Units.val_one, one_smul]
    exact h k.1 k.2 g

theorem commute_single {x y : 𝒢} (h : Commute x y) :
    Commute (MonoidAlgebra.single x (1 : S)) (MonoidAlgebra.single y 1) := by
  simp only [Commute, SemiconjBy, MonoidAlgebra.single_mul_single, mul_one, h.eq]

theorem transl_comm {N : Type} [AddCommGroup N] [Module S N] {y : MonoidAlgebra S 𝒢} {c : 𝒢}
    (h : Commute y (MonoidAlgebra.single c 1)) (f : 𝒢 → N) :
    ArithmeticGroupCohomology.transl N y (fun x => f (x * c)) = fun x => ArithmeticGroupCohomology.transl N y f (x * c) := by
  have e1 : (fun x => f (x * c)) = ArithmeticGroupCohomology.transl N (MonoidAlgebra.single c (1 : S)) f := by
    funext x; simp [ArithmeticGroupCohomology.transl_single]
  have e2 : (fun x => ArithmeticGroupCohomology.transl N y f (x * c)) = ArithmeticGroupCohomology.transl N (MonoidAlgebra.single c (1 : S)) (ArithmeticGroupCohomology.transl N y f) := by
    funext x; simp [ArithmeticGroupCohomology.transl_single]
  have := congrArg (fun T => T f) (congrArg (ArithmeticGroupCohomology.transl N) h.eq)
  simp only [map_mul, Module.End.mul_apply] at this
  rw [e1, e2]; exact this

variable {F : Type} [Field F] [NumberField F] {q : ℕ} {w : Fin q → HeightOneSpectrum (𝓞 F)} {m : ℕ}
  {K : Subgroup 𝒢} (D : HyperspecialFactorData w m 𝒢 K)

theorem commute_multisetOperator_single {X : Multiset 𝒢} (hX : ∀ x ∈ X, D.p x = 1) (h : GQ w m) :
    Commute (opS S X) (MonoidAlgebra.single (D.j h) 1) := by
  unfold opS
  apply Commute.multiset_sum_left
  intro z hz
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hz
  exact commute_single (D.cm x h (hX x hx))

theorem exists_comm {I : Type} {X : I → Multiset 𝒢} (a : (Level.triv S (D.lev ⊥)).Act (MvPolynomial I S))
    (hs : IsSys a X) (hX : ∀ i, ∀ x ∈ X i, D.p x = 1) (t : MvPolynomial I S) :
    ∃ y : MonoidAlgebra S 𝒢, (∀ h, Commute y (MonoidAlgebra.single (D.j h) 1)) ∧
      a.op t - y ∈ (Level.triv S (D.lev ⊥)).ideal := by
  induction t using MvPolynomial.induction_on with
  | C s =>
    have := a.alg s
    rw [MvPolynomial.algebraMap_eq] at this
    exact ⟨algebraMap S _ s, fun h => Algebra.commutes _ _, this⟩
  | add p r hp hr =>
    obtain ⟨y1, c1, m1⟩ := hp
    obtain ⟨y2, c2, m2⟩ := hr
    refine ⟨y1 + y2, fun h => (c1 h).add_left (c2 h), ?_⟩
    have := add_mem (a.add p r) (add_mem m1 m2)
    convert this using 1; abel
  | mul_X p i hp =>
    obtain ⟨y1, c1, m1⟩ := hp
    refine ⟨y1 * opS S (X i), fun h => (c1 h).mul_left (commute_multisetOperator_single D (hX i) h), ?_⟩
    have e : a.op (p * MvPolynomial.X i) - y1 * opS S (X i) =
      (a.op (p * MvPolynomial.X i) - a.op p * a.op (MvPolynomial.X i)) + (a.op p - y1) * a.op (MvPolynomial.X i)
        + y1 * (a.op (MvPolynomial.X i) - opS S (X i)) := by noncomm_ring
    rw [e]
    exact add_mem (add_mem (a.mul _ _) (a.mem _ _ m1)) (Ideal.mul_mem_left _ _ (hs i))

theorem sub_right {N : Type} [AddCommGroup N] [Module S N] {f : 𝒢 → N}
    (hf : f ∈ (Level.triv S (D.lev ⊥)).sub N) (h : GQ w m) :
    (fun x => f (x * D.j h)) ∈ (Level.triv S (D.lev ⊥)).sub N := by
  rw [mem_triv] at hf ⊢
  intro k hk g
  have hp : D.p k = 1 := by
    simp only [HyperspecialFactorData.lev, Subgroup.mem_inf, Subgroup.mem_comap, Subgroup.mem_bot] at hk
    exact hk.2
  show f (g * k * D.j h) = f (g * D.j h)
  rw [mul_assoc, (D.cm k h hp).eq, ← mul_assoc, hf k hk]

theorem op_comm {I : Type} {X : I → Multiset 𝒢} (a : (Level.triv S (D.lev ⊥)).Act (MvPolynomial I S))
    (hs : IsSys a X) (hX : ∀ i, ∀ x ∈ X i, D.p x = 1) {N : Type} [AddCommGroup N] [Module S N]
    (t : MvPolynomial I S) {f : 𝒢 → N} (hf : f ∈ (Level.triv S (D.lev ⊥)).sub N) (h : GQ w m) :
    ArithmeticGroupCohomology.transl N (a.op t) (fun x => f (x * D.j h)) = fun x => ArithmeticGroupCohomology.transl N (a.op t) f (x * D.j h) := by
  obtain ⟨y, hc, hy⟩ := exists_comm D a hs hX t
  rw [ArithmeticGroupCohomology.Level.Act.congr N hy (sub_right D hf h), ArithmeticGroupCohomology.Level.Act.congr N hy hf, transl_comm (hc h)]

def rightTranslationRep₂ {I : Type} {X : I → Multiset 𝒢} (a : (Level.triv S (D.lev ⊥)).Act (MvPolynomial I S))
    (hs : IsSys a X) (hX : ∀ i, ∀ x ∈ X i, D.p x = 1) (N : Type) [AddCommGroup N] [Module S N] :
    Representation (MvPolynomial I S) (GQ w m) (Fn a N) where
  toFun h :=
    { toFun := fun f => ⟨fun x => f.val (x * D.j h), sub_right D f.2 h⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun t f => ArithmeticGroupCohomology.Fn.ext fun g => by
        show ArithmeticGroupCohomology.transl N (a.op t) f.val (g * D.j h) = ArithmeticGroupCohomology.transl N (a.op t) (fun x => f.val (x * D.j h)) g
        exact (congrFun (op_comm D a hs hX t f.2 h) g).symm }
  map_one' := LinearMap.ext fun f => ArithmeticGroupCohomology.Fn.ext fun g => by show f.val _ = f.val g; simp
  map_mul' x y := LinearMap.ext fun f => ArithmeticGroupCohomology.Fn.ext fun g => by show f.val _ = f.val _; simp [mul_assoc]

theorem rightTranslationRep_val {I : Type} {X : I → Multiset 𝒢} (a : (Level.triv S (D.lev ⊥)).Act (MvPolynomial I S))
    (hs : IsSys a X) (hX : ∀ i, ∀ x ∈ X i, D.p x = 1) (N : Type) [AddCommGroup N] [Module S N]
    (h : GQ w m) (f : Fn a N) (x : 𝒢) : (rightTranslationRep₂ D a hs hX N h f).val x = f.val (x * D.j h) := rfl

end NormFunctor.TaylorWilesProductRep

end
end
