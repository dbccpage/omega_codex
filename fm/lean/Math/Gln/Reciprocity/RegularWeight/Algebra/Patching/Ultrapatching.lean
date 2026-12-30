import Gln.Functoriality.SmallRank.HomologicalAlgebra.DerivedPatching.FreeComplexes
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.IdempotentFactorisation
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UniversalProperty
import Gln.Functoriality.SmallRank.HomologicalAlgebra.DerivedPatching.PatchingTowers
import Gln.Functoriality.SmallRank.HomologicalAlgebra.DerivedPatching.GaussianElimination
import Gln.Functoriality.SmallRank.HomologicalAlgebra.DerivedPatching.MinimalModels
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.CompletedTensorFlatness
import Gln.Reciprocity.RegularWeight.Algebra.Patching.PowerSeriesIdealPowers
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing PolarisedDeformation Filter
open DerivedPatching (SquareMatrix₉ RaisesDegreeBy Dif IsMatrixChainMap IsMatrixNullHomotopic KillsCohomology₃ Act Ann Cx cc)

noncomputable section
namespace NormFunctor
def TermsFreeOverQuotient {T A : Type} [CommRing T] [CommRing A] (C : Cx T) (s : A →+* T) (𝔞 : Ideal A) : Prop :=
  ∀ j, ∃ (ι : Type) (u : C.X j ≃+ (ι →₀ A ⧸ 𝔞)), ∀ (a : A) v, u (s a • v) = a • u v
def nullHomotopicSet {A P : Type} [CommRing A] {n : ℕ} (dg : Fin n → ℕ) (d : SquareMatrix₉ n A) (τ : P → SquareMatrix₉ n A) : Set P :=
  {f | IsMatrixNullHomotopic dg d (τ f)}
def Card {T : Type} [CommRing T] (C : Cx T) (𝔟 : Ideal T) (c : ℕ → ℕ) (D : ℕ) : Prop :=
  (∀ j, Finite (C.H 𝔟 j) ∧ Nat.card (C.H 𝔟 j) = c j) ∧ ∀ j, D < j → c j = 1

variable {l : ℕ} [Fact l.Prime]
def augmentationSupMaximalPow (E : Cf l) (h r : ℕ) [IsLocalRing (PS E h)] : Ideal (PS E h) :=
  Ideal.span (Set.range MvPowerSeries.X) ⊔ maximalIdeal (PS E h) ^ r

structure Tower (E : Cf l) (h D : ℕ) [IsLocalRing (PS E h)] (U : Ultrafilter ℕ) (H : ℕ → Type)
    [∀ n, CommRing (H n)] (s : ∀ n, PS E h →+* H n) : Type 1 where
  κ : ℕ → ℕ
  c : ℕ → ℕ
  C : ∀ n, Cx (H n)
  lim : Tendsto κ (U : Filter ℕ) atTop
  good : ∀ᶠ n in (U : Filter ℕ), TermsFreeOverQuotient (C n) (s n) (maximalIdeal (PS E h) ^ κ n) ∧
    Card (C n) ((maximalIdeal (PS E h)).map (s n)) c D
section
variable {E : Cf l} {h D : ℕ} [IsLocalRing (PS E h)] {U : Ultrafilter ℕ} {H : ℕ → Type}
  [∀ n, CommRing (H n)] {s : ∀ n, PS E h →+* H n}
def Tower.Kill (𝒯 : Tower E h D U H s) (j : ℕ) (f : ∀ n, H n) : Prop :=
  ∀ r, ∀ᶠ n in (U : Filter ℕ), f n ∈ (𝒯.C n).QuotientCohomologyAnnihilator ((augmentationSupMaximalPow E h r).map (s n)) j
def Tower.OccursInFibre (𝒯 : Tower E h D U H s) {P : Type} [CommRing P] (α : P →+* ∀ n, H n) (y : P →+* Ql l) (j : ℕ) : Prop :=
  ∀ f, 𝒯.Kill j (α f) → y f = 0
def AugPt {P : Type} [CommRing P] (σ : PS E h →+* P) (y : P →+* Ql l) : Prop :=
  ∀ a, y (σ a) = (cc E h a : OE E)
def Intl (U : Ultrafilter ℕ) (s : ∀ n, PS E h →+* H n) (𝔄 : Ideal (∀ n, H n)) : Prop :=
  ∀ k, ∃ (c : ℕ) (𝔨 : ∀ n, Ideal (H n)), (∀ n, Finite (H n ⧸ 𝔨 n) ∧ Nat.card (H n ⧸ 𝔨 n) ≤ c) ∧
    ∀ f : ∀ n, H n, (∀ᶠ n in (U : Filter ℕ), f n ∈ 𝔨 n) →
      f ∈ 𝔄 ⊔ (maximalIdeal (PS E h) ^ k).map (RingHom.pi s)
end

namespace C
def MinimalModelOverFiniteQuotient : Prop := ∀ (A T : Type) [CommRing A] [CommRing T] (s : A →+* T) (𝔞 𝔪A : Ideal A) (C : Cx T)
  (n : ℕ) (dg : Fin n → ℕ), 𝔪A.IsMaximal → Finite (A ⧸ 𝔞) → (∃ r, 𝔪A ^ r ≤ 𝔞) → 𝔞 ≤ 𝔪A → TermsFreeOverQuotient C s 𝔞 →
  (∀ j, Finite (C.H (𝔪A.map s) j) ∧
    Nat.card (C.H (𝔪A.map s) j) = Nat.card (A ⧸ 𝔪A) ^ (Finset.univ.filter fun i => dg i = j).card) →
  ∃ (d : SquareMatrix₉ n (A ⧸ 𝔞)) (τ : T → SquareMatrix₉ n (A ⧸ 𝔞)), Act s (Ideal.Quotient.mk 𝔞) dg d τ ∧
    ∀ (𝔟 : Ideal A) (h𝔟 : 𝔞 ≤ 𝔟) j, Ann (Ideal.Quotient.factor h𝔟) dg d τ j = C.QuotientCohomologyAnnihilator (𝔟.map s) j
def GhostQ : Prop := ∀ (A T : Type) [CommRing A] [CommRing T] [IsLocalRing A] [Finite A] (s : A →+* T) (C : Cx T)
  (c : ℕ → ℕ) (D : ℕ), C.Fr s → Card C ((maximalIdeal A).map s) c D → ∀ f : T, (∀ j, f ∈ C.QuotientCohomologyAnnihilator ⊥ j) →
  ∀ (𝔟 : Ideal A) j, f ^ (D + 1) ∈ C.QuotientCohomologyAnnihilator (𝔟.map s) j
def Pat : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (h D : ℕ) [IsLocalRing (PS E h)] (U : Ultrafilter ℕ)
  (H : ℕ → Type) [∀ n, CommRing (H n)] (s : ∀ n, PS E h →+* H n) (𝒯 : Tower E h D U H s),
  FiniteDimensional ℚ_[l] E → ∃ (N : ℕ) (dg : Fin N → ℕ) (d : SquareMatrix₉ N (PS E h)) (τ : (∀ n, H n) → SquareMatrix₉ N (PS E h)),
    Act (RingHom.pi s) (RingHom.id _) dg d τ ∧ (∀ i, dg i ≤ D) ∧
    (∀ f : ∀ n, H n, (∀ᶠ n in (U : Filter ℕ), ∀ j, f n ∈ (𝒯.C n).QuotientCohomologyAnnihilator ⊥ j) → IsMatrixNullHomotopic dg d (τ (f ^ (D + 1)))) ∧
    (∀ f j r, KillsCohomology₃ dg (d.map (Ideal.Quotient.mk (augmentationSupMaximalPow E h r))) ((τ f).map (Ideal.Quotient.mk (augmentationSupMaximalPow E h r))) j ↔
      ∀ᶠ n in (U : Filter ℕ), f n ∈ (𝒯.C n).QuotientCohomologyAnnihilator ((augmentationSupMaximalPow E h r).map (s n)) j) ∧
    ∀ k, ∃ (c : ℕ) (𝔨 : ∀ n, Ideal (H n)), (∀ n, Finite (H n ⧸ 𝔨 n) ∧ Nat.card (H n ⧸ 𝔨 n) ≤ c) ∧
      ∀ f : ∀ n, H n, (∀ᶠ n in (U : Filter ℕ), f n ∈ 𝔨 n) →
        IsMatrixNullHomotopic dg (d.map (Ideal.Quotient.mk (maximalIdeal (PS E h) ^ k)))
          ((τ f).map (Ideal.Quotient.mk (maximalIdeal (PS E h) ^ k)))
def OperatorsModHomotopyFiniteArtinRees : Prop := ∀ (A P : Type) [CommRing A] [IsNoetherianRing A] [CommRing P] (σ : A →+* P) (N : ℕ)
  (dg : Fin N → ℕ) (d : SquareMatrix₉ N A) (τ : P → SquareMatrix₉ N A), Act σ (RingHom.id A) dg d τ →
  ∃ 𝔄 : Ideal P, (𝔄 : Set P) = nullHomotopicSet dg d τ ∧ ((Ideal.Quotient.mk 𝔄).comp σ).Finite ∧
    ∀ (𝔪 : Ideal A) (k : ℕ), ∃ k', ∀ f, IsMatrixNullHomotopic dg (d.map (Ideal.Quotient.mk (𝔪 ^ k')))
      ((τ f).map (Ideal.Quotient.mk (𝔪 ^ k'))) → f ∈ 𝔄 ⊔ (𝔪 ^ k).map σ
def IntegralTorsionOccurrence : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (h : ℕ) [IsLocalRing (PS E h)] (N : ℕ) (dg : Fin N → ℕ)
  (d : SquareMatrix₉ N (PS E h)), FiniteDimensional ℚ_[l] E → Dif dg d → ∃ e : ℕ, ∀ (X : SquareMatrix₉ N (PS E h)) (j : ℕ), IsMatrixChainMap dg d X →
  ((∀ r, KillsCohomology₃ dg (d.map (Ideal.Quotient.mk (augmentationSupMaximalPow E h r))) (X.map (Ideal.Quotient.mk (augmentationSupMaximalPow E h r))) j) →
    KillsCohomology₃ dg (d.map (cc E h)) (X.map (cc E h)) j) ∧
  (KillsCohomology₃ dg (d.map (cc E h)) (X.map (cc E h)) j → ∀ r, KillsCohomology₃ dg (d.map (Ideal.Quotient.mk (augmentationSupMaximalPow E h r)))
    ((((l : PS E h) ^ e) • X).map (Ideal.Quotient.mk (augmentationSupMaximalPow E h r))) j)
def Depth : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (h N a d₀ : ℕ) (P : Type) [CommRing P] (σ : PS E h →+* P)
  (dg : Fin N → ℕ) (d : SquareMatrix₉ N (PS E h)) (τ : P → SquareMatrix₉ N (PS E h)) (y : P →+* Ql l), FiniteDimensional ℚ_[l] E →
  Act σ (RingHom.id _) dg d τ → (∀ a, y (σ a) = (cc E h a : OE E)) →
  (∃ j, Ann (cc E h) dg d τ j ⊆ RingHom.ker y) →
  (∀ j, Ann (cc E h) dg d τ j ⊆ RingHom.ker y → a ≤ j ∧ j ≤ a + d₀) →
  ∃ x : Ideal P, x.IsPrime ∧ x ≤ RingHom.ker y ∧ nullHomotopicSet dg d τ ⊆ x ∧
    ((h - d₀ + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (P ⧸ x)
def NakayamaForOperators : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (h N : ℕ) (P : Type) [CommRing P] (σ : PS E h →+* P)
  (dg : Fin N → ℕ) (d : SquareMatrix₉ N (PS E h)) (τ : P → SquareMatrix₉ N (PS E h)) (y : P →+* Ql l), FiniteDimensional ℚ_[l] E →
  Act σ (RingHom.id _) dg d τ → (∀ a, y (σ a) = (cc E h a : OE E)) → nullHomotopicSet dg d τ ⊆ RingHom.ker y →
  ∃ j, Ann (cc E h) dg d τ j ⊆ RingHom.ker y
def AbstractAutomorphicPatching : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (h D : ℕ) [IsLocalRing (PS E h)] (U : Ultrafilter ℕ)
  (H : ℕ → Type) [∀ n, CommRing (H n)] (s : ∀ n, PS E h →+* H n) (𝒯 : Tower E h D U H s),
  FiniteDimensional ℚ_[l] E → ∃ 𝔄 : Ideal (∀ n, H n), ((Ideal.Quotient.mk 𝔄).comp (RingHom.pi s)).Finite ∧
    Intl U s 𝔄 ∧
    (∀ f : ∀ n, H n, (∀ᶠ n in (U : Filter ℕ), ∀ j, f n ∈ (𝒯.C n).QuotientCohomologyAnnihilator ⊥ j) → f ∈ 𝔄.radical) ∧
    ∀ (P : Type) [CommRing P] (σ : PS E h →+* P) (α : P →+* ∀ n, H n), α.comp σ = RingHom.pi s →
      (∀ y : P →+* Ql l, AugPt σ y → 𝔄.comap α ≤ RingHom.ker y → ∃ j, 𝒯.OccursInFibre α y j) ∧
      ∀ (y : P →+* Ql l) (a d₀ : ℕ), AugPt σ y → (∃ j, 𝒯.OccursInFibre α y j) →
        (∀ j, 𝒯.OccursInFibre α y j → a ≤ j ∧ j ≤ a + d₀) → ∃ x : Ideal P, x.IsPrime ∧ x ≤ RingHom.ker y ∧
          𝔄.comap α ≤ x ∧ ((h - d₀ + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (P ⧸ x)
def FiniteDomainCompleteLocal : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (h : ℕ) (P : Type) [CommRing P] (σ : PS E h →+* P)
  (x : Ideal P) (y : P →+* OE E), FiniteDimensional ℚ_[l] E → x.IsPrime → ((Ideal.Quotient.mk x).comp σ).Finite →
  x ≤ RingHom.ker y → (∀ a, y (σ a) = cc E h a) →
  ∃ (B : CompleteNoetherianLocalAlgebra E) (π : P →+* B.R) (y' : B.R →ₐ[OE E] OE E), Function.Surjective π ∧ RingHom.ker π = x ∧
    (∀ o : OE E, π (σ (MvPowerSeries.C o)) = algebraMap _ _ o) ∧ (∀ f, y' (π f) = y f) ∧
    Module.Finite (OE E) (B.R ⧸ Ideal.span (Set.range fun i => π (σ (MvPowerSeries.X i))))
def Pts : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (h : ℕ) [IsLocalRing (PS E h)] (U : Ultrafilter ℕ)
  (W : Type) [Group W] [Finite W] (R : ℕ → Type) [∀ n, CommRing (R n)] [∀ n, MulSemiringAction W (R n)]
  (s : ∀ n, PS E h →+* FixedPoints.subring (R n) W) (𝔄 : Ideal (∀ n, FixedPoints.subring (R n) W))
  (𝔍 : ∀ n, Ideal (R n)) (G : ℕ) (γ : ∀ n, Fin G → R n) (P : Type) [CommRing P] (σ : PS E h →+* P)
  (α : P →+* ∀ n, FixedPoints.subring (R n) W) (g : P) (z : P →+* Ql l), FiniteDimensional ℚ_[l] E →
  α.comp σ = RingHom.pi s → ((Ideal.Quotient.mk 𝔄).comp (RingHom.pi s)).Finite → Intl U s 𝔄 →
  (∀ n, Submodule.span (FixedPoints.subring (R n) W) (Set.range (γ n)) = ⊤) →
  (∀ b : ∀ n, FixedPoints.subring (R n) W, (∀ n, (b n : R n) ∈ 𝔍 n) → ∃ c : ℕ, c ≠ 0 ∧ c * (α g * b) ∈ 𝔄.radical) →
  (∀ o : OE E, z (σ (MvPowerSeries.C o)) = o) → 𝔄.comap α ≤ RingHom.ker z → z g ≠ 0 →
  ∃ (E' : Cf l) (zz : (∀ n, R n) →+* OE E'), E ≤ E' ∧ FiniteDimensional ℚ_[l] E' ∧
    (∀ f, (zz (fun n => (α f n : R n)) : Ql l) = z f) ∧
    ∀ k : ℕ, ∃ S ∈ U, ∃ x : ∀ n ∈ S, R n →+* OE E' ⧸ Ideal.span {(l : OE E') ^ k},
      (∀ n hn, 𝔍 n ≤ RingHom.ker (x n hn)) ∧
      ∀ f, ∀ᶠ n in (U : Filter ℕ), ∀ hn : n ∈ S, x n hn (f n) = Ideal.Quotient.mk _ (zz f)
end C
end NormFunctor
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing PolarisedDeformation
open DerivedPatching (Cx)

noncomputable section
namespace NormFunctor
structure Filt {A : Type} [CommRing A] (𝔫 : Ideal A) (ϖ : A) (v r b : ℕ) : Type where
  F : ℕ → Ideal A
  μ : ℕ → A
  top : F 0 = ⊤
  bot : F r = ⊥
  step : ∀ i < r, F i = F (i + 1) ⊔ Ideal.span {μ i}
  mul : ∀ i < r, ∀ a ∈ 𝔫, μ i * a ∈ F (i + 1)
  sat : ∀ i < r, ∀ (c : ℕ) a, μ i * a ∈ F (i + 1) ⊔ Ideal.span {ϖ ^ c} → a ∈ 𝔫 ⊔ Ideal.span {ϖ ^ c}
  zero : ϖ ^ b = 0
  two : ∀ (c : ℕ) a, c + v ≤ b → 2 * a ∈ 𝔫 ⊔ Ideal.span {ϖ ^ (c + v)} → a ∈ 𝔫 ⊔ Ideal.span {ϖ ^ c}
def uniformizerVariablesPowIdeal {l : ℕ} [Fact l.Prime] {E : Cf l} (ϖ : OE E) (h b k : ℕ) : Ideal (PS E h) :=
  Ideal.span {MvPowerSeries.C ϖ ^ b} ⊔ Ideal.span (Set.range MvPowerSeries.X) ^ k

def ratioNormIdeal {R ι : Type} [CommRing R] (M : ℕ) (δ : ι → Rˣ) : Ideal R :=
  Ideal.span {x | ∃ l l', x = ∑ i ∈ Finset.range M, ((δ l * (δ l')⁻¹ : Rˣ) : R) ^ i}
def diamondAugmentationIdeal {R ι : Type} [CommRing R] (δ : ι → Rˣ) : Ideal R := Ideal.span (Set.range fun l => (δ l : R) - 1)
def diamondEliminationIdeal {R ι : Type} [CommRing R] (δ : ι → Rˣ) (P : ι → R) : Ideal R :=
  Ideal.span (Set.range fun l => (δ l : R) - 1 - P l)
def TermsFreeOverGroupAlgebra {A R ι : Type} [CommRing A] [CommRing R] [Fintype ι] (C : Cx R) (a : A →+* R) (M : ℕ) (δ : ι → Rˣ) : Prop :=
  ∃ s : AddMonoidAlgebra A (ι → ZMod M) →+* R, (∀ x, s (algebraMap A _ x) = a x) ∧
    (∀ l, ∀ [DecidableEq ι], s (AddMonoidAlgebra.single (Pi.single l 1) 1) = δ l) ∧ C.Fr s
def FreeMod {A R : Type} [CommRing A] [CommRing R] (C : Cx R) (a : A →+* R) (𝔷 : Ideal R) : Prop :=
  ∀ j, ∃ (κ : Type) (u : (C.X j ⧸ (𝔷 • ⊤ : Submodule R (C.X j))) ≃+ (κ →₀ A)), ∀ (x : A) v, u (a x • v) = x • u v

structure IwahoriLevelComplex (A R 𝕋 ι W : Type) [CommRing A] [CommRing R] [CommRing 𝕋] [Fintype ι] [Group W] [Fintype W]
    [MulAction W ι] [MulSemiringAction W R] (a : A →+* 𝕋) (α : 𝕋 →+* R) (M : ℕ) (δ : ι → Rˣ) : Type 1 where
  C₁ : Cx R
  C₀ : Cx 𝕋
  s : W → ∀ j, C₁.X j →+ C₁.X j
  inc : ∀ j, C₀.X j →+ C₁.X j ⧸ (diamondAugmentationIdeal δ • ⊤ : Submodule R (C₁.X j))
  pr : ∀ j, C₁.X j →+ C₀.X j
  fix : ∀ (w : W) f, w • α f = α f
  perm : ∀ (w : W) l, w • (δ l : R) = δ (w • l)
  free₁ : TermsFreeOverGroupAlgebra C₁ (α.comp a) M δ
  free₀ : C₀.Fr a
  s_d : ∀ w j x, s w (j + 1) (C₁.d j x) = C₁.d j (s w j x)
  s_smul : ∀ w j (r : R) x, s w j (r • x) - (w • r) • s w j x ∈ (ratioNormIdeal M δ • ⊤ : Submodule R (C₁.X j))
  s_one : ∀ j x, s 1 j x = x
  s_mul : ∀ w w' j x, s w j (s w' j x) - s (w * w') j x ∈ (ratioNormIdeal M δ • ⊤ : Submodule R (C₁.X j))
  inc_d : ∀ j y x, inc j y = Submodule.Quotient.mk x → inc (j + 1) (C₀.d j y) = Submodule.Quotient.mk (C₁.d j x)
  inc_smul : ∀ j (f : 𝕋) y, inc j (f • y) = α f • inc j y
  projectionSurjective₂ : ∀ j, Function.Surjective (pr j)
  incProjectionEqSum : ∀ j x, inc j (pr j x) = Submodule.Quotient.mk (∑ w, s w j x)
  inc_inj : ∀ j (𝔠 : Ideal A) y, inc j y ∈ (𝔠.map (α.comp a) • ⊤ : Submodule R _) →
    y ∈ (𝔠.map a • ⊤ : Submodule 𝕋 (C₀.X j))
  inv : ∀ j (𝔠 𝔠' : Ideal A), (∀ x, 2 * x ∈ 𝔠 → x ∈ 𝔠') → ∀ x : C₁.X j,
    (∀ w, s w j x - x ∈ ((diamondAugmentationIdeal δ ⊔ 𝔠.map (α.comp a)) • ⊤ : Submodule R (C₁.X j))) →
    ∃ y, Submodule.Quotient.mk x - inc j y ∈ (𝔠'.map (α.comp a) • ⊤ : Submodule R _)

namespace C
def FiltEx : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (ϖ : OE E), FiniteDimensional ℚ_[l] E →
  (‖(ϖ : Ql l)‖ < 1 ∧ ∀ o : OE E, ‖(o : Ql l)‖ < 1 → ϖ ∣ o) → ∃ v : ℕ, ∀ h k : ℕ, ∃ r : ℕ, ∀ b : ℕ, 0 < b → 0 < k →
    Finite (PS E h ⧸ uniformizerVariablesPowIdeal ϖ h b k) ∧ IsLocalRing (PS E h ⧸ uniformizerVariablesPowIdeal ϖ h b k) ∧
    Nonempty (Filt ((Ideal.span (Set.range MvPowerSeries.X)).map (Ideal.Quotient.mk (uniformizerVariablesPowIdeal ϖ h b k)))
      (Ideal.Quotient.mk (uniformizerVariablesPowIdeal ϖ h b k) (MvPowerSeries.C ϖ)) v r b) ∧
    ∃ (N : ℕ) (u : (PS E h ⧸ uniformizerVariablesPowIdeal ϖ h b k) ≃+ (Fin N → OE E ⧸ Ideal.span {ϖ ^ b})),
      ∀ (o : OE E) x, u (Ideal.Quotient.mk _ (MvPowerSeries.C o) * x) = o • u x
def Unip : Prop := ∀ (l b k : ℕ), l.Prime → ∃ n₀, ∀ n ≥ n₀, ∀ (R ι : Type) [CommRing R] (𝔫 : Ideal R) (δ : ι → Rˣ)
  (P : ι → R), (l : R) ^ b = 0 → 𝔫 ^ k = ⊥ → (∀ i, P i ∈ 𝔫) →
  (∀ i, (1 + P i) ^ l ^ n = 1) ∧ ratioNormIdeal (l ^ n) δ ≤ diamondEliminationIdeal δ P
def Twist : Prop := GhostQ → ∀ (A R ι : Type) [CommRing A] [IsLocalRing A] [Finite A] [CommRing R] [Fintype ι]
  (a : A →+* R) (l n : ℕ) (δ : ι → Rˣ) (P : ι → R) (C : Cx R) (c : ℕ → ℕ) (D : ℕ), l.Prime →
  (l : A) ∈ maximalIdeal A → TermsFreeOverGroupAlgebra C a (l ^ n) δ → (∀ i, P i ∈ (maximalIdeal A).map a) →
  (∀ i, (1 + P i) ^ l ^ n = 1) → Card C (diamondAugmentationIdeal δ ⊔ (maximalIdeal A).map a) c D →
  FreeMod C a (diamondEliminationIdeal δ P) ∧ ∀ f : R, (∀ j, f ∈ C.QuotientCohomologyAnnihilator ⊥ j) → ∀ (𝔟 : Ideal A) j,
    f ^ (D + 1) ∈ C.QuotientCohomologyAnnihilator (diamondEliminationIdeal δ P ⊔ 𝔟.map a) j
def ComplexOfNorms : Prop := ∀ (A R 𝕋 ι W : Type) [CommRing A] [IsLocalRing A] [Finite A] [CommRing R] [CommRing 𝕋]
  [Fintype ι] [Group W] [Fintype W] [MulAction W ι] [MulSemiringAction W R] (a : A →+* 𝕋) (α : 𝕋 →+* R) (M : ℕ)
  (δ : ι → Rˣ) (L : IwahoriLevelComplex A R 𝕋 ι W a α M δ) (P : ι → R) (𝔫 𝔟 : Ideal A) (ϖ : A) (v r b c : ℕ)
  (α' : 𝕋 →+* FixedPoints.subring R W), (∀ f, (α' f : R) = α f) → Nonempty (Filt 𝔫 ϖ v r b) → c + r * v ≤ b →
  ϖ ^ c ∈ 𝔟 → 𝔫 ≠ ⊤ → 𝔟 ≠ ⊤ → (∀ i, P i ∈ 𝔫.map (α.comp a)) → (∀ (w : W) i, w • P i = P (w • i)) →
  ratioNormIdeal M δ ≤ diamondEliminationIdeal δ P → FreeMod L.C₁ (α.comp a) (diamondEliminationIdeal δ P) →
  ∃ D : Cx (FixedPoints.subring R W), TermsFreeOverQuotient D (α'.comp a) 𝔟 ∧
    (∀ 𝔠 : Ideal A, 𝔫 ⊔ 𝔟 ≤ 𝔠 → ∀ j, Nonempty (D.H (𝔠.map (α'.comp a)) j ≃ L.C₀.H (𝔠.map a) j) ∧
      ∀ f, α' f ∈ D.QuotientCohomologyAnnihilator (𝔠.map (α'.comp a)) j ↔ f ∈ L.C₀.QuotientCohomologyAnnihilator (𝔠.map a) j) ∧
    ∀ (x : FixedPoints.subring R W) j, (x : R) ∈ L.C₁.QuotientCohomologyAnnihilator (diamondEliminationIdeal δ P ⊔ 𝔟.map (α.comp a)) j →
      (Fintype.card W : FixedPoints.subring R W) * x ∈ D.QuotientCohomologyAnnihilator ⊥ j
end C
end NormFunctor
end
end
section

open scoped Classical NumberField
open IsLocalRing IsDedekindDomain
open DerivedPatching (Cx)
open TameTaylorWilesSystems (Fv Gv IwahoriSubgroup₃ Kx Mon diagonalPowerOnSet uniformiserDiagonal₂ firstS)

set_option linter.unusedVariables false
noncomputable section
namespace NormFunctor
def inhomogeneousCochainComplex {T Γ N : Type} [CommRing T] [Group Γ] [AddCommGroup N] [Module T N] (ρ : Representation T Γ N) : Cx T where
  X j := (groupCohomology.inhomogeneousCochains (Rep.of ρ)).X j
  d j := ((groupCohomology.inhomogeneousCochains (Rep.of ρ)).d j (j + 1)).hom
  sq j v := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, HomologicalComplex.d_comp_d]; rfl
def IsProductOfCopies {A T : Type} [CommRing A] [CommRing T] (s : A →+* T) (N : Type) [AddCommGroup N] [Module T N] : Prop :=
  ∃ (κ : Type) (u : N ≃+ (κ → A)), ∀ a v, u (s a • v) = a • u v

structure IwahoriLevelModule (A R 𝕋 ι W Γ : Type) [CommRing A] [CommRing R] [CommRing 𝕋] [Fintype ι] [Group W] [Fintype W]
    [MulAction W ι] [MulSemiringAction W R] [Group Γ] (a : A →+* 𝕋) (α : 𝕋 →+* R) (M : ℕ) (δ : ι → Rˣ) : Type 1 where
  M₁ : Type
  M₀ : Type
  [g₁ : AddCommGroup M₁]
  [g₀ : AddCommGroup M₀]
  [m₁ : Module R M₁]
  [m₀ : Module 𝕋 M₀]
  ρ₁ : Representation R Γ M₁
  ρ₀ : Representation 𝕋 Γ M₀
  s : W → M₁ →+ M₁
  inc : M₀ →+ M₁ ⧸ (diamondAugmentationIdeal δ • ⊤ : Submodule R M₁)
  pr : M₁ →+ M₀
  fix : ∀ (w : W) f, w • α f = α f
  perm : ∀ (w : W) l, w • (δ l : R) = δ (w • l)
  free₁ : ∃ s : AddMonoidAlgebra A (ι → ZMod M) →+* R, (∀ x, s (algebraMap A _ x) = α (a x)) ∧
    (∀ l, s (AddMonoidAlgebra.single (Pi.single l 1) 1) = δ l) ∧ IsProductOfCopies s M₁
  free₀ : IsProductOfCopies a M₀
  s_ρ : ∀ w γ x, s w (ρ₁ γ x) = ρ₁ γ (s w x)
  s_smul : ∀ w (r : R) x, s w (r • x) - (w • r) • s w x ∈ (ratioNormIdeal M δ • ⊤ : Submodule R M₁)
  s_one : ∀ x, s 1 x = x
  s_mul : ∀ w w' x, s w (s w' x) - s (w * w') x ∈ (ratioNormIdeal M δ • ⊤ : Submodule R M₁)
  inc_ρ : ∀ γ y x, inc y = Submodule.Quotient.mk x → inc (ρ₀ γ y) = Submodule.Quotient.mk (ρ₁ γ x)
  inc_smul : ∀ (f : 𝕋) y, inc (f • y) = α f • inc y
  moduleProjectionSurjective : Function.Surjective pr
  incModuleProjectionEqSum : ∀ x, inc (pr x) = Submodule.Quotient.mk (∑ w, s w x)
  inc_inj : ∀ (𝔠 : Ideal A) y, inc y ∈ (𝔠.map (α.comp a) • ⊤ : Submodule R _) → y ∈ (𝔠.map a • ⊤ : Submodule 𝕋 M₀)
  inv : ∀ (𝔠 𝔠' : Ideal A), (∀ x, 2 * x ∈ 𝔠 → x ∈ 𝔠') → ∀ x : M₁,
    (∀ w, s w x - x ∈ ((diamondAugmentationIdeal δ ⊔ 𝔠.map (α.comp a)) • ⊤ : Submodule R M₁)) →
    ∃ y, Submodule.Quotient.mk x - inc y ∈ (𝔠'.map (α.comp a) • ⊤ : Submodule R _)
attribute [instance] IwahoriLevelModule.g₁ IwahoriLevelModule.g₀ IwahoriLevelModule.m₁ IwahoriLevelModule.m₀

section gen
variable {T 𝒢 N : Type} [CommRing T] [Group 𝒢] [AddCommGroup N] [Module T N] (ρ : Representation T 𝒢 N)
def fixedVectors₂ (J : Subgroup 𝒢) : Submodule T N := ⨅ u ∈ J, LinearMap.ker (ρ u - 1)
def hkG (U V : Subgroup 𝒢) (g : 𝒢) : Module.End T N := ∑ᶠ c : U ⧸ TameTaylorWilesSystems.cap U V g, ρ ((c.out : U) * g)
def ratioNormSpan {ι : Type} (J : Subgroup 𝒢) (M : ℕ) (e : ι → 𝒢) : Submodule T N :=
  Submodule.span T {z | ∃ l l', ∃ y ∈ fixedVectors₂ ρ J, z = ∑ i ∈ Finset.range M, ρ ((e l * (e l')⁻¹) ^ i) y}
def Coind {A : Type} [CommRing A] (a : A →+* T) (K : Subgroup 𝒢) : Prop :=
  ∃ (κ : Type) (u : N ≃+ (K → κ → A)), (∀ x v, u (a x • v) = x • u v) ∧ ∀ (k : K) v y, u (ρ k v) y = u v (y * k)
end gen

section loc
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
def IwahoriPowerSubgroup (m M : ℕ) : Subgroup (Gv v m) := IwahoriSubgroup₃ v m ⊓ Subgroup.closure
  {g | g ∈ IwahoriSubgroup₃ v m ∧ ∀ i, ∃ y : Fv v, Valued.v y = 1 ∧ Valued.v (g.val i i - y ^ M) < 1}
variable {v}
def diagonalUnitAt {m : ℕ} (u : (Fv v)ˣ) (l : Fin m) : Gv v m := diagonalPowerOnSet u {l}
structure TaylorWilesLocalData₂ (M : ℕ) (ϖ u : (Fv v)ˣ) : Prop where
  unif : TameTaylorWilesSystems.Unif ϖ
  dvd : M ∣ Ideal.absNorm v.asIdeal - 1
  unit : Valued.v (u : Fv v) = 1
  gen : ∀ y : Fv v, Valued.v y = 1 → ∃ (a : ℕ) (y' : Fv v), Valued.v y' = 1 ∧ Valued.v (y - u ^ a * y' ^ M) < 1
def permutationElement₂ {m : ℕ} (v : HeightOneSpectrum (𝓞 F)) (σ : Equiv.Perm (Fin m)) : Gv v m :=
  ⟨σ⁻¹.permMatrix (Fv v), σ.permMatrix (Fv v), by rw [← Matrix.permMatrix_mul]; simp, by rw [← Matrix.permMatrix_mul]; simp⟩
variable {q : ℕ} (w : Fin q → HeightOneSpectrum (𝓞 F)) (m : ℕ)
abbrev GQ : Type := ∀ i, Gv (w i) m
abbrev MaximalCompactAtQ : Subgroup (GQ w m) := Subgroup.pi Set.univ fun i => Kx (w i) m
abbrev IwQ : Subgroup (GQ w m) := Subgroup.pi Set.univ fun i => IwahoriSubgroup₃ (w i) m
abbrev IwahoriPowerSubgroupPi (M : ℕ) : Subgroup (GQ w m) := Subgroup.pi Set.univ fun i => IwahoriPowerSubgroup (w i) m M
variable {w m}
def diamondElementPi (u : ∀ i, (Fv (w i))ˣ) (x : Fin q × Fin m) : GQ w m := Pi.mulSingle x.1 (diagonalUnitAt (u x.1) x.2)
def piQ (ϖ : ∀ i, (Fv (w i))ˣ) (i : Fin q) (S : Finset (Fin m)) : GQ w m := Pi.mulSingle i (diagonalPowerOnSet (ϖ i) S)
def permElementPi (σ : Fin q → Equiv.Perm (Fin m)) : GQ w m := fun i => permutationElement₂ (w i) (σ i)
end loc
abbrev WQ (q m : ℕ) : Type := Fin q → Equiv.Perm (Fin m)
@[reducible] def weylProductAction (q m : ℕ) : MulAction (WQ q m) (Fin q × Fin m) where
  smul σ x := (x.1, σ x.1 x.2)
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

namespace C
def LevelCochainReduction : Prop := ∀ (A R 𝕋 ι W Γ : Type) [CommRing A] [IsLocalRing A] [Finite A] [CommRing R] [CommRing 𝕋] [Fintype ι]
  [Group W] [Fintype W] [MulAction W ι] [MulSemiringAction W R] [Group Γ] (a : A →+* 𝕋) (α : 𝕋 →+* R) (l n : ℕ)
  (δ : ι → Rˣ) (L : IwahoriLevelModule A R 𝕋 ι W Γ a α (l ^ n) δ), l.Prime → (l : A) ∈ maximalIdeal A →
  ∃ L' : IwahoriLevelComplex A R 𝕋 ι W a α (l ^ n) δ, L'.C₁ = inhomogeneousCochainComplex L.ρ₁ ∧ L'.C₀ = inhomogeneousCochainComplex L.ρ₀
def CoRed : Prop := ∀ (T T' Γ N N' : Type) [CommRing T] [CommRing T'] [Group Γ] [AddCommGroup N] [Module T N]
  [AddCommGroup N'] [Module T' N'] (ρ : Representation T Γ N) (ρ' : Representation T' Γ N') (𝔟 : Ideal T) (u : N →+ N'),
  𝔟.FG → Function.Surjective u → (∀ x, u x = 0 ↔ x ∈ (𝔟 • ⊤ : Submodule T N)) → (∀ γ x, u (ρ γ x) = ρ' γ (u x)) →
  ∀ j, Nonempty ((inhomogeneousCochainComplex ρ).H 𝔟 j ≃ groupCohomology (Rep.of ρ') j) ∧ ∀ (f : T) (f' : T'), (∀ x, u (f • x) = f' • u x) →
    (f ∈ (inhomogeneousCochainComplex ρ).QuotientCohomologyAnnihilator 𝔟 j ↔ ∀ y : groupCohomology (Rep.of ρ') j, f' • y = 0)
def CoSum : Prop := ∀ (T T' Γ N N' : Type) [CommRing T] [CommRing T'] [Group Γ] [AddCommGroup N] [Module T N]
  [AddCommGroup N'] [Module T' N'] (ρ : Representation T Γ N) (ρ' : Representation T' Γ N') (r : ℕ) (u : N ≃+ (Fin r → N'))
  (f : T) (f' : T'), (∀ γ x i, u (ρ γ x) i = ρ' γ (u x i)) → (∀ x i, u (f • x) i = f' • u x i) →
  ∀ j, (∀ y : groupCohomology (Rep.of ρ') j, f' • y = 0) → f ∈ (inhomogeneousCochainComplex ρ).QuotientCohomologyAnnihilator ⊥ j
def ProPIwahoriHeckeModNormsOnePlace : Prop := ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (m M : ℕ) (ϖ u : (Fv v)ˣ)
  (T N : Type) [CommRing T] [AddCommGroup N] [Module T N] (ρ : Representation T (Gv v m) N), TaylorWilesLocalData₂ M ϖ u → 0 < m →
  ∀ g g' : Gv v m, Mon g → Mon g' → ∀ x ∈ fixedVectors₂ ρ (IwahoriPowerSubgroup v m M),
    hkG ρ (IwahoriPowerSubgroup v m M) (IwahoriPowerSubgroup v m M) g (hkG ρ (IwahoriPowerSubgroup v m M) (IwahoriPowerSubgroup v m M) g' x) - hkG ρ (IwahoriPowerSubgroup v m M) (IwahoriPowerSubgroup v m M) (g * g') x ∈
      ratioNormSpan ρ (IwahoriPowerSubgroup v m M) M (diagonalUnitAt u)
def ForallRepsAtQ (P : ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (w : Fin q → HeightOneSpectrum (𝓞 F)) (m M : ℕ)
    (_ϖ _u : ∀ i, (Fv (w i))ˣ) (T N : Type) [CommRing T] [AddCommGroup N] [Module T N],
    Representation T (GQ w m) N → Prop) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (w : Fin q → HeightOneSpectrum (𝓞 F)) (m M : ℕ)
    (ϖ u : ∀ i, (Fv (w i))ˣ) (T N : Type) [CommRing T] [AddCommGroup N] [Module T N] (ρ : Representation T (GQ w m) N),
    (∀ i, TaylorWilesLocalData₂ M (ϖ i) (u i)) → 0 < m → P F q w m M ϖ u T N ρ
def ProPIwahoriHeckeModNormsManyPlaces : Prop := ForallRepsAtQ fun _ _ _ _ w m M _ u _ _ _ _ _ ρ => ∀ g g' : GQ w m, (∀ i, Mon (g i)) → (∀ i, Mon (g' i)) →
  ∀ x ∈ fixedVectors₂ ρ (IwahoriPowerSubgroupPi w m M), hkG ρ (IwahoriPowerSubgroupPi w m M) (IwahoriPowerSubgroupPi w m M) g (hkG ρ (IwahoriPowerSubgroupPi w m M) (IwahoriPowerSubgroupPi w m M) g' x) -
    hkG ρ (IwahoriPowerSubgroupPi w m M) (IwahoriPowerSubgroupPi w m M) (g * g') x ∈ ratioNormSpan ρ (IwahoriPowerSubgroupPi w m M) M (diamondElementPi u)
def HExact : Prop := ForallRepsAtQ fun _ _ _ q w m M ϖ u _ _ _ _ _ ρ =>
  (∀ J ∈ ({MaximalCompactAtQ w m, IwQ w m, IwahoriPowerSubgroupPi w m M} : Set _), ∀ J' ∈ ({MaximalCompactAtQ w m, IwQ w m, IwahoriPowerSubgroupPi w m M} : Set _), ∀ g,
    Finite (J ⧸ TameTaylorWilesSystems.cap J J' g) ∧ ∀ x ∈ fixedVectors₂ ρ J', hkG ρ J J' g x ∈ fixedVectors₂ ρ J) ∧
  (∀ z : Fin q × Fin m, diamondElementPi u z ^ M ∈ IwahoriPowerSubgroupPi w m M ∧ diamondElementPi u z ∈ IwQ w m) ∧
  ∀ x ∈ fixedVectors₂ ρ (IwahoriPowerSubgroupPi w m M), hkG ρ (IwahoriPowerSubgroupPi w m M) (IwahoriPowerSubgroupPi w m M) 1 x = x ∧
    (∀ z, hkG ρ (IwahoriPowerSubgroupPi w m M) (IwahoriPowerSubgroupPi w m M) (diamondElementPi u z) x = ρ (diamondElementPi u z) x) ∧
    (∀ g z, ρ (diamondElementPi u z) (hkG ρ (IwahoriPowerSubgroupPi w m M) (IwahoriPowerSubgroupPi w m M) g x) = hkG ρ (IwahoriPowerSubgroupPi w m M) (IwahoriPowerSubgroupPi w m M) (diamondElementPi u z * g) x ∧
      hkG ρ (IwahoriPowerSubgroupPi w m M) (IwahoriPowerSubgroupPi w m M) g (ρ (diamondElementPi u z) x) = hkG ρ (IwahoriPowerSubgroupPi w m M) (IwahoriPowerSubgroupPi w m M) (g * diamondElementPi u z) x) ∧
    ∀ a b : Fin q → Fin m → ℤ, (∀ i, Antitone (a i)) → (∀ i, Antitone (b i)) →
      hkG ρ (IwahoriPowerSubgroupPi w m M) (IwahoriPowerSubgroupPi w m M) (fun i => uniformiserDiagonal₂ (ϖ i) (a i))
        (hkG ρ (IwahoriPowerSubgroupPi w m M) (IwahoriPowerSubgroupPi w m M) (fun i => uniformiserDiagonal₂ (ϖ i) (b i)) x) =
      hkG ρ (IwahoriPowerSubgroupPi w m M) (IwahoriPowerSubgroupPi w m M) (fun i => uniformiserDiagonal₂ (ϖ i) (a i + b i)) x
def HLevel : Prop := ForallRepsAtQ fun _ _ _ q w m M ϖ _ T _ _ _ _ ρ =>
  (∀ x ∈ fixedVectors₂ ρ (IwahoriPowerSubgroupPi w m M), (∀ g : GQ w m, (∀ i, Mon (g i)) →
      hkG ρ (IwQ w m) (IwahoriPowerSubgroupPi w m M) 1 (hkG ρ (IwahoriPowerSubgroupPi w m M) (IwahoriPowerSubgroupPi w m M) g x) =
        hkG ρ (IwQ w m) (IwQ w m) g (hkG ρ (IwQ w m) (IwahoriPowerSubgroupPi w m M) 1 x)) ∧
    hkG ρ (MaximalCompactAtQ w m) (IwahoriPowerSubgroupPi w m M) 1 x = ∑ σ : WQ q m, hkG ρ (IwQ w m) (IwQ w m) (permElementPi σ) (hkG ρ (IwQ w m) (IwahoriPowerSubgroupPi w m M) 1 x)) ∧
  ((∀ i, (Ideal.absNorm (w i).asIdeal : T) = 1) → ∀ y ∈ fixedVectors₂ ρ (MaximalCompactAtQ w m), ∀ i, ∀ k ≤ m,
    hkG ρ (MaximalCompactAtQ w m) (MaximalCompactAtQ w m) (piQ ϖ i (firstS m k)) y =
      ∑ S ∈ Finset.univ.powersetCard k, hkG ρ (IwQ w m) (IwQ w m) (piQ ϖ i S) y)
def HCoind : Prop := ForallRepsAtQ fun _ _ _ q w m M _ u T N _ _ _ ρ => ∀ (A : Type) [CommRing A] [Finite A] (a : A →+* T),
  Coind ρ a (MaximalCompactAtQ w m) →
  (∃ (κ : Type) (e : fixedVectors₂ ρ (IwahoriPowerSubgroupPi w m M) ≃+ (κ → AddMonoidAlgebra A (Fin q × Fin m → ZMod M))),
    (∀ c x, e (a c • x) = c • e x) ∧ ∀ z (x x' : fixedVectors₂ ρ (IwahoriPowerSubgroupPi w m M)), (x' : N) = ρ (diamondElementPi u z) x →
      e x' = (AddMonoidAlgebra.single (Pi.single z 1) 1 : AddMonoidAlgebra A (Fin q × Fin m → ZMod M)) • e x) ∧
  IsProductOfCopies a (fixedVectors₂ ρ (MaximalCompactAtQ w m)) ∧
  (∀ y ∈ fixedVectors₂ ρ (IwQ w m), ∃ x ∈ fixedVectors₂ ρ (IwahoriPowerSubgroupPi w m M), hkG ρ (IwQ w m) (IwahoriPowerSubgroupPi w m M) 1 x = y) ∧
  (∀ y ∈ fixedVectors₂ ρ (MaximalCompactAtQ w m), ∃ x ∈ fixedVectors₂ ρ (IwahoriPowerSubgroupPi w m M), hkG ρ (MaximalCompactAtQ w m) (IwahoriPowerSubgroupPi w m M) 1 x = y) ∧
  (∀ (𝔠 : Ideal A), ∀ x ∈ fixedVectors₂ ρ (IwahoriPowerSubgroupPi w m M), hkG ρ (IwQ w m) (IwahoriPowerSubgroupPi w m M) 1 x ∈ 𝔠.map a • fixedVectors₂ ρ (IwQ w m) ↔
    x ∈ 𝔠.map a • fixedVectors₂ ρ (IwahoriPowerSubgroupPi w m M) ⊔ ⨆ z, (fixedVectors₂ ρ (IwahoriPowerSubgroupPi w m M)).map (ρ (diamondElementPi u z) - 1)) ∧
  (∀ (𝔠 : Ideal A), ∀ y ∈ fixedVectors₂ ρ (MaximalCompactAtQ w m), y ∈ 𝔠.map a • fixedVectors₂ ρ (IwQ w m) → y ∈ 𝔠.map a • fixedVectors₂ ρ (MaximalCompactAtQ w m)) ∧
  ∀ (𝔠 𝔠' : Ideal A), (∀ c, 2 * c ∈ 𝔠 → c ∈ 𝔠') → ∀ x ∈ fixedVectors₂ ρ (IwQ w m),
    (∀ σ : WQ q m, hkG ρ (IwQ w m) (IwQ w m) (permElementPi σ) x - x ∈ 𝔠.map a • fixedVectors₂ ρ (IwQ w m)) →
    ∃ y ∈ fixedVectors₂ ρ (MaximalCompactAtQ w m), x - y ∈ 𝔠'.map a • fixedVectors₂ ρ (IwQ w m)
end C
end NormFunctor
end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing PolarisedDeformation Filter
open DerivedPatching (SquareMatrix₉ RaisesDegreeBy Dif IsMatrixChainMap IsMatrixNullHomotopic KillsCohomology₃ Act Ann Cx cc)

namespace NormFunctor.NullHomotopicActionBasics
section
variable {A A' : Type} [CommRing A] [CommRing A'] {n : ℕ} {dg : Fin n → ℕ} {d X Y : SquareMatrix₉ n A}

theorem nullHomotopic_map (s : A →+* A') (h : IsMatrixNullHomotopic dg d X) : IsMatrixNullHomotopic dg (d.map s) (X.map s) := by
  obtain ⟨k, hg, rfl⟩ := h
  refine ⟨k.map s, fun i j hij => ?_, ?_⟩
  · simp [hg i j hij]
  · rw [Matrix.map_add _ (map_add s), Matrix.map_mul, Matrix.map_mul]

theorem nullHomotopic_add (h₁ : IsMatrixNullHomotopic dg d X) (h₂ : IsMatrixNullHomotopic dg d Y) : IsMatrixNullHomotopic dg d (X + Y) := by
  obtain ⟨k₁, g₁, rfl⟩ := h₁
  obtain ⟨k₂, g₂, rfl⟩ := h₂
  refine ⟨k₁ + k₂, fun i j hij => ?_, ?_⟩
  · simp [g₁ i j hij, g₂ i j hij]
  · simp only [mul_add, add_mul]; abel

theorem nullHomotopic_mul_chainMap (hZ : IsMatrixChainMap dg d Y) (h : IsMatrixNullHomotopic dg d X) : IsMatrixNullHomotopic dg d (X * Y) := by
  obtain ⟨k, hg, rfl⟩ := h
  refine ⟨k * Y, fun i j hij => ?_, ?_⟩
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun m _ => ?_
    by_cases hm : (dg m : ℤ) = dg j
    · rw [hg i m (by omega), zero_mul]
    · rw [hZ.1 m j (by omega), mul_zero]
  · rw [add_mul, mul_assoc, mul_assoc, mul_assoc, hZ.2]

theorem zero_on_cohomology_of_nullHomotopic_sub (h : IsMatrixNullHomotopic dg d (Y - X)) {j : ℕ} (hX : KillsCohomology₃ dg d X j) : KillsCohomology₃ dg d Y j := by
  intro v hv hd
  obtain ⟨u, hu⟩ := hX v hv hd
  obtain ⟨k, -, hk⟩ := h
  have hY : Y = X + (d * k + k * d) := by rw [← hk]; abel
  refine ⟨u + k *ᵥ v, ?_⟩
  rw [hY, Matrix.add_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hd,
    Matrix.mulVec_zero, add_zero, hu, Matrix.mulVec_add]

theorem kil_map_of_nul_sub (s : A →+* A') (h : IsMatrixNullHomotopic dg d (Y - X)) {j : ℕ} (hX : KillsCohomology₃ dg (d.map s) (X.map s) j) :
    KillsCohomology₃ dg (d.map s) (Y.map s) j := by
  refine zero_on_cohomology_of_nullHomotopic_sub ?_ hX
  have := nullHomotopic_map s h
  have e : (Y - X).map s = Y.map s - X.map s := by ext i k; simp
  rwa [e] at this

variable {B P Q : Type} [CommRing B] [CommRing P] [CommRing Q]

theorem act_comp {σ₀ : B →+* Q} {σ : B →+* P} {α : P →+* Q} {τ : Q → SquareMatrix₉ n A} {t : B →+* A}
    (act : Act σ₀ t dg d τ) (hα : α.comp σ = σ₀) : Act σ t dg d (fun f => τ (α f)) where
  dif := act.dif
  chn f := act.chn _
  add f g := by simpa only [map_add] using act.add (α f) (α g)
  mul f g := by simpa only [map_mul] using act.mul (α f) (α g)
  sc b := by
    have e : α (σ b) = σ₀ b := by rw [← hα]; rfl
    simpa only [e] using act.sc b

theorem nullHomotopic_scalar_mul_sub_smul {σ : A →+* P} {τ : P → SquareMatrix₉ n A} (act : Act σ (RingHom.id A) dg d τ) (a : A) (f : P) :
    IsMatrixNullHomotopic dg d (τ (σ a * f) - a • τ f) := by
  have h₂ := nullHomotopic_mul_chainMap (act.chn f) (act.sc a)
  have e : τ (σ a * f) - a • τ f =
      (τ (σ a * f) - τ (σ a) * τ f) + (τ (σ a) - Matrix.scalar _ (RingHom.id A a)) * τ f := by
    have : (Matrix.scalar (Fin n) (RingHom.id A a)) * τ f = a • τ f := by
      ext i k; simp [Matrix.scalar_apply, Matrix.diagonal_mul]
    rw [sub_mul, this]; abel
  rw [e]
  exact nullHomotopic_add (act.mul _ _) h₂
end
end NormFunctor.NullHomotopicActionBasics

open NormFunctor NormFunctor.NullHomotopicActionBasics in
theorem NormFunctor.C.automorphy_of_patching_nakayama (hP : NormFunctor.C.Pat) (hN : NormFunctor.C.OperatorsModHomotopyFiniteArtinRees) (hO : NormFunctor.C.IntegralTorsionOccurrence) (hD : NormFunctor.C.Depth) (hK : NormFunctor.C.NakayamaForOperators) :
    NormFunctor.C.AbstractAutomorphicPatching := by
  intro l _ E h D _ U H _ s 𝒯 fd
  obtain ⟨N, dg, d, τ, act, -, hT, hKil, hI⟩ := hP l E h D U H s 𝒯 fd
  have : IsNoetherianRing (PS E h) := (LocalLiftingRing.A.mvPowerSeriesCompleteLocal fd (Fin h)).noeth
  obtain ⟨𝔄, hA, hF, hAR⟩ := hN (PS E h) (∀ n, H n) (RingHom.pi s) N dg d τ act
  have mem : ∀ f, f ∈ 𝔄 ↔ IsMatrixNullHomotopic dg d (τ f) := fun f => Set.ext_iff.1 hA f
  obtain ⟨e, hO⟩ := hO l E h N dg d fd act.dif
  refine ⟨𝔄, hF, ?_, ?_, ?_⟩
  · intro k
    obtain ⟨k', hk'⟩ := hAR (maximalIdeal _) k
    obtain ⟨c, 𝔨, h1, h2⟩ := hI k'
    exact ⟨c, 𝔨, h1, fun f hf => hk' f (h2 f hf)⟩
  · intro f hf
    exact ⟨D + 1, (mem _).2 (hT f hf)⟩
  · intro P _ σ α hα
    have act' : Act σ (RingHom.id _) dg d (fun f => τ (α f)) := act_comp act hα
    have hnul : ∀ f, f ∈ nullHomotopicSet dg d (fun f => τ (α f)) ↔ f ∈ 𝔄.comap α := fun f =>
      (mem (α f)).symm
    have : CharZero (Ql l) := algebraRat.charZero _
    have key : ∀ (y : P →+* Ql l) (j : ℕ),
        Ann (cc E h) dg d (fun f => τ (α f)) j ⊆ RingHom.ker y ↔ 𝒯.OccursInFibre α y j := by
      intro y j
      constructor
      · intro hy f hf
        refine hy ((hO (τ (α f)) j (act.chn _)).1 fun r => ?_)
        exact (hKil (α f) j r).2 (hf r)
      · intro ho f hf
        have h2 := (hO (τ (α f)) j (act.chn _)).2 hf
        have h3 : y (σ ((l : PS E h) ^ e) * f) = 0 := by
          refine ho _ fun r => (hKil _ j r).1 ?_
          exact kil_map_of_nul_sub _ (nullHomotopic_scalar_mul_sub_smul act' _ f) (h2 r)
        have hl : y (σ ((l : PS E h) ^ e)) ≠ 0 := by
          simp only [map_pow, map_natCast]
          exact pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)
        exact (mul_eq_zero.1 (by rwa [map_mul] at h3)).resolve_left hl
    refine ⟨fun y hy hk => ?_, fun y a d₀ hy hex hr => ?_⟩
    · obtain ⟨j, hj⟩ := hK l E h N P σ dg d (fun f => τ (α f)) y fd act' hy
        (fun f hf => hk ((hnul f).1 hf))
      exact ⟨j, (key y j).1 hj⟩
    · obtain ⟨j, hj⟩ := hex
      obtain ⟨x, h1, h2, h3, h4⟩ := hD l E h N a d₀ P σ dg d (fun f => τ (α f)) y fd act' hy
        ⟨j, (key y j).2 hj⟩ (fun j hj => hr j ((key y j).1 hj))
      exact ⟨x, h1, h2, fun f hf => h3 ((hnul f).2 hf), h4⟩
end
section

open scoped Matrix
open DerivedPatching DerivedPatching.GradedMatrixComplexes DerivedPatching.At IsLocalRing Filter
open Ideal.Quotient (mk factor)

namespace NormFunctor.UltralimitOfActions
section
variable {A : Type} [CommRing A] [IsLocalRing A] {n : ℕ} {dg : Fin n → ℕ} {U : Ultrafilter ℕ}
  {I : ℕ → Ideal A} {d X X' : SquareMatrix₉ n A} {D Y Y' : ∀ N, SquareMatrix₉ n (A ⧸ I N)}
def IsMatrixUltralimit (U : Ultrafilter ℕ) (X : SquareMatrix₉ n A) (Y : ∀ N, SquareMatrix₉ n (A ⧸ I N)) : Prop := ∀ r, ∀ᶠ N in (U : Filter ℕ),
  ∀ (J : Ideal A) (h : I N ≤ J), maximalIdeal A ^ r ≤ J → (mk J).mapMatrix X = (factor h).mapMatrix (Y N)
theorem ex_lim (ul : ∀ a : ℕ → A, ∃ L, ∀ r, ∀ᶠ N in (U : Filter ℕ), L - a N ∈ maximalIdeal A ^ r)
    (m : ∀ N, SquareMatrix₉ n (A ⧸ I N)) : ∃ L, IsMatrixUltralimit U L m := by
  choose a ha using fun N i j => Ideal.Quotient.mk_surjective (m N i j)
  choose L hL using fun i j => ul fun N => a N i j
  refine ⟨Matrix.of L, fun n => (eventually_all.2 fun i => eventually_all.2 fun j =>
    hL i j n).mono fun N hN J h1 h2 => Matrix.ext fun i j => ?_⟩
  exact (Ideal.Quotient.eq.2 (h2 (hN i j))).trans (congrArg (factor h1) (ha N i j))
theorem IsMatrixUltralimit.add (h : IsMatrixUltralimit U X Y) (h' : IsMatrixUltralimit U X' Y') : IsMatrixUltralimit U (X + X') fun N => Y N + Y' N := fun r =>
  ((h r).and (h' r)).mono fun N e J a b => by rw [map_add, map_add, e.1 J a b, e.2 J a b]
theorem IsMatrixUltralimit.sub (h : IsMatrixUltralimit U X Y) (h' : IsMatrixUltralimit U X' Y') : IsMatrixUltralimit U (X - X') fun N => Y N - Y' N := fun r =>
  ((h r).and (h' r)).mono fun N e J a b => by rw [map_sub, map_sub, e.1 J a b, e.2 J a b]
theorem IsMatrixUltralimit.mul (h : IsMatrixUltralimit U X Y) (h' : IsMatrixUltralimit U X' Y') : IsMatrixUltralimit U (X * X') fun N => Y N * Y' N := fun r =>
  ((h r).and (h' r)).mono fun N e J a b => by rw [map_mul, map_mul, e.1 J a b, e.2 J a b]
theorem IsMatrixUltralimit.const (X : SquareMatrix₉ n A) : IsMatrixUltralimit U X fun N => X.map (mk (I N)) := fun _ =>
  .of_forall fun _ _ _ _ => rfl
theorem IsMatrixUltralimit.ev (h : IsMatrixUltralimit U X Y) (hI : ∀ r, ∀ᶠ N in (U : Filter ℕ), I N ≤ maximalIdeal A ^ r)
    {J : Ideal A} {r : ℕ} (hJ : maximalIdeal A ^ r ≤ J) :
    ∀ᶠ N in (U : Filter ℕ), ∃ a : I N ≤ J, X.map (mk J) = (Y N).map (factor a) :=
  ((h r).and (hI r)).mono fun _ e => ⟨e.2.trans hJ, e.1 J (e.2.trans hJ) hJ⟩
variable (sep : ∀ x : A, (∀ r, x ∈ maximalIdeal A ^ r) → x = 0)
  (hI : ∀ r, ∀ᶠ N in (U : Filter ℕ), I N ≤ maximalIdeal A ^ r)
include sep hI
theorem IsMatrixUltralimit.zero (h : IsMatrixUltralimit U X Y) {i j} (e : ∀ᶠ N in (U : Filter ℕ), Y N i j = 0) : X i j = 0 :=
  sep _ fun r => by
    obtain ⟨N, ⟨a, h1⟩, h2⟩ := ((h.ev hI (le_refl (maximalIdeal A ^ r))).and e).exists
    have := congrFun (congrFun h1 i) j
    simp only [Matrix.map_apply, h2, map_zero] at this
    exact Ideal.Quotient.eq_zero_iff_mem.1 this
theorem nullHomotopic_of_ultralimit (ul : ∀ a : ℕ → A, ∃ L, ∀ r, ∀ᶠ N in (U : Filter ℕ), L - a N ∈ maximalIdeal A ^ r)
    (hd : IsMatrixUltralimit U d D) (hX : IsMatrixUltralimit U X Y) (h : ∀ᶠ N in (U : Filter ℕ), IsMatrixNullHomotopic dg (D N) (Y N)) : IsMatrixNullHomotopic dg d X := by
  have ex : ∀ N, ∃ G : SquareMatrix₉ n (A ⧸ I N), IsMatrixNullHomotopic dg (D N) (Y N) → RaisesDegreeBy dg (-1) G ∧ Y N = D N * G + G * D N :=
    fun N => by
      by_cases e : IsMatrixNullHomotopic dg (D N) (Y N)
      · obtain ⟨G, h1⟩ := e; exact ⟨G, fun _ => h1⟩
      · exact ⟨0, fun e' => absurd e' e⟩
  choose G hG using ex
  obtain ⟨L, hL⟩ := ex_lim ul G
  refine ⟨L, fun i j e => hL.zero sep hI (h.mono fun N hN => (hG N hN).1 i j e), ?_⟩
  refine sub_eq_zero.1 (Matrix.ext fun i j => ?_)
  exact (hX.sub ((hd.mul hL).add (hL.mul hd))).zero sep hI (h.mono fun N hN => by
    rw [← (hG N hN).2, sub_self]; rfl)
theorem lim_act {H : ℕ → Type} [∀ N, CommRing (H N)] {s : ∀ N, A →+* H N} {τ : (∀ N, H N) → SquareMatrix₉ n A}
    {T : ∀ N, H N → SquareMatrix₉ n (A ⧸ I N)}
    (ul : ∀ a : ℕ → A, ∃ L, ∀ r, ∀ᶠ N in (U : Filter ℕ), L - a N ∈ maximalIdeal A ^ r)
    (hd : IsMatrixUltralimit U d D) (hτ : ∀ f, IsMatrixUltralimit U (τ f) fun N => T N (f N))
    (h : ∀ᶠ N in (U : Filter ℕ), Act (s N) (mk (I N)) dg (D N) (T N)) :
    Act (RingHom.pi s) (RingHom.id A) dg d τ where
  dif := ⟨fun i j e => hd.zero sep hI (h.mono fun N hN => hN.dif.1 i j e), Matrix.ext fun i j =>
    (hd.mul hd).zero sep hI (h.mono fun N hN => by rw [hN.dif.2]; rfl)⟩
  chn f := ⟨fun i j e => (hτ f).zero sep hI (h.mono fun N hN => (hN.chn _).1 i j e),
    sub_eq_zero.1 (Matrix.ext fun i j => (((hτ f).mul hd).sub (hd.mul (hτ f))).zero sep hI
      (h.mono fun N hN => by rw [(hN.chn _).2, sub_self]; rfl))⟩
  add f g := nullHomotopic_of_ultralimit sep hI ul hd ((hτ _).sub ((hτ f).add (hτ g))) (h.mono fun N hN => hN.add _ _)
  mul f g := nullHomotopic_of_ultralimit sep hI ul hd ((hτ _).sub ((hτ f).mul (hτ g))) (h.mono fun N hN => hN.mul _ _)
  sc b := nullHomotopic_of_ultralimit sep hI ul hd ((hτ _).sub (.const _)) (h.mono fun N hN => by
    convert hN.sc b using 2
    all_goals (ext i j; by_cases e : i = j <;> simp [e]))
end

section
variable {A P : Type} [CommRing A] [CommRing P] {B : Type} [CommRing B] {n : ℕ} {dg : Fin n → ℕ}
  {σ : B →+* P} {s : B →+* A} {d : SquareMatrix₉ n A} {τ : P → SquareMatrix₉ n A}
theorem finite_quotient_nullHomotopic_ideal [Finite A] (h : Act σ s dg d τ) :
    Finite (P ⧸ NullHomotopicIdeal₂ h) ∧ Nat.card (P ⧸ NullHomotopicIdeal₂ h) ≤ Nat.card (SquareMatrix₉ n A) := by
  have inj : Function.Injective fun x : P ⧸ NullHomotopicIdeal₂ h => τ (Quotient.out x) := fun x y e => by
    have e' : τ (Quotient.out x) = τ (Quotient.out y) := e
    have hm : Quotient.out x - Quotient.out y ∈ NullHomotopicIdeal₂ h := by
      refine isMatrixNullHomotopic_of_sub (X := τ (Quotient.out x) - τ (Quotient.out y)) (by rw [e', sub_self]; exact isMatrixNullHomotopic_zero)
        (act_sub h _ _)
    have := Ideal.Quotient.eq.2 hm
    simpa [Ideal.Quotient.mk_out] using this
  exact ⟨.of_injective _ inj, Nat.card_le_card_of_injective _ inj⟩
end
end NormFunctor.UltralimitOfActions
end
section

open DerivedPatching

namespace NormFunctor.MinimalComplexGrading
section
variable {T A : Type} [CommRing T] [CommRing A] {C : Cx T} {s : A →+* T} {𝔞 : Ideal A}
theorem smul_bot (hF : TermsFreeOverQuotient C s 𝔞) (j : ℕ) : ((𝔞.map s) • ⊤ : Submodule T (C.X j)) = ⊥ := by
  obtain ⟨ι, u, hu⟩ := hF j
  have hk : ∀ a ∈ 𝔞, ∀ v : C.X j, s a • v = 0 := fun a ha v => u.injective (by
    rw [hu, map_zero]
    ext i
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (u v i)
    rw [Finsupp.smul_apply, ← hb]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (𝔞.mul_mem_right b ha))
  have hle : 𝔞.map s ≤ Module.annihilator T (C.X j) := Ideal.map_le_iff_le_comap.2 fun a ha =>
    Module.mem_annihilator.2 (hk a ha)
  refine eq_bot_iff.2 (Submodule.smul_le.2 fun x hx v _ => ?_)
  rw [Module.mem_annihilator.1 (hle hx) v]
  exact zero_mem _
theorem annihilator_cohomology_subset_map (hF : TermsFreeOverQuotient C s 𝔞) (j : ℕ) : C.QuotientCohomologyAnnihilator ⊥ j ⊆ C.QuotientCohomologyAnnihilator (𝔞.map s) j := fun f hf v hv => by
  have hv' : v ∈ C.Z ⊥ j := by
    have : C.d j v ∈ ((𝔞.map s) • ⊤ : Submodule T (C.X (j + 1))) := hv
    rw [smul_bot hF] at this
    show C.d j v ∈ ((⊥ : Ideal T) • ⊤ : Submodule T (C.X (j + 1)))
    rw [Submodule.bot_smul]; exact this
  have h1 := hf v hv'
  rw [Submodule.bot_smul] at h1
  rw [smul_bot hF]; exact h1
theorem card_pow {M : Type} [AddCommGroup M] [Module A M] (𝔪 : Ideal A) [𝔪.IsMaximal] [Finite (A ⧸ 𝔪)]
    [Finite M] (hk : ∀ a ∈ 𝔪, ∀ v : M, a • v = 0) : ∃ e, Nat.card M = Nat.card (A ⧸ 𝔪) ^ e := by
  let := Ideal.Quotient.field 𝔪
  let : Module (A ⧸ 𝔪) M := Module.IsTorsionBySet.module (I := 𝔪) fun v a => hk a a.2 v
  have : Module.Finite (A ⧸ 𝔪) M := Module.Finite.of_finite
  exact ⟨_, Module.natCard_eq_pow_finrank⟩
theorem h_card (𝔪 : Ideal A) [𝔪.IsMaximal] [Finite (A ⧸ 𝔪)] (j : ℕ) [Finite (C.H (𝔪.map s) j)] :
    ∃ e, Nat.card (C.H (𝔪.map s) j) = Nat.card (A ⧸ 𝔪) ^ e := by
  let : Module A (C.H (𝔪.map s) j) := Module.compHom _ s
  refine card_pow 𝔪 fun a ha x => ?_
  induction x using Submodule.Quotient.induction_on with
  | _ v =>
    show s a • (Submodule.Quotient.mk v : C.H (𝔪.map s) j) = 0
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    show ((s a • v : C.Z (𝔪.map s) j) : C.X j) ∈ C.B j ⊔ (𝔪.map s) • ⊤
    exact Submodule.mem_sup_right (Submodule.smul_mem_smul (Ideal.mem_map_of_mem s ha) trivial)
end

theorem exists_degree_function_card_fiber_eq (D : ℕ) (e : ℕ → ℕ) : ∃ (N : ℕ) (dg : Fin N → ℕ), (∀ i, dg i ≤ D) ∧
    ∀ j, (Finset.univ.filter fun i => dg i = j).card = if j ≤ D then e j else 0 := by
  let e' : Fin (D + 1) → ℕ := fun j => e j
  let q := finSigmaFinEquiv (n := e')
  refine ⟨_, fun i => ((q.symm i).1 : ℕ), fun i => Nat.lt_succ_iff.1 (q.symm i).1.2, fun j => ?_⟩
  rw [← Fintype.card_subtype]
  split_ifs with hj
  · have : {i // ((q.symm i).1 : ℕ) = j} ≃ Fin (e' ⟨j, Nat.lt_succ_iff.2 hj⟩) :=
      (q.symm.subtypeEquiv (p := _) (q := fun x => x.1 = (⟨j, Nat.lt_succ_iff.2 hj⟩ : Fin (D + 1)))
        fun i => by simp [Fin.ext_iff]).trans (Equiv.sigmaSubtype _)
    simpa [e'] using Fintype.card_congr this
  · exact Fintype.card_eq_zero_iff.2 ⟨fun x => hj (x.2 ▸ Nat.lt_succ_iff.1 (q.symm x.1).1.2)⟩
end NormFunctor.MinimalComplexGrading
end
section

open DerivedPatching

namespace NormFunctor.KilledComplexFreeness
variable {T : Type} [CommRing T] (C : Cx T) (I : Ideal T)

def Tor : Prop := ∀ r ∈ I, ∀ j (v : C.X j), r • v = 0

variable {C I}

theorem tor_set (h : Tor C I) (j : ℕ) : Module.IsTorsionBySet T (C.X j) (I : Set T) :=
  fun v r => h r.1 r.2 j v

noncomputable def qc (h : Tor C I) : Cx (T ⧸ I) where
  X := C.X
  addCommGroup₂ := C.addCommGroup₂
  mod j := (tor_set h j).module
  d j :=
    letI := (tor_set h j).module
    letI := (tor_set h (j + 1)).module
    { toFun := C.d j
      map_add' := (C.d j).map_add
      map_smul' := fun c v => by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
        have e1 := (tor_set h j).mk_smul r v
        have e2 := (tor_set h (j + 1)).mk_smul r (C.d j v)
        simp only [RingHom.id_apply] at *
        rw [e1, e2, map_smul] }
  sq := C.sq

def up (h : Tor C I) {j : ℕ} (v : C.X j) : (qc h).X j := v

def dn (h : Tor C I) {j : ℕ} (v : (qc h).X j) : C.X j := v

theorem mk_up (h : Tor C I) {j : ℕ} (r : T) (v : C.X j) :
    Ideal.Quotient.mk I r • up h v = up h (r • v) :=
  (tor_set h j).mk_smul r v

theorem up_d (h : Tor C I) {j : ℕ} (v : C.X j) : (qc h).d j (up h v) = up h (C.d j v) := rfl

theorem up_mem_map_smul_top_iff (h : Tor C I) (J : Ideal T) {j : ℕ} (v : C.X j) :
    up h v ∈ ((J.map (Ideal.Quotient.mk I)) • ⊤ : Submodule (T ⧸ I) ((qc h).X j)) ↔
      v ∈ (J • ⊤ : Submodule T (C.X j)) := by
  constructor
  · have key : ∀ w : (qc h).X j, w ∈ ((J.map (Ideal.Quotient.mk I)) • ⊤ : Submodule (T ⧸ I) ((qc h).X j)) →
        ∃ v : C.X j, up h v = w ∧ v ∈ (J • ⊤ : Submodule T (C.X j)) := by
      intro w hw
      refine Submodule.smul_induction_on hw (fun c hc n _ => ?_) (fun x y hx hy => ?_)
      · obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hc
        exact ⟨a • dn h n, (mk_up h a (dn h n)).symm, Submodule.smul_mem_smul ha Submodule.mem_top⟩
      · obtain ⟨x', rfl, hx'⟩ := hx
        obtain ⟨y', rfl, hy'⟩ := hy
        exact ⟨x' + y', rfl, Submodule.add_mem _ hx' hy'⟩
    intro hv
    obtain ⟨v', e, hv'⟩ := key _ hv
    have : v' = v := e
    exact this ▸ hv'
  · intro hv
    have key : ∀ v : C.X j, v ∈ (J • ⊤ : Submodule T (C.X j)) →
        up h v ∈ ((J.map (Ideal.Quotient.mk I)) • ⊤ : Submodule (T ⧸ I) ((qc h).X j)) := by
      intro v hv
      refine Submodule.smul_induction_on hv (fun a ha n _ => ?_) (fun x y hx hy => ?_)
      · rw [← mk_up h a n]
        exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ ha) Submodule.mem_top
      · exact Submodule.add_mem _ hx hy
    exact key v hv

theorem b_iff (h : Tor C I) {j : ℕ} (v : C.X j) : up h v ∈ (qc h).B j ↔ v ∈ C.B j := by
  cases j <;> exact Iff.rfl

theorem sup_iff (h : Tor C I) (J : Ideal T) {j : ℕ} (v : C.X j) :
    up h v ∈ (qc h).B j ⊔ ((J.map (Ideal.Quotient.mk I)) • ⊤ : Submodule (T ⧸ I) ((qc h).X j)) ↔
      v ∈ C.B j ⊔ (J • ⊤ : Submodule T (C.X j)) := by
  rw [Submodule.mem_sup, Submodule.mem_sup]
  constructor
  · rintro ⟨y, hy, z, hz, e⟩
    exact ⟨y, (b_iff h y).1 hy, z, (up_mem_map_smul_top_iff h J z).1 hz, e⟩
  · rintro ⟨y, hy, z, hz, e⟩
    exact ⟨up h y, (b_iff h y).2 hy, up h z, (up_mem_map_smul_top_iff h J z).2 hz, e⟩

theorem z_iff (h : Tor C I) (J : Ideal T) {j : ℕ} (v : C.X j) :
    up h v ∈ (qc h).Z (J.map (Ideal.Quotient.mk I)) j ↔ v ∈ C.Z J j :=
  up_mem_map_smul_top_iff h J (C.d j v)

theorem h_equiv (h : Tor C I) (J : Ideal T) (j : ℕ) :
    Nonempty (C.H J j ≃ (qc h).H (J.map (Ideal.Quotient.mk I)) j) := by
  refine GaussianEliminationComplex.equiv_of Submodule.Quotient.mk
    (fun z : C.Z J j => Submodule.Quotient.mk ⟨up h z.1, (z_iff h J z.1).2 z.2⟩)
    (Submodule.Quotient.mk_surjective _) ?_ ?_
  · intro q
    obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact ⟨⟨v, (z_iff h J v).1 hv⟩, rfl⟩
  · intro z z'
    rw [Submodule.Quotient.eq, Submodule.Quotient.eq]
    exact (sup_iff h J (z.1 - z'.1)).symm

theorem mk_mem_annihilator_quotient_iff (h : Tor C I) (J : Ideal T) (j : ℕ) (f : T) :
    Ideal.Quotient.mk I f ∈ (qc h).QuotientCohomologyAnnihilator (J.map (Ideal.Quotient.mk I)) j ↔ f ∈ C.QuotientCohomologyAnnihilator J j := by
  constructor
  · intro hf v hv
    have := hf (up h v) ((z_iff h J v).2 hv)
    rw [mk_up] at this
    exact (sup_iff h J _).1 this
  · intro hf w hw
    obtain ⟨v, rfl⟩ : ∃ v : C.X j, up h v = w := ⟨dn h w, rfl⟩
    have := hf v ((z_iff h J v).1 hw)
    rw [mk_up]
    exact (sup_iff h J _).2 this

theorem eqv_self {T : Type} [CommRing T] (D : Cx T) {𝔟 : Ideal T} (h𝔟 : 𝔟 = ⊥) : D.Eqv D 𝔟 := by
  subst h𝔟
  refine ⟨fun _ => LinearEquiv.refl _ _, fun j v v' e => ?_⟩
  have h1 : v - v' ∈ ((⊥ : Ideal T) • ⊤ : Submodule T (D.X j)) := (Submodule.Quotient.eq _).1 e
  rw [Submodule.bot_smul, Submodule.mem_bot, sub_eq_zero] at h1
  rw [h1]
  rfl

variable {A : Type} [CommRing A] {s : A →+* T} {𝔞 : Ideal A}

theorem tor_of {C : Cx T} (hF : TermsFreeOverQuotient C s 𝔞) : Tor C (𝔞.map s) := by
  intro r hr j v
  obtain ⟨ι, u, hu⟩ := hF j
  have h0 : ∀ a ∈ 𝔞, ∀ w : C.X j, s a • w = 0 := fun a ha w => by
    apply u.injective
    rw [hu, map_zero]
    ext i
    rw [Finsupp.smul_apply, Finsupp.zero_apply, Algebra.smul_def]
    have : algebraMap A (A ⧸ 𝔞) a = 0 := Ideal.Quotient.eq_zero_iff_mem.2 ha
    rw [this, zero_mul]
  refine Submodule.span_induction (p := fun r _ => r • v = 0) ?_ ?_ ?_ ?_ hr
  · rintro _ ⟨a, ha, rfl⟩
    exact h0 a ha v
  · exact zero_smul _ _
  · intro x y _ _ hx hy
    rw [add_smul, hx, hy, add_zero]
  · intro c x _ hx
    rw [smul_eq_mul, mul_smul, hx, smul_zero]

theorem fr_of {C : Cx T} (hF : TermsFreeOverQuotient C s 𝔞) (h : Tor C (𝔞.map s)) {s' : A ⧸ 𝔞 →+* T ⧸ 𝔞.map s}
    (hs : ∀ a, s' (Ideal.Quotient.mk 𝔞 a) = Ideal.Quotient.mk _ (s a)) : (qc h).Fr s' := by
  intro j
  obtain ⟨ι, u, hu⟩ := hF j
  refine ⟨ι, u, fun a v => ?_⟩
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
  have e : s' (Ideal.Quotient.mk 𝔞 b) • v = up h (s b • dn h v) := by
    rw [hs]
    exact mk_up h (s b) (dn h v)
  rw [e]
  refine (hu b v).trans ?_
  ext i
  rw [Finsupp.smul_apply, Finsupp.smul_apply, Algebra.smul_def, smul_eq_mul]
  rfl
end NormFunctor.KilledComplexFreeness
end
section

open scoped Matrix
open DerivedPatching DerivedPatching.GradedMatrixComplexes

namespace NormFunctor.NullHomotopyArtinRees
variable {A P : Type} [CommRing A] [CommRing P] {σ : A →+* P} {N : ℕ} {dg : Fin N → ℕ} {d : SquareMatrix₉ N A}
  {τ : P → SquareMatrix₉ N A}

def nullHomotopicSubmodule (dg : Fin N → ℕ) (d : SquareMatrix₉ N A) : Submodule A (SquareMatrix₉ N A) where
  carrier := {X | IsMatrixNullHomotopic dg d X}
  add_mem' := isMatrixNullHomotopic_add
  zero_mem' := isMatrixNullHomotopic_zero
  smul_mem' := fun c X hX => by
    obtain ⟨a, ha, e⟩ := hX
    refine ⟨c • a, fun i j hij => by simp [ha i j hij], ?_⟩
    rw [e, smul_add, mul_smul_comm, smul_mul_assoc]

def nullHomotopicActionIdeal (h : Act σ (RingHom.id A) dg d τ) : Ideal P where
  carrier := nullHomotopicSet dg d τ
  add_mem' := fun ha hb => isMatrixNullHomotopic_of_sub (isMatrixNullHomotopic_add ha hb) (h.add _ _)
  zero_mem' := act_zero h
  smul_mem' := fun c f hf => isMatrixNullHomotopic_of_sub (isMatrixNullHomotopic_mul_left (h.chn c) hf) (h.mul c f)

def clOp (_h : Act σ (RingHom.id A) dg d τ) (f : P) : SquareMatrix₉ N A ⧸ nullHomotopicSubmodule dg d := (nullHomotopicSubmodule dg d).mkQ (τ f)

theorem clOp_add (h : Act σ (RingHom.id A) dg d τ) (f g : P) : clOp h (f + g) = clOp h f + clOp h g := by
  rw [clOp, clOp, clOp, ← map_add]
  exact (Submodule.Quotient.eq _).2 (h.add f g)

theorem clOp_smul (h : Act σ (RingHom.id A) dg d τ) (a : A) (g : P) : clOp h (σ a * g) = a • clOp h g := by
  rw [clOp, clOp, ← map_smul]
  refine (Submodule.Quotient.eq _).2 (?_ : IsMatrixNullHomotopic dg d _)
  have e := isMatrixNullHomotopic_add (h.mul (σ a) g) (isMatrixNullHomotopic_mul_right (h.chn g) (h.sc a))
  have s : Matrix.scalar (Fin N) ((RingHom.id A) a) * τ g = a • τ g := by
    ext i j
    simp [Matrix.scalar_apply, Matrix.diagonal_mul]
  rwa [sub_mul, s, sub_add_sub_cancel] at e

theorem clOp_zero (h : Act σ (RingHom.id A) dg d τ) : clOp h 0 = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (act_zero h)

theorem clOp_eq_zero (h : Act σ (RingHom.id A) dg d τ) {f : P} : clOp h f = 0 ↔ f ∈ nullHomotopicActionIdeal h :=
  Submodule.Quotient.mk_eq_zero _

theorem clOp_sub (h : Act σ (RingHom.id A) dg d τ) (f g : P) : clOp h (f - g) = clOp h f - clOp h g :=
  eq_sub_of_add_eq (by rw [← clOp_add, sub_add_cancel])

theorem clOp_inj (h : Act σ (RingHom.id A) dg d τ) {f g : P} (e : clOp h f = clOp h g) : f - g ∈ nullHomotopicActionIdeal h :=
  (clOp_eq_zero h).1 (by rw [clOp_sub, e, sub_self])

theorem fin_quot [IsNoetherianRing A] (h : Act σ (RingHom.id A) dg d τ) :
    ((Ideal.Quotient.mk (nullHomotopicActionIdeal h)).comp σ).Finite := by
  let _ := ((Ideal.Quotient.mk (nullHomotopicActionIdeal h)).comp σ).toAlgebra
  have hs : ∀ (a : A) (x : P), a • Ideal.Quotient.mk (nullHomotopicActionIdeal h) x = Ideal.Quotient.mk (nullHomotopicActionIdeal h) (σ a * x) :=
    fun a x => by rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra]; simp
  have key : ∀ f : P, clOp h (Function.surjInv Ideal.Quotient.mk_surjective (Ideal.Quotient.mk (nullHomotopicActionIdeal h) f)) = clOp h f :=
    fun f => by
      have e := Function.surjInv_eq (Ideal.Quotient.mk_surjective (I := nullHomotopicActionIdeal h)) (Ideal.Quotient.mk (nullHomotopicActionIdeal h) f)
      have := (clOp_eq_zero h).2 (Ideal.Quotient.eq.1 e)
      rwa [clOp_sub, sub_eq_zero] at this
  let φ : (P ⧸ nullHomotopicActionIdeal h) →ₗ[A] (SquareMatrix₉ N A ⧸ nullHomotopicSubmodule dg d) :=
    { toFun := fun x => clOp h (Function.surjInv Ideal.Quotient.mk_surjective x)
      map_add' := fun x y => by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
        rw [← map_add, key, key, key, clOp_add]
      map_smul' := fun a x => by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        rw [hs, key, key, clOp_smul]; rfl }
  have inj : Function.Injective φ := fun x y e => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    have e' : clOp h x = clOp h y := by simpa only [φ, LinearMap.coe_mk, AddHom.coe_mk, key] using e
    exact Ideal.Quotient.eq.2 (clOp_inj h e')
  exact Module.Finite.of_injective φ inj

def imSub (h : Act σ (RingHom.id A) dg d τ) : Submodule A (SquareMatrix₉ N A ⧸ nullHomotopicSubmodule dg d) where
  carrier := Set.range (clOp h)
  add_mem' := by rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩; exact ⟨f + g, clOp_add h f g⟩
  zero_mem' := ⟨0, clOp_zero h⟩
  smul_mem' := by rintro a _ ⟨g, rfl⟩; exact ⟨σ a * g, clOp_smul h a g⟩

theorem smul_im (h : Act σ (RingHom.id A) dg d τ) (I : Ideal A) {y} (hy : y ∈ I • imSub h) :
    ∃ g ∈ I.map σ, clOp h g = y := by
  induction hy using Submodule.smul_induction_on' with
  | smul a ha b hb =>
    obtain ⟨g, rfl⟩ := hb
    exact ⟨σ a * g, Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ha), clOp_smul h a g⟩
  | add x _ y _ hx hy =>
    obtain ⟨f, f1, rfl⟩ := hx
    obtain ⟨g, g1, rfl⟩ := hy
    exact ⟨f + g, add_mem f1 g1, clOp_add h f g⟩

theorem mkQ_mem (I : Ideal A) {D : SquareMatrix₉ N A} (hD : ∀ i j, D i j ∈ I) :
    (nullHomotopicSubmodule dg d).mkQ D ∈ I • (⊤ : Submodule A (SquareMatrix₉ N A ⧸ nullHomotopicSubmodule dg d)) := by
  rw [Matrix.matrix_eq_sum_single D, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  have : Matrix.single i j (D i j) = D i j • (Matrix.single i j 1 : SquareMatrix₉ N A) := by simp
  rw [this, map_smul]
  exact Submodule.smul_mem_smul (hD i j) trivial

theorem clOp_mem (h : Act σ (RingHom.id A) dg d τ) (I : Ideal A) {f : P}
    (hf : IsMatrixNullHomotopic dg (d.map (Ideal.Quotient.mk I)) ((τ f).map (Ideal.Quotient.mk I))) :
    clOp h f ∈ I • (⊤ : Submodule A (SquareMatrix₉ N A ⧸ nullHomotopicSubmodule dg d)) := by
  obtain ⟨b, b1, b2⟩ := hf
  have : ∀ i j, ∃ c, Ideal.Quotient.mk I c = b i j ∧ ((dg i : ℤ) ≠ dg j + -1 → c = 0) := fun i j => by
    by_cases e : (dg i : ℤ) = dg j + -1
    · exact (Ideal.Quotient.mk_surjective (b i j)).imp fun c hc => ⟨hc, fun e' => (e' e).elim⟩
    · exact ⟨0, by simp [b1 i j e], fun _ => rfl⟩
  choose c c1 c2 using this
  let k : SquareMatrix₉ N A := Matrix.of c
  have hk : IsMatrixNullHomotopic dg d (d * k + k * d) := ⟨k, fun i j e => c2 i j e, rfl⟩
  have e : (τ f - (d * k + k * d)).map (Ideal.Quotient.mk I) = 0 := by
    have : k.map (Ideal.Quotient.mk I) = b := Matrix.ext c1
    simp only [← RingHom.mapMatrix_apply, map_sub, map_add, map_mul] at b2 ⊢
    rw [RingHom.mapMatrix_apply (Ideal.Quotient.mk I) k, this, b2, sub_self]
  have m := mkQ_mem (dg := dg) (d := d) I (D := τ f - (d * k + k * d)) fun i j =>
    Ideal.Quotient.eq_zero_iff_mem.1 (congrFun (congrFun e i) j)
  have z : (nullHomotopicSubmodule dg d).mkQ (d * k + k * d) = 0 := (Submodule.Quotient.mk_eq_zero _).2 hk
  rw [map_sub, z, sub_zero] at m
  exact m

theorem artinRees_nullHomotopic [IsNoetherianRing A] (h : Act σ (RingHom.id A) dg d τ) (𝔪 : Ideal A) (k : ℕ) :
    ∃ k', ∀ f, IsMatrixNullHomotopic dg (d.map (Ideal.Quotient.mk (𝔪 ^ k'))) ((τ f).map (Ideal.Quotient.mk (𝔪 ^ k'))) →
      f ∈ nullHomotopicActionIdeal h ⊔ (𝔪 ^ k).map σ := by
  obtain ⟨c, hc⟩ := Ideal.exists_pow_inf_eq_pow_smul 𝔪 (imSub h)
  refine ⟨k + c, fun f hf => ?_⟩
  have m : clOp h f ∈ 𝔪 ^ (k + c) • (⊤ : Submodule A _) ⊓ imSub h := ⟨clOp_mem h _ hf, ⟨f, rfl⟩⟩
  rw [hc _ (Nat.le_add_left c k), Nat.add_sub_cancel] at m
  obtain ⟨g, g1, g2⟩ := smul_im h (𝔪 ^ k) (y := clOp h f) (Submodule.smul_mono le_rfl inf_le_right m)
  have := clOp_inj h g2.symm
  rw [show f = f - g + g by ring]
  exact add_mem (Ideal.mem_sup_left this) (Ideal.mem_sup_right g1)
end NormFunctor.NullHomotopyArtinRees
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing PolarisedDeformation PolarisedDeformation.ca1 PolarisedDeformation.ca2 DerivedPatching DerivedPatching.GradedMatrixComplexes DerivedPatching.DerivedPatchingTowers
open Ideal.Quotient (mk)

namespace NormFunctor.IntegralVersusTorsionCohomology
section
variable {A A' : Type} [CommRing A] [CommRing A'] {n : ℕ} {dg : Fin n → ℕ} {d X : SquareMatrix₉ n A}

theorem tors_pow [IsDomain A] [IsNoetherianRing A] (L : A) (hL : ∀ c : A, c ≠ 0 → ∃ e, c ∣ L ^ e)
    (d : SquareMatrix₉ n A) : ∃ e : ℕ, ∀ (t : A) (w : Fin n → A), t ≠ 0 → (∃ u, t • w = d *ᵥ u) →
      ∃ u, L ^ e • w = d *ᵥ u := by
  let B := LinearMap.range d.mulVecLin
  let K : ℕ →o Submodule A ((Fin n → A) ⧸ B) :=
    ⟨fun e => LinearMap.ker (LinearMap.lsmul A ((Fin n → A) ⧸ B) (L ^ e)), fun e e' h m hm => by
      have hm' : L ^ e • m = 0 := hm
      change L ^ e' • m = 0
      rw [← Nat.sub_add_cancel h, pow_add, mul_smul, hm', smul_zero]⟩
  obtain ⟨e, he⟩ := monotone_stabilizes_iff_noetherian.2 inferInstance K
  refine ⟨e, fun t w ht ⟨u, hu⟩ => ?_⟩
  obtain ⟨e', b, hb⟩ := hL t ht
  have h0 : t • B.mkQ w = 0 := by
    rw [← map_smul, hu]
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨u, rfl⟩
  have h1 : B.mkQ w ∈ K (e + e') := by
    change L ^ (e + e') • B.mkQ w = 0
    rw [show L ^ (e + e') = L ^ e * b * t by rw [pow_add, hb]; ring, mul_smul, h0, smul_zero]
  rw [← he (e + e') (Nat.le_add_right e e')] at h1
  have h2 : L ^ e • B.mkQ w = 0 := h1
  rw [← map_smul] at h2
  exact ((Submodule.Quotient.mk_eq_zero _).1 h2).imp fun u hu => hu.symm

theorem kil_map_smul_universal_coefficients [IsDomain A] {φ : A →+* A'} (hφ : Function.Surjective φ) {a : A}
    (ha : RingHom.ker φ = Ideal.span {a}) (hd : Dif dg d) {L : A}
    (hT : ∀ (t : A) (w : Fin n → A), t ≠ 0 → (∃ u, t • w = d *ᵥ u) → ∃ u, L • w = d *ᵥ u) {j}
    (hX : KillsCohomology₃ dg d X j) : KillsCohomology₃ dg (d.map φ) ((L • X).map φ) j := by
  intro v h1 h2
  have : ∀ i, ∃ b, φ b = v i ∧ (dg i ≠ j → b = 0) := fun i => by
    by_cases e : dg i = j
    · exact (hφ (v i)).imp fun b hb => ⟨hb, fun e' => (e' e).elim⟩
    · exact ⟨0, by simp [h1 i e], fun _ => rfl⟩
  choose b hb using this
  obtain rfl : v = φ ∘ b := funext fun i => (hb i).1.symm
  obtain ⟨w, hw, w0⟩ := ker_vec ha ((DerivedPatchingTowers.map_mv φ d b).symm.trans h2)
  have wd : ∀ i, dg i ≠ j + 1 → w i = 0 := fun i hi =>
    w0 i (gr_vec hd.1 b i fun k hk => (hb k).2 (by omega))
  obtain ⟨u, hu⟩ : ∃ u, L • w = d *ᵥ u := by
    by_cases e : a = 0
    · exact ⟨0, by
        rw [show w = 0 from funext fun i => w0 i (by simp [hw, e]), smul_zero, Matrix.mulVec_zero]⟩
    · exact hT a w e ⟨b, hw.symm⟩
  let u' : Fin n → A := fun i => if dg i = j then u i else 0
  have hu' : L • w = d *ᵥ u' := funext fun i => by
    by_cases e : dg i = j + 1
    · rw [hu, ← sub_eq_zero, ← Pi.sub_apply, ← Matrix.mulVec_sub]
      exact gr_vec hd.1 _ i fun k hk => by simp [u', show dg k = j by omega]
    · rw [Pi.smul_apply, wd i e, smul_zero, gr_vec hd.1 u' i fun k hk => if_neg (by omega)]
  obtain ⟨p, hp⟩ := hX (L • b - a • u') (fun i hi => by simp [u', hi, (hb i).2 hi]) (by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hw, ← hu', smul_comm, sub_self])
  have a0 : φ a = 0 := RingHom.mem_ker.1 (ha ▸ Ideal.mem_span_singleton_self a)
  refine ⟨φ ∘ p, ?_⟩
  rw [DerivedPatchingTowers.map_mv, DerivedPatchingTowers.map_mv, ← hp, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.smul_mulVec]
  ext i
  simp [a0]
end

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {h : ℕ}

theorem exists_dvd_prime_pow₂ {c : OE E} (hc : c ≠ 0) : ∃ e : ℕ, c ∣ (l : OE E) ^ e := by
  have c0 : (c : Ql l) ≠ 0 := by simpa using hc
  obtain ⟨e, he⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 c0) (norm_natCast_coefficientRing_lt_one (E := E))
  exact ⟨e, dvd_of_norm c0 (by rw [Subring.coe_pow, norm_pow]; exact he.le)⟩

theorem cc_alg (o : OE E) : cc E h (algebraMap _ _ o) = o := by
  simp [cc, MvPowerSeries.algebraMap_apply]
theorem cc_span : Ideal.span (Set.range MvPowerSeries.X) ≤ RingHom.ker (cc E h) :=
  Ideal.span_le.2 (Set.range_subset_iff.2 fun i => by simp [cc])
variable [IsLocalRing (PS E h)]
theorem mk_aug (r : ℕ) (s : PS E h) : mk (aN E h r) s = algebraMap (OE E) _ (cc E h s) :=
  Ideal.Quotient.eq.2 (Ideal.mem_sup_left (show _ ∈ Ultrapatching.VariablesIdeal₅ (Fin h) (OE E) by
    rw [← Ultrapatching.ker_constantCoeff]
    exact RingHom.mem_ker.2 (by simp [cc, MvPowerSeries.algebraMap_apply])))
theorem ker_aug (r : ℕ) : RingHom.ker (algebraMap (OE E) (PS E h ⧸ aN E h r)) ≤ maximalIdeal (OE E) ^ r := by
  have e : aN E h r ≤ (maximalIdeal (OE E) ^ r).comap (cc E h) :=
    sup_le (cc_span.trans (Ideal.comap_mono bot_le)) ((Ideal.pow_right_mono
      (fun _ hx => mem_max.1 hx : maximalIdeal (PS E h) ≤ (maximalIdeal (OE E)).comap (cc E h)) r).trans
      (Ideal.le_comap_pow _ r))
  exact fun o ho => cc_alg (h := h) o ▸ e (Ideal.Quotient.eq_zero_iff_mem.1 ho)

theorem kil_map_aN_pow_smul (fd : FiniteDimensional ℚ_[l] E) {N : ℕ} {dg : Fin N → ℕ} {d : SquareMatrix₉ N (PS E h)} (hd : Dif dg d) :
    ∃ e : ℕ, ∀ (X : SquareMatrix₉ N (PS E h)) (j : ℕ),
      ((∀ r, KillsCohomology₃ dg (d.map (mk (aN E h r))) (X.map (mk (aN E h r))) j) →
        KillsCohomology₃ dg (d.map (cc E h)) (X.map (cc E h)) j) ∧
      (KillsCohomology₃ dg (d.map (cc E h)) (X.map (cc E h)) j → ∀ r, KillsCohomology₃ dg (d.map (mk (aN E h r)))
        ((((l : PS E h) ^ e) • X).map (mk (aN E h r))) j) := by
  have := noethO fd
  have := valuationRing_integers₂ (E := E)
  have : IsPrincipalIdealRing (OE E) := inferInstance
  have hd' : Dif dg (d.map (cc E h)) :=
    ⟨gr_map _ hd.1, by simp only [← RingHom.mapMatrix_apply, ← map_mul, hd.2, map_zero]⟩
  obtain ⟨e, he⟩ := tors_pow (l : OE E) (fun c hc => exists_dvd_prime_pow₂ hc) (d.map (cc E h))
  let φ : ∀ r, OE E →+* PS E h ⧸ aN E h r := fun r => algebraMap (OE E) (PS E h ⧸ aN E h r)
  have hφ : ∀ r, Function.Surjective (φ r) := fun r x => by
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨_, (mk_aug r s).symm⟩
  have ha' : ∀ r, ∃ a ∈ maximalIdeal (OE E) ^ r, RingHom.ker (φ r) = Ideal.span {a} := fun r =>
    ⟨_, ker_aug r (Submodule.IsPrincipal.generator_mem _), (Ideal.span_singleton_generator _).symm⟩
  have em : ∀ r (Y : SquareMatrix₉ N (PS E h)), (Y.map (cc E h)).map (φ r) = Y.map (mk (aN E h r)) := fun r Y =>
    Matrix.ext fun i j => (mk_aug r _).symm
  refine ⟨e, fun X j => ⟨fun H => kil_of_forall_kil_map φ hφ ha' fun r => ?_, fun H r => ?_⟩⟩
  · rw [em, em]; exact H r
  · obtain ⟨a, -, a2⟩ := ha' r
    have k := kil_map_smul_universal_coefficients (hφ r) a2 hd' (L := (l : OE E) ^ e) he H
    have s : ((l : OE E) ^ e) • X.map (cc E h) = (((l : PS E h) ^ e) • X).map (cc E h) := by
      ext i j
      simp
    rwa [s, em, em] at k
end NormFunctor.IntegralVersusTorsionCohomology
end
section

theorem NormFunctor.C.operatorsModHomotopyFiniteArtinRees_holds : NormFunctor.C.OperatorsModHomotopyFiniteArtinRees := fun _ _ _ _ _ _ _ _ _ _ hA =>
  ⟨NormFunctor.NullHomotopyArtinRees.nullHomotopicActionIdeal hA, rfl, NormFunctor.NullHomotopyArtinRees.fin_quot hA, NormFunctor.NullHomotopyArtinRees.artinRees_nullHomotopic hA⟩

theorem NormFunctor.C.integralTorsionOccurrence_holds : NormFunctor.C.IntegralTorsionOccurrence := fun _ _ _ _ _ _ _ _ fd hd =>
  (NormFunctor.IntegralVersusTorsionCohomology.kil_map_aN_pow_smul fd hd).imp fun _ H X j _ => H X j
end
section

noncomputable section
namespace NormFunctor.BinomialDivisibilityUnipotence

theorem pow_dvd_choose {l t n i : ℕ} (hl : l.Prime) (hi : 0 < i) (hi' : i < l ^ (t + 1)) (hn : t + 1 ≤ n) :
    l ^ (n - t) ∣ (l ^ n).choose i := by
  have hle : i ≤ l ^ n := hi'.le.trans (Nat.pow_le_pow_right hl.pos hn)
  have h1 := Nat.Prime.emultiplicity_choose_prime_pow hl hle hi.ne'
  have h2 : multiplicity l i ≤ t := by
    have h3 : l ^ multiplicity l i ≤ i := Nat.le_of_dvd hi (pow_multiplicity_dvd l i)
    have h4 := (Nat.pow_lt_pow_iff_right hl.one_lt).1 (h3.trans_lt hi')
    omega
  apply pow_dvd_of_le_emultiplicity
  rw [h1]
  exact_mod_cast Nat.sub_le_sub_left h2 n

theorem geom_choose {R : Type} [CommRing R] (x : R) (M : ℕ) :
    ∑ i ∈ Finset.range M, (1 + x) ^ i = ∑ i ∈ Finset.range M, (M.choose (i + 1) : R) * x ^ i := by
  induction M with
  | zero => simp
  | succ M ih =>
    have h1 : (1 + x) ^ M = ∑ i ∈ Finset.range (M + 1), (M.choose i : R) * x ^ i := by
      rw [add_comm 1 x, add_pow]
      exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
    have h2 : ∑ i ∈ Finset.range (M + 1), ((M + 1).choose (i + 1) : R) * x ^ i =
        ∑ i ∈ Finset.range (M + 1), (M.choose i : R) * x ^ i +
          ∑ i ∈ Finset.range (M + 1), (M.choose (i + 1) : R) * x ^ i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [Nat.choose_succ_succ]; push_cast; ring
    rw [Finset.sum_range_succ, ih, h1, h2,
      Finset.sum_range_succ (fun i => (M.choose (i + 1) : R) * x ^ i) M, Nat.choose_succ_self]
    simp [add_comm]

theorem unip : C.Unip := by
  intro l b k hl
  refine ⟨b + k + 1, fun n hn R ι _ 𝔫 δ P hb hk hP => ?_⟩
  have hc : ∀ i, 0 < i → i ≤ k → ((l ^ n).choose i : R) = 0 := fun i h0 h1 => by
    have h2 : i < l ^ (k + 1) := h1.trans_lt ((Nat.lt_succ_self k).trans (Nat.lt_pow_self hl.one_lt))
    have h3 := pow_dvd_choose hl h0 h2 (by omega : k + 1 ≤ n)
    obtain ⟨c, hc⟩ := (pow_dvd_pow l (by omega : b ≤ n - k)).trans h3
    rw [hc]
    push_cast
    rw [hb, zero_mul]
  have hx : ∀ x ∈ 𝔫, ∀ i, k ≤ i → x ^ i = 0 := fun x hx' i hi => by
    have h1 := Ideal.pow_le_pow_right hi (Ideal.pow_mem_pow hx' i)
    rw [hk] at h1
    simpa using h1
  have hterm : ∀ x ∈ 𝔫, ∀ i, ((l ^ n).choose (i + 1) : R) * x ^ i = 0 := fun x hx' i => by
    by_cases h : i + 1 ≤ k
    · rw [hc _ (Nat.succ_pos i) h, zero_mul]
    · rw [hx x hx' i (by omega), mul_zero]
  refine ⟨fun i => ?_, Ideal.span_le.2 ?_⟩
  · rw [add_comm, add_pow, Finset.sum_range_succ']
    rw [Finset.sum_eq_zero]
    · simp
    · intro j _
      by_cases h : j + 1 ≤ k
      · rw [hc _ (Nat.succ_pos j) h, mul_zero]
      · rw [hx _ (hP i) _ (by omega)]; simp
  · rintro _ ⟨a, a', rfl⟩
    have hX : (P a - P a') * ((δ a')⁻¹ : Rˣ) ∈ 𝔫 := Ideal.mul_mem_right _ _ (𝔫.sub_mem (hP a) (hP a'))
    have hu : (δ a' : R) * ((δ a')⁻¹ : Rˣ) = 1 := Units.mul_inv _
    have key : Ideal.Quotient.mk (diamondEliminationIdeal δ P) ((δ a * (δ a')⁻¹ : Rˣ) : R) =
        Ideal.Quotient.mk (diamondEliminationIdeal δ P) (1 + (P a - P a') * ((δ a')⁻¹ : Rˣ)) := by
      rw [Ideal.Quotient.eq]
      have h1 : (δ a : R) - 1 - P a ∈ diamondEliminationIdeal δ P := Ideal.subset_span ⟨a, rfl⟩
      have h2 : (δ a' : R) - 1 - P a' ∈ diamondEliminationIdeal δ P := Ideal.subset_span ⟨a', rfl⟩
      have h3 := Ideal.mul_mem_right (((δ a')⁻¹ : Rˣ) : R) _ ((diamondEliminationIdeal δ P).sub_mem h1 h2)
      convert h3 using 1
      push_cast
      linear_combination (1 : R) * hu
    show _ ∈ diamondEliminationIdeal δ P
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum]
    simp_rw [map_pow, key, ← map_pow]
    rw [← map_sum, geom_choose, Finset.sum_eq_zero fun i _ => hterm _ hX i, map_zero]

end NormFunctor.BinomialDivisibilityUnipotence
end
end
section

open MvPowerSeries NormFunctor.FiB

set_option linter.unusedSectionVars false

noncomputable section
namespace NormFunctor.GradedEnumeration
variable {σ R : Type} [Fintype σ] [CommRing R]

structure IsMonomialEnumeration (e : ℕ → σ →₀ ℕ) (r k : ℕ) : Prop where
  inj : ∀ i < r, ∀ j < r, e i = e j → i = j
  deg : ∀ i < r, (e i).degree < k
  sur : ∀ m : σ →₀ ℕ, m.degree < k → ∃ i < r, e i = m
  mono : ∀ i < r, ∀ j < r, i ≤ j → (e i).degree ≤ (e j).degree

theorem deg_lt {p m : σ →₀ ℕ} (h : p ≤ m) (hne : p ≠ m) : p.degree < m.degree := by
  obtain ⟨q, rfl⟩ := exists_add_of_le h
  have hq : q ≠ 0 := fun h0 => hne (by simp [h0])
  have := (Finsupp.degree_eq_zero_iff q).not.2 hq
  rw [map_add]
  omega

theorem IsMonomialEnumeration.lower {e : ℕ → σ →₀ ℕ} {r k : ℕ} (he : IsMonomialEnumeration e r k) {j : ℕ} (hj : j < r) {p : σ →₀ ℕ}
    (hp : p ≤ e j) (hne : p ≠ e j) : ∃ j' < j, e j' = p := by
  have h1 := deg_lt hp hne
  obtain ⟨j', h2, rfl⟩ := he.sur p (h1.trans (he.deg j hj))
  refine ⟨j', ?_, rfl⟩
  by_contra h
  exact absurd (he.mono j hj j' h2 (not_lt.1 h)) (not_le.2 h1)

def coeffDivisibleIdeal {e : ℕ → σ →₀ ℕ} {r k : ℕ} (he : IsMonomialEnumeration e r k) (a : R) (i : ℕ) : Ideal (MvPowerSeries σ R) where
  carrier := {f | ∀ j < i, j < r → a ∣ coeff (e j) f}
  add_mem' := fun hf hg j h1 h2 => by rw [map_add]; exact dvd_add (hf j h1 h2) (hg j h1 h2)
  zero_mem' := fun j _ _ => by simp
  smul_mem' := fun c f hf j h1 h2 => by
    classical
    rw [smul_eq_mul, coeff_mul]
    refine Finset.dvd_sum fun p hp => Dvd.dvd.mul_left ?_ _
    have h3 : p.1 + p.2 = e j := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    have h4 : p.2 ≤ e j := h3 ▸ le_add_self
    by_cases h5 : p.2 = e j
    · rw [h5]; exact hf j h1 h2
    · obtain ⟨j', h6, h7⟩ := he.lower h2 h4 h5
      rw [← h7]
      exact hf j' (h6.trans h1) (h6.trans h2)

section
variable {e : ℕ → σ →₀ ℕ} {r k : ℕ} (he : IsMonomialEnumeration e r k) (a : R)
include he

theorem mem_J {i : ℕ} {f : MvPowerSeries σ R} : f ∈ coeffDivisibleIdeal he a i ↔ ∀ j < i, j < r → a ∣ coeff (e j) f := Iff.rfl

theorem I_le_J (i : ℕ) : truncationIdeal a σ k ≤ coeffDivisibleIdeal he a i := fun _ hf j _ h2 => mem_truncationIdeal.1 hf _ (he.deg j h2)

theorem J_r {f : MvPowerSeries σ R} (hf : f ∈ coeffDivisibleIdeal he a r) : f ∈ truncationIdeal a σ k := mem_truncationIdeal.2 fun m hm => by
  obtain ⟨i, h1, rfl⟩ := he.sur m hm
  exact hf i h1 h1

theorem mk_mem_map_coeffDivisibleIdeal_iff {i : ℕ} {f : MvPowerSeries σ R} :
    Ideal.Quotient.mk (truncationIdeal a σ k) f ∈ (coeffDivisibleIdeal he a i).map (Ideal.Quotient.mk (truncationIdeal a σ k)) ↔ f ∈ coeffDivisibleIdeal he a i :=
  Ideal.mem_quotient_iff_mem (I_le_J he a i)

theorem coeff_mon_ne [DecidableEq σ] {i j : ℕ} (hij : e j ≠ e i) {c : R} : coeff (e j) (monomial (e i) c) = 0 := by
  rw [coeff_monomial, if_neg hij]

theorem step_J {i : ℕ} (hi : i < r) : (coeffDivisibleIdeal he a i).map (Ideal.Quotient.mk (truncationIdeal a σ k)) =
    (coeffDivisibleIdeal he a (i + 1)).map (Ideal.Quotient.mk (truncationIdeal a σ k)) ⊔
      Ideal.span {Ideal.Quotient.mk (truncationIdeal a σ k) (monomial (e i) 1)} := by
  classical
  refine le_antisymm (fun x hx => ?_) (sup_le (Ideal.map_mono fun f hf j h1 h2 => hf j (by omega) h2) ?_)
  · obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hf := (mk_mem_map_coeffDivisibleIdeal_iff he a).1 hx
    have h1 : f - C (coeff (e i) f) * monomial (e i) 1 ∈ coeffDivisibleIdeal he a (i + 1) := fun j h1 h2 => by
      rw [map_sub, coeff_C_mul]
      by_cases h3 : j = i
      · subst h3
        simp
      · have h4 : e j ≠ e i := fun h => h3 (he.inj j h2 i hi h)
        rw [coeff_mon_ne he h4, mul_zero, sub_zero]
        exact hf j (by omega) h2
    have h2 : f = (f - C (coeff (e i) f) * monomial (e i) 1) + C (coeff (e i) f) * monomial (e i) 1 := by ring
    rw [h2, map_add, map_mul]
    exact Submodule.add_mem_sup ((mk_mem_map_coeffDivisibleIdeal_iff he a).2 h1)
      (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
  · refine Ideal.span_le.2 ?_
    rintro _ rfl
    refine (mk_mem_map_coeffDivisibleIdeal_iff he a).2 fun j h1 h2 => ?_
    rw [coeff_mon_ne he fun h => absurd (he.inj j h2 i hi h) (by omega)]
    exact dvd_zero _

theorem mul_J {i : ℕ} (hi : i < r) {g : MvPowerSeries σ R} (hg : g ∈ Ideal.span (Set.range (X : σ → MvPowerSeries σ R))) :
    monomial (e i) 1 * g ∈ coeffDivisibleIdeal he a (i + 1) := fun j h1 h2 => by
  classical
  rw [coeff_monomial_mul]
  split_ifs with h3
  · have h4 : e i = e j := by
      by_contra h5
      exact absurd (he.mono j h2 i hi (by omega)) (not_le.2 (deg_lt h3 h5))
    rw [h4, tsub_self, span_le_van hg 0 (by simp), mul_zero]
    exact dvd_zero _
  · exact dvd_zero _
end

section
variable {ϖ : R} {b k : ℕ}

theorem mk_mem_sup_span_pow_iff_dvd_coeff_zero (hk : 0 < k) {d : ℕ} {g : MvPowerSeries σ R} :
    Ideal.Quotient.mk (truncationIdeal (ϖ ^ b) σ k) g ∈
      (Ideal.span (Set.range (X : σ → MvPowerSeries σ R))).map (Ideal.Quotient.mk (truncationIdeal (ϖ ^ b) σ k)) ⊔
        Ideal.span {Ideal.Quotient.mk (truncationIdeal (ϖ ^ b) σ k) (C ϖ) ^ d} ↔ ϖ ^ min b d ∣ coeff 0 g := by
  classical
  have hz : ∀ g ∈ Ideal.span (Set.range (X : σ → MvPowerSeries σ R)), coeff 0 g = 0 :=
    fun g hg => span_le_van hg 0 (by simp)
  constructor
  · intro h
    let L : Ideal (MvPowerSeries σ R) := (Ideal.span {ϖ ^ min b d}).comap constantCoeff
    have hL : ∀ f, f ∈ L ↔ ϖ ^ min b d ∣ coeff 0 f := fun f => by
      rw [Ideal.mem_comap, Ideal.mem_span_singleton, coeff_zero_eq_constantCoeff_apply]
    have h1 : truncationIdeal (ϖ ^ b) σ k ≤ L := fun f hf => (hL f).2
      ((pow_dvd_pow ϖ (min_le_left b d)).trans (mem_truncationIdeal.1 hf 0 (by simpa using hk)))
    have h2 : (Ideal.span (Set.range (X : σ → MvPowerSeries σ R))).map (Ideal.Quotient.mk (truncationIdeal (ϖ ^ b) σ k)) ⊔
        Ideal.span {Ideal.Quotient.mk (truncationIdeal (ϖ ^ b) σ k) (C ϖ) ^ d} ≤ L.map (Ideal.Quotient.mk (truncationIdeal (ϖ ^ b) σ k)) := by
      refine sup_le (Ideal.map_mono fun f hf => (hL f).2 (by rw [hz f hf]; exact dvd_zero _)) ?_
      refine Ideal.span_le.2 ?_
      rintro _ rfl
      rw [← map_pow]
      refine Ideal.mem_map_of_mem _ ((hL _).2 ?_)
      rw [← map_pow, coeff_zero_C]
      exact pow_dvd_pow ϖ (min_le_right b d)
    exact (hL g).1 ((Ideal.mem_quotient_iff_mem h1).1 (h2 h))
  · rintro ⟨t, ht⟩
    have h1 : g - C (coeff 0 g) ∈ Ideal.span (Set.range (X : σ → MvPowerSeries σ R)) := mem_span_X_of_constantCoeff_eq_zero (by
      rw [map_sub, ← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_zero_C, sub_self])
    have h2 : g = (g - C (coeff 0 g)) + C (coeff 0 g) := by ring
    rw [h2, map_add]
    refine Submodule.add_mem_sup (Ideal.mem_map_of_mem _ h1) ?_
    rw [ht, map_mul, map_pow, map_mul]
    by_cases hd : d ≤ b
    · rw [min_eq_right hd, map_pow]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
    · rw [min_eq_left (by omega : b ≤ d)]
      have h3 : Ideal.Quotient.mk (truncationIdeal (ϖ ^ b) σ k) (C ϖ ^ b) = 0 := by
        rw [Ideal.Quotient.eq_zero_iff_mem, ← map_pow]
        exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
      rw [← map_pow, h3, zero_mul]
      exact Ideal.zero_mem _
end

theorem filt [IsDomain R] {e : ℕ → σ →₀ ℕ} {r k v b : ℕ} (he : IsMonomialEnumeration e r k) (hk : 0 < k) {ϖ u : R} (hϖ : ϖ ≠ 0)
    (hu : IsUnit u) (h2 : (2 : R) = ϖ ^ v * u) :
    Nonempty (Filt ((Ideal.span (Set.range (X : σ → MvPowerSeries σ R))).map (Ideal.Quotient.mk (truncationIdeal (ϖ ^ b) σ k)))
      (Ideal.Quotient.mk (truncationIdeal (ϖ ^ b) σ k) (C ϖ)) v r b) := by
  classical
  have hs := Ideal.Quotient.mk_surjective (I := truncationIdeal (ϖ ^ b) σ k)
  refine ⟨⟨fun i => (coeffDivisibleIdeal he (ϖ ^ b) i).map (Ideal.Quotient.mk _), fun i => Ideal.Quotient.mk _ (monomial (e i) 1),
    ?_, ?_, fun i hi => step_J he _ hi, fun i hi x hx => ?_, fun i hi c x hx => ?_, ?_, fun c x hc hx => ?_⟩⟩
  · have : coeffDivisibleIdeal he (ϖ ^ b) 0 = ⊤ := eq_top_iff.2 fun f _ j h _ => absurd h (Nat.not_lt_zero j)
    rw [this, Ideal.map_top]
  · refine eq_bot_iff.2 fun x hx => ?_
    obtain ⟨f, rfl⟩ := hs x
    exact Ideal.mem_bot.2 (Ideal.Quotient.eq_zero_iff_mem.2 (J_r he _ ((mk_mem_map_coeffDivisibleIdeal_iff he _).1 hx)))
  · obtain ⟨g, hg, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ hs).1 hx
    rw [← map_mul]
    exact (mk_mem_map_coeffDivisibleIdeal_iff he _).2 (mul_J he _ hi hg)
  · obtain ⟨g, rfl⟩ := hs x
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 hx
    obtain ⟨f, rfl⟩ := hs y
    obtain ⟨w', rfl⟩ := Ideal.mem_span_singleton'.1 hz
    obtain ⟨w, rfl⟩ := hs w'
    have hf := (mk_mem_map_coeffDivisibleIdeal_iff he _).1 hy i (Nat.lt_succ_self i) hi
    have h3 : monomial (e i) 1 * g - f - w * C ϖ ^ c ∈ truncationIdeal (ϖ ^ b) σ k := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sub, map_mul, map_mul, map_pow, ← hyz]
      ring
    have h4 := mem_truncationIdeal.1 h3 (e i) (he.deg i hi)
    refine (mk_mem_sup_span_pow_iff_dvd_coeff_zero hk).2 ?_
    have h5 : coeff (e i) (monomial (e i) 1 * g) = coeff 0 g := by
      rw [coeff_monomial_mul, if_pos le_rfl, tsub_self, one_mul]
    have h6 : coeff 0 g = coeff (e i) (monomial (e i) 1 * g - f - w * C ϖ ^ c) + coeff (e i) f
        + coeff (e i) w * ϖ ^ c := by
      rw [map_sub, map_sub, h5, ← map_pow, coeff_mul_C]
      ring
    rw [h6]
    have hb : ϖ ^ min b c ∣ ϖ ^ b := pow_dvd_pow ϖ (min_le_left b c)
    exact dvd_add (dvd_add (hb.trans h4) (hb.trans hf))
      (Dvd.dvd.mul_left (pow_dvd_pow ϖ (min_le_right b c)) _)
  · rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, ← map_pow]
    exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
  · obtain ⟨g, rfl⟩ := hs x
    have h3 : (2 : MvPowerSeries σ R ⧸ truncationIdeal (ϖ ^ b) σ k) * Ideal.Quotient.mk _ g =
        Ideal.Quotient.mk _ (C (2 : R) * g) := by
      rw [map_mul, map_ofNat, map_ofNat]
    rw [h3] at hx
    have h4 := (mk_mem_sup_span_pow_iff_dvd_coeff_zero hk).1 hx
    have hcv : c + v ≤ b := hc
    rw [min_eq_right hcv, coeff_C_mul, h2, pow_add, mul_comm (ϖ ^ c), mul_assoc] at h4
    have h5 := (mul_dvd_mul_iff_left (pow_ne_zero v hϖ)).1 h4
    have h6 := hu.dvd_mul_left.1 h5
    refine (mk_mem_sup_span_pow_iff_dvd_coeff_zero hk).2 ?_
    rw [min_eq_right (by omega : c ≤ b)]
    exact h6

end NormFunctor.GradedEnumeration
end
end
