import Gln.GaussianModel.RankTwo.Congruence.Defs
import Gln.GaussianModel.RankTwo.Descent.Sides.NearClasses.Defs
import Gln.GaussianModel.RankTwo.Descent.Pairing.VolumeLimit
import Gln.GaussianModel.RankTwo.Arithmetic.Closure.Germs
import Gln.GaussianModel.RankTwo.Arithmetic.Sampling.GenericPositions
import Gln.GaussianModel.RankTwo.Points.RandomPoints.MirrorSymmetry.Defs
import Gln.GaussianModel.RankTwo.Multipliers.Jets.LineBundles
import Gln.GaussianModel.RankTwo.SignComparison.Cuts.Model.RelationMultiplication

noncomputable section
namespace RankTwoForms.Same
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Planes Points Descent Arithmetic Surf ValuedField Filter Topology MeasureTheory Real
open scoped RealInnerProductSpace

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω}

structure Knife (E : Coeff S) (α : E.surf.SystemClass₂) where
  sites : Set Site
  countable : sites.Countable
  Γ : E.k.Sub Unit
  A : Ω.Sub Unit
  on_Γ : On sites Γ
  on_A : On sites A
  (σ η : ℝ)
  pos : 0 < σ ∧ 0 < η
  small (i) : α.1 i ≤ 1 / 10
  opposite : ∃ X, E.surf.V.family.Line X ∧ E.surf.Approaches X (α.1, -α.2)
  (N J : ℕ → E.k.Sub Unit)
  B : ℕ → (Fun E.k).Sub Unit
  off (n) : On sitesᶜ (N n) ∧ On sitesᶜ (B n)
  line : E.surf.V.family.Line fun n => sys (Fun.const _ (N n)) (B n)
  approaches : E.surf.Approaches (fun n => sys (Fun.const _ (N n)) (B n)) α
  le (n) : J n ≤ N n ⊓ Γ
  solves : ∀ᶠ n in hyperfilter ℕ, σ * exc (Fun.const _ (N n)) (B n) ≤ exc (Fun.const _ (J n)) (B n) ∧
    exc (Fun.const _ (J n)) (B n ⊔ fn S E.f A) ≤ η * exc (Fun.const _ (N n)) (B n)

def Knife.Solved {E A : Coeff S} {α} (K : Knife E α) (j : E.Hom A) {Y : Presented A.k S} (M : Y.Meaning A.f) (μ m : ℝ) : Prop :=
  ∃ g : Equiv.Perm Site, Disjoint Y.sites (g '' K.sites) ∧ ∃ J ≤ Y.source ⊓ perm g (j.emb K.Γ), M.Takes J (perm g K.A) (100 * K.η) ∧
    exc (Y.source ⊓ perm g (j.emb K.Γ)) J ≤ Y.unit * (μ * rk K.Γ - K.σ * m + 100 * K.η)

def HasKnives {E : Coeff S} (ν : E.surf.Prim) : Prop := ∃ a > (0 : ℝ), ∃ w > (0 : ℝ),
  ∃ (K : ℕ → Knife E (fun _ => a, w • ν)) (C : ℝ), ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ (A : Coeff S) (j : E.Hom A) (Y : Presented A.k S) (M : Y.Meaning A.f) X β μ x,
    M.Multiplies → M.HasHull μ μ → |μ - 1| ≤ e → M.IsModel 1 X → A.proj X ≼ β → Nef β → β.1 0 + β.1 1 ≤ 2 →
      (∀ n, (K n).Solved j M μ ((1 - a) ^ 2 - ‖w • ν‖ ^ 2 + 2 * w * x)) → x - C * e ≤ ⟪j.prim ν, β.2⟫

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {Y : Coordinate W} (R : S.Realises Y) {Θ : Integers.Theta L}
  (Q : Square Θ) [Q.Crossings] {F : Far W} {f : SitedFieldEmbedding S.const.lin F.K} (φ : Lattices.Lat → ℝ)

abbrev NearAt (B : Shallow S) (η : B.coeff.surf.Prim) : Prop := Descent.IsNear B.coeff.id.spec φ η

variable {R} in
abbrev huge (good : F.IsGood R f) (ξ : LogLeg) : Shallow S := ⟨F.K, _, good.scaled 1 (.exp ξ), ξ.1⟩

variable {R} in
abbrev half (good : F.IsGood R f) : Shallow S := ⟨F.K, _, good.scaled (.real (1 / 2)) (.real (1 / 2)), 0⟩

variable {R} in
def Halves {E : Coeff S} {good : F.IsGood R f} (e : E.Hom (huge good 0).coeff) (η : (huge good 0).coeff.surf.Prim) : Prop :=
  ∃ (σ : SitedFieldEmbedding E.k E.k) (e' : E.Hom (half good).coeff) (η' : _), e'.emb = e.emb.comp σ ∧ NearAt φ _ η' ∧ ∀ ν, ⟪e'.prim ν, η'⟫ = ⟪e.prim ν, η⟫

structure Matches {E K K' : Lin} [Tensor E] [Tensor K] [Tensor K'] [ValuedField K] [ValuedField K'] (e : SitedFieldEmbedding E K) (e' : SitedFieldEmbedding E K')
    (a : (Posn → L.Sub Unit) → K.Sub Unit) (b : (Posn → L.Sub Unit) → K'.Sub Unit) : Prop where
  testScaleEq : ∃ c > 0, ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (m : Mat ι κ) X, ∀ θ > 0, test θ m (e X) = test (c * θ) m (e' X)
  const : ∃ k : SubField E, k.Rich ∧ ⊤ ≤ old k ∧ ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (m : Mat ι κ) X, k X → ∀ θ > 0, test θ m (e' X) = rk (X.map m)
  fn {A} : Q.IsFn₂ A → ∃ X, e X = a A ∧ e' X = b A

variable {R} in
def Alike {E : Coeff S} {P : Arithmetic.Path W} {B : P.Chosen R (Canonical R)} {good : F.IsGood R f} (e : E.Hom B.shallow.coeff)
    (e' : E.Hom (huge good P.ξ).coeff) : Prop := Matches (K := P.K) (K' := F.K) Q e.emb e'.emb (fun A => P.limit.lim fun i => A (posn P.ξ + (P.p i).frob))
  fun A => F.limit.lim fun i => Θ.tr (F.p i).frob (A (posn P.ξ - (F.p i).frob))

variable {R} in
structure Reciprocal (good : F.IsGood R f) (η : ∀ ξ, (huge good ξ).coeff.surf.Prim) : Prop where
  near (ξ : LogLeg) : ξ.2.2 = 0 → NearAt φ _ (η ξ)
  eq : ∀ᶠ F' in typicalFar W, F'.IsFine → ∀ (P : Arithmetic.Path W) (B : P.Chosen R (Canonical R)) η', P.toFar = F' → NearAt φ B.shallow η' →
    ∀ (E : Coeff S) (e : E.Hom B.shallow.coeff) (e' : E.Hom (huge good P.ξ).coeff), Alike Q e e' → ∀ ν, ⟪e.prim ν, η'⟫ = ⟪e'.prim ν, η P.ξ⟫

variable (Θ) in
structure Algebraic extends Closure Θ where
  f : SitedFieldEmbedding S.const.lin (toClosure.germs field).lin
  generic : Tendsto (fun t => ((1, .exp t) : Leg × Leg)) infinity genericLegs
  comm {ι : Type} [Finite ι] (X : S.const.lin.Sub ι) : SubField.incl _ (f X) = R.atLegs generic (S.const.incl X)

variable (Θ) in
def Frequent (T : Set (PrimePlace L)) : Prop := ∃ c > 0, ∀ η ∈ Set.Ioc (0 : ℝ) 4⁻¹, ∀ u, ‖u‖ ≤ 4⁻¹ →
  ∀ᶠ t in atTop, .ofReal (c * η ^ (datum.d + 1)) ≤ Sampling.windowOn Θ (Sampling.primesAt η (t, u)) T

namespace Algebraic
variable {R} [Large L] (𝔈 : Algebraic R Θ)

abbrev coeff : Coeff S where
  k := (𝔈.germs 𝔈.field).lin
  rich := (𝔈.toClosure.germs_isRich _).isRich_lin
  f := 𝔈.f

abbrev value {ι : Type} [Finite ι] (X : 𝔈.coeff.k.Sub ι) (t : LogLeg) (g : 𝔈.G) : L.Sub ι := 𝔈.fn (SubField.incl _ X) t g

def Evaluates {P : Arithmetic.Path W} {B : P.Chosen R (Canonical R)} (g : 𝔈.G) (e : 𝔈.coeff.Hom B.shallow.coeff) : Prop :=
  ∀ ⦃ι : Type⦄ [Finite ι] (X : 𝔈.coeff.k.Sub ι), e.emb X = P.limit.lim fun i => 𝔈.value X (P.σ i) g

structure Visit (s : Set (Far W)) extends Arithmetic.Path W where
  mem : toFar ∈ s
  fine : toFar.IsFine
  B : toPath.Chosen R (Canonical R)
  e : 𝔈.coeff.Hom B.shallow.coeff
  evaluates : 𝔈.Evaluates 1 e
  η : B.shallow.coeff.surf.Prim
  near : NearAt φ _ η

structure Reference (good : F.IsGood R f) where
  hom (ξ) : 𝔈.coeff.Hom (huge good ξ).coeff
  old {ι : Type} [Finite ι] (X : 𝔈.coeff.k.Sub ι) : ∀ ε > 0, ∃ θ > 0, ∀ᶠ t in remote, ∀ ξ, ‖ξ - t‖ ≤ θ →
    excMod (K := F.K) θ ((hom ξ).emb X) (F.limit.lim fun _ => 𝔈.value X t 1) ≤ ε

variable {𝔈} in
def Reference.CancelsFrobeniusAt {good : F.IsGood R f} (ρ : 𝔈.Reference good) (T : Set (PrimePlace L)) (V : Set 𝔈.G) : Prop :=
  ∀ᶠ F' in typicalFar W, F'.IsFine → ∀ (P : Arithmetic.Path W) (B : P.Chosen R (Canonical R)), P.toFar = F' → (∀ᶠ i in P.𝒰, P.x i ∈ T) →
    ∃ g ∈ V, ∃ e : 𝔈.coeff.Hom B.shallow.coeff, 𝔈.Evaluates g e ∧ Alike Q e (ρ.hom P.ξ)

variable {𝔈} in
structure Reference.Opposes {good : F.IsGood R f} (ρ : 𝔈.Reference good) (a : RayPrime → ℝ) : Prop where
  all : ρ.CancelsFrobeniusAt Q .univ .univ
  often : ∀ V ∈ 𝓝 1, ∀ ε > 0, ∃ T, Frequent Θ T ∧ (∀ x ∈ T, |a x.1 + 2| ≤ ε) ∧ ρ.CancelsFrobeniusAt Q T V

def Meets : Prop := ∀ s ∈ typicalFar W, ∃ (v : 𝔈.Visit φ s) (ν : _), ⟪v.e.prim ν, v.η⟫ ≠ 0

def HasFar (a : RayPrime → ℝ) (ν : 𝔈.coeff.surf.Prim) (m : ℝ) : Prop := ∃ s ∈ typicalFar W, ∀ t, Tendsto t atTop atTop → ∃ d, Arithmetic.Depths t d ∧
  ∀ F : FarField R Θ fun n => √(d n), (∀ᶠ i in F.𝒰, (F.σ i).1 ∈ Set.Icc (t (F.m i)) (t (F.m i) + 3)) → (∀ᶠ i in F.𝒰, (F.σ i).2.2 = 0) → ∀ j : 𝔈.coeff.Hom F.toCoeff,
    (∀ ⦃ι : Type⦄ [Finite ι] (X : 𝔈.coeff.k.Sub ι), F.incl (j.emb X) = ulim F.𝒰 fun i => 𝔈.value X (F.σ i) 1) → ∃ D, ‖D‖ ≤ 1 ∧ m ≤ ⟪j.prim ν, D⟫ ∧
      ∀ (P : Arithmetic.Path W) (B : P.Chosen R (Canonical R)) (u : P.I → F.I) (A : B.Residue Q (d ∘ F.m ∘ u)) (e : F.Hom A.toCoeff) (l η),
        P.toFar ∈ s → Tendsto u P.𝒰 F.𝒰 → P.σ = F.σ ∘ u →
        (∀ (ι : Type) [Finite ι] (X) (Z : F.I → L.Sub ι) [HasLim Z], F.incl X = ulim F.𝒰 Z → e.emb X = A.red (ulim P.𝒰 fun i => Z (u i))) →
        Tendsto (fun i => a (P.p i)) P.𝒰 (𝓝 l) → Descent.IsNear A.spec φ η → ⟪e.prim D, η⟫ = l / 2

def HasVisits (a : RayPrime → ℝ) (ν : 𝔈.coeff.surf.Prim) (m : ℝ) : Prop := ∀ ε > 0, ∀ T, Frequent Θ T → (∀ x ∈ T, |a x.1 + 2| ≤ ε ^ 2) →
  ∀ s ∈ typicalFar W, ∀ (w : LegTurn) (ξs : Finset LogLeg), w.2 = 0 → (∀ ξ ∈ ξs, dist w ξ.2 ≤ 8⁻¹) →
    ∃ u, m ≤ ⟪ν, u⟫ ∧ ∀ ξ ∈ ξs, ∃ v : 𝔈.Visit φ s, v.ξ = ξ ∧ (∀ᶠ i in v.𝒰, v.x i ∈ T) ∧
    ∀ X, |⟪v.e.prim X, v.η⟫ + ⟪X, u⟫| ≤ ε * ‖X‖

end Algebraic
end RankTwoForms.Same
