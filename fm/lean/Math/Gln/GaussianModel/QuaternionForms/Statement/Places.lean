import Gln.GaussianModel.Foundations.CompactLieGroups.Defs
import Gln.GaussianModel.QuaternionForms.Statement.LocalGroups
import Gln.GaussianModel.QuaternionForms.Statement.Threefold

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Quaternion MeasureTheory
open GaussianFoundations (Flow)
open GaussianFoundations.Lie (IsLie)
open GaussianFoundations.Motives (GalQ IsFrobenius)

def WeilReal.measure : Measure WeilReal :=
  (Classical.epsilon fun μ : Measure WeilReal => μ.IsHaarMeasure ∧ μ.map WeilReal.pos = volume).withDensity fun w => ‖w.1.1‖ₑ ^ 2 / ‖1 - w.1.1‖ₑ ^ 2

namespace Translations
variable {K L G V : Type} [CField K] [CField L] [Group G] [TopologicalSpace G] (α : Translations K Flow.line) {Z : Flow}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

variable {α} in
def Extension.IsNumbers (E : α.Extension (.prod GalQ)) : Prop := ∀ (U : Subgroup GalQ) [U.Normal], IsOpen (U : Set GalQ) →
  E.Frobenius (fun σ => (Flow.snd GalQ σ : GalQ ⧸ U)) fun p g => ∃ σ, IsFrobenius p σ ∧ σ = g

structure QuaternionFormHypothesis : Prop where
  numbers : ∃ E : α.Extension (.prod GalQ), E.IsNumbers
  curves (W : WeierstrassCurve ℤ) : W.Δ ≠ 0 → ∃ (Z : Flow) (E : α.Extension Z) (π : Z →ₜ* Matrix.unitaryGroup (Fin 2) ℂ), IsLie Z.ker ∧
    (∀ t, π (Z.real t) = 1) ∧ E.Frobenius π fun q g => g.1.det = 1 ∧ g.1.trace = frobTrace W q / √q

structure CrossingMeasureTheorem (β : Translations L Z) (κ : Measure Z) : Prop where
  const {E : Type} [OpField E] (z : Special L E) : β.periods z ≠ ⊥ → ∃ o : β.Place, o.z.map z.const = z
  countable : Countable (MulAction.orbitRel.Quotient Z β.Place)
  compact (o : β.Place) : CompactSpace (Z ⧸ o.D)
  completion (o : β.Place) : Nonempty o.Completion ∧ ∀ C : o.Completion, Nonempty (DiscComparison.Disc C.S)
  unique {o : β.Place} (C : o.Completion) {w : L → EReal} : IsValuation w → (∀ a, 0 ≤ w a ↔ a ∈ o.z.finite) → ∃ t > (0 : ℝ), ∀ a, w a = t * v (C.ι a)
  cut (o : β.Place) : ∃ w, IsCut o.D w
  crossings {I : Type} {o : I → β.Place} (C : ∀ i, (o i).Completion) {w : I → Profile Z} {f : Z → ENNReal} : Place.Transversal o → (∀ i, IsCut (o i).D (w i)) →
    Measurable f → ∫⁻ σ, f σ ∂κ = ∑' i, ∫⁻ σ, ∫⁻ τ, f (σ * τ * σ⁻¹) ∂(C i).disc.crossing ∂(w i).measure

namespace Place.Completion
variable {α} {o : α.Place} (C : o.Completion)

def HasLie : Prop := ∃ (Z : Flow) (X : α.Extension Z) (z : X.β.Place) (B : z.Completion) (Y : Shape z.D) (M : C.S.Covering) (w : M.G ≃ₜ* z.D) (e : X.L →ₒ M.L),
  IsLie Z.ker ∧ B.disc.Obeys Y ∧ Y.H = ⊥ ∧ (∀ a, e (X.i a) = M.φ (C.ι a)) ∧ (∀ σ a, M.T σ (e a) = e (X.β (w σ) a)) ∧ (∀ a, 0 ≤ v (e a) ↔ a ∈ z.z.finite) ∧
    ∀ N ≥ M, ∃ (j : M.L →ₒ N.L) (r : N.G → M.G), (∀ a, j (M.φ a) = N.φ a) ∧ (∀ σ a, N.T σ (j a) = j (M.T (r σ) a)) ∧ N.HasMap (Y.u ∘ w ∘ r)

structure LargestCoverTheorem (M : C.S.Covering) : Prop where
  points {E I : Type} [VField E] [Nonempty I] (x : I → M.L →ₒ E) : (∀ i, ∃ t, Scales t (x i)) → (∀ i j, ∀ c ∈ consts M.L, x i c = x j c) →
    ∃ (E' : Type) (_ : VField E') (k : E →ᵥ E') (c : Const (Hat M.L) →ᵣ 𝒪 E') (y : I → Point c), ∀ i (a : 𝒪 M.L), y i ((Hat.of _).int a) = k (x i a)
  bot {Δ : Disc M.T.hat} {Y} : Δ.Obeys Y → Y.H = ⊥
  unique {Δ : Disc M.T.hat} {Y} {E I : Type} [VField E] {c : Const _ →ᵣ 𝒪 E} {x : I → Point c} {a b} :
    Δ.Obeys Y → Δ.Places Y x a → Δ.Places Y x b → ∃ g : S3, ∀ i, b i = g.1 * a i
  inertia {Δ : Disc M.T.hat} {Y} (p : Nat.Primes) : o.HasPeriods (.zmultiples (Real.log p)) → Δ.Obeys Y → Y.u '' {σ | pos σ = 0} = {q | ‖q‖ = 1}

def _root_.QuaternionForms.PreDisc.Configurations {F D : Type} [VField F] [VComplete F] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] {S : Scaling F D}
    (Δ : PreDisc S) (Y : Shape D) : Prop := ∀ I : Type,
  (∃ f : (I → ℍˣ) → Pt (ConfigurationRing F I), Continuous f ∧ (∀ a, Δ.Places Y (fun i => (ConfigurationRing.var _ i).map (f a).hom) (a ·)) ∧
    (∀ a b, f a = f b ↔ ∃ g : S3, ∀ i, b i = g.1 * a i) ∧ ∀ p, (∀ i, (ConfigurationRing.var _ i).depthAt p ≠ 0) → (∀ i, (ConfigurationRing.var _ i).depthAt p ≠ ⊤) → p ∈ range f) ∧
  ∀ (E : Type) [VField E] (c : Const F →ᵣ 𝒪 E) (x : I → Point c) (a), Δ.Places Y x a →
    ∀ i j, (Δ.green (x i) (x j)).restrict {σ | x i ≠ S.move σ (x j)} = Y.measure (a i) (a j)

structure FixedPlaceTheorem : Prop where
  closure : ∃ (M : C.S.Covering) (F : Type) (_ : VField F) (_ : VComplete F) (j : M.L →ᵥ F) (S : Scaling F M.G) (Δ : Disc S) (Y : Shape M.G) (w : M.G ≃ₜ* WeilReal),
    IsTop M ∧ AlgClosed M.L ∧ j.Dense ∧ ↑(consts F) = j '' consts M.L ∧ (∀ σ a, S σ (j a) = j (M.T σ a)) ∧ Nonempty (DiscComparison.Disc S) ∧
      Δ.Obeys Y ∧ Y.H = ⊥ ∧ (∀ σ, (w σ).1.1 = Y.u σ) ∧ Δ.Configurations Y
  coulomb {E I : Type} [VField E] {c : Const C.F →ᵣ 𝒪 E} (x : I → Point c) : (∀ i, (x i).depth ≠ 0) → (∀ i, (x i).depth ≠ ⊤) →
    ∃ r : I → ℍ, ∀ i j, (r i).re = 0 ∧ (x i).depth = .ofReal ‖r i‖⁻¹ ∧
      (∀ σ, x i = C.S.move σ (x j) ↔ r i = (expo σ)⁻¹ • r j ∨ r i = -((expo σ)⁻¹ • r j)) ∧
      (C.disc.green (x i) (x j)).restrict {σ | x i ≠ C.S.move σ (x j)} =
        (haar o.D).withDensity fun σ => 2⁻¹ * (‖r i - (expo σ)⁻¹ • r j‖ₑ⁻¹ + ‖r i + (expo σ)⁻¹ • r j‖ₑ⁻¹)

structure FormsAlgebraAtPlaces : Prop where
  real (A : Threefold.Forms C.F) : A.D = ⊥
  quaternionic {M : C.S.Covering} : IsTop M → ∃ (F : Type) (_ : VField F) (_ : VComplete F) (j : M.L →ᵥ F), j.Dense ∧ ∀ A : Threefold.Forms F, A.D = ⊤
  complex : o.HasPeriods ⊤ → ∃ (M : C.S.Covering) (u : M.G → ℍ) (F : Type) (_ : VField F) (_ : VComplete F) (j : F →ᵥ M.L), IsTop M ∧ M.HasMap u ∧
    (∀ a, a ∈ range j ↔ ∀ σ, pos σ = 0 → (u σ).imJ = 0 → (u σ).imK = 0 → M.T σ a = a) ∧ ∀ A : Threefold.Forms F, Nonempty (A.D ≃ₐ[ℝ] ℂ)

def LocalGroupActsOnTowers (p : Nat.Primes) : Prop := ∀ E : α.Extension (.prod GalQ), E.IsNumbers →
  ∃ (M : C.S.Covering) (w : M.G ≃ₜ* WeilGroup p × S3) (e : E.L →ₒ M.L) (ι : _), IsTop M ∧ M.HasMap (WeilGroup.weilToQuaternion <| w ·) ∧ (∀ a, e (E.i a) = M.φ (C.ι a)) ∧
    (∀ σ, ∃ z, (∀ a, M.T σ (e a) = e (E.β z a)) ∧ Flow.snd GalQ z = PadicAbsoluteGaloisGroup.restrict ι (WeilGroup.gal (w σ).1)) ∧
      ∃ Δ : Disc M.T.hat, (ENNReal.ofReal (Real.log p) • Δ.crossing).map w = WeilGroup.measure p

structure Theorems : Prop where
  lie : C.HasLie
  largest (M) : IsTop M → C.LargestCoverTheorem M
  infinity : o.HasPeriods ⊤ → C.FixedPlaceTheorem
  algebras : C.FormsAlgebraAtPlaces
  prime (p : Nat.Primes) : o.HasPeriods (.zmultiples (Real.log p)) → C.LocalGroupActsOnTowers p

end Place.Completion

section
variable (ι : WeilReal →ₜ* Flow.line × G) (j : ∀ p : Nat.Primes, WeilGroup p × S3 →ₜ* Flow.line × G)

def IsCompleted (π : Representation ℂ G V) (Ξ : ℂ → ℂ) : Prop := Differentiable ℂ Ξ ∧ ∃ (gamma : _) (L : Nat.Primes → ℂ → ℂ),
  FactorOf WeilReal.Basic (fun w => (π (ι w).2).trace ℂ V) gamma ∧ (∀ p : Nat.Primes, FactorOf (WeilGroup.Basic p) (fun w => (π (j p w).2).trace ℂ V) (L p)) ∧
    ∀ s : ℂ, 1 < s.re → ∃ P, HasProd (L · s) P ∧ Ξ s = (s * (s - 1)) ^ Module.finrank ℂ π.invariants * (gamma s * P)

structure TestFunctionTerm where
  V : Type
  [group : NormedAddCommGroup V] [space : InnerProductSpace ℂ V] [finite : FiniteDimensional ℂ V]
  π : Representation ℂ G V
  unitary : IsUnitaryRep π
  Ξ : ℂ → ℂ
  completed : IsCompleted ι j π Ξ
  c : ℂ
  φ : ℝ → ℝ
  smooth : ContDiff ℝ (⊤ : ℕ∞) φ
  compact : HasCompactSupport φ

attribute [instance] TestFunctionTerm.group TestFunctionTerm.space TestFunctionTerm.finite

def Explicit : Prop := ∀ (n : ℕ) (T : Fin n → TestFunctionTerm ι j) (f : Flow.line × G → ℂ),
  (∀ σ, f σ = ∑ k, (T k).φ (Flow.line.pos σ.1) * ((T k).c * ((T k).π σ.2).trace ℂ _)) → 1 ∉ tsupport f →
    Integrable (f ∘ ι) WeilReal.measure ∧ (∀ p : Nat.Primes, Integrable (f ∘ j p) (WeilGroup.measure p)) ∧
    ∃ z : Fin n → ℂ, (∀ k, HasSum (fun s => analyticOrderNatAt (T k).Ξ s * ∫ ξ, (T k).φ ξ * Complex.exp (s * ξ)) (z k)) ∧
      HasSum (fun p : Nat.Primes => ∫ w, f (j p w) ∂WeilGroup.measure p)
        (∑ k, (T k).c * (Module.finrank ℂ (T k).π.invariants * (∫ ξ, (T k).φ ξ * (1 + Real.exp ξ) : ℝ) - z k) - ∫ w, f (ι w) ∂WeilReal.measure)

end

def TestFunctionDecomposition : Prop :=
  ∀ (L G : Type) [CField L] [AlgClosed L] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (β : Translations L (Flow.line × G)) (i),
    β.Extends α i (.fst _ G) → ∃ ι j, α.Decomposes β i ι j ∧ Injective ι ∧ (∀ p, Injective (j p)) ∧ Explicit ι j ∧
      ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (π : Representation ℂ G V), IsUnitaryRep π → ∃ Ξ, IsCompleted ι j π Ξ

end Translations
end QuaternionForms
