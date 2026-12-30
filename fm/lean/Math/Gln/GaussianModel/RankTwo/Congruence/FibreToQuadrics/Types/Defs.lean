import Gln.GaussianModel.RankTwo.Congruence.FibreToQuadrics.Defs
import Gln.GaussianModel.RankTwo.Congruence.FibreToQuadrics.MultiplicitySpread.Defs
import Gln.GaussianModel.RankTwo.Congruence.Counting.Defs
import Gln.GaussianModel.RankTwo.Congruence.Rows.Block.RandomPoints.Defs

noncomputable section
namespace RankTwoForms.Congruence
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points Descent Heights.Complete ValuedField Filter Topology MeasureTheory Lattices Lin.Sub

variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L}

structure Tubes (F : Far W) (Y : Rules W) (Q : Type) where
  K : F.I → Lin
  [tensor (i) : Tensor (K i)]
  [valued (i) : ValuedField (K i)]
  world (i) : Galois.Point L (K i)
  test : ∀ᶠ i in F.𝒰, ∀ θ > 0, ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (m : Mat ι κ) X, test θ m (world i X) = testAt (power W (F.p i) 1) (F.v i) θ m X
  radii : F.I → Ultrafilter ℝ
  passes : Rows.Passes Y F radii
  𝒱 : F.I → Ultrafilter Q
  value (i) : G × Q → Member → (K i).Sub Unit
  on_value (i z m) : On Y.sites (value i z m)
  honest (m) {θ} : 0 < θ → Tendsto (fun i => Rows.mean (radii i) fun g => ultrafilterLimitMean (𝒱 i) fun q =>
    distMod θ (world i (Y.member ⟨g, (F.p i).leg, 1, 0⟩ m)) (value i (g, q) m)) F.𝒰 (𝓝 0)

attribute [instance] Tubes.tensor Tubes.valued

namespace Tubes
variable {F : Far W} {Y : Rules W} {Q : Type} (𝒯 : Tubes F Y Q) (i : F.I)

abbrev w : Weight (G × Q) := (Rows.mean (𝒯.radii i)).prod (ultrafilterLimitMean (𝒯.𝒱 i))

abbrev part (U : Set Lattices.Lat) : Weight (G × Q) := (𝒯.w i).restrict (Prod.fst ⁻¹' (Rows.neighbour (F.p i) ⁻¹' U))

abbrev mirrored (ξ : LogLeg) (z : G × Q) (m : Member) : (𝒯.K i).Sub Unit := 𝒯.value i z (m.mirror * .ofLegs (.exp ξ) 1)

variable (ξ : LogLeg) (M : ∀ i, (𝒯.K i).Mod Unit) (A : ∀ i, G × Q → (𝒯.K i).Sub Unit) (κ r : F.I → ℝ)

def HasDim (s : Multiset Member) (Λ : ℝ) (m : Lattices.Lat → ℝ) (e : ℝ) : Prop := ∀ U, MeasurableSet U → volume.real U ∈ Set.Ioo 0 1 → ∀ θ > 0,
  ∀ᶠ i in F.𝒰, HasHull (𝒯.part i U) Λ (r i / 2 ^ s.card) (κ i) (M i) (A i) (plain (𝒯.mirrored i ξ) s) θ ((∫ x in U, m x) - e)

def HasDegrees (α β : Lattices.Lat → ℝ) (e : ℝ) : Prop := ∃ Λ ≥ 0, ∀ᶠ a in atTop, ∀ᶠ p in Descent.late,
  𝒯.HasDim ξ M A κ r 0 Λ (α * β) e ∧ 𝒯.HasDim ξ M A κ r (blocksOf p a 0) (a * Λ) (a * β ·) (a * e) ∧
    𝒯.HasDim ξ M A κ r (blocksOf p 0 a) (a * Λ) (a * α ·) (a * e) ∧ 𝒯.HasDim ξ M A κ r (blocksOf p a a) (a ^ 2 * Λ) (fun _ => a ^ 2) (a ^ 2 * e)

def HasSpread (e : ℝ) : Prop := ∀ Λ, ∀ᶠ a : ℝ in atTop, ∀ᶠ p in Descent.late, ∃ D ∈ Set.Icc (a ^ 2) ((1 + e) * a ^ 2), ∃ Λ' ≥ Λ, ∀ᶠ i in F.𝒰,
  Spread.Boxed (𝒯.w i) (M i) (A i) (plain (𝒯.mirrored i ξ) (blocksOf p a a)) (r i) (κ i) D (1 / 2 ^ (blocksOf p a a).card) Λ' e

end Tubes

variable [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {ℋ : Huge L S} {φ : Lattices.Lat → ℝ} {𝒦 : Kinds φ} {y : ℕ → Frame ℋ.K ℋ.Q.P × ℋ.K.Mod Unit}
  {Y : Coordinate W} {R : S.Realises Y} {P : Arithmetic.Path W} {B : P.Chosen R (Canonical R)} {v : ℝ} {Q : Type}

def productKer {K : Lin} [Sited K] {α : Type} [Fintype α] (p : α → Equiv.Perm Site) (m : α → Member) (value : Member → K.Sub Unit) : K.Sub Unit :=
  Finset.univ.sup fun a => perm (p a) (value (m a))

structure BoundedBasesWithSubsystem.Carried (E : BoundedBasesWithSubsystem ℋ 𝒦 y v) (𝒜 : Along ℋ 𝒦 y B) (𝒯 : Tubes P.toFar Y.toRules Q) where
  field : SubField E.K.Res
  rich : field.Rich
  old : Galois.Point L field.lin
  incl_old {ι : Type} [Finite ι] (X : L.Sub ι) : field.incl (old X) = red (E.emb (ℋ.old X))
  sub : ℕ → field.lin.Sub Unit
  incl_sub (k) : field.incl (sub k) = red (E.Z k)
  place (i) : Maass.PPoint field (𝒯.K i)
  point_old (i) {ι : Type} [Finite ι] (X : L.Sub ι) : (place i).toPoint (old X) = 𝒯.world i X
  kernel (i) : G × Q → (𝒯.K i).Sub Unit
  sites : Set Site
  countable : sites.Countable
  on_kernel (i z) : On sites (kernel i z)
  generic : ℋ.Q.IsGeneric ℋ.surface.g
  valid (k) : (y k).1.Valid
  rank : ∀ᶠ i in P.𝒰, (sampledSystem₂ ⊤ (kernel i)).HasRank (𝒯.w i) (y (𝒜.k i)).1.rank
  share {U} (s : Retraction field.incl U) {α : Type} [Fintype α] (p : α → Equiv.Perm Site) (m) : Disjoint sites U → (∀ a, Disjoint (sites ∪ U) (p a '' S.sites)) →
    (Pairwise fun a b => Disjoint (p a '' S.sites) (p b '' S.sites)) → ∀ᶠ i in P.𝒰, ∀ J, On Uᶜ J → ∀ θ > 0,
      (𝒯.w i fun z => excMod θ ((place i).toPoint (s J)) (kernel i z ⊔ productKer p m (𝒯.mirrored i P.ξ z))) ≤
        ℋ.surface.g fun z => exc J (red (E.kernel (𝒜.k i) z) ⊔ productKer p m fun m => red (E.emb (((ℋ.Q.turn 𝒜.t).near (𝒜.s i)).value z m)))
  generates : ∀ ε > 0, ∀ᶠ i in P.𝒰, ∃ θ > 0, (1 - ε) * (y (𝒜.k i)).1.rank ≤ 𝒯.w i fun z => excMod θ ((place i).toPoint (sub (𝒜.k i))) (kernel i z)
  lattice (i) : (𝒯.K i).Mod Unit
  lies : ∃ T : Set Site, T.Countable ∧ ∀ᶠ i in P.𝒰, Lies T (lattice i)
  comm : ∀ᶠ i in P.𝒰, lattice i ≋ lat ((place i).toPoint (sub (𝒜.k i)))
  onto : ∀ᶠ i in P.𝒰, ∃ (g : field.lin.Map Unit (Fin (𝒜.n i))) (g' : (𝒯.K i).Map Unit _), (place i).toPoint g.graph = g'.graph ∧
    g.range = (sub (𝒜.k i)).pow _ ∧ g'.range = ((place i).toPoint (sub (𝒜.k i))).pow _

abbrev BoundedBasesWithSubsystem.Carried.point {E : BoundedBasesWithSubsystem ℋ 𝒦 y v} {𝒜 : Along ℋ 𝒦 y B} {𝒯 : Tubes P.toFar Y.toRules Q} (𝒞 : E.Carried 𝒜 𝒯) (i : P.I) :
    Galois.Point 𝒞.field.lin (𝒯.K i) := (𝒞.place i).toPoint

abbrev Along.κ (𝒜 : Along ℋ 𝒦 y B) (i : P.I) : ℝ := 𝒦.r (𝒜.k i) ^ 2 * (y (𝒜.k i)).1.κ

abbrev Along.rank (𝒜 : Along ℋ 𝒦 y B) (i : P.I) : ℝ := (y (𝒜.k i)).1.rank

end RankTwoForms.Congruence
