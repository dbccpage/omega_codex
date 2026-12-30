import Gln.Reciprocity.AllWeights.RigidGeometry.ClosedSubspaces.StronglyZariskiClosed
import Gln.Reciprocity.AllWeights.Schemes.IntegralModels.ProjectiveSpaceSmooth
import Gln.Reciprocity.AllWeights.RigidGeometry.ClosedSubspaces.Points
import Gln.Reciprocity.AllWeights.RigidGeometry.ClosedSubspaces.WittVectorKernel
import Gln.Functoriality.SmallRank.EtaleCohomology.SheavesToFunctors.LocallyConstantFunctions

set_option maxHeartbeats 200000

noncomputable section

open CategoryTheory AlgebraicGeometry PadicHodge PerfectRingCohomology

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.Inclusion

variable {p : ℕ} [Fact p.Prime]

variable {R₀ : Type} [CommRing R₀] {ι : R₀ →+* PadicComplexIntegers₃ p} {X P : Scheme.{0}} {π : P ⟶ Spec (.of R₀)} {f : X ⟶ Spec (.of R₀)} {e : X ⟶ P}

theorem exists_arrow [IsClosedImmersion e] (he : e ≫ π = f) (h1 : ι.comp (RingHom.id R₀) = ι) (h2 : e ≫ π = f ≫ UnitarySimilitudeShimura.spectrumMap₂ (RingHom.id R₀))
    (c : TestObjectOverScheme ι π) : ∃ (d : TestObjectOverScheme ι f) (η : c ⟶ (EtaleSheafToFunctor.EtalePullbackFunctoriality.ptG (RingHom.id R₀) e h1 h2).obj d),
      (∃ (𝔞 : Ideal c.1.A) (a : c.1 ⟶ d.1), η.1 = a ∧ (∀ q : PrimeSpectrum c.1.A, c.2.1 q ∈ Set.range e ↔ 𝔞 ≤ q.asIdeal) ∧
        Function.Surjective a.f.f ∧ ∀ x, a.f.f x = 0 → ∀ m : ℕ, ∃ ε : c.1.T, IsIdempotentElem ε ∧
          (∃ j : ℕ, (p : c.1.A) ^ j * c.1.sh ε ∈ 𝔞) ∧ c.1.t ^ m ∣ (1 - ε) * x) ∧
      ∀ (d' : TestObjectOverScheme ι f) (b : c ⟶ (EtaleSheafToFunctor.EtalePullbackFunctoriality.ptG (RingHom.id R₀) e h1 h2).obj d'),
        ∃! b' : d ⟶ d', η ≫ (EtaleSheafToFunctor.EtalePullbackFunctoriality.ptG (RingHom.id R₀) e h1 h2).map b' = b := by
  obtain ⟨𝔞, ha, hb⟩ := exists_ideal e c.2.1
  obtain ⟨d, a, surj, hk, hu, hε⟩ := exists_closed c.1 𝔞
  obtain ⟨y, hy, hl⟩ := lift he c 𝔞 hb a hk hu
  refine ⟨(pt ι f).elementsMk d y, ⟨a, Subtype.ext hy⟩, ⟨𝔞, a, rfl, ha, surj, hε⟩, fun d' b => ?_⟩
  obtain ⟨b', hb', hu'⟩ := hl d' b.1 (hom_eq b)
  exact ⟨b', CategoryTheory.Functor.Elements.hom_ext hb', fun v hv => hu' v (congrArg CategoryTheory.Functor.Elements.Hom.hom hv)⟩

theorem adj [IsClosedImmersion e] (he : e ≫ π = f) (h1 : ι.comp (RingHom.id R₀) = ι) (h2 : e ≫ π = f ≫ UnitarySimilitudeShimura.spectrumMap₂ (RingHom.id R₀)) :
    ∃ (L : TestObjectOverScheme ι π ⥤ TestObjectOverScheme ι f) (adj : L ⊣ EtaleSheafToFunctor.EtalePullbackFunctoriality.ptG (RingHom.id R₀) e h1 h2), ∀ c,
    Function.Surjective (adj.unit.app c).1.f.f ∧ ∀ (k n : ℕ) (w : WittVector p c.1.T),
      WittVector.map (adj.unit.app c).1.f.f w ∈ RingHom.ker (L.obj c).1.θ ^ k ⊔ Ideal.span {(p : WittVector p (L.obj c).1.T) ^ n} →
      ∃ ε : c.1.T, IsIdempotentElem ε ∧ (∀ (c' : TestObjectOverScheme ι π) (u : c ⟶ c'), u.1.g (c.1.sh ε) = 1 →
          ∀ q : PrimeSpectrum c'.1.A, (p : c'.1.A) ∉ q.asIdeal → c'.2.1 q ∉ Set.range e) ∧
        (1 - WittVector.teichmuller p ε) * w ∈ RingHom.ker c.1.θ ^ k ⊔ Ideal.span {(p : WittVector p c.1.T) ^ n} := by
  obtain ⟨L, adj, h⟩ := exists_adj (EtaleSheafToFunctor.EtalePullbackFunctoriality.ptG (RingHom.id R₀) e h1 h2) _ (exists_arrow he h1 h2)
  refine ⟨L, adj, fun c => ?_⟩
  obtain ⟨𝔞, a, ha, h𝔞, surj, hε⟩ := h c
  subst ha
  refine ⟨surj, fun k n w hw => ?_⟩
  obtain ⟨ε, e1, ⟨j, hj⟩, e3⟩ := ker_closed (c := c.1) (c' := (L.obj c).1) (adj.unit.app c).1 𝔞 surj hε k n w hw
  exact ⟨ε, e1, fun c' u hu => off u 𝔞 h𝔞 _ j hj hu, e3⟩

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.Inclusion
