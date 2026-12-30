import Gln.Results.AllFields.ProperCorrespondences.Steps
import Gln.Results.AllFields.ProperCorrespondences.MultisectionGeometry
import Gln.Results.AllFields.ProperCorrespondences.MultisectionInvertibility

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace ReciprocityAllWeights.EtaleCohomologyOfVarieties
open UnitarySimilitudeShimura (Sp spectrumMap₂)
open CharactersWithLocalConditions (Qb)

namespace MainClauses.ArithmeticGeometry.ProperChow

namespace Multi

open Chow (H adicCupProduct pull component primeTrace Hyper HasDegree)
open Projector.Model (factor isPullback_map)

variable {ℓ : ℕ} [Fact ℓ.Prime] {d : ℕ}

attribute [local irreducible] EtaleCohomologyTheory.W

theorem bijective_bar {κ : Type} [Field κ] (ρ : κ →+* Qb) {X Z X' Z' : Scheme.{0}} {φ : X ⟶ Space κ d} (g : Generic φ) {b : Z ⟶ X} [Surjective b] (g' : Generic (b ≫ φ))
    {s : X' ⟶ X} {f : X' ⟶ Sp Qb} (hs : IsPullback s f (φ ≫ Space.π κ d) (spectrumMap₂ ρ)) {r : Z' ⟶ Z} {b' : Z' ⟶ X'} (hr : IsPullback r b' b s)
    (hf : IsVariety d f) (hz : Chow.IsPure d (b' ≫ f)) (h : Hyper ℓ Qb) : Function.Bijective (Chow.totalPushPull h d d f b' b') := by
  obtain ⟨m, sq, -⟩ := Space.exists_isPullback ρ d
  have w := (Category.assoc _ _ _).trans hs.w
  have l₁ := sq.lift_fst _ _ w
  have l₂ := sq.lift_snd _ _ w
  generalize sq.lift _ _ w = φ' at l₁ l₂
  have hφ := isPullback_map sq hs l₂ rfl l₁.symm
  subst l₂
  have : Subsingleton (Sp κ) := inferInstanceAs (Subsingleton (PrimeSpectrum κ))
  have o : UniversallyOpen (spectrumMap₂ ρ) := inferInstance
  have onto : Surjective (spectrumMap₂ ρ) := ⟨fun _ => ⟨IsLocalRing.closedPoint Qb, Subsingleton.elim _ _⟩⟩
  have : UniversallyOpen m := MorphismProperty.of_isPullback (P := @UniversallyOpen) sq.flip o
  have : Surjective m := MorphismProperty.of_isPullback (P := @Surjective) sq.flip onto
  have : Surjective b' := MorphismProperty.of_isPullback (P := @Surjective) hr inferInstance
  exact bijective hf (g.baseChange hφ) (by rwa [Category.assoc]) (g'.baseChange (hr.paste_vert hφ)) h

end Multi

attribute [local irreducible] EtaleCohomologyTheory.W in
open Multi in
theorem multi : St_Multi := by
  intro k T Y B g t π _ ht hπ _
  have : CharZero k := (algebraMap k Qb).charZero
  have smooth := T.variety.1
  have pure : Chow.IsPure T.d T.f :=
    ⟨T.variety.2, ⊤, dense_univ, by simpa using (inferInstance : SmoothOfRelativeDimension (0 + T.d) ((⊤ : T.X.Opens).ι ≫ T.f))⟩
  obtain ⟨n, e, he, ef⟩ := pure.1
  obtain ⟨M, φ, V, ⟨hφ, -⟩, fin, ne, et, dense, -⟩ := Chow.Leaves.proj k T.d n T.X e (ef ▸ pure) ⊥ (by simp)
  rw [ef] at hφ
  have gen : Generic φ := ⟨V, ne, et, dense⟩
  have py : Chow.IsProjective (π ≫ g) := hπ ▸ Y.variety.2
  have := Chow.Model.proper py
  have : IsProper π := .of_comp π g
  have := Space.isProper k T.d
  have : IsIntegral (Space k T.d) := DeRhamComparison.integral_proj k T.d
  obtain ⟨Z, ι, _, _, gen'⟩ := exists_section (Space.π k T.d) gen (pullback.snd π t)
  rw [← Category.assoc] at gen'
  have pz : Chow.IsPure T.d ((ι ≫ pullback.snd π t) ≫ T.f) := by
    obtain ⟨V', -, _, dense'⟩ := id gen'
    refine ⟨ht ▸ projective g py (ht ▸ pure.1) ι, _, dense', ?_⟩
    have := Chow.Sheets.smooth_preimage ((ι ≫ pullback.snd π t) ≫ φ) V'
    rwa [Category.assoc _ φ (Space.π k T.d), hφ] at this
  have w : (ι ≫ pullback.fst π t) ≫ π = (ι ≫ pullback.snd π t) ≫ t := by rw [Category.assoc, Category.assoc, pullback.condition]
  refine ⟨⟨Z, _, ι ≫ pullback.fst π t, ι ≫ pullback.snd π t, by rw [← hπ, ← ht, ← Category.assoc, w, Category.assoc _ t g], rfl, T.d, pz, add_zero _⟩,
    w, fun ℓ _ h => ?_⟩
  exact bijective_bar (algebraMap k Qb) (X' := T.bar) gen gen' (by rw [hφ]; exact .of_hasPullback _ _)
    (UnitarySimilitudeShimura.ShimuraTowerCohomology.bcMap_isPullback (φ := algebraMap k Qb) (ι ≫ pullback.snd π t) (rfl : _ ≫ T.f = _)) (Chow.Category.variety_bar T)
    (by rw [EtaleCohomologyTheory.Van.bcMap_snd]; exact Chow.Sheets.baseChange pz _) h

end MainClauses.ArithmeticGeometry.ProperChow
