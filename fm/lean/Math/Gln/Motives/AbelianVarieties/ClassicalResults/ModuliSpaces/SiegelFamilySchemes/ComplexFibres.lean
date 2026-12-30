import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamilySchemes.Defs
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.BaseChange

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.SiegelFamily
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj NeronModelInfra GoodReductionJacobian
open ShtukaTheory.Abelian (HomologyBasisIndex Qbar Same Family)
open MainClauses.AbelianCuspForms (AbelianScheme law homAsPoint specAlong)
open VersalFamily (sp PP IsCoords Univ Data Fibre Unif)

attribute [local instance] MvPolynomial.gradedAlgebra

namespace FibresAreEmbeddedTori

theorem points {S k : Type} [CommRing S] [Field k] {𝒳 : AbelianScheme S} {φ : S →+* k} (F : Fibre 𝒳 φ) :
    ∃ e : F.B.Pt → SchemeHomOver (sp φ) 𝒳.X.hom, Function.Bijective e ∧ (∀ x, (e x).1 = F.pt x) ∧
      ∀ x y, e (x * y) = (law 𝒳.X).mul (sp φ) (e x) (e y) := by
  obtain ⟨e, he⟩ := F.isBase.points (specAlong (algebraMap k k)) (sp φ) (by
    change _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp]; rfl)
  refine ⟨fun x => homAsPoint (e x), ⟨MainClauses.AbelianCuspForms.toPt_injective.comp e.injective, MainClauses.AbelianCuspForms.toPt_surjective.comp e.surjective⟩, he,
    fun x y => ?_⟩
  exact (congrArg homAsPoint (map_mul e x y)).trans (MainClauses.AbelianCuspForms.toPt_mul _ _)

theorem ne_zero {R K : Type} [CommRing R] [Field K] {n : ℕ} {y : Spec (.of K) ⟶ PP R n} {P : Fin (n + 1) → K} (hP : IsCoords y P) :
    P ≠ 0 := by
  obtain ⟨i, -, -, hi, -⟩ := hP
  exact fun h0 => hi.ne_zero (congrFun h0 i)

theorem same_iff (h : VersalFamily.LCoords) {R K : Type} [CommRing R] [Field K] {n : ℕ} {y y' : Spec (.of K) ⟶ PP R n} {P Q : Fin (n + 1) → K}
    (hP : IsCoords y P) (hQ : IsCoords y' Q) (e : y ≫ ProjSpace.π R n = y' ≫ ProjSpace.π R n) : Same P Q ↔ y = y' := by
  rw [(h R K n).2.2.2 y y' P Q hP hQ e]
  have h0 := ne_zero hP
  exact ⟨fun ⟨_, c, hc⟩ => ⟨Units.mk0 c fun hc0 => h0 (by rw [hc, hc0, zero_smul]), hc⟩, fun ⟨c, hc⟩ => ⟨h0, c, hc⟩⟩

theorem e_eq_iff {B : VersalFamily.AV ℂ} {g : ℕ} (u : Unif B g) (a b : HomologyBasisIndex g → ℝ) :
    u.e (.ofAdd (u.period a)) = u.e (.ofAdd (u.period b)) ↔ ∀ i, ∃ k : ℤ, a i - b i = k := by
  have := u.ker (a - b)
  rw [map_sub, ofAdd_sub, _root_.map_div, div_eq_one] at this
  exact this

theorem e_eq_iff' {B : VersalFamily.AV ℂ} {g : ℕ} (u : Unif B g) (v w : AppellHumbert₂.E g) :
    u.e (.ofAdd v) = u.e (.ofAdd w) ↔ ∃ a, v = w + AppellHumbert₂.lat u.period a := by
  obtain ⟨a, rfl⟩ := u.period.surjective v
  obtain ⟨b, rfl⟩ := u.period.surjective w
  rw [e_eq_iff]
  constructor
  · intro h
    choose k hk using h
    refine ⟨k, ?_⟩
    change _ = u.period b + u.period fun i => k i
    rw [← map_add]
    exact congrArg u.period (funext fun i => by rw [Pi.add_apply, ← hk i]; ring)
  · rintro ⟨k, hk⟩ i
    change _ = u.period b + u.period fun i => k i at hk
    rw [← map_add] at hk
    exact ⟨k i, by rw [u.period.injective hk, Pi.add_apply]; ring⟩

end FibresAreEmbeddedTori

open FibresAreEmbeddedTori in
theorem sFrames (hW : VersalFamilyInputs) (hT : AppellHumbert₂.ThetaLift) (hI : UniformisationEmbeddingImmersion) : SFrames := by
  intro ℓ _ g d U ζ ε D hd hε
  obtain ⟨hC, hS, hTy, -, -, hOn⟩ := hW
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  haveI := U.𝒜.frame_isClosedImmersion
  have hL := fun φ : U.R →+* ℂ => hT ℓ g d U ζ ε D.toChoice φ hε
    (((hTy g U.N d U.R ℂ U.𝒜 φ U.hN hd0).2.1 (D.fc φ)).1 (U.good.2 ℂ φ))
  choose hP χ ϑ hχ hϑ hli hco using hL
  choose p hp hp1 hpm using fun φ : U.R →+* ℂ => points (D.fc φ)
  have hover : ∀ φ w, (D.toChoice.up φ w ≫ U.𝒜.frame.toProj) ≫ ProjSpace.π U.R U.N = sp φ := fun φ w => by
    rw [Category.assoc, U.𝒜.frame.toProj_π]
    exact (congrArg (· ≫ U.𝒜.f) (hp1 φ _)).symm.trans (p φ _).2
  let fr (φ : U.R →+* ℂ) : Frame g U.N d :=
    { Ω := (D.unif φ).period
      χ := χ φ
      θ := fun w i => ϑ φ i w
      principal := hP φ
      norm := hχ φ
      theta := hϑ φ
      ne := fun w => ne_zero (hco φ w)
      indep := hli φ
      inj := fun a b h => by
        have h1 := (same_iff hC (hco φ _) (hco φ _) ((hover φ _).trans (hover φ _).symm)).1 h
        rw [cancel_mono] at h1
        exact (e_eq_iff (D.unif φ) a b).1 ((hp φ).1 (Subtype.ext (((hp1 φ _).trans h1).trans (hp1 φ _).symm)))
      projectiveImmersion₂ := hI ℓ g d U ζ ε D.toChoice φ _ (differentiable_pi.2 fun i => (hϑ φ i).diff) (hco φ) }
  have hb : Function.Bijective fun φ : U.R →+* ℂ => (⟨U.co φ, (((hOn g d U).2 ℂ).1 _).2 ⟨φ, rfl⟩⟩ : Pts D.family) :=
    ⟨fun φ ψ h => (hOn g d U).1 ℂ (congrArg Subtype.val h), fun z => by
      obtain ⟨φ, h⟩ := (((hOn g d U).2 ℂ).1 z.1).1 z.2
      exact ⟨φ, Subtype.ext h⟩⟩
  obtain ⟨q, hq⟩ : ∃ q : Pts D.family ≃ (U.R →+* ℂ), ∀ z, U.co (q z) = z.1 :=
    ⟨(Equiv.ofBijective _ hb).symm, fun z => congrArg Subtype.val ((Equiv.ofBijective _ hb).apply_symm_apply z)⟩
  refine ⟨⟨U.hN, hd, fun z => fr (q z), fun z => ?_, fun z w => ?_⟩,
    ⟨⟨q, hq, fun z w => p (q z) ((D.unif (q z)).e (.ofAdd w)), fun z => (hp _).2.comp ((D.unif _).surjective.comp Multiplicative.ofAdd.surjective),
      fun z v w => ?_, fun z v w => (hp _).1.eq_iff.trans (e_eq_iff' _ v w), fun z w => ?_⟩⟩⟩
  · exact (D.period_spec (q z)).symm.trans (congrArg D.period (hq z))
  · have h := (same_iff hC (D.theta_spec (q z) w) (hco (q z) w) rfl).2 rfl
    rw [hq z] at h
    exact h
  · have h := hpm (q z) ((D.unif (q z)).e (.ofAdd v)) ((D.unif (q z)).e (.ofAdd w))
    rw [(hS g U.N U.R U.𝒜).2.1, ← map_mul] at h
    exact h
  · have h := hco (q z) w
    exact (congrArg (fun y => IsCoords (y ≫ U.𝒜.frame.toProj) (ϑ (q z) · w)) (hp1 (q z) _)).mpr h

end AbelianMotives.ClassicalResults₂.SiegelFamily
