import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.Statements

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.VersalFamily
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj Matrix Polynomial NeronModelInfra GoodReductionJacobian
open ShtukaTheory.Abelian (HomologyBasisIndex Qbar GalQ Same HaveSameReduction Near intMat Family IsPrimeOver IsFrob)
open MainClauses.AbelianCuspForms (Coord AbelianScheme IsBaseChange IsForm IsRootSystem Ample Analytic law homAsPoint specAlongRingHom)
open scoped ComplexConjugate

attribute [local instance] MvPolynomial.gradedAlgebra

namespace VersalFamilyBasic

theorem pt_over {R k : Type} [CommRing R] [Field k] {𝒳 : AbelianScheme R} {φ : R →+* k} (F : Fibre 𝒳 φ) (y : F.B.Pt) :
    F.pt y ≫ 𝒳.X.hom = sp φ := by
  have h : y.left ≫ F.B.X.hom = sp (algebraMap k k) := Over.w y
  have h' : F.pr ≫ 𝒳.X.hom = F.B.X.hom ≫ sp φ := F.isBase.isPullback.w
  calc F.pt y ≫ 𝒳.X.hom = y.left ≫ F.pr ≫ 𝒳.X.hom := Category.assoc _ _ _
    _ = (y.left ≫ F.B.X.hom) ≫ sp φ := by rw [h', Category.assoc]
    _ = sp (algebraMap k k) ≫ sp φ := congrArg (· ≫ sp φ) h
    _ = sp φ := (Spec.map_comp _ _).symm

theorem pt_injective {R k : Type} [CommRing R] [Field k] {𝒳 : AbelianScheme R} {φ : R →+* k} (F : Fibre 𝒳 φ) : Function.Injective F.pt :=
  fun x y h => Over.OverMorphism.ext (F.isBase.isPullback.hom_ext h ((Over.w x).trans (Over.w y).symm))

theorem same_iff (h : LCoords) {R K : Type} [CommRing R] [Field K] {n : ℕ} {y y' : Spec (.of K) ⟶ PP R n} {P Q : Fin (n + 1) → K}
    (hP : IsCoords y P) (hQ : IsCoords y' Q) (e : y ≫ ProjSpace.π R n = y' ≫ ProjSpace.π R n) : Same P Q ↔ y = y' := by
  rw [(h R K n).2.2.2 y y' P Q hP hQ e]
  obtain ⟨i, -, -, hi, -⟩ := hP
  have h0 : P ≠ 0 := fun h0 => hi.ne_zero (congrFun h0 i)
  refine ⟨fun ⟨_, c, hc⟩ => ⟨Units.mk0 c fun hc0 => h0 (by rw [hc, hc0, zero_smul]), hc⟩, fun ⟨c, hc⟩ => ⟨h0, c, hc⟩⟩

theorem same_map (h : LCoords) {R K K' : Type} [CommRing R] [Field K] [Field K'] {n : ℕ} {A : Scheme.{0}} (j : A ⟶ PP R n) (σ : K →+* K')
    {s : Spec (.of K) ⟶ A} {t : Spec (.of K') ⟶ A} {P : Fin (n + 1) → K} {Q : Fin (n + 1) → K'}
    (hP : IsCoords (s ≫ j) P) (hQ : IsCoords (t ≫ j) Q) (e : sp σ ≫ s = t) : Same (σ ∘ P) Q := by
  have h₁ := (h R K n).2.1 K' σ _ P hP
  rw [← Category.assoc, e] at h₁
  exact (same_iff h h₁ hQ rfl).2 rfl

theorem e_eq_iff {B : AV ℂ} {g : ℕ} (u : Unif B g) (a b : HomologyBasisIndex g → ℝ) :
    u.e (.ofAdd (u.period a)) = u.e (.ofAdd (u.period b)) ↔ ∀ i, ∃ k : ℤ, a i - b i = k := by
  have := u.ker (a - b)
  rw [map_sub, ofAdd_sub, _root_.map_div, div_eq_one] at this
  exact this

end VersalFamilyBasic
open VersalFamilyBasic

theorem basic (ℓ : ℕ) [Fact ℓ.Prime] (h₁ : LCoords) (h₂ : LOn) (h₃ : MeetIffSameReduction) (h₄ : HThetaConj ℓ) : HBasic ℓ := by
  intro d W g hd hs
  have on {K : Type} [Field K] [CharZero K] {x : Fin (W.family g).m → K} (hx : (W.family g).IsPointOfBase x) : ∃ φ : (W.U g).R →+* K, (W.U g).co φ = x :=
    (((h₂ g d (W.U g)).2 K).1 x).1 hx
  have ne {p : ℕ} (hp : (W.family g).p₀ ≤ p) : p ≠ ℓ := by
    have : ℓ + d + 1 ≤ p := hp
    omega
  refine ⟨hs, fun σ a hx => ?_, fun a b hv hp hx hy hn => ?_, fun hv hp hx hy hn => ?_, fun hz => ?_, fun a b hz => ?_,
    fun hz => h₄ d W g _ hd hz, fun e a j hx => ?_⟩
  · obtain ⟨φ, rfl⟩ := on hx
    exact same_map h₁ _ (σ : Qbar →+* Qbar) ((W.D g).torsion_spec φ a) ((W.D g).torsion_spec ((σ : Qbar →+* Qbar).comp φ) _)
      ((W.D g).gal_spec σ φ a).symm
  · obtain ⟨φ, rfl⟩ := on hx
    obtain ⟨φ', rfl⟩ := on hy
    exact (h₃ g d (W.U g) _ _ φ φ' _ _ _ _ hv hn (pt_over ((W.D g).fq φ) _) (pt_over ((W.D g).fq φ') _) ((W.D g).torsion_spec φ a)
      ((W.D g).torsion_spec φ' b)).trans (((W.D g).red_spec φ φ' hv (ne hp) hn).1 a b)
  · obtain ⟨φ, rfl⟩ := on hx
    obtain ⟨φ', rfl⟩ := on hy
    exact ((W.D g).red_spec φ φ' hv (ne hp) hn).2
  · obtain ⟨φ, rfl⟩ := on hz
    obtain ⟨ψ, a, b, -⟩ := (W.D g).normal φ
    rw [← (W.D g).period_spec φ] at b
    exact ⟨ψ, a, b⟩
  · obtain ⟨φ, rfl⟩ := on hz
    have hp : (W.family g).period ((W.U g).co φ) = ((W.D g).unif φ).period := (W.D g).period_spec φ
    have hover (w : E g) : ((W.D g).toChoice.up φ w ≫ (W.U g).𝒜.frame.toProj) ≫ ProjSpace.π _ _ = sp φ := by
      rw [Category.assoc, (W.U g).𝒜.frame.toProj_π]
      exact pt_over ((W.D g).fc φ) _
    have := (W.U g).𝒜.frame_isClosedImmersion
    rw [hp]
    refine (same_iff h₁ ((W.D g).theta_spec φ _) ((W.D g).theta_spec φ _) ((hover _).trans (hover _).symm)).trans ?_
    rw [cancel_mono]
    exact (pt_injective ((W.D g).fc φ)).eq_iff.trans (e_eq_iff _ a b)
  · obtain ⟨φ, rfl⟩ := on hx
    have hp : (W.family g).period (e ∘ (W.U g).co φ) = ((W.D g).unif (e.comp φ)).period := (W.D g).period_spec (e.comp φ)
    rw [hp]
    exact same_map h₁ _ e ((W.D g).torsion_spec φ _) ((W.D g).theta_spec (e.comp φ) _) ((W.D g).betti_spec φ e a j)

end AbelianMotives.ClassicalResults₂.VersalFamily
