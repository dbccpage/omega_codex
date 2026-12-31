import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.Statements
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.BaseChange
import Gln.Results.Clauses.AbelianVarieties.WeilPairing.Points
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannForm.LevelPairingUnique

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.VersalFamily
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj Matrix NeronModelInfra GoodReductionJacobian
open ShtukaTheory.Abelian (HomologyBasisIndex)
open MainClauses.AbelianCuspForms (Coord AbelianScheme IsBaseChange IsForm IsRootSystem law homAsPoint specAlongRingHom)

namespace WeilPairingMatrixTransport
variable {R O k : Type} [CommRing R] [CommRing O] [Field k] {𝒳 : AbelianScheme R} {φ : R →+* O} {h : O →+* k}

theorem isDominant (hh : Function.Injective h) : IsDominant (sp h) :=
  ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical h).2 (((RingHom.injective_iff_ker_eq_bot h).1 hh).le.trans bot_le)⟩

theorem pow_eq_one [IsDomain O] (hh : Function.Injective h) (F : Fibre 𝒳 (h.comp φ)) (x : specAlongRingHom φ ⟶ 𝒳.X) (x' : F.B.Pt)
    (e : F.pt x' = sp h ≫ x.left) {n : ℕ} (hn : x' ^ n = 1) : x ^ n = 1 := by
  have hu : sp h ≫ (specAlongRingHom φ).hom = (MainClauses.AbelianCuspForms.specAlong (algebraMap k k)).hom ≫ Spec.map (CommRingCat.ofHom (h.comp φ)) :=
    (Spec.map_comp (CommRingCat.ofHom φ) (CommRingCat.ofHom h)).symm.trans
      (Spec.map_comp (CommRingCat.ofHom (h.comp φ)) (CommRingCat.ofHom (algebraMap k k)))
  have h1 := F.isBase.one_left (MainClauses.AbelianCuspForms.specAlong (algebraMap k k)) (specAlongRingHom φ) (sp h) hu
  have hp : ∀ j : ℕ, sp h ≫ (x ^ j).left = (x' ^ j).left ≫ F.pr := fun j => by
    induction j with
    | zero =>
      rw [pow_zero, pow_zero]
      exact h1
    | succ j ih =>
      rw [pow_succ, pow_succ]
      exact F.isBase.mul_left (MainClauses.AbelianCuspForms.specAlong (algebraMap k k)) (specAlongRingHom φ) (sp h) hu _ _ _ _ ih e.symm
  have h2 := hp n
  rw [hn] at h2
  have := isDominant hh
  exact Over.OverMorphism.ext (ext_of_isDominant_of_isSeparated (X := Spec (.of O)) 𝒳.X.hom ((Over.w (x ^ n)).trans (Over.w (1 : specAlongRingHom φ ⟶ 𝒳.X)).symm)
    (sp h) (h2.trans h1.symm))

theorem cpt_comp {ℓ : ℕ} [Fact ℓ.Prime] {g : ℕ} {M : Type} [Group M] (S : Coord ℓ (g + g) M) (x : Fin (g + g) → ℚ_[ℓ]) :
    cpt S (x ∘ finSumFinEquiv) = S.p (.ofAdd x) :=
  congrArg (fun z => S.p (.ofAdd z)) (funext fun i => congrArg x (finSumFinEquiv.apply_symm_apply i))

end WeilPairingMatrixTransport

open WeilPairingMatrixTransport MainClauses.AbelianCuspForms.WeilPairingPoints in
theorem formMove (ℓ : ℕ) [Fact ℓ.Prime] (h₁ : WeilPairingValuePasses) (_h₂ : HomomorphismMatrix ℓ) : LFormMove ℓ := by
  intro g R O k k' _ _ _ _ _ _ _ 𝒳 𝓛 φ h h' ψ ψ' F F' S S' ζ Ψ hc h𝓛 hh hℓ e e' hm hf
  subst e e'
  refine ⟨hf.1, fun m c a b ha hb hn => ?_⟩
  obtain ⟨x, hx, ex, ex'⟩ := hm ((((ℓ : ℚ_[ℓ]) ^ m)⁻¹ • a) ∘ finSumFinEquiv)
  obtain ⟨y, hy, ey, ey'⟩ := hm ((((ℓ : ℚ_[ℓ]) ^ m)⁻¹ • b) ∘ finSumFinEquiv)
  rw [cpt_comp] at ex ex' ey ey'
  let x₀ : specAlongRingHom φ ⟶ 𝒳.X := Over.homMk x hx
  let y₀ : specAlongRingHom φ ⟶ 𝒳.X := Over.homMk y hy
  obtain ⟨d, hd⟩ := h₁ R O 𝒳 𝓛 φ (ℓ ^ m) x₀ y₀ hc h𝓛 (WeilPairingMatrixTransport.pow_eq_one hh F x₀ _ ex (p_torsion S ha m))
    (WeilPairingMatrixTransport.pow_eq_one hh F y₀ _ ey (p_torsion S hb m))
  obtain ⟨hA, hl, -, -⟩ := MainClauses.AbelianCuspForms.to_bundle.1 k F.B
  have hu := RiemannForm.existsUnique_isLevelPairingValue k F.B.X.hom (law F.B.X) hl hA (F.pull 𝓛) (h𝓛.pullback _) (ℓ ^ m)
    (by rw [Nat.cast_pow]; exact pow_ne_zero _ hℓ) (pt hl _) (pt hl _) ((nsmul_pt hl _ _).2 (p_torsion S ha m)) ((nsmul_pt hl _ _).2 (p_torsion S hb m))
  have e₁ : h d = h (ζ m) ^ c := hu.unique (hd k h _ F _ _ rfl ex ey) (hf.2 m c a b ha hb hn)
  have e₂ : d = ζ m ^ c := hh (e₁.trans (map_pow h _ _).symm)
  have h₃ := hd k' h' _ F' _ _ rfl ex' ey'
  rw [e₂, map_pow] at h₃
  exact h₃

end AbelianMotives.ClassicalResults₂.VersalFamily
