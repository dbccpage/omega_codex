import Gln.Reciprocity.AllWeights.GaloisRepresentations.AutomorphicToGalois.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.ArchimedeanWeights
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.UnitaryTwists

open NumberField Matrix
open scoped Classical
set_option backward.isDefEq.respectTransparency false

namespace ReciprocityAllWeights.GaloisAwayFromEll

section

open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.GaloisRepresentationBasics SymmetricPowerDeduction.Loc

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem archimedeanParameter_twist_abs (π : Cusp K (Fin n)) (z : ℂ) (τ : K →+* ℂ) : (π.twAbs z).parameterAtEmbedding τ = (π.parameterAtEmbedding τ).map fun a => (a.1, a.2 + z) := by
  obtain ⟨χ, hχ⟩ := (LocalCoefficients.habs K).1 z
  rw [show π.twAbs z = π.tw χ by simp only [Cusp.twAbs, Cusp.tw, hχ]]
  have hR (w : RP K) (y : ℝˣ) : (χ.χ (adelicDet (jR w (GeneralLinearGroup.scalar (Fin 1) y))) : ℂ) = chR false.toNat z y := by
    rw [hχ, show abI (adelicDet (jR w (GeneralLinearGroup.scalar (Fin 1) y))) = |(y : ℝ)| by
      simp [ideleNorm_eq_prod, adelicDet, jR, finiteIdelicNorm_one, Pi.mulSingle_apply, apply_ite, apply_ite Units.val]]
    simp [chR]
  have hC (w : CP K) (y : ℂˣ) : (χ.χ (adelicDet (jC w (GeneralLinearGroup.scalar (Fin 1) y))) : ℂ) = chC 0 z y := by
    rw [hχ, show abI (adelicDet (jC w (GeneralLinearGroup.scalar (Fin 1) y))) = ‖(y : ℂ)‖ ^ 2 by
      simp [ideleNorm_eq_prod, adelicDet, jC, finiteIdelicNorm_one, Pi.mulSingle_apply, apply_ite, apply_ite Units.val]]
    rw [chC, zpow_zero, one_mul, Complex.ofReal_pow, ← Complex.cpow_natCast,
      ← Complex.cpow_mul _ (by simp [Complex.log_im, Complex.arg_ofReal_of_nonneg, Real.pi_pos])
        (by simp [Complex.log_im, Complex.arg_ofReal_of_nonneg, Real.pi_pos.le])]
    rfl
  have C := fun w => ((LocalCoefficients.locInf K n π).2 w).2.2.1 χ 0 z (hC w)
  rcases emb_cases τ with h | ⟨w, rfl | rfl⟩
  · rw [embeddingParam_real _ h, embeddingParam_real _ h, ((LocalCoefficients.locInf K n π).1 _).2.2.2.1 χ false z.im z.re (by simpa only [Complex.re_add_im] using hR ⟨_, h⟩), restrict_tensor_param]
    simp
  · simp [embeddingParam_complex, C]
  · simp [embeddingParam_conj_complex, C]

theorem card_archimedeanParameter (π : Cusp K (Fin n)) (τ : K →+* ℂ) : (π.parameterAtEmbedding τ).card = n := by
  have C : ∀ w, (π.parC w).card = n := fun w => by
    obtain ⟨a, -, e, -⟩ := (((LocalCoefficients.locInf K n π).2 w).1 _).2 rfl
    simp [e]
  rcases emb_cases τ with h | ⟨w, rfl | rfl⟩
  · rw [embeddingParam_real _ h]; exact res_card ((((LocalCoefficients.locInf K n π).1 _).1 _).2 rfl)
  · simp [embeddingParam_complex, C]
  · simp [embeddingParam_conj_complex, C]

end

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {r : ℕ} {P : AutomorphicRepresentationsGL.Cusp F (Fin r)}

theorem infinitesimalCharacter_eq_of_archimedeanParameter (e : F →+* ℂ) : P.inf e = AutomorphicRepresentationsGL.pz (P.parameterAtEmbedding e) := AutomorphicRepresentationsGL.GaloisRepresentationBasics.inf_eq P e

theorem inf_twAbs (_pos : 0 < r) (z : ℂ) (e : F →+* ℂ) : (P.twAbs z).inf e = (P.inf e).map (· + z) := by
  rw [infinitesimalCharacter_eq_of_archimedeanParameter, infinitesimalCharacter_eq_of_archimedeanParameter, archimedeanParameter_twist_abs, AutomorphicRepresentationsGL.pz, AutomorphicRepresentationsGL.pz, Multiset.map_map, Multiset.map_map]
  exact Multiset.map_congr rfl fun a _ => add_right_comm _ _ _

theorem inf_ne_zero (pos : 0 < r) (e : F →+* ℂ) : P.inf e ≠ 0 :=
  Multiset.card_pos.1 (by rwa [infinitesimalCharacter_eq_of_archimedeanParameter, AutomorphicRepresentationsGL.pz, Multiset.card_map, card_archimedeanParameter])

theorem exists_unitary (pos : 0 < r) (P : AutomorphicRepresentationsGL.Cusp F (Fin r)) : ∃ (π : AutomorphicRepresentationsGL.Cusp F (Fin r)) (x : ℝ), π.Unitary ∧ P = π.twAbs x :=
  let ⟨x, π, h⟩ := BaseChangeAndInduction.CuspFormLocalComponents₂.exists_unitary_twAbs P pos
  ⟨π, x, h⟩

end ReciprocityAllWeights.GaloisAwayFromEll
