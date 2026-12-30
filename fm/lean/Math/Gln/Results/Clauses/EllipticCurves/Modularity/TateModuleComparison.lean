import Gln.Results.Clauses.EllipticCurves.Modularity.Steps
import Gln.Reciprocity.FontaineMazur.EllipticCurves.TateModule
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.UnramifiedAwayFromEll

set_option autoImplicit false

open NumberField Matrix
open scoped Classical

namespace MainClauses.ArithmeticGeometry.Elliptic

open FontaineMazurTheory.Elliptic

section

variable {ℓ : ℕ} [Fact ℓ.Prime] {M : Type} [AddCommGroup M] {b : ℕ → (Fin 2 → ℤ_[ℓ]) →+ M} (h : FontaineMazurTheory.Inputs.IsTateBasis b)
include h

theorem basis_expand (n : ℕ) (v : Fin 2 → ℤ_[ℓ]) : b n v = ∑ i, ((v i).toZModPow n).val • b n (Pi.single i 1) := by
  conv_lhs => rw [pi_eq_sum_univ' v, map_sum]
  exact Finset.sum_congr rfl fun i _ => h.map_smul n _ _

theorem basis_bas (onto : ∀ n x, ℓ ^ n • x = 0 → ∃ v, b n v = x) : EllipticTateModule.Bas ℓ fun n i => b n (Pi.single i 1) where
  zero i := by simpa using h.torsion 0 (Pi.single i 1)
  succ n i := h.succ n _
  span n x hx := by
    obtain ⟨v, rfl⟩ := onto n x hx
    exact ⟨fun i => ((v i).toZModPow n).val, (basis_expand h n v).trans (Finset.sum_congr rfl fun i _ => (natCast_zsmul _ _).symm)⟩
  free n c zero i := by
    have eq : b n (fun i => (c i : ℤ_[ℓ])) = ∑ i, c i • b n (Pi.single i 1) := by
      conv_lhs => rw [pi_eq_sum_univ' fun i => (c i : ℤ_[ℓ]), map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [Int.cast_smul_eq_zsmul, map_zsmul]
    have := (h.eq_zero n _).1 (eq.trans zero) i
    rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at this
    exact_mod_cast this

end

theorem act_eq {k : CharactersWithLocalConditions.Fld} (W : WeierstrassCurve k) (g : Gal(CharactersWithLocalConditions.Qb/k)) (P : Map.Pt W CharactersWithLocalConditions.Qb) :
    EllipticTateModule.act (W.map (algebraMap k CharactersWithLocalConditions.Qb)) (g.restrictScalars ℚ) P = Map.ptMap W (g : CharactersWithLocalConditions.Qb →ₐ[k] CharactersWithLocalConditions.Qb) P := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · exact dite_eq_left ((W.toAffine.baseChange_nonsingular (g : CharactersWithLocalConditions.Qb →ₐ[k] CharactersWithLocalConditions.Qb).injective x y).2 h)

theorem st_bridge : St_bridge := by
  intro k _ W _ ℓ _ c ρ ⟨b, hb, act⟩
  have inj := Map.ptMap_injective (W := W) (c.symm : AlgebraicClosure k →ₐ[k] CharactersWithLocalConditions.Qb)
  have back (P : Map.Pt W CharactersWithLocalConditions.Qb) :
      Map.ptMap W (c.symm : AlgebraicClosure k →ₐ[k] CharactersWithLocalConditions.Qb) (Map.ptMap W (c : CharactersWithLocalConditions.Qb →ₐ[k] AlgebraicClosure k) P) = P := by
    rw [Map.ptMap_ptMap, AlgEquiv.symm_comp]
    cases P <;> rfl
  have ext (g : Gal(CharactersWithLocalConditions.Qb/k)) := (AlgEquiv.restrictScalars_injective ℚ).extend_apply
    (fun g : Gal(CharactersWithLocalConditions.Qb/k) => ρ.toHomUnits (c.autCongr g)) (fun _ => 1) g
  refine ⟨_, Function.extend (AlgEquiv.restrictScalars ℚ) (fun g : Gal(CharactersWithLocalConditions.Qb/k) => ρ.toHomUnits (c.autCongr g)) (fun _ => 1),
    ⟨basis_bas (hb.map inj) fun n x hx => ?_, fun s mem n j => ?_⟩, fun g => ?_⟩
  · obtain ⟨v, hv⟩ := hb.exists_eq (card_torsion_pow ℓ W) (n := n) (x := Map.ptMap W (c : CharactersWithLocalConditions.Qb →ₐ[k] AlgebraicClosure k) x)
      ((map_nsmul _ _ _).symm.trans ((congrArg _ hx).trans (map_zero _)))
    exact ⟨v, (congrArg _ hv).trans (back x)⟩
  · obtain ⟨g, rfl⟩ := ReciprocityAllWeights.LocalGlobalCompatibility.exists_restrict mem
    rw [ext]
    refine (act_eq W g _).trans (.trans ?_ (basis_expand (hb.map inj) n fun i => ρ (c.autCongr g) i j))
    have one : (fun i => ρ (c.autCongr g) i j) = ρ (c.autCongr g) *ᵥ Pi.single j 1 := (mulVec_single_one _ j).symm
    rw [one, AddMonoidHom.comp_apply, ← act, Map.ptMap_ptMap]
    exact (Map.ptMap_ptMap _ _ (b n (Pi.single j 1))).trans
      (congrArg (Map.ptMap W · _) (AlgHom.ext fun x => (c.symm_apply_apply _).symm))
  · rw [ext]
    rfl

end MainClauses.ArithmeticGeometry.Elliptic
