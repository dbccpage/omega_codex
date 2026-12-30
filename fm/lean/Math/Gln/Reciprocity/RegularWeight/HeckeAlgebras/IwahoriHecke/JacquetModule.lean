import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriCongruence.Statement
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.CuspidalSupport
import Gln.Functoriality.SmallRank.AutomorphicForms.CohomologyGL2.Statements
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.SmallIwahoriLevels
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.LocalFieldParahorics
section
open scoped Matrix Classical NumberField
open AutomorphicComparison (Rp GLv)
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.IwahoriOperatorsJacquetModule
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] {w : IsDedekindDomain.HeightOneSpectrum (𝓞 E)} {N : ℕ}

theorem antitone_fundamentalCoweight₂ (N k : ℕ) : Antitone (NonPolarizableAndCovers.fundamentalCoweight N k) := fun i j hij => by
  have := Fin.le_iff_val_le_val.1 hij
  simp only [NonPolarizableAndCovers.fundamentalCoweight]; split_ifs <;> omega

theorem isUniformiser_chosen_uniformiser : TameTaylorWilesSystems.Unif (SymplecticTransfer.unif w) := by
  have h0 : Valued.v ((SymplecticTransfer.unif w : (TameTaylorWilesSystems.Fv w)ˣ) : TameTaylorWilesSystems.Fv w) ≠ 0 := by simp
  obtain ⟨k, hk⟩ : ∃ k : ℤ, Valued.v ((SymplecticTransfer.unif w : (TameTaylorWilesSystems.Fv w)ˣ) : TameTaylorWilesSystems.Fv w) = WithZero.exp k :=
    ⟨_, (WithZero.exp_log h0).symm⟩
  have e := (SymplecticTransfer.norm_of_val w hk).symm.trans (SymplecticTransfer.norm_unif w)
  rw [← _root_.zpow_neg_one] at e
  rw [TameTaylorWilesSystems.Unif, hk, zpow_right_injective₀ (SymplecticTransfer.residueCard_pos₃ w) (SymplecticTransfer.one_lt_residueCard₇ w).ne' e]

theorem iwahori_local_le_iwahori : TameTaylorWilesSystems.IwahoriSubgroup₃ w N ≤ AutomorphicRepresentationsGL.Iw w N := TameTaylorWilesSystems.A2.iwahoriSubgroup_le_iwahoriSubgroup

theorem iwahori_le_iwahori_local : AutomorphicRepresentationsGL.Iw w N ≤ TameTaylorWilesSystems.IwahoriSubgroup₃ w N := by
  refine (Subgroup.closure_le _).2 fun g hg => ?_
  have h := SymplecticTransfer.mem_integralGLSubgroup.1 hg.1
  exact ((TameTaylorWilesSystems.finIdx E w N (fun i => i.val) (fun i => i.val) 1).2.1 g).2
    ⟨fun i j => ⟨(TameTaylorWilesSystems.UnitaryFormTowers.norm_le_one_iff_valued_le_one₃ _).1 (h.1 i j), (TameTaylorWilesSystems.UnitaryFormTowers.norm_le_one_iff_valued_le_one₃ _).1 (h.2 i j)⟩,
      fun i j hij => (TameTaylorWilesSystems.UnitaryFormTowers.norm_lt_one_iff_valued_lt_one₂ _).1 (hg.2 i j hij)⟩

theorem iwahori_local_eq_iwahori : TameTaylorWilesSystems.IwahoriSubgroup₃ w N = AutomorphicRepresentationsGL.Iw w N := le_antisymm iwahori_local_le_iwahori iwahori_le_iwahori_local

theorem diagonalPowerOnSet_eq_fundamentalCoweight (j : ℕ) : TameTaylorWilesSystems.diagonalPowerOnSet (SymplecticTransfer.unif w) (TameTaylorWilesSystems.firstS N j) = SymplecticTransfer.tμ N w (NonPolarizableAndCovers.fundamentalCoweight N j) := by
  ext a b
  simp [TameTaylorWilesSystems.diagonalPowerOnSet, TameTaylorWilesSystems.uniformiserDiagonal₂, SymplecticTransfer.tμ, SymplecticTransfer.dg, TameTaylorWilesSystems.firstS, NonPolarizableAndCovers.fundamentalCoweight, Matrix.diagonal_apply]

theorem borelCharacter_trivial_eq_one : TameTaylorWilesSystems.chB w (fun i : Fin N => i.val) (fun (_ : Fin N) (_ : TameTaylorWilesSystems.Fv w) => (1 : ℂ)) = 1 := by
  funext g; simp [TameTaylorWilesSystems.chB]

theorem mem_iso {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (TameTaylorWilesSystems.Gv w N) V) (U : Subgroup (TameTaylorWilesSystems.Gv w N))
    (y : V) : y ∈ TameTaylorWilesSystems.Iso π U 1 ↔ ∀ u ∈ U, π u y = y := by
  simp [TameTaylorWilesSystems.Iso, Submodule.mem_iInf, sub_eq_zero]

theorem qv_cast_ne_zero : (SymplecticTransfer.qv w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (SymplecticTransfer.residueCard_pos₃ w).ne'

theorem fundamentalCoweight_succ_apply {j : ℕ} (h : j < N) (i : Fin N) :
    NonPolarizableAndCovers.fundamentalCoweight N (j + 1) i = NonPolarizableAndCovers.fundamentalCoweight N j i + if i = ⟨j, h⟩ then 1 else 0 := by
  simp only [NonPolarizableAndCovers.fundamentalCoweight, Fin.ext_iff]; split_ifs <;> omega

theorem uEigenvalue_ne_zero_of_refinement_ne_zero {α : Fin N → ℂ} (hα : ∀ i, α i ≠ 0) (a : Fin N → ℤ) : NonPolarizableAndCovers.refinementEigenvalue w α a ≠ 0 := by
  refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hα i))
  rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => qv_cast_ne_zero h.1

theorem uEigenvalue_fundamentalCoweight_succ {α : Fin N → ℂ} (hα : ∀ i, α i ≠ 0) {j : ℕ} (h : j < N) :
    NonPolarizableAndCovers.refinementEigenvalue w α (NonPolarizableAndCovers.fundamentalCoweight N (j + 1)) = NonPolarizableAndCovers.refinementEigenvalue w α (NonPolarizableAndCovers.fundamentalCoweight N j) * ((SymplecticTransfer.qv w : ℂ) ^ AutomorphicRepresentationsGL.rhoB N ⟨j, h⟩ * α ⟨j, h⟩) := by
  have hs : ∑ i, AutomorphicRepresentationsGL.rhoB N i * ((NonPolarizableAndCovers.fundamentalCoweight N (j + 1) i : ℤ) : ℂ) =
      ∑ i, AutomorphicRepresentationsGL.rhoB N i * ((NonPolarizableAndCovers.fundamentalCoweight N j i : ℤ) : ℂ) + AutomorphicRepresentationsGL.rhoB N ⟨j, h⟩ := by
    simp only [fundamentalCoweight_succ_apply h, Int.cast_add, mul_add, Finset.sum_add_distrib]
    congr 1
    simp [apply_ite]
  have hp : ∏ i, α i ^ NonPolarizableAndCovers.fundamentalCoweight N (j + 1) i = (∏ i, α i ^ NonPolarizableAndCovers.fundamentalCoweight N j i) * α ⟨j, h⟩ := by
    simp only [fundamentalCoweight_succ_apply h, zpow_add₀ (hα _), Finset.prod_mul_distrib]
    congr 1
    simp [apply_ite]
  rw [NonPolarizableAndCovers.refinementEigenvalue, NonPolarizableAndCovers.refinementEigenvalue, hs, hp, Complex.cpow_add _ _ qv_cast_ne_zero]; ring

end EichlerShimuraIwahori.IwahoriOperatorsJacquetModule
end
end
section
open scoped Matrix Classical NumberField
open AutomorphicComparison (Rp GLv)
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.CuspidalSupportIwahoriEigenvector
open EichlerShimuraIwahori.IwahoriOperatorsJacquetModule
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] {w : IsDedekindDomain.HeightOneSpectrum (𝓞 E)} {N : ℕ}

theorem val_eq {α : Fin N → ℂ} (hα : ∀ i, α i ≠ 0) (i : Fin N) {c : ℂ}
    (h : c * (Ideal.absNorm w.asIdeal : ℂ) ^ (((N : ℂ) - 1) / 2) =
      (Ideal.absNorm w.asIdeal : ℂ) ^ i.val * NonPolarizableAndCovers.refinementEigenvalue w α (NonPolarizableAndCovers.fundamentalCoweight N (i.val + 1)) / NonPolarizableAndCovers.refinementEigenvalue w α (NonPolarizableAndCovers.fundamentalCoweight N i.val)) :
    c = α i := by
  have hq : (Ideal.absNorm w.asIdeal : ℂ) = (SymplecticTransfer.qv w : ℂ) := by simp [SymplecticTransfer.qv]
  rw [uEigenvalue_fundamentalCoweight_succ hα i.2, hq] at h
  have u0 := uEigenvalue_ne_zero_of_refinement_ne_zero (w := w) hα (NonPolarizableAndCovers.fundamentalCoweight N i.val)
  have e : (SymplecticTransfer.qv w : ℂ) ^ i.val * (SymplecticTransfer.qv w : ℂ) ^ AutomorphicRepresentationsGL.rhoB N ⟨i.val, i.2⟩ = (SymplecticTransfer.qv w : ℂ) ^ (((N : ℂ) - 1) / 2) := by
    rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ qv_cast_ne_zero, AutomorphicRepresentationsGL.rhoB]; congr 1; ring
  have e2 : (SymplecticTransfer.qv w : ℂ) ^ i.val * (NonPolarizableAndCovers.refinementEigenvalue w α (NonPolarizableAndCovers.fundamentalCoweight N i.val) * ((SymplecticTransfer.qv w : ℂ) ^ AutomorphicRepresentationsGL.rhoB N ⟨i.val, i.2⟩ * α ⟨i.val, i.2⟩)) /
      NonPolarizableAndCovers.refinementEigenvalue w α (NonPolarizableAndCovers.fundamentalCoweight N i.val) = (SymplecticTransfer.qv w : ℂ) ^ (((N : ℂ) - 1) / 2) * α i := by
    rw [← e]; field_simp
  rw [e2] at h
  have c0 : (SymplecticTransfer.qv w : ℂ) ^ (((N : ℂ) - 1) / 2) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => qv_cast_ne_zero h.1
  exact mul_right_cancel₀ c0 (h.trans (mul_comm _ _))

theorem isTameChar_one₂ : TameTaylorWilesSystems.IsTameChar w (fun _ : TameTaylorWilesSystems.Fv w => (1 : ℂ)) := ⟨rfl, fun _ _ _ _ => (mul_one 1).symm, fun _ _ => rfl⟩

theorem cuspidalSupport_of_iwahori_refinement (σ : Rp (GLv (Fin N) w)) (g : σ.Good) {α : Fin N → ℂ} (hα : ∀ i, α i ≠ 0) (y : σ.Y) (y0 : y ≠ 0)
    (hy : ∀ k ∈ AutomorphicRepresentationsGL.Iw w N, σ.π k y = y)
    (hu : ∀ j ≤ N, UnitaryBaseChange.hk σ (AutomorphicRepresentationsGL.Iw w N) (SymplecticTransfer.tμ N w (NonPolarizableAndCovers.fundamentalCoweight N j)) y = NonPolarizableAndCovers.refinementEigenvalue w α (NonPolarizableAndCovers.fundamentalCoweight N j) • y) :
    ∃ ξ : Fin N → BaseChangeAndInduction.Chr (WeilDeligneTheory.ptV E w), LocalHarmonicAnalysis.LinkedSegments.supp (LocalHarmonicAnalysis.LinkedSegments.cl (x := WeilDeligneTheory.ptV E w) σ) =
      Finset.univ.val.map (fun i => BaseChangeAndInduction.ch (ξ i)) ∧ (∀ i, (ξ i (SymplecticTransfer.unif w) : ℂ) = α i) ∧
      ∀ i (t : (WeilDeligneTheory.ptV E w).Kˣ), Valued.v (t : (WeilDeligneTheory.ptV E w).K) = 1 → (ξ i t : ℂ) = 1 := by
  have hy' : ∀ k ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ w N, σ.π k y = y := fun k hk => hy k (iwahori_local_eq_iwahori (w := w) ▸ hk)
  have hI : y ∈ TameTaylorWilesSystems.Iso σ.π (TameTaylorWilesSystems.IwahoriSubgroup₃ w N) (TameTaylorWilesSystems.chB w (fun i : Fin N => i.val) (fun (_ : Fin N) (_ : TameTaylorWilesSystems.Fv w) => (1 : ℂ))) := by
    rw [borelCharacter_trivial_eq_one, mem_iso]; exact hy'
  have hU : ∀ j ≤ N, NonPolarizableAndCovers.refinementEigenvalue w α (NonPolarizableAndCovers.fundamentalCoweight N j) ≠ 0 ∧
      TameTaylorWilesSystems.hkR σ.π (TameTaylorWilesSystems.IwahoriSubgroup₃ w N) (TameTaylorWilesSystems.IwahoriSubgroup₃ w N) (TameTaylorWilesSystems.chB w (fun i : Fin N => i.val) (fun (_ : Fin N) (_ : TameTaylorWilesSystems.Fv w) => (1 : ℂ)))
        (TameTaylorWilesSystems.diagonalPowerOnSet (SymplecticTransfer.unif w) (TameTaylorWilesSystems.firstS N j)) y = NonPolarizableAndCovers.refinementEigenvalue w α (NonPolarizableAndCovers.fundamentalCoweight N j) • y := fun j hj => by
    refine ⟨uEigenvalue_ne_zero_of_refinement_ne_zero hα _, ?_⟩
    have := (TameTaylorWilesSystems.finIdx E w N (fun i => i.val) (fun i => i.val) (TameTaylorWilesSystems.diagonalPowerOnSet (SymplecticTransfer.unif w) (TameTaylorWilesSystems.firstS N j))).1
    rw [borelCharacter_trivial_eq_one, LocallySymmetricDeRham.HeckeIwahoriComparison.heckeOperator_eq_hk_of_fixed σ _ _ hy', iwahori_local_eq_iwahori, diagonalPowerOnSet_eq_fundamentalCoweight]
    exact hu j hj
  obtain ⟨ξ, -, hs, hu1, hv⟩ := TameTaylorWilesSystems.jac (WeilDeligneTheory.ptV E w) N σ (fun _ _ => 1) (SymplecticTransfer.unif w) (fun j => NonPolarizableAndCovers.refinementEigenvalue w α (NonPolarizableAndCovers.fundamentalCoweight N j)) g
    (fun _ => isTameChar_one₂) isUniformiser_chosen_uniformiser y hI y0 hU
  exact ⟨ξ, hs, fun i => val_eq hα i (hv i), hu1⟩

theorem supp_ev (σ : Rp (GLv (Fin N) w)) (g : σ.Good) {α : Fin N → ℂ} (hα : ∀ i, α i ≠ 0) (y : σ.Y) (y0 : y ≠ 0)
    (hy : ∀ k ∈ AutomorphicRepresentationsGL.Iw w N, σ.π k y = y)
    (hu : ∀ j ≤ N, UnitaryBaseChange.hk σ (AutomorphicRepresentationsGL.Iw w N) (SymplecticTransfer.tμ N w (NonPolarizableAndCovers.fundamentalCoweight N j)) y = NonPolarizableAndCovers.refinementEigenvalue w α (NonPolarizableAndCovers.fundamentalCoweight N j) • y) :
    ∃ ξ : Fin N → BaseChangeAndInduction.Chr (WeilDeligneTheory.ptV E w), LocalHarmonicAnalysis.LinkedSegments.supp (LocalHarmonicAnalysis.LinkedSegments.cl (x := WeilDeligneTheory.ptV E w) σ) =
      Finset.univ.val.map (fun i => BaseChangeAndInduction.ch (ξ i)) ∧ ∀ i, (ξ i (SymplecticTransfer.unif w) : ℂ) = α i :=
  let ⟨ξ, a, b, _⟩ := cuspidalSupport_of_iwahori_refinement σ g hα y y0 hy hu
  ⟨ξ, a, b⟩

end EichlerShimuraIwahori.CuspidalSupportIwahoriEigenvector
end
end
