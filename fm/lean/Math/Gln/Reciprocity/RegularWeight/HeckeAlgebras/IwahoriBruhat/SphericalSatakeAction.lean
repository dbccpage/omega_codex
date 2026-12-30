import Gln.Reciprocity.RegularWeight.AutomorphicForms.CohomologyVanishing.AboveDimension
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.IwahoriEigenvectors
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryAscent.SphericalLine
import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.CuspidalSupport
import Gln.Functoriality.SmallRank.PadicGroups.Iwahori.Decomposition
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace MinusculeUnramifiedEigenvalue
theorem prod_succ {M : Type} [CommMonoid M] {N : ℕ} (f : Fin N → M) (b : Fin N) :
    (∏ i : Fin N, if (i : ℕ) < b + 1 then f i else 1) = (∏ i : Fin N, if (i : ℕ) < b then f i else 1) * f b := by
  rw [← Finset.prod_filter, ← Finset.prod_filter]
  have : Finset.univ.filter (fun i : Fin N => (i : ℕ) < b + 1) = insert b (Finset.univ.filter fun i : Fin N => (i : ℕ) < b) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    rw [Fin.ext_iff]; omega
  rw [this, Finset.prod_insert (by simp), mul_comm]
theorem sum_succ {M : Type} [AddCommMonoid M] {N : ℕ} (f : Fin N → M) (b : Fin N) :
    (∑ i : Fin N, if (i : ℕ) < b + 1 then f i else 0) = (∑ i : Fin N, if (i : ℕ) < b then f i else 0) + f b := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  have : Finset.univ.filter (fun i : Fin N => (i : ℕ) < b + 1) = insert b (Finset.univ.filter fun i : Fin N => (i : ℕ) < b) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    rw [Fin.ext_iff]; omega
  rw [this, Finset.sum_insert (by simp), add_comm]
theorem triN (b : ℕ) : (b + 1) * (b + 1 - 1) / 2 = b * (b - 1) / 2 + b := by
  rw [← Finset.sum_range_id, ← Finset.sum_range_id, Finset.sum_range_succ]
variable {E : Type} [Field E] [NumberField E] {N : ℕ}
theorem uEigenvalue_fundamentalCoweight (w : Pl E) (α : Fin N → ℂ) (k : ℕ) : NonPolarizableAndCovers.refinementEigenvalue w α (NonPolarizableAndCovers.fundamentalCoweight N k) =
    (SymplecticTransfer.qv w : ℂ) ^ (∑ i : Fin N, if (i : ℕ) < k then AutomorphicRepresentationsGL.rhoB N i else 0) * ∏ i : Fin N, if (i : ℕ) < k then α i else 1 := by
  unfold NonPolarizableAndCovers.refinementEigenvalue NonPolarizableAndCovers.fundamentalCoweight
  congr 1
  · congr 1; refine Finset.sum_congr rfl fun i _ => ?_; split_ifs <;> simp
  · refine Finset.prod_congr rfl fun i _ => ?_; split_ifs <;> simp
theorem lam_eq (w : Pl E) (α lam : Fin N → ℂ) (hα : ∀ i, α i ≠ 0)
    (H : ∀ k ≤ N, (((SymplecticTransfer.qv w : ℂ) ^ (k * (k - 1) / 2))⁻¹ * ∏ i : Fin N, if (i : ℕ) < k then lam i else 1) =
      NonPolarizableAndCovers.refinementEigenvalue w α (NonPolarizableAndCovers.fundamentalCoweight N k)) (b : Fin N) :
    lam b = (SymplecticTransfer.qv w : ℂ) ^ (((N : ℂ) - 1) / 2) * α b := by
  have hq : (SymplecticTransfer.qv w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (SymplecticTransfer.residueCard_pos₃ w).ne'
  set q : ℂ := (SymplecticTransfer.qv w : ℂ)
  have h1 := H (b + 1) b.2
  have h0 := H b b.2.le
  rw [uEigenvalue_fundamentalCoweight] at h0 h1
  rw [prod_succ, prod_succ, sum_succ, triN, pow_add, Complex.cpow_add _ _ hq] at h1
  set P := ∏ i : Fin N, if (i : ℕ) < b then lam i else 1
  set A := ∏ i : Fin N, if (i : ℕ) < b then α i else 1
  set s := ∑ i : Fin N, if (i : ℕ) < b then AutomorphicRepresentationsGL.rhoB N i else 0
  have hA : A ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => by split_ifs <;> simp [hα]
  have hX : q ^ s * A ≠ 0 := mul_ne_zero (by rw [Ne, Complex.cpow_eq_zero_iff]; tauto) hA
  change _ = q ^ s * A at h0
  have key : (q ^ (b : ℕ))⁻¹ * lam b = q ^ AutomorphicRepresentationsGL.rhoB N b * α b := by
    apply mul_left_cancel₀ hX
    have e : (q ^ ((b : ℕ) * ((b : ℕ) - 1) / 2) * q ^ (b : ℕ))⁻¹ * (P * lam b) =
        ((q ^ ((b : ℕ) * ((b : ℕ) - 1) / 2))⁻¹ * P) * ((q ^ (b : ℕ))⁻¹ * lam b) := by rw [mul_inv]; ring
    rw [e, h0] at h1; rw [h1]; ring
  have hb : q ^ (b : ℕ) ≠ 0 := pow_ne_zero _ hq
  calc lam b = q ^ (b : ℕ) * ((q ^ (b : ℕ))⁻¹ * lam b) := by field_simp
    _ = q ^ ((b : ℕ) : ℂ) * (q ^ AutomorphicRepresentationsGL.rhoB N b * α b) := by rw [key, Complex.cpow_natCast]
    _ = _ := by rw [← mul_assoc, ← Complex.cpow_add _ _ hq]; congr 2; unfold AutomorphicRepresentationsGL.rhoB; ring
end MinusculeUnramifiedEigenvalue
end IntegralDuality
namespace IntegralDuality
namespace SphericalSatakeAction
open GroupAlgebraCommonEigenvector MinusculeUnramifiedEigenvalue
variable {G : Type} [Group G] {ρ : Rp G}
def groupAlgebraActionLinear (ρ : Rp G) (x : MonoidAlgebra ℚ G) : ρ.Y →ₗ[ℂ] ρ.Y where
  toFun := groupAlgebraAction ρ x
  map_add' := act_addr x
  map_smul' c y := groupAlgebraAction_smul_right x c y
theorem op_comm {J : Subgroup G} {T : Type} [CommRing T] [Algebra ℚ T] (a : (ArithmeticGroupCohomology.Level.triv ℚ J).Act T)
    {u : ρ.Y} (hu : ∀ k ∈ J, ρ.π k u = u) (s t : T) :
    groupAlgebraAction ρ (a.op s) (groupAlgebraAction ρ (a.op t) u) = groupAlgebraAction ρ (a.op t) (groupAlgebraAction ρ (a.op s) u) := by
  rw [← act_mul, ← act_mul, ← act_congr J (a.mul s t) hu, ← act_congr J (a.mul t s) hu, mul_comm]
theorem main (hL : NonPolarizableAndCovers.IwahoriRefinements) (hC : Classicality.SphericalHeckeProperties.SymmetricFunctionsCentralModIdeal) (hK : Classicality.SphericalHeckeProperties.CentralMemSphericalIdealizer) : Classicality.SphericalHeckeProperties.SphericalHeckeActsBySatake := by
  intro L _ v N a hA i hi ρ hg hsph y hy
  set z := a.op (MvPolynomial.rename Sum.inl (MvPolynomial.esymm (Fin N) ℚ i))
  change groupAlgebraAction ρ z y = _
  have hyI : ∀ k ∈ AutomorphicRepresentationsGL.Iw v N, ρ.π k y = y := fun k hk => hy k (SimpleTraceFormula.Iw.I_le hk)
  by_cases y0 : y = 0
  · subst y0; rw [act_zeror, smul_zero]
  by_cases i0 : i = 0
  · subst i0
    have e := a.alg 1
    rw [map_one, map_one] at e
    simp only [z, MvPolynomial.esymm_zero, map_one, Multiset.esymm, Multiset.powersetCard_zero_left,
      Multiset.map_singleton, Multiset.prod_zero, Multiset.sum_singleton, one_smul]
    rw [act_congr _ e hyI, act_one]
  have hN : 0 < N := by omega
  have hzK : z ∈ (ArithmeticGroupCohomology.Level.triv ℚ (SymplecticTransfer.IntegralGLSubgroup v (Fin N))).hecke := hK L v N z (a.mem _) (hC L v N a hA i hi)
  obtain ⟨c, hc⟩ := UnitaryBaseChange.UQ.sph_line ρ hg y (groupAlgebraAction ρ z y) y0 hy (act_fix _ hzK hy)
  rw [hc]
  let V : Submodule ℂ ρ.Y := UnitaryBaseChange.fx ρ (AutomorphicRepresentationsGL.Iw v N) ⊓ LinearMap.ker (groupAlgebraActionLinear ρ z - c • LinearMap.id)
  have memV : ∀ u, u ∈ V ↔ (∀ k ∈ AutomorphicRepresentationsGL.Iw v N, ρ.π k u = u) ∧ groupAlgebraAction ρ z u = c • u := fun u => by
    simp only [V, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, sub_eq_zero, Representation.mem_invariants]
    exact and_congr ⟨fun h k hk => h ⟨k, hk⟩, fun h k => h k.1 k.2⟩ Iff.rfl
  obtain ⟨W, fW, hW⟩ := ((LocalHarmonicAnalysis.Jac.glD v (Fin N)).irr_adm hg.1 hg.2).2 (AutomorphicRepresentationsGL.Iw v N) SimpleTraceFormula.Iw.I_open
  have fV : FiniteDimensional ℂ V := Submodule.finiteDimensional_of_le (fun u hu => hW u ((memV u).1 hu).1)
  have yV : y ∈ V := (memV y).2 ⟨hyI, hc⟩
  have V0 : V ≠ ⊥ := fun e => y0 (by rw [e] at yV; simpa using yV)
  obtain ⟨u, uV, u0, hu⟩ := common_ev (fun j => groupAlgebraActionLinear ρ (a.op (MvPolynomial.X j))) Finset.univ V fV V0
    (fun j u hu => (memV _).2 ⟨act_fix _ (a.mem _) ((memV u).1 hu).1, by
      show groupAlgebraAction ρ z (groupAlgebraAction ρ _ u) = c • groupAlgebraAction ρ _ u
      rw [op_comm a ((memV u).1 hu).1, ((memV u).1 hu).2]; exact groupAlgebraAction_smul_right _ _ _⟩)
    (fun j j' u hu => op_comm a ((memV u).1 hu).1 _ _)
  choose μ hμ using fun j => hu j (Finset.mem_univ j)
  have uI := ((memV u).1 uV).1
  have hp := act_poly a uI μ hμ
  set lam : Fin N → ℂ := fun b => μ (Sum.inl b)
  have hqne : (SymplecticTransfer.qv v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (SymplecticTransfer.residueCard_pos₃ v).ne'
  have hU : ∀ k ≤ N, UnitaryBaseChange.hk ρ (AutomorphicRepresentationsGL.Iw v N) (SymplecticTransfer.tμ N v (NonPolarizableAndCovers.fundamentalCoweight N k)) u =
      (((SymplecticTransfer.qv v : ℂ) ^ (k * (k - 1) / 2))⁻¹ * ∏ b : Fin N, if (b : ℕ) < k then lam b else 1) • u := by
    intro k hk
    have e := act_congr _ (hA.2 k hk) uI
    rw [hp, act_smul, act_dbl] at e
    have e2 : MvPolynomial.aeval μ (∏ b : Fin N, if (b : ℕ) < k then
        (MvPolynomial.X (Sum.inl b) : MvPolynomial (Fin N ⊕ Fin N) ℚ) else 1) =
        ∏ b : Fin N, if (b : ℕ) < k then lam b else 1 := by
      rw [map_prod]; exact Finset.prod_congr rfl fun b _ => by split_ifs <;> simp [lam]
    have hQ : (((Ideal.absNorm v.asIdeal : ℚ) ^ (k * (k - 1) / 2) : ℚ) : ℂ) = (SymplecticTransfer.qv v : ℂ) ^ (k * (k - 1) / 2) := by
      simp [SymplecticTransfer.qv]
    rw [e2, hQ] at e
    change _ = _ • UnitaryBaseChange.hk ρ (AutomorphicRepresentationsGL.Iw v N) (SymplecticTransfer.tμ N v (NonPolarizableAndCovers.fundamentalCoweight N k)) u at e
    rw [mul_smul, e, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hqne), one_smul]
  obtain ⟨α, hα, hcα⟩ := (hL L v N ρ hN hg).2.1 u (Submodule.mem_inf.1 uV).1 u0 _ hU
  have hlam : ∀ b, lam b = (SymplecticTransfer.qv v : ℂ) ^ (((N : ℂ) - 1) / 2) * α b :=
    lam_eq v α lam hα.1 fun k hk => hcα k hk
  have hsat := ((hL L v N ρ hN hg).2.2 α hα).2.1 hsph
  have hz := ((memV u).1 uV).2
  rw [hp, MvPolynomial.aeval_rename, MvPolynomial.aeval_esymm_eq_multiset_esymm] at hz
  rw [← smul_left_injective ℂ u0 hz, hsat, Multiset.map_map]
  congr 3
  funext b
  exact hlam b
end SphericalSatakeAction
end IntegralDuality
namespace Classicality
namespace SphericalHeckeProperties
theorem hkSph_holds (hL : NonPolarizableAndCovers.IwahoriRefinements) (hC : SymmetricFunctionsCentralModIdeal) (hK : CentralMemSphericalIdealizer) : SphericalHeckeActsBySatake := IntegralDuality.SphericalSatakeAction.main hL hC hK
end SphericalHeckeProperties
end Classicality
end
