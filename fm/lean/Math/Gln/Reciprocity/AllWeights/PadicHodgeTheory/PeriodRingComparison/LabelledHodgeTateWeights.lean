import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.TateTwistDefs
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodRingComparison.WeilDeligneStatement
import Gln.Reciprocity.FontaineMazur.Automorphy.HasseWeil.SerreGammaFactor.HodgeTate.Local
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.WittIdempotents

open Filter Topology Matrix

noncomputable section

namespace ReciprocityAllWeights.LocalGlobalCompatibility

open FontaineMazurTheory FontaineMazurTheory.Traces.Galois

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime] (R : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)) (e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ)

variable (F) in
def localGroup : Subgroup (PadicHodge.Γ ℓ) := (CharactersWithLocalConditions.Gal F).comap (PadicHodge.res e)

variable {R e}

theorem res_eq_local {g : PadicHodge.Γ ℓ} {s : Gal(CharactersWithLocalConditions.Qb/F)} (h : ∀ y, e (s y) = g (e y)) : PadicHodge.res e g = inclusion CharactersWithLocalConditions.Qb F s :=
  AlgEquiv.ext fun y => e.injective ((PadicHodge.res_spec e g y).trans (h y).symm)

theorem localRep_eq {g : PadicHodge.Γ ℓ} {s : Gal(CharactersWithLocalConditions.Qb/F)} (h : PadicHodge.res e g = inclusion CharactersWithLocalConditions.Qb F s) : localRep R e g = R s := by
  rw [localRep, h]
  exact (isOpenEmbedding_inclusion CharactersWithLocalConditions.Qb F).injective.extend_apply R 1 s

theorem mem_localGroup {g : PadicHodge.Γ ℓ} : g ∈ localGroup F e ↔ ∃ s, inclusion CharactersWithLocalConditions.Qb F s = PadicHodge.res e g :=
  ⟨fun h => mem_range_inclusion h, fun ⟨s, h⟩ => show PadicHodge.res e g ∈ CharactersWithLocalConditions.Gal F from h ▸ s.commutes⟩

theorem continuous_res : Continuous (PadicHodge.res e) := (DeRham.Kummer.continuous_decomposition e).congr fun g =>
  AlgEquiv.ext fun y => e.injective ((DeRham.Kummer.decomposition_apply e g y).trans (PadicHodge.res_spec e g y).symm)

theorem isOpen_localGroup : IsOpen (localGroup F e : Set (PadicHodge.Γ ℓ)) := F.fixingSubgroup_isOpen.preimage continuous_res

theorem isRepL_local (cont : Continuous R) : PadicHodge.IsRepL (localGroup F e) (localRep R e) := by
  refine ⟨isOpen_localGroup, fun a ha b hb => ?_, fun g hg => ContinuousAt.continuousWithinAt ?_⟩
  · obtain ⟨s, hs⟩ := mem_localGroup.1 ha
    obtain ⟨t, ht⟩ := mem_localGroup.1 hb
    rw [localRep_eq hs.symm, localRep_eq ht.symm, localRep_eq (s := s * t) (by rw [map_mul, map_mul, hs, ht]), map_mul]
  · obtain ⟨s, hs⟩ := mem_localGroup.1 hg
    have extended : ContinuousAt (Function.extend (inclusion CharactersWithLocalConditions.Qb F) R 1) (PadicHodge.res e g) := by
      rw [← hs, ← (isOpenEmbedding_inclusion CharactersWithLocalConditions.Qb F).continuousAt_iff,
        Function.extend_comp (isOpenEmbedding_inclusion CharactersWithLocalConditions.Qb F).injective]
      exact cont.continuousAt
    exact Units.continuous_val.continuousAt.comp (extended.comp continuous_res.continuousAt)

theorem eigen_iff {C : Type} [Field C] {M A B : Matrix (Fin r) (Fin r) C} {c : C} (ne : c ≠ 0) {a : Fin r → ℤ} :
    M * B * diagonal (fun l => c ^ a l) = A ↔ ∀ j, M *ᵥ (fun i => B i j) = c⁻¹ ^ a j • fun i => A i j := by
  rw [← Matrix.ext_iff, forall_comm]
  refine forall_congr' fun j => .trans (forall_congr' fun i => ?_) funext_iff.symm
  rw [mul_diagonal, Pi.smul_apply, smul_eq_mul, _root_.inv_zpow, eq_inv_mul_iff_mul_eq₀ (zpow_ne_zero _ ne), mul_comm]
  rfl

theorem algebraMap_cyclotomicCharacter_eq (g : PadicHodge.Γ ℓ) : algebraMap ℚ_[ℓ] ℂ_[ℓ] (cyclotomicCharacter (PadicAlgCl ℓ) ℓ g.toRingEquiv).val = PadicHodge.G.eC g :=
  IsScalarTower.algebraMap_apply ℚ_[ℓ] (PadicAlgCl ℓ) ℂ_[ℓ] _

theorem hasWeights_iff_basis {h : Multiset ℤ} : HasWeights R e h ↔ ∃ a, Finset.univ.val.map a = h ∧ PadicHodge.W.HasWeightEigenbasis₂ (localRep R e) 1 a := by
  constructor
  · rintro ⟨x, a, eq, near⟩
    obtain ⟨U, sub⟩ := Automorphy.Serre.Tate.nonarchimedean_gal.is_nonarchimedean _ near
    obtain ⟨A, hA⟩ : IsUnit (Matrix.of fun i j => x j i) := linearIndependent_cols_iff_isUnit.1 x.linearIndependent
    refine ⟨a, eq, U.toSubgroup, A, U.isOpen, fun g hg => ?_⟩
    obtain ⟨s, hs, eigen⟩ := sub hg
    rw [eigen_iff (PadicHodge.G.cyclotomicCharacter_padicComplex_ne_zero g), localRep_eq (res_eq_local hs), hA, ← algebraMap_cyclotomicCharacter_eq]
    exact eigen
  · rintro ⟨a, eq, U, A, isOpen, eigen⟩
    let x := basisOfLinearIndependentOfCardEqFinrank' _ (linearIndependent_cols_iff_isUnit.2 A.isUnit) (by simp)
    have hx (j) : x j = fun i => A.val i j := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _) j
    refine ⟨x, a, eq, ?_⟩
    filter_upwards [isOpen.mem_nhds U.one_mem, (isOpen_localGroup (F := F) (e := e)).mem_nhds (one_mem _)] with g hg mem
    obtain ⟨s, hs⟩ := mem_localGroup.1 mem
    refine ⟨s, fun y => (congrArg e (DFunLike.congr_fun hs y)).trans (PadicHodge.res_spec e g y), fun j => ?_⟩
    have := (eigen_iff (PadicHodge.G.cyclotomicCharacter_padicComplex_ne_zero g)).1 (eigen g hg) j
    rw [localRep_eq hs.symm] at this
    rw [algebraMap_cyclotomicCharacter_eq, hx]
    exact this

theorem hasWeights_iff (cont : Continuous R) {h : Multiset ℤ} :
    HasWeights R e h ↔ h.card = r ∧ PadicHodge.HasHT (localGroup F e) (localRep R e) 1 h := by
  rw [hasWeights_iff_basis]
  exact ⟨fun ⟨a, eq, basis⟩ => eq ▸ ⟨by simp, basis.has (isRepL_local cont)⟩, fun ⟨card, k⟩ => PadicHodge.W.exists_hodgeTateBasis_of_card_eq isOpen_localGroup k card⟩

end ReciprocityAllWeights.LocalGlobalCompatibility
