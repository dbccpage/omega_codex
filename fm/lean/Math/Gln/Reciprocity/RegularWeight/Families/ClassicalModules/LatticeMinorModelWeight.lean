import Gln.Reciprocity.RegularWeight.Families.ClassicalModules.FibreVanishing
import Gln.Reciprocity.RegularWeight.AutomorphicForms.GeneralLinearCohomology.Statements
section

open NumberField

noncomputable section
namespace ChangeOfWeight.T

def WeightDatumAssembly : Prop := ∀ (L : CharactersWithLocalConditions.Fld) [NumberField L] [IsCMField L] (N : ℕ) (Ix : Type) [Fintype Ix] [DecidableEq Ix]
  (σ : Ix ≃ (L →+* ℂ)) (lamC : Ix → Fin N → ℤ), (∀ e, Antitone (lamC e)) →
  ∃ (w : AutomorphicCohomology.GeneralLinearWeight L N) (eq : w.δ ≃ (∀ e, Fin (ChangeOfWeight.LoSl.minorSpaceFinrank lamC e))), w.a = (fun τ => lamC (σ.symm τ)) ∧
    ∀ (γ : ArithmeticGroupCohomology.GLq L N) p q, w.ent (fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ) p q =
      ChangeOfWeight.LoSl.tensorMinorMatrix lamC (fun e => Matrix.GeneralLinearGroup.map (σ e) γ) (eq p) (eq q)

end ChangeOfWeight.T
end
end
section

open NumberField
set_option linter.unusedSectionVars false

noncomputable section
namespace ChangeOfWeight.TransposedMinorTensor

variable {L : CharactersWithLocalConditions.Fld} [NumberField L] [IsCMField L]

def complexEmbeddingOfPlaceSum (L : CharactersWithLocalConditions.Fld) [NumberField L] : AutomorphicRepresentationsGL.CP L ⊕ AutomorphicRepresentationsGL.CP L → (L →+* ℂ) :=
  Sum.elim (fun i => AutomorphicRepresentationsGL.coE i) (fun i => ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i))

theorem coE_ne_conjugate (i : AutomorphicRepresentationsGL.CP L) : AutomorphicRepresentationsGL.coE i ≠ ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i) := by
  intro h
  have hc := i.2
  rw [InfinitePlace.isComplex_iff, ComplexEmbedding.isReal_iff] at hc
  exact hc (by simpa [AutomorphicRepresentationsGL.coE] using h.symm)

theorem infinitePlace_mk_coE (i : AutomorphicRepresentationsGL.CP L) : InfinitePlace.mk (AutomorphicRepresentationsGL.coE i) = i.1 := InfinitePlace.mk_embedding _

theorem infinitePlace_mk_conjugate_coE (i : AutomorphicRepresentationsGL.CP L) : InfinitePlace.mk (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i)) = i.1 := by
  rw [InfinitePlace.mk_conjugate_eq]; exact infinitePlace_mk_coE i

theorem complexEmbeddingOfPlaceSum_bijective : Function.Bijective (complexEmbeddingOfPlaceSum L) := by
  constructor
  · rintro (i | i) (j | j) h <;> simp only [complexEmbeddingOfPlaceSum, Sum.elim_inl, Sum.elim_inr] at h
    · have := congrArg InfinitePlace.mk h
      rw [infinitePlace_mk_coE, infinitePlace_mk_coE] at this
      exact congrArg Sum.inl (Subtype.ext this)
    · have := congrArg InfinitePlace.mk h
      rw [infinitePlace_mk_coE, infinitePlace_mk_conjugate_coE] at this
      have hij : i = j := Subtype.ext this
      subst hij; exact absurd h (coE_ne_conjugate i)
    · have := congrArg InfinitePlace.mk h
      rw [infinitePlace_mk_coE, infinitePlace_mk_conjugate_coE] at this
      have hij : i = j := Subtype.ext this
      subst hij; exact absurd h.symm (coE_ne_conjugate i)
    · have := congrArg InfinitePlace.mk h
      rw [infinitePlace_mk_conjugate_coE, infinitePlace_mk_conjugate_coE] at this
      exact congrArg Sum.inr (Subtype.ext this)
  · intro φ
    have hw : (InfinitePlace.mk φ).IsComplex := IsTotallyComplex.isComplex _
    let i : AutomorphicRepresentationsGL.CP L := ⟨InfinitePlace.mk φ, hw⟩
    have h1 : InfinitePlace.mk (AutomorphicRepresentationsGL.coE i) = InfinitePlace.mk φ := infinitePlace_mk_coE i
    rcases InfinitePlace.mk_eq_iff.mp h1 with h | h
    · exact ⟨Sum.inl i, h⟩
    · exact ⟨Sum.inr i, h⟩

def embE (L : CharactersWithLocalConditions.Fld) [NumberField L] [IsCMField L] : AutomorphicRepresentationsGL.CP L ⊕ AutomorphicRepresentationsGL.CP L ≃ (L →+* ℂ) :=
  Equiv.ofBijective (complexEmbeddingOfPlaceSum L) complexEmbeddingOfPlaceSum_bijective

end ChangeOfWeight.TransposedMinorTensor
end
end
section

open NumberField
set_option linter.unusedSectionVars false

noncomputable section
namespace ChangeOfWeight.TransposedMinorTensor

variable {L : CharactersWithLocalConditions.Fld} [NumberField L] [IsCMField L] {N : ℕ} {Ix : Type} [Fintype Ix] [DecidableEq Ix]
  (σ : Ix ≃ (L →+* ℂ)) (lamC : Ix → Fin N → ℤ)

def gE : AutomorphicRepresentationsGL.CP L ⊕ AutomorphicRepresentationsGL.CP L ≃ Ix := (embE L).trans σ.symm

theorem sig_gE (k : AutomorphicRepresentationsGL.CP L ⊕ AutomorphicRepresentationsGL.CP L) : σ (gE σ k) = complexEmbeddingOfPlaceSum L k := by
  simp [gE, embE]

def transposedMinorWeightDatum (hanti : ∀ e, Antitone (lamC e)) : AutomorphicCohomology.GeneralLinearWeight L N where
  a τ := lamC (σ.symm τ)
  anti _ := hanti _
  d i := LoSl.minorSpaceFinrank lamC (gE σ (Sum.inl i))
  d' i := LoSl.minorSpaceFinrank lamC (gE σ (Sum.inr i))
  ξ i := LoSl.xiT (lamC (gE σ (Sum.inl i)))
  ξ' i := LoSl.xiT (lamC (gE σ (Sum.inr i)))
  hw _ := ChangeOfWeight.transposedMinor_highestWeight_holds _ _ (hanti _)
  hw' _ := ChangeOfWeight.transposedMinor_highestWeight_holds _ _ (hanti _)

def eqZ (hanti : ∀ e, Antitone (lamC e)) :
    (transposedMinorWeightDatum σ lamC hanti).δ ≃ ∀ k, Fin (LoSl.minorSpaceFinrank lamC (gE σ k)) where
  toFun p k := Sum.rec (motive := fun k => Fin (LoSl.minorSpaceFinrank lamC (gE σ k))) (fun i => (p i).1) (fun i => (p i).2) k
  invFun P i := (P (Sum.inl i), P (Sum.inr i))
  left_inv p := rfl
  right_inv P := by funext k; cases k <;> rfl

def eqW (hanti : ∀ e, Antitone (lamC e)) :
    (transposedMinorWeightDatum σ lamC hanti).δ ≃ ∀ e, Fin (LoSl.minorSpaceFinrank lamC e) :=
  (eqZ σ lamC hanti).trans (Equiv.piCongrLeft (fun e => Fin (LoSl.minorSpaceFinrank lamC e)) (gE σ))

theorem eqW_gE_eq_eqZ (hanti : ∀ e, Antitone (lamC e)) (p : (transposedMinorWeightDatum σ lamC hanti).δ) (k : AutomorphicRepresentationsGL.CP L ⊕ AutomorphicRepresentationsGL.CP L) :
    eqW σ lamC hanti p (gE σ k) = eqZ σ lamC hanti p k := by
  simp only [eqW, Equiv.trans_apply, Equiv.piCongrLeft_apply_apply]

theorem map_conj (φ : L →+* ℂ) (γ : ArithmeticGroupCohomology.GLq L N) :
    Matrix.GeneralLinearGroup.map (starRingEnd ℂ) (Matrix.GeneralLinearGroup.map φ γ) =
      Matrix.GeneralLinearGroup.map (ComplexEmbedding.conjugate φ) γ := rfl

end ChangeOfWeight.TransposedMinorTensor

namespace ChangeOfWeight

open ChangeOfWeight.TransposedMinorTensor in
theorem weightDatumAssembly_holds : ChangeOfWeight.T.WeightDatumAssembly := by
  intro L _ _ N Ix _ _ σ lamC hanti
  refine ⟨transposedMinorWeightDatum σ lamC hanti, eqW σ lamC hanti, rfl, ?_⟩
  intro γ p q
  simp only [AutomorphicCohomology.GeneralLinearWeight.ent, LoSl.tensorMinorMatrix]
  rw [← (gE σ).prod_comp, Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [eqW_gE_eq_eqZ, sig_gE, map_conj]
  rfl

end ChangeOfWeight
end
end
