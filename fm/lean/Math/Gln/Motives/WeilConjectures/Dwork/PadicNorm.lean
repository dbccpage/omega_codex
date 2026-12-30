import Gln.Motives.WeilConjectures.Dwork.Lifting
import Gln.Motives.WeilConjectures.Classical.AlgebraicallyClosedFields
import Gln.Motives.WeilConjectures.PadicFields.Basic

open Cardinal IsDedekindDomain
open scoped NormedField Valued

noncomputable section
namespace Weil

theorem exists_lifting_extending {F : Type*} [Field F] [Finite F] {C R : Type} [Field C]
    [IsAlgClosed C] [CommRing R] [IsDedekindDomain R] [CharZero R] [Algebra R C]
    [FaithfulSMul R C] (card_C : #C = 𝔠) (ρ : R →+* F) {s : Set R} (hs : s.Countable) :
    ∃ v : AbsoluteValue C ℝ,
      let := v.toNormedField
      ∃ (L : Lifting C F) (c : R →+* C),
        (∀ r, ‖c r‖ ≤ 1) ∧ (∀ {σ} (P : MvPolynomial σ R), L.Lifts (P.map c) (P.map ρ)) ∧
          s.EqOn c (algebraMap R C) := by
  have := Algebra.charZero_of_charZero R C
  let 𝔭 : HeightOneSpectrum R := ⟨RingHom.ker ρ, RingHom.ker_isPrime ρ,
    by simp [← RingHom.injective_iff_ker_eq_bot, not_injective_infinite_finite]⟩
  let Q := FractionRing R
  let := Valued.mk' (𝔭.valuation Q)
  let : Valued.v.RankOne := Valuation.IsRankOneDiscrete.rankOne (𝔭.valuation Q) one_lt_two
  obtain ⟨K, _, _, _, _, card_K⟩ :=
    exists_isAlgClosed_completeSpace Q <| by
      simpa [Q, ← card_C] using mk_le_of_module R C
  algebraize [(algebraMap Q K).comp (algebraMap R Q)]
  have : FaithfulSMul R K := .trans R Q K
  obtain ⟨e⟩ := nonempty_algEquiv (Algebra.adjoin ℤ s) C K
    ((Algebra.cardinalMk_adjoin_le ℤ s).trans (by simpa))
    (card_C ▸ aleph0_lt_continuum) (card_C.trans card_K.symm)
  use (NormedField.toAbsoluteValue K).comp e.toRingHom.injective
  intro _
  have complete : CompleteSpace C :=
    IsometryEquiv.completeSpace ⟨e.toEquiv, AddMonoidHomClass.isometry_of_norm e fun _ ↦ rfl⟩
  let c : R →+* C := .comp e.symm (algebraMap R K)
  have norm_eq (r : R) : ‖c r‖ = ‖algebraMap R Q r‖ :=
    congr(‖$(e.apply_symm_apply _)‖).trans (norm_algebraMap' K _)
  have le_one (r : R) : ‖c r‖ ≤ 1 := by simpa [norm_eq] using! 𝔭.valuation_le_one r
  have ultra : IsUltrametricDist C :=
    .isUltrametricDist_of_forall_norm_natCast_le_one (by simpa using le_one ·)
  let j : R →+* 𝒪[C] := c.codRestrict _ le_one
  have := 𝔭.isMaximal
  let := Ideal.Quotient.field 𝔭.asIdeal
  have small (r) (hr : r ∈ 𝔭.asIdeal) : IsLocalRing.residue _ (j r) = 0 :=
    residue_eq_zero_iff_norm_lt_one.2 <| (norm_eq r).trans_lt <| by
      simpa using! (𝔭.valuation_lt_one_iff_mem r).2 hr
  algebraize [ρ.kerLift, Ideal.Quotient.lift _ ((IsLocalRing.residue _).comp j) small]
  obtain ⟨ι, τ, hτ⟩ := exists_teichmuller C F (R ⧸ 𝔭.asIdeal)
  have reduces (r) : IsLocalRing.residue _ (j r) = ι (ρ r) :=
    (ι.commutes (Ideal.Quotient.mk _ r)).symm
  have hp := CharP.prime_ringChar F
  obtain ⟨π, hπ⟩ := IsAlgClosed.exists_pow_nat_eq (-ringChar F : C) hp.pred_pos
  exact ⟨⟨ι, τ, hτ, .ofPow (-unitOfInvertible _) π hp.pred_pos.ne' hπ, hπ⟩, c, le_one,
    fun P ↦ ⟨P.map j, P.map_map .., MvPolynomial.ext _ _ fun _ ↦ reduces _⟩,
    fun r hr ↦ e.symm.commutes ⟨r, Algebra.subset_adjoin hr⟩⟩

end Weil
