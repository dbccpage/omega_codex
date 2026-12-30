import Gln.Reciprocity.FontaineMazur.Boxes.Ground.FirstVariation

noncomputable section

namespace FontaineMazurTheory

open Boxes

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {bad : Finset ℕ} {C : ℕ × ℕ} {U : Subgroup Gal(Ω/ℚ)}
  {Λ : DepthSpace} {G : Ground Λ} [Registers G] {V : Places Λ}

variable (Ω bad C) in
@[simps -fullyApplied bad IsFrob] def Boxes.galoisSystem : FrobeniusSetting Gal(Ω/ℚ) where
  bad := bad
  IsFrob := Character.IsGoodFrobenius bad
  prime_of_isFrob h := h.prime
  good_of_isFrob h := h.good
  chebotarev H := (exists_equidistributed bad H).choose
  exponent := ((eventually_congruent Ω bad C).and (eventually_hasMeanGain Ω bad C)).exists.choose

namespace Ground.HasGaloisFibres

variable (fibres : G.HasGaloisFibres Ω V C) (h : IsLevel bad U)

@[reducible] def stage : (galoisSystem Ω bad C).Stage where
  toFrobModel := frobModel U G V
  hasReadings := hasReadings _
  level := U
  normal := h.normal
  finiteIndex := h.finiteIndex
  isFrob := h.isGoodFrobenius
  equidistributed H normal := (exists_equidistributed bad H).choose_spec h normal
  le_share _ _ le := h.le_share le
  congruent := ((eventually_congruent Ω bad C).and (eventually_hasMeanGain Ω bad C)).exists.choose_spec.1 fibres h

theorem hasVariation : (fibres.stage h).HasVariation :=
  ((eventually_congruent Ω bad C).and (eventually_hasMeanGain Ω bad C)).exists.choose_spec.2 fibres h

end Ground.HasGaloisFibres

end FontaineMazurTheory
