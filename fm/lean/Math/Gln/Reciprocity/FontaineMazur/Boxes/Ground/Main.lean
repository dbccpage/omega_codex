import Gln.Reciprocity.FontaineMazur.Boxes.Ground.GaloisStages
import Gln.Reciprocity.FontaineMazur.CurvesAndFibres
import Gln.Reciprocity.FontaineMazur.Fibres.FirstVariation.Main

namespace FontaineMazurTheory

open Boxes

variable (Ω : Type) [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {Λ Λ' : DepthSpace} {G : Ground Λ} {G' : Ground Λ'}
  {V : Places Λ} {φ : DepthHom Λ Λ'}

variable (G V) in
structure Ground.HasGaloisCurves : Prop where
  base : G.HasBaseCurve V.primes
  marks : ∀ {F : Type} [Field F] [NumberField F] [IsGalois ℚ F] (σ : F →+* AlgebraicClosure ℚ),
    G.HasMarks (V.field σ).galois.toPlaces Set.univ
  curve : ∀ U : Subgroup Gal(Ω/ℚ), U.Normal → IsOpen (U : Set Gal(Ω/ℚ)) →
    ∃ Q, G.HasCurve (V.galoisIn Ω (fieldOf U)).toPlaces Q

theorem Ground.ReceivesAll.exists_backports_hasGaloisCurves (h : G.ReceivesAll V) :
    ∃ (Λ' : DepthSpace) (G' : Ground Λ') (φ : DepthHom Λ Λ'), G.IsIteratedLimit G' φ ∧ G'.HasGaloisCurves Ω (V.map φ) := by
  obtain ⟨Λ', G', φ, later, base, curve⟩ := h.exists_backports_hasCurve
    (fun U : {U : Subgroup Gal(Ω/ℚ) // U.Normal ∧ IsOpen (U : Set Gal(Ω/ℚ))} => (fieldOf U.1).carrier)
    fun _ => (toClosure Ω).comp (algebraMap _ Ω)
  exact ⟨Λ', G', φ, later, base, fun σ => h.hasMarks_of_backports σ later, fun U a b => curve ⟨U, a, b⟩⟩

theorem exists_hasGaloisCurves :
    ∃ (Λ : DepthSpace) (G : Ground Λ) (_ : Registers G) (V : Places Λ), G.HasGaloisCurves Ω V := by
  obtain ⟨Λ, G, V, ⟨_⟩, h⟩ := exists_firstGround
  obtain ⟨Λ', G', φ, later, curves⟩ := h.exists_backports_hasGaloisCurves Ω
  exact ⟨Λ', G', later.nonempty_registers.some, _, curves⟩

namespace Ground.HasGaloisCurves

variable {Ω} (h : G.HasGaloisCurves Ω V)
include h

theorem hasGaloisCurves_of_isIteratedLimit (l : G.IsIteratedLimit G' φ) : G'.HasGaloisCurves Ω (V.map φ) where
  base := h.base.hasBaseCurve_of_isIteratedLimit l
  marks σ := by rw [V.toPlaces_field_map]; exact (h.marks σ).hasMarks_of_iteratedLimit l
  curve U a b := (h.curve U a b).imp fun _ curve => by
    rw [Places.galoisIn, V.toPlaces_field_map]; exact curve.hasCurve_of_isIteratedLimit l

theorem exists_hasGaloisFibres : ∃ C, G.HasGaloisFibres Ω V C := by
  obtain ⟨C, fibres⟩ := exists_hasFibres_of_galois
  obtain ⟨C', variation⟩ := Fibres.hasVariation_of_hasCurve 3
  refine ⟨(C, C'), fun U a b γ two bad le => ?_⟩
  obtain ⟨Q, curve⟩ := h.curve U a b
  exact ⟨fibres curve two bad le, variation curve (by simp) (curve.hasConductor two le) two bad⟩

end Ground.HasGaloisCurves

theorem Boxes.exists_frobeniusSetting_stage (bad : Finset ℕ) : ∃ W : FrobeniusSetting Gal(Ω/ℚ), W.bad = bad ∧
    W.IsFrob = Character.IsGoodFrobenius bad ∧ ∀ U, IsLevel bad U → ∃ S : W.Stage, S.level = U ∧ S.HasVariation := by
  obtain ⟨Λ, G, _, V, curves⟩ := exists_hasGaloisCurves Ω
  obtain ⟨C, fibres⟩ := curves.exists_hasGaloisFibres
  exact ⟨galoisSystem Ω bad C, rfl, rfl, fun U h => ⟨fibres.stage h, rfl, fibres.hasVariation h⟩⟩

end FontaineMazurTheory
