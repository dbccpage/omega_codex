import Gln.Reciprocity.FontaineMazur.Local.Towers.TowerOfCurves
import Gln.Reciprocity.FontaineMazur.CurvesAndFibres
import Gln.Reciprocity.FontaineMazur.Registers.Limit
import Gln.Reciprocity.FontaineMazur.Extension.Scalars
import Gln.Reciprocity.FontaineMazur.Extension.BaseChange.Curve
import Gln.Reciprocity.FontaineMazur.Extension.BaseChange.Registers

namespace FontaineMazurTheory.Local

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {Λ Λ' : DepthSpace} {G : Ground Λ} {G' : Ground Λ'}
  {φ : DepthHom Λ Λ'} {V : Places Λ} {emb : Ω →+* AlgebraicClosure ℚ}

theorem toPlaces_map_field (V : Places Λ) (φ : DepthHom Λ Λ') {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]
    (σ : F →+* AlgebraicClosure ℚ) : ((V.map φ).field σ).galois.toPlaces = (V.field σ).galois.toPlaces.map φ :=
  (congrArg PlaceDepths.toPlaces ((V.field σ).galois_map φ)).trans (PlaceDepths.toPlaces_map ..)

theorem HasLevelCurves.extension (h : HasLevelCurves G V emb) (e : G.Extension G' φ) : HasLevelCurves G' (V.map φ) emb :=
  fun N => (h N).imp fun _ c => by rw [toPlaces_map_field]; exact c.extension e

theorem HasLevelCurves.hasLevelCurves_of_iteratedLimit (h : HasLevelCurves G V emb) (later : G.IsIteratedLimit G' φ) : HasLevelCurves G' (V.map φ) emb :=
  fun N => (h N).imp fun _ c => by rw [toPlaces_map_field]; exact c.hasCurve_of_isIteratedLimit later

variable (Ω)

theorem exists_ground_hasLevelCurves (h : G.ReceivesAll V) :
    ∃ (Λ' : DepthSpace) (G' : Ground Λ') (φ : DepthHom Λ Λ') (emb : Ω →+* AlgebraicClosure ℚ),
      G.IsIteratedLimit G' φ ∧ HasLevelCurves G' (V.map φ) emb :=
  let emb := (IsAlgClosed.lift (R := ℚ) (S := Ω) (M := AlgebraicClosure ℚ)).toRingHom
  have ⟨Λ', G', φ, later, _, curves⟩ := h.exists_backports_hasCurve (fun N : Level Ω => N.Fixed) fun N => emb.comp (algebraMap N.Fixed Ω)
  ⟨Λ', G', φ, emb, later, curves⟩

theorem exists_galoisTower :
    ∃ (Λ : DepthSpace) (G : Ground Λ) (_ : Registers G) (_ : G.SplitPlaces) (K : Type) (_ : Group K) (_ : TowerGroup K)
      (T : Tower K Ω G), T.rank = 0 ∧ T.bad = ∅ := by
  obtain ⟨_, _, _, ⟨_⟩, receives⟩ := exists_firstGround
  obtain ⟨_, G, _, _, later, curves⟩ := exists_ground_hasLevelCurves Ω receives
  obtain ⟨_⟩ := later.nonempty_registers
  obtain ⟨Λ', G', _, e, split, -⟩ := G.exists_extension_splitPlaces
  obtain ⟨K, _, _, T, rank, bad, -⟩ := (curves.extension e).exists_tower
  exact ⟨Λ', G', e.exists_keepsRegisters.choose, split, K, _, _, T, rank, bad⟩

end FontaineMazurTheory.Local
