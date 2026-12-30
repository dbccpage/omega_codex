import Gln.Reciprocity.FontaineMazur.Local.Towers.Windows
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Defs
import Gln.Reciprocity.FontaineMazur.Boxes.Ground.Main

namespace FontaineMazurTheory.Local

variable {Λ Λ' Λ'' : DepthSpace} {G : Ground Λ} {G' : Ground Λ'} {G'' : Ground Λ''} {φ : DepthHom Λ Λ'} {ψ : DepthHom Λ' Λ''}

inductive Reaches (G : Ground Λ) : ∀ {Λ' : DepthSpace}, Ground Λ' → DepthHom Λ Λ' → Prop
  | refl : Reaches G G (.id Λ)
  | later {Λ' Λ'' : DepthSpace} {G' : Ground Λ'} {G'' : Ground Λ''} {φ ψ} : Reaches G G' φ → G'.IsIteratedLimit G'' ψ → Reaches G G'' (ψ.comp φ)
  | extend {Λ' Λ'' : DepthSpace} {G' : Ground Λ'} {G'' : Ground Λ''} {φ ψ} : Reaches G G' φ → G'.Extension G'' ψ → Reaches G G'' (ψ.comp φ)

namespace Reaches

theorem of_backports (h : G.IsIteratedLimit G' φ) : Reaches G G' φ := refl.later h

theorem of_extension (e : G.Extension G' φ) : Reaches G G' φ := refl.extend e

theorem of_follows {α : Type*} {x : α → _} {x'} (h : Monodromy.Follows G x G' φ x') : Reaches G G' φ := by
  induction h with
  | first _ L _ => exact of_backports L.backports_of_isFar
  | far _ _ L _ ih => exact ih.later L.backports_of_isFar
  | extend _ e ih => exact ih.extend e

variable (h : Reaches G G' φ)
include h

theorem trans (k : Reaches G' G'' ψ) : Reaches G G'' (ψ.comp φ) := by
  induction k with
  | refl => exact h
  | later _ l ih => exact ih.later l
  | extend _ e ih => exact ih.extend e

variable {P : PrimeDepths Λ} {K : Type} [Group K] [SheetGroup K] {law : Cover.FrobeniusLaw K} {W : Cover.Places P law}

theorem hasBaseCurve (c : G.HasBaseCurve P) : G'.HasBaseCurve (P.map φ) := by
  induction h with
  | refl => exact c
  | later _ l ih => exact ih.hasBaseCurve_of_isIteratedLimit l
  | extend _ e ih => exact ih.extension e

theorem hasCurve {Q} (c : G.HasCurve W Q) : G'.HasCurve (W.map φ) Q := by
  induction h with
  | refl => exact c
  | later _ l ih => exact ih.hasCurve_of_isIteratedLimit l
  | extend _ e ih => exact ih.extension e

theorem hasMarks (c : G.HasMarks W Set.univ) : G'.HasMarks (W.map φ) Set.univ := by
  induction h with
  | refl => exact c
  | later _ l ih => exact ih.hasMarks_of_iteratedLimit l
  | extend _ e ih => exact ih.extension e

variable {V : Places Λ} {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω]

theorem hasWindows [Registers G] {M} (c : Window.HasWindows G V M) : ∃ _ : Registers G', Window.HasWindows G' (V.map φ) M := by
  induction h with
  | refl => exact ⟨_, c⟩
  | later _ l ih => obtain ⟨_, ih⟩ := ih; exact ih.hasWindows_of_iteratedLimit l
  | extend _ e ih =>
    obtain ⟨_, ih⟩ := ih
    obtain ⟨R, _⟩ := e.exists_keepsRegisters
    exact ⟨R, ih.extension e⟩

theorem hasGaloisCurves (c : G.HasGaloisCurves Ω V) : G'.HasGaloisCurves Ω (V.map φ) :=
  ⟨h.hasBaseCurve c.base, fun σ => by rw [toPlaces_map_field]; exact h.hasMarks (c.marks σ),
    fun U a b => (c.curve U a b).imp fun _ k => by rw [Places.galoisIn, toPlaces_map_field]; exact h.hasCurve k⟩

theorem hasLevelCurves {emb : Ω →+* _} (c : HasLevelCurves G V emb) : HasLevelCurves G' (V.map φ) emb :=
  fun N => (c N).imp fun _ k => by rw [toPlaces_map_field]; exact h.hasCurve k

end Reaches

theorem exists_ground_forall_hasCurve {ι : Type} [Countable ι] {K : ι → Type} [∀ i, Group (K i)] [∀ i, SheetGroup (K i)] {P : PrimeDepths Λ}
    {law : ∀ i, Cover.FrobeniusLaw (K i)} {W : ∀ i, Cover.Places P (law i)} (base : G.HasBaseCurve P)
    (marks : ∀ i, G.HasMarks (W i) (Set.Ici 0)) :
    ∃ (Λ' : DepthSpace) (G' : Ground Λ') (φ : DepthHom Λ Λ'), G.IsIteratedLimit G' φ ∧ ∀ i, ∃ Q, G'.HasCurve ((W i).map φ) Q :=
  G.exists_common_ground_forall (fun i _ G' φ => ∃ Q, G'.HasCurve ((W i).map φ) Q)
    (fun i _ _ _ l =>
      have ⟨_, _, _, Q, later, curve⟩ := Cover.exists_curve (base.hasBaseCurve_of_isIteratedLimit l) ((marks i).hasMarks_of_iteratedLimit l)
      ⟨_, _, _, later, Q, curve⟩)
    fun _ _ _ _ _ _ _ l => .imp fun _ c => c.hasCurve_of_isIteratedLimit l

end FontaineMazurTheory.Local
