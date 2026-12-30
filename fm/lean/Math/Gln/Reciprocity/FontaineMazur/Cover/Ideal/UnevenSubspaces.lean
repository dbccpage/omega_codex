import Gln.Reciprocity.FontaineMazur.Cover.Ideal.Defs
import Gln.Reciprocity.FontaineMazur.Cover.Sections.UnevenVanishing

noncomputable section

open MeasureTheory Real Set Topology MetricLattice
open Filter hiding map_sup map_inf

namespace FontaineMazurTheory.Cover

open Bundle

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Places P law} {G : Ground Λ}

theorem HasWeakCurve.exists_unevenSubspaces (h : HasWeakCurve G V) (X : Scales ℕ) [X.IsFar] [law.Along X] :
    ∃ (Λ' : DepthSpace) (G' : Ground Λ') (φ : DepthHom Λ Λ'), G.IsIteratedLimit G' φ ∧ HasUnevenSubspaces G' (V.map φ) X := by
  obtain ⟨Λ', Δ, G', ⟨L⟩⟩ := X.exists_limit fun _ => G
  exact ⟨Λ', G', _, L.backports_of_isFar, Sections.hasUnevenSubspaces h L⟩

end FontaineMazurTheory.Cover
