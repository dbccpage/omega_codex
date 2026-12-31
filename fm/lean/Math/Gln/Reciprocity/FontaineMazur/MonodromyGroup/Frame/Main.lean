import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Frame.Exchangeability
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Family.FamiliesAtInfinity
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.RandomBranchSample.Defs
import Gln.Reciprocity.FontaineMazur.BaseCurve.Limit
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Frame.Limit
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Frame.Distance

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

variable {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} {𝓠 : Filter ℕ} {A : ℝ → G.Sub}

theorem exists_isFrame [IsThick 𝓠] [G.SplitPlaces] (base : G.HasBaseCurve P) (hA : Algebraic P atTop 𝓠 A)
    (closable : Closable P A) :
    ∃ (ι : Type) (c : Scales ι) (_ : c.IsFar) (Λ' : DepthSpace) (Δ : c.DepthLimit (fun _ => Λ) Λ') (G' : Ground Λ')
      (L : c.GroundLimit Δ (fun _ => G) G') (F : ℝ → G'.Sub) (S : ℕ → ℝ → ℝ → G'.Sub) (μ : Measure ℝ)
      (D : Grading G'.Sub μ), IsFrame (P.map Δ.hom) 𝓠 (far L A) F S D := by
  obtain ⟨T⟩ := Frame.nonempty_samples closable
  obtain ⟨Λ', Δ, G', ⟨L⟩⟩ := Frame.scales.exists_limit fun _ => G
  obtain ⟨W, room⟩ := Frame.exists_room L T base hA
  exact ⟨_, _, inferInstance, Λ', Δ, G', L, _, _,
    (Frame.isRandom L T base hA).exists_isFrame (Frame.exchangeable L T base hA) room⟩

end FontaineMazurTheory.Monodromy
