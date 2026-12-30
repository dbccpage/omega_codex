import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Family.FamiliesAtInfinity
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.RandomBranchSample.Defs
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Marks.Defs
import Gln.Reciprocity.FontaineMazur.BaseCurve.Limit
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Branches.SamplePosition
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Branches.Distance
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Frame.Main
import Gln.Reciprocity.FontaineMazur.Extension.Metric
import Gln.Reciprocity.FontaineMazur.Extension.BaseChange.Filtration

noncomputable section

open Filter hiding map_sup map_inf
open Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

variable {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} {𝓠 : Filter ℕ} {A : ℝ → G.Sub}

namespace Branches

variable {Λ' : DepthSpace} {G' : Ground Λ'} {φ : DepthHom Λ Λ'} (e : G.Extension G' φ) {F : ℝ → G.Sub} {S : ℕ → ℝ → ℝ → G.Sub}

theorem exchangeable_extension (h : Exchangeable P 𝓠 A F S) :
    Exchangeable (P.map φ) 𝓠 (fun u => e.sub (A u)) (fun u => e.sub (F u)) fun m u v => e.sub (S m u v) := by
  refine ⟨h.given.extension e, h.frame.extension e, fun m c => (h.rational m c).extension e, fun Φ ε pos =>
    (h.exchange Φ ε pos).imp fun m k c V o all late => ?_⟩
  have back {m V} (h : IsFrameOrHighLevelSample (fun u => e.sub (F u)) (fun m u v => e.sub (S m u v)) m V) :
      ∃ W, IsFrameOrHighLevelSample F S m W ∧ V = fun v => e.sub (W v) := by
    obtain rfl | ⟨n, le, u, rfl⟩ := h
    exacts [⟨F, .inl rfl, rfl⟩, ⟨S n u, .inr ⟨n, le, u, rfl⟩, rfl⟩]
  choose W l eq using fun s => back (m := if s = o then m else 0) (V := V s) (by split_ifs with h; exacts [h ▸ late, all s])
  have same {V W} (eq : ∀ s v, V s v = e.sub (W s v)) : val (Φ.eval (branchLetter V c)) = val (Φ.eval (branchLetter W c)) := by
    rw [← e.val_sub, Word.map_eval]
    exact congrArg _ (Φ.eval_congr fun a _ => by simp [branchLetter, place, eq])
  rw [same fun s => congrFun (eq s), same (W := Function.update W o fun v => G.tensor.right (A v)) fun s v => by
    by_cases h : s = o <;> simp [h, eq]]
  exact k c W o (fun s => (l s).mono (Nat.zero_le _)) (by simpa using l o)

theorem hasDistances_of_isFrame [IsThick 𝓠] {μ : Measure ℝ} {D : Grading G.Sub μ} (h : IsFrame P 𝓠 A F S D)
    (Ξ : G'.Position fun C => e.sub (D C)) (u : ℝ) : HasDistances Ξ.ξ (e.sub (F u)) := by
  obtain ⟨z, step, near⟩ := h.mean_inf
  refine hasDistances Ξ (splits_of_distance Ξ fun hC => ?_) (z := e.filt ((onSamples G zero_ne_one).filt z))
    (fun t => by simp [step, onSamples, h.frame.val_eq u 0]) (tendsto_iff_dist_tendsto_zero.2 ?_)
  · simpa only [map_sup, map_inf, place, onSamples, e.sub_copy₂] using e.sub_le_sub.2 (h.splits zero_ne_one 0 0 u hC)
  · refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ((eventually_gt_atTop 0).mono fun n pos => le_sqrt_of_sq_le ?_)
      (sqrt_zero ▸ (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).sqrt)
    have := near zero_ne_one u n pos
    rw [← e.dist_filt, map_runningMean e.isConeEmbedding_filt] at this
    simpa only [e.filt_indicator, map_inf, place, e.sub_copy₂] using this

end Branches

theorem exists_isNormal [IsThick 𝓠] [G.SplitPlaces] (base : G.HasBaseCurve P) (hA : Algebraic P atTop 𝓠 A)
    (closable : Closable P A) :
    ∃ (Λ' : DepthSpace) (G' : Ground Λ') (Φ : Passage G G'), G'.SplitPlaces ∧
      ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (_ : MeasurableSpace X) (_ : BorelSpace X) (𝔪 : Measure X)
        (_ : IsProbabilityMeasure 𝔪) (_ : 𝔪.IsOpenPosMeasure) (B : X → ℝ → G'.Sub) (𝓜 : Filter (Set X → ℝ → G'.Sub)),
        IsNormal (P.map Φ.depth) 𝓜 𝓠 𝔪 B ∧ ∃ x f, ∀ u, B x u = (G'.rename f).sub (Φ.family A u) := by
  obtain ⟨ι, c, _, Λ₁, Δ, G₁, L, F, S, μ, D, frame⟩ := exists_isFrame base hA closable
  obtain ⟨Λ', G', φ, e, split, ⟨Ξ⟩⟩ := frame.distance.exists_extension
  choose b hb using fun u => (Branches.hasDistances_of_isFrame e frame Ξ u).exists_isBranching
  have named := Branches.IsBranchedFrame.mk (Branches.exchangeable_extension e frame.1) Ξ.degGE hb
  obtain ⟨𝓜, normal⟩ := named.exists_isNormal
  obtain ⟨x, given⟩ := named.exists_given
  exact ⟨Λ', G', ⟨c, L, e⟩, split, Ξ.X, inferInstance, inferInstance, inferInstance, inferInstance, Ξ.law, inferInstance,
    inferInstance, _, 𝓜, normal, x, IndexRelabelling.factor (.inr 0 : ℕ ⊕ ℕ), fun u => (congrArg _ (given u)).trans (G'.copy₂_right ..)⟩

end FontaineMazurTheory.Monodromy
