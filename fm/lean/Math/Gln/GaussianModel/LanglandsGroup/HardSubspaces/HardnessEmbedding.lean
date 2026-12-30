import Gln.GaussianModel.LanglandsGroup.HardSubspaces.Defs
import Gln.GaussianModel.Foundations.Galois.Defs
import Gln.GaussianModel.Foundations.Classes.DirectSums

namespace LanglandsGroupTheory.Hard
open GaussianFoundations GaussianFoundations.Galois Maass

variable {L L' : Lin} [Tensor L] [Tensor L'] {k F : SubField L}

theorem HardFlag.map {k' : SubField L'} {C ε n} (H : HardFlag k C n ε) (j : PartialRankEmbedding k.toClass L')
    (m : ∀ π, k' (j (H.Q π))) (m' : ∀ τ, k' (j (H.F τ))) : Nonempty (HardFlag k' C n ε) := by
  have q := H.Q_mem
  have f := H.F_mem
  let Q : Partition L' _ := ⟨fun π => j (H.Q π), by rw [← j.map_finsetSup fun π _ => q π]; simp, by simp [q]⟩
  have s A : k (summands H.Q A) := k.finsetSup fun π _ => q π
  have e A : summands Q A = j (summands H.Q A) := (j.map_finsetSup fun π _ => q π).symm
  refine ⟨⟨H.R, H.word, Q, m, fun τ => j (H.F τ), m', fun _ _ l => j.mono (f _) (f _) (H.antitone l),
    Set.range_comp (j ·) H.F ▸ H.finite.image _, fun l => by simp [H.eq_top l], fun l => by simp [H.eq_bot l], fun i h τ => ?_, ?_, ?_⟩⟩
  · rw [projection, e, e, ← j.map_sup (f _) (s _), ← j.map_inf (k.sup (f _) (s _)) (s _)]
    exact j.mono (k.inf (k.sup (f _) (s _)) (s _)) (f _) (H.lowers i h τ)
  · simpa only [meanWidth, wd, cutWidth, e, ← j.map_inf (f _) (s _), j.rk_eq (k.inf (f _) (s _)), j.rk_eq (f _)] using H.wide
  · have g : k (shuffle H.Q) := Partition.In.mix q fun _ => k.relOfMat
    have : shuffle Q = j (shuffle H.Q) := by rw [shuffle, shuffle, j.toPHom.map_mix (Q := H.Q) (Q' := Q) q (fun _ => rfl) fun _ => k.relOfMat]; simp
    simpa only [shuffled, this, ← j.map_pow (f _), ← j.map_relImage g (k.pow (f _)), j.dist_eq (k.relImage g (k.pow (f _))) (k.pow (f _))] using H.still

theorem map {k' : SubField L'} (h : Hard k) (j : PartialFieldEmb F L') (l : k ≤ F) (m : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, k X → k' (j X)) : Hard k' :=
  h.imp fun _ h => ⟨h.1, fun η p => (h.2 η p).mono fun _ ⟨H⟩ => H.map (j.restrict l).toPartialRankEmbedding (m <| H.Q_mem ·) (m <| H.F_mem ·)⟩

theorem mono (h : Hard k) (l : k ≤ F) : Hard F := h.map ((SitedFieldEmbedding.id L).toPartialFieldEmb k) le_rfl l

end LanglandsGroupTheory.Hard
