import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.AlgebraicClosure.TameField.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Base.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lengths.BandGroundField

noncomputable section

namespace FormsAsCovers.Summit.Closed

open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples FormsAsCovers.Powers FormsAsCovers.Summit.Prime Filter Topology
open GaussianFoundations.Galois (SitedFieldEmbedding SubField IsClosure)
open Grand (Arith)
open Grand.Volume (Exact)

variable {L L' Ω : Lin} [World L] [Arith L] [World L'] [Sheaves L'] [Places L'] [Tensor Ω] [Complete Ω] [Products Ω] {R : Integers.Realisation (absolute L) L'}
  {k : SubField Ω} [Exact k] [W : Wild k] {σ : SitedFieldEmbedding (CoverField.closure L).Sq Ω} (H : ContainsCurveConstants R k σ) {G J : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] (z : Zone (Weil L) G) {rows shared : Set Site} (count : (rows ∪ shared).Countable) (apart : Disjoint rows shared) (closed : IsClosure k k)
  [Countable J] (𝒮 : Ultrafilter J) [Unbounded (𝒮 : Filter J)]

abbrev grounds : Grounds ((H.banded z).ground count apart) k σ where
  generic := H.isGeneric
  gen := H.gen
  closed := closed
  e := .id _
  consts m := ⟨_, W.of_mem m, rfl⟩
  ρ := H.action z
  act _ _ := rfl
  conj g := ⟨fun x => (H.galExt.fixed_iff.1 (SubField.sup_left x)).2 _, fun b => ⟨_, absolute L, z.π b g, le_rfl, z.flat b g, fun _ _ A =>
    ⟨_, And.symm ⟨H.galExt_leg _ b A, by refine .trans ?_ ((absolute L).galExt.incl_action _ A).symm; cases b <;> rfl⟩⟩⟩⟩

abbrev trueTame : ((H.banded z).ground count apart).Tame 𝒮 :=
  (H.banded z).tame count apart ((toUltra 𝒮).comp (up (H.isGeneric.whole 𝒮).incl))
    (fun c m => ((range_graph_iff (H.isGeneric.whole 𝒮).incl (y := ultraproductOpHom 𝒮 c)).1 ((SubField.range_incl _).ge
      ((H.isGeneric.isBounded_whole 𝒮).const_le ⟨_, inferInstance, m, (graph_ultraproductOpHom ..).symm⟩))).imp fun _ e => by simp [e]) fun {a x} m e => by
    replace e : up (H.isGeneric.whole 𝒮).incl x = ultraproductOpHom 𝒮 a := (toUltra 𝒮).injective (e.trans (toUltra_ultraproductOpHom ..).symm)
    replace m := (Ground.mem_seqs _).1 m
    rw [← (up (H.isGeneric.whole 𝒮).incl).rank_map, e]
    exact (H.deep z (⟨_, m ·⟩) (by rw [← e, graph_ofFEmb]; exact SubField.incl_mem ..) fun n =>
      (Ground.tendsto_depth (B := (H.banded z).ground count apart) n a).congr fun i => (H.banded z).ground_depth count apart n ⟨_, m i⟩).mono_left Nat.hyperfilter_le_atTop

abbrev tames : (grounds H z count apart closed).Tames (trueTame H z count apart 𝒮) :=
  ⟨SubField.incl _, SubField.range_incl _, fun e => (congrArg (toUltra 𝒮) e.symm).trans (toUltra_ultraproductOpHom ..)⟩

end FormsAsCovers.Summit.Closed
