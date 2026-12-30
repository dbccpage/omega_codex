import Gln.GaussianModel.FormsAsCovers.RankModules.WildModules.LimitField.Basic

noncomputable section
namespace FormsAsCovers.Labels.Degen
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Lin.Sub Filter Topology
open GaussianFoundations.Galois (SitedFieldEmbedding Free Good turn IsShift expressions)
open GaussianFoundations.Laurent.Op (mem_turn_graph isPacking_graph exists_unit turnEmb)
open GaussianFoundations.Nullstellensatz.Spectrum (Scalars rk_pow_of_free rk_free_pow)

variable {k N K : Lin} [Tensor k] [Complete k] [Products k] [Sited N] [Sited K] [Complete K] {j : SitedFieldEmbedding k N} {φ : Lax N K}

theorem exists_field (acts : Acts j) (swaps : j.range.Swaps ⊤) (good : Good φ)
    (comm : ∀ {ι : Type} [Finite ι] (a : Op k) (X : N.Sub ι), turn (φ (j a.graph)) (φ X) ≤ φ (turn (j a.graph) X))
    (even : ∀ {ι : Type} [Finite ι] {C : K.Sub ι}, expressions φ C →
      ∃ S : Set Site, S.Countable ∧ ∀ Z : K.Sub Unit, On Sᶜ Z → rk (C ⊓ Z.pow ι) = rk C * rk Z) :
    ∃ (L : Lin) (_ : Tensor L) (_ : Complete L) (_ : Products L) (i : SitedFieldEmbedding k L) (e : SitedFieldEmbedding L K) (ψ : Lax N L),
      (∀ {ι : Type} [Finite ι] (X : N.Sub ι), e (ψ X) = φ X) ∧ ∀ {ι : Type} [Finite ι] (X : k.Sub ι), ψ (j X) = i X := by
  obtain ⟨i₀, free, e₀⟩ := (scalars acts).good good
  let P := (expressions φ).closure
  have seq {ι : Type} [Finite ι] {C : K.Sub ι} (m : P C) : ∃ A : ℕ → K.Sub ι, (∀ n, expressions φ (A n)) ∧ Tendsto A atTop (𝓝 C) :=
    mem_closure_iff_seq_limit.1 m
  have m {ι : Type} [Finite ι] (A : N.Sub ι) : P (φ A) := subset_closure (s := {X | expressions φ X}) ⟨ι, ι, ‹_›, ‹_›, A, 1, 1, by simp⟩
  have st {ι : Type} [Finite ι] (h) {C : K.Sub ι} (m : P C) : P (perm h C) := map_mem_closure (t := {X | expressions φ X}) (perm h).continuous m
    fun _ ⟨α, β, _, _, A, g, f, e⟩ => ⟨α, β, ‹_›, ‹_›, perm h A, g, f, by simp [← e, good.map_perm]⟩
  have all {ι : Type} [Finite ι] {C : K.Sub ι} (m : P C) : Free C := by
    obtain ⟨A, a, t⟩ := seq m
    choose S c h using fun n => even (a n)
    exact free_of_even free (Set.countable_iUnion c) fun Z o => tendsto_nhds_unique
      (((continuous_rk.tendsto _).comp (t.inf_nhds tendsto_const_nhds)).congr fun n => h n Z (On.mono o (Set.compl_subset_compl.2 (Set.subset_iUnion S n))))
      (((continuous_rk.tendsto _).comp t).mul_const _)
  let _ : Tensor P.lin := { toSited := P.stableClassSited st, rk_tens := fun {_ _ _ _ S X Y} x y => by
                              rw [← P.rk_incl]; simpa [tens] using all (P.incl_mem X) ⟨S, (P.on_incl @st).2 x, (P.on_incl @st).2 y⟩ }
  obtain ⟨L, _, _, e, ψ, val, mem⟩ : ∃ (L : Lin) (_ : Tensor L) (_ : Complete L) (e : SitedFieldEmbedding L K) (ψ : Lax N L),
      (∀ {ι : Type} [Finite ι] (X : N.Sub ι), e (ψ X) = φ X) ∧ ∀ {ι : Type} [Finite ι] (X : L.Sub ι), P (e X) :=
    ⟨P.lin, ‹_›, P.complete_lin fun _ _ => isClosed_closure, ⟨P.emb, P.incl_perm st⟩,
      ⟨fun A => P.toLin _ (m A), P.incl_eq_iff.1 (by simp), P.incl_eq_iff.1 (by simp), φ.le_comap⟩, fun _ => rfl, P.incl_mem⟩
  obtain ⟨i, q⟩ := e.exists_lift i₀ fun _ _ X => e.range_apply.2 ⟨_, (val _).trans (e₀ X).symm⟩
  refine ⟨L, ‹_›, ‹_›, ⟨fun ι _ _ => ?_, fun g R ι _ X c fix _ => ?_⟩, i, e, ψ, val, fun X => e.eq_iff.1 (by rw [val, q, e₀])⟩
  · obtain ⟨Φ, p, -⟩ := free.packings ι
    exact ⟨_, p.hom i.toHom, trivial⟩
  choose C a t using fun n => seq (mem (X n))
  choose α β _ _ A u v h using fun p : ℕ × ℕ => a p.1 p.2
  obtain ⟨θ, unit, l, swap⟩ := exists_swap acts swaps A c fix
  refine ⟨i θ.graph, trivial, i.on (Op.lies_iff.1 l), (isPacking_graph.2 unit).hom i.toHom, fun n => eq_of_le_of_rk_le (e.le_iff.1 ?_) ?_⟩
  · rw [Galois.map_turn, e.map_perm, q]
    refine le_of_tendsto_of_tendsto' (((continuous_turn _).tendsto _).comp (t n)) (((perm g).continuous.tendsto _).comp (t n)) fun m w k => ?_
    have le := (comm θ _).trans (φ.mono (swap (n, m)))
    rw [← e₀, ← Op.graph_map, good.map_perm] at le
    simp only [Function.comp_apply, ← h (n, m), ← Op.graph_map, Hom.map_map, Hom.map_comap] at k ⊢
    obtain ⟨_, ⟨x, z, rfl⟩, rfl⟩ := mem_turn_graph.1 k
    exact ⟨fun b => θ.map i₀.toHom (x b), le (mem_turn_graph.2 ⟨_, z, (funext (Mat.app_natural _ (θ.map i₀.toHom : K.M →+ K.M) x)).symm⟩),
      funext (Mat.app_natural _ (θ.map i₀.toHom : K.M →+ K.M) x)⟩
  · rw [Emb.rk_eq, ← Op.graph_map]; exact ((turnEmb (unit.map (Op.mapHom i.toHom))).rk_eq (X n)).ge

end FormsAsCovers.Labels.Degen
