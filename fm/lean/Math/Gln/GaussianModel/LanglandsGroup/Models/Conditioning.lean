import Gln.GaussianModel.LanglandsGroup.Models.Copies
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Realisation.ConditioningEmbedding

namespace LanglandsGroupTheory
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent GaussianFoundations.Integers Maass Filter Topology SteinbergRankThree.Isogeny SteinbergRankThree.Isogeny.World
open GaussianFoundations.Motives.Split (End Size size_zero)

variable {L L' : Lin} [World L] [World L'] [Integers.Large L] {ι : Type} [Finite ι]

theorem Worlds.finitely_perm (g) {X : L.Sub ι} : Finitely X → Finitely (perm g X) := fun ⟨n, I, o⟩ =>
  have ⟨_, s, o⟩ := RankTwoForms.finitary_perm g ⟨_, I.finite_toSet, o⟩
  ⟨(neutral_perm g).2 n, s.toFinset, by simpa⟩

theorem Worlds.exists_pEmb (C : First.Carry L L') : ∃ φ : PartialRankEmbedding (Finitely : Class L) L',
    ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, Finitely X → Neutral (φ X) ∧ ∀ g, φ (perm g X) = perm g (φ X) := by
  have size (a : opsIn (Finitely : Class L)) : Size (asEnd a.1) 0 := size_zero.2 a.2.1
  have tame (a : opsIn (Finitely : Class L)) : First.Tame (asEnd a.1) := a.2.2.imp fun _ o => ⟨0, o, size a⟩
  let b : opsIn (Finitely : Class L) →+* Op L' := asEnd.symm.toRingHom.comp
    (.mk' ⟨⟨fun a => C.op (asEnd a.1), C.one⟩, fun a b => C.mul (tame a) (tame b)⟩ fun a b => C.add (tame a) (tame b))
  have graph a : (b a).graph = (C.op (asEnd a.1)).graph := graph_asEnd_symm _
  obtain ⟨m, r⟩ := exists_matching (Subring.subtype _) b fun M => add_right_cancel ((rk_null_add_matrixRank ((Matrix.of M).map b)).trans
    (matrixRank_map_ringHom b (.of M) ▸ (rk_null_add_matrixRank ((Matrix.of M).map (Subring.subtype _))).symm))
  let R : Class L := ⟨fun X => ∃ Y, Neutral Y ∧ ∀ g, m.Rel (perm g X) (perm g Y), ⟨_, Neutral.top, fun _ => by simpa using m.top⟩,
    fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, Neutral.inf a c, fun g => by simpa using m.inf (b g) (d g)⟩,
    fun {_ _ _ _ f _} ⟨_, a, b⟩ => ⟨_, Neutral.map (f := f) a, fun g => by simpa using m.map f (b g)⟩,
    fun {_ _ _ _ f _} ⟨_, a, b⟩ => ⟨_, Neutral.comap (f := f) a, fun g => by simpa using m.comap f (b g)⟩⟩
  have key {ι : Type} [Finite ι] {X : L.Sub ι} : Finitely X → R X := fun ⟨x, I, o⟩ => mem_of_ops I.exists_notMem.choose_spec x o fun a x o => by
    have f : Finitely a.graph := ⟨x, _, o⟩
    refine ⟨(b ⟨a, mem_opsIn.2 f⟩).graph, graph _ ▸ size_zero.1 (map_zero C.div ▸ C.size (tame _) (size _)), fun g => ?_⟩
    have e := a.graph_map (perm g).toHom
    let a' : opsIn (Finitely : Class L) := ⟨_, mem_opsIn.2 (e ▸ finitely_perm g f)⟩
    rw [graph, C.perm (f' := asEnd a'.1) g (tame _) (by simpa only [graph_asEnd] using e.symm), ← graph, ← e]
    exact r a'
  obtain ⟨φ, e⟩ := m.exists_pEmb (P := Finitely) fun _ _ _ x => (key x).imp fun _ h => by simpa using h.2 1
  refine ⟨φ, fun {_ _ X} x => ?_⟩
  obtain ⟨Y, n, h⟩ := key x
  obtain rfl : φ X = Y := by simpa using e (h 1)
  exact ⟨n, fun g => e (h g)⟩

theorem inherits_carry (C : First.Carry L L') : Inherits L L' := by
  obtain ⟨φ, h⟩ := Worlds.exists_pEmb C
  let F : SubField L := ⟨Finitely.closure, Class.closed_closure _, fun g _ x => map_mem_closure (perm g).continuous x fun _ => Worlds.finitely_perm g⟩
  have lim {ι : Type} [Finite ι] {u : ℕ → L.Sub ι} {X} (f : ∀ n, Finitely (u n)) (t : Tendsto u atTop (𝓝 X)) :
      Tendsto (fun n => φ (u n)) atTop (𝓝 (φ.closure X)) := by
    have x : F X := mem_closure_of_tendsto t (.of_forall f)
    rw [tendsto_iff_dist_tendsto_zero] at t ⊢
    exact t.congr fun n => by rw [← φ.closure_apply (f n), φ.closure.dist_eq (Class.le_closure _ (f n)) x]
  have copy : HasCopy F L' := by
    refine ⟨⟨φ.closure, fun g _ x => ?_⟩, fun _ _ _ x => ?_⟩ <;> obtain ⟨u, f, t⟩ := mem_closure_iff_seq_limit.1 x
    · exact tendsto_nhds_unique (lim (fun n => Worlds.finitely_perm g (f n)) ((perm g).continuous.seqContinuous t))
        (((perm g).continuous.seqContinuous (lim f t)).congr fun n => ((h (f n)).2 g).symm)
    · exact (closed_neutral _).mem_of_tendsto (lim f t) (.of_forall fun n => (h (f n)).1)
  rintro _ l ⟨I, _, s, _, A, f, rfl⟩
  refine copy.mono (SubField.gen_le.2 fun i => Class.le_closure _ ⟨SubField.gen_le.1 l i, ?_⟩)
  obtain ⟨S, s, o⟩ := f i
  exact ⟨s.toFinset, by simpa⟩

end LanglandsGroupTheory
