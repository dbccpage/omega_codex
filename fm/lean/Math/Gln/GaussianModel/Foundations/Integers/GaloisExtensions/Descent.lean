import Gln.GaussianModel.Foundations.Integers.GaloisExtensions.Lemmas
import Gln.GaussianModel.Foundations.Galois.Label.IndependentProducts

noncomputable section
namespace GaussianFoundations.Integers.Twist
open Filter Galois MeasurableSpace
variable {L L' M Ω : Lin} [World L] [World L'] [Tensor M] [Tensor Ω] {K F : SubField M} {T U : Type} [MeasurableSpace T] [MeasurableSpace U]

theorem eventually_in [CountablyGenerated T] {α : Type*} {l : Filter α} [CountableInterFilter l] (u : Label M T) (F : α → SubField M)
    (h : ∀ V, ∀ᶠ a in l, F a (u V)) : ∀ᶠ a in l, u.In (F a).toClass :=
  ((eventually_countable_ball countable_countableGeneratingSet).2 fun V _ => (h V).and (h Vᶜ)).mono fun a =>
    u.in_of_generators generateFrom_countableGeneratingSet.symm (F a).closed

def carry (u : Label M T) (σ : PartialFieldEmb F Ω) (h : u.In F.toClass) : Label Ω T :=
  ⟨fun V => σ (u V), u.law, u.prob, fun a b => by rw [u.union a b, σ.map_sup (h _) (h _)], fun a => by rw [σ.rk_eq (h _), u.rk_eq a],
    fun a => by simp [u.junk a]⟩

theorem carry_map (u : Label M T) (σ : PartialFieldEmb F Ω) (h : u.In F.toClass) (f : T → U) (m V) : (carry u σ h).map f m V = σ (u.map f m V) := by
  by_cases v : MeasurableSet V
  · rw [Label.map_apply _ v, Label.map_apply _ v]; rfl
  · simp [Label.junk _ v]

theorem exists_solution [HasCopies L] [Complete M] {G : Type} [Mul G] [MeasurableSpace G] [MeasurableMul₂ G] [CountablyGenerated G] (φ : Ext L L')
    (keeps : φ.Keeps) (s : (Neutral : Class L').HasSwaps) (i : PartialFieldEmb F L') {c u : Label M G} {c' : Label L G} {S g} (solves : u.Solves c S g)
    (mc : c.In F.toClass) (mu : u.In F.toClass) (e : ∀ V, i (c V) = φ (c' V)) : ∃ u' : Label L G, u'.Solves c' S g ∧ ∀ V, Neutral (i (u V)) → Neutral (u' V) := by
  obtain ⟨o, w, fst, snd, mul⟩ := solves
  have mw : w.In F.toClass := Label.in_of_coordinates F.closed (fst ▸ mc) (snd ▸ mu.perm_mem g)
  let dom (a : Copy L' L) : SubField L' := ⟨a.dom, a.closed, a.dom_perm⟩
  let τ (a : Copy L' L) : PartialFieldEmb (dom a) L := ⟨a.emb, a.map_perm⟩
  let σ a : PartialFieldEmb (into i (dom a)) L := (τ a).comp (i.restrict fun _ _ _ => And.left) fun _ _ _ => And.right
  have := φ.neBot_copies keeps s
  obtain ⟨a, m, fix⟩ := ((eventually_in w (fun a => into i (dom a)) fun V => (φ.eventually_dom _).mono fun _ d => ⟨mw V, d⟩).and
    (eventually_in c' (fun a => agree ((τ a).comp (φ.toFieldEmbedding.toPartialFieldEmb ((dom a).preimage φ.toFieldEmbedding)) fun _ _ _ => id) ((SitedFieldEmbedding.id L).toPartialFieldEmb ⊤))
      fun V => ((φ.eventually_dom (φ (c' V))).and (φ.eventually_fix (c' V))).mono fun a x => ⟨⟨x.1, trivial⟩, x.2⟩)).exists
  replace mu : u.In (into i (dom a)).toClass := mul ▸ m.map
  refine ⟨_, ⟨fun V => ?_, carry w (σ a) m, Label.ext fun V _ => ?_, Label.ext fun V _ => ?_, rfl⟩, fun V => ?_⟩ <;>
    simp only [Label.image_apply, carry_map, fst, snd, mul]
  exacts [(σ a).on (mu V) (o V), (congrArg (a ·) (e V)).trans (fix V).2, (σ a).map_perm g (mu V), a.neutral (mu V).2]

theorem descend [Theory] [HasCopies L] [Complete M] {G : Type} [Group G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G] (E : GalExt K ⊤ G)
    (r : K.Rich) (e : PartialFieldEmb K L) (φ : Ext L L') (keeps : φ.Keeps) (s : (Neutral : Class L').HasSwaps) (i : SitedFieldEmbedding M L')
    (h : ∀ {ι : Type} [Finite ι] {X : M.Sub ι}, K X → i X = φ (e X)) :
    ∃ τ : PartialFieldEmb (⊤ : SubField M) L, ∀ {ι : Type} [Finite ι] {X : M.Sub ι}, K X → τ X = e X := by
  borelize G
  obtain ⟨u, S, -, n⟩ := (Theory.out M).exists_normal E r Set.countable_empty
  have f := (Theory.out M).normalFacts r n
  obtain ⟨g, d⟩ := Site.exists_disjoint n.countable n.countable
  obtain ⟨c, k, -, solves⟩ := f.cocycle d
  obtain ⟨u', s, -⟩ := exists_solution φ keeps s (i.toPartialFieldEmb ⊤) (c' := carry c e k) solves (fun _ => trivial) n.mem fun V => h (k V)
  exact (f.embeds e d solves (fun _ => rfl) s).imp fun _ h => h.1

end GaussianFoundations.Integers.Twist
