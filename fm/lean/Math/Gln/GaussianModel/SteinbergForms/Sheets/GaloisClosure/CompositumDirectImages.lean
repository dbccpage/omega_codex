import Gln.GaussianModel.SteinbergForms.Legs.Germs
import Gln.GaussianModel.MaassForms.RichFields.Mixture

noncomputable section

namespace SteinbergForms.Sheets
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Filter Topology Lin.Sub MeasureTheory

section
variable {L Ω : Lin} [World L] [Tensor Ω] [Complete Ω] {Θ : GaussianFoundations.Integers.Theta L} {Z : GaussianFoundations.Flow} {M : GaussianFoundations.Integers.Cover Θ Z} {ι : Type} [Finite ι]
  (x : PartialFieldEmb M.field Ω) (k : SubField Ω) {R : Set Site} {ε : ℝ}

structure Fixes (τ : Z) (σ : PartialFieldEmb (k ⊔ x.range) Ω) : Prop where
  pos : Z.pos τ = 0
  mem {ι : Type} [Finite ι] {A : Ω.Sub ι} : (k ⊔ x.range) A → (k ⊔ x.range) (σ A)
  fix {ι : Type} [Finite ι] {A : Ω.Sub ι} : k A → σ A = A
  act {ι : Type} [Finite ι] {X : L.Sub ι} : M.field X → σ (x X) = x (M.act τ X)

variable {x k}

theorem Fixes.eq_one {τ σ} (h : Fixes x k τ σ) {Z' : GaussianFoundations.Flow} {N : GaussianFoundations.Integers.Cover Θ Z'} {f} (r : Maass.Legs.Restricts M N f)
    (l : ∀ (ι : Type) [Finite ι] (X : L.Sub ι), N.field X → k (x X)) : f τ = 1 := N.faithful _ ((r.pos_eq _).trans h.pos) fun _ _ X m => by
  rw [r.act_eq _ m, ← dist_eq_zero, ← x.dist_eq (M.act.mem _ (r.le m)) (r.le m), ← h.act (r.le m), h.fix (l _ _ m), dist_self]

variable [HasCopies L] (base : ∀ (ι : Type) [Finite ι] (X : L.Sub ι), Θ.field X → k (x X))
include base

theorem Closure.rich_inf_range : (k ⊓ x.range).Rich := by
  have := (GaussianFoundations.Integers.rich (L := L) le_rfl).isRich_lin
  have l : (x.restrict M.act.constants_le).toSitedFieldEmbedding.range ≤ k ⊓ x.range := (SitedFieldEmbedding.range_le _).2 fun _ _ X =>
    ⟨base _ _ (Θ.constants_le ((constants L).incl_mem X)), _, M.act.constants_le ((constants L).incl_mem X), rfl⟩
  refine (SitedFieldEmbedding.rich_range _).hasPackingsAndSwaps_of_le_of_le l (inf_le_of_right_le ((PartialFieldEmb.range_le _).2 fun _ _ X m => ?_))
  exact (GaussianFoundations.Integers.rich le_rfl).compatible_with_map x M.act.constants_le (fun _ _ X n => let ⟨Y, e⟩ := (constants L).exists_incl n; (SitedFieldEmbedding.range_apply _).2 ⟨Y, congrArg (x ·) e⟩)
    m (exchangeable_of_constants_le le_rfl X)

theorem Closure.exists_galois : ∃ (H : Type) (_ : Group H) (_ : TopologicalSpace H) (_ : IsTopologicalGroup H) (_ : CompactSpace H) (_ : T2Space H)
    (_ : SecondCountableTopology H) (_ : MeasurableSpace H) (_ : BorelSpace H) (E : GalExt k (k ⊔ x.range) H), (∀ h, ∃ τ, Fixes x k τ (E h)) ∧
      ∀ R : Set Site, R.Countable → ∃ u S, Disjoint R S ∧ E.NormalBasis u S ∧ u.In x.range.toClass := by
  have rich := Closure.rich_inf_range base
  have le : (x.restrict M.le).range ≤ k := (PartialFieldEmb.range_le _).2 fun _ _ _ => base _ _
  have r := Closure.rich_inf_range (x := x) (k := (x.restrict M.le).range) fun _ _ X m => ⟨X, m, rfl⟩
  rw [inf_eq_left.2 (show (x.restrict M.le).range ≤ x.range from (PartialFieldEmb.range_le _).2 fun _ _ X m => ⟨X, M.le m, rfl⟩)] at r
  obtain ⟨H, _, _, _, _, _, ⟨E⟩⟩ := (M.galExt.isGaloisExt.map x).enlarge r le
  obtain ⟨f, c, e⟩ := M.galExt.exists_restriction E x base le_sup_right
  have faithful (g) (h : ∀ (ι : Type) [Finite ι] (X : Ω.Sub ι), x.range X → E g X = X) : g = 1 := E.faithful g fun _ _ X m =>
    ((sup_le (fun _ _ X m => ⟨⟨SubField.sup_left m, trivial⟩, E.fixes g m⟩) fun _ _ X m => ⟨⟨SubField.sup_right m, trivial⟩, h _ _ m⟩ :
      k ⊔ x.range ≤ agree (E g) (.refl ⊤)) m).2
  have := (c.isClosedEmbedding ((injective_iff_map_eq_one f).2 fun g h => faithful g fun _ _ _ ⟨X, m, k⟩ => by
    rw [← k]; exact (e g m).trans (by simp [h, m]))).isEmbedding.secondCountableTopology
  borelize H
  refine ⟨H, _, _, ‹_›, ‹_›, ‹_›, ‹_›, _, ‹_›, E, fun h => ⟨_, (f h).2, E.mem h, E.fixes h, e h⟩, fun R r => ?_⟩
  let E' : GalExt (k ⊓ x.range) x.range H :=
    { toFun g := (E g).restrict le_sup_right
      mem g := fun ⟨X, m, k⟩ => k ▸ ⟨_, M.act.mem _ m, (e g m).symm⟩
      one_apply m := E.one_apply (SubField.sup_right m)
      mul_apply g h _ m := E.mul_apply g h (SubField.sup_right m)
      continuous m := E.continuous (SubField.sup_right m)
      faithful := faithful
      fixed_iff := ⟨fun m => ⟨m.2, (E.fixes · m.1)⟩, fun m => ⟨E.fixed_iff.2 ⟨SubField.sup_right m.1, m.2⟩, m.1⟩⟩ }
  obtain ⟨u, S, d, b⟩ := (Theory.out Ω).exists_normal E' rich r
  exact ⟨u, S, d, ⟨b.countable, b.on, fun V => SubField.sup_right (b.mem V), b.normal⟩, b.mem⟩

theorem exists_mix (rich : k.Rich) {A : Ω.Sub ι} (a : (k ⊔ x.range) A) (r : R.Countable) (p : 0 < ε) :
    ∃ (α : Type) (_ : Fintype α) (Q : Maass.Partition Ω α) (τ : α → Z) (σ : α → _) (B : _),
      (∀ i, x.range (Q i) ∧ On Rᶜ (Q i) ∧ Fixes x k (τ i) (σ i)) ∧ k B ∧ dist (Q.mix (σ · A)) B < ε := by
  obtain ⟨H, _, _, _, _, _, _, _, _, E, fix, h⟩ := Closure.exists_galois base
  obtain ⟨T, t, o⟩ := exists_on A
  obtain ⟨u, S, d, b, mem⟩ := h _ (r.union t)
  rw [Set.disjoint_union_left] at d
  replace o := On.mono o d.2.subset_compl_right
  obtain ⟨C, -, -, lim, val⟩ := (u.hasIntegral (E.continuous a).stronglyMeasurable b.on fun g => (E g).toPPoint.on a o).exists_seq
  obtain ⟨n, near⟩ := (Metric.tendsto_nhds.1 lim _ p).exists
  choose g e using fun Y : (C n).range => ((C n).mem_range.1 Y.2).elim fun t e => (val n t).imp fun _ h => h.trans e
  choose τ fix using fix
  refine ⟨(C n).range, inferInstance, u.partition (fun t => ⟨_, (C n).mem_range_self t⟩) fun Y => by
    simpa only [Set.preimage, Set.mem_singleton_iff, Subtype.ext_iff] using (C n).measurableSet_fiber Y, τ ∘ g, (E <| g ·), _,
    fun _ => ⟨mem _, On.mono (b.on _) d.1.subset_compl_left, fix _⟩, ((Theory.out Ω).normalFacts rich b).direct_image a o, near.trans_eq' ?_⟩
  congr 1
  simp only [Partition.mix, e, Label.sum, Label.partition, Set.preimage, Set.mem_singleton_iff, Subtype.ext_iff, Finset.univ_eq_attach]
  exact (Finset.sup_attach ..).symm

end

end SteinbergForms.Sheets
