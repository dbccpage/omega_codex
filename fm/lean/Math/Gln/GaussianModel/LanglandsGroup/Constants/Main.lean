import Gln.GaussianModel.LanglandsGroup.Constants.Closure
import Gln.GaussianModel.LanglandsGroup.Constants.ConstantsOfExtension
import Gln.GaussianModel.LanglandsGroup.Constants.StableGenerator.Main
import Gln.GaussianModel.LanglandsGroup.Group.Main
import Gln.GaussianModel.LanglandsGroup.AmbientFields.RationalPoint

namespace LanglandsGroupTheory.Constants
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Filter Topology
open SteinbergRankThree (SmallField)
open SteinbergRankThree.Constants.Small (Extends)

variable {L L' L₀ : Lin} [World L] [World L'] [World L₀] {Θ : Integers.Theta L} {Θ₀ : Integers.Theta L₀} {Y Z Z₀ : Flow} {N : Cover Θ Z}
  {M : Cover Θ Y} {N₀ : Cover Θ₀ Z₀} {F P : SubField L} {ι : Type} [Finite ι] {S : L.Sub ι} {𝔽 : SmallField N₀} {j : PartialFieldEmb 𝔽.field L}
  {f : Z →ₜ* Z₀} {q : Z.Hom Y}

theorem extends_self : Extends 𝔽 N₀ (.refl _) (.id _) := ⟨Function.surjective_id, fun _ => rfl, fun _ => rfl, fun _ => id, (𝔽.le ·), fun _ _ _ => rfl⟩

theorem extends_map (e : Extends 𝔽 N j f) {φ : Ext L L'} {N'} (k : Enlarges N φ N') : Extends 𝔽 N' (φ.toFieldEmbedding.compPartialFieldEmb j) f :=
  ⟨e.onto, e.pos, fun t => congrArg (φ ·) (e.theta t), fun x n => φ.neutral_iff.2 (e.const x n),
    fun x => k.field_eq.ge (SubField.sup_right ⟨_, e.mem x, rfl⟩), fun z _ x => (k.act z (e.mem x)).trans (congrArg (φ ·) (e.act z x))⟩

theorem agree_map {u y} (r : M.field ≤ agree (M.act y) (N.act u)) {φ : Ext L L'} {M' N'} (m : Enlarges M φ M') (n : Enlarges N φ N') :
    M'.field ≤ agree (M'.act y) (N'.act u) := by
  refine m.field_eq.le.trans (sup_le ?_ ?_)
  · intro _ _ _ x; exact ⟨⟨M'.act.constants_le x, N'.act.constants_le x⟩, (M'.act.const _ x).trans (N'.act.const _ x).symm⟩
  · rintro _ _ _ ⟨X, x, rfl⟩
    exact ⟨⟨m.field_eq.ge (SubField.sup_right ⟨X, x, rfl⟩), n.field_eq.ge (SubField.sup_right ⟨X, (r x).1.2, rfl⟩)⟩,
      (m.act y x).trans ((congrArg (φ ·) (r x).2).trans (n.act u (r x).1.2).symm)⟩

theorem rich_inf_constants_of_steadyGenerator (h : IsBase N F) (O : SteadyGenerator F M) : (O.old ⊓ constants O.L₁).Rich := by
  let σ : PartialFieldEmb (O.old ⊓ constants O.L₁) _ := O.emb.restrict inf_le_left
  have lo : (F ⊓ constants L).upow O.𝒰 ≤ σ.range := fun _ _ _ x => (O.const_compatibility x).imp fun _ => and_assoc.2
  exact Twist.rich_of_rich_range σ ⟨(h.packings.upow _).mono lo, (h.swaps.upow _).mono lo (σ.range_le.2 fun _ _ _ x => O.range_le (O.emb.range_self x.1))⟩

theorem IsBase.exists_galois [HasCopies L] (h : IsBase N F) (r : ∀ u, M.field ≤ agree (M.act (q u)) (N.act u)) (lo : F ≤ P)
    (rich : (P ⊓ constants L).Rich) (s : M.field S) (old : ∀ t, P (M.act (Y.real t) S)) (steady : Steady M S)
    (generates : ∀ g, Y.pos g = 0 → M.act g S = S → g = 1) : ∃ E, IsGaloisExt (P ⊓ constants L ⊔ F) E ∧ E S := by
  let Q := ⨅ t, (N.act (Z.real t)).preimage P
  have mem {ι : Type} [Finite ι] {X : L.Sub ι} : Q X ↔ N.field X ∧ ∀ t, P (N.act (Z.real t) X) := by simp [Q, forall_and]
  let π : Z.ker →* Y.ker := ((q : Z →* Y).comp Z.ker.subtype).codRestrict _ fun g => (q.pos_map g).trans g.2
  let G := (fixing N F).map π
  have : CompactSpace G := isCompact_iff_compactSpace.1 (isClosed_fixing.isCompact.image (((map_continuous q).comp continuous_subtype_val).subtype_mk _))
  refine ⟨_, isGaloisExt_of_hulls (subExt M.galExt G) (hasPackings (Θ.constants_le.trans (le_fixedBy ..))) s
    (fun η p => (steady η p).imp fun _ => And.imp_right (continuous_subtype_val.tendsto (1 : G)).eventually)
    (fun g e => Subtype.ext (Subtype.ext (generates _ g.1.2 e))) (h.sup_property_of_left (inf_le_inf_right _ lo) rich) fun _ _ X x => ?_,
    SubField.sup_right (SubField.mem_iSup 1 (by rw [GalExt.one_apply _ s]; exact SubField.single_self S))⟩
  have m := x.mem s
  have := h.hull_mem (P := Q) (fun _ _ _ x => mem.2 ⟨h.le x, fun _ => lo (h.act_mem _ x)⟩) (fun _ _ _ x => (mem.1 x).1)
    (fun t _ _ _ x => ⟨(mem.1 x).1, mem.2 ⟨N.act.mem _ (mem.1 x).1, fun t' => by rw [N.act.apply_apply _ _ (mem.1 x).1, ← Z.real_add]; exact (mem.1 x).2 _⟩⟩)
    (x.mem (mem.2 ⟨(r 1 s).1.2, fun t => by rw [← (agree_apply.1 (r _ s)).2, q.map_real]; exact old t⟩))
  rw [h.hull_eq (r 1 m).1.2, (π.subgroupMap_surjective _).iSup_congr (g := (subExt M.galExt G · X)) _ fun g => (r g m).2] at this
  refine SubField.mono (sup_le_sup_right ?_ F) this
  intro _ _ X x
  exact ⟨N.act.const _ x.2 ▸ (mem.1 x.1).2 0, x.2⟩

theorem Interpolates.generator_mem [Integers.Large L₀] [Integers.Large L] (h : Interpolates 𝔽) (absolute : IsAbsolute N₀) (e : Extends 𝔽 N j f)
    (r : ∀ u, M.field ≤ agree (M.act (q u)) (N.act u)) (O : SteadyGenerator j.range M) : (constants O.L₁ ⊔ (O.ext.toFieldEmbedding.compPartialFieldEmb j).range) O.S := by
  obtain ⟨N₁, k₁⟩ := exists_enlarges N O.keeps
  have rich := rich_inf_constants_of_steadyGenerator (h.isBase e) O
  have base := h.isBase (extends_map e k₁)
  have lo : (O.ext.toFieldEmbedding.compPartialFieldEmb j).range ≤ O.old := (PartialFieldEmb.range_le _).2 fun _ _ _ x => (O.extension_mem_subfield (j.range_self x)).1
  obtain ⟨E, galois, s⟩ := base.exists_galois (fun u => agree_map (r u) O.enlarges k₁) lo rich O.mem O.translate_mem_subfield O.steady O.generates
  obtain ⟨ξ, point⟩ := HostFields.exists_point 𝔽
  obtain ⟨L₂, _, _, φ, σ, keeps, into⟩ := exists_constants Θ₀ O.le_atTop (ξ.comp j.symm fun _ _ _ => j.symm_mem) fun _ _ _ x => (point (j.symm_mem x)).1
  obtain ⟨N₂, k₂⟩ := exists_enlarges N₀ keeps
  suffices ∃ E ≤ constants O.L₁ ⊔ (O.ext.toFieldEmbedding.compPartialFieldEmb j).range, IsClosure (O.old ⊓ constants O.L₁ ⊔ (O.ext.toFieldEmbedding.compPartialFieldEmb j).range) E from
    this.elim fun _ k => k.1 (k.2.le galois s)
  refine h.exists_closure (extends_map e k₁) (extends_map extends_self k₂) (k₂.isAbsolute keeps absolute) (k₂.field_eq.le.trans (sup_le le_sup_left ?_))
    (σ.comp (O.emb.restrict inf_le_left) fun _ _ _ x => O.range_le (O.emb.range_self x.1)) inf_le_right
    ((PartialFieldEmb.range_le _).2 fun _ _ _ x => into.1 _ (O.range_le (O.emb.range_self x.1))) rich fun _ _ X x n => ?_
  · refine (SubField.gc _).l_le (h.generate.trans (sup_le ?_ ?_)) <;> intro _ _ X x
    exacts [SubField.sup_left (φ.neutral_iff.2 x), SubField.sup_right ⟨X, x, rfl⟩]
  · obtain ⟨o, eq⟩ := O.extension_mem_subfield (j.range_self x)
    exact ⟨⟨o, O.ext.neutral_iff.2 (e.const x n)⟩, by simp [eq, into.2 _ (j.range_self x), x, (point x).2 n]⟩

instance noNewCovers : NoNewCovers := by
  refine ⟨fun {L _ _ Θ Z N} absolute theta => (eventually_interpolates N theta).mono fun 𝔽 h H old => ?_⟩
  have base := h.isBase H.contains
  suffices one : ∀ g ∈ fixing H.N H.emb.range, g.1 = 1 by
    refine le_antisymm ?_ (base.stable le_rfl).le
    exact fun _ _ X x => base.mem_of_fixing x fun g m => by rw [one g m, H.N.act.one_apply x]
  intro g m
  by_contra ne
  obtain ⟨Y, q, lie, small⟩ := exists_lie_hom (compl_singleton_mem_nhds (Ne.symm ne))
  obtain ⟨M, mem, act⟩ := H.N.exists_quotient q
  have r u : M.field ≤ agree (M.act (q u)) (H.N.act u) := fun _ _ _ x => ⟨⟨x, (mem.1 x).1⟩, act u x⟩
  obtain ⟨O⟩ := old M lie
  obtain ⟨N₁, k⟩ := exists_enlarges H.N O.keeps
  have le := (h.isBase (extends_map H.contains k)).le
  refine small g (O.generates _ ((q.pos_map g).trans g.2) <| (agree_map (r g) O.enlarges k O.mem).2.trans <|
    act_of_fixing le ((mem_fixing le).2 ?_) (h.generator_mem absolute H.contains r O)) rfl
  rintro _ _ _ ⟨X, x, rfl⟩
  exact (k.act g (H.contains.mem x)).trans (congrArg (O.ext ·) ((mem_fixing base.le).1 m (H.emb.range_self x)))

end LanglandsGroupTheory.Constants
