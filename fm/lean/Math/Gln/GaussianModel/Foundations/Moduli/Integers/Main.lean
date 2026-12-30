import Gln.GaussianModel.Foundations.Moduli.Integers.Copies
import Gln.GaussianModel.Foundations.Moduli.Invariant.FlowAction

noncomputable section
namespace GaussianFoundations.Moduli
open Filter Topology Galois Set Tripod SmoothCurve GaussianFoundations.Flow Integers SpecZ

theorem integersAreSmooth : IntegersAreSmooth := fun _ _ _ Θ =>
  have ⟨L, _, _, _, ⟨R⟩⟩ := exists_specZ Θ
  ⟨L, _, _, _, R.ext, R.smooth, R.keeps.slopes, R.swaps, (SubField.gc _).l_le fun _ _ _ => R.const, R.field_eq,
    fun t ξ => (R.tr_theta (line.real ξ) t).symm, R.hasChar⟩

variable {L₀ L : Lin} [World L₀] [HasCopies L₀] [World L] [Sheaves L] [Places L] (Θ : Theta L₀) [Tripod.Theory] [Converges] [InfinitelyMany]

structure SpecZ.IsType (T : TripodRankType L₀) : Prop where
  flow (ξ) : TripodRankType.Takes (Θ.cover.act (line.real ξ)) T (T.rescale (Real.exp_pos (-ξ)))
  moves : ¬T.field (constants L₀) ≤ constants L₀
  meet {L : Lin} [World L] [Sheaves L] [Places L] (c : SmoothCurve L) (e : PartialFieldEmb (constants L₀) L) : e.range ≤ c.consts →
    ∃ (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω) (ρ : PartialFieldEmb Θ.field Ω) (σ : PartialFieldEmb c.field Ω),
      (∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L₀.Sub ι⦄, Neutral X → σ (e X) = ρ X) ∧ TripodRankType.Takes ρ T (c.tangentType (c.embed σ))

theorem SpecZ.exists_type : ∃ T, IsType Θ T := by
  obtain ⟨L, _, _, _, ⟨R⟩⟩ := exists_specZ Θ
  obtain ⟨s, O, alg, tied⟩ := (allOrbits R.smooth).exists_seq
  obtain ⟨ι, _, X, ξ, x, moves⟩ := R.smooth.flowing_moduli.moves
  obtain ⟨D, const, count, mem⟩ := TripodRankType.exists_countable x
  obtain ⟨a, alg, sub, packs, mimics⟩ := have := R.ext.neBot_copies R.keeps R.swaps
    ((eventually_countable_forall.2 fun j => R.eventually_over (alg j)).and <| (R.eventually_le (const.trans R.smooth.consts_le) count).and <|
      R.eventually_packings.and R.eventually_mimics).exists
  have part {ι : Type} [Finite ι] {X : L.Sub ι} (m : R.part a X) := (R.part_apply a).1 m
  let b : PartialFieldEmb (R.part a) L₀ := (Absolute.copyEmb a).restrict (R.part_le a)
  obtain ⟨has, self⟩ := tied (x := R.smooth.self) (Moved.embed _)
  have V j : ((tripodFamilyAtStage R.smooth (s j)).value (R.smooth.self ·)).In (R.part a).toClass := (alg j).value_in fun _ => id
  have W j := (V j).map (Q := Θ.field.toClass) (f := (b ·)) fun _ m => (part m).2.2.1
  have cauchy := self.left.map_of_in V V b
  have value {Ω : Lin} [Tensor Ω] (ρ : PartialFieldEmb Θ.field Ω) j :
      (((tripodFamilyAtStage R.smooth (s j)).value (R.smooth.self ·)).map (b ·)).map (ρ ·) = (tripodFamilyAtStage R.smooth (s j)).value fun X => ρ (a X) :=
    (alg j).map_value (ρ.comp b fun _ _ _ m => (part m).2.2.1).toPHom fun _ m => ⟨m, rfl⟩
  refine ⟨TripodRankType.lim atTop fun j => ((tripodFamilyAtStage R.smooth (s j)).value (R.smooth.self ·)).map (b ·), fun ξ => ?_, fun le => moves ?_, fun c e le => ?_⟩
  · have := (((O.tied has ξ).swap (Real.exp_pos ξ)).same.map_of_in (fun j => (alg j).value_in fun _ m => (R.copy_flow a ξ m).1)
      (fun j => (V j).rescale _) b).lim_eq
    rw [← TripodRankType.lim_rescale]
    refine (congrArg _ ?_).mpr (cauchy.takes W (Θ.cover.act (line.real ξ)))
    refine (Real.exp_neg ξ ▸ this).symm.trans (congrArg _ (funext fun j => .trans ?_ (value _ j).symm))
    exact (alg j).map_value b.toPHom fun _ m => ⟨(R.copy_flow a ξ m).1, ((part m).2.2.2 _).2⟩
  · have takes := self.left.takes V b
    rw [self.same.lim_eq, funext (slab_value_eq_tripod _ · _)] at takes
    replace mem := mem (R.smooth.consts ⊓ R.part a) (le_inf const sub)
    have n : Neutral (a X) := le (TripodRankType.field_mono (by rintro _ _ _ ⟨Y, y, rfl⟩; exact a.neutral (part y.2).2.1 (R.curve.C.neutral y.1))
      ((takes.range_field packs inf_le_right).le ⟨X, mem, rfl⟩))
    obtain ⟨-, d, -, h⟩ := part (takes.left.field_le packs inf_le_right mem)
    exact (a.emb.eq_iff (h _).1 d).1 ((h _).2.trans (Θ.cover.act.const _ n))
  obtain ⟨K, _, _, i, e', comm⟩ := R.exists_amalgam e
  have into : R.part a ≤ (R.copy a).preimage R.smooth.field := fun _ _ _ m => ⟨m, R.alg (part m).2.2.1⟩
  obtain ⟨Ω, _, _, j, σ', σ, k', k, -, same⟩ := (O.copy (R.copy a) alg (fun _ _ _ m => (part m).1) into fun ξ _ _ _ => R.copy_flow a ξ).meet (allOrbits c)
    (e'.restrict fun _ _ _ => R.curve.C.neutral) (i.toPartialFieldEmb _) <|
    ((Nat.frequently_atTop_iff_infinite.2 (InfinitelyMany.out c)).and_eventually (eventually_prime (exists_of_likely (R.likely_length.and mimics)))).mono
      fun p ⟨char, h⟩ => by
        obtain ⟨v, len, Ω, _, _, y, moved, m⟩ := h char.1
        refine ⟨⟨char.1, v, 1, by simpa using len, fun _ _ x t => ⟨Ω, _, ‹_›, y, (tied moved).1, fun _ _ X Y p q => .trans ?_ (m p q)⟩⟩, hasChar_all char⟩
        simpa [excess_eq_rank_sub_rank_inf₂, x.rk_eq (into p).2] using t (into p).2 (into q).2
  let ρ := σ'.comp (R.ext.toFieldEmbedding.toPartialFieldEmb Θ.field) fun _ _ _ => R.alg
  refine ⟨Ω, _, ‹_›, ρ, σ, fun _ _ X n => (k (le ⟨X, n, rfl⟩)).trans ((k' (R.const n)).trans (congrArg (j ·) (comm n))).symm, ?_⟩
  convert cauchy.takes W ρ
  simp only [value, tangentType, ← slab_value_eq_tripod]
  exact same.lim_eq.symm

variable {Θ} in
omit [Tripod.Theory] [Converges] [InfinitelyMany] in
theorem SpecZ.IsType.field_eq {T} (h : IsType Θ T) : T.field (constants L₀) = Θ.field := by
  have packs := Integers.hasPackings Θ.constants_le
  have le := (h.flow 0).left.field_le packs Θ.constants_le
  refine le.antisymm (theta_le (lt_of_le_not_ge TripodRankType.le_field h.moves) le fun ξ ι _ X m => into_apply.2 ⟨le m, ?_⟩)
  rw [← TripodRankType.field_rescale (Real.exp_pos (-ξ))]
  refine TripodRankType.field_mono ?_ (((h.flow ξ).range_field packs Θ.constants_le).le ⟨X, m, rfl⟩)
  rintro _ _ _ ⟨Y, n, rfl⟩
  exact (Θ.cover.act.const _ n).symm.subst n

theorem SmoothCurve.exists_integers (c : SmoothCurve L) (e : PartialFieldEmb (constants L₀) L) (le : e.range ≤ c.consts) :
    ∃ τ : PartialFieldEmb Θ.field L, Extends τ e ∧ τ.range = (c.tangentType c.self).field e.range ∧ c.moduli = c.consts ⊔ τ.range ∧
      ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L₀.Sub ι⦄ (ξ), Θ.field X → τ (Θ.cover.act (line.real ξ) X) = c.flow ξ (τ X) := by
  obtain ⟨T, h⟩ := exists_type Θ
  obtain ⟨Ω, _, _, ρ, σ, k, takes⟩ := h.meet c e le
  have packs := Integers.hasPackings Θ.constants_le
  have const {ι : Type} [Finite ι] {X : L₀.Sub ι} (n : Neutral X) : c.C (e X) := le ⟨X, n, rfl⟩
  have same {ι : Type} [Finite ι] (r : InvariantExpression L₀ ι) (n : Neutral r.rel) (s) :
      c.field ((r.map e).shadow (c.tangentType c.self) s) ∧ σ ((r.map e).shadow (c.tangentType c.self) s) = ρ (r.shadow T s) := by
    simpa only [(takes.shadow packs r (Θ.constants_le n) s).2, InvariantExpression.map, k n] using
      (c.takes σ).shadow c.packings_field (r.map e) (c.alg_of_const (const n)) s
  have mem {ι : Type} [Finite ι] (r : InvariantExpression L₀ ι) (n : Neutral r.rel) (s) : Θ.field (r.shadow T s) := h.field_eq.le (TripodRankType.shadow_mem r n s)
  have gen {M} (l : constants L₀ ≤ M) m := h.field_eq.ge.trans (TripodRankType.field_le l m)
  obtain ⟨τ, t⟩ := SpecZ.exists_factor ρ σ fun _ _ _ ⟨X, m, x⟩ => x ▸ (gen (M := into ρ σ.range)
    (fun _ _ X n => ⟨Θ.constants_le n, _, c.alg_of_const (const n), k n⟩) (fun _ _ r n s => ⟨mem r n s, _, same r n s⟩) m).2
  have eq {ι : Type} [Finite ι] {X : L₀.Sub ι} {Y} (m : Θ.field X) (h : c.field Y ∧ σ Y = ρ X) : τ X = Y :=
    (σ.eq_iff (t m).1 h.1).1 ((t m).2.trans h.2.symm)
  have ext : Extends τ e := fun _ _ X n => eq (Θ.constants_le n) ⟨c.alg_of_const (const n), k n⟩
  have inv {ι : Type} [Finite ι] (r : InvariantExpression L₀ ι) (n : Neutral r.rel) (s) := eq (mem r n s) (same r n s)
  have range : τ.range = (c.tangentType c.self).field e.range := by
    refine le_antisymm ?_ (TripodRankType.field_le (fun _ _ _ ⟨X, n, x⟩ => ⟨X, Θ.constants_le n, (ext n).trans x⟩) ?_)
    · rintro _ _ _ ⟨X, m, rfl⟩
      refine (gen (M := into τ ((c.tangentType c.self).field e.range)) (fun _ _ X n => ⟨Θ.constants_le n, TripodRankType.le_field (k := e.range) ⟨X, n, (ext n).symm⟩⟩)
        (fun _ _ r n s => into_apply.2 ⟨mem r n s, ?_⟩) m).2
      rw [inv r n s]; exact TripodRankType.shadow_mem (k := e.range) (r.map e) ⟨_, n, rfl⟩ s
    rintro ι _ r ⟨K, n, h⟩ s
    exact ⟨_, mem { r with rel := K } n s, (inv { r with rel := K } n s).trans (by simp only [InvariantExpression.map, h])⟩
  have sub : c.consts ⊔ τ.range ≤ c.moduli := sup_le c.consts_le_moduli (range ▸ TripodRankType.field_mono le)
  refine ⟨τ, ext, range, sub.antisymm' fun _ _ X m => ?_, fun ι _ X ξ m => ?_⟩
  · have l := sub.trans c.moduli_le
    have k : (σ.restrict c.consts_le).range ≤ (σ.restrict l).range := fun _ _ _ => .imp fun _ => .imp_left SubField.sup_left
    obtain ⟨Y, y, e⟩ := (takes.right.mono (F' := (σ.restrict l).range) fun _ _ _ ⟨X, m, e⟩ => ⟨τ X, SubField.sup_right ⟨X, m, rfl⟩, (t m).2.trans e⟩).field_le
      (.mono (hasPackings_range (σ.restrict c.consts_le) c.C.ample.packing) k) k ((c.range_moduli σ).le ⟨X, m, rfl⟩)
    exact (σ.eq_iff (l y) (c.moduli_le m)).1 e ▸ y
  refine (gen (M := agree (τ.comp (Θ.cover.act (line.real ξ)) fun _ _ _ => Θ.cover.act.mem _) ((c.translation ξ).comp τ fun _ _ _ m => (t m).1))
    (fun _ _ X n => agree_apply.2 ⟨and_self_iff.2 (Θ.constants_le n), ?_⟩) (fun _ _ r n s => agree_apply.2 ⟨and_self_iff.2 (mem r n s), ?_⟩) m).2
  all_goals change τ (Θ.cover.act _ _) = c.flow ξ (τ _)
  · simp [Θ.cover.act.const _ n, ext n, const n]
  · simp only [inv r n, c.flow_shadow (r.map e) (const n), ((h.flow ξ).shadow packs r (Θ.constants_le n) s).2,
      InvariantExpression.map, Θ.cover.act.const _ n]
    exact inv (r.rescale (Real.exp_pos (-ξ))) n s

theorem SmoothCurve.IsModuli.integers {c : SmoothCurve L} {M} (h : c.IsModuli M) (e : PartialFieldEmb (constants L₀) L) (le : e.range ≤ c.consts) :
    ∃ τ : PartialFieldEmb Θ.field L, Extends τ e ∧ M = c.consts ⊔ τ.range ∧ ∀ t ξ, τ (Θ.A (t + ξ)) = c.flow ξ (τ (Θ.A t)) :=
  have ⟨τ, ext, _, gen, flow⟩ := c.exists_integers Θ e le
  ⟨τ, ext, (c.isModuli_iff.1 h).trans gen, fun t ξ => by simpa [Θ.cover.act_theta] using flow ξ (Θ.mem t)⟩

theorem corollary93 : ConstantsIsomorphismExtends := by
  intro L L' _ _ _ _ Θ Θ' e onto
  obtain ⟨K, _, _, _, ⟨R⟩⟩ := exists_specZ Θ'
  have le : (R.ext.toFieldEmbedding.toPartialFieldEmb (constants L')).range ≤ R.smooth.consts := fun _ _ _ ⟨_, n, e⟩ => e ▸ R.const n
  have same : (R.ext.toFieldEmbedding.compPartialFieldEmb e).range = (R.ext.toFieldEmbedding.toPartialFieldEmb (constants L')).range := by ext; simp [PartialFieldEmb.range_apply, ← onto]
  obtain ⟨ρ, ext, range, -, flow⟩ := R.smooth.exists_integers Θ _ (same.trans_le le)
  obtain ⟨σ, ext', range', -, flow'⟩ := R.smooth.exists_integers Θ' _ le
  rw [same, ← range'] at range
  obtain ⟨τ, t⟩ := SpecZ.exists_factor ρ σ range.le
  have eq {ι : Type} [Finite ι] {X : L.Sub ι} {Y} (m : Θ.field X) (y : Θ'.field Y) (h : ρ X = σ Y) : τ X = Y := (σ.eq_iff (t m).1 y).1 ((t m).2.trans h)
  have iso : τ.range = Θ'.field := SubField.ext fun _ _ Y =>
    ⟨fun ⟨_, m, e⟩ => e ▸ (t m).1, fun y => (range.ge ⟨Y, y, rfl⟩).imp fun _ h => ⟨h.1, eq h.1 y h.2⟩⟩
  refine ⟨τ, fun _ _ X n => ?_, iso, ⟨Θ'.cover.toAbove, fun s ξ => eq (Θ.mem _) (Θ'.cover.act.mem _ (t (Θ.mem s)).1) ?_⟩,
    fun N N' G G' _ _ _ _ _ _ _ _ _ _ => exists_equiv τ iso (rich Θ.constants_le) (rich Θ'.constants_le)⟩
  · have n' := onto.le ⟨X, n, rfl⟩
    exact eq (Θ.constants_le n) (Θ'.constants_le n') ((ext n).trans (ext' n').symm)
  · rw [flow' ξ (t (Θ.mem s)).1, (t (Θ.mem s)).2, ← flow ξ (Θ.mem s), Θ.cover.act_theta]; rfl

end GaussianFoundations.Moduli
