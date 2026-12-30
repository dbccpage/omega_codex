import Gln.GaussianModel.SteinbergForms.Model.Defs
import Gln.GaussianModel.SteinbergForms.Legs.Germs
import Gln.GaussianModel.SteinbergForms.Theta.Value
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Galois.CountableParts

noncomputable section

namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Motives Maass Filter Topology CM
open RankTwoForms (IsPart finitary)

theorem _root_.RankTwoForms.IsPart.of_image {K L : Lin} [Tensor K] [Complete K] [Tensor L] {N : SubField K} (j : SitedFieldEmbedding K L) (h : IsPart (N.image j)) : IsPart N := by
  obtain ⟨I, _, s, _, A, f, e⟩ := h
  choose B m r using fun i => e.ge (SubField.gen_self A i)
  obtain rfl := funext r
  refine ⟨I, ‹_›, s, ‹_›, B, fun i => (f i).imp fun _ => .imp_right j.on_iff.1, le_antisymm ?_ (SubField.gen_le.2 m)⟩
  intro ι _ X x
  have l : N.image j ≤ (SubField.gen B).image j := e.trans_le (SubField.gen_le.2 fun i => ⟨_, SubField.gen_self B i, rfl⟩)
  obtain ⟨Y, y, k⟩ := l (X := j X) ⟨X, x, rfl⟩
  exact j.eq_iff.1 k ▸ y

variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] [Legs.Claims O.W] (C : TrueCover O) [C.Large] {p : NeutralPattern O} {S : Set Site} {J : Set (NeutralPattern O)}

omit [Sheaves O.L] [Places O.L] [Legs.Claims O.W] in
theorem Model.on_val (h : p.In (On S)) (x) : On S (p.val x) :=
  Theta.Pattern.on_value _ ⟨fun a => (constants O.L).incl.on (h.mark a), fun V => (constants O.L).incl.on (h.label V)⟩

theorem Model.on_cmValue (c : S.Countable) (h : p.In (On S)) (x l) : On S (C.cmValue x p l) := (on_iff c).2 fun g e =>
  have t : Tendsto Prod.fst (C.along x.emb) (remote C.Z) := tendsto_comap.mono_left inf_le_left
  Tends.unique t (by simpa only [On.fixed (Model.on_val h _) e] using Tends.perm t (C.tends_cmValue x p l) g) (C.tends_cmValue x p l)

namespace Scope

@[simps] def full (h : ∀ p ∈ J, p.AtLevel) : Scope C (LegField C.N) where
  incl := .id _
  base := ⟨fun u => ((legs C.N).act u).after (.id _) (by simp), fun _ => (legs C.N).act.one_apply (by simp),
    fun u v _ => (legs C.N).act.mul_apply u v (by simp), fun _ => (legs C.N).act.continuous (by simp)⟩
  incl_base _ _ := rfl
  patterns := J
  level := h _
  value_mem _ _ := SitedFieldEmbedding.range_self (.id _) _
  old _ l := show Maass.old C.farLegs.emb.range _ from C.farLegs.range_emb ▸ C.farValue_from_base_field _ l

theorem exists_small (level : ∀ p ∈ J, p.AtLevel) (c : J.Countable) (fin : ∀ p ∈ J, ∃ S : Set Site, S.Finite ∧ p.In (On S))
    {K : SubField (LegField C.N)} (part : IsPart K) :
    ∃ (E : Lin) (_ : Tensor E) (_ : Complete E) (_ : IsRich E) (𝔰 : Scope C E), 𝔰.patterns = J ∧ IsPart 𝔰.incl.range ∧ K ≤ 𝔰.incl.range := by
  have := c.to_subtype
  let ρ := (full C level).base
  let j := C.farLegs.emb
  have const {ι : Type} [Finite ι] (u) {X : O.L.Sub ι} (x : Neutral X) : ρ u ((legs C.N).fst X) = (legs C.N).fst X :=
    ((legs C.N).act_fst u (C.N.act.constants_le x)).trans (congrArg _ (C.N.act.const _ x))
  obtain ⟨I, _, s, _, A, f, e⟩ : IsPart (K ⊔ ⨆ p : J, .gen (C.cmValue .std p)) := part.sup <| .iSup fun p =>
    .of_separable (TopologicalSpace.isSeparable_range (C.continuous_cmValue ..)) fun l =>
      (fin p p.2).imp fun _ h => ⟨h.1, Model.on_cmValue C h.1.countable h.2 ..⟩
  let V : SubField C.FarSpace := ⨆ i, .gen fun u => j (ρ u (A i))
  have v : IsPart V := .iSup fun i => .of_separable (TopologicalSpace.isSeparable_range (j.continuous.comp (ρ.continuous (A i)))) fun u =>
    (f i).imp fun _ h => ⟨h.1, j.on ((ρ u).on h.2)⟩
  have le : V ≤ j.range := iSup_le fun _ => SubField.gen_le.2 fun _ => j.range_self _
  have w : IsPart (⨆ p : J, .gen (C.farValue p)) := .iSup fun p => .of_separable (TopologicalSpace.isSeparable_range (C.continuous_farValue _)) fun l =>
    (fin p p.2).imp fun _ h =>
      have : HasLim fun y : C.FarPoint => p.1.val (far O.W y.g y.frame l) := .of_on h.1.countable fun _ => Model.on_val h.2 _
      ⟨h.1, on_ultralimit (.of_forall fun _ => Model.on_val h.2 _)⟩
  let κ := C.farLegs.fst.restrict C.N.act.constants_le
  have old := C.farLegs.field_le_of_neutral (k := κ.range) fun _ _ _ x => κ.range_self x
  obtain ⟨N, neutral, q, rich, o⟩ := ((RankTwoForms.merges_constants O.L).range κ).exists_isPart_rich_le (v.sup w)
    (sup_le (le.trans (C.farLegs.range_emb.trans_le old)) (iSup_le fun p => SubField.gen_le.2 fun l => Nullstellensatz.Constants.auxiliary_comparison old (C.farValue_from_base_field p l)))
  have k ⦃ι : Type⦄ [Finite ι] ⦃X : C.FarSpace.Sub ι⦄ (x : N X) : ∃ Y, j Y = X ∧ ∀ u, ρ u Y = Y := by
    obtain ⟨X, y, rfl⟩ := neutral x
    exact ⟨_, C.farLegs.emb_fst (C.N.act.constants_le y), fun u => const u y⟩
  let E := (N ⊔ V).preimage j
  have image : E.image j = N ⊔ V := le_antisymm (by rintro _ _ _ ⟨X, x, rfl⟩; exact x) <| by
    intro ι _ X x
    obtain ⟨X, -, rfl⟩ := (sup_le (fun _ _ _ x => j.range_apply.2 ((k x).imp fun _ => And.left)) le : N ⊔ V ≤ j.range) x
    exact ⟨X, x, rfl⟩
  have gen (i u) : E (ρ u (A i)) := SubField.sup_right (SubField.mem_iSup i (SubField.gen_self (fun u => j (ρ u (A i))) u))
  have stable {ι : Type} [Finite ι] (u) {X : (LegField C.N).Sub ι} (x : E X) : E (ρ u X) := by
    obtain ⟨Y, y, e⟩ := (sup_le (by intro ι _ X x; obtain ⟨Y, rfl, e⟩ := k x; exact ⟨Y, show E (ρ u Y) from (e u).symm ▸ SubField.sup_left x, rfl⟩)
      (iSup_le fun i => SubField.gen_le.2 fun w => ⟨_, show E (ρ u (ρ w (A i))) from ρ.mul_apply w u (A i) ▸ gen i _, rfl⟩) :
        N ⊔ V ≤ (E.preimage (ρ u)).image j) x
    exact j.eq_iff.1 e ▸ y
  have big := sup_le_iff.1 (e.trans_le (SubField.gen_le.2 fun i => ρ.one_apply (A i) ▸ gen i 1) : _ ≤ E)
  have r : E.Rich := ⟨.of_image j (rich.packings.mono (le_sup_left.trans image.ge)), .of_image j <|
    (Nullstellensatz.Constants.swaps_baseConstants rich.swaps).mono (le_sup_left.trans image.ge) (image.trans_le (sup_le le_baseConstantPart (le_sup_left.trans o)))⟩
  let τ : PAction (C.Z × C.Z) E :=
    { toFun u := (ρ u).toPartialFieldEmb E, mem := stable, one_apply _ := ρ.one_apply _, mul_apply u w _ _ := ρ.mul_apply u w _, continuous _ := ρ.continuous _ }
  refine ⟨E.lin, _, inferInstance, r.isRich_lin, ⟨E.incl, τ.toAction, τ.incl_toAction, J, level _,
    fun m l => E.range_incl.ge (big.2 (SubField.mem_iSup ⟨_, m⟩ (SubField.gen_self (C.cmValue .std _) l))), fun m l => ?_⟩, rfl,
    E.range_incl.symm ▸ IsPart.of_image (N := E) j (image ▸ q.sup v), big.1.trans E.range_incl.ge⟩
  refine Nullstellensatz.Constants.auxiliary_comparison (fun _ _ X x => le_baseConstantPart ?_) (o (SubField.sup_right (SubField.mem_iSup ⟨_, m⟩ (SubField.gen_self (C.farValue _) l))))
  obtain ⟨Y, rfl, -⟩ := k x
  obtain ⟨Z, rfl⟩ := E.exists_incl (X := Y) (SubField.sup_left x)
  exact SitedFieldEmbedding.range_self _ Z

end Scope
end SteinbergForms
