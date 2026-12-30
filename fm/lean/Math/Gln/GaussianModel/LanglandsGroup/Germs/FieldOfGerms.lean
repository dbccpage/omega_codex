import Gln.GaussianModel.LanglandsGroup.Germs.Statement
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.SmallField.Covers

namespace LanglandsGroupTheory.Germs
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Filter Topology SteinbergRankThree.Constants.Small
open SteinbergRankThree (SmallField)
open Statement (AreGerms)

variable {L k K Ω : Lin} [World L] [Tensor k] [Tensor K] [Tensor Ω] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} {𝔽 : SmallField N}
  {A : ℝ → L.Sub Unit} (mem : ∀ t, 𝔽.field (A t)) (act : ∀ z t, N.act z (A t) = A (t + Z.pos z))

theorem tendsto_real : Tendsto Z.real atTop (cocompact Z) := Z.isometry_real.isClosedEmbedding.tendsto_cocompact.mono_left atTop_le_cocompact

section
include mem act

theorem areGerms {c : SubField K} {ξ : PartialFieldEmb 𝔽.field K} {j : PartialFieldEmb c Ω} {σ : PartialFieldEmb 𝔽.field Ω}
    (h : ∀ ⦃ι : Type⦄ [Finite ι] ⦃B : L.Sub ι⦄ ⦃X⦄, 𝔽.field B → c X → Tendsto (fun x => rk (ξ (N.act (Z.real x) B) ⊓ X)) atTop (𝓝 (rk (σ B ⊓ j X)))) :
    AreGerms c (fun x => ξ (A x)) j fun t => σ (A t) := fun _ _ e => by
  have m (B : ℝ → L.Sub Unit) (b : ∀ t, 𝔽.field (B t)) a : 𝔽.field (perm (e.g a).1 (B (e.g a).2)) := 𝔽.field.perm_mem _ (b _)
  have block {K : Lin} [Tensor K] (ξ : PartialFieldEmb 𝔽.field K) : ξ (.sigma fun a => perm (e.g a).1 (A (e.g a).2)) = .sigma fun a => perm (e.g a).1 (ξ (A (e.g a).2)) := by
    rw [PHom.map_sigma _ (m A mem)]; simp only [ξ.map_perm _ (mem _)]
  have test {X} (x : c X) := h (𝔽.field.sigma (m A mem)) x
  simp only [← translated_apply, block] at test
  simp only [translated_apply, act, Flow.pos_real, add_comm (e.g _).2] at test
  simp only [Expr.rk_eval, j.rk_eq (c.comap e.const)]
  exact ((test (c.map e.const)).sub (test (c.comap e.const))).add_const _

theorem areGerms_self (tests : HasLimitTypesAtInfinity 𝔽) {ξ : PartialFieldEmb 𝔽.field L} (fix : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, 𝔽.field X → Neutral X → ξ X = X) :
    AreGerms (constants L) (fun x => ξ (A x)) (.refl _) A := areGerms (σ := .refl _) mem act fun _ _ B X b n => by
  have e z : rk (N.act z B ⊓ X) = rk (B ⊓ X) := by
    rw [← (N.act z).rk_eq (N.field.inf (𝔽.le b) (N.act.constants_le n)), PHom.map_inf _ (𝔽.le b) (N.act.constants_le n), N.act.const z n]
  exact tendsto_iff_dist_tendsto_zero.2 <| by
    simpa [e] using tests (.id L) (.id L) (ξ := ξ) (ξ' := .refl _) (fun _ _ X x n => ⟨X, fix x n, rfl⟩) b X tendsto_real tendsto_real

theorem areGerms_enlargement [Complete k] (flat : IsFlat 𝔽) (𝓔 : Enlargement 𝔽 k K) {ξ : PartialFieldEmb 𝔽.field k} (base : 𝓔.Over ξ) :
    AreGerms ⊤ (fun x => ξ (A x)) (𝓔.const.toPartialFieldEmb ⊤) fun t => 𝓔.old (A t) :=
  areGerms mem act fun _ _ _ X b _ => (flat.tendsto 𝓔 (.id k) ξ base b X).comp tendsto_real

end

variable [Complete k] [IsRich k] [Complete K] (𝓔 : Enlargement 𝔽 k K)

section
include mem act

theorem nonempty_galExt (cover : IsCover 𝔽) (gen : thetaField 𝔽 ≤ (𝔽.field ⊓ constants L).adjoin A) :
    Nonempty (GalExt (𝓔.const.range.adjoin fun t => 𝓔.old (A t)) ⊤ Z.ker) := by
  set F := 𝓔.const.range.adjoin fun t => 𝓔.old (A t)
  have const {ι : Type} [Finite ι] (X : k.Sub ι) : F (𝓔.const X) := SubField.adjoin_const (𝓔.const.range_self X)
  have ground : thetaField 𝔽 ≤ into 𝓔.old F := gen.trans <| SubField.adjoin_le.2
    ⟨fun _ _ _ x => into_apply.2 ⟨x.1, 𝓔.eq_const_base x.1 x.2 ▸ const _⟩, fun t => ⟨mem t, SubField.adjoin_self _ (fun t => 𝓔.old (A t)) t⟩⟩
  have galois := (cover.galExt.isGaloisExt.hasRoots cover.rich (F := F) 𝓔.old fun _ _ _ x => (ground x).2).isGaloisExt
    (𝓔.const.rich_range.packings.mono le_sup_left)
  rw [top_unique (a := F ⊔ 𝓔.old.range) (𝓔.generate.ge.trans (sup_le_sup_right le_sup_left _))] at galois
  obtain ⟨G, _, _, _, _, _, ⟨E⟩⟩ := galois
  obtain ⟨f, -, restrict⟩ := cover.galExt.exists_restriction E 𝓔.old (fun _ _ _ x => (ground x).2) le_top
  refine ⟨fun g => (𝓔.act g).toPartialFieldEmb ⊤, fun _ _ _ => trivial, fun _ => 𝓔.act.one_apply _, fun _ _ _ _ => 𝓔.act.mul_apply ..,
    fun _ => (𝓔.act.continuous _).comp continuous_subtype_val, fun g h => cover.galExt.faithful g fun ι _ X x =>
      (𝓔.old.eq_iff (𝔽.act_mem g x) x).1 ((𝓔.act_original g x).symm.trans (h ι _ trivial)), fun {ι _ X} => ⟨fun x => ⟨trivial, fun g => ?_⟩, fun h => ?_⟩⟩
  · refine (𝓔.act g).ext_adjoin (.id K) (fun X x => ?_) (fun t => ?_) x
    · obtain ⟨X, rfl⟩ := 𝓔.const.range_apply.1 x; exact 𝓔.act_const g X
    · rw [𝓔.act_original _ (mem t), act, Z.mem_ker.1 g.2, add_zero]; rfl
  · refine E.fixed_iff.2 ⟨trivial, fun g => .trans ?_ (h.2 (f g))⟩
    refine ((𝓔.generate.ge.trans (sup_le (c := agree (E g) ((𝓔.act (f g)).toPartialFieldEmb ⊤)) (𝓔.const.range_le.2 fun _ _ X => ⟨⟨trivial, trivial⟩, ?_⟩)
      (𝓔.old.range_le.2 fun _ _ X x => ⟨⟨trivial, trivial⟩, ?_⟩))) (X := X) trivial).2
    exacts [(E.fixes g (const X)).trans (𝓔.act_const _ X).symm, (restrict g x).trans (𝓔.act_original _ x).symm]

end

end LanglandsGroupTheory.Germs
