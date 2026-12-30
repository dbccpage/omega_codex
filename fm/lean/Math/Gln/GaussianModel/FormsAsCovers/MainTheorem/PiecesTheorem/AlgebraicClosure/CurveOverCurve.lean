import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.AlgebraicClosure.ClosureOverConstants

noncomputable section

namespace FormsAsCovers.Summit.Closed

open GaussianFoundations GaussianFoundations.Galois Maass FormsAsCovers.Powers Filter Topology
open Grand (Arith intClosure closedFlow)
open Grand.Far (Const)
open Grand.Volume (Exact)

variable {L Ω : Lin} [World L] [Arith L] [Tensor Ω] [Complete Ω] {ι : Type} [Finite ι] (F : CoverField L) {k E : SubField Ω}

def leg (b : Bool) : SitedFieldEmbedding F.lin F.Sq := cond b F.leg₁ F.leg₂

def slide (b : Bool) (t : ℝ) : SitedFieldEmbedding F.Sq F.Sq := F.flows (cond b t 0) (cond b 0 t)

variable {F}

@[simp] theorem slide_leg (b t) (A : F.lin.Sub ι) : slide F b t (leg F b A) = leg F b (F.flow t A) := by cases b <;> simp [slide, leg]
@[simp] theorem slide_other (b t) (A : F.lin.Sub ι) : slide F b t (leg F (!b) A) = leg F (!b) A := by cases b <;> simp [slide, leg]
@[simp] theorem leg_const (b) (C : (Const L).Sub ι) : leg F b (F.const C) = F.sqConst C := by cases b <;> simp [leg]
@[simp] theorem toClosure_leg (b) (A : F.lin.Sub ι) : toClosure F (leg F b A) = leg _ b (intoClosure F A) := by cases b <;> simp [leg]

theorem range_le_of_legs {σ : SitedFieldEmbedding F.Sq Ω} (h : ∀ b ⦃ι : Type⦄ [Finite ι] (A : F.lin.Sub ι), E (σ (leg F b A))) : σ.range ≤ E :=
  σ.range_le.2 fun _ _ => CoverField.mem_of_legs (G := E.preimage σ) (h true) (h false)

theorem leg_le (σ : SitedFieldEmbedding F.Sq Ω) (b) : (σ.comp (leg F b)).range ≤ σ.range := (SitedFieldEmbedding.range_le _).2 fun _ _ _ => σ.range_self _

theorem sup_legs (k) (σ : SitedFieldEmbedding F.Sq Ω) (b) : k ⊔ (σ.comp (leg F !b)).range ⊔ (σ.comp (leg F b)).range = k ⊔ σ.range := by
  rw [sup_assoc]
  refine congrArg _ ((sup_le (leg_le ..) (leg_le ..)).antisymm (range_le_of_legs fun c _ _ A => ?_))
  obtain rfl | rfl := Bool.eq_or_eq_not c b
  exacts [SubField.sup_right ((σ.comp _).range_self A), SubField.sup_left ((σ.comp _).range_self A)]

theorem square_le (F : CoverField L) (k : SubField Ω) (σ) : square F k σ ≤ k ⊔ σ.range :=
  sup_le_sup_left ((σ.comp (toClosure F)).range_le.2 fun _ _ _ => σ.range_self _) _

variable (F) in
theorem isGeneric_self : IsGeneric F.sqConsts (.id F.Sq) := ⟨Exact.rich _, F.sqConst.range_self, by
  rintro _ _ s t A _ ⟨C, -, rfl⟩
  simpa using (F.flows s t).rk_eq (A ⊓ F.sqConst C)⟩

namespace IsGeneric

section

variable {σ : SitedFieldEmbedding F.Sq Ω} (h : IsGeneric k σ)
include h

theorem isLeg (b) : IsLeg k (σ.comp (leg F b)) :=
  ⟨h.rich, fun C => by simpa using h.const C, fun t A _ x => by rw [SitedFieldEmbedding.comp_apply, ← slide_leg]; exact h.rk_eq _ _ _ x⟩

theorem isLeg_sup (b) : IsLeg (k ⊔ (σ.comp (leg F !b)).range) (σ.comp (leg F b)) := by
  refine ⟨(h.isLeg _).sup_property_of_left, fun C => SubField.sup_left ((h.isLeg b).const C), fun t A X x => ?_⟩
  obtain ⟨τ, p, q, -⟩ := exists_sup σ (.refl k) (σ.comp (slide F b t)) fun _ _ A _ => h.rk_eq _ _ A
  have le := sup_le_sup_left (leg_le σ !b) k
  have a : (k ⊔ σ.range) (σ (leg F b A)) := SubField.sup_right (σ.range_self _)
  have fix : τ X = X := (τ.restrict le).ext_sup (.refl _) (fun _ x => p x) (fun _ x => by obtain ⟨A, rfl⟩ := (SitedFieldEmbedding.range_apply _).1 x; simp [q]) x
  have := τ.rk_eq (Class.inf _ a (le x))
  rwa [PHom.map_inf _ a (le x), fix, q, SitedFieldEmbedding.comp_apply, slide_leg] at this

theorem sup_property_of_left : (k ⊔ σ.range).Rich := sup_legs k σ true ▸ (h.isLeg_sup true).sup_property_of_left

end

variable {σ : SitedFieldEmbedding (CoverField.closure L).Sq Ω} (h : IsGeneric k σ)
include h

theorem restrict (F : CoverField L) : IsGeneric k (σ.comp (toClosure F)) := by
  refine ⟨h.rich, fun C => ?_, fun s t A X x => ?_⟩
  · rw [← leg_const true, SitedFieldEmbedding.comp_apply, toClosure_leg, CoverField.inclusion_const (G := .closure L) F.le_closure]; exact h.const C
  · refine .trans (congrArg (fun A => rk (σ A ⊓ X)) ?_) (h.rk_eq s t (toClosure F A) x)
    refine CoverField.ext_legs ((toClosure F).comp (F.flows s t)) ((CoverField.flows _ s t).comp (toClosure F)) ?_ ?_ A <;>
      simp [-CoverField.closure_field, CoverField.inclusion_flow (G := .closure L) F.le_closure]

theorem closed (closed : IsClosure k k) : IsClosure (k ⊔ σ.range) (k ⊔ σ.range) :=
  sup_legs k σ true ▸ (h.isLeg_sup true).closed ((h.isLeg _).closed closed)

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] (E : GalExt F.field (intClosure L) G)

theorem exists_conjugate (b) (g : G) : ∃ τ : PartialFieldEmb (k ⊔ σ.range) Ω, ∀ ⦃ι : Type⦄ [Finite ι], (∀ X : Ω.Sub ι, k X → τ X = X) ∧
    ∀ c (A : (CoverField.closure L).lin.Sub ι), τ (σ (leg _ c A)) = σ (leg _ c (E.action (Pi.mulSingle (M := fun _ => G) b g c) A)) := by
  let γ : SitedFieldEmbedding (CoverField.closure L).lin (CoverField.closure L).lin := E.action g
  have incl {ι : Type} [Finite ι] (A : (CoverField.closure L).lin.Sub ι) : CoverField.incl _ (γ A) = E g (CoverField.incl _ A) := E.incl_action g A
  have fix (ι : Type) [Finite ι] (X : L.Sub ι) (n : Neutral X) : E g X = X := (E.fixed_iff.1 (F.constants_le n)).2 g
  have l := h.isLeg_sup b
  obtain ⟨τ, p, q, -⟩ := exists_sup (σ.comp (leg _ b)) (.refl (k ⊔ (σ.comp (leg _ !b)).range)) ((σ.comp (leg _ b)).comp γ) fun _ _ A X x => by
    refine l.unique (fun _ _ C => congrArg (σ.comp (leg _ b) ·) ((CoverField.incl _).eq_iff.1 ?_)) A x fun t =>
      .trans (congrArg (fun A => rk (σ (leg _ b A) ⊓ X)) ((CoverField.incl _).eq_iff.1 ?_)) (l.rk_eq t (γ A) x)
    · exact (incl _).trans (fix _ _ ((CoverField.consts_iff _).1 (SitedFieldEmbedding.range_self _ C)))
    · change CoverField.incl _ (γ _) = _
      rw [incl, CoverField.incl_flow, CoverField.incl_flow, incl]
      exact ((closedFlow L).central (E g) fix ((E g).range_le.2 fun _ _ _ => E.mem g) t (CoverField.closure_incl _ A)).symm
  refine ⟨τ.restrict (sup_legs k σ b).ge, fun _ _ => ⟨fun _ x => p (SubField.sup_left x), fun c A => ?_⟩⟩
  obtain rfl | rfl := Bool.eq_or_eq_not c b
  · rw [Pi.mulSingle_eq_same]; exact q A
  · rw [Pi.mulSingle_eq_of_ne (by simp)]
    exact (p (SubField.sup_right ((σ.comp _).range_self A))).trans (congrArg (σ.comp (leg _ _) ·) (E.action.one_apply A).symm)

theorem exists_galExt : ∃ E' : GalExt (square F k σ) (k ⊔ σ.range) (G × G),
    ∀ {ι : Type} [Finite ι] g (X : (CoverField.closure L).lin.Sub ι), E' g (σ (CoverField.leg₁ _ X)) = σ (CoverField.leg₁ _ (E.action g.1 X)) ∧
      E' g (σ (CoverField.leg₂ _ X)) = σ (CoverField.leg₂ _ (E.action g.2 X)) := by
  let a b : PartialFieldEmb (intClosure L) Ω := (σ.comp (leg _ b)).compPartialFieldEmb (intClosure L).toLin
  have eq b {ι : Type} [Finite ι] (A : (intClosure L).lin.Sub ι) : a b ((intClosure L).incl A) = σ (leg _ b A) :=
    congrArg (σ.comp (leg _ b) ·) ((intClosure L).toLin_incl A)
  have all := (Theory.out L).compositum (fun _ : Bool => E) a (square F k σ) (fun _ => Integers.rich F.constants_le) fun b _ _ X x => by
    obtain ⟨A, rfl⟩ := F.field.exists_incl x
    rw [← SubField.incl_inclusion F.le_closure, eq]
    exact SubField.sup_right ⟨leg F b A, trivial, congrArg (σ ·) (toClosure_leg b A)⟩
  have same : square F k σ ⊔ ⨆ b, (a b).range = k ⊔ σ.range :=
    le_antisymm (sup_le (square_le ..) (iSup_le fun b => (a b).range_le.2 fun _ _ _ _ => SubField.sup_right (σ.range_self _))) <|
      sup_le_sup le_sup_left (range_le_of_legs fun b _ _ A => le_iSup (fun b => (a b).range) b ⟨_, (intClosure L).incl_mem A, eq b A⟩)
  rw [same] at all
  obtain ⟨H, D, shut, act⟩ := all
  have : CompactSpace H := isCompact_iff_compactSpace.1 shut.isCompact
  replace act {ι : Type} [Finite ι] (g : H) b (A : (intClosure L).lin.Sub ι) : D g (σ (leg _ b A)) = σ (leg _ b (E.action (g.1 b) A)) := by
    rw [← eq, act g b ((intClosure L).incl_mem A), ← E.incl_action, eq]
  have single b g : Pi.mulSingle b g ∈ H := by
    obtain ⟨τ, t⟩ := h.exists_conjugate E b g
    have fix : square F k σ ≤ τ.equalizer (.refl (k ⊔ σ.range)) := by
      refine sup_le (fun ι _ X x => PartialFieldEmb.equalizer_apply.2 ⟨⟨SubField.sup_left x, SubField.sup_left x⟩, (@t ι _).1 X x⟩)
        (range_le_of_legs fun c ι _ A => PartialFieldEmb.equalizer_apply.2 ⟨⟨SubField.sup_right (σ.range_self _), SubField.sup_right (σ.range_self _)⟩, ?_⟩)
      rw [SitedFieldEmbedding.comp_apply, toClosure_leg, (@t ι _).2]
      refine congrArg (σ.comp (leg _ c) ·) (E.action.fixed_apply.1 (E.fixed_action.ge ?_) _)
      exact (congrArg (F.field ·) (SubField.incl_inclusion F.le_closure A)).mpr (F.field.incl_mem A)
    obtain ⟨u, e⟩ := ((Theory.out Ω).facts D (h.restrict F).sup_property_of_left).conjugate (.refl _) τ (SitedFieldEmbedding.id _).toPoint (SitedFieldEmbedding.id _).toPoint
      fun _ _ _ x => (PartialFieldEmb.equalizer_apply.1 (fix x)).2
    convert u.2 using 1
    funext c
    exact E.faithful_action.eq fun ι _ A => (σ.comp (leg _ c)).eq_iff.1
      (((@t ι _).2 c A).symm.trans ((e (SubField.sup_right (σ.range_self _))).trans (act u c A)))
  let f : G × G →* H := .mk' (fun g => ⟨(cond · g.1 g.2), by convert H.mul_mem (single true g.1) (single false g.2) with b; cases b <;> simp⟩)
    fun _ _ => by ext b; cases b <;> rfl
  have cont : Continuous f := (continuous_pi (Bool.forall_bool.2 ⟨continuous_snd, continuous_fst⟩)).subtype_mk _
  have onto : Function.Surjective f := fun u => ⟨(u.1 true, u.1 false), by ext b; cases b <;> rfl⟩
  exact ⟨⟨(D <| f ·), fun _ => D.mem _, fun x => by simpa using D.one_apply x, fun _ _ _ x => by rw [_root_.map_mul, D.mul_apply _ _ x],
    fun x => (D.continuous x).comp cont, fun g e => Prod.ext congr($(D.faithful _ e).1 true) congr($(D.faithful _ e).1 false),
    D.fixed_iff.trans (and_congr_right' onto.forall)⟩, fun g A => ⟨act _ true A, act _ false A⟩⟩

omit E

theorem isClosure (closed : IsClosure k k) (F : CoverField L) : IsClosure (square F k σ) (k ⊔ σ.range) := by
  obtain ⟨G, _, _, _, _, _, ⟨E⟩⟩ := (closedFlow L).isClosure.1.of_le (Integers.rich (Grand.thetaCode L).constants_le) F.int_le F.le_closure
  obtain ⟨D, -⟩ := h.exists_galExt E
  exact ⟨⟨G × G, _, _, inferInstance, inferInstance, inferInstance, ⟨D⟩⟩, fun _ _ _ j _ g =>
    ((h.closed closed).image j).galois_le g ((h.restrict F).sup_property_of_left.image j) ((SubField.gc j).monotone_l (square_le ..))⟩

theorem separablyClosed (closed : Nullstellensatz.SeparablyClosed k.lin) : Nullstellensatz.SeparablyClosed (k ⊔ σ.range).lin :=
  Remote.separablyClosed (Remote.isClosure_lin (h.closed (by
    simpa only [k.range_incl] using Nullstellensatz.Imaginaries.isClosure_range h.rich.isRich_lin.out closed k.incl)) h.sup_property_of_left)

end IsGeneric

end FormsAsCovers.Summit.Closed
