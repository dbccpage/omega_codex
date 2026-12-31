import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.AlgebraicClosure.Descent
import Gln.GaussianModel.LanglandsGroup.TransferCountabilityGerms

noncomputable section

namespace FormsAsCovers.Summit.Closed

open GaussianFoundations GaussianFoundations.Galois Maass FormsAsCovers.Powers LanglandsGroupTheory SteinbergRankThree.Constants Filter Topology
open GaussianFoundations.Integers (constants Cover into into_apply)
open Grand (Arith thetaCode)
open Grand.Far (Const)

variable {L Ω : Lin} [World L] [Arith L] [Tensor Ω] [Complete Ω]

theorem exists_extension_containing_closure {k : Lin} [Tensor k] [Complete k] [IsRich k] {Θ : Integers.Theta L} {Z} {N : Cover Θ Z} (abs : IsAbsolute N)
    (fin : ∀ t, RankTwoForms.finitary (Θ.A t)) (c : PartialFieldEmb (constants L) k) :
    ∃ (M : Lin) (_ : World M) (_ : Integers.Large M) (e : SitedFieldEmbedding k M) (b : PartialFieldEmb N.field M), e.range ≤ constants M ∧
      IsClosure (constants M ⊔ b.range) (constants M ⊔ b.range) ∧ ∀ ⦃ι : Type⦄ [Finite ι] ⦃A : L.Sub ι⦄, (Neutral A → b A = e (c A)) ∧
        (N.field A → ∀ z X, Neutral X → rk (b (N.act z A) ⊓ X) = rk (b A ⊓ X)) := by
  obtain ⟨𝔽, host, new, cover, flat⟩ := ((HasNeutralRetraction.host abs fin).and_eventually ((no_new_covers abs fin (Hard.of_fields (Grand.matrices L) Arith.separating)).and
    ((Small.eventually_isCover N fin).and (Small.eventually_isFlat N)))).exists
  obtain ⟨ξ, point⟩ := HasNeutralRetraction.point 𝔽
  obtain ⟨H, e, lifts⟩ := host (c.comp ξ fun _ _ _ x => (point x).1)
  have := (RankTwoForms.merges_constants L).toRich.isRich_lin
  obtain ⟨K, _, _, 𝓔, base⟩ := flat.exists_enlargement ((constants L).toLin.comp ξ fun _ _ _ x => (point x).1)
  have still {ι : Type} [Finite ι] {A X : H.L.Sub ι} (a : H.N.field A) (n : Neutral X) z : rk (H.N.act z A ⊓ X) = rk (A ⊓ X) := by
    rw [← (H.N.act z).rk_eq (Class.inf _ a (H.N.act.constants_le n)), PHom.map_inf _ a (H.N.act.constants_le n), H.N.act.const z n]
  obtain ⟨b, const, small⟩ := (e.compPartialFieldEmb c).exists_sup H.emb fun ι _ A C a n => by
    have old {ι : Type} [Finite ι] {X : L.Sub ι} (x : 𝔽.field X) (n : Neutral X) : (constants L).incl (𝓔.base X) = X := by
      rw [← base x n]; exact ((constants L).incl_toLin (point x).1).trans ((point x).2 n)
    have p := flat.tendsto 𝓔 (constants L).incl (.refl _) (fun _ _ _ x n => (old x n).symm) a ((constants L).toLin C)
    have q := flat.tendsto 𝓔 (e.compPartialFieldEmb c).toSitedFieldEmbedding H.emb (fun ι _ _ x n => by
      rw [PartialFieldEmb.toFEmb_apply, old x n, (@lifts ι _).2 x n]; exact congrArg (fun X => e (c X)) ((point x).2 n)) a ((constants L).toLin C)
    rw [PartialFieldEmb.toFEmb_apply] at q
    rw [(constants L).incl_toLin n] at p q
    refine (tendsto_nhds_unique tendsto_const_nhds (q.congr (H.contains.onto.forall.2 fun z => ?_))).trans
      (tendsto_nhds_unique (p.congr fun z => ?_) tendsto_const_nhds)
    · rw [← H.contains.act z a]; exact still (H.contains.mem a) ((@lifts ι _).1 _) z
    · rw [← (N.act z).rk_eq (Class.inf _ (𝔽.le a) (N.act.constants_le n)), PHom.map_inf _ (𝔽.le a) (N.act.constants_le n), N.act.const z n]; rfl
  have all : constants L ⊔ 𝔽.field ≤ N.field := sup_le N.act.constants_le 𝔽.le
  have mem : constants L ⊔ 𝔽.field ≤ into b H.N.field :=
    sup_le (fun ι _ _ x => into_apply.2 ⟨SubField.sup_left x, const x ▸ H.N.act.constants_le ((@lifts ι _).1 _)⟩)
      fun _ _ _ x => into_apply.2 ⟨SubField.sup_right x, small x ▸ H.contains.mem x⟩
  have eq : constants H.L ⊔ (b.restrict cover.generate).range = H.N.field :=
    le_antisymm (sup_le H.N.act.constants_le ((PartialFieldEmb.range_le _).2 fun _ _ _ x => (mem (cover.generate x)).2))
      ((new H).1.trans_le (sup_le_sup_left (H.emb.range_le.2 fun _ _ X x => (b.restrict cover.generate).range_apply.2 ⟨X, 𝔽.le x, small x⟩) _))
  refine ⟨H.L, _, H.large, e, b.restrict cover.generate, e.range_le.2 fun ι _ => (@lifts ι _).1,
    eq ▸ IsClosure.self H.absolute (Integers.rich H.Θ.constants_le), fun ι _ A => ⟨const, fun a => H.contains.onto.forall.2 fun z X n => ?_⟩⟩
  refine .trans (congrArg (rk <| · ⊓ X) ?_) (still (mem (cover.generate a)).2 n z)
  refine (b.comp ((N.act (H.hom z)).restrict all) fun _ _ _ x => cover.generate (N.act.mem _ (all x))).ext_sup
    ((H.N.act z).comp b fun _ _ _ x => (mem x).2) (fun _ x => ?_) (fun _ x => ?_) (cover.generate a) <;> simp only [PartialFieldEmb.comp_apply, PartialFieldEmb.restrict_apply]
  · rw [N.act.const _ x, const x]; exact (H.N.act.const z ((@lifts _ _).1 _)).symm
  · rw [small x, small (𝔽.act_mem _ x), H.contains.act z x]

theorem IsLeg.closed {k : SubField Ω} {a : SitedFieldEmbedding (CoverField.closure L).lin Ω} (h : IsLeg k a) (closed : IsClosure k k) :
    IsClosure (k ⊔ a.range) (k ⊔ a.range) := by
  obtain ⟨Z, N, abs, eq⟩ := exists_absolute L
  generalize CoverField.closure L = F at a h eq
  subst eq
  obtain ⟨Θ, fin, -, same⟩ := LanglandsGroupTheory.exists_finitary (thetaCode L)
  have := h.rich.isRich_lin
  obtain ⟨M, _, _, e, (b : PartialFieldEmb (CoverField.of N).field M), low, big, H⟩ := exists_extension_containing_closure (N := same.cover N) (by rwa [IsAbsolute, same.field]) fin
    (((a.comp (CoverField.of N).const).codRestrict k fun _ _ => h.const).compPartialFieldEmb (constants L).toLin)
  obtain ⟨z, -, -, flow⟩ := Closed.exists_flow N
  let j := e.compPartialFieldEmb k.toLin
  have c ⦃ι : Type⦄ [Finite ι] (C : (Const L).Sub ι) : b.toSitedFieldEmbedding ((CoverField.of N).const C) = j (a ((CoverField.of N).const C)) := by
    refine (congrArg (b ·) ((CoverField.of N).incl_const C)).trans (((@H ι _ _).1 ((constants L).incl_mem C)).trans (congrArg (e ·) (k.incl.eq_iff.1 ?_)))
    rw [k.incl_toLin (h.const C)]
    exact (SitedFieldEmbedding.incl_codRestrict (a.comp (CoverField.of N).const) (fun _ _ => h.const) _).trans
      (congrArg (fun C => a ((CoverField.of N).const C)) ((constants L).toLin_incl C))
  replace low : j.range ≤ constants M := j.range_le.2 fun _ _ _ _ => low (e.range_self _)
  have h₁ : IsLeg (F := .of N) (constants M) b.toSitedFieldEmbedding := ⟨Integers.rich le_rfl, fun C => c C ▸ low (j.range_self (h.const C)), fun {ι} _ t A X n =>
    (congrArg (fun A => rk (b A ⊓ X)) (flow t A).symm).trans ((@H ι _ _).2 (N.field.incl_mem A) (z t) X n)⟩
  have h₀ : IsLeg (F := .of N) j.range b.toSitedFieldEmbedding := ⟨h.rich.range j, fun C => c C ▸ j.range_self (h.const C), fun t A _ x => h₁.rk_eq t A (low x)⟩
  obtain ⟨τ, -, -, r⟩ := exists_sup a j b.toSitedFieldEmbedding fun _ _ A _ x => h.unique c A x fun t => h₀.rk_eq t A (j.range_self x)
  exact .of_closed_range h.sup_property_of_left τ (r ▸ h₀.closed_of_le h₁ low (closed.closed_range h.rich j) (by rwa [b.range_toFEmb]))

end FormsAsCovers.Summit.Closed
