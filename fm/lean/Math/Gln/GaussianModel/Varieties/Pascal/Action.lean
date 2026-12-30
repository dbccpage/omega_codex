import Gln.GaussianModel.Varieties.Pascal.TangentLineInvariants
import Gln.GaussianModel.Varieties.Pascal.Basic

noncomputable section

namespace GaussianVarieties.Pascal
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Filter Topology Setting Ground Set
open GaussianFoundations.Motives (GalQ)

variable [Ground] {Ω : Lin} [Tensor Ω] {ι α : Type} [Finite ι] [Finite α] {X : L.Sub ι} {ε δ ξ : ℝ} {m : α → Mark} {A : α → L.Sub Unit}

local notation "𝐏" => lines matrices
local notation "𝓕" => formulas (constants L) (lines matrices)

theorem exists_link (m : α → Mark) (pos : 0 < ε) : ∃ δ ∈ Ioc 0 1, ∃ (A : α → L.Sub Unit) (D Q : _), field matrices Q ∧
    (∀ C : Class L, (∀ X : L.Sub Unit, field matrices X → C (base X)) → (∀ m ∈ tripod, ∀ j, C (leg j (𝐏 (0, m)))) → C D) ∧
    ∀ a, field matrices (A a) ∧ linkError δ D (base Q) (leg 0 (𝐏 (0, none, δ))) (base (A a)) (leg 0 (𝐏 (0, m a))) < ε * δ := by
  obtain ⟨X, mem, h⟩ := exists_approaches
  obtain ⟨F, -, (e : ∀ m, _ = 𝐏 (0, m))⟩ := exists_along_frame ((levels matrices).frame (Real.exp 0)) (part (site 0))
  simp only [← e] at h ⊢
  exact h.exists_model (fun _ => ⟨_, (e _).symm⟩) (fun n m => theta_le (mem n m)) m pos

theorem Carry.linkError {c : PartialFieldEmb (constants L) Ω} {B} (t : Carry c 𝐏 B) {D Q X} (d : 𝓕 D) (q : field matrices Q) (x : field matrices X) (n m) :
    linkError δ (t.all D) (base (t.inv Q)) (leg 0 (B n)) (base (t.inv X)) (leg 0 (B m)) = linkError δ D (base Q) (leg 0 (𝐏 n)) (base X) (leg 0 (𝐏 m)) := by
  rw [← t.all_base q, ← t.all_base x, ← t.all_leg, ← t.all_leg]
  replace q : 𝓕 (base Q) := q; replace x : 𝓕 (base X) := x; have l m : 𝓕 (leg 0 (𝐏 m)) := formulas_leg 0 m
  simp (maxDischargeDepth := 4) only [Pascal.linkError, ← t.all.map_inf, ← t.all.map_sup, t.all.rk_eq, t.all.dist_eq, Class.inf, Class.sup, d, q, x, l]

def IsModel (ε ξ : ℝ) (m : α → Mark) (A : α → L.Sub Unit) : Prop := (∀ a, field matrices (A a)) ∧ ∃ δ > 0, ∃ D Q, 𝓕 D ∧ field matrices Q ∧
  ∀ a, linkError δ D (base Q) (leg 0 (𝐏 (ξ, none, δ))) (base (A a)) (leg 0 (𝐏 (ξ, m a))) < ε * δ

theorem exists_isModel (ξ) (m : α → Mark) (pos : 0 < ε) : ∃ A, IsModel ε ξ m A := by
  obtain ⟨δ, p, A, D, Q, q, d, h⟩ := exists_link m pos
  let t := carry matrices ξ 1
  replace d := d (t.all.preimage 𝓕) (fun X x => ⟨x, (t.all_base x ▸ translate_mem x ξ 1 : 𝓕 (t.all _))⟩) (by simp [t.all_leg])
  refine ⟨_, fun a => translate_mem (h a).1 ξ 1, δ, p.1, _, _, d.2, translate_mem q ξ 1, fun a => ?_⟩
  simpa [shifted] using (t.linkError d.1 q (h a).1 _ _).trans_lt (h a).2

namespace IsModel

theorem alike {c : PartialFieldEmb (constants L) Ω} {B} (t : Carry c 𝐏 B) : IsModel ε ξ m A → Alike ε (t.inv <| A ·) fun a => B (ξ, m a)
  | ⟨x, _, p, _, _, d, q, h⟩ => .of_link p fun a => ((t.linkError d q (x a) _ _).trans_lt (h a)).le

theorem alike_self : IsModel ε ξ m A → Alike ε A (line matrices ξ <| m ·)
  | ⟨_, _, p, _, _, _, _, h⟩ => (Alike.along_right (e := part (site ξ))).1 (.of_link p fun a => (h a).le)

theorem alike_point {I : Type*} {f : Filter I} {E : I → Lin} [∀ i, Tensor (E i)] (x : ∀ i, Point L (E i)) (good : Lossless f (x · |>.toSpec) 𝓕) :
    IsModel ε ξ m A → ∀ᶠ i in f, Alike ε (x i <| A ·) fun a => x i (line matrices ξ (m a)) := by
  rintro ⟨mem, δ, p, D, Q, d, q, h⟩
  have ranks {X Y : L.Sub Unit} (a : 𝓕 X) (b : 𝓕 Y) : Tendsto (fun i => rk (x i X ⊓ x i Y)) f (𝓝 (rk (X ⊓ Y))) := by
    convert ((good a b).const_sub (rk X + rk Y)).div_const 2 using 2 <;> simp only [dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂, Spec.rk_eq] <;> ring
  have key a : ∀ᶠ i in f, linkError δ (x i D) (x i (base Q)) (x i (leg 0 (𝐏 (ξ, none, δ)))) (x i (base (A a))) (x i (leg 0 (𝐏 (ξ, m a)))) ≤ ε * δ := by
    specialize h a
    obtain ⟨q, q', u, w⟩ : 𝓕 (base Q) ∧ 𝓕 (leg 0 (𝐏 (ξ, none, δ))) ∧ 𝓕 (base (A a)) ∧ 𝓕 (leg 0 (𝐏 (ξ, m a))) := ⟨q, by simp, mem a, by simp⟩
    generalize base Q = Q, leg 0 (𝐏 (ξ, none, δ)) = Q', base (A a) = X, leg 0 (𝐏 (ξ, m a)) = Y at q q' u w h
    filter_upwards [((((((ranks q d).add (ranks q' d)).add (ranks u q')).add (ranks w q)).add (ranks (Class.inf _ u q') d)).add (ranks (Class.inf _ w q) d)).eventually_lt_const
      (lt_add_of_pos_right _ (sub_pos.2 h))] with i l
    have near (X Q : L.Sub Unit) : dist (x i X ⊓ x i Q ⊔ x i D) (x i (X ⊓ Q ⊔ D)) ≤ rk (x i X ⊓ x i Q) - rk (X ⊓ Q) + (rk (x i (X ⊓ Q) ⊓ x i D) - rk (X ⊓ Q ⊓ D)) := by
      grw [dist_triangle_left _ _ (x i (X ⊓ Q) ⊔ x i D), dist_sup_sup, dist_of_le ((x i).inf_le ..), dist_self, dist_of_le (sup_le ((x i).mono le_sup_left) ((x i).mono le_sup_right))]
      have := rk_sup_add_inf (x i (X ⊓ Q)) (x i D)
      simp only [Spec.rk_eq] at this ⊢; linarith [rk_sup_add_inf (X ⊓ Q) D]
    simp only [linkError, Spec.rk_eq] at l ⊢
    linarith [(dist_triangle4_right _ _ _ _).trans (add_le_add_three (near X Q') (near Y Q) ((x i).dist_le _ _))]
  filter_upwards [eventually_all.2 key] with i h
  simp only [lines, map_along (f := (x i ·)) ((x i).map_perm · _)] at h
  exact Alike.along_right.1 (.of_link p h)

end IsModel

theorem step_injective {a b : Qbar} (h : line matrices 0 (a, 2⁻¹) = line matrices 0 (b, 2⁻¹)) : a = b := by
  by_contra ne
  have := rk_step ((levels matrices).frame (Real.exp 0)) (a, 2⁻¹)
  rw [bot_unique (a := step _ _) fun x m => ?_] at this
  · norm_num [clamp] at this
  simpa [funext_iff, Unique.forall_iff] using ((levels matrices).frame (Real.exp 0)).mem_of_jets (s := .univ) (c := ![a, b]) (ε := fun _ => 2⁻¹) (Y := ⊥) (x := x)
    (by simp [RankTwoForms.Planes.Powers.adm]) (by simp) (by simp [Set.Pairwise, RankTwoForms.Planes.Distinct, RankTwoForms.Planes.Powers.adm, ne, Ne.symm ne]) (RankTwoForms.Planes.Frame.stable _ (Class.bot _))
    (by simpa using m.1) (by simpa [funext_iff, Unique.forall_iff] using And.intro (Lin.Sub.mem_inf.1 m).2 (Lin.Sub.mem_inf.1 (h.le m)).2)

theorem translate_faithful {σ : GalQ} (fix : ∀ X : L.Sub Unit, field matrices X → translate matrices 0 σ X = X) : σ = 1 := by
  refine AlgEquiv.ext fun b => step_injective (eq_of_forall_dist_le fun η pos => ?_)
  obtain ⟨ε, e, small, half⟩ := ((eventually_le_nhds (div_pos pos four_pos)).and (eventually_le_nhds one_half_pos)).exists_gt
  obtain ⟨δ, p, A, D, Q, q, d, h⟩ := exists_link (fun _ : Unit => (b, 2⁻¹)) e
  let t := carry matrices 0 σ
  replace d := d (t.all.equalizer (.id ⊤)) (fun X x => ⟨⟨x, trivial⟩, (t.all_base x).trans (congrArg _ (fix X x))⟩) <| by
    rintro ⟨_, s⟩ (rfl | rfl | rfl) j <;> simp [t.all_leg, shifted, conj]
  have k := (t.linkError d.1.1 q (h ()).1 _ _).trans_lt (h ()).2
  rw [show t.all D = D from d.2, fix _ q, fix _ (h ()).1] at k; simp only [shifted, add_zero, conj, Option.map] at k
  have near {Q Q' X Y} (h : linkError δ D Q Q' X Y < ε * δ) : dist ((X ⊓ Q' ⊔ D) ⊓ Q) (Y ⊓ Q) < ε * δ ∧ δ - rk Q < ε * δ :=
    ⟨(dist_le_linkError (δ := δ) ..).trans_lt (h.trans_eq' (by rw [linkError, dist_comm, linkError]; ring)),
      h.trans_le' (by grw [linkError, ← neg_le_abs (rk Q - δ), ← abs_nonneg, ← rk_nonneg (Q ⊓ D), ← rk_nonneg (Q' ⊓ D), ← dist_nonneg]; simp)⟩
  have i m : Indep (leg 0 (𝐏 m)) (base Q) := On.indep on_along on_along (disjoint_part (by simp))
  have := (dist_inf_pow (i (0, σ b, 2⁻¹)) (i (0, b, 2⁻¹))).ge.trans_lt (by simpa using (dist_triangle_left ..).trans_lt (add_lt_add (near k).1 (near (h ()).2).1))
  simp only [lines, Emb.dist_eq] at this
  have size : δ / 2 < rk (base Q) := by nlinarith [(near k).2, p.1]
  exact le_of_mul_le_mul_right (this.le.trans (by nlinarith [p.1])) ((half_pos p.1).trans size)

theorem continuous_translate (x : field matrices X) : Continuous fun σ => translate matrices 0 σ X := continuous_iff_continuousAt.2 fun φ => by
  have := ((translate matrices 0 φ).tendsto_iff (.of_forall fun _ => translate_mem x _ _) x).2
    ((tendsto_translate x).comp (tendsto_const_nhds.prodMk ((continuous_const_mul φ⁻¹).tendsto' φ 1 (by simp))))
  simpa [translate_translate x] using! this

def numberFields : GalExt Θ.field (field matrices) GalQ where
  toFun σ := translate matrices 0 σ⁻¹
  mem _ _ x := translate_mem x _ _
  one_apply := translate_zero
  mul_apply _ _ _ x := by simp [translate_translate x]
  continuous x := (continuous_translate x).comp continuous_inv
  faithful _ h := inv_eq_one.1 (translate_faithful (h _))
  fixed_iff := theta_iff.trans (and_congr_right' inv_surjective.forall)

theorem field_le : field matrices ≤ Kbar := by
  have e (N : SubField L) : N.image (.id L) = N := by ext; simp
  simpa [e] using isClosure.2 L (.id L) (field matrices) (by rw [e]; exact ⟨GalQ, _, _, inferInstance, inferInstance, inferInstance, ⟨numberFields⟩⟩)

theorem exists_gal (z : Z) : ∃ σ, ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, field matrices X → act z X = translate matrices z.1.toAdd σ X := by
  obtain ⟨σ, e⟩ := numberFields.conjugate_point (translate matrices z.1.toAdd 1) ((act z).restrict field_le) (SitedFieldEmbedding.id L).toPoint (SitedFieldEmbedding.id L).toPoint fun _ _ X x =>
    (congrArg (flow _ ·) ((galExt.fixed_iff.1 x).2 _)).trans (translate_theta _ 1 x).symm
  exact ⟨σ⁻¹, fun _ _ X x => (e x).trans ((translate_translate x ..).trans (by simp))⟩

theorem translate_injective {t σ φ} (h : ∀ X : L.Sub Unit, field matrices X → translate matrices t σ X = translate matrices t φ X) : φ = σ :=
  inv_mul_eq_one.1 <| translate_faithful fun X x => by simpa [h X x] using (dist_translate x t σ t φ).symm

def galOf : Z →* GalQ := .mk' (exists_gal · |>.choose) fun z w => translate_injective (t := (z * w).1.toAdd) fun X x => by
  rw [← (exists_gal _).choose_spec x, act_mul _ _ (field_le x), (exists_gal w).choose_spec x, (exists_gal z).choose_spec (translate_mem x _ _), translate_translate x, add_comm]; rfl

theorem act_eq (z) (x : field matrices X) : act z X = translate matrices z.1.toAdd (galOf z) X := (exists_gal z).choose_spec x

theorem galOf_flow (t) : galOf (t, 1) = 1 := AlgEquiv.ext fun x => by
  obtain ⟨n, m⟩ := Motives.Fields.exists_mem_layer x
  let d := Nat.card Gal(Motives.Fields.layer n/ℚ)
  have : d ≠ 0 := Nat.card_pos.ne'
  refine (GalQ.res_eq_one (Motives.Fields.layer n)).1 ?_ ⟨x, m⟩
  rw [show (t, 1) = ((.ofAdd (t.toAdd / d), 1) : Z) ^ d by simp [← ofAdd_nsmul, mul_div_cancel₀, this], map_pow, map_pow, pow_card_eq_one']

theorem tendsto_one {I : Type*} {f : Filter I} {σ : I → GalQ}
    (h : ∀ X : L.Sub Unit, field matrices X → Tendsto (fun i => translate matrices 0 (σ i) X) f (𝓝 X)) : Tendsto σ f (𝓝 1) := (tendsto_iff_ultrafilter ..).2 fun 𝒰 le =>
  have lim := (𝒰.map σ).le_nhds_lim
  (translate_faithful fun X x => tendsto_nhds_unique (((continuous_translate x).tendsto _).comp lim) ((h X x).mono_left le)) ▸ lim

theorem continuous_galOf : Continuous galOf := continuous_of_continuousAt_one _ <| by
  rw [ContinuousAt, map_one]
  refine tendsto_one fun X x => (((galExt.continuous (field_le x)).comp continuous_snd.inv).tendsto' 1 X (by simpa using galExt.one_apply (field_le x))).congr fun z => ?_
  rw [show galOf z = galOf (1, z.2) by simpa [galOf_flow] using map_mul galOf (z.1, 1) (1, z.2)]
  exact (flow_spec (galExt.mem _ (field_le x))).1.symm.trans (act_eq (1, z.2) x)

end GaussianVarieties.Pascal
