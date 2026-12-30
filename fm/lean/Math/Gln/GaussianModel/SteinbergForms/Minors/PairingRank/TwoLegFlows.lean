import Gln.GaussianModel.SteinbergForms.AbsoluteConstants.GroundFields.GenericTranslates
import Gln.GaussianModel.SteinbergForms.AbsoluteConstants.GroundFields.EnlargementRanks
import Gln.GaussianModel.SteinbergForms.Descent.Classes.RowsOfLegs
import Gln.GaussianModel.SteinbergForms.Legs.Germs

noncomputable section
namespace SteinbergForms.Minors
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Filter Topology Lin.Sub
open SteinbergRankThree (KeepsRanks)
open SteinbergRankThree.Constants (Enlargement)

variable {L k K Ω : Lin} [World L] [Integers.Large L] {Θ : Integers.Theta L} {Z : Flow} {N : Integers.Cover Θ Z} [Tensor k] [Complete k] [Tensor K] [Tensor Ω]
  {ι : Type} [Finite ι] {j : SitedFieldEmbedding k Ω} {base : PartialFieldEmb (constants L) k} {𝒰 : Ultrafilter ℕ} {z : ℕ → Z}

structure HasGenericFarTranslates (base : PartialFieldEmb (constants L) k) (j : SitedFieldEmbedding k Ω) (ξ : Maass.PPoint N.field Ω) : Prop where
  keeps : KeepsRanks (fun X => ξ X) (translateRankTests N)
  base ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄ : Neutral X → ξ X = j (base X)

theorem HasGenericFarTranslates.of_eq {Ω' : Lin} [Tensor Ω'] {ξ : Maass.PPoint N.field Ω} (h : HasGenericFarTranslates base j ξ) (i : SitedFieldEmbedding Ω Ω') {η : Maass.PPoint N.field Ω'}
    (e : ∀ {ι : Type} [Finite ι] {A : L.Sub ι}, N.field A → η A = i (ξ A)) : HasGenericFarTranslates base (i.comp j) η :=
  ⟨fun t m => (h.keeps t m).trans_eq (by simp only [e (field_of_mem_farTests N t m), ← Hom.map_map, Emb.rk_eq]),
    fun _ _ _ n => (e (N.act.constants_le n)).trans congr(i $(h.base n))⟩

theorem isFair_enlargement_basePoint (𝓔 : Enlargement N k K) : HasGenericFarTranslates 𝓔.base 𝓔.const 𝓔.old.toPPoint :=
  ⟨fun t m => have a := field_of_mem_farTests N t m; (𝓔.old.rk_eq (N.field.map a)).ge.trans congr(rk $(𝓔.old.map_map _ a)).le, fun _ _ _ => 𝓔.eq_const_base⟩

variable [Complete Ω]

theorem HasGenericFarTranslates.exists_emb {𝓔 : Enlargement N k K} {ξ : Maass.PPoint N.field Ω} (h : HasGenericFarTranslates 𝓔.base j ξ) (t : Tendsto z 𝒰 (remote Z)) :
    ∃ i : SitedFieldEmbedding K (FieldUltrapower 𝒰 Ω), i.comp 𝓔.const = (udiag 𝒰 Ω).comp j ∧
      ∀ {ι : Type} [Finite ι] {A : L.Sub ι}, N.field A → i (𝓔.old A) = ulim 𝒰 fun n => ξ (N.act (z n) A) := by
  replace t := t.mono_right ((comap_mono atTop_le_cocompact).trans (comap_cocompact_le (by fun_prop)))
  obtain ⟨η, e⟩ : ∃ η : Maass.PPoint N.field (FieldUltrapower 𝒰 Ω), ∀ {ι : Type} [Finite ι] {A : L.Sub ι}, N.field A → η A = ulim 𝒰 fun n => ξ (N.act (z n) A) :=
    ⟨.ofLin (.ulim 𝒰 fun n => (ξ.comp (N.act (z n)).toPPoint fun _ _ _ => N.act.mem _).toPoint), fun a => by simp [a]; rfl⟩
  refine (GroundFieldExtension.exists_emb_of_point 𝓔 η _ fun _ _ A a X => ?_).imp fun i => .imp_right fun k _ _ _ a => (k _ _ a).trans (e a)
  obtain ⟨S, c, o⟩ := exists_on A
  have := HasLim.of_on c fun n => ξ.on (N.act.mem (z n) a) (N.act.on _ a o)
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, η.rk_eq a, 𝓔.old.rk_eq a, e a, SitedFieldEmbedding.comp_apply, ← ulim_const_eq_ultrapowerDiagonal, ← ultralimit_inf, rk_ultralimit_eq ((tendsto_far 𝓔 h.keeps h.base a X).comp t)]

omit [Complete Ω] in
theorem point_eq_emb {x : Point (LegField N) Ω} {y : SitedFieldEmbedding (LegField N) Ω} (h : ∀ {ι : Type} [Finite ι] {A : L.Sub ι}, N.field A →
    x ((legs N).fst A) = y ((legs N).fst A) ∧ x ((legs N).snd A) = y ((legs N).snd A)) (X : (LegField N).Sub ι) : x X = y X := eq_of_forall_dist_le fun ε p => by
  obtain ⟨α, _, g, _, _, u, v, d⟩ := GroundFieldExtension.exists_normal_sup ((legs_field N).ge (X := X) trivial) (half_pos p)
  obtain ⟨⟨A, a, rfl⟩, B, b, rfl⟩ := And.intro ((legs N).fst.range_apply.1 v) ((legs N).snd.range_apply.1 u)
  have e : x ((legs N).snd B ⊓ (legs N).fst A) = y ((legs N).snd B ⊓ (legs N).fst A) :=
    eq_of_le_of_rk_le (by rw [y.map_inf, ← (h a).1, ← (h b).2]; exact x.inf_le ..) (by rw [x.rk_eq, y.rk_eq])
  generalize (legs N).snd B ⊓ _ = Y at e d
  replace e : y (Y.map g) = x (Y.map g) := eq_of_le_of_rk_le (by rw [y.map_map, ← e]; exact x.map_le ..) (by rw [x.rk_eq, y.rk_eq])
  grw [dist_triangle_right _ _ (x (Y.map g)), x.dist_le, ← e, y.dist_eq]; linarith

theorem exists_tower_emb (T : Legs.Tower N) {j : SitedFieldEmbedding T.k Ω} {ξ : Maass.PPoint N.field Ω} (h : HasGenericFarTranslates T.first.base j ξ) (t : Tendsto z 𝒰 (remote Z)) {w : ℕ → Z}
    (s : Tendsto w 𝒰 (remote Z)) : ∃ i : SitedFieldEmbedding T.K (FieldUltrapower 𝒰 (FieldUltrapower 𝒰 (FieldUltrapower 𝒰 Ω))), ∀ {ι : Type} [Finite ι] (X : (LegField N).Sub ι),
      i (T.legs.emb X) = ulim 𝒰 fun b => ulim 𝒰 fun a => ulim 𝒰 fun n => ξ (Legs.germ ((legs N).act (w a, 1) ((legs N).act (1, w b) X)) (z n)) := by
  obtain ⟨x, e⟩ : ∃ x : Point (LegField N) (FieldUltrapower 𝒰 Ω), ∀ {ι : Type} [Finite ι] {X : (LegField N).Sub ι} {A} [HasLim A], (∀ n, N.field (A n)) → Tends 𝒰 z A X →
      x X = ulim 𝒰 fun n => ξ (A n) := by
    refine ⟨(Point.uprod 𝒰 fun _ => ξ.toPoint).comp ((PartialFieldEmb.uprod 𝒰 fun _ => N.field.toLin).after (Legs.ultra N _ _ t).emb fun _ _ X =>
      ⟨_, inferInstance, fun _ => Legs.germ_mem .., Legs.ultralimit_germ t X⟩).toPoint, fun {_ _ X A _} m l => ?_⟩
    have : HasLim fun i => N.field.toLin (A i) := .partialFieldEmb_apply _ m
    exact (congrArg (Point.uprod 𝒰 _ ·) ((PartialFieldEmb.after_apply ..).trans (by rw [← l.ultralimit_eq_emb t, PartialFieldEmb.uprod_ultralimit _ m]))).trans (by simp [m])
  have fst {ι : Type} [Finite ι] {A : L.Sub ι} (a : N.field A) := (e (fun _ => a) (.fst t a)).trans (ulim_const_eq_ultrapowerDiagonal ..)
  have snd {ι : Type} [Finite ι] {A : L.Sub ι} (a : N.field A) := have := PartialFieldEmb.hasLim (fun n => N.act (z n)) a; e (fun _ => N.act.mem _ a) (.snd t a)
  obtain ⟨i₀, -, e₀⟩ := h.exists_emb t
  obtain ⟨i₁, c₁, e₁⟩ := (h.of_eq (udiag 𝒰 Ω) (η := ξ.push (udiag 𝒰 Ω)) fun _ => rfl).exists_emb s
  let η := T.first.old.toPPoint.push ((udiag 𝒰 _).comp i₀)
  obtain ⟨i₂, c₂, e₂⟩ := HasGenericFarTranslates.exists_emb (𝓔 := T.second) (j := i₁) (ξ := η) ⟨((isFair_enlargement_basePoint T.first).of_eq ((udiag 𝒰 _).comp i₀) fun _ => rfl).keeps, fun _ _ A n => by
    have a := N.act.constants_le n
    rw [← T.point n, T.first.eq_const_base n, ← SitedFieldEmbedding.comp_apply, c₁, SitedFieldEmbedding.comp_apply, SitedFieldEmbedding.comp_apply, ← h.base n, ← fst a, ← Legs.snd_neutral _ n, snd a, ← e₀ a]; rfl⟩ s
  let flow (u : Z × Z) := (((legs N).act u).after (.id _) (by simp)).toPoint
  refine ⟨i₂, fun X => (point_eq_emb (x := .ulim 𝒰 fun b => (Point.ulim 𝒰 fun a => x.comp (flow (w a, 1))).comp (flow (1, w b)))
    (y := i₂.comp T.legs.emb) (fun {_ _ A} a => ?_) X).symm.trans ?_⟩
  · have k : i₂ (T.second.const (T.first.old A)) = _ := congr($c₂ _)
    simp [flow, a, N.act.mem _ a, N.act.one_apply, Legs.Tower.legs, k, e₀, e₁, e₂, fst, snd, η]
  · simp [flow, e (fun _ => Legs.germ_mem ..) (Legs.tends_germ _ t)]

end SteinbergForms.Minors
