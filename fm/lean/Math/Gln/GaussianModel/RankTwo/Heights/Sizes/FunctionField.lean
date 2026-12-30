import Gln.GaussianModel.RankTwo.Heights.Sizes.Defs
import Gln.GaussianModel.RankTwo.Square.Interpolation.HeightBoundsCost.LegExchange
import Gln.GaussianModel.RankTwo.Square.FixedPointFunctions.Basic
import Gln.GaussianModel.RankTwo.GenericSurface.UltrapowerEmbedding
import Gln.GaussianModel.RankTwo.Heights.PositionBoxes

noncomputable section
namespace RankTwoForms.Heights
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Planes Points Square Filter Topology Real

variable {τ : Scale} {L Ω : Lin} [World L] {W : AllFields τ L} (Θ : Integers.Theta L) {I ι : Type} [Finite ι] {𝒰 : Ultrafilter I} {t t' : I → Posn}
  {A : Posn → L.Sub ι}

theorem tendsto_shift (u) (h : Tendsto t 𝒰 Posn.atTop) : Tendsto (u + t ·) 𝒰 Posn.atTop :=
  Posn.tendsto_atTop.2 (tendsto_atTop_add_const_left _ u.1 (Posn.tendsto_atTop.1 h))

abbrev IteratedFunctionField : Lin := FnField Θ Θ.field

namespace IteratedFunctionField

def neutral : SubField (IteratedFunctionField Θ) := ((constants L).image (udiag _ L)).preimage (SubField.incl _)

variable {Θ}

theorem incl_germ {Z : L.Sub ι} (n : Neutral Z) : SubField.incl _ (germ Θ Θ.field fun _ => Z) = udiag _ L Z := by
  rw [germ, ulim_const_eq_ultrapowerDiagonal, SubField.incl_toLin (legField_const (Θ.constants_le n))]

theorem neutral_iff {X : (IteratedFunctionField Θ).Sub ι} : neutral Θ X ↔ ∃ Z, Neutral Z ∧ (germ Θ Θ.field fun _ => Z) = X :=
  exists_congr fun _ => and_congr_right fun n => by rw [← (SubField.incl _).eq_iff, incl_germ n]

theorem image_neutral : (neutral Θ).image (SubField.incl _) = (constants L).image (udiag _ L) := SubField.ext fun _ _ _ =>
  ⟨fun ⟨_, n, e⟩ => e ▸ n, fun ⟨Z, n, e⟩ => ⟨_, neutral_iff.2 ⟨Z, n, rfl⟩, (incl_germ n).trans e⟩⟩

variable [HasCopies L]

theorem constants_isRich : (constants L).Rich := .of_hasSwaps (Integers.hasPackings le_rfl) HasCopies.swaps le_rfl

theorem functionField_neutral_isRich : (neutral Θ).Rich := .of_image (SubField.incl _) (image_neutral (Θ := Θ) ▸ constants_isRich.image _)

theorem swaps : (neutral Θ).Swaps ⊤ := (swaps_baseConstants functionField_neutral_isRich.swaps).mono le_rfl fun ι _ X _ => by
  rw [← functionField_neutral_isRich.exchangeable_image_iff (SubField.incl _), image_neutral]
  refine (sup_le (α := SubField _) ?_ ?_ : legField .. ≤ old _) (SubField.incl_mem _ X) <;> rintro _ _ _ ⟨X, x, rfl⟩
  · exact (constants_isRich.exchangeable_image_iff _).2 (exchangeable_of_constants_le le_rfl X)
  · exact constants_isRich.compatible_with_map (.ulim _ Θ.tr) Θ.constants_le (fun _ _ Z n => ⟨Z, n, by simp [Θ.cover.act.const _ n]⟩) x (exchangeable_of_constants_le le_rfl X)

instance : IsRich (IteratedFunctionField Θ) := ⟨functionField_neutral_isRich.packings.mono le_top, swaps.mono le_top le_rfl⟩

variable [Sheaves L] [Places L] (Q : Square Θ)

variable {Q} in
theorem _root_.RankTwoForms.Square.IsFn₂.side (a : Q.IsFn₂ A) (i) : Q.IsFn₂ (side Θ i A) := by fin_cases i; exacts [a.mirror, a]

theorem exists_germ (X : (IteratedFunctionField Θ).Sub ι) : ∃ A, Q.IsFn₂ A ∧ germ Θ Θ.field A = X := let ⟨A, a, m, e⟩ := Q.exists_germ X; ⟨A, ⟨a, m⟩, e⟩

abbrev germs : Germs (IteratedFunctionField Θ) Q where
  germ := germ Θ Θ.field
  exists_germ := exists_germ Q
  tendsto_rk a := a.rk_germ ▸ a.tendsto_rk
  germ_inf a b := a.germ_inf b.1
  germ_map f a := a.germ_map f
  germ_comap f a := a.germ_comap f
  germ_perm g a := a.germ_perm g

theorem exists_atSide (i) (h : Tendsto t 𝒰 Posn.atTop) : ∃ σ : SitedFieldEmbedding (IteratedFunctionField Θ) (FieldUltrapower 𝒰 L),
    ∀ {ι : Type} [Finite ι] {A : Posn → L.Sub ι}, Q.IsFn₂ A → σ (germ Θ _ A) = ulim 𝒰 fun n => side Θ i A (t n) := by
  replace h := h.mono_right Posn.atTop_le_cocompact
  obtain ⟨μ, e⟩ := Q.exists_germ_mirror
  fin_cases i
  · exact ⟨(Q.atLegs le_rfl h).comp μ, fun a => by rw [SitedFieldEmbedding.comp_apply, e a, Q.atLegs_germ _ _ a.mirror.1]; rfl⟩
  · exact ⟨_, fun a => Q.atLegs_germ le_rfl h a.1⟩

@[irreducible] def atSide (i : Fin 2) (h : Tendsto t 𝒰 Posn.atTop) : SitedFieldEmbedding (IteratedFunctionField Θ) (FieldUltrapower 𝒰 L) := (exists_atSide Q i h).choose

variable {Q} in
theorem atSide_germ {i} {h : Tendsto t 𝒰 Posn.atTop} (a : Q.IsFn₂ A) : atSide Q i h (germ Θ _ A) = ulim 𝒰 fun n => side Θ i A (t n) := by
  unfold atSide; exact (exists_atSide Q i h).choose_spec a

theorem dist_atSide (i) (X : (IteratedFunctionField Θ).Sub ι) {ε : ℝ} (e : 0 < ε) : ∃ δ > 0, ∀ {t t' : I → Posn} (h : Tendsto t 𝒰 Posn.atTop) (h' : Tendsto t' 𝒰 Posn.atTop),
    (∀ᶠ n in 𝒰, ‖t n - t' n‖ ≤ δ) → dist (atSide Q i h X) (atSide Q i h' X) ≤ ε := by
  obtain ⟨A, a, rfl⟩ := exists_germ Q X
  obtain ⟨δ, p, u⟩ := (a.side i).uniform e
  refine ⟨δ, p, fun {t t'} h h' k => ?_⟩
  have := (a.side i).hasLim t; have := (a.side i).hasLim t'
  rw [atSide_germ a, atSide_germ a]
  exact le_of_tendsto (tendsto_dist_ultralimit ..) ((((h'.mono_right Posn.atTop_le_cocompact).eventually u).and k).mono fun _ k => k.1 _ k.2)

theorem atSide_congr (i) (h : Tendsto t 𝒰 Posn.atTop) (h' : Tendsto t' 𝒰 Posn.atTop) (k : Tendsto (fun n => t n - t' n) 𝒰 (𝓝 0)) : atSide Q i h = atSide Q i h' := by
  refine SitedFieldEmbedding.ext fun ι _ X => eq_of_forall_dist_le fun ε e => ?_
  obtain ⟨δ, p, d⟩ := dist_atSide (𝒰 := 𝒰) Q i X e
  exact d h h' (k.norm.eventually_le_const (by simpa))

theorem continuous_atSide (i) (h : Tendsto t 𝒰 Posn.atTop) (X : (IteratedFunctionField Θ).Sub ι) : Continuous fun u => atSide Q i (tendsto_shift u h) X :=
  Metric.continuous_iff.2 fun _ _ e => let ⟨δ, p, d⟩ := dist_atSide (𝒰 := 𝒰) Q i X (half_pos e)
    ⟨δ, p, fun _ k => (d _ _ (.of_forall fun _ => by simpa [dist_eq_norm] using k.le)).trans_lt (half_lt_self e)⟩

theorem atSide_neutral (i) (h : Tendsto t 𝒰 Posn.atTop) {Z : L.Sub ι} (n : Neutral Z) : atSide Q i h (germ Θ _ fun _ => Z) = udiag 𝒰 L Z := by
  rw [atSide_germ (.const (Θ.constants_le n))]; fin_cases i <;> simp [side, mirror, Θ.cover.act.const _ n]

variable [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {Y : Coordinate W} (R : S.Realises Y)

structure IsGround (j : SitedFieldEmbedding S.const.lin (IteratedFunctionField Θ)) : Prop where
  base {ι : Type} [Finite ι] {X : Ω.Sub ι} : R.base X → j (S.const.toLin X) = germ Θ _ fun _ => R.emb X
  value (g : Anchor) (m) : j (S.const.toLin (S.value g.g m g.sheet)) = germ Θ _ (Y.fn g m)

variable [Q.Crossings] [H : Q.HasMembers Y]

include H in
theorem exists_isGround : ∃ j : SitedFieldEmbedding S.const.lin (IteratedFunctionField Θ), IsGround R j := by
  have t : Tendsto (fun t : Posn => (1, .exp t.lift)) (cocompact Posn) genericLegs := by
    rw [Posn.cocompact_eq]
    exact .sup_sup (tendsto_comap_iff.2 (by simpa [Function.comp_def, exp_neg] using tendsto_exp_atTop.comp (tendsto_neg_atBot_atTop.comp Posn.tendsto_fst_atBot)))
      (tendsto_map.comp (f := fun t : Posn => (Leg.exp t.lift, 1)) (tendsto_comap_iff.2 (by simpa [Function.comp_def] using Posn.tendsto_fst_atTop)))
  let σ := R.atLegs (t.mono_left (Ultrafilter.of_le _))
  have base {ι : Type} [Finite ι] {X : Ω.Sub ι} (b : R.base X) : σ X = SubField.incl _ (germ Θ Θ.field fun _ => R.emb X) :=
    (R.atLegs_base _ b).trans (incl_germ (R.neutral b)).symm
  have value (g : Anchor) m : σ (S.value g.g m g.sheet) = SubField.incl _ (germ Θ Θ.field (Y.fn g m)) := (R.atLegs_value ..).trans (H.isFn g m).incl_germ.symm
  have mem ⦃ι⦄ [Finite ι] (X : S.const.lin.Sub ι) : legField Θ Θ.field (.of (cocompact Posn)) (fun t => t) (σ.after S.const.incl (fun _ _ => S.const.incl_mem) X) :=
    PartialFieldEmb.mem_of_adjoin (σ.restrict R.const_eq.ge) (fun _ b => (congrArg _ (base b)).mpr (SubField.incl_mem ..))
      (fun _ => (congrArg _ (value ..)).mpr (SubField.incl_mem ..)) (R.const_eq.le (S.const.incl_mem X))
  refine ⟨(σ.after S.const.incl fun _ _ => S.const.incl_mem).codRestrict _ mem, fun b => (SubField.incl _).eq_iff.1 ?_, fun g m => (SubField.incl _).eq_iff.1 ?_⟩
  · rw [← base b]; simp [SubField.incl_toLin (R.base_le b)]
  · rw [← value]; simp [SubField.incl_toLin (S.const_value g.g m)]

include H in
theorem side_fn (g m t) : side Θ 0 (Y.fn g m) (posn t) = Y.member (.ofPoint g.g (.exp t) 1 g.sheet) m := HasMembers.mirror_fn_position Y g m Q (.exp t)

end IteratedFunctionField
end RankTwoForms.Heights
