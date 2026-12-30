import Gln.GaussianModel.FormsAsCovers.Period.Places.Transfer
import Gln.GaussianModel.FormsAsCovers.Correspondence.Hermite.Defs
import Gln.GaussianModel.LanglandsGroup.PrimeLabels.Main

namespace FormsAsCovers.Period.Fast
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Places FormsAsCovers.Close LanglandsGroupTheory Filter Topology MeasureTheory Set
open GaussianFoundations.Ideles (Place pnorm DegOne)
open Maass.Legs (Factors)

variable {F : Type} [Field F] [NumberField F] {L D : Lin} [World L] [World D] [Sheaves D] [Places D] {Θ : Integers.Theta L} {Y Z : Flow}
  {N : Cover Θ Z} {M : Cover Θ Y} {Λ : Labels N F} {Γ : Labels M F} {div : Place F → L.Div} {V : L.Div} {𝔭 : Place F} {q : flow Λ →ₜ* flow Γ}

def IsRestriction (q : flow Λ →ₜ* flow Γ) : Prop := ∃ f, Maass.Legs.Restricts N M f ∧ ∀ w, incl Γ (q w) = f (incl Λ w)

theorem IsRestriction.id : IsRestriction (.id (flow Λ)) := ⟨.id Z, ⟨le_rfl, Function.surjective_id, fun _ => rfl, fun _ _ _ => rfl⟩, fun _ => rfl⟩

theorem IsRestriction.pos (h : IsRestriction q) (w) : (flow Γ).pos (q w) = (flow Λ).pos w :=
  h.elim fun _ h => (congrArg Y.pos (h.2 w)).trans (h.1.pos_eq _)

theorem isPeriod_map {ι : Type*} {B : Boxes F Z ι} {θ} (h : B.IsPeriod 𝔭 θ) (q : Z.Hom Y) : (B.map q).IsPeriod 𝔭 (q θ) :=
  h.imp fun _ ⟨n, p, h⟩ => ⟨n, p, fun j φ ψ a b l => h j (a.comp q) (b.comp q) fun σ m => by
    simpa [move] using l (q σ) (map_mem_closure (map_continuous q) m fun _ => by simp [move])⟩

variable [Sheaves L] [Places L]

variable (Λ div) in
structure IsOrdinary : Prop where
  factors : Factors Θ.primes div
  isTrue : Λ.IsTrue div
  rational : ∀ᶠ 𝔭 in cofinite, IsRational Λ (div 𝔭)

variable (N V) in
theorem ae_periods : ∀ᵐ v, 0 < order V v → N.act.periods v ⊆ periods N V := by
  have b := TopologicalSpace.isBasis_countableBasis Z
  filter_upwards [(ae_ball_iff (TopologicalSpace.countable_countableBasis Z)).2 fun U _ =>
    eventually_imp_distrib_left.2 (@id (∀ᵐ v, ¬(0 < order V v ∧ ∃ u ∈ N.act.periods v, u ∈ U)))] with v h p z m U n
  obtain ⟨W, w, k, sub⟩ := b.mem_nhds_iff.1 n
  exact Frequently.mono (h W w · ⟨p, z, m, k⟩) fun _ => .imp_right (.imp fun _ => .imp_right (sub ·))

variable [Integers.Large L]

theorem IsRational.restrict (h : IsRational Λ V) (r : IsRestriction q) : IsRational Γ V := by
  obtain ⟨f, r, e⟩ := r
  have : Λ.group.FiniteIndex := ⟨Λ.index ▸ Module.finrank_pos.ne'⟩
  have le : Λ.group ≤ Γ.group.comap f.1 := fun z m => show f (incl Λ ⟨z, m⟩) ∈ Γ.group from e _ ▸ (q _).2
  have eq := le.eq_of_not_lt fun l => (Subgroup.index_strictAnti l).ne ((Subgroup.index_comap_of_surjective _ r.surjective).trans (Γ.index.trans Λ.index.symm))
  refine fun t p ε n => (h t p ε n).imp fun x => .imp_right fun h => ?_
  have fix g (m : f g ∈ Γ.group) := h.2 g (eq.ge m)
  have m : M.field x.1.graph := N.galExt.intermediate (rich Θ.constants_le) M.le r.le h.1 fun g k => fix g (M.faithful (f g) ((r.pos_eq _).trans g.2)
    (fun _ _ _ m => (r.act_eq _ m).trans (k _ _ m)) ▸ one_mem _) g.2
  exact ⟨m, r.surjective.forall.2 fun g k z => (r.act_eq g m).trans (fix g k (r.pos_eq g ▸ z))⟩

theorem isPeriod_of_mem (R : Realisation N D) (f : Factors Θ.primes div) (r : IsRational Λ (div 𝔭)) {w θ : flow Λ} (m : incl Λ w ∈ periods N (div 𝔭))
    (c : IsConj w θ) : (boxes Λ R div).IsPeriod 𝔭 θ := by
  obtain ⟨g, k⟩ := isConj_iff.1 c
  have many := r.frequently_stab R (f.nonneg 𝔭) (by simp [f.divisorDegree_div, Module.finrank_pos]) m (g := incl Λ g⁻¹) g⁻¹.2
  rw [← map_inv, ← map_mul, ← map_mul, inv_inv, ← mul_assoc, k] at many
  set V := order (R.ext.div (div 𝔭))
  let I := {J // Catches R.curve V (incl Λ θ) J}
  let top : I := ⟨V, r.regular R (f.nonneg 𝔭), _, univ_mem, .of_forall fun _ p _ _ _ => p⟩
  have : Nonempty I := ⟨top⟩
  let : SemilatticeInf I := Subtype.semilatticeInf fun _ _ => Catches.inf
  have reg (J : I) : R.curve.Regular J := by simpa using J.2.regular zero_le_one
  have pos (J : I) := Regular.integral_pos (reg J) (J.2.pos.elim fun U h =>
    ((many U h.1).and_eventually h.2).mono fun _ ⟨⟨p, u, s, m⟩, h⟩ => h p u s m)
  refine ⟨atBot.map fun J : I => ⟨𝔭, _, reg (J ⊓ top), pos _, .of_forall fun _ => inf_le_right⟩, inferInstance, eventually_map.2 (.of_forall fun _ => rfl),
    fun j φ ψ a b h => ?_⟩
  obtain ⟨J, c, d⟩ := exists_divides top.2 (within_band_of_profile a) (within_band_of_profile b) (j := -j) (by simpa using band_lt_band_mul_on_tsupport a h)
  exact (eventually_le_atBot (α := I) ⟨J, c⟩).mono fun _ l => d.mono (Regular.integrable (reg ⟨J, c⟩)) (.of_forall fun v => inf_le_left.trans (l v))

variable (Λ div) in
def IsPeriodBelow (𝔭 : Place F) (w : flow Λ) : Prop := ∀ ⦃Y : Flow⦄ ⦃M : Cover Θ Y⦄ ⦃Γ : Labels M F⦄ ⦃q : flow Λ →ₜ* flow Γ⦄, IsRestriction q →
  ∀ ⦃D : Lin⦄ [World D] [Sheaves D] [Places D] (R : Realisation M D) ⦃θ⦄, IsConj (q w) θ → (boxes Γ R div).IsPeriod 𝔭 θ

namespace IsOrdinary
variable (h : IsOrdinary Λ div)
include h

theorem eventually_periods : ∀ᶠ 𝔭 in cofinite, (∃ u, Λ.IsFrob 𝔭 (flowEquiv Λ u) ∧ IsPeriodBelow Λ div 𝔭 u) ∧
    ∀ U : Subgroup (flow Λ), (∀ w, (flow Λ).pos w = 0 → IsPeriodBelow Λ div 𝔭 w → w ∈ U) → Hermite.Unramified 𝔭 U := by
  refine Maass.Legs.eventually_primesAbove.1 ?_
  filter_upwards [h.factors.exists_selects ((LanglandsGroupTheory.likely_hasLength N).and h.isTrue), Maass.Legs.eventually_primesAbove.2 h.rational] with p k r 𝔭 m
  obtain ⟨v, k, s, l, t⟩ := k 𝔭 m _ ((withDensity_absolutelyContinuous _ _ (ae_iff.1 (ae_periods N (div 𝔭)))).trans_le bot_le)
  have per w (a : incl Λ w ∈ N.act.periods v) : IsPeriodBelow Λ div 𝔭 w := fun Y M Γ q res D _ _ _ R θ =>
    isPeriod_of_mem R h.factors ((r 𝔭 m).restrict res) fun U n => by
      obtain ⟨f, res, e⟩ := res
      exact (not_not.1 k s.pos a _ (f.continuous.tendsto _ (e w ▸ n))).mono fun _ => .imp_right fun ⟨u, a, b⟩ => ⟨f u, res.periods a, b⟩
  obtain ⟨θ, a, pos⟩ := l.mem
  obtain ⟨u, e, fr⟩ := t 𝔭 s θ a pos
  replace a := e ▸ pow_mem a (primeDegree 𝔭)
  exact ⟨⟨u, fr, per u a⟩, fun U k => ⟨p, _, _, .place N v, m, l, ⟨u, a, fr⟩, fun w a z => k w z (per w a)⟩⟩

theorem eventually_isConj {Fr} (f : AreFrobenius Λ Fr) (q : flow Λ →ₜ* Y) (lie : Y.Lie) :
    ∀ᶠ v : DegOne F in cofinite, ∃ u, IsPeriodBelow Λ div v.1 u ∧ IsConj (q u) (q (Fr v)) := by
  filter_upwards [f.large, Subtype.val_injective.tendsto_cofinite.eventually (h.eventually_periods.and
    (Λ.eventually_conj (H := Y) q lie))] with v fr ⟨⟨⟨u, fu, per⟩, _⟩, conj⟩
  obtain ⟨g, e⟩ : ∃ g, q (Fr v) = q (g * u * g⁻¹) := conj _ _ fu fr
  exact ⟨u, per, isConj_iff.2 ⟨q g, by simp [e]⟩⟩

theorem eventually_isPeriod {Fr} (f : AreFrobenius Λ Fr) (r : IsRestriction q) (lie : Y.Lie) (R : Realisation M D) :
    ∀ᶠ v : DegOne F in cofinite, ∀ θ, IsConj (q (Fr v)) θ → (boxes Γ R div).IsPeriod v.1 θ :=
  (h.eventually_isConj f q (lie_flow Γ lie)).mono fun _ ⟨_, p, c⟩ _ k => p r R (c.trans k)

omit h [Sheaves L] [Places L] [Integers.Large L] in
theorem _root_.FormsAsCovers.Period.Fast.IsPeriodBelow.map {w θ} (h : IsPeriodBelow Λ div 𝔭 w) (R : Realisation N D) {q : (flow Λ).Hom Y} (c : IsConj (q w) θ) :
    ((boxes Λ R div).map q).IsPeriod 𝔭 θ := by
  obtain ⟨g, rfl⟩ := q.surjective.exists.1 (isConj_iff.1 c)
  simpa using isPeriod_map (h .id R (isConj_iff.2 ⟨g, rfl⟩)) q

theorem eventually_isPeriod_map {Fr} (f : AreFrobenius Λ Fr) (R : Realisation N D) (q : (flow Λ).Hom Y) (lie : Y.Lie) :
    ∀ᶠ v : DegOne F in cofinite, ∀ θ, IsConj (q (Fr v)) θ → ((boxes Λ R div).map q).IsPeriod v.1 θ :=
  (h.eventually_isConj f q.1 lie).mono fun _ ⟨_, p, c⟩ _ k => p.map R (c.trans k)

theorem eventually_unramified (R : Realisation N D) : ∀ᶠ 𝔭 in cofinite, ∀ ⦃Y⦄ (q : (flow Λ).Hom Y),
    (∃ w, Y.pos w = Real.log (pnorm 𝔭) ∧ ∀ θ, IsConj w θ → ((boxes Λ R div).map q).IsPeriod 𝔭 θ) ∧
    ∀ U : Subgroup Y, (∀ w, Y.pos w = 0 → (∀ θ, IsConj w θ → ((boxes Λ R div).map q).IsPeriod 𝔭 θ) → w ∈ U) →
      Hermite.Unramified 𝔭 (U.comap q.toMonoidHom) :=
  h.eventually_periods.mono fun _ ⟨⟨u, f, p⟩, k⟩ _ q => ⟨⟨q u, (q.pos_map u).trans f.pos, fun _ => p.map R⟩,
    fun _ m => k _ fun w z p => m (q w) ((q.pos_map w).trans z) fun _ => p.map R⟩

end IsOrdinary
end FormsAsCovers.Period.Fast
