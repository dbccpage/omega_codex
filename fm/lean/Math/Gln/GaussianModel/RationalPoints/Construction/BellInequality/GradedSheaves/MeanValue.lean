import Gln.GaussianModel.RationalPoints.Construction.BellInequality.GradedSheaves.ProductIdentities
import Gln.GaussianModel.RationalPoints.Construction.BellInequality.GradedSheaves.Product.Main
import Gln.GaussianModel.RationalPoints.Construction.BellInequality.GradedSheaves.Labels.Events
import Gln.GaussianModel.RationalPoints.Construction.BellInequality.Comparison.Main
import Gln.GaussianModel.RationalPoints.Construction.BellInequality.Main
import Gln.GaussianModel.RationalPoints.Construction.Poincare.Main
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Main

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat.Stages
open Lin.Sub MeasureTheory Galois Poincare Filter Factored
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {k : Type} [Field k] [Ground k] [Uncountable k]
  [CharZero k] [Module k L.M] [Scalars k L] [c.Equipped k] {I U U₂ E E₁ E₂ : Type} {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)]
  [AddCommGroup U] [Module ℝ U] [ShiftRightModule c.spectrum U] [FiniteDimensional ℝ U] [AddCommGroup U₂] [Module ℝ U₂] [ShiftRightModule c.spectrum U₂] [FiniteDimensional ℝ U₂]
  [AddCommGroup E] [Module ℝ E] [ShiftRightModule c.spectrum E] [FiniteDimensional ℝ E] [AddCommGroup E₁] [Module ℝ E₁] [ShiftRightModule c.spectrum E₁] [FiniteDimensional ℝ E₁]
  [AddCommGroup E₂] [Module ℝ E₂] [ShiftRightModule c.spectrum E₂] [FiniteDimensional ℝ E₂] {W₀ W₁ W' : Stages c (_root_.Fin 2 → E₁) I}
  {R₀ : W₀.Marked k 𝒰} {R₁ : W₁.Marked k 𝒰} {R : W'.Marked k 𝒰}

theorem Marked.piecewise (R : W'.Marked k 𝒰) : Piecewise R.sheaf R.label := ⟨fun B x => R.labels.neutral R.gives x B, R.labels.inv⟩

theorem Regrading.spec_event (G : Regrading R₁ R) (B) (m : MeasurableSet B) (z : R₁.label.law (frontier B) = 0) : G.spec (R₁.label B) = R.label B := by
  refine ((G.to_gr (R₁.labels B m z)).of_eq fun n j => ?_).unique (R.labels B m (G.law ▸ z))
  obtain ⟨a, b⟩ := ((G.fills n _).le fun _ => Piece.lo_le_hi _).2 ⟨j, rfl⟩
  have := (W' n j).lo_le_hi
  by_cases h : R₁.chern n (G.over₁ n j) ∈ B
  · simp [Refinement.gr, Stages.select, G.chern, h, inf_eq_right.2 b, this]
  · simpa [Refinement.gr, Stages.select, G.chern, h] using inf_le_of_left_le a

variable (R₀ R₁) in
structure Triple (y : FlatSheafReading Unit R.sheaf) (η : Label R.lin (Matrix Unit Unit ℂ)) (e : c.spectrum.N) (u : E₁) (D : ℝ) where
  link : Link R₀ R₁ (Pi.single 0 u) (Pi.single 1 u) e
  regrading : Regrading R₁ R
  y₀ : FlatSheafReading Unit R₀.sheaf
  y₁ : FlatSheafReading Unit R₁.sheaf
  η₀ : Label R₀.lin (Matrix Unit Unit ℂ)
  framed : link.Framed 𝒰
  framed' : regrading.Framed link.toDegeneration 𝒰
  moments : Moments R.label.law R₀.label.law D
  testable₂ : y₀.Testable y₁ R₀.label R₁.label link.spec (‖e‖ ^ 2)
  induces : y₁.Induces regrading.spec.toLax y
  labelled₀ : y₀.Labelled u η₀
  zero : η₀.law = .dirac 0
  labelled : y.Labelled u η
  ne : e ≠ 0
  mul : Probe.mul u e = u

namespace Triple
variable {y : FlatSheafReading Unit R.sheaf} {η : Label R.lin (Matrix Unit Unit ℂ)} {e : c.spectrum.N} {u₁ : E₁} {D : ℝ} (T : Triple R₀ R₁ y η e u₁ D)
  {K K₂ : Lin} [Ranked K] [Complete K] [Module k K.M] [Linear k K] [Ranked K₂] [Complete K₂] [Module k K₂.M] [Linear k K₂]
include T

theorem identities {W : Stages c U I} {W₂ : Stages c U₂ I} {f₁ f₂} {p : W.Prod W' W₂ f₁ f₂} (plain : p.Plain) (flat₂ : W₂.Flattens 𝒰)
    {Λ : W.Limit 𝒰 k K} {Λ₂ : W₂.Limit 𝒰 k K₂} {F F₂} (G : Λ.Gives F) (G₂ : Λ₂.Gives F₂) {l r} (a₁ : R.limit.Factors Λ 1 p.fst l) (a₂ : Λ₂.Factors Λ 1 p.snd r)
    {s : ShiftEquivariantMap (_root_.Fin 2 → E) U} {s₂ : ShiftEquivariantMap (_root_.Fin 2 → E₂) U₂} (π₁ : ShiftEquivariantMap E E₁) (π₂ : ShiftEquivariantMap E E₂) (onto : Function.Surjective s)
    (e₁ : ∀ x i, f₁ (s x) i = π₁ (x i)) (e₂ : ∀ x, f₂ (s x) = s₂ fun i => π₂ (x i)) {u} (hu : π₁ u = u₁) (mul : Probe.mul u e = u)
    {y₂ : FlatSheafReading Unit (F₂.comap s₂)} {g₂ b} (h₂ : y₂.Labelled (π₂ u) g₂)
    (A : Factored (F.comap s) y y₂ l r u (FlatSheafReading.heights η) (FlatSheafReading.heights g₂) b) (inv : ∀ B, y₂.Invariant (b B)) (C : ℝ) :
    let B : Set (Matrix _ _ ℂ × Prop) := {m | m.2} ∩ {m | (m.1 1 1).re ≤ C}
    ∫ m in B, (m.1 0 0).re ∂A.J.law = 2 * D * A.J.law.real B ∧ ∫ m in B, ‖m.1 0 1‖ ^ 2 ∂A.J.law = D / ‖e‖ ^ 2 * ∫ m in B, (m.1 1 1).re ∂A.J.law := by
  subst hu
  intro B
  have axis (i) : f₁ (s (Pi.single i u)) = Pi.single i (π₁ u) := funext fun j => by simp [e₁, Pi.single_apply, apply_ite π₁]
  obtain ⟨V₀, V₁, V', S₀, S₁, Λ', G', g, labels, link, re, t₀, t₁, spec⟩ :=
    T.link.exists_prod T.regrading T.framed T.framed' plain flat₂ G G₂ a₁ a₂ onto (axis 0) (axis 1)
  obtain ⟨_, flat₀⟩ := link.flat₀; obtain ⟨_, flat₁⟩ := link.flat; obtain ⟨_, flat⟩ := re.flat
  obtain ⟨N, _, mem, H₀, H₁, H, μ, h⟩ := Degeneration.IsGr.exists_compares (D := link.toDegeneration) (R := re.toRefinement) (fun _ _ _ _ => link.to_gr)
    flat₀ flat₁ S₀.gives S₁.gives link.centred₀ link.centred S₀.labels S₁.labels flat G' fun _ _ _ _ => re.to_gr
  rw [t₀.label, t₁.label] at h
  let f : ShiftEquivariantMap (_root_.Fin 2 → E) (_root_.Fin 2 → E₂) := .pi fun i => π₂.comp (.proj i)
  obtain ⟨_, _, _, _, -⟩ := A.product
  have q := ((p.isProduct G R.gives G₂ a₁ a₂).comap s).comap_right (f := f) e₂
  have q₀ := t₀.isProduct.comap_right (f := f) e₂
  obtain ⟨A₀⟩ := Factored.nonempty (π₁ := .mk' π₁ (map_add _)) (π₂ := .mk' π₂ (map_add _)) (u := u) q₀ (S₀.gives.isFlat flat₀) T.labelled₀ h₂ e₁ (fun _ _ => rfl) inv
  obtain ⟨j⟩ := A.nonempty_joint (g := R.label) labels.inv (labels.invariant G' _)
  obtain ⟨j₀⟩ := A₀.nonempty_joint (g := R₀.label) (t₀.label ▸ S₀.labels.inv) (t₀.label ▸ S₀.labels.invariant S₀.gives _)
  have d := j.degenerates j₀ (G'.isFlat flat) (S₀.gives.isFlat flat₀) mul mem H H₀ H₁ T.labelled₀.invariant_map T.labelled.invariant_map h₂.invariant_map C
    q (t₁.isProduct.comap_right (f := f) e₂) q₀ (congrFun (axis 0) 1) (inv _) T.induces ⟨(spec _).1.1, (spec _).1.2⟩ ⟨(spec _).2.1, (spec _).2.2⟩
    R.piecewise R₁.piecewise R₀.piecewise T.regrading.law.symm T.regrading.spec_event T.testable₂ ⟨μ, fun A p => (h A p).1⟩ fun A p => (h A p).2
  have law := j.hasLaw (G'.isFlat flat) mul mem H C T.labelled.invariant_map h₂.invariant_map fun _ => j.law_apply C
  have law₀ := j₀.hasLaw (S₀.gives.isFlat flat₀) mul mem H₀ C T.labelled₀.invariant_map h₂.invariant_map fun _ => j.law_apply C
  have zero : ∀ᵐ ω ∂j₀.Λ.law, (ω.1.1 0 0).re = 0 := by
    refine ae_of_ae_map (p := (· = 0)) (f := fun ω : Space => (ω.1.1 0 0).re) (by fun_prop) ?_
    have := congr($(j₀.height₁).law)
    simp only [Label.law_map, Label.law_image, T.zero] at this
    rw [this, Measure.map_dirac' (by fun_prop)]; simp
  have := (d.bell law law₀ T.moments congr($(j.snd).law) congr($(j₀.snd).law)).identities T.ne law law₀ T.moments zero
  have m : MeasurableSet B := .inter (measurableSet_setOfPred.2 (by fun_prop)) (measurableSet_le (by fun_prop) (by fun_prop))
  rwa [← j.fst, Label.law_map, setIntegral_map m (by fun_prop) (by fun_prop), setIntegral_map m (by fun_prop) (by fun_prop),
    setIntegral_map m (by fun_prop) (by fun_prop), map_measureReal_apply measurable_fst m]

theorem spreads : R.limit.Spreads y e u₁ (D / ‖e‖ ^ 2) := by
  unfold Limit.Spreads
  intro U U₂ E E₂ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K K₂ _ _ _ _ _ _ _ _ W W₂ f₁ f₂ p plain flat Λ Λ₂ F F₂ G G₂ l r _ _ a₁ a₂ s s₂ π₁ π₂ onto e₁ e₂ u hu mul
    y₂ g₂ b h₂ inv z J x₁ x₂ h event ⟨C, bound⟩
  have q := ((p.isProduct G R.gives G₂ a₁ a₂).comap s).comap_right (f := .pi fun i => π₂.comp (.proj i)) e₂
  have := (T.identities plain flat G G₂ a₁ a₂ π₁ π₂ onto e₁ e₂ hu mul h₂
    (.of q x₁ x₂ (π₁ := .mk' π₁ (map_add _)) (π₂ := .mk' π₂ (map_add _)) (by simpa [hu] using T.labelled) h₂ e₁ (fun _ _ => rfl) h inv event) inv C).2
  rwa [Measure.restrict_congr_set (s := {m : Matrix _ _ ℂ × Prop | m.2}) (t := {m : Matrix (_root_.Fin 2) (_root_.Fin 2) ℂ × Prop | m.2 ∧ (m.1 1 1).re ≤ C})
    (bound.mono fun _ h => propext (iff_self_and.2 h))]

theorem mean : ∫ m, (m () ()).re ∂η.law = 2 * D := by
  obtain ⟨g, d⟩ := Site.exists_disjoint W'.countable W'.countable
  obtain ⟨_, flat⟩ := T.regrading.flat
  have flat₂ := (flat.copy g).flattens ENNReal.ofReal_ne_top
  let p := toProd .id .id W' (W'.copy g) d
  have plain : p.Plain := fun _ _ => rfl
  have h := plain.flattens (flat.flattens ENNReal.ofReal_ne_top) flat₂
  obtain ⟨K, _, _, _, _, Λ, F, G⟩ := h.exists_sheaf (k := k) (Curve.Equipped.swaps k)
  have G₂ := (W'.toCopy g).gives R.gives
  obtain ⟨l, r, q, a₁, a₂⟩ := p.exists_isProduct G R.gives G₂
  obtain ⟨_, _, _, flat', G'⟩ := h.exists_isFlat G
  obtain ⟨A⟩ := Factored.nonempty (π₁ := .id _) (π₂ := .id _) (u := u₁) (b := η.map fun _ => True) q (G'.isFlat flat') T.labelled T.labelled (fun _ _ => rfl)
    (fun _ _ => rfl) T.labelled.invariant_map
  obtain ⟨C, pos⟩ := (((continuous_rk.tendsto _).comp (Scale.tendsto_top (FlatSheafReading.heights η))).eventually_ne (b₂ := 0) (by simp)).exists
  have : ∫ m in {m | m.2} ∩ {m | (m.1 1 1).re ≤ C}, (m.1 0 0).re ∂A.J.law = 2 * D * A.J.law.real _ := (T.identities plain flat₂ G G₂ a₁ a₂ (s := .id) (s₂ := .id)
    .id .id Function.surjective_id (fun _ _ => rfl) (fun _ => rfl) (u := u₁) rfl T.mul (y₂ := y) T.labelled A T.labelled.invariant_map C).1
  rw [(A.integral_first C).1, (A.integral_first C).2, Label.law_map, integral_map (Measurable.aemeasurable (by fun_prop)) (by fun_prop)] at this
  exact mul_right_cancel₀ (by simpa using pos) this

end Triple
end GaussianFoundations.Points.Construction.Flat.Stages
