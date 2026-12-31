import Gln.Functoriality.SmallRank.ModuliSpaces.BailyBorel.AlgebraicityStatements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCusps.UniformisedVarieties
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCusps.StabiliserUnit
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.RingValuedPoints
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.Ampleness
import Gln.Functoriality.SmallRank.ModuliSpaces.BailyBorel.EisensteinExtension
import Gln.Reciprocity.RegularWeight.Lattices.GeometryOfNumbers.ShortVectorsTheorem
import Gln.Reciprocity.RegularWeight.Analysis.HermitianMatrices.ConvexitySublevelSets
import Gln.Functoriality.SmallRank.ModuliSpaces.BailyBorel.ReversedPolynomial
section
set_option linter.unusedSectionVars false
open CategoryTheory AlgebraicGeometry Filter Topology NumberField
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂)
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
open Classical in
def evZ {F : Type} [Field F] [NumberField F] [IsCMField F] {X Y : SmallScheme₂} {f : Y ⟶ Sp ℂ} {ω : Coc X} {a : Y ⟶ X}
    (u : Unif F f ω a) (j : u.J) (U : Y.Opens) (t : Γ(Y, U)) (Z : InfiniteFrame F) : ℂ :=
  if h : ⊤ ≤ u.π j Z ⁻¹ᵁ U then evalAt _ _ h t else 0
def PiHol : Prop := ForallUniformisations fun F _ _ _ _ Y _ ω a u => ∀ (j : u.J) (i : ω.I) (ζ₀ : PlacewiseMatrix F), InDom ζ₀ →
  ⊤ ≤ u.π j (standardFrame ζ₀) ⁻¹ᵁ (a ⁻¹ᵁ ω.U i) → ∃ U : Set (PlacewiseMatrix F), IsOpen U ∧ ζ₀ ∈ U ∧
    (∀ ζ ∈ U, InDom ζ ∧ ⊤ ≤ u.π j (standardFrame ζ) ⁻¹ᵁ (a ⁻¹ᵁ ω.U i)) ∧
    DifferentiableOn ℂ (fun ζ => u.φ i j (standardFrame ζ)) U ∧
    ∀ t : Γ(Y, a ⁻¹ᵁ ω.U i), DifferentiableOn ℂ (fun ζ => evZ u j _ t (standardFrame ζ)) U
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory AlgebraicGeometry Filter Topology NumberField Matrix
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂)
noncomputable section
set_option linter.unusedSectionVars false
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace SectionsAsForms
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem neg_chg {Z : InfiniteFrame F} {h : PlacewiseMatrix F} (hd : placeDetProduct h ≠ 0) (hZ : IsNeg Z) : IsNeg (changeFrame₂ Z h) := fun w =>
  FrameStability.chg_neg (Z w) (h w) (fun h0 => hd (Finset.prod_eq_zero (Finset.mem_univ w) h0)) (hZ w)

theorem splitForm_map_infinitePlace (w : InfinitePlace F) : (Sfm F).map w.embedding = Sfm ℂ := by
  ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [Sfm, Matrix.one_apply, apply_ite]

theorem uni_emb {g : GL BlockIndex₅ F} (hg : IsUni g) (w : InfinitePlace F) :
    (g.val.map w.embedding)ᴴ * Sfm ℂ * g.val.map w.embedding = Sfm ℂ := by
  have e1 : (g.val.map w.embedding)ᴴ = ((g.val.map (cmConjugation F))ᵀ).map w.embedding := by
    ext i j
    simp [conjTranspose_apply, cmConjugation, NumberField.IsCMField.complexEmbedding_complexConj]
  rw [e1, ← splitForm_map_infinitePlace w, ← Matrix.map_mul, ← Matrix.map_mul, hg]

theorem neg_act {g : GL BlockIndex₅ F} (hg : IsUni g) {Z : InfiniteFrame F} (hZ : IsNeg Z) : IsNeg (actF g.val Z) := by
  intro w
  have e : (actF g.val Z w)ᴴ * Sfm ℂ * actF g.val Z w = (Z w)ᴴ * Sfm ℂ * Z w := by
    calc (actF g.val Z w)ᴴ * Sfm ℂ * actF g.val Z w
        = (Z w)ᴴ * ((g.val.map w.embedding)ᴴ * Sfm ℂ * g.val.map w.embedding) * Z w := by
          simp only [actF, conjTranspose_mul, Matrix.mul_assoc]
      _ = (Z w)ᴴ * Sfm ℂ * Z w := by rw [uni_emb hg w]
  rw [e]; exact hZ w

theorem detProd_one : placeDetProduct (1 : PlacewiseMatrix F) = 1 := by simp [placeDetProduct]

theorem act_one (Z : InfiniteFrame F) : actF (1 : GL BlockIndex₅ F).val Z = Z := by
  funext w; simp [actF]

theorem chg_one (Z : InfiniteFrame F) : changeFrame₂ Z 1 = Z := by
  funext w; simp [changeFrame₂]

section U
variable {X Y : SmallScheme₂} {f : Y ⟶ Sp ℂ} {ω : Coc X} {a : Y ⟶ X} (u : Unif F f ω a)

theorem pi_chg (j : u.J) {Z : InfiniteFrame F} (hZ : IsNeg Z) {h : PlacewiseMatrix F} (hd : placeDetProduct h ≠ 0) :
    u.π j (changeFrame₂ Z h) = u.π j Z :=
  ((u.eq_iff j j Z (changeFrame₂ Z h) hZ (neg_chg hd hZ)).2 ⟨rfl, 1, one_mem _, h, hd, by rw [act_one]⟩).symm

theorem pi_act (j : u.J) {Z : InfiniteFrame F} (hZ : IsNeg Z) {γ : GL BlockIndex₅ F} (hγ : γ ∈ u.Γ j) :
    u.π j (actF γ.val Z) = u.π j Z :=
  ((u.eq_iff j j Z (actF γ.val Z) hZ (neg_act ((u.ari j).uni γ hγ) hZ)).2
    ⟨rfl, γ, hγ, 1, by rw [detProd_one]; exact one_ne_zero, by rw [chg_one]⟩).symm

theorem frameEval_eq_evalAt {j : u.J} {U : Y.Opens} (t : Γ(Y, U)) {Z : InfiniteFrame F} (h : ⊤ ≤ u.π j Z ⁻¹ᵁ U) :
    evZ u j U t Z = evalAt (u.π j Z) U h t := dif_pos h

theorem frameEval_congr {j : u.J} {U : Y.Opens} (t : Γ(Y, U)) {Z Z' : InfiniteFrame F} (e : u.π j Z = u.π j Z') :
    evZ u j U t Z = evZ u j U t Z' := by
  unfold evZ; generalize u.π j Z = x at e ⊢; subst e; rfl

theorem ex_chart (ω : Coc X) (a : Y ⟶ X) (x : Sp ℂ ⟶ Y) : ∃ i, ⊤ ≤ x ⁻¹ᵁ (a ⁻¹ᵁ ω.U i) := by
  have hc : a.base (x.base (IsLocalRing.closedPoint ℂ)) ∈ (⨆ i, ω.U i) := by rw [ω.cov]; trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 hc
  refine ⟨i, fun p _ => ?_⟩
  have : p = IsLocalRing.closedPoint ℂ := Subsingleton.elim _ _
  subst this; exact hi

def chartIdx (j : u.J) (Z : InfiniteFrame F) : ω.I := Classical.choose (ex_chart ω a (u.π j Z))

theorem chartIdx_spec (j : u.J) (Z : InfiniteFrame F) : ⊤ ≤ u.π j Z ⁻¹ᵁ (a ⁻¹ᵁ ω.U (chartIdx u j Z)) :=
  Classical.choose_spec (ex_chart ω a (u.π j Z))

def formOfSection (m : ℕ) (s : ∀ i, Γ(Y, a ⁻¹ᵁ ω.U i)) (j : u.J) (Z : InfiniteFrame F) : ℂ :=
  evZ u j _ (s (chartIdx u j Z)) Z / u.φ (chartIdx u j Z) j Z ^ m

theorem indep {m : ℕ} {s : ∀ i, Γ(Y, a ⁻¹ᵁ ω.U i)} (hs : ω.Sec a m s) {j : u.J} {Z : InfiniteFrame F} (hZ : IsNeg Z)
    {i i' : ω.I} (hi : ⊤ ≤ u.π j Z ⁻¹ᵁ (a ⁻¹ᵁ ω.U i)) (hi' : ⊤ ≤ u.π j Z ⁻¹ᵁ (a ⁻¹ᵁ ω.U i')) :
    evZ u j _ (s i) Z / u.φ i j Z ^ m = evZ u j _ (s i') Z / u.φ i' j Z ^ m := by
  have h12 : ⊤ ≤ u.π j Z ⁻¹ᵁ (a ⁻¹ᵁ (ω.U i ⊓ ω.U i')) := fun p hp => ⟨hi hp, hi' hp⟩
  have hsec : evalAt (u.π j Z) _ hi (s i) = evalAt (u.π j Z) _ h12 (a.app (ω.U i ⊓ ω.U i') (ω.c i i' : Γ(X, ω.U i ⊓ ω.U i'))) ^ m *
      evalAt (u.π j Z) _ hi' (s i') := by
    have := congrArg (evalAt (u.π j Z) _ h12) (hs i i')
    rwa [UnitarySimilitudeShimura.RingValuedSectionValues.evalAt_res _ _ h12 hi, UnitarySimilitudeShimura.RingValuedSectionValues.evalAt_mul, UnitarySimilitudeShimura.RingValuedSectionValues.evalAt_pow, UnitarySimilitudeShimura.RingValuedSectionValues.evalAt_res _ _ h12 hi'] at this
  have hph : u.φ i j Z = evalAt (u.π j Z) _ h12 (a.app (ω.U i ⊓ ω.U i') (ω.c i i' : Γ(X, ω.U i ⊓ ω.U i'))) * u.φ i' j Z := by
    have h12' : ⊤ ≤ (u.π j Z ≫ a) ⁻¹ᵁ (ω.U i ⊓ ω.U i') := by rw [Scheme.Hom.comp_preimage]; exact h12
    rw [u.φ_chg i i' j Z h12' hZ, UnitarySimilitudeShimura.RingValuedSectionValues.evalAt_comp (u.π j Z) a le_rfl h12 h12', ← Scheme.Hom.app_eq_appLE]
  have hEne : evalAt (u.π j Z) _ h12 (a.app (ω.U i ⊓ ω.U i') (ω.c i i' : Γ(X, ω.U i ⊓ ω.U i'))) ≠ 0 :=
    (((ω.c i i').isUnit.map (a.app _).hom).map (UnitarySimilitudeShimura.RingValuedSectionValues.evR (u.π j Z) _ h12)).ne_zero
  rw [frameEval_eq_evalAt u _ hi, frameEval_eq_evalAt u _ hi', hsec, hph, mul_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero m hEne)

theorem val_eq {m : ℕ} {s : ∀ i, Γ(Y, a ⁻¹ᵁ ω.U i)} (hs : ω.Sec a m s) {j : u.J} {Z : InfiniteFrame F} (hZ : IsNeg Z)
    {i : ω.I} (hi : ⊤ ≤ u.π j Z ⁻¹ᵁ (a ⁻¹ᵁ ω.U i)) : formOfSection u m s j Z = evZ u j _ (s i) Z / u.φ i j Z ^ m :=
  indep u hs hZ (chartIdx_spec u j Z) hi

theorem repForm {m : ℕ} {s : ∀ i, Γ(Y, a ⁻¹ᵁ ω.U i)} (hs : ω.Sec a m s) : u.Rep m s (formOfSection u m s) := by
  intro i j Z h hZ
  rw [val_eq u hs hZ h, frameEval_eq_evalAt u _ h, div_mul_cancel₀ _ (pow_ne_zero m (u.φ_ne i j Z hZ h))]

theorem frm_hom {m : ℕ} {s : ∀ i, Γ(Y, a ⁻¹ᵁ ω.U i)} (hs : ω.Sec a m s) (j : u.J) (Z : InfiniteFrame F) (h : PlacewiseMatrix F)
    (hZ : IsNeg Z) (hd : placeDetProduct h ≠ 0) : placeDetProduct h ^ (2 * m) * formOfSection u m s j (changeFrame₂ Z h) = formOfSection u m s j Z := by
  have hi := chartIdx_spec u j Z
  have e := pi_chg u j hZ hd
  have hi' : ⊤ ≤ u.π j (changeFrame₂ Z h) ⁻¹ᵁ (a ⁻¹ᵁ ω.U (chartIdx u j Z)) := by rw [e]; exact hi
  rw [val_eq u hs (neg_chg hd hZ) hi', val_eq u hs hZ hi, frameEval_congr u _ e, u.φ_hom _ j Z h hZ hd,
    mul_pow, ← pow_mul, ← mul_div_assoc, mul_div_mul_left _ _ (pow_ne_zero _ hd)]

theorem frm_inv {m : ℕ} {s : ∀ i, Γ(Y, a ⁻¹ᵁ ω.U i)} (hs : ω.Sec a m s) (j : u.J) (γ : GL BlockIndex₅ F)
    (hγ : γ ∈ u.Γ j) (Z : InfiniteFrame F) (hZ : IsNeg Z) : formOfSection u m s j (actF γ.val Z) = formOfSection u m s j Z := by
  have hi := chartIdx_spec u j Z
  have e := pi_act u j hZ hγ
  have hi' : ⊤ ≤ u.π j (actF γ.val Z) ⁻¹ᵁ (a ⁻¹ᵁ ω.U (chartIdx u j Z)) := by rw [e]; exact hi
  rw [val_eq u hs (neg_act ((u.ari j).uni γ hγ) hZ) hi', val_eq u hs hZ hi, frameEval_congr u _ e,
    u.φ_inv _ j Z hZ γ hγ]

end U
end SectionsAsForms
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory AlgebraicGeometry MvPolynomial Filter Topology
open NumberField Matrix
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In ev jpA PullbackCoverOpen)
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
open UniformisedCompactification (pointCoordinates₂)
namespace SeriesExtension
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

open Classical in
def eisensteinChartFunction {X Y : SmallScheme₂} {f : Y ⟶ Sp ℂ} {ω : Coc X} {a : Y ⟶ X} (u : Unif F f ω a) (j : u.J)
    (L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F) (m : ℕ) (i : ω.I) (y : ComplexPointsOver f) : ℂ :=
  if h : ∃ Z, IsNeg Z ∧ u.π j Z = y.1 then
    poincareEisensteinSeries (u.Γ j) L (2 * m) h.choose * u.φ i j h.choose ^ m else 0

def Grow : Prop := EisensteinSeriesBoundaryValues → (∀ (F : Type) [Field F] [NumberField F] [IsCMField F], DiscMajorantPolynomialGrowth F) → BranchLiftsWithMonodromy → PiHol →
  ForallUniformisations fun F _ _ _ _ Y f ω a u => SiegAll F → ∀ j L m i, IsSemi L → IsWt (2 * m) →
    ∀ (W : Y.Opens) (hW : IsAffineOpen W), W ≤ PullbackCoverOpen ω a i → ∀ [Algebra ℂ Γ(Y, W)]
    (hA : algebraMap ℂ Γ(Y, W) = UnitarySimilitudeShimura.AutomorphicAmpleness.rho f W), IsDomain Γ(Y, W) → IsIntegrallyClosed Γ(Y, W) →
    ∀ (n : ℕ) (P : MvPolynomial (Fin n) ℂ →ₐ[ℂ] Γ(Y, W)), Function.Injective P → P.toRingHom.Finite →
    ∃ (η : MvPolynomial (Fin n) ℂ) (M : ℕ), η ≠ 0 ∧ ∀ (k : Fin n) (c : Fin n → ℂ), ∃ C : ℝ,
      ∀ σ : Γ(Y, W) →ₐ[ℂ] ℂ, (∀ l, l ≠ k → pointCoordinates₂ P σ l = c l) → eval (pointCoordinates₂ P σ) η ≠ 0 →
        ‖eisensteinChartFunction u j L m i (jpA hW hA σ)‖ * ‖eval (pointCoordinates₂ P σ) η‖ ^ M ≤ C * (1 + ‖pointCoordinates₂ P σ k‖) ^ M

def EisensteinSectionFamily : Prop := EisensteinSeriesBoundaryValues → PiHol → ForallUniformisations fun F _ _ _ _ Y f ω a u => SiegAll F → ∀ j L m, IsSemi L → IsWt (2 * m) →
  UnitarySimilitudeShimura.AutomorphicAmpleness.Fam ω a m (eisensteinChartFunction u j L m) ∧ ∀ i Z, IsNeg Z → ∀ (y : ComplexPointsOver f), u.π j Z = y.1 →
    eisensteinChartFunction u j L m i y = poincareEisensteinSeries (u.Γ j) L (2 * m) Z * u.φ i j Z ^ m

end SeriesExtension
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory AlgebraicGeometry MvPolynomial Filter Topology NumberField Matrix
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In ev jpA PullbackCoverOpen)
noncomputable section
set_option linter.unusedSectionVars false
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace SeriesExtension
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {X Y : SmallScheme₂} {f : Y ⟶ Sp ℂ} {ω : Coc X} {a : Y ⟶ X}
  (u : Unif F f ω a) {j : u.J} {L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F} {m : ℕ}

theorem inv_val (hE : IsUnitaryModularForm (u.Γ j) (2 * m) (poincareEisensteinSeries (u.Γ j) L (2 * m))) (i : ω.I) {Z Z' : InfiniteFrame F} (hZ : IsNeg Z)
    (hZ' : IsNeg Z') (e : u.π j Z = u.π j Z') :
    poincareEisensteinSeries (u.Γ j) L (2 * m) Z * u.φ i j Z ^ m = poincareEisensteinSeries (u.Γ j) L (2 * m) Z' * u.φ i j Z' ^ m := by
  obtain ⟨-, γ, hγ, h, hh, rfl⟩ := (u.eq_iff j j Z Z' hZ hZ').1 e
  have hW := SectionsAsForms.neg_act ((u.ari j).uni γ hγ) hZ
  have h1 := hE.hom _ h hW hh
  rw [u.φ_hom i j _ h hW hh, u.φ_inv i j Z hZ γ hγ, ← hE.inv γ hγ Z hZ, ← h1]
  ring

theorem eisensteinChartFunction_eq (hE : IsUnitaryModularForm (u.Γ j) (2 * m) (poincareEisensteinSeries (u.Γ j) L (2 * m))) (i : ω.I) {Z : InfiniteFrame F} (hZ : IsNeg Z)
    (y : ComplexPointsOver f) (e : u.π j Z = y.1) : eisensteinChartFunction u j L m i y = poincareEisensteinSeries (u.Γ j) L (2 * m) Z * u.φ i j Z ^ m := by
  have h : ∃ Z, IsNeg Z ∧ u.π j Z = y.1 := ⟨Z, hZ, e⟩
  rw [eisensteinChartFunction, dif_pos h]
  exact inv_val u hE i h.choose_spec.1 hZ (h.choose_spec.2.trans e.symm)

theorem eisensteinChartFunction_eq_zero_of_ne (i : ω.I) {j' : u.J} (hj : j' ≠ j) {Z : InfiniteFrame F} (hZ : IsNeg Z) (y : ComplexPointsOver f)
    (e : u.π j' Z = y.1) : eisensteinChartFunction u j L m i y = 0 := by
  rw [eisensteinChartFunction, dif_neg]
  rintro ⟨Z', hZ', e'⟩
  exact hj ((u.eq_iff j j' Z' Z hZ' hZ).1 (e'.trans e.symm)).1.symm

theorem eisensteinChartFunction_transition (hE : IsUnitaryModularForm (u.Γ j) (2 * m) (poincareEisensteinSeries (u.Γ j) L (2 * m))) (i i' : ω.I) (y : ComplexPointsOver f)
    (h : In y (a ⁻¹ᵁ (ω.U i ⊓ ω.U i'))) :
    eisensteinChartFunction u j L m i y = ev _ (UnitarySimilitudeShimura.AutomorphicAmpleness.cc ω a i i') y ^ m * eisensteinChartFunction u j L m i' y := by
  obtain ⟨j', Z, hZ, e⟩ := u.surj y.1 y.2
  by_cases hj : j' = j
  · subst hj
    obtain ⟨y₁, hy₁⟩ := y
    dsimp only at e
    subst e
    have hX : ⊤ ≤ (u.π j' Z ≫ a) ⁻¹ᵁ (ω.U i ⊓ ω.U i') := h
    have hd : ev _ (UnitarySimilitudeShimura.AutomorphicAmpleness.cc ω a i i') ⟨u.π j' Z, hy₁⟩ = evalAt _ _ hX (ω.c i i' : Γ(X, ω.U i ⊓ ω.U i')) := by
      have := UnitarySimilitudeShimura.RingValuedSectionValues.evalAt_comp (u.π j' Z) a (le_refl _) h hX (ω.c i i' : Γ(X, ω.U i ⊓ ω.U i'))
      rw [Scheme.Hom.appLE_eq_app] at this
      rw [UnitarySimilitudeShimura.AutomorphicAmpleness.ev_of _ h]
      exact this.symm
    rw [eisensteinChartFunction_eq u hE i hZ _ rfl, eisensteinChartFunction_eq u hE i' hZ _ rfl, hd, u.φ_chg i i' j' Z hX hZ]
    ring
  · rw [eisensteinChartFunction_eq_zero_of_ne u i hj hZ y e, eisensteinChartFunction_eq_zero_of_ne u i' hj hZ y e, mul_zero]

end SeriesExtension
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory AlgebraicGeometry MvPolynomial Filter Topology NumberField Matrix
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In ev jpA PullbackCoverOpen)
noncomputable section
set_option linter.unusedSectionVars false
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace UnitaryCusps
variable [IwahoriModel.Rank]
open UniformisedCompactification (pointCoordinates₂)
namespace SeriesExtension
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {X Y : SmallScheme₂} {f : Y ⟶ Sp ℂ} {ω : Coc X} {a : Y ⟶ X}
  (u : Unif F f ω a) {j : u.J} {L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F} {m : ℕ}

theorem eisensteinChartFunction_locally_holomorphic {n : ℕ} (hs : SmoothOfRelativeDimension n f) (hE : IsUnitaryModularForm (u.Γ j) (2 * m) (poincareEisensteinSeries (u.Γ j) L (2 * m)))
    (i : ω.I) {y₀ : ComplexPointsOver f} (h : In y₀ (PullbackCoverOpen ω a i)) : UnitarySimilitudeShimura.AutomorphicAmpleness.IsLocallyHolomorphicAt (eisensteinChartFunction u j L m i) y₀ := by
  classical
  obtain ⟨W, hW, hy, hle, hst⟩ := UnitarySimilitudeShimura.AutomorphicAmpleness.exists_std hs h
  let := UnitarySimilitudeShimura.AutomorphicAmpleness.algOn f W
  have : Algebra.IsStandardSmoothOfRelativeDimension n ℂ Γ(Y, W) := hst.toAlgebra
  have := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth (R := ℂ) (S := Γ(Y, W)) n
  have hfin : Algebra.FiniteType ℂ Γ(Y, W) := inferInstance
  have hf : (hW.fromSpec : Sp Γ(Y, W) ⟶ Y) ≫ f = specMapOfRingHom₂ (algebraMap ℂ Γ(Y, W)) := UnitarySimilitudeShimura.AutomorphicAmpleness.fromSpec_f hW
  have hU : ⊤ ≤ ((hW.fromSpec : Sp Γ(Y, W) ⟶ Y) ≫ a) ⁻¹ᵁ ω.U i := by
    intro p _
    change ((hW.fromSpec : Sp Γ(Y, W) ⟶ Y) ≫ a) p ∈ ω.U i
    rw [Scheme.Hom.comp_apply]
    exact hle (hW.range_fromSpec ▸ Set.mem_range_self _ : _ ∈ (W : Set Y))
  obtain ⟨c, j', v, hv, hφ, hz⟩ := u.hol i Γ(Y, W) n hW.fromSpec (UnitarySimilitudeShimura.AutomorphicAmpleness.evA y₀ W hy) hf hU
  obtain ⟨t, ht⟩ := c.crd
  let G : (Fin n → ℂ) → ℂ := fun z => if j' = j then poincareEisensteinSeries (u.Γ j) L (2 * m) (v z) * u.φ i j (v z) ^ m else 0
  refine ⟨W, hW, n, t, c.r, G, hy, c.pos, ?_, ?_⟩
  · by_cases hj : j' = j
    · subst hj
      simp only [G, if_pos rfl]
      exact (hE.hol.comp hv fun z hz' => show v z ∈ {Z | IsNeg Z} from (hz z hz').1).mul (hφ.pow m)
    · simp only [G, if_neg hj]
      exact differentiableOn_const (0 : ℂ)
  obtain ⟨S, ε, hε, hS⟩ := c.nhd c.r c.pos
  have e1 : ∀ᶠ z in 𝓝 y₀, ∀ s ∈ S, ‖ev W s z - ev W s y₀‖ < ε := by
    rw [Filter.eventually_all_finset]
    intro s _
    have := (UnitarySimilitudeShimura.AutomorphicAmpleness.ev_cont s hy).tendsto
    rw [Metric.tendsto_nhds] at this
    simpa [dist_eq_norm] using this ε hε
  filter_upwards [e1, UnitarySimilitudeShimura.AutomorphicAmpleness.ev_in hy] with z h1 h2
  obtain ⟨ζ, hζ, e⟩ := hS (UnitarySimilitudeShimura.AutomorphicAmpleness.evA z W h2) fun s hs' => by
    rw [UnitarySimilitudeShimura.AutomorphicAmpleness.evA_apply, UnitarySimilitudeShimura.AutomorphicAmpleness.evA_apply]; exact h1 s hs'
  have hζ' := Metric.ball_subset_ball (min_le_left _ _) hζ
  have e3 : ∀ q, ev W (t q) z - ev W (t q) y₀ = ζ q := fun q => by
    have := ht ζ hζ' q
    rw [e, UnitarySimilitudeShimura.AutomorphicAmpleness.evA_apply, UnitarySimilitudeShimura.AutomorphicAmpleness.evA_apply] at this
    rw [this]; ring
  have e4 : (fun q => ev W (t q) z - ev W (t q) y₀) = ζ := funext e3
  refine ⟨h2, by rw [e4]; exact hζ', ?_⟩
  rw [e4]
  obtain ⟨h5, h6⟩ := hz ζ hζ'
  have h7 : u.π j' (v ζ) = z.1 := by
    rw [h6, e]
    exact (UnitarySimilitudeShimura.RingValuedSectionValues.eq_spec' hW z.1 h2).symm
  by_cases hj : j' = j
  · subst hj
    simp only [G, if_pos rfl]
    exact eisensteinChartFunction_eq u hE i h5 z h7
  · simp only [G, if_neg hj]
    exact eisensteinChartFunction_eq_zero_of_ne u i hj h5 z h7

theorem eisensteinChartFunction_isFamily {n : ℕ} (hs : SmoothOfRelativeDimension n f) (hE : IsUnitaryModularForm (u.Γ j) (2 * m) (poincareEisensteinSeries (u.Γ j) L (2 * m))) :
    UnitarySimilitudeShimura.AutomorphicAmpleness.Fam ω a m (eisensteinChartFunction u j L m) :=
  ⟨fun i i' y h => eisensteinChartFunction_transition u hE i i' y h, fun i _ h => eisensteinChartFunction_locally_holomorphic u hs hE i h⟩

end SeriesExtension
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory AlgebraicGeometry MvPolynomial Filter Topology
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In ev jpA PullbackCoverOpen)
noncomputable section
set_option linter.unusedSectionVars false
namespace UnitaryCusps
variable [IwahoriModel.Rank]
open UniformisedCompactification (LineReg2 pointCoordinates₂)
open UniformisedCompactification.EisensteinAlgebraicity (Ext)
namespace SeriesExtension
variable {X Y : SmallScheme₂} {f : Y ⟶ Sp ℂ} {ω : Coc X} {a : Y ⟶ X} {m : ℕ}

def HasAxisLineGrowth (f : Y ⟶ Sp ℂ) (ω : Coc X) (a : Y ⟶ X) (S : ω.I → ComplexPointsOver f → ℂ) : Prop :=
  ∀ i (W : Y.Opens) (hW : IsAffineOpen W), W ≤ PullbackCoverOpen ω a i → ∀ [Algebra ℂ Γ(Y, W)]
    (hA : algebraMap ℂ Γ(Y, W) = UnitarySimilitudeShimura.AutomorphicAmpleness.rho f W), IsDomain Γ(Y, W) → IsIntegrallyClosed Γ(Y, W) →
    ∀ (n : ℕ) (P : MvPolynomial (Fin n) ℂ →ₐ[ℂ] Γ(Y, W)), Function.Injective P → P.toRingHom.Finite →
    ∃ (η : MvPolynomial (Fin n) ℂ) (M M' : ℕ), η ≠ 0 ∧ ∀ (k : Fin n) (c : Fin n → ℂ), ∃ C : ℝ,
      ∀ σ : Γ(Y, W) →ₐ[ℂ] ℂ, (∀ l, l ≠ k → pointCoordinates₂ P σ l = c l) → eval (pointCoordinates₂ P σ) η ≠ 0 →
        ‖S i (jpA hW hA σ)‖ * ‖eval (pointCoordinates₂ P σ) η‖ ^ M ≤ C * (1 + ‖pointCoordinates₂ P σ k‖) ^ M'

theorem locReg [IsAffineHom a] (hs : Smooth f) (hL : LineReg2) (hExt : Ext) {S : ω.I → ComplexPointsOver f → ℂ}
    (fam : UnitarySimilitudeShimura.AutomorphicAmpleness.Fam ω a m S) (hG : HasAxisLineGrowth f ω a S) (i₀ : ω.I) {y₀ : ComplexPointsOver f} (h₀ : In y₀ (PullbackCoverOpen ω a i₀)) :
    ∃ (U : Y.Opens) (φ : Γ(Y, U)), In y₀ U ∧ U ≤ PullbackCoverOpen ω a i₀ ∧ ∀ y : ComplexPointsOver f, In y U → S i₀ y = ev U φ y := by
  have hV : IsAffineOpen (PullbackCoverOpen ω a i₀) := (ω.aff i₀).preimage a
  obtain ⟨b, hb1, hb2, dom, ic⟩ := UnitarySimilitudeShimura.AutomorphicAmpleness.exists_normal hs hV h₀ h₀
  set D := Y.basicOpen b with hDdef
  have hDa : IsAffineOpen D := hV.basicOpen b
  let := UnitarySimilitudeShimura.AutomorphicAmpleness.algOn f D
  have hA : algebraMap ℂ Γ(Y, D) = UnitarySimilitudeShimura.AutomorphicAmpleness.rho f D := rfl
  have sm : Algebra.Smooth ℂ Γ(Y, D) := UnitarySimilitudeShimura.AutomorphicAmpleness.rho_smooth hs hDa
  obtain ⟨s, x, hinj, hfin⟩ := exists_finite_inj_algHom_of_fg ℂ Γ(Y, D)
  obtain ⟨η, M, M', hη, hgr⟩ := hG i₀ D hDa hb2 hA dom ic s x hinj hfin
  let : Algebra (MvPolynomial (Fin s) ℂ) Γ(Y, D) := x.toRingHom.toAlgebra
  have : IsScalarTower ℂ (MvPolynomial (Fin s) ℂ) Γ(Y, D) :=
    IsScalarTower.of_algebraMap_eq fun z => (x.commutes z).symm
  have : FaithfulSMul (MvPolynomial (Fin s) ℂ) Γ(Y, D) := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have : Module.Finite (MvPolynomial (Fin s) ℂ) Γ(Y, D) := hfin
  let g : (Γ(Y, D) →ₐ[ℂ] ℂ) → ℂ := fun σ => S i₀ (jpA hDa hA σ)
  have hol : ∀ (U : Set (Fin s → ℂ)) (q : (Fin s → ℂ) → (Γ(Y, D) →ₐ[ℂ] ℂ)), IsOpen U →
      (∀ a ∈ U, eval a η ≠ 0) → (∀ a ∈ U, pointCoordinates₂ x (q a) = a) → (∀ b, DifferentiableOn ℂ (fun a => q a b) U) →
      DifferentiableOn ℂ (fun a => g (q a)) U := fun U q hU _ _ h3 a₀ ha₀ => by
    refine DifferentiableAt.differentiableWithinAt ?_
    have hd : ∀ b : Γ(Y, D), DifferentiableAt ℂ (fun a => ev D b (jpA hDa hA (q a))) a₀ := fun b => by
      simp only [UnitarySimilitudeShimura.AutomorphicAmpleness.eval_pointOfAlgHom]
      exact (h3 b).differentiableAt (hU.mem_nhds ha₀)
    exact UnitarySimilitudeShimura.AutomorphicAmpleness.IsLocallyHolomorphicAt.diff (fam.loc i₀ _ ((UnitarySimilitudeShimura.AutomorphicAmpleness.pointOfAlgHom_mem hDa hA (q a₀)).mono hb2)) hDa
      (Eventually.of_forall fun a => UnitarySimilitudeShimura.AutomorphicAmpleness.pointOfAlgHom_mem hDa hA (q a)) hd
  obtain ⟨b', c', hc', hv⟩ := hL s Γ(Y, D) x g η M M' hinj hfin hη hol hgr
  have hbdd : ∀ R : ℝ, ∃ C : ℝ, ∀ σ : Γ(Y, D) →ₐ[ℂ] ℂ, ‖pointCoordinates₂ x σ‖ ≤ R → ‖g σ‖ ≤ C := fun R => by
    have hK : IsCompact {y : ComplexPointsOver f | In y D ∧ ∀ q, ‖ev D (x (MvPolynomial.X q)) y‖ ≤ R} :=
      UnitarySimilitudeShimura.AutomorphicAmpleness.isCompact_K hDa (fun q => x (MvPolynomial.X q)) (fun _ => R) fun e => by
        obtain ⟨Cg, Dg, hC0, hg⟩ := UnitarySimilitudeShimura.AutomorphicAmpleness.growth (m := s) (B := Γ(Y, D)) e
        refine ⟨Cg * (1 + max R 0) ^ Dg, fun y hy hq => ?_⟩
        have h1 := hg (UnitarySimilitudeShimura.AutomorphicAmpleness.evB hA y hy)
        have h2 : ‖UnitarySimilitudeShimura.ExtensionOfPoints.pt s (UnitarySimilitudeShimura.AutomorphicAmpleness.evB hA y hy)‖ ≤ max R 0 :=
          (pi_norm_le_iff_of_nonneg (le_max_right _ _)).2 fun q => by
            have : UnitarySimilitudeShimura.ExtensionOfPoints.pt s (UnitarySimilitudeShimura.AutomorphicAmpleness.evB hA y hy) q = ev D (x (MvPolynomial.X q)) y := UnitarySimilitudeShimura.AutomorphicAmpleness.evalAlgHom_apply₂ hA y hy _
            rw [this]; exact (hq q).trans (le_max_left _ _)
        simp only [UnitarySimilitudeShimura.AutomorphicAmpleness.evalAlgHom_apply₂] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (by linarith) _) hC0)
    have hcont : ContinuousOn (S i₀) {y : ComplexPointsOver f | In y D ∧ ∀ q, ‖ev D (x (MvPolynomial.X q)) y‖ ≤ R} :=
      fun y hy => (fam.loc i₀ y (hy.1.mono hb2)).cont.continuousWithinAt
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont
    refine ⟨C, fun σ hσ => hC _ ⟨UnitarySimilitudeShimura.AutomorphicAmpleness.pointOfAlgHom_mem hDa hA σ, fun q => ?_⟩⟩
    rw [UnitarySimilitudeShimura.AutomorphicAmpleness.eval_pointOfAlgHom]
    exact (norm_le_pi_norm (pointCoordinates₂ x σ) q).trans hσ
  obtain ⟨e, q, hq0, hqe⟩ := hExt s Γ(Y, D) x g b' c' hinj hfin hc'
    (fun σ hσ => by rw [hv σ hσ, div_mul_cancel₀ _ hσ]) hbdd
  have hjp : ∀ (y : ComplexPointsOver f) (h : In y D), jpA hDa hA (UnitarySimilitudeShimura.AutomorphicAmpleness.evB hA y h) = y := fun y h =>
    UnitarySimilitudeShimura.AutomorphicAmpleness.complexPointsOver_ext_of_ev_eq hDa (UnitarySimilitudeShimura.AutomorphicAmpleness.pointOfAlgHom_mem hDa hA _) h fun b => by rw [UnitarySimilitudeShimura.AutomorphicAmpleness.eval_pointOfAlgHom, UnitarySimilitudeShimura.AutomorphicAmpleness.evalAlgHom_apply₂]
  have hall : ∀ y : ComplexPointsOver f, In y D → S i₀ y = ev D e y := by
    intro y₁ h1
    by_contra hne
    have hcont : ContinuousAt (fun y => S i₀ y - ev D e y) y₁ :=
      (fam.loc i₀ _ (h1.mono hb2)).cont.sub (UnitarySimilitudeShimura.AutomorphicAmpleness.ev_cont e h1)
    have h2 := hcont.eventually_ne (sub_ne_zero.2 hne)
    have h3 := mem_closure_iff_frequently.1 (UnitarySimilitudeShimura.AutomorphicAmpleness.dense_D hDa hA q hq0 h1)
    obtain ⟨y, hy1, ⟨hy2, hy3⟩⟩ := (h2.and_frequently h3).exists
    apply hy1
    have h4 := hqe (UnitarySimilitudeShimura.AutomorphicAmpleness.evB hA y hy2) hy3
    simp only [g, hjp, UnitarySimilitudeShimura.AutomorphicAmpleness.evalAlgHom_apply₂] at h4
    exact sub_eq_zero.2 h4
  exact ⟨D, e, hb1, hb2, hall⟩

end SeriesExtension
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory AlgebraicGeometry MvPolynomial Filter Topology NumberField Matrix
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In ev jpA PullbackCoverOpen)
noncomputable section
set_option linter.unusedSectionVars false
namespace UnitaryCusps
variable [IwahoriModel.Rank]
open UniformisedCompactification (LineReg2 LocalSectionFamily₂ lineReg2)
open UniformisedCompactification.EisensteinAlgebraicity (Ext)
namespace SeriesExtension
variable {X Y : SmallScheme₂} {f : Y ⟶ Sp ℂ} {ω : Coc X} {a : Y ⟶ X} {m : ℕ}

theorem glue [LocallyOfFiniteType f] [IsAffineHom a] (hs : Smooth f) (hL : LineReg2) (hExt : Ext)
    {S : ω.I → ComplexPointsOver f → ℂ} (fam : UnitarySimilitudeShimura.AutomorphicAmpleness.Fam ω a m S) (hG : HasAxisLineGrowth f ω a S) :
    ∃ s : LocalSectionFamily₂ ω a, ω.Sec a m s ∧ ∀ i (y : ComplexPointsOver f), In y (PullbackCoverOpen ω a i) → S i y = ev _ (s i) y := by
  have := UnitarySimilitudeShimura.AutomorphicAmpleness.isReduced_of_smooth hs
  have hsect : ∀ i₀, ∃ φ : Γ(Y, PullbackCoverOpen ω a i₀), ∀ y : ComplexPointsOver f, In y (PullbackCoverOpen ω a i₀) → S i₀ y = ev _ φ y := fun i₀ => by
    have hr := fun y : {y : ComplexPointsOver f // In y (PullbackCoverOpen ω a i₀)} => locReg hs hL hExt fam hG i₀ y.2
    choose U φ h1 h2 h3 using hr
    have hc : PullbackCoverOpen ω a i₀ ≤ iSup U := UnitarySimilitudeShimura.AutomorphicAmpleness.opens_le_of_complexPoints (f := f) fun y hy => UnitarySimilitudeShimura.AutomorphicAmpleness.in_iSup.2 ⟨⟨y, hy⟩, h1 ⟨y, hy⟩⟩
    obtain ⟨s, hs1⟩ : ∃ s : Γ(Y, PullbackCoverOpen ω a i₀), ∀ y, Y.presheaf.map (homOfLE (h2 y)).op s = φ y :=
      (Y.sheaf.existsUnique_gluing' U (PullbackCoverOpen ω a i₀) (fun y => homOfLE (h2 y)) hc φ
      (fun y y' => UnitarySimilitudeShimura.AutomorphicAmpleness.ext_ev (f := f) fun z hz => by
        have a1 := UnitarySimilitudeShimura.AutomorphicAmpleness.in_inf.1 hz
        change ev _ (Y.presheaf.map (homOfLE inf_le_left).op (φ y)) z =
          ev _ (Y.presheaf.map (homOfLE inf_le_right).op (φ y')) z
        rw [UnitarySimilitudeShimura.AutomorphicAmpleness.ev_res _ _ hz, UnitarySimilitudeShimura.AutomorphicAmpleness.ev_res _ _ hz, ← h3 y z a1.1, ← h3 y' z a1.2])).exists
    refine ⟨s, fun y hy => ?_⟩
    rw [h3 ⟨y, hy⟩ y (h1 _), ← hs1 ⟨y, hy⟩, UnitarySimilitudeShimura.AutomorphicAmpleness.ev_res _ _ (h1 _)]
  choose s hs using hsect
  refine ⟨s, fun i i' => UnitarySimilitudeShimura.AutomorphicAmpleness.ext_ev (f := f) fun y hy => ?_, hs⟩
  have hi : In y (PullbackCoverOpen ω a i) := hy.mono (a.preimage_mono inf_le_left)
  have hi' : In y (PullbackCoverOpen ω a i') := hy.mono (a.preimage_mono inf_le_right)
  rw [UnitarySimilitudeShimura.AutomorphicAmpleness.ev_res _ _ hy, UnitarySimilitudeShimura.AutomorphicAmpleness.ev_mul _ _ hy, UnitarySimilitudeShimura.AutomorphicAmpleness.ev_pow _ _ hy, UnitarySimilitudeShimura.AutomorphicAmpleness.ev_res _ _ hy, ← hs i y hi, ← hs i' y hi']
  exact fam.tr i i' y hy

def GrowAll : Prop := ForallUniformisations fun F _ _ _ _ _ f ω a u => SiegAll F → ∀ j L m, IsSemi L → IsWt (2 * m) →
  HasAxisLineGrowth f ω a (eisensteinChartFunction u j L m)

theorem eisenstein_seriesAreSections_of_growth_extension (hAN : EisensteinSeriesBoundaryValues) (hGr : GrowAll) (hExt : Ext) : EisensteinSeriesAreSections := by
  intro F _ _ _ X Y _ f _ ω a _ u hSieg j L m hL hW
  have hsm : Smooth f := SmoothOfRelativeDimension.smooth (unitaryDomainDim F) f
  have : LocallyOfFiniteType f := inferInstance
  have hE := (hAN F hSieg (u.Γ j) (u.Λ j) u.n L (2 * m) (u.ari j) hL hW).1
  obtain ⟨s, hsec, hval⟩ := glue inferInstance lineReg2 hExt (eisensteinChartFunction_isFamily u (n := unitaryDomainDim F) inferInstance hE)
    (hGr F X Y f ω a u hSieg j L m hL hW)
  refine ⟨s, hsec, fun i j' Z h hZ => ?_⟩
  have hy : In (⟨u.π j' Z, u.ovr j' Z hZ⟩ : ComplexPointsOver f) (PullbackCoverOpen ω a i) := h
  calc evalAt _ _ h (s i) = ev _ (s i) (⟨u.π j' Z, u.ovr j' Z hZ⟩ : ComplexPointsOver f) := (UnitarySimilitudeShimura.AutomorphicAmpleness.ev_of (s i) hy).symm
    _ = eisensteinChartFunction u j L m i ⟨u.π j' Z, u.ovr j' Z hZ⟩ := (hval i _ hy).symm
    _ = _ := by
      dsimp only
      split_ifs with hj
      · subst hj; exact eisensteinChartFunction_eq u hE i hZ _ rfl
      · rw [zero_mul]; exact eisensteinChartFunction_eq_zero_of_ne u i hj hZ _ rfl

end SeriesExtension
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory AlgebraicGeometry MvPolynomial Filter Topology NumberField Matrix
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In ev jpA PullbackCoverOpen)
noncomputable section
set_option linter.unusedSectionVars false
namespace UnitaryCusps
variable [IwahoriModel.Rank]
open UniformisedCompactification (pointCoordinates₂)
namespace PeterssonGrowth

def GrowthWithIndependentExponents : Prop := EisensteinSeriesBoundaryValues → (∀ (F : Type) [Field F] [NumberField F] [IsCMField F], DiscMajorantPolynomialGrowth F) → BranchLiftsWithMonodromy → PiHol →
  ForallUniformisations fun F _ _ _ _ Y f ω a u => SiegAll F → ∀ j L m i, IsSemi L → IsWt (2 * m) →
    ∀ (W : Y.Opens) (hW : IsAffineOpen W), W ≤ PullbackCoverOpen ω a i → ∀ [Algebra ℂ Γ(Y, W)]
    (hA : algebraMap ℂ Γ(Y, W) = UnitarySimilitudeShimura.AutomorphicAmpleness.rho f W), IsDomain Γ(Y, W) → IsIntegrallyClosed Γ(Y, W) →
    ∀ (n : ℕ) (P : MvPolynomial (Fin n) ℂ →ₐ[ℂ] Γ(Y, W)), Function.Injective P → P.toRingHom.Finite →
    ∃ (η : MvPolynomial (Fin n) ℂ) (M M' : ℕ), η ≠ 0 ∧ ∀ (k : Fin n) (c : Fin n → ℂ), ∃ C : ℝ,
      ∀ σ : Γ(Y, W) →ₐ[ℂ] ℂ, (∀ l, l ≠ k → pointCoordinates₂ P σ l = c l) → eval (pointCoordinates₂ P σ) η ≠ 0 →
        ‖SeriesExtension.eisensteinChartFunction u j L m i (jpA hW hA σ)‖ * ‖eval (pointCoordinates₂ P σ) η‖ ^ M ≤ C * (1 + ‖pointCoordinates₂ P σ k‖) ^ M'

def HodgeBoundNoetherCoords : Prop := ForallUniformisations fun F _ _ _ _ Y f ω a u => ∀ (i : ω.I) (W : Y.Opens) (hW : IsAffineOpen W),
    W ≤ PullbackCoverOpen ω a i → ∀ [Algebra ℂ Γ(Y, W)] (hA : algebraMap ℂ Γ(Y, W) = UnitarySimilitudeShimura.AutomorphicAmpleness.rho f W), IsDomain Γ(Y, W) →
    ∀ (n : ℕ) (P : MvPolynomial (Fin n) ℂ →ₐ[ℂ] Γ(Y, W)), Function.Injective P → P.toRingHom.Finite →
    ∃ (a₀ : MvPolynomial (Fin n) ℂ) (K K' : ℕ) (C : ℝ), a₀ ≠ 0 ∧ ∀ (σ : Γ(Y, W) →ₐ[ℂ] ℂ) (j : u.J) (Z : InfiniteFrame F),
      IsNeg Z → u.π j Z = (jpA hW hA σ).1 →
        ‖u.φ i j Z‖ * ‖eval (pointCoordinates₂ P σ) a₀‖ ^ K ≤ C * (1 + ‖pointCoordinates₂ P σ‖) ^ K' * petF Z

def GrowCov : Prop := BranchLiftsWithMonodromy → ForallUniformisations fun F _ _ _ _ Y f _ _ u => ∀ (W : Y.Opens) (hW : IsAffineOpen W)
    [Algebra ℂ Γ(Y, W)] (hA : algebraMap ℂ Γ(Y, W) = UnitarySimilitudeShimura.AutomorphicAmpleness.rho f W), IsDomain Γ(Y, W) →
    ∀ (n : ℕ) (P : MvPolynomial (Fin n) ℂ →ₐ[ℂ] Γ(Y, W)), Function.Injective P → P.toRingHom.Finite →
    ∃ (δ : MvPolynomial (Fin n) ℂ) (R : ℕ), δ ≠ 0 ∧ ∀ (k : Fin n) (c : Fin n → ℂ),
      ∃ (B : Type) (_ : Finite B) (j : B → u.J) (Z : B → ℂ → InfiniteFrame F) (A : ℝ),
        (∀ β, DifferentiableOn ℂ (Z β) {v | 0 < v.im} ∧ ∀ v : ℂ, 0 < v.im → IsNeg (Z β v)) ∧
        ∀ σ : Γ(Y, W) →ₐ[ℂ] ℂ, (∀ l, l ≠ k → pointCoordinates₂ P σ l = c l) → eval (pointCoordinates₂ P σ) δ ≠ 0 →
          ∃ β, ∃ v : ℂ, 1 ≤ v.im ∧ |v.re| ≤ 1 ∧ v.im * ‖eval (pointCoordinates₂ P σ) δ‖ ≤ A * (1 + ‖pointCoordinates₂ P σ k‖) ^ R ∧
            u.π (j β) (Z β v) = (jpA hW hA σ).1

variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem disc_bound {Λ : Submodule (𝓞 F) (BlockIndex₅ → F)} (hfg : Λ.FG) (hT : DiscMajorantPolynomialGrowth F) {k : ℕ} {g : InfiniteFrame F → ℂ}
    (hg : HasLatticeModerateGrowth Λ k g) : ∃ c : ℕ, ∀ (Zf : ℂ → InfiniteFrame F), DifferentiableOn ℂ Zf {v | 0 < v.im} →
    (∀ v : ℂ, 0 < v.im → IsNeg (Zf v)) → ∃ C : ℝ, 0 ≤ C ∧
      ∀ v : ℂ, 1 ≤ v.im → |v.re| ≤ 1 → ‖g (Zf v)‖ ^ 2 * petF (Zf v) ^ k ≤ C * v.im ^ c := by
  obtain ⟨N, hN⟩ := hT
  obtain ⟨C2, c2, hm⟩ := hg
  set n : ℕ := ⌈c2⌉₊ with hn'
  refine ⟨N * n, fun Zf hd hn => ?_⟩
  obtain ⟨C1, hC1, hb⟩ := hN Zf 0 (by simpa using hd) (by simpa using hn) Complex.I (by simp)
  obtain ⟨μ, hμ, hev⟩ := MajorantFreeAction.nrm_low hfg (hn Complex.I (by simp))
  have hlow := hev.self_of_nhds
  refine ⟨max C2 0 * (C1 / μ + 1) ^ n, by positivity, fun v hv hre => ?_⟩
  have hv0 : 0 < v.im := by linarith
  have hpow : 1 ≤ v.im ^ N := one_le_pow₀ hv
  set H : ℝ := C1 * v.im ^ N / μ + 1 with hH
  have hH1 : 1 ≤ H := by
    have : 0 ≤ C1 * v.im ^ N / μ := by positivity
    linarith
  have hZ := hn v hv0
  have key : ∀ w ∈ Λ, w ≠ 0 → 1 ≤ H * nrmF (Zf v) w := by
    intro w hw hw0
    have h1 := (hb v (by simpa using hv) (by simpa using hre) w).1
    have hμw := hlow w hw hw0
    have hnn : 0 ≤ nrmF (Zf v) w :=
      Finset.prod_nonneg fun p _ => MajorantFreeAction.majorantNormSq_nonneg_of_negative_frame _ (hZ p) _
    simp only [sub_zero] at h1
    have hz : v.im ^ (-(N : ℤ)) * v.im ^ N = 1 := by
      rw [_root_.zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]
    have h2 : C1⁻¹ * v.im ^ (-(N : ℤ)) * μ ≤ nrmF (Zf v) w :=
      le_trans (mul_le_mul_of_nonneg_left hμw (by positivity)) h1
    have h3 : C1 * v.im ^ N / μ * (C1⁻¹ * v.im ^ (-(N : ℤ)) * μ) = 1 := by
      field_simp
      rw [mul_comm (v.im ^ N), hz]
    calc (1 : ℝ) = C1 * v.im ^ N / μ * (C1⁻¹ * v.im ^ (-(N : ℤ)) * μ) := h3.symm
      _ ≤ C1 * v.im ^ N / μ * nrmF (Zf v) w := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ H * nrmF (Zf v) w := by rw [hH, add_mul]; linarith
  have hm1 := hm (Zf v) hZ H hH1 key
  have hr : H ^ c2 ≤ H ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_le hH1 (Nat.le_ceil c2)
  rw [Real.rpow_natCast] at hr
  have hHle : H ≤ (C1 / μ + 1) * v.im ^ N := by
    rw [hH, add_mul, one_mul, div_mul_eq_mul_div]
    linarith
  have hHn : H ^ n ≤ (C1 / μ + 1) ^ n * v.im ^ (N * n) := by
    rw [pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by linarith) hHle n
  calc ‖g (Zf v)‖ ^ 2 * petF (Zf v) ^ k ≤ C2 * H ^ c2 := hm1
    _ ≤ max C2 0 * H ^ c2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ max C2 0 * H ^ n := mul_le_mul_of_nonneg_left hr (le_max_right _ _)
    _ ≤ max C2 0 * ((C1 / μ + 1) ^ n * v.im ^ (N * n)) := mul_le_mul_of_nonneg_left hHn (le_max_right _ _)
    _ = max C2 0 * (C1 / μ + 1) ^ n * v.im ^ (N * n) := by ring

theorem disc_half {Λ : Submodule (𝓞 F) (BlockIndex₅ → F)} (hfg : Λ.FG) (hT : DiscMajorantPolynomialGrowth F) {m : ℕ} {g : InfiniteFrame F → ℂ}
    (hg : HasLatticeModerateGrowth Λ (2 * m) g) : ∃ c : ℕ, 1 ≤ c ∧ ∀ (Zf : ℂ → InfiniteFrame F), DifferentiableOn ℂ Zf {v | 0 < v.im} →
    (∀ v : ℂ, 0 < v.im → IsNeg (Zf v)) → ∃ C : ℝ, 0 ≤ C ∧
      ∀ v : ℂ, 1 ≤ v.im → |v.re| ≤ 1 → ‖g (Zf v)‖ * petF (Zf v) ^ m ≤ C * v.im ^ c := by
  obtain ⟨c, hc⟩ := disc_bound hfg hT hg
  refine ⟨c + 1, by omega, fun Zf hd hn => ?_⟩
  obtain ⟨C, hC0, hC⟩ := hc Zf hd hn
  refine ⟨1 + C, by linarith, fun v hv hre => ?_⟩
  have h1 := hC v hv hre
  set x := ‖g (Zf v)‖ * petF (Zf v) ^ m
  have hx : x ^ 2 = ‖g (Zf v)‖ ^ 2 * petF (Zf v) ^ (2 * m) := by
    simp only [x]; rw [mul_pow, ← pow_mul, mul_comm m 2]
  have h2 : x ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg (x - 1)]
  have h3 : v.im ^ c ≤ v.im ^ (c + 1) := pow_le_pow_right₀ hv (by omega)
  have h4 : 1 ≤ v.im ^ (c + 1) := one_le_pow₀ hv
  rw [hx] at h2
  calc x ≤ 1 + C * v.im ^ c := by linarith
    _ ≤ v.im ^ (c + 1) + C * v.im ^ (c + 1) := by gcongr
    _ = (1 + C) * v.im ^ (c + 1) := by ring

end PeterssonGrowth
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory AlgebraicGeometry Filter Topology NumberField
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂)
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace BranchSections
def HolomorphicBranchSections : Prop := ∀ (e D : ℕ) (T : Type) [CommRing T] [Algebra ℂ T]
  (P : MvPolynomial (Fin (e + 1)) ℂ →ₐ[ℂ] T) (η : MvPolynomial (Fin (e + 1)) ℂ) (hη : IsUnit (P η)),
  (IsLocalization.Away.lift (S := Localization.Away η) η (g := P.toRingHom) hη).Finite →
  (IsLocalization.Away.lift (S := Localization.Away η) η (g := P.toRingHom) hη).Etale →
  (∀ c : Fin (e + 1) → ℂ, {χ : T →ₐ[ℂ] ℂ | ∀ i, χ (P (MvPolynomial.X i)) = c i}.ncard ≤ D) →
  ∀ (c : Fin (e + 1) → ℂ) (ε : ℝ), 0 < ε →
  (∀ s : ℂ, s ≠ 0 → ‖s‖ < ε → MvPolynomial.eval (c + Pi.single 0 s) η ≠ 0) →
  ∃ (B : Type) (_ : Finite B) (s : B → ℂ → (T →ₐ[ℂ] ℂ)) (σ : B → B), Nat.card B ≤ D ∧
    (∀ b (t : T), DifferentiableOn ℂ (fun v => s b v t) {v | 0 < v.im}) ∧
    (∀ b (v : ℂ), 0 < v.im → ∀ i, s b v (P (MvPolynomial.X i)) =
      (c + Pi.single 0 (ε * Complex.exp (2 * Real.pi * Complex.I * v)) : Fin (e + 1) → ℂ) i) ∧
    (∀ b b' (v : ℂ), 0 < v.im → s b v = s b' v → b = b') ∧
    (∀ b (v : ℂ), 0 < v.im → s b (v + 1) = s (σ b) v) ∧
    ∀ (χ : T →ₐ[ℂ] ℂ) (v : ℂ), 0 < v.im →
      (∀ i, χ (P (MvPolynomial.X i)) = (c + Pi.single 0 (ε * Complex.exp (2 * Real.pi * Complex.I * v)) : Fin (e + 1) → ℂ) i) →
      ∃ b, χ = s b v
def HolomorphicCurveLift : Prop := ForallUniformisations fun F _ _ _ _ Y f _ _ u => ∀ (T : Type) [CommRing T] [Algebra ℂ T] (y : Sp T ⟶ Y)
  (s : ℂ → (T →ₐ[ℂ] ℂ)), y ≫ f = specMapOfRingHom₂ (algebraMap ℂ T) →
  (∀ t : T, DifferentiableOn ℂ (fun v => s v t) {v | 0 < v.im}) →
  ∃ (j : u.J) (Z : ℂ → InfiniteFrame F), DifferentiableOn ℂ Z {v | 0 < v.im} ∧
    ∀ v : ℂ, 0 < v.im → IsNeg (Z v) ∧ u.π j (Z v) = specMapOfRingHom₂ (s v).toRingHom ≫ y
def LiftsDifferByDeck : Prop := ForallUniformisations fun F _ _ _ _ _ _ _ _ u => ∀ (j : u.J) (Z Z' : ℂ → InfiniteFrame F),
  ContinuousOn Z {v | 0 < v.im} → ContinuousOn Z' {v | 0 < v.im} →
  (∀ v : ℂ, 0 < v.im → IsNeg (Z v) ∧ IsNeg (Z' v) ∧ u.π j (Z v) = u.π j (Z' v)) →
  ∃ γ ∈ u.Γ j, ∀ v : ℂ, 0 < v.im → ∃ h, placeDetProduct h ≠ 0 ∧ Z' v = changeFrame₂ (actF γ.val (Z v)) h
theorem iter_shift {B T : Type} [CommRing T] [Algebra ℂ T] {s : B → ℂ → (T →ₐ[ℂ] ℂ)} {σ : B → B}
    (hσ : ∀ b (v : ℂ), 0 < v.im → s b (v + 1) = s (σ b) v) (n : ℕ) :
    ∀ b (v : ℂ), 0 < v.im → s b (v + n) = s (σ^[n] b) v := by
  induction n with
  | zero => intro b v _; simp
  | succ n ih =>
    intro b v hv
    have h1 : (0 : ℝ) < (v + n).im := by simpa using hv
    rw [Function.iterate_succ_apply, ← ih (σ b) v hv, ← hσ b (v + n) h1]
    congr 1; push_cast; ring
theorem periodic {B T : Type} [Finite B] [CommRing T] [Algebra ℂ T] {s : B → ℂ → (T →ₐ[ℂ] ℂ)} {σ : B → B} {D : ℕ}
    (hB : Nat.card B ≤ D) (hinj : ∀ b b' (v : ℂ), 0 < v.im → s b v = s b' v → b = b')
    (hσ : ∀ b (v : ℂ), 0 < v.im → s b (v + 1) = s (σ b) v) :
    ∀ b (v : ℂ), 0 < v.im → s b (v + (D.factorial : ℝ)) = s b v := by
  classical
  have : Fintype B := Fintype.ofFinite B
  have hσi : Function.Injective σ := by
    intro b b' h
    apply hinj b b' (Complex.I + 1) (by simp)
    rw [hσ b Complex.I (by simp), hσ b' Complex.I (by simp), h]
  let p : Equiv.Perm B := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσi)
  have hpow : p ^ D.factorial = 1 := by
    have h1 : p ^ Fintype.card (Equiv.Perm B) = 1 := pow_card_eq_one
    rw [Fintype.card_perm] at h1
    obtain ⟨k, hk⟩ := Nat.factorial_dvd_factorial (show Fintype.card B ≤ D by rwa [← Nat.card_eq_fintype_card])
    rw [hk, pow_mul, h1, one_pow]
  intro b v hv
  have hc : ((D.factorial : ℝ) : ℂ) = ((D.factorial : ℕ) : ℂ) := Complex.ofReal_natCast _
  rw [hc, iter_shift hσ D.factorial b v hv]
  have h3 : (⇑p)^[D.factorial] = ⇑(p ^ D.factorial) := Equiv.Perm.iterate_eq_pow p _
  have h4 : (⇑p : B → B) = σ := rfl
  rw [h4] at h3
  rw [h3, hpow]
  rfl
theorem branchLiftsWithMonodromy_of_lifts_of_deck (hs : HolomorphicBranchSections) (hl : HolomorphicCurveLift) (hd : LiftsDifferByDeck) : BranchLiftsWithMonodromy := by
  unfold BranchLiftsWithMonodromy ForallUniformisations
  intro F _ _ _ X Y _ f _ ω a _ u e D T _ _ P η hη y hy hfin het hD c ε hε hc
  obtain ⟨B, hB, s, σ, hcard, hhol, -, hinj, hσ, hcov⟩ := hs e D T P η hη hfin het hD c ε hε hc
  have hper := periodic hcard hinj hσ
  have hL := fun b => hl F X Y f ω a u T y (s b) hy (hhol b)
  choose j Z hZ using hL
  have hdk : ∀ b, ∃ γ ∈ u.Γ (j b), ∀ v : ℂ, 0 < v.im →
      ∃ h, placeDetProduct h ≠ 0 ∧ Z b (v + (D.factorial : ℝ)) = changeFrame₂ (actF γ.val (Z b v)) h := by
    intro b
    have hsh : ContinuousOn (fun v : ℂ => v + ((D.factorial : ℝ) : ℂ)) {v | 0 < v.im} :=
      (continuous_id.add continuous_const).continuousOn
    apply hd F X Y f ω a u (j b) (Z b) (fun v => Z b (v + (D.factorial : ℝ))) (hZ b).1.continuousOn
    · refine (hZ b).1.continuousOn.comp hsh ?_
      intro v hv
      simpa using hv
    · intro v hv
      have hv' : 0 < (v + ((D.factorial : ℝ) : ℂ)).im := by simpa using hv
      refine ⟨((hZ b).2 v hv).1, ((hZ b).2 _ hv').1, ?_⟩
      rw [((hZ b).2 v hv).2, ((hZ b).2 _ hv').2, hper b v hv]
  choose γ hγ hγZ using hdk
  refine ⟨B, hB, j, Z, γ, fun b => ⟨(hZ b).1, hγ b, fun v hv => ⟨((hZ b).2 v hv).1, hγZ b v hv⟩⟩, ?_⟩
  intro χ v hv hχ
  obtain ⟨b, rfl⟩ := hcov χ v hv hχ
  exact ⟨b, ((hZ b).2 v hv).2⟩
end BranchSections
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory AlgebraicGeometry Filter Topology NumberField
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂)
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace BranchSections
set_option linter.unusedSectionVars false
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem frame_action_mul (g g' : Matrix BlockIndex₅ BlockIndex₅ F) (Z : InfiniteFrame F) : actF (g * g') Z = actF g (actF g' Z) := by
  funext w
  simp only [actF]
  rw [Matrix.map_mul, Matrix.mul_assoc]
theorem frame_action_one (Z : InfiniteFrame F) : actF 1 Z = Z := by
  funext w
  simp only [actF]
  rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
theorem frame_action_change_of_frame_comm (g : Matrix BlockIndex₅ BlockIndex₅ F) (Z : InfiniteFrame F) (h : PlacewiseMatrix F) : actF g (changeFrame₂ Z h) = changeFrame₂ (actF g Z) h := by
  funext w
  simp only [actF, changeFrame₂, Matrix.mul_assoc]
theorem change_of_frame_mul (Z : InfiniteFrame F) (h h' : PlacewiseMatrix F) : changeFrame₂ (changeFrame₂ Z h) h' = changeFrame₂ Z (h * h') := by
  funext w
  simp only [changeFrame₂, Pi.mul_apply, Matrix.mul_assoc]
theorem det_ne {k : PlacewiseMatrix F} (hk : placeDetProduct k ≠ 0) (w : InfinitePlace F) : (k w).det ≠ 0 :=
  Finset.prod_ne_zero_iff.mp hk w (Finset.mem_univ w)
theorem change_of_frame_inv_cancel {k : PlacewiseMatrix F} (hk : placeDetProduct k ≠ 0) (A : InfiniteFrame F) : changeFrame₂ (changeFrame₂ A k) k⁻¹ = A := by
  funext w
  simp only [changeFrame₂, Pi.inv_apply]
  rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (det_ne hk w)), Matrix.mul_one]
theorem change_of_frame_cancel_inv {k : PlacewiseMatrix F} (hk : placeDetProduct k ≠ 0) (A : InfiniteFrame F) : changeFrame₂ (changeFrame₂ A k⁻¹) k = A := by
  funext w
  simp only [changeFrame₂, Pi.inv_apply]
  rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (det_ne hk w)), Matrix.mul_one]
theorem frame_action_inv_cancel (γ : GL BlockIndex₅ F) (Z : InfiniteFrame F) : actF (γ⁻¹).val (actF γ.val Z) = Z := by
  rw [← frame_action_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, frame_action_one]
theorem cont_act (M : Matrix BlockIndex₅ BlockIndex₅ F) (k : PlacewiseMatrix F) : Continuous fun Z : InfiniteFrame F => changeFrame₂ (actF M Z) k :=
  continuous_pi fun w => (continuous_const.matrix_mul (continuous_apply w)).matrix_mul continuous_const
abbrev RelAt (Z Z' : ℂ → InfiniteFrame F) (γ : GL BlockIndex₅ F) (v : ℂ) : Prop := ∃ h, placeDetProduct h ≠ 0 ∧ Z' v = changeFrame₂ (actF γ.val (Z v)) h
theorem loc {Γ : Subgroup (GL BlockIndex₅ F)}
    (hfree : ∀ Z, IsNeg Z → ∃ U ∈ 𝓝 Z, ∀ γ ∈ Γ, ∀ Z' ∈ U, IsNeg Z' → ∀ Z'' ∈ U, ∀ h, actF γ.val Z' = changeFrame₂ Z'' h → γ = 1)
    {Z Z' : ℂ → InfiniteFrame F} {Ω : Set ℂ} (hΩ : IsOpen Ω) (hZ : ContinuousOn Z Ω) (hZ' : ContinuousOn Z' Ω)
    (hneg : ∀ v ∈ Ω, IsNeg (Z v)) {v₀ : ℂ} (hv₀ : v₀ ∈ Ω) {γ₁ : GL BlockIndex₅ F} (hγ₁ : γ₁ ∈ Γ) {h₁ : PlacewiseMatrix F}
    (hd₁ : placeDetProduct h₁ ≠ 0) (he₁ : Z' v₀ = changeFrame₂ (actF γ₁.val (Z v₀)) h₁) :
    ∀ᶠ v in 𝓝 v₀, v ∈ Ω ∧ ∀ γ ∈ Γ, ∀ h, placeDetProduct h ≠ 0 → Z' v = changeFrame₂ (actF γ.val (Z v)) h → γ = γ₁ := by
  obtain ⟨U, hU, hUp⟩ := hfree (Z v₀) (hneg v₀ hv₀)
  obtain ⟨W, hW⟩ : ∃ W : ℂ → InfiniteFrame F, W = fun v => changeFrame₂ (actF (γ₁⁻¹).val (Z' v)) h₁⁻¹ := ⟨_, rfl⟩
  have hW0 : W v₀ = Z v₀ := by
    rw [hW]
    simp only
    rw [he₁, frame_action_change_of_frame_comm, frame_action_inv_cancel, change_of_frame_inv_cancel hd₁]
  have hWc : ContinuousAt W v₀ := by
    rw [hW]
    exact (cont_act _ _).continuousAt.comp (hZ'.continuousAt (hΩ.mem_nhds hv₀))
  have e1 : ∀ᶠ v in 𝓝 v₀, Z v ∈ U := hZ.continuousAt (hΩ.mem_nhds hv₀) hU
  have e2 : ∀ᶠ v in 𝓝 v₀, W v ∈ U := hWc (by rw [hW0]; exact hU)
  filter_upwards [e1, e2, hΩ.mem_nhds hv₀] with v hv1 hv2 hv3
  refine ⟨hv3, fun γ hγ h hd he => ?_⟩
  have hWv : W v = changeFrame₂ (changeFrame₂ (actF (γ₁⁻¹ * γ).val (Z v)) h) h₁⁻¹ := by
    rw [hW]
    simp only
    rw [he, frame_action_change_of_frame_comm, Units.val_mul, frame_action_mul]
  have key : actF (γ₁⁻¹ * γ).val (Z v) = changeFrame₂ (W v) (h₁ * h⁻¹) := by
    rw [← change_of_frame_mul, hWv, change_of_frame_cancel_inv hd₁, change_of_frame_inv_cancel hd]
  have := hUp (γ₁⁻¹ * γ) (Γ.mul_mem (Γ.inv_mem hγ₁) hγ) (Z v) hv1 (hneg v hv3) (W v) hv2 _ key
  exact (inv_mul_eq_one.mp this).symm
theorem brDeck (hf : ∀ (F : Type) [Field F] [NumberField F] [IsCMField F], FreeProperlyDiscontinuousAction F) : LiftsDifferByDeck := by
  unfold LiftsDifferByDeck ForallUniformisations
  intro F _ _ _ X Y _ f _ ω a _ u j Z Z' hZ hZ' hpt
  have hΩ : IsOpen {v : ℂ | 0 < v.im} := isOpen_lt continuous_const Complex.continuous_im
  have hfree := ((hf F) (u.Γ j) (u.Λ j) u.n (u.ari j)).2
  have hneg : ∀ v ∈ {v : ℂ | 0 < v.im}, IsNeg (Z v) := fun v hv => (hpt v hv).1
  have hex : ∀ v : ℂ, 0 < v.im → ∃ γ ∈ u.Γ j, ∃ h, placeDetProduct h ≠ 0 ∧ Z' v = changeFrame₂ (actF γ.val (Z v)) h := fun v hv =>
    ((u.eq_iff j j (Z v) (Z' v) (hpt v hv).1 (hpt v hv).2.1).mp (hpt v hv).2.2).2
  have hI : (0 : ℝ) < Complex.I.im := by simp
  obtain ⟨γ₀, hγ₀, h₀, hd₀, he₀⟩ := hex Complex.I hI
  refine ⟨γ₀, hγ₀, fun v hv => (show RelAt Z Z' γ₀ v from ?_)⟩
  have hop1 : ∀ v : ℂ, 0 < v.im → RelAt Z Z' γ₀ v → ∀ᶠ x in 𝓝 v, x ∈ {v : ℂ | 0 < v.im} → RelAt Z Z' γ₀ x := by
    rintro v hv ⟨h, hd, he⟩
    filter_upwards [loc hfree hΩ hZ hZ' hneg hv hγ₀ hd he] with x hx _
    obtain ⟨γ, hγ, h', hd', he'⟩ := hex x hx.1
    have e : γ = γ₀ := hx.2 γ hγ h' hd' he'
    rw [e] at he'
    exact ⟨h', hd', he'⟩
  have hop2 : ∀ v : ℂ, 0 < v.im → ¬ RelAt Z Z' γ₀ v → ∀ᶠ x in 𝓝 v, x ∈ {v : ℂ | 0 < v.im} → ¬ RelAt Z Z' γ₀ x := by
    intro v hv hn
    obtain ⟨γ₁, hγ₁, h₁, hd₁, he₁⟩ := hex v hv
    filter_upwards [loc hfree hΩ hZ hZ' hneg hv hγ₁ hd₁ he₁] with x hx _ hr
    obtain ⟨h', hd', he'⟩ := hr
    have e : γ₀ = γ₁ := hx.2 γ₀ hγ₀ h' hd' he'
    rw [← e] at he₁
    exact hn ⟨h₁, hd₁, he₁⟩
  have hpc : IsPreconnected {v : ℂ | 0 < v.im} := (convex_halfSpace_im_gt 0).isPreconnected
  by_contra hn
  obtain ⟨x, hxΩ, hx1, hx2⟩ := hpc (interior {x | x ∈ {v : ℂ | 0 < v.im} → RelAt Z Z' γ₀ x})
    (interior {x | x ∈ {v : ℂ | 0 < v.im} → ¬ RelAt Z Z' γ₀ x}) isOpen_interior isOpen_interior
    (fun x hx => by
      by_cases hp : RelAt Z Z' γ₀ x
      · exact Or.inl (mem_interior_iff_mem_nhds.mpr (hop1 x hx hp))
      · exact Or.inr (mem_interior_iff_mem_nhds.mpr (hop2 x hx hp)))
    ⟨Complex.I, hI, mem_interior_iff_mem_nhds.mpr (hop1 _ hI ⟨h₀, hd₀, he₀⟩)⟩
    ⟨v, hv, mem_interior_iff_mem_nhds.mpr (hop2 v hv hn)⟩
  exact interior_subset hx2 hxΩ (interior_subset hx1 hxΩ)
theorem branchLifts_of_sections_lift (hs : HolomorphicBranchSections) (hl : HolomorphicCurveLift) (hf : ∀ (F : Type) [Field F] [NumberField F] [IsCMField F], FreeProperlyDiscontinuousAction F) :
    BranchLiftsWithMonodromy :=
  branchLiftsWithMonodromy_of_lifts_of_deck hs hl (brDeck hf)
end BranchSections
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open Filter Topology NumberField
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
open UniformisedCompactification.AlgebraicBranchLifting (LocalBranchFibres FiberOverExpCurve)
namespace BranchSections
def FiniteCoverSections : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] (Fib : ℂ → Set X),
  (∀ v₀ : ℂ, 0 < v₀.im → (Fib v₀).Finite ∧ ∃ U ∈ 𝓝 v₀, ∃ σ : X → ℂ → X,
    (∀ x ∈ Fib v₀, ContinuousOn (σ x) U ∧ σ x v₀ = x ∧ ∀ v ∈ U, σ x v ∈ Fib v) ∧
    ∀ v ∈ U, ∀ y ∈ Fib v, ∃ x ∈ Fib v₀, y = σ x v) →
  (∀ v₀ : ℂ, 0 < v₀.im → ∀ x ∈ Fib v₀, ∃ S : ℂ → X, ContinuousOn S {v | 0 < v.im} ∧ S v₀ = x ∧
    ∀ v : ℂ, 0 < v.im → S v ∈ Fib v) ∧
  ∀ (W : Set ℂ) (S S' : ℂ → X), IsOpen W → IsPreconnected W → W ⊆ {v | 0 < v.im} → ContinuousOn S W →
    ContinuousOn S' W → (∀ v ∈ W, S v ∈ Fib v ∧ S' v ∈ Fib v) → ∀ v₀ ∈ W, S v₀ = S' v₀ → ∀ v ∈ W, S v = S' v
theorem fibre_periodic_add_one {e : ℕ} {T : Type} [CommRing T] [Algebra ℂ T] (P : MvPolynomial (Fin (e + 1)) ℂ →ₐ[ℂ] T)
    (c : Fin (e + 1) → ℂ) (ε : ℝ) (v : ℂ) : FiberOverExpCurve P c ε (v + 1) = FiberOverExpCurve P c ε v := by
  have h : Complex.exp (2 * Real.pi * Complex.I * (v + 1)) = Complex.exp (2 * Real.pi * Complex.I * v) := by
    rw [mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  simp only [FiberOverExpCurve, h]
theorem holomorphicBranchSections_of (hloc : LocalBranchFibres) (hmono : FiniteCoverSections) : HolomorphicBranchSections := by
  intro e D T _ _ P η hη hfin het hD c ε hε hc
  let tX : TopologicalSpace (T →ₐ[ℂ] ℂ) := TopologicalSpace.induced (fun χ : T →ₐ[ℂ] ℂ => (χ : T → ℂ)) inferInstance
  have hind : Topology.IsInducing (fun χ : T →ₐ[ℂ] ℂ => (χ : T → ℂ)) := ⟨rfl⟩
  have : T2Space (T →ₐ[ℂ] ℂ) := T2Space.of_injective_continuous DFunLike.coe_injective hind.continuous
  have hL := hloc e D T P η hη hfin het hD c ε hε hc
  have hcont : ∀ (U : Set ℂ) (σ : ℂ → (T →ₐ[ℂ] ℂ)), (∀ t : T, DifferentiableOn ℂ (fun v => σ v t) U) →
      ContinuousOn σ U := fun U σ h =>
    hind.continuousOn_iff.mpr (continuousOn_pi.mpr fun t => (h t).continuousOn)
  obtain ⟨hex, huniq⟩ := hmono (T →ₐ[ℂ] ℂ) (FiberOverExpCurve P c ε) (fun v₀ hv₀ => by
    obtain ⟨hfin0, U, hU, hvU, σ, hσ, hcov⟩ := hL v₀ hv₀
    exact ⟨hfin0, U, hU.mem_nhds hvU, σ, fun x hx => ⟨hcont U _ (hσ x hx).1, (hσ x hx).2⟩, hcov⟩)
  have hΩo : IsOpen {v : ℂ | 0 < v.im} := isOpen_lt continuous_const Complex.continuous_im
  have hΩc : IsPreconnected {v : ℂ | 0 < v.im} := (convex_halfSpace_im_gt 0).isPreconnected
  have hI : (0 : ℝ) < Complex.I.im := by simp
  have uΩ : ∀ S S' : ℂ → (T →ₐ[ℂ] ℂ), ContinuousOn S {v | 0 < v.im} → ContinuousOn S' {v | 0 < v.im} →
      (∀ v : ℂ, 0 < v.im → S v ∈ FiberOverExpCurve P c ε v) → (∀ v : ℂ, 0 < v.im → S' v ∈ FiberOverExpCurve P c ε v) →
      ∀ v₀ : ℂ, 0 < v₀.im → S v₀ = S' v₀ → ∀ v : ℂ, 0 < v.im → S v = S' v :=
    fun S S' h1 h2 h3 h4 v₀ hv₀ he v hv =>
      huniq _ S S' hΩo hΩc subset_rfl h1 h2 (fun w hw => ⟨h3 w hw, h4 w hw⟩) v₀ hv₀ he v hv
  choose S hSc hS0 hSf using fun (b : FiberOverExpCurve P c ε Complex.I) => hex Complex.I hI b.1 b.2
  have : Finite (FiberOverExpCurve P c ε Complex.I) := (hL Complex.I hI).1.to_subtype
  have hshc : ∀ b, ContinuousOn (fun v => S b (v + 1)) {v | 0 < v.im} := fun b =>
    (hSc b).comp (continuous_id.add continuous_const).continuousOn (fun v hv => by simpa using hv)
  have hshf : ∀ b (v : ℂ), 0 < v.im → S b (v + 1) ∈ FiberOverExpCurve P c ε v := fun b v hv => by
    have := hSf b (v + 1) (by simpa using hv)
    rwa [fibre_periodic_add_one] at this
  refine ⟨FiberOverExpCurve P c ε Complex.I, inferInstance, S, fun b => ⟨S b (Complex.I + 1), hshf b Complex.I hI⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Nat.card_coe_set_eq]
    exact hD _
  · intro b t v hv
    obtain ⟨-, U, hU, hvU, σl, hσl, -⟩ := hL v hv
    have hx : S b v ∈ FiberOverExpCurve P c ε v := hSf b v hv
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hU.inter hΩo) v ⟨hvU, hv⟩
    have heq : ∀ w ∈ Metric.ball v r, S b w = σl (S b v) w := fun w hw =>
      huniq (Metric.ball v r) (S b) (σl (S b v)) Metric.isOpen_ball (convex_ball v r).isPreconnected
        (fun w hw => (hball hw).2) ((hSc b).mono fun w hw => (hball hw).2)
        ((hcont U _ (hσl _ hx).1).mono fun w hw => (hball hw).1)
        (fun w hw => ⟨hSf b w (hball hw).2, (hσl _ hx).2.2 w (hball hw).1⟩) v (Metric.mem_ball_self hr)
        (hσl _ hx).2.1.symm w hw
    have hda : DifferentiableAt ℂ (fun w => σl (S b v) w t) v := ((hσl _ hx).1 t).differentiableAt (hU.mem_nhds hvU)
    have hev : (fun w => S b w t) =ᶠ[𝓝 v] (fun w => σl (S b v) w t) :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds v hr) fun w hw => by simp only [heq w hw]
    exact (hda.congr_of_eventuallyEq hev).differentiableWithinAt
  · exact fun b v hv i => hSf b v hv i
  · intro b b' v hv he
    apply Subtype.ext
    have := uΩ (S b) (S b') (hSc b) (hSc b') (hSf b) (hSf b') v hv he Complex.I hI
    rwa [hS0, hS0] at this
  · intro b v hv
    exact uΩ (fun w => S b (w + 1)) (S ⟨S b (Complex.I + 1), hshf b Complex.I hI⟩) (hshc b) (hSc _) (hshf b) (hSf _) Complex.I hI (by rw [hS0]) v hv
  · intro χ v hv hχ
    obtain ⟨S', hS'c, hS'0, hS'f⟩ := hex v hv χ hχ
    refine ⟨⟨S' Complex.I, hS'f Complex.I hI⟩, ?_⟩
    have := uΩ S' (S ⟨S' Complex.I, hS'f Complex.I hI⟩) hS'c (hSc _) hS'f (hSf _) Complex.I hI (by rw [hS0]) v hv
    rw [← this, hS'0]
theorem branchLifts_of_local_cover_lift (hloc : LocalBranchFibres) (hmono : FiniteCoverSections) (hl : HolomorphicCurveLift)
    (hf : ∀ (F : Type) [Field F] [NumberField F] [IsCMField F], FreeProperlyDiscontinuousAction F) : BranchLiftsWithMonodromy :=
  branchLifts_of_sections_lift (holomorphicBranchSections_of hloc hmono) hl hf
end BranchSections
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open Filter Topology Set NumberField
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
open UniformisedCompactification.AlgebraicBranchLifting (LocalBranchFibres LocHyp UpHalf sheets uniq)
namespace BranchSections
variable {X : Type} [TopologicalSpace X] [T2Space X] {Fib : ℂ → Set X}
abbrev UpperHalfPlaneTotalSpace (Fib : ℂ → Set X) : Type := {p : UpHalf × X // p.2 ∈ Fib p.1.1}
def totalSpaceProj (Fib : ℂ → Set X) : UpperHalfPlaneTotalSpace Fib → UpHalf := fun p => p.1.1
theorem continuous_totalSpaceProj : Continuous (totalSpaceProj Fib) := continuous_fst.comp continuous_subtype_val
theorem isClosedMap_totalSpaceProj (h : LocHyp Fib) : IsClosedMap (totalSpaceProj Fib) := by
  intro C hC
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro z hz
  obtain ⟨U, hU, σ, N, hσ, hcovU, -⟩ := sheets h z.2
  have key : ∀ x ∈ Fib z.1, ∀ᶠ w in 𝓝 z, ∀ hy : σ x w.1 ∈ Fib w.1, (⟨(w, σ x w.1), hy⟩ : UpperHalfPlaneTotalSpace Fib) ∉ C := by
    intro x hx
    have hxC : (⟨(z, x), hx⟩ : UpperHalfPlaneTotalSpace Fib) ∉ C := fun hC' => hz ⟨_, hC', rfl⟩
    have hnb : Cᶜ ∈ 𝓝 (⟨(z, x), hx⟩ : UpperHalfPlaneTotalSpace Fib) := hC.isOpen_compl.mem_nhds hxC
    rw [nhds_subtype_eq_comap, Filter.mem_comap] at hnb
    obtain ⟨t, ht, hts⟩ := hnb
    rw [nhds_prod_eq, Filter.mem_prod_iff] at ht
    obtain ⟨A, hA, B, hB, hAB⟩ := ht
    have hca : ContinuousAt (fun w : UpHalf => σ x w.1) z :=
      ((hσ x hx).1.continuousAt hU).comp continuous_subtype_val.continuousAt
    have hB' : B ∈ 𝓝 (σ x z.1) := by rw [(hσ x hx).2.1]; exact hB
    filter_upwards [hA, hca hB'] with w h1 h2 hy hwC
    have hmem : ((w, σ x w.1) : UpHalf × X) ∈ A ×ˢ B := ⟨h1, h2⟩
    exact @hts ⟨(w, σ x w.1), hy⟩ (hAB hmem) hwC
  have hall := ((h z.1 z.2).1.eventually_all).mpr key
  have hU' : ∀ᶠ w in 𝓝 z, w.1 ∈ U := continuous_subtype_val.continuousAt hU
  filter_upwards [hall, hU'] with w hw1 hw2
  rintro ⟨⟨⟨w', y⟩, hy⟩, hpC, hpw⟩
  change w' = w at hpw
  subst hpw
  obtain ⟨x, hx, rfl⟩ := hcovU w'.1 hw2 y hy
  exact hw1 x hx hy hpC
theorem finite_fibre_totalSpaceProj (h : LocHyp Fib) (z : UpHalf) : (totalSpaceProj Fib ⁻¹' {z}).Finite := by
  have : Finite (Fib z.1) := (h z.1 z.2).1.to_subtype
  refine (Set.finite_range (fun x : Fib z.1 => (⟨(z, x.1), x.2⟩ : UpperHalfPlaneTotalSpace Fib))).subset ?_
  rintro ⟨⟨w, y⟩, hy⟩ hp
  change w = z at hp
  subst hp
  exact ⟨⟨y, hy⟩, rfl⟩
theorem isLocalHomeomorphOn_totalSpaceProj (h : LocHyp Fib) : IsLocalHomeomorphOn (totalSpaceProj Fib) (totalSpaceProj Fib ⁻¹' univ) := by
  classical
  intro e _
  obtain ⟨⟨z₀, x₀⟩, hx₀⟩ := e
  obtain ⟨U, hU, σ, N, hσ, -, hsheet⟩ := sheets h z₀.2
  have hsrc : IsOpen {p : UpperHalfPlaneTotalSpace Fib | p.1.1.1 ∈ interior U ∧ p.1.2 ∈ N x₀} :=
    (isOpen_interior.preimage (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))).inter
      ((hσ x₀ hx₀).2.2.1.preimage (continuous_snd.comp continuous_subtype_val))
  have htgt : IsOpen (Subtype.val ⁻¹' interior U : Set UpHalf) := isOpen_interior.preimage continuous_subtype_val
  have hmem : ∀ z : UpHalf, z.1 ∈ interior U → σ x₀ z.1 ∈ Fib z.1 ∧ σ x₀ z.1 ∈ N x₀ := fun z hz =>
    (hσ x₀ hx₀).2.2.2.2 z.1 (interior_subset hz)
  let inv : UpHalf → UpperHalfPlaneTotalSpace Fib := fun z =>
    if hz : z.1 ∈ interior U then ⟨(z, σ x₀ z.1), (hmem z hz).1⟩ else ⟨(z₀, x₀), hx₀⟩
  have hinv : ∀ z : UpHalf, ∀ hz : z.1 ∈ interior U, inv z = ⟨(z, σ x₀ z.1), (hmem z hz).1⟩ := fun z hz => by
    simp only [inv, dif_pos hz]
  refine ⟨
    { toFun := totalSpaceProj Fib
      invFun := inv
      source := {p : UpperHalfPlaneTotalSpace Fib | p.1.1.1 ∈ interior U ∧ p.1.2 ∈ N x₀}
      target := Subtype.val ⁻¹' interior U
      map_source' := fun p hp => hp.1
      map_target' := fun z hz => by
        rw [hinv z hz]
        exact ⟨hz, (hmem z hz).2⟩
      left_inv' := fun p hp => by
        change inv p.1.1 = p
        rw [hinv p.1.1 hp.1]
        apply Subtype.ext
        show ((p.1.1, σ x₀ p.1.1.1) : UpHalf × X) = p.1
        refine Prod.ext rfl ?_
        exact (hsheet p.1.1.1 (interior_subset hp.1) x₀ hx₀ p.1.2 p.2 hp.2).symm
      right_inv' := fun z hz => by
        change totalSpaceProj Fib (inv z) = z
        rw [hinv z hz]
        rfl
      open_source := hsrc
      open_target := htgt
      continuousOn_toFun := continuous_totalSpaceProj.continuousOn
      continuousOn_invFun := by
        refine (Topology.IsInducing.subtypeVal : Topology.IsInducing (Subtype.val : UpperHalfPlaneTotalSpace Fib → UpHalf × X)).continuousOn_iff.mpr ?_
        have hc : ContinuousOn (fun z : UpHalf => ((z, σ x₀ z.1) : UpHalf × X)) (Subtype.val ⁻¹' interior U) :=
          continuousOn_id.prodMk ((hσ x₀ hx₀).1.comp continuous_subtype_val.continuousOn
            fun z hz => interior_subset hz)
        refine hc.congr fun z hz => ?_
        simp only [Function.comp_apply, hinv z hz] }, ⟨mem_interior_iff_mem_nhds.mpr hU, (hσ x₀ hx₀).2.2.2.1⟩, rfl⟩
theorem isCoveringMap_totalSpaceProj (h : LocHyp Fib) : IsCoveringMap (totalSpaceProj Fib) := by
  rw [isCoveringMap_iff_isCoveringMapOn_univ]
  exact (isClosedMap_totalSpaceProj h).isCoveringMapOn_of_isLocalHomeomorphOn (fun z _ => finite_fibre_totalSpaceProj h z) (isLocalHomeomorphOn_totalSpaceProj h)
theorem exists_sec (h : LocHyp Fib) (v₀ : ℂ) (hv₀ : 0 < v₀.im) (x₀ : X) (hx₀ : x₀ ∈ Fib v₀) :
    ∃ S : ℂ → X, ContinuousOn S {v | 0 < v.im} ∧ S v₀ = x₀ ∧ ∀ v : ℂ, 0 < v.im → S v ∈ Fib v := by
  have : ContractibleSpace UpHalf := (convex_halfSpace_im_gt 0).contractibleSpace ⟨Complex.I, by simp⟩
  have : LocallyPathConnectedSpace UpHalf :=
    (isOpen_lt continuous_const Complex.continuous_im).isOpenEmbedding_subtypeVal.locallyPathConnectedSpace
  obtain ⟨F, ⟨hF0, hFp⟩, -⟩ := (isCoveringMap_totalSpaceProj h).existsUnique_continuousMap_lifts (ContinuousMap.id UpHalf)
    ⟨v₀, hv₀⟩ (⟨(⟨v₀, hv₀⟩, x₀), hx₀⟩ : UpperHalfPlaneTotalSpace Fib) rfl
  have hFz : ∀ z : UpHalf, (F z).1.1 = z := fun z => congrFun hFp z
  refine ⟨fun v => if hv : 0 < v.im then (F ⟨v, hv⟩).1.2 else x₀, ?_, ?_, ?_⟩
  · refine continuousOn_iff_continuous_restrict.mpr ?_
    refine (continuous_snd.comp (continuous_subtype_val.comp F.continuous)).congr fun z => ?_
    show (F z).1.2 = (if hv : 0 < z.1.im then (F ⟨z.1, hv⟩).1.2 else x₀)
    rw [dif_pos (show 0 < z.1.im from z.2)]
  · simp only [dif_pos hv₀, hF0]
  · intro v hv
    simp only [dif_pos hv]
    have h2 := (F ⟨v, hv⟩).2
    rwa [hFz] at h2
theorem brMono : FiniteCoverSections := fun _ _ _ _ h => ⟨fun v₀ hv₀ x hx => exists_sec h v₀ hv₀ x hx, uniq h⟩
theorem branchLifts_of_local_lift (hloc : LocalBranchFibres) (hl : HolomorphicCurveLift)
    (hf : ∀ (F : Type) [Field F] [NumberField F] [IsCMField F], FreeProperlyDiscontinuousAction F) : BranchLiftsWithMonodromy :=
  branchLifts_of_local_cover_lift hloc brMono hl hf
end BranchSections
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory AlgebraicGeometry MvPolynomial Filter Topology NumberField Matrix
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In ev jpA PullbackCoverOpen)
noncomputable section
set_option linter.unusedSectionVars false
namespace UnitaryCusps
variable [IwahoriModel.Rank]
open UniformisedCompactification (pointCoordinates₂)
open UniformisedCompactification.PolynomialGrowthBound (log_param)
namespace PeterssonGrowth
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {X Y : SmallScheme₂} {f : Y ⟶ Sp ℂ} {ω : Coc X} {a : Y ⟶ X}
  (u : Unif F f ω a) {W : Y.Opens} (hW : IsAffineOpen W) [Algebra ℂ Γ(Y, W)]
  (hA : algebraMap ℂ Γ(Y, W) = UnitarySimilitudeShimura.AutomorphicAmpleness.rho f W) {n : ℕ} (P : MvPolynomial (Fin n) ℂ →ₐ[ℂ] Γ(Y, W))
  (δ : MvPolynomial (Fin n) ℂ) (k : Fin n) (c : Fin n → ℂ) (R : ℕ)

def LineCov (U : Set ℂ) : Prop := ∃ (B : Type) (_ : Finite B) (j : B → u.J) (Z : B → ℂ → InfiniteFrame F) (A : ℝ),
  (∀ β, DifferentiableOn ℂ (Z β) {v | 0 < v.im} ∧ ∀ v : ℂ, 0 < v.im → IsNeg (Z β v)) ∧
  ∀ σ : Γ(Y, W) →ₐ[ℂ] ℂ, (∀ l, l ≠ k → pointCoordinates₂ P σ l = c l) → pointCoordinates₂ P σ k ∈ U → eval (pointCoordinates₂ P σ) δ ≠ 0 →
    ∃ β, ∃ v : ℂ, 1 ≤ v.im ∧ |v.re| ≤ 1 ∧ v.im * ‖eval (pointCoordinates₂ P σ) δ‖ ≤ A * (1 + ‖pointCoordinates₂ P σ k‖) ^ R ∧
      u.π (j β) (Z β v) = (jpA hW hA σ).1

theorem coordinates_eq_update_of_on_line {σ : Γ(Y, W) →ₐ[ℂ] ℂ} (h : ∀ l, l ≠ k → pointCoordinates₂ P σ l = c l) :
    pointCoordinates₂ P σ = Function.update c k (pointCoordinates₂ P σ k) := by
  funext l
  by_cases hl : l = k
  · subst hl; simp
  · rw [Function.update_of_ne hl, h l hl]

theorem lineCov_of_eval_eq_zero {U : Set ℂ} (h : ∀ y ∈ U, eval (Function.update c k y) δ = 0) : LineCov u hW hA P δ k c R U := by
  refine ⟨Empty, inferInstance, Empty.elim, Empty.elim, 0, fun β => β.elim, fun σ hl hy hne => ?_⟩
  rw [coordinates_eq_update_of_on_line P k c hl] at hne
  exact absurd (h _ hy) hne

theorem lineCov_mono {U V : Set ℂ} (hVU : V ⊆ U) (h : LineCov u hW hA P δ k c R U) : LineCov u hW hA P δ k c R V := by
  obtain ⟨B, hB, j, Z, A, hZ, hc⟩ := h
  exact ⟨B, hB, j, Z, A, hZ, fun σ hl hy hne => hc σ hl (hVU hy) hne⟩

theorem lineCov_union {U V : Set ℂ} (hU : LineCov u hW hA P δ k c R U) (hV : LineCov u hW hA P δ k c R V) :
    LineCov u hW hA P δ k c R (U ∪ V) := by
  obtain ⟨B, hB, j, Z, A, hZ, hc⟩ := hU
  obtain ⟨B', hB', j', Z', A', hZ', hc'⟩ := hV
  refine ⟨B ⊕ B', inferInstance, Sum.elim j j', Sum.elim Z Z', max A A', fun β => ?_, fun σ hl hy hne => ?_⟩
  · cases β with
    | inl β => exact hZ β
    | inr β => exact hZ' β
  · have ht : 0 ≤ (1 + ‖pointCoordinates₂ P σ k‖) ^ R := by positivity
    rcases hy with hy | hy
    · obtain ⟨β, v, h1, h2, h3, h4⟩ := hc σ hl hy hne
      exact ⟨Sum.inl β, v, h1, h2, h3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ht), h4⟩
    · obtain ⟨β, v, h1, h2, h3, h4⟩ := hc' σ hl hy hne
      exact ⟨Sum.inr β, v, h1, h2, h3.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ht), h4⟩

theorem lineCov_biUnion (s : Finset ℂ) (U : ℂ → Set ℂ) (h : ∀ p ∈ s, LineCov u hW hA P δ k c R (U p)) :
    LineCov u hW hA P δ k c R (⋃ p ∈ s, U p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using lineCov_of_eval_eq_zero u hW hA P δ k c R (U := ∅) (by simp)
  | insert p s hp ih =>
    rw [Finset.set_biUnion_insert]
    exact lineCov_union u hW hA P δ k c R (h p (Finset.mem_insert_self _ _))
      (ih fun q hq => h q (Finset.mem_insert_of_mem hq))

theorem lineCov_of_isCompact {K : Set ℂ} (hK : IsCompact K) (h : ∀ p ∈ K, ∃ U ∈ 𝓝 p, LineCov u hW hA P δ k c R U) :
    LineCov u hW hA P δ k c R K := by
  classical
  choose! U hU hP using h
  obtain ⟨t, htK, ht⟩ := hK.elim_nhds_subcover U hU
  exact lineCov_mono u hW hA P δ k c R ht (lineCov_biUnion u hW hA P δ k c R t U fun p hp => hP p (htK p hp))

theorem disc_piece (s₀ : ℂ) (ε : ℝ) (hε : 0 < ε)
    (hloc : ∃ (B : Type) (_ : Finite B) (j : B → u.J) (Z : B → ℂ → InfiniteFrame F),
      (∀ β, DifferentiableOn ℂ (Z β) {v | 0 < v.im} ∧ ∀ v : ℂ, 0 < v.im → IsNeg (Z β v)) ∧
      ∀ σ : Γ(Y, W) →ₐ[ℂ] ℂ, (∀ l, l ≠ k → pointCoordinates₂ P σ l = c l) → ∀ v : ℂ, 0 < v.im →
        pointCoordinates₂ P σ k = s₀ + ε * Complex.exp (2 * Real.pi * Complex.I * v) → ∃ β, u.π (j β) (Z β v) = (jpA hW hA σ).1)
    (U : Set ℂ) (A : ℝ)
    (hU : ∀ y ∈ U, eval (Function.update c k y) δ ≠ 0 → y ≠ s₀ ∧ ‖y - s₀‖ ≤ Real.exp (-(2 * Real.pi)) * ε ∧
      ε / ‖y - s₀‖ * ‖eval (Function.update c k y) δ‖ ≤ A * (1 + ‖y‖) ^ R) :
    LineCov u hW hA P δ k c R U := by
  obtain ⟨B, hB, j, Z, hZ, hc⟩ := hloc
  refine ⟨B, hB, j, Z, A, hZ, fun σ hl hy hne => ?_⟩
  have hx := coordinates_eq_update_of_on_line P k c hl
  set y := pointCoordinates₂ P σ k with hy'
  have hg : eval (pointCoordinates₂ P σ) δ = eval (Function.update c k y) δ := by rw [hx]
  rw [hg] at hne ⊢
  obtain ⟨hys, hyn, hyb⟩ := hU y hy hne
  have hd : y - s₀ ≠ 0 := sub_ne_zero.2 hys
  have hε' : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  set w : ℂ := (y - s₀) / ε with hwd
  have hw0 : w ≠ 0 := div_ne_zero hd hε'
  have hwn : ‖w‖ = ‖y - s₀‖ / ε := by
    rw [hwd, norm_div, Complex.norm_real, Real.norm_of_nonneg hε.le]
  have hw1 : ‖w‖ ≤ Real.exp (-(2 * Real.pi)) := by rw [hwn, div_le_iff₀ hε]; linarith
  obtain ⟨v, hv, h1, h2, h3⟩ := log_param w hw0 hw1
  have hyv : y = s₀ + ε * Complex.exp (2 * Real.pi * Complex.I * v) := by
    rw [hv, hwd]; field_simp; ring
  obtain ⟨β, hβ⟩ := hc σ hl v (by linarith) hyv
  refine ⟨β, v, h1, h2, ?_, hβ⟩
  calc v.im * ‖eval (Function.update c k y) δ‖ ≤ 1 / ‖w‖ * ‖eval (Function.update c k y) δ‖ :=
        mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
    _ = ε / ‖y - s₀‖ * ‖eval (Function.update c k y) δ‖ := by rw [hwn, one_div_div]
    _ ≤ _ := hyb

theorem inf_piece (ε : ℝ) (hε : 0 < ε)
    (hloc : ∃ (B : Type) (_ : Finite B) (j : B → u.J) (Z : B → ℂ → InfiniteFrame F),
      (∀ β, DifferentiableOn ℂ (Z β) {v | 0 < v.im} ∧ ∀ v : ℂ, 0 < v.im → IsNeg (Z β v)) ∧
      ∀ σ : Γ(Y, W) →ₐ[ℂ] ℂ, (∀ l, l ≠ k → pointCoordinates₂ P σ l = c l) → ∀ v : ℂ, 0 < v.im →
        pointCoordinates₂ P σ k * (ε * Complex.exp (2 * Real.pi * Complex.I * v)) = 1 → ∃ β, u.π (j β) (Z β v) = (jpA hW hA σ).1)
    (U : Set ℂ) (A : ℝ)
    (hU : ∀ y ∈ U, eval (Function.update c k y) δ ≠ 0 → y ≠ 0 ∧ 1 ≤ Real.exp (-(2 * Real.pi)) * ε * ‖y‖ ∧
      ε * ‖y‖ * ‖eval (Function.update c k y) δ‖ ≤ A * (1 + ‖y‖) ^ R) :
    LineCov u hW hA P δ k c R U := by
  obtain ⟨B, hB, j, Z, hZ, hc⟩ := hloc
  refine ⟨B, hB, j, Z, A, hZ, fun σ hl hy hne => ?_⟩
  have hx := coordinates_eq_update_of_on_line P k c hl
  set y := pointCoordinates₂ P σ k with hy'
  have hg : eval (pointCoordinates₂ P σ) δ = eval (Function.update c k y) δ := by rw [hx]
  rw [hg] at hne ⊢
  obtain ⟨hy0, hyn, hyb⟩ := hU y hy hne
  have hε' : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  have hpos : 0 < ε * ‖y‖ := mul_pos hε (norm_pos_iff.2 hy0)
  set w : ℂ := ((ε : ℂ) * y)⁻¹ with hwd
  have hw0 : w ≠ 0 := inv_ne_zero (mul_ne_zero hε' hy0)
  have hwn : ‖w‖ = 1 / (ε * ‖y‖) := by
    rw [hwd, norm_inv, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le, one_div]
  have hw1 : ‖w‖ ≤ Real.exp (-(2 * Real.pi)) := by
    rw [hwn, div_le_iff₀ hpos]; linarith
  obtain ⟨v, hv, h1, h2, h3⟩ := log_param w hw0 hw1
  have hyv : y * (ε * Complex.exp (2 * Real.pi * Complex.I * v)) = 1 := by
    rw [hv, hwd]; field_simp
  obtain ⟨β, hβ⟩ := hc σ hl v (by linarith) hyv
  refine ⟨β, v, h1, h2, ?_, hβ⟩
  calc v.im * ‖eval (Function.update c k y) δ‖ ≤ 1 / ‖w‖ * ‖eval (Function.update c k y) δ‖ :=
        mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
    _ = ε * ‖y‖ * ‖eval (Function.update c k y) δ‖ := by rw [hwn, one_div_one_div]
    _ ≤ _ := hyb

end PeterssonGrowth
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory AlgebraicGeometry MvPolynomial Filter Topology NumberField Matrix
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In ev jpA PullbackCoverOpen)
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
open UniformisedCompactification (pointCoordinates₂)
namespace PeterssonGrowth

def GrowLoc : Prop := BranchLiftsWithMonodromy → ForallUniformisations fun F _ _ _ _ Y f _ _ u => ∀ (W : Y.Opens) (hW : IsAffineOpen W)
    [Algebra ℂ Γ(Y, W)] (hA : algebraMap ℂ Γ(Y, W) = UnitarySimilitudeShimura.AutomorphicAmpleness.rho f W), IsDomain Γ(Y, W) →
    ∀ (n : ℕ) (P : MvPolynomial (Fin n) ℂ →ₐ[ℂ] Γ(Y, W)), Function.Injective P → P.toRingHom.Finite →
    ∃ δ : MvPolynomial (Fin n) ℂ, δ ≠ 0 ∧ ∀ (k : Fin n) (c : Fin n → ℂ),
      (∀ (s₀ : ℂ) (ε : ℝ), 0 < ε → (∀ s : ℂ, s ≠ 0 → ‖s‖ < ε → eval (Function.update c k (s₀ + s)) δ ≠ 0) →
        ∃ (B : Type) (_ : Finite B) (j : B → u.J) (Z : B → ℂ → InfiniteFrame F),
          (∀ β, DifferentiableOn ℂ (Z β) {v | 0 < v.im} ∧ ∀ v : ℂ, 0 < v.im → IsNeg (Z β v)) ∧
          ∀ σ : Γ(Y, W) →ₐ[ℂ] ℂ, (∀ l, l ≠ k → pointCoordinates₂ P σ l = c l) → ∀ v : ℂ, 0 < v.im →
            pointCoordinates₂ P σ k = s₀ + ε * Complex.exp (2 * Real.pi * Complex.I * v) → ∃ β, u.π (j β) (Z β v) = (jpA hW hA σ).1) ∧
      (∀ ε : ℝ, 0 < ε → (∀ z : ℂ, 1 / ε < ‖z‖ → eval (Function.update c k z) δ ≠ 0) →
        ∃ (B : Type) (_ : Finite B) (j : B → u.J) (Z : B → ℂ → InfiniteFrame F),
          (∀ β, DifferentiableOn ℂ (Z β) {v | 0 < v.im} ∧ ∀ v : ℂ, 0 < v.im → IsNeg (Z β v)) ∧
          ∀ σ : Γ(Y, W) →ₐ[ℂ] ℂ, (∀ l, l ≠ k → pointCoordinates₂ P σ l = c l) → ∀ v : ℂ, 0 < v.im →
            pointCoordinates₂ P σ k * (ε * Complex.exp (2 * Real.pi * Complex.I * v)) = 1 → ∃ β, u.π (j β) (Z β v) = (jpA hW hA σ).1)

end PeterssonGrowth
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory AlgebraicGeometry MvPolynomial Filter Topology NumberField Matrix
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In ev jpA PullbackCoverOpen)
noncomputable section
set_option linter.unusedSectionVars false
namespace UnitaryCusps
variable [IwahoriModel.Rank]
open UniformisedCompactification (pointCoordinates₂)
open UniformisedCompactification.PolynomialGrowthBound (line_eval line_le)
namespace PeterssonGrowth
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {X Y : SmallScheme₂} {f : Y ⟶ Sp ℂ} {ω : Coc X} {a : Y ⟶ X}
  (u : Unif F f ω a) {W : Y.Opens} (hW : IsAffineOpen W) [Algebra ℂ Γ(Y, W)]
  (hA : algebraMap ℂ Γ(Y, W) = UnitarySimilitudeShimura.AutomorphicAmpleness.rho f W) {n : ℕ} (P : MvPolynomial (Fin n) ℂ →ₐ[ℂ] Γ(Y, W))
  (δ : MvPolynomial (Fin n) ℂ) (k : Fin n) (c : Fin n → ℂ)

theorem norm_real_nn {r : ℝ} (hr : 0 ≤ r) : ‖(r : ℂ)‖ = r := by
  rw [Complex.norm_real, Real.norm_of_nonneg hr]

theorem coordinate_line_property
    (hfin : ∀ (s₀ : ℂ) (ε : ℝ), 0 < ε → (∀ s : ℂ, s ≠ 0 → ‖s‖ < ε → eval (Function.update c k (s₀ + s)) δ ≠ 0) →
      ∃ (B : Type) (_ : Finite B) (j : B → u.J) (Z : B → ℂ → InfiniteFrame F),
        (∀ β, DifferentiableOn ℂ (Z β) {v | 0 < v.im} ∧ ∀ v : ℂ, 0 < v.im → IsNeg (Z β v)) ∧
        ∀ σ : Γ(Y, W) →ₐ[ℂ] ℂ, (∀ l, l ≠ k → pointCoordinates₂ P σ l = c l) → ∀ v : ℂ, 0 < v.im →
          pointCoordinates₂ P σ k = s₀ + ε * Complex.exp (2 * Real.pi * Complex.I * v) → ∃ β, u.π (j β) (Z β v) = (jpA hW hA σ).1)
    (hinf : ∀ ε : ℝ, 0 < ε → (∀ z : ℂ, 1 / ε < ‖z‖ → eval (Function.update c k z) δ ≠ 0) →
      ∃ (B : Type) (_ : Finite B) (j : B → u.J) (Z : B → ℂ → InfiniteFrame F),
        (∀ β, DifferentiableOn ℂ (Z β) {v | 0 < v.im} ∧ ∀ v : ℂ, 0 < v.im → IsNeg (Z β v)) ∧
        ∀ σ : Γ(Y, W) →ₐ[ℂ] ℂ, (∀ l, l ≠ k → pointCoordinates₂ P σ l = c l) → ∀ v : ℂ, 0 < v.im →
          pointCoordinates₂ P σ k * (ε * Complex.exp (2 * Real.pi * Complex.I * v)) = 1 → ∃ β, u.π (j β) (Z β v) = (jpA hW hA σ).1) :
    LineCov u hW hA P δ k c (δ.totalDegree + 1) Set.univ := by
  classical
  set R := δ.totalDegree + 1 with hR
  set q := aeval (fun l => if l = k then Polynomial.X else Polynomial.C (c l)) δ with hqd
  have hq : ∀ z, eval (Function.update c k z) δ = q.eval z := line_eval δ c k
  by_cases hq0 : q = 0
  · exact lineCov_of_eval_eq_zero u hW hA P δ k c R fun y _ => by rw [hq, hq0, Polynomial.eval_zero]
  set L := (∑ d ∈ δ.support, ‖coeff d δ‖) * (1 + ‖c‖) ^ δ.totalDegree with hLd
  have hL0 : 0 ≤ L := by positivity
  have hLb : ∀ z : ℂ, ‖eval (Function.update c k z) δ‖ ≤ L * (1 + ‖z‖) ^ R := fun z =>
    (line_le δ c k z).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by linarith [norm_nonneg z]) (by omega)) hL0)
  set κ := Real.exp (-(2 * Real.pi)) with hκd
  have hκ0 : 0 < κ := Real.exp_pos _
  have hκ1 : κ ≤ 1 := Real.exp_le_one_iff.2 (by linarith [Real.pi_pos])
  set S := q.roots.toFinset with hSd
  set R1 := ∑ r ∈ S, ‖r‖ + 1 with hR1d
  have hS0 : 0 ≤ ∑ r ∈ S, ‖r‖ := Finset.sum_nonneg fun r _ => norm_nonneg r
  have hR1 : 0 < R1 := by linarith
  have hroot : ∀ z, q.eval z = 0 → ‖z‖ ≤ R1 - 1 := fun z hz => by
    have hz' : z ∈ S := Multiset.mem_toFinset.2 ((Polynomial.mem_roots hq0).2 hz)
    have := Finset.single_le_sum (f := fun r => ‖r‖) (fun r _ => norm_nonneg r) hz'
    linarith
  have hinfP : LineCov u hW hA P δ k c R {y | R1 / κ < ‖y‖} := by
    refine inf_piece u hW hA P δ k c R (1 / R1) (by positivity) (hinf (1 / R1) (by positivity) ?_) _
      (1 / R1 * L) ?_
    · intro z hz h0
      rw [one_div_one_div] at hz
      rw [hq] at h0
      have := hroot z h0
      linarith
    · intro y hy hne
      have hy' : R1 / κ < ‖y‖ := hy
      have hRk : 0 < R1 / κ := by positivity
      have hy0 : y ≠ 0 := by
        rintro rfl
        rw [norm_zero] at hy'
        linarith
      refine ⟨hy0, ?_, ?_⟩
      · rw [div_lt_iff₀ hκ0] at hy'
        have e : κ * (1 / R1) * ‖y‖ = κ * ‖y‖ / R1 := by ring
        rw [e, le_div_iff₀ hR1]
        linarith
      · have h1 : ‖y‖ ≤ 1 + ‖y‖ := by linarith
        calc 1 / R1 * ‖y‖ * ‖eval (Function.update c k y) δ‖
            ≤ 1 / R1 * (1 + ‖y‖) * (L * (1 + ‖y‖) ^ δ.totalDegree) := by
              gcongr
              exact line_le δ c k y
          _ = 1 / R1 * L * (1 + ‖y‖) ^ R := by rw [hR, pow_succ]; ring
  have hK : LineCov u hW hA P δ k c R (Metric.closedBall 0 (R1 / κ)) := by
    refine lineCov_of_isCompact u hW hA P δ k c R (isCompact_closedBall 0 _) fun p _ => ?_
    by_cases hp : q.eval p = 0
    ·
      have hT : IsClosed ((S.erase p : Finset ℂ) : Set ℂ) := (S.erase p).finite_toSet.isClosed
      obtain ⟨ε0, hε0, hsub⟩ := Metric.isOpen_iff.1 hT.isOpen_compl p (by simp)
      have hball : ∀ z, ‖z - p‖ < ε0 → z ≠ p → q.eval z ≠ 0 := by
        intro z hz hzp h0
        have hm : z ∈ ((S.erase p : Finset ℂ) : Set ℂ) := by
          rw [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, hSd, Multiset.mem_toFinset,
            Polynomial.mem_roots hq0]
          exact ⟨h0, hzp⟩
        exact hsub (by rwa [Metric.mem_ball, dist_eq_norm]) hm
      set ε := min ε0 1 with hεd
      have hε : 0 < ε := lt_min hε0 one_pos
      have hε1 : ε ≤ 1 := min_le_right _ _
      have hκε : κ * ε ≤ 1 := mul_le_one₀ hκ1 hε.le hε1
      have hdiv := Polynomial.mul_divByMonic_eq_iff_isRoot.2 hp
      obtain ⟨Bq, hBq⟩ := (isCompact_closedBall p 1).exists_bound_of_continuousOn
        (q /ₘ (Polynomial.X - Polynomial.C p)).continuous.continuousOn
      refine ⟨Metric.ball p (κ * ε), Metric.ball_mem_nhds _ (by positivity),
        disc_piece u hW hA P δ k c R p ε hε (hfin p ε hε ?_) _ (ε * max Bq 0) ?_⟩
      · intro s hs0 hs
        rw [hq]
        refine hball (p + s) ?_ (by simpa using hs0)
        rw [add_sub_cancel_left]
        exact lt_of_lt_of_le hs (min_le_left _ _)
      · intro y hy hne
        have hyp : y ≠ p := by
          rintro rfl
          exact hne (by rw [hq]; exact hp)
        have hd : ‖y - p‖ < κ * ε := by rwa [Metric.mem_ball, dist_eq_norm] at hy
        refine ⟨hyp, hd.le, ?_⟩
        have hfac : eval (Function.update c k y) δ = (y - p) * (q /ₘ (Polynomial.X - Polynomial.C p)).eval y := by
          rw [hq]
          conv_lhs => rw [← hdiv]
          simp [Polynomial.eval_mul]
        have hn : 0 < ‖y - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hyp)
        have hyb : ‖(q /ₘ (Polynomial.X - Polynomial.C p)).eval y‖ ≤ Bq :=
          hBq y (by rw [Metric.mem_closedBall, dist_eq_norm]; linarith)
        rw [hfac, norm_mul, ← mul_assoc, div_mul_cancel₀ _ hn.ne']
        calc ε * ‖(q /ₘ (Polynomial.X - Polynomial.C p)).eval y‖ ≤ ε * max Bq 0 :=
              mul_le_mul_of_nonneg_left (hyb.trans (le_max_left _ _)) hε.le
          _ ≤ ε * max Bq 0 * (1 + ‖y‖) ^ R :=
              le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith [norm_nonneg y]))
    ·
      have hO : IsOpen {z : ℂ | q.eval z ≠ 0} := isOpen_ne_fun q.continuous continuous_const
      obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 hO p hp
      set ε := ρ / 2 with hεd
      have hε : 0 < ε := by positivity
      set r : ℝ := κ * ε / 2 with hrd
      have hr : 0 < r := by positivity
      set s₀ : ℂ := p - (r : ℂ) with hs₀
      have hnr : ‖(r : ℂ)‖ = r := norm_real_nn hr.le
      refine ⟨Metric.ball p (κ * ε / 4), Metric.ball_mem_nhds _ (by positivity),
        disc_piece u hW hA P δ k c R s₀ ε hε (hfin s₀ ε hε ?_) _ (4 / κ * L) ?_⟩
      · intro s _ hs
        rw [hq]
        apply hsub
        rw [Metric.mem_ball, dist_eq_norm]
        have e : s₀ + s - p = s - (r : ℂ) := by rw [hs₀]; ring
        rw [e]
        have := norm_sub_le s (r : ℂ)
        have hrε : r ≤ ε / 2 := by rw [hrd]; nlinarith
        linarith
      · intro y hy _
        have hd : ‖y - p‖ < κ * ε / 4 := by rwa [Metric.mem_ball, dist_eq_norm] at hy
        have e : y - s₀ = (y - p) + (r : ℂ) := by rw [hs₀]; ring
        have hlo : κ * ε / 4 ≤ ‖y - s₀‖ := by
          have := norm_sub_le (y - s₀) (y - p)
          have e2 : y - s₀ - (y - p) = (r : ℂ) := by rw [e]; ring
          rw [e2, hnr] at this
          rw [hrd] at this
          linarith
        have hhi : ‖y - s₀‖ ≤ κ * ε := by
          rw [e]
          have := norm_add_le (y - p) (r : ℂ)
          rw [hnr, hrd] at this
          linarith
        have hpos : 0 < ‖y - s₀‖ := lt_of_lt_of_le (by positivity) hlo
        refine ⟨fun h => by rw [h, sub_self, norm_zero] at hpos; exact lt_irrefl _ hpos, hhi, ?_⟩
        have hq1 : ε / ‖y - s₀‖ ≤ 4 / κ := by
          rw [div_le_iff₀ hpos]
          have : 4 / κ * (κ * ε / 4) = ε := by field_simp
          nlinarith
        calc ε / ‖y - s₀‖ * ‖eval (Function.update c k y) δ‖ ≤ 4 / κ * (L * (1 + ‖y‖) ^ R) :=
              mul_le_mul hq1 (hLb y) (norm_nonneg _) (by positivity)
          _ = 4 / κ * L * (1 + ‖y‖) ^ R := by ring
  refine lineCov_mono u hW hA P δ k c R (fun y _ => ?_) (lineCov_union u hW hA P δ k c R hK hinfP)
  by_cases hy : ‖y‖ ≤ R1 / κ
  · left
    rwa [Metric.mem_closedBall, dist_zero_right]
  · right
    exact lt_of_not_ge hy

theorem growCov_of (hL : GrowLoc) : GrowCov := by
  intro hbr F _ _ _ X Y _ f _ ω a _ u W hW _ hA hdom n P hinj hfin
  obtain ⟨δ, hδ, hloc⟩ := hL hbr F X Y f ω a u W hW hA hdom n P hinj hfin
  refine ⟨δ, δ.totalDegree + 1, hδ, fun k c => ?_⟩
  obtain ⟨B, hB, j, Z, A, hZ, hc⟩ := coordinate_line_property u hW hA P δ k c (hloc k c).1 (hloc k c).2
  exact ⟨B, hB, j, Z, A, hZ, fun σ hl hne => hc σ hl (Set.mem_univ _) hne⟩

end PeterssonGrowth
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory AlgebraicGeometry MvPolynomial
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In jpA)
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
open UniformisedCompactification (pointCoordinates₂)
namespace LineChartLocalisation

theorem ext_loc {B : Type} [CommRing B] [Algebra ℂ B] (b : B) (σ : B →ₐ[ℂ] ℂ) (h : σ b ≠ 0) :
    ∃ χ : Localization.Away b →ₐ[ℂ] ℂ, χ.comp (IsScalarTower.toAlgHom ℂ B _) = σ := by
  let χ0 : Localization.Away b →+* ℂ := IsLocalization.Away.lift b (g := σ.toRingHom) (isUnit_iff_ne_zero.2 h)
  have h0 : ∀ x, χ0 (algebraMap B _ x) = σ x := fun x => IsLocalization.Away.lift_eq b _ x
  refine ⟨{ χ0 with commutes' := fun c => ?_ }, AlgHom.ext fun x => h0 x⟩
  change χ0 (algebraMap ℂ (Localization.Away b) c) = algebraMap ℂ ℂ c
  rw [IsScalarTower.algebraMap_apply ℂ B (Localization.Away b), h0, σ.commutes]

theorem comp_inj {B : Type} [CommRing B] [Algebra ℂ B] (b : B) :
    Function.Injective fun χ : Localization.Away b →ₐ[ℂ] ℂ => χ.comp (IsScalarTower.toAlgHom ℂ B _) := by
  intro χ₁ χ₂ h
  have h' : χ₁.toRingHom.comp (algebraMap B _) = χ₂.toRingHom.comp (algebraMap B _) :=
    RingHom.ext fun x => AlgHom.congr_fun h x
  exact AlgHom.coe_ringHom_injective (IsLocalization.ringHom_ext (Submonoid.powers b) h')

theorem fib_loc {B : Type} [CommRing B] [Algebra ℂ B] (b : B) (D : ℕ) (S : Set (B →ₐ[ℂ] ℂ)) (hS : S.Finite)
    (hD : S.ncard ≤ D) (F : Set (Localization.Away b →ₐ[ℂ] ℂ))
    (h : ∀ χ ∈ F, χ.comp (IsScalarTower.toAlgHom ℂ B _) ∈ S) : F.ncard ≤ D :=
  (Set.ncard_le_ncard_of_injOn _ h (fun _ _ _ _ e => comp_inj b e) hS).trans hD

theorem char_eval {n : ℕ} {B : Type} [CommRing B] [Algebra ℂ B] (P : MvPolynomial (Fin n) ℂ →ₐ[ℂ] B)
    (σ : B →ₐ[ℂ] ℂ) (p : MvPolynomial (Fin n) ℂ) : σ (P p) = eval (pointCoordinates₂ P σ) p := by
  have : σ.comp P = aeval (pointCoordinates₂ P σ) := MvPolynomial.algHom_ext fun i => by simp [pointCoordinates₂]
  rw [← coe_aeval_eq_eval, ← this]; rfl

theorem pt_swap {e : ℕ} (k : Fin (e + 1)) (a : Fin (e + 1) → ℂ) (s : ℂ) (l : Fin (e + 1)) :
    ((fun i => a (Equiv.swap 0 k i)) + Pi.single 0 s : Fin (e + 1) → ℂ) (Equiv.swap 0 k l) = Function.update a k (a k + s) l := by
  by_cases hl : l = k
  · subst hl; simp [Equiv.swap_apply_right]
  · have h0 : Equiv.swap 0 k l ≠ 0 := fun h => hl (by
      rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at h; exact h)
    simp [h0, Function.update_of_ne hl, Equiv.swap_apply_self]

variable {Y : SmallScheme₂} {f : Y ⟶ Sp ℂ}

theorem pt_map {W : Y.Opens} (hW : IsAffineOpen W) [Algebra ℂ Γ(Y, W)] (hA : algebraMap ℂ Γ(Y, W) = UnitarySimilitudeShimura.AutomorphicAmpleness.rho f W)
    (T : Type) [CommRing T] [Algebra ℂ T] (lam : Γ(Y, W) →ₐ[ℂ] T) :
    ∃ y : Sp T ⟶ Y, y ≫ f = specMapOfRingHom₂ (algebraMap ℂ T) ∧
      ∀ χ : T →ₐ[ℂ] ℂ, specMapOfRingHom₂ χ.toRingHom ≫ y = (jpA hW hA (χ.comp lam)).1 := by
  refine ⟨Spec.map (CommRingCat.ofHom lam.toRingHom) ≫ hW.fromSpec, ?_, fun χ => ?_⟩
  · rw [Category.assoc, UnitarySimilitudeShimura.AutomorphicAmpleness.fromSpec_f, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    refine RingHom.ext fun c => ?_
    change lam (UnitarySimilitudeShimura.AutomorphicAmpleness.rho f W c) = _
    rw [← hA, lam.commutes]
  · show _ = Spec.map (CommRingCat.ofHom (χ.toRingHom.comp lam.toRingHom)) ≫ hW.fromSpec
    rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]

end LineChartLocalisation
end UnitaryCusps
end
end
