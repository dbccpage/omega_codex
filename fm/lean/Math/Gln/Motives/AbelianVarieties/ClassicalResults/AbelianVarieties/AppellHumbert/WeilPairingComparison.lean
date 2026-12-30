import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.Defs
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.GroupLaws
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.Uniformisation

noncomputable section
namespace AbelianMotives.ClassicalResults₂.AppellHumbert₂
open ShtukaTheory.Abelian Matrix Complex CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
  NeronModelInfra GoodReductionJacobian AlgebraicGeometry.RiemannForm MonObj
open MainClauses.AbelianCuspForms (Analytic law homAsPoint toPt_injective toPt_mul toPt_one toPt_pow)
open scoped Real

attribute [local instance] MvPolynomial.gradedAlgebra

def abelianVarietyOf (B : VersalFamily.AV ℂ) {g : ℕ} (h : SmoothOfRelativeDimension g B.X.hom) : AV g where
  A := B.X.left
  f := B.X.hom
  L := law B.X
  comm := (MainClauses.AbelianCuspForms.to_bundle.1 ℂ B).2.1
  bundle := (MainClauses.AbelianCuspForms.to_bundle.1 ℂ B).1
  dim := (MainClauses.AbelianCuspForms.to_bundle.1 ℂ B).2.2.2 g h

namespace Bridge
variable {g : ℕ}

theorem analytic_of_hol {A : Scheme.{0}} {e : E g → CPt A} (h : Hol e) :
    Analytic fun v : Fin g → ℂ => e (WithLp.toLp 2 v) := fun U s =>
  ⟨(h U s).1.preimage (EuclideanSpace.equiv (Fin g) ℂ).symm.continuous, fun v => val (e (WithLp.toLp 2 v)) U s,
    (h U s).2.comp (EuclideanSpace.equiv (Fin g) ℂ).symm.differentiableOn fun _ hv => hv, fun _ hv => dite_eq_left hv⟩

theorem hol_of_analytic {A : Scheme.{0}} {e : E g → CPt A} (h : Analytic fun v : Fin g → ℂ => e (WithLp.toLp 2 v)) :
    Hol e := fun U s => by
  obtain ⟨ho, F, hF, hv⟩ := h U s
  refine ⟨ho.preimage (EuclideanSpace.equiv (Fin g) ℂ).continuous, ?_⟩
  refine (hF.comp (EuclideanSpace.equiv (Fin g) ℂ).differentiableOn fun _ hw => hw).congr fun w hw => ?_
  exact (dite_eq_left hw).trans (hv (WithLp.ofLp w) hw).symm

def ofPt (B : VersalFamily.AV ℂ) (x : Pt B.X.hom) : B.Pt := Over.homMk x.1 x.2

theorem toPt_ofPt (B : VersalFamily.AV ℂ) (x : Pt B.X.hom) : homAsPoint (ofPt B x) = x := rfl

variable {B : VersalFamily.AV ℂ}

def hom {h : SmoothOfRelativeDimension g B.X.hom} (u : Unif (abelianVarietyOf B h)) : Multiplicative (E g) →* B.Pt :=
  MonoidHom.mk' (fun v => ofPt B (u.pt v.toAdd)) fun v w => toPt_injective (u.add v.toAdd w.toAdd)

def toPeriodUniformisation {h : SmoothOfRelativeDimension g B.X.hom} (u : Unif (abelianVarietyOf B h)) : VersalFamily.Unif B g where
  period := u.Ω
  e := hom u
  surjective y := by
    obtain ⟨v, hv⟩ := u.surj (homAsPoint y)
    exact ⟨.ofAdd v, toPt_injective hv⟩
  ker a := by
    rw [← map_one (hom u), ← toPt_injective.eq_iff]
    refine (u.eq_iff (u.Ω a) 0).trans ⟨?_, fun H => ?_⟩
    · rintro ⟨c, hc⟩ i
      rw [zero_add] at hc
      exact ⟨c i, congrFun (u.Ω.injective hc) i⟩
    · choose c hc using H
      exact ⟨c, by rw [zero_add]; exact congrArg u.Ω (funext hc)⟩
  analytic := by
    have H := analytic_of_hol u.hol
    exact H

theorem eq_zero_of_line (u : VersalFamily.Unif B g) (v : E g) (h : ∀ t : ℝ, u.e (.ofAdd (t • v)) = 1) : v = 0 := by
  obtain ⟨a, rfl⟩ := u.period.surjective v
  rw [map_eq_zero_iff _ u.period.injective]
  funext i
  by_contra hi
  have hi' : a i ≠ 0 := hi
  have h1 := h (1 / (2 * a i))
  rw [← _root_.map_smul, u.ker] at h1
  obtain ⟨k, hk⟩ := h1 i
  have h2 : (2 * k : ℝ) = 1 := by
    rw [← hk, Pi.smul_apply, smul_eq_mul]
    field_simp
  have h3 : 2 * k = 1 := by exact_mod_cast h2
  omega

theorem exists_equiv (h : SmoothOfRelativeDimension g B.X.hom) (u u' : VersalFamily.Unif B g) :
    ∃ S : E g ≃L[ℂ] E g, ∀ v, u'.e (.ofAdd (S v)) = u.e (.ofAdd v) := by
  obtain ⟨-, e, -, -, -, he⟩ := MainClauses.AbelianCuspForms.uniformisation B g h
  have key : ∀ w : VersalFamily.Unif B g, ∃ T : E g ≃L[ℂ] (Fin g → ℂ), ∀ v, e (.ofAdd (T v)) = w.e (.ofAdd v) := fun w => by
    let e' : Multiplicative (Fin g → ℂ) →* B.Pt :=
      MonoidHom.mk' (fun v => w.e (.ofAdd (WithLp.toLp 2 v.toAdd))) fun _ _ => (map_mul w.e _ _)
    obtain ⟨T, hT⟩ := he e' (𝟙 _) (fun y => by
      obtain ⟨v, hv⟩ := w.surjective y
      exact ⟨.ofAdd (WithLp.ofLp v.toAdd), hv⟩) w.analytic inferInstance
    have hT' : ∀ v : E g, e (.ofAdd (T (WithLp.ofLp v))) = w.e (.ofAdd v) := fun v => (hT _).trans (Category.comp_id _)
    have hi : Function.Injective T := (injective_iff_map_eq_zero T).2 fun v hv => by
      have : WithLp.toLp 2 v = 0 := eq_zero_of_line w _ fun t => by
        rw [← hT', WithLp.ofLp_smul, T.map_smul_of_tower, WithLp.ofLp_toLp, hv, smul_zero, ofAdd_zero, map_one]
      exact congrArg WithLp.ofLp this
    exact ⟨(EuclideanSpace.equiv (Fin g) ℂ).trans (LinearEquiv.ofInjectiveEndo T hi).toContinuousLinearEquiv, hT'⟩
  obtain ⟨T, hT⟩ := key u
  obtain ⟨T', hT'⟩ := key u'
  refine ⟨T.trans T'.symm, fun v => ?_⟩
  rw [← hT', ← hT, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.apply_symm_apply]

variable {𝓛 : B.X.left.Modules} {d : ℕ}

theorem exists_section (t : VersalFamily.OfType B 𝓛 g d) (hd : 0 < d) : ∃ s : Γ(𝓛, ⊤), s ≠ 0 := by
  have h : 0 < MainClauses.AbelianCuspForms.h0 B 𝓛 := t.h0 ▸ pow_pos hd g
  let : Algebra ℂ Γ(B.X.left, ⊤) := ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ B.X.hom.appLE ⊤ ⊤ le_top).hom.toAlgebra
  let : Module ℂ Γ(𝓛, ⊤) := Module.compHom _ (algebraMap ℂ Γ(B.X.left, ⊤))
  have : Nontrivial Γ(𝓛, ⊤) := Module.nontrivial_of_finrank_pos (R := ℂ) h
  exact exists_ne 0

theorem kernelIs (t : VersalFamily.OfType B 𝓛 g d) : (abelianVarietyOf B t.dim).KernelIs 𝓛 d := fun y => by
  refine (t.kernel (ofPt B y)).trans ?_
  rw [← toPt_injective.eq_iff, toPt_pow, toPt_one]
  exact Iff.rfl

theorem cast_form (ψ : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ) (a b : HomologyBasisIndex g → ℤ) :
    (fun i => (a i : ℝ)) ⬝ᵥ intMat ℝ ψ *ᵥ (fun i => (b i : ℝ)) = ((a ⬝ᵥ ψ *ᵥ b : ℤ) : ℝ) := by
  simp [dotProduct, mulVec]

theorem eq_of_exp {r s : ℝ} (h : ∀ n : ℕ, 0 < n → exp (2 * π * I * r / n) = exp (2 * π * I * s / n)) : r = s := by
  obtain ⟨n, hn⟩ := exists_nat_gt |r - s|
  have h0 : (0 : ℝ) < n := (abs_nonneg _).trans_lt hn
  obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 (h n (by exact_mod_cast h0))
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  have h1 : (r : ℂ) - s = k * n := by
    apply mul_left_cancel₀ two_pi_I_ne_zero
    have h2 := congrArg (· * (n : ℂ)) hk
    simp only [add_mul, div_mul_cancel₀ _ hn'] at h2
    linear_combination h2
  have h2 : r - s = k * n := by exact_mod_cast h1
  rw [h2, abs_mul, abs_of_pos h0] at hn
  have h3 : |(k : ℝ)| < 1 := by nlinarith
  have h4 : |k| < 1 := by exact_mod_cast h3
  rw [Int.abs_lt_one_iff] at h4
  rw [h4] at h2
  simpa [sub_eq_zero] using h2

theorem eq_zero_of_im (Ω : Period g) (T : E g →L[ℂ] E g) (h : ∀ a b, (inner ℂ (lat Ω a) (T (lat Ω b))).im = 0) : T = 0 := by
  have span : ∀ f : E g →ₗ[ℝ] ℝ, (∀ a, f (lat Ω a) = 0) → ∀ x, f x = 0 := fun f hf x => by
    obtain ⟨a, rfl⟩ := Ω.surjective x
    have : f ∘ₗ Ω.toLinearMap = 0 := LinearMap.pi_ext' fun i => LinearMap.ext_ring <| by
      have e : (fun j => ((Pi.single i 1 : HomologyBasisIndex g → ℤ) j : ℝ)) = Pi.single i 1 := by
        funext j
        by_cases hj : j = i <;> simp [hj]
      have := hf (Pi.single i 1)
      rw [lat, e] at this
      simpa using this
    exact LinearMap.congr_fun this a
  have h1 : ∀ a y, (inner ℂ (lat Ω a) (T y)).im = 0 := fun a =>
    span (Complex.imLm ∘ₗ ((innerSL ℂ (lat Ω a)).comp T).toLinearMap.restrictScalars ℝ) (h a)
  have h2 : ∀ y x, (inner ℂ (T y) x).im = 0 := fun y =>
    span (Complex.imLm ∘ₗ (innerSL ℂ (T y)).toLinearMap.restrictScalars ℝ) fun a => by
      have := h1 a y
      rw [← inner_conj_symm, conj_im, neg_eq_zero] at this
      exact this
  refine ContinuousLinearMap.ext fun y => ?_
  have h3 := h2 y (I • T y)
  rw [inner_smul_right, I_mul_im] at h3
  exact inner_self_eq_zero.1 (Complex.ext h3 (h2 y _))

theorem im_smul_one (r : ℝ) (x y : E g) : (inner ℂ x (((r : ℂ) • 1 : E g →L[ℂ] E g) y)).im = r * (inner ℂ x y).im := by
  rw [_root_.smul_apply, one_apply_eq_self, inner_smul_right, im_ofReal_mul]

end Bridge
open Bridge

theorem appellHumbert_weil_pairing_riemann_form (H2 : WeilRiemann) (H3 : Polarised) (h4 : StUnif) {d : ℕ} (hd : 0 < d) : VersalFamily.AppellHumbertWeilPairing d := by
  refine ⟨1, rfl, fun g B 𝓛 t => ?_⟩
  obtain ⟨s, hs⟩ := exists_section t hd
  obtain ⟨u, χ, τ, ⟨ψ, h1, hψ⟩, hu⟩ := H3 g (abelianVarietyOf B t.dim) 𝓛 d s t.ample.1 hd hs (kernelIs t)
  refine ⟨toPeriodUniformisation u, ψ, h1, hψ, fun n a b hn => (H2 g _ u 𝓛 _ χ τ n a b _ hu hn).2 ?_⟩
  have h := im_smul_one (d : ℝ) (lat u.Ω a) (lat u.Ω b)
  rw [ofReal_natCast] at h
  rw [h, lat, lat, hψ, cast_form]
  push_cast
  rw [_root_.one_mul]

variable {g d : ℕ} {B : VersalFamily.AV ℂ} {𝓛 : B.X.left.Modules} {ε : ℤ}

theorem exists_uniformisation_of_witness (h4 : StUnif) (u : VersalFamily.Unif B g) (h : SmoothOfRelativeDimension g B.X.hom) :
    ∃ u' : Unif (abelianVarietyOf B h), u'.Ω = u.period ∧ ∀ v, u'.pt v = homAsPoint (u.e (.ofAdd v)) := by
  obtain ⟨u₀⟩ := h4.nonempty (abelianVarietyOf B h)
  obtain ⟨S, hS⟩ := exists_equiv h u (toPeriodUniformisation u₀)
  have hS' : ∀ v, (u.e (.ofAdd v)).left = (u₀.pt (S v)).1 := fun v => congrArg (·.left) (hS v).symm
  refine ⟨⟨u.period, fun v => homAsPoint (u.e (.ofAdd v)), fun y => ?_, fun v w => ?_, fun v w => ?_, hol_of_analytic (e := fun v => (u.e (.ofAdd v)).left) u.analytic,
    fun v => ?_⟩, rfl, fun _ => rfl⟩
  · obtain ⟨v, hv⟩ := u.surjective (ofPt B y)
    exact ⟨v.toAdd, congrArg homAsPoint hv⟩
  · exact congrArg homAsPoint (map_mul u.e (.ofAdd v) (.ofAdd w))
  · refine toPt_injective.eq_iff.trans ?_
    obtain ⟨a, ha⟩ := u.period.surjective (v - w)
    rw [← div_eq_one, ← map_div, ← ofAdd_sub, ← ha, u.ker]
    refine ⟨fun H => ?_, ?_⟩
    · choose c hc using H
      exact ⟨c, by rw [← sub_eq_iff_eq_add', ← ha]; exact congrArg u.period (funext hc)⟩
    · rintro ⟨c, hc⟩ i
      rw [← sub_eq_iff_eq_add', ← ha] at hc
      exact ⟨c i, congrFun (u.period.injective hc) i⟩
  · obtain ⟨U, t, D, hU, hD⟩ := u₀.chart (S v)
    refine ⟨U, t, S.trans D, ?_, ?_⟩
    · exact (congrArg (fun x : CPt B.X.left => In x U) (hS' v)).mpr hU
    · have e : (fun w i => val (A := B.X.left) (u.e (.ofAdd w)).left U (t i)) =
          (fun w i => val (u₀.pt w).1 U (t i)) ∘ S := by
        funext w i
        exact congrArg (fun x : CPt B.X.left => val x U (t i)) (hS' w)
      exact (hD.comp v S.hasFDerivAt).congr_of_eventuallyEq (Filter.EventuallyEq.of_eq e)

theorem isAppellHumbert_of_normal (H1 : AppellHumbert) (H2 : WeilRiemann) (h4 : StUnif) (h7 : StFunctor) (h9 : StSections)
    (ap : StPositive) (t : VersalFamily.OfType B 𝓛 g d) (hd : 0 < d) (u : VersalFamily.Unif B g) (hε : ε * ε = 1) (hn : u.Normal 𝓛 d ε) :
    ∃ u' : Unif (abelianVarietyOf B t.dim), u'.Ω = u.period ∧ (∀ v, u'.pt v = homAsPoint (u.e (.ofAdd v))) ∧ Principal u.period ∧
      ∃ χ τ, IsAppellHumbertTrivialisation u' 𝓛 ((d : ℂ) • 1) χ τ := by
  obtain ⟨u', hΩ, hp⟩ := exists_uniformisation_of_witness h4 u t.dim
  obtain ⟨ψ, h1, hψ, hw⟩ := hn
  obtain ⟨T, χ, τ, hu⟩ := H1 g _ u' 𝓛 t.ample.1
  refine ⟨u', hΩ, hp, ⟨ψ, h1, hψ⟩, χ, τ, ?_⟩
  have hT : T = ((ε * d : ℝ) : ℂ) • 1 := by
    refine sub_eq_zero.1 (eq_zero_of_im u'.Ω _ fun a b => ?_)
    rw [_root_.sub_apply, inner_sub_right, sub_im, im_smul_one, sub_eq_zero]
    refine (eq_of_exp fun n h0 => ?_).symm
    refine (H2 g _ u' 𝓛 T χ τ n a b _ hu h0).1 ?_
    rw [hp, hp, hΩ, lat, lat, hψ, cast_form]
    have := hw n a b h0
    push_cast at this ⊢
    exact this
  suffices e : T = (d : ℂ) • 1 from e ▸ hu
  rcases mul_self_eq_one_iff.1 hε with rfl | rfl
  · rw [hT]
    simp
  · obtain ⟨s, hs⟩ := exists_section t hd
    have hθ := h7.theta (X := abelianVarietyOf B t.dim) (𝓛 := 𝓛) s hu
    have hne : (fun v => τ v ⊤ s) ≠ 0 := fun H => hs <| h9.eq_zero (X := abelianVarietyOf B t.dim) (𝓛 := 𝓛) s hu.inv fun x => by
      obtain ⟨v, rfl⟩ := u'.surj x
      exact ⟨τ v, hu.triv.isEv v trivial, congrFun H v⟩
    have hpos := ap g u'.Ω T _ hu.herm hθ.diff hne fun a v => by
      rw [hθ.shift, _root_.mul_assoc, norm_mul, hu.norm, _root_.one_mul]
    refine ContinuousLinearMap.ext fun v => ?_
    have h := hpos v
    rw [hT, _root_.smul_apply, one_apply_eq_self, inner_smul_right, re_ofReal_mul] at h
    have h2 : (inner ℂ v v).re = ‖v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) v
    have h3 : (0 : ℝ) < d := by exact_mod_cast hd
    rw [h2] at h
    push_cast at h
    have h5 : ‖v‖ ^ 2 ≤ 0 := by nlinarith
    have h6 : v = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h5 (sq_nonneg _)))
    rw [h6, map_zero, map_zero]

theorem isCoords {X : AV g} {𝓛 : X.A.Modules} {N : ℕ} {ε : SectionEvaluation₂ 𝓛} (h9 : StSections) (P : ProjPresentation 𝓛 X.f N) (x : Pt X.f) :
    IsEv x.1 𝓛 ε → VersalFamily.IsCoords (x.1 ≫ P.toProj) (fun i => ε ⊤ (P.σ i)) := fun h => by
  obtain ⟨⟨i, hi⟩, H⟩ := h9.coord P h
  have hU := (H i).1.1 hi
  have hv := fun j => (H i).2 j hi
  generalize x.1 ≫ P.toProj = y at hU hv ⊢
  have hA := Proj.isAffineOpen_basicOpen _ _ (ProjSpace.X_mem_one ℂ N i) one_pos
  have e : Spec.map (Proj.awayToSection _ (MvPolynomial.X i)) ≫
      Proj.awayι _ (MvPolynomial.X i) (ProjSpace.X_mem_one ℂ N i) one_pos = hA.fromSpec := by
    rw [← cancel_epi hA.isoSpec.hom, hA.isoSpec_hom_fromSpec, ← Category.assoc]
    exact (Proj.basicOpenIsoSpec _ _ (ProjSpace.X_mem_one ℂ N i) one_pos).hom_inv_id_assoc _
  refine ⟨i, (Proj.awayToSection _ (MvPolynomial.X i) ≫ y.appLE _ ⊤ hU ≫ (Scheme.ΓSpecIso (.of ℂ)).hom).hom, ?_, hi.isUnit,
    fun j => ?_⟩
  · change y = Spec.map (Proj.awayToSection _ (MvPolynomial.X i) ≫ y.appLE _ ⊤ hU ≫ (Scheme.ΓSpecIso (.of ℂ)).hom) ≫ _
    rw [Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc, e,
      IsAffineOpen.SpecMap_appLE_fromSpec y hA (isAffineOpen_top _), IsAffineOpen.fromSpec_top, ← Scheme.isoSpec_Spec_hom,
      Iso.hom_inv_id_assoc]
  · exact (eq_div_iff hi).1 ((dite_eq_left hU).symm.trans (hv j))

end AbelianMotives.ClassicalResults₂.AppellHumbert₂
