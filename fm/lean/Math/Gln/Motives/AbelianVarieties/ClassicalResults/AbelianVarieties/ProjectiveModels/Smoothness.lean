import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ProjectiveModels.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.InAbelianSchemes.Basic
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.HomogeneousCoordinates
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RelativeGroupLaw.JacobianKrullRelativeDimensionOfFibreDimension

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Cv
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian MvPolynomial
open VersalFamily (Framed sp PP IsCoords)
open VersalFamily.HomogeneousCoords (AffineChartRing₂ ch specMap_surjective ringHom_eq_of_specMap_eq₅ chart_π comp_coords eq_of_unit)

attribute [local instance] MvPolynomial.gradedAlgebra

namespace WSmooth

section Algebra
variable {R K σ : Type} [CommRing R] [Field K] [Fintype σ]

theorem chain (φ : R →+* K) (p : σ → K) (d : MvPolynomial σ R → K) (hC : ∀ r, d (C r) = 0)
    (ha : ∀ F G, d (F + G) = d F + d G) (hm : ∀ F G, d (F * G) = eval₂ φ p F * d G + eval₂ φ p G * d F)
    (F : MvPolynomial σ R) : d F = ∑ j, eval₂ φ p (pderiv j F) * d (X j) := by
  classical
  induction F using MvPolynomial.induction_on with
  | C r => simp [hC]
  | add F G hF hG => simp [ha, hF, hG, add_mul, Finset.sum_add_distrib]
  | mul_X F i hF =>
    have h (j : σ) : eval₂ φ p (pderiv j (F * X i)) * d (X j) =
        (if i = j then eval₂ φ p F * d (X j) else 0) + p i * (eval₂ φ p (pderiv j F) * d (X j)) := by
      rw [pderiv_mul, eval₂_add, eval₂_mul, eval₂_mul, eval₂_X]
      by_cases e : i = j
      · subst e
        rw [pderiv_X_self, eval₂_one, ite_eq_left rfl]; ring
      · rw [pderiv_X_of_ne e, eval₂_zero, ite_eq_right e]; ring
    rw [hm, eval₂_X, Finset.sum_congr rfl fun j _ => h j, Finset.sum_add_distrib, ← Finset.mul_sum, ← hF]
    simp

theorem finrank_tangent {g : ℕ} (S : Set (MvPolynomial σ R)) (s : MvPolynomial σ R ⧸ Ideal.span S) (A : Type) [CommRing A]
    [Algebra (MvPolynomial σ R ⧸ Ideal.span S) A] [IsLocalization.Away s A] [Algebra R A]
    [IsScalarTower R (MvPolynomial σ R ⧸ Ideal.span S) A] [Algebra.IsStandardSmoothOfRelativeDimension g R A]
    (φ : R →+* K) (p : σ → K) (α : (MvPolynomial σ R ⧸ Ideal.span S) →+* K)
    (hα : ∀ F, α (Ideal.Quotient.mk _ F) = eval₂ φ p F) (hs : α s ≠ 0) (W : Submodule K (σ → K))
    (hW : ∀ v, v ∈ W ↔ ∀ F ∈ S, ∑ j, eval₂ φ p (pderiv j F) * v j = 0) : Module.finrank K W = g := by
  let β : A →+* K := IsLocalization.Away.lift s (g := α) hs.isUnit
  let π : MvPolynomial σ R →+* A := (algebraMap (MvPolynomial σ R ⧸ Ideal.span S) A).comp (Ideal.Quotient.mk _)
  have hβ (F) : β (π F) = eval₂ φ p F := (IsLocalization.Away.lift_eq s _ _).trans (hα F)
  have hπ (r) : π (C r) = algebraMap R A r := (IsScalarTower.algebraMap_apply R (MvPolynomial σ R ⧸ Ideal.span S) A r).symm
  have h0 (F) (hF : F ∈ S) : π F = 0 := by
    change algebraMap _ A (Ideal.Quotient.mk _ F) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span hF), map_zero]
  let _ : Algebra A K := β.toAlgebra
  let _ : Algebra R K := φ.toAlgebra
  have hφ (r) : β (algebraMap R A r) = φ r := by rw [← hπ, hβ, eval₂_C]
  have : IsScalarTower R A K := .of_algebraMap_eq fun r => (hφ r).symm
  have : Nontrivial A := β.domain_nontrivial
  have : Algebra.IsStandardSmooth R A := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth g
  have hr : Module.finrank A Ω[A⁄R] = g :=
    Module.finrank_eq_of_rank_eq (Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential g)
  let T : (Ω[A⁄R] →ₗ[A] K) →ₗ[K] (σ → K) :=
    { toFun := fun f j => f (KaehlerDifferential.D R A (π (X j))), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hl (f : Ω[A⁄R] →ₗ[A] K) (a b : A) : f (KaehlerDifferential.D R A (a * b)) =
      β a * f (KaehlerDifferential.D R A b) + β b * f (KaehlerDifferential.D R A a) := by
    rw [Derivation.leibniz, map_add, map_smul, map_smul]; rfl
  have hc (f : Ω[A⁄R] →ₗ[A] K) (F) : f (KaehlerDifferential.D R A (π F)) = ∑ j, eval₂ φ p (pderiv j F) * T f j :=
    chain φ p (fun F => f (KaehlerDifferential.D R A (π F))) (fun r => by simp only [hπ, Derivation.map_algebraMap, map_zero])
      (fun _ _ => by simp only [map_add]) (fun _ _ => by simp only [map_mul, hl, hβ]) F
  have hinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    have h1 (b : MvPolynomial σ R ⧸ Ideal.span S) : f (KaehlerDifferential.D R A (algebraMap _ A b)) = 0 := by
      obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective b
      refine (hc f F).trans ?_
      simp [hf]
    refine LinearMap.ext_on_range (KaehlerDifferential.span_range_derivation R A) fun a => ?_
    obtain ⟨⟨b, c⟩, h⟩ := IsLocalization.surj (Submonoid.powers s) a
    have h2 := hl f a (algebraMap _ A c.1)
    rw [h, h1, h1, mul_zero, zero_add] at h2
    exact (mul_eq_zero.1 h2.symm).resolve_left ((IsLocalization.map_units A c).map β).ne_zero
  have hrange : LinearMap.range T = W := by
    ext v
    rw [hW]
    constructor
    · rintro ⟨f, rfl⟩ F hF
      rw [← hc, h0 F hF, map_zero, map_zero]
    intro hv
    let γ : MvPolynomial σ R →+* TrivSqZeroExt K K :=
      eval₂Hom ((TrivSqZeroExt.inlHom K K).comp φ) fun j => TrivSqZeroExt.inl (p j) + TrivSqZeroExt.inr (v j)
    let q : TrivSqZeroExt K K →+* K := (TrivSqZeroExt.fstHom K K K).toRingHom
    have hq (x) : q x = x.fst := rfl
    have g1 (F) : (γ F).fst = eval₂ φ p F :=
      RingHom.congr_fun (f := q.comp γ) (g := eval₂Hom φ p) (ringHom_ext (fun r => by simp [γ, hq]) fun j => by simp [γ, hq]) F
    have gX (j) : (γ (X j)).snd = v j := by simp [γ]
    have gm (x y : TrivSqZeroExt K K) : (x * y).snd = x.fst * y.snd + y.fst * x.snd := by
      rw [TrivSqZeroExt.snd_mul, op_smul_eq_smul]; rfl
    have g2 (F) : (γ F).snd = ∑ j, eval₂ φ p (pderiv j F) * v j := by
      have := chain φ p (fun F => (γ F).snd) (fun r => by simp [γ]) (fun _ _ => by simp only [map_add, TrivSqZeroExt.snd_add])
        (fun _ _ => by simp only [map_mul, gm, g1]) F
      simpa only [gX] using this
    have hk : Ideal.span S ≤ RingHom.ker γ := Ideal.span_le.2 fun F hF =>
      TrivSqZeroExt.ext (by rw [g1, ← hβ, h0 F hF, map_zero]; rfl) (by rw [g2, hv F hF]; rfl)
    let γ₁ := Ideal.Quotient.lift (Ideal.span S) γ fun _ h => hk h
    have g3 (b) : (γ₁ b).fst = α b := by
      obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective b
      exact (g1 F).trans (hα F).symm
    let γ₂ : A →+* TrivSqZeroExt K K := IsLocalization.Away.lift s (g := γ₁)
      (TrivSqZeroExt.isUnit_iff_isUnit_fst.2 (by rw [g3]; exact hs.isUnit))
    have g4 (b) : γ₂ (algebraMap _ A b) = γ₁ b := IsLocalization.Away.lift_eq s _ _
    have g5 (a) : (γ₂ a).fst = β a :=
      RingHom.congr_fun (f := q.comp γ₂) (IsLocalization.ringHom_ext (Submonoid.powers s) (RingHom.ext fun b =>
        (congrArg TrivSqZeroExt.fst (g4 b)).trans ((g3 b).trans (IsLocalization.Away.lift_eq s hs.isUnit b).symm))) a
    have g6 (F) : γ₂ (π F) = γ F := g4 _
    let D : Derivation R A K := Derivation.mk'
      { toFun := fun a => (γ₂ a).snd
        map_add' := fun _ _ => by rw [map_add, TrivSqZeroExt.snd_add]
        map_smul' := fun r a => by
          rw [Algebra.smul_def, map_mul, gm, g5, hφ, ← hπ, g6, g2]
          simp only [pderiv_C, eval₂_zero, zero_mul, Finset.sum_const_zero, mul_zero, add_zero]
          rfl }
      fun a b => by
        change (γ₂ (a * b)).snd = β a * (γ₂ b).snd + β b * (γ₂ a).snd
        rw [map_mul, gm, g5, g5]
    refine ⟨D.liftKaehlerDifferential, funext fun j => ?_⟩
    change D.liftKaehlerDifferential (KaehlerDifferential.D R A _) = _
    rw [Derivation.liftKaehlerDifferential_comp_D]
    change (γ₂ _).snd = _
    rw [g6, gX]
  rw [← hrange, LinearMap.finrank_range_of_inj hinj, Module.finrank_linearMap_self, hr]

theorem eval₂_smul {F : MvPolynomial σ R} {e : ℕ} (he : F.IsHomogeneous e) (φ : R →+* K) (c : K) (p : σ → K) :
    eval₂ φ (c • p) F = c ^ e * eval₂ φ p F := by
  rw [eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd' : ∑ i, d i = e := by
    rw [← he (mem_support_iff.1 hd), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]; simp
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd']
  ring

end Algebra

section Model
variable {R K : Type} [CommRing R] [Field K] {g n : ℕ} (M : Pre R n)

abbrev Chart (i : Fin (n + 1)) : Type := MvPolynomial (Fin (n + 1)) R ⧸ Ideal.span (insert (X i - 1) (Set.range M.G))

theorem exists_hom {S : Type} [CommRing S] (φ : R →+* S) {p : V n S} {i} (hi : p i = 1) (hp : M.IsOnCone φ p) :
    ∃ α : Chart M i →+* S, ∀ F, α (Ideal.Quotient.mk _ F) = eval₂ φ p F := by
  have hk : Ideal.span (insert (X i - 1) (Set.range M.G)) ≤ RingHom.ker (eval₂Hom φ p) := Ideal.span_le.2 <| by
    rintro _ (rfl | ⟨a, rfl⟩)
    · simp [hi]
    · exact hp a
  exact ⟨Ideal.Quotient.lift _ (eval₂Hom φ p) fun _ h => hk h, fun _ => rfl⟩

theorem dim_of_one (hG : ∀ a, ∃ e, (M.G a).IsHomogeneous e) (i : Fin (n + 1))
    (h : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension g) (algebraMap R (Chart M i)))
    (φ : R →+* K) {p : V n K} (hi : p i = 1) (hp : M.IsOnCone φ p) : Module.finrank K (M.tangent φ p) = g + 1 := by
  obtain ⟨α, hα⟩ := exists_hom M φ hi hp
  obtain ⟨t, ht, H⟩ := h
  obtain ⟨s, hs, hs0⟩ : ∃ s ∈ t, α s ≠ 0 := by
    by_contra! hc
    have : Ideal.span t ≤ RingHom.ker α := Ideal.span_le.2 hc
    exact RingHom.ker_ne_top α (top_le_iff.1 (ht ▸ this))
  have : Algebra.IsStandardSmoothOfRelativeDimension g R (Localization.Away s) := by
    rw [← RingHom.isStandardSmoothOfRelativeDimension_algebraMap, IsScalarTower.algebraMap_eq R (Chart M i)]
    exact H s hs
  have hpt : p ∈ M.tangent φ p := Pre.mem_tangent.2 fun a => by
    obtain ⟨e, he⟩ := hG a
    have := congrArg (eval₂Hom φ p) he.sum_X_mul_pderiv
    rw [map_nsmul, map_sum, coe_eval₂Hom, hp a, smul_zero] at this
    simpa only [eval₂_mul, eval₂_X, mul_comm] using this
  let f : Module.Dual K (M.tangent φ p) := (LinearMap.proj i).comp (M.tangent φ p).subtype
  have hf : f ≠ 0 := fun e => one_ne_zero (hi.symm.trans (LinearMap.congr_fun e ⟨p, hpt⟩))
  rw [← Module.Dual.finrank_ker_add_one_of_ne_zero hf, ← Submodule.finrank_map_subtype_eq,
    finrank_tangent (g := g) _ s (Localization.Away s) φ p α hα hs0]
  intro v
  have e : ∑ j, eval₂ φ p (pderiv j (X i - 1 : MvPolynomial (Fin (n + 1)) R)) * v j = v i := by
    simp [pderiv_X, Pi.single_apply, apply_ite (eval₂ φ p)]
  rw [Set.forall_mem_insert, Set.forall_mem_range, e, ← Pre.mem_tangent]
  exact ⟨fun ⟨w, hw, e⟩ => e ▸ ⟨hw, w.2⟩, fun ⟨h1, h2⟩ => ⟨⟨v, h2⟩, h1, rfl⟩⟩

theorem dim_of (hG : ∀ a, ∃ e, (M.G a).IsHomogeneous e)
    (h : ∀ i, RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension g) (algebraMap R (Chart M i)))
    (φ : R →+* K) {p : V n K} (h0 : p ≠ 0) (hp : M.IsOnCone φ p) : Module.finrank K (M.tangent φ p) = g + 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
  have hi : p i ≠ 0 := hi
  have e : M.tangent φ p = M.tangent φ ((p i)⁻¹ • p) := by
    ext v
    rw [Pre.mem_tangent, Pre.mem_tangent]
    refine forall_congr' fun a => ?_
    obtain ⟨e, he⟩ := hG a
    simp only [eval₂_smul he.pderiv, mul_assoc, ← Finset.mul_sum]
    exact (mul_eq_zero_iff_left (pow_ne_zero _ (inv_ne_zero hi))).symm
  rw [e]
  refine dim_of_one M hG i (h i) φ (inv_mul_cancel₀ hi) fun a => ?_
  obtain ⟨e, he⟩ := hG a
  rw [eval₂_smul he, hp a, mul_zero]

end Model

variable {g N n k : ℕ} {R : Type} [CommRing R] {A : Framed g N R} {j : A.A ⟶ PP R n} {G : Fin k → MvPolynomial (Fin (n + 1)) R}

theorem coords_chart {S : Type} [CommRing S] (i : Fin (n + 1)) (ψ : AffineChartRing₂ R n i →+* S) :
    IsCoords (sp ψ ≫ ch R n i) fun l => ψ (ProjSpace.ratio R n i l) :=
  ⟨i, ψ, rfl, by simp only [ProjSpace.ratio_self, map_one, isUnit_one], fun l => by simp only [ProjSpace.ratio_self, map_one, mul_one]⟩

theorem exists_open (h : Cuts A j G) (i : Fin (n + 1)) : ∃ u : Spec (.of (Chart (pre A j G) i)) ⟶ A.A,
    IsOpenImmersion u ∧ u ≫ A.f = sp (algebraMap R _) := by
  have := h.closed
  let B := Chart (pre A j G) i
  let x : V n B := fun l => Ideal.Quotient.mk _ (X l)
  have hx (F) : eval₂ (algebraMap R B) x F = Ideal.Quotient.mk _ F :=
    RingHom.congr_fun (f := eval₂Hom (algebraMap R B) x) (g := Ideal.Quotient.mk _)
      (ringHom_ext (fun r => eval₂_C _ _ r) fun l => eval₂_X _ _ l) F
  obtain ⟨ψ, hψ⟩ := ProjSpace.exists_algHom_away_apply_ratio_eq R n i x
    (Ideal.Quotient.eq.2 (Ideal.subset_span (Set.mem_insert _ _)))
  have hc : IsCoords (sp ψ.toRingHom ≫ ch R n i) x := (funext hψ :) ▸ coords_chart i ψ.toRingHom
  have hb : (sp ψ.toRingHom ≫ ch R n i) ≫ ProjSpace.π R n = sp (algebraMap R B) := by
    rw [chart_π]
    congr 1
    exact RingHom.ext fun r => ψ.commutes r
  obtain ⟨u, hu⟩ := (h.factor B _ _ x hb hc).2 fun a => by
    rw [hx]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨a, rfl⟩))
  refine ⟨u, ?_, by rw [← h.comp_π, ← Category.assoc, hu, hb]⟩
  have hsurj : Function.Surjective ψ := fun b => by
    obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective b
    refine ⟨aeval (ProjSpace.ratio R n i) F, ?_⟩
    rw [← hx, ← aeval_def, ← funext hψ]
    exact comp_aeval_apply _ ψ F
  have : IsClosedImmersion (sp ψ.toRingHom) := .spec_of_surjective _ hsurj
  let Y := pullback j (ch R n i)
  have : IsAffine Y := isAffine_of_isAffineHom (pullback.snd j (ch R n i))
  obtain ⟨χ, hχ⟩ := specMap_surjective (B := Γ(Y, ⊤)) (Y.isoSpec.inv ≫ pullback.snd j (ch R n i))
  have hon := (h.factor _ _ _ _ (chart_π i χ) (coords_chart i χ)).1
    ⟨Y.isoSpec.inv ≫ pullback.fst j (ch R n i), by rw [hχ, Category.assoc, Category.assoc, pullback.condition]⟩
  obtain ⟨β, hβ⟩ := exists_hom (pre A j G) (χ.comp (algebraMap R _)) (p := fun l => χ (ProjSpace.ratio R n i l)) (i := i)
    (by simp only [ProjSpace.ratio_self, map_one]) hon
  have e : sp β ≫ sp ψ.toRingHom = sp χ := by
    rw [← cancel_mono (ch R n i), Category.assoc]
    refine eq_of_unit 1 ?_ (coords_chart i χ) ?_
    · convert comp_coords β hc
      funext l
      rw [Units.val_one, one_smul]
      exact ((hβ _).trans (eval₂_X _ _ _)).symm
    · rw [Category.assoc, hb, chart_π, sp_comp]
      congr 1
      exact RingHom.ext fun r => (hβ (C r)).trans (eval₂_C _ _ _)
  let l : Spec (.of B) ⟶ Y := pullback.lift u (sp ψ.toRingHom) hu
  have hl : l ≫ pullback.snd j (ch R n i) = sp ψ.toRingHom := pullback.lift_snd _ _ _
  have : Mono l := mono_of_mono_fac hl
  have : IsSplitEpi l := ⟨⟨Y.isoSpec.hom ≫ sp β, by
    rw [← cancel_mono (pullback.snd j (ch R n i)), Category.assoc, hl, Category.assoc, e, hχ, Iso.hom_inv_id_assoc,
      Category.id_comp]⟩⟩
  have : IsIso l := isIso_of_mono_of_isSplitEpi l
  rw [← pullback.lift_fst u (sp ψ.toRingHom) hu]
  exact IsOpenImmersion.comp l _

theorem chart_dim (h : Cuts A j G) (i : Fin (n + 1)) : SmoothOfRelativeDimension g (sp (algebraMap R (Chart (pre A j G) i))) := by
  obtain ⟨u, hu, e⟩ := exists_open h i
  have := A.bundle.smooth
  have := A.L.smoothOfRelativeDimension_of_forall_topologicalKrullDim_eq g A.dim_fibre
  have : SmoothOfRelativeDimension (0 + g) (u ≫ A.f) := inferInstance
  rwa [zero_add, e] at this

end WSmooth

variable {g N n k : ℕ} {R : Type} [CommRing R] {A : Framed g N R} {j : A.A ⟶ PP R n} {G : Fin k → MvPolynomial (Fin (n + 1)) R}

theorem pre_smooth (h : Cuts A j G) (i : Fin (n + 1)) :
    Algebra.Smooth R (MvPolynomial (Fin (n + 1)) R ⧸ Ideal.span (insert (X i - 1) (Set.range (pre A j G).G))) := by
  have := WSmooth.chart_dim h i
  exact RingHom.smooth_algebraMap.1 ((HasRingHomProperty.Spec_iff (P := @Smooth)).1
    (SmoothOfRelativeDimension.smooth g (sp (algebraMap R (WSmooth.Chart (pre A j G) i)))))

theorem pre_dim (h : Cuts A j G) {K : Type} [Field K] (φ : R →+* K) {p : V n K} :
    p ≠ 0 → (pre A j G).IsOnCone φ p → Module.finrank K ((pre A j G).tangent φ p) = g + 1 :=
  WSmooth.dim_of _ h.homog (fun i => (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension g)).1 (WSmooth.chart_dim h i)) φ

end AbelianMotives.ClassicalResults₂.Cv
