import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.Algebraisation.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.HomogeneousCoordinates
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.Sections
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.Uniformisation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.AffineOpens.HolomorphicSections
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SmoothRelativeDimension.KrullFibreDimension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RelativeGroupLaw.JacobianRelativeDimensionOverField

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.SiegelFamily
open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian MvPolynomial AlgebraicGeometry.RiemannForm Filter Topology
open ShtukaTheory.Abelian (HomologyBasisIndex Same)
open VersalFamily (sp PP IsCoords)
open VersalFamily.HomogeneousCoords (AffineChartRing₂ ch chart_π eq_of_unit unit_of_eq)
open AppellHumbert₂ (E Period lat In val CPt)

attribute [local instance] MvPolynomial.gradedAlgebra

namespace EmbeddedTorusUniformisation

theorem card_two_torsion {g : ℕ} {P : Type} (mul : P → P → P) (Ω : Period g) (e : E g → P) (hs : Function.Surjective e)
    (ha : ∀ v w, e (v + w) = mul (e v) (e w)) (he : ∀ v w, e v = e w ↔ ∃ a, v = w + lat Ω a) :
    Nat.card {x : P // mul (mul x x) x = x} = 2 ^ (g + g) := by
  have he' (r s : HomologyBasisIndex g → ℝ) : e (Ω r) = e (Ω s) ↔ ∃ a : HomologyBasisIndex g → ℤ, ∀ i, r i = s i + a i := by
    rw [he]
    refine exists_congr fun a => ?_
    rw [lat, ← map_add, Ω.injective.eq_iff, funext_iff]
    rfl
  have ht (r : HomologyBasisIndex g → ℝ) : mul (mul (e (Ω r)) (e (Ω r))) (e (Ω r)) = e (Ω r) ↔ ∃ a : HomologyBasisIndex g → ℤ, ∀ i, r i = a i / 2 := by
    rw [← ha, ← ha, ← map_add, ← map_add, he']
    refine exists_congr fun a => forall_congr' fun i => ?_
    simp only [Pi.add_apply]
    constructor <;> intro h <;> linarith
  let f : (HomologyBasisIndex g → Fin 2) → {x : P // mul (mul x x) x = x} := fun a =>
    ⟨e (Ω fun i => (((a i : ℕ) : ℤ) : ℝ) / 2), (ht _).2 ⟨fun i => ((a i : ℕ) : ℤ), fun _ => rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      obtain ⟨k, hk⟩ := (he' _ _).1 (congrArg Subtype.val h)
      funext i
      have h1 : (((a i : ℕ) : ℤ) : ℝ) = ((((b i : ℕ) : ℤ) + 2 * k i : ℤ) : ℝ) := by
        have := hk i
        rw [Int.cast_add, Int.cast_mul, Int.cast_ofNat]
        linarith
      have h2 := Int.cast_injective h1
      have h3 := (a i).2
      have h4 := (b i).2
      exact Fin.ext (by omega)
    · rintro ⟨x, hx⟩
      obtain ⟨v, rfl⟩ := hs x
      obtain ⟨r, rfl⟩ := Ω.surjective v
      obtain ⟨k, hk⟩ := (ht r).1 hx
      refine ⟨fun i => ⟨(k i % 2).toNat, by omega⟩, Subtype.ext ((he' _ _).2 ⟨fun i => -(k i / 2), fun i => ?_⟩)⟩
      have h1 : (((k i % 2).toNat : ℕ) : ℤ) = k i + 2 * -(k i / 2) := by omega
      change ((((k i % 2).toNat : ℕ) : ℤ) : ℝ) / 2 = r i + ((-(k i / 2) : ℤ) : ℝ)
      rw [h1, hk, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
      ring
  rw [← Nat.card_eq_of_bijective f hf]
  simp [Nat.card_eq_fintype_card]

variable {n : ℕ}

abbrev ComplexStandardOpen (n : ℕ) (i : Fin (n + 1)) : (PP ℂ n).Opens := Proj.basicOpen (homogeneousSubmodule (Fin (n + 1)) ℂ) (X i)

def sec (i : Fin (n + 1)) (Q : MvPolynomial (Fin (n + 1)) ℂ) : Γ(PP ℂ n, ComplexStandardOpen n i) :=
  Proj.awayToSection (homogeneousSubmodule (Fin (n + 1)) ℂ) (X i) (aeval (ProjSpace.ratio ℂ n i) Q)

theorem affine (i : Fin (n + 1)) : IsAffineOpen (ComplexStandardOpen n i) :=
  Proj.isAffineOpen_basicOpen _ _ (ProjSpace.X_mem_one ℂ n i) one_pos

theorem sec_surjective (i : Fin (n + 1)) : Function.Surjective (sec i) := fun s => by
  obtain ⟨a, rfl⟩ : ∃ a, Proj.awayToSection (homogeneousSubmodule (Fin (n + 1)) ℂ) (X i) a = s :=
    (ConcreteCategory.bijective_of_isIso (Proj.basicOpenIsoAway _ (X i) (ProjSpace.X_mem_one ℂ n i) one_pos).hom).2 s
  have ha : a ∈ Algebra.adjoin ℂ (Set.range (ProjSpace.ratio ℂ n i)) := ProjSpace.adjoin_range_ratio ℂ n i ▸ Algebra.mem_top
  rw [Algebra.adjoin_range_eq_range_aeval] at ha
  obtain ⟨Q, rfl⟩ := ha
  exact ⟨Q, rfl⟩

theorem specMap_awayToSection_comp_ch (i : Fin (n + 1)) :
    Spec.map (Proj.awayToSection (homogeneousSubmodule (Fin (n + 1)) ℂ) (X i)) ≫ ch ℂ n i = (affine i).fromSpec := by
  rw [← cancel_epi (affine i).isoSpec.hom, IsAffineOpen.isoSpec_hom, IsAffineOpen.toSpecΓ_fromSpec, ← Category.assoc]
  exact (Proj.basicOpenIsoSpec _ (X i) (ProjSpace.X_mem_one ℂ n i) one_pos).hom_inv_id_assoc _

theorem chart_app (i : Fin (n + 1)) (ψ : AffineChartRing₂ ℂ n i →+* ℂ) (h : In (sp ψ ≫ ch ℂ n i) (ComplexStandardOpen n i)) :
    Proj.awayToSection (homogeneousSubmodule (Fin (n + 1)) ℂ) (X i) ≫ (sp ψ ≫ ch ℂ n i).appLE (ComplexStandardOpen n i) ⊤ h =
      CommRingCat.ofHom ψ ≫ (Scheme.ΓSpecIso (.of ℂ)).inv := by
  apply Spec.map_injective
  rw [← cancel_mono (ch ℂ n i), Spec.map_comp, Category.assoc, specMap_awayToSection_comp_ch,
    IsAffineOpen.SpecMap_appLE_fromSpec _ (affine i) (isAffineOpen_top _), IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv,
    Spec.map_comp, Category.assoc]

theorem val_sec {y : CPt (PP ℂ n)} {P : Fin (n + 1) → ℂ} (hy : y ≫ ProjSpace.π ℂ n = 𝟙 _) (h : IsCoords y P) {i : Fin (n + 1)}
    (hi : P i ≠ 0) : In y (ComplexStandardOpen n i) ∧ ∀ Q, val y (ComplexStandardOpen n i) (sec i Q) = eval ((P i)⁻¹ • P) Q := by
  obtain ⟨χ, hχ⟩ := ProjSpace.exists_algHom_away_apply_ratio_eq ℂ n i ((P i)⁻¹ • P) (inv_mul_cancel₀ hi)
  have h1 : χ.toRingHom.comp (algebraMap ℂ (AffineChartRing₂ ℂ n i)) = RingHom.id ℂ := RingHom.ext fun r => χ.commutes r
  have h2 (j) : χ.toRingHom (ProjSpace.ratio ℂ n i j) * P i = P j := by
    change χ _ * _ = _
    rw [hχ, Pi.smul_apply, smul_eq_mul, mul_right_comm, inv_mul_cancel₀ hi, one_mul]
  obtain rfl : y = sp χ.toRingHom ≫ ch ℂ n i := by
    refine eq_of_unit 1 (P' := P) (by simpa using h) ⟨i, χ.toRingHom, rfl, IsUnit.mk0 _ hi, h2⟩ ?_
    rw [hy, chart_π, h1]
    exact (Spec.map_id _).symm
  have hin : In (sp χ.toRingHom ≫ ch ℂ n i) (ComplexStandardOpen n i) := by
    intro z _
    have h : ch ℂ n i (sp χ.toRingHom z) ∈ (ch ℂ n i).opensRange := ⟨_, rfl⟩
    rw [Proj.opensRange_awayι] at h
    exact h
  refine ⟨hin, fun Q => ?_⟩
  have h3 : (sp χ.toRingHom ≫ ch ℂ n i).appLE (ComplexStandardOpen n i) ⊤ hin (sec i Q) =
      (Scheme.ΓSpecIso (.of ℂ)).inv (χ (aeval (ProjSpace.ratio ℂ n i) Q)) :=
    congrArg (fun f => f.hom (aeval (ProjSpace.ratio ℂ n i) Q)) (chart_app i χ.toRingHom hin)
  have h4 : val (sp χ.toRingHom ≫ ch ℂ n i) (ComplexStandardOpen n i) (sec i Q) =
      (Scheme.ΓSpecIso (.of ℂ)).hom ((sp χ.toRingHom ≫ ch ℂ n i).appLE (ComplexStandardOpen n i) ⊤ hin (sec i Q)) := dif_pos hin
  rw [h4, h3, ← CommRingCat.comp_apply, Iso.inv_hom_id, CommRingCat.id_apply, comp_aeval_apply, funext hχ]
  rfl

theorem differentiable_eval (Q : MvPolynomial (Fin (n + 1)) ℂ) : Differentiable ℂ fun x : Fin (n + 1) → ℂ => eval x Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact differentiable_const _
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p j hp => simp only [map_mul, eval_X]; exact hp.mul (differentiable_apply j)

variable {g : ℕ} {θ : E g → Fin (n + 1) → ℂ}

theorem isOpen_ne (hθ : Differentiable ℂ θ) (i : Fin (n + 1)) : IsOpen {v | θ v i ≠ 0} :=
  isOpen_ne_fun ((continuous_apply i).comp hθ.continuous) continuous_const

theorem differentiableAt_affine (hθ : Differentiable ℂ θ) {i : Fin (n + 1)} {v : E g} (hv : θ v i ≠ 0) :
    DifferentiableAt ℂ (fun w => (θ w i)⁻¹ • θ w) v :=
  ((differentiableAt_pi.1 (hθ v) i).inv hv).smul (hθ v)

theorem val_pt (I : Image θ) {i : Fin (n + 1)} {v : E g} (hv : θ v i ≠ 0) : In (I.pt v).1 (I.ι ⁻¹ᵁ ComplexStandardOpen n i) ∧
    ∀ Q, val (I.pt v).1 (I.ι ⁻¹ᵁ ComplexStandardOpen n i) (I.ι.app _ (sec i Q)) = eval ((θ v i)⁻¹ • θ v) Q := by
  obtain ⟨h1, h2⟩ := val_sec ((Category.assoc _ _ _).trans (I.pt v).2) (I.coords v) hv
  exact ⟨h1, fun Q => (AppellHumbert₂.Sections.val_comp _ _ _ _).symm.trans (h2 Q)⟩

theorem hol (hθ : Differentiable ℂ θ) (h0 : ∀ v, θ v ≠ 0) (I : Image θ) : AppellHumbert₂.Hol fun v => (I.pt v).1 := by
  intro U s
  have := I.closed
  have key (i : Fin (n + 1)) := ((affine i).preimage I.ι).isOpen_and_exists_differentiableOn_appLE_of_forall_section
    (I.ι ≫ ProjSpace.π ℂ n) _ {v | θ v i ≠ 0} (isOpen_ne hθ i) I.pt (fun v hv => (val_pt I hv).1) (fun t => by
      obtain ⟨t, rfl⟩ := I.ι.app_surjective _ (affine i) t
      obtain ⟨Q, rfl⟩ := sec_surjective i t
      refine ⟨fun v => eval ((θ v i)⁻¹ • θ v) Q, fun v hv => ?_, fun v hv => ?_⟩
      · exact ((differentiable_eval Q _).comp v (differentiableAt_affine hθ hv)).differentiableWithinAt
      · exact ((val_pt I hv).2 Q).symm.trans (dif_pos (val_pt I hv).1)) U s
  refine ⟨isOpen_iff_mem_nhds.2 fun v hv => ?_, fun v hv => ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 (h0 v)
    exact mem_of_superset ((key i).1.mem_nhds ⟨hi, hv⟩) fun w hw => hw.2
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 (h0 v)
    obtain ⟨ho, F, hF, hv'⟩ := key i
    have hn := ho.mem_nhds (x := v) ⟨hi, hv⟩
    refine ((hF.differentiableAt hn).congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [hn] with w hw
    exact (dif_pos hw.2).trans (hv' w hw.2 hw.1).symm

theorem fderiv_injective (hθ : Differentiable ℂ θ) {i : Fin (n + 1)} {v : E g} (hv : θ v i ≠ 0)
    (imm : ∀ x (c : ℂ), fderiv ℂ θ v x = c • θ v → x = 0) (x : E g) (hx : fderiv ℂ (fun w => (θ w i)⁻¹ • θ w) v x = 0) : x = 0 := by
  have h1 := (differentiableAt_pi.1 (hθ v) i).hasFDerivAt.smul (differentiableAt_affine hθ hv).hasFDerivAt
  have h2 : HasFDerivAt θ _ v := h1.congr_of_eventuallyEq (by
    filter_upwards [(isOpen_ne hθ i).mem_nhds hv] with w hw
    exact (smul_inv_smul₀ hw _).symm)
  refine imm x (fderiv ℂ (fun w => θ w i) v x * (θ v i)⁻¹) ?_
  rw [h2.fderiv, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, hx, smul_zero, zero_add,
    ContinuousLinearMap.smulRight_apply, smul_smul]

theorem chart (hθ : Differentiable ℂ θ) (I : Image θ) (v : E g) (h0 : θ v ≠ 0) (imm : ∀ x (c : ℂ), fderiv ℂ θ v x = c • θ v → x = 0) :
    ∃ (U : I.Z.Opens) (t : Fin g → Γ(I.Z, U)) (D : E g ≃L[ℂ] (Fin g → ℂ)), In (I.pt v).1 U ∧
      HasFDerivAt (fun w k => val (I.pt w).1 U (t k)) (D : E g →L[ℂ] (Fin g → ℂ)) v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
  have hi : θ v i ≠ 0 := hi
  obtain ⟨M, hM⟩ := (fderiv ℂ (fun w => (θ w i)⁻¹ • θ w) v).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 (fderiv_injective hθ hi imm))
  let c : E g ≃L[ℂ] (Fin g → ℂ) := EuclideanSpace.equiv (Fin g) ℂ
  let N : (Fin (n + 1) → ℂ) →L[ℂ] (Fin g → ℂ) := (c : E g →L[ℂ] (Fin g → ℂ)).comp (LinearMap.toContinuousLinearMap M)
  have hN : N.comp (fderiv ℂ (fun w => (θ w i)⁻¹ • θ w) v) = (c : E g →L[ℂ] (Fin g → ℂ)) :=
    ContinuousLinearMap.ext fun x => congrArg c (LinearMap.congr_fun hM x)
  have hQ (k) (x : Fin (n + 1) → ℂ) : eval x (∑ j, X j * C (N (Pi.single j 1) k)) = N x k := by
    conv_rhs => rw [pi_eq_sum_univ' x, map_sum, Finset.sum_apply]
    simp only [map_sum, map_mul, eval_X, eval_C, map_smul, Pi.smul_apply, smul_eq_mul]
  refine ⟨I.ι ⁻¹ᵁ ComplexStandardOpen n i, fun k => I.ι.app _ (sec i (∑ j, X j * C (N (Pi.single j 1) k))), c, (val_pt I hi).1, ?_⟩
  have h1 := N.hasFDerivAt.comp v (differentiableAt_affine hθ hi).hasFDerivAt
  rw [hN] at h1
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_ne hθ i).mem_nhds hi] with w hw
  funext k
  exact ((val_pt I hw).2 _).trans (hQ k _)

theorem pt_eq_iff {d : ℕ} (F : Frame g n d) (I : Image F.θ) (v w : E g) : I.pt v = I.pt w ↔ ∃ a, v = w + lat F.Ω a := by
  have := I.closed
  constructor
  · intro h
    obtain ⟨c, hc⟩ := unit_of_eq (I.coords v) (h ▸ I.coords w)
    obtain ⟨r, rfl⟩ := F.Ω.surjective v
    obtain ⟨s, rfl⟩ := F.Ω.surjective w
    choose k hk using F.inj r s ⟨F.ne _, c, hc⟩
    refine ⟨k, ?_⟩
    rw [lat, ← map_add]
    exact congrArg F.Ω (funext fun i => sub_eq_iff_eq_add'.1 (hk i))
  · rintro ⟨a, rfl⟩
    have h1 : F.θ (w + lat F.Ω a) = (F.χ a * AppellHumbert₂.fac ((d : ℂ) • 1) (lat F.Ω a) w) • F.θ w := funext fun i => (F.theta i).shift a w
    have h2 : F.χ a * AppellHumbert₂.fac ((d : ℂ) • 1) (lat F.Ω a) w ≠ 0 := fun h => F.ne _ (by rw [h1, h, zero_smul])
    have h3 := I.coords (w + lat F.Ω a)
    rw [h1] at h3
    refine Subtype.ext ((cancel_mono I.ι).1 (eq_of_unit (Units.mk0 _ h2) h3 (I.coords w) ?_))
    rw [Category.assoc, Category.assoc]
    exact (I.pt _).2.trans (I.pt _).2.symm

end EmbeddedTorusUniformisation

open EmbeddedTorusUniformisation in
theorem sUnif : ImageUniformisedByTorus := by
  intro g n d F I L hc hb hadd
  have := hb.smooth
  obtain ⟨m, hm⟩ := L.exists_smoothOfRelativeDimension_of_smooth
  let A : AppellHumbert₂.AV m := ⟨I.Z, _, L, hc, hb, fun s =>
    SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_eq _ m s (hb.connectedFibres s).nonempty⟩
  have hinj : Function.Injective (ofUnitPt A.f) := Function.LeftInverse.injective (toUnitPt_ofUnitPt A.f)
  have hs : Function.Surjective fun v => ofUnitPt A.f (I.pt v) := fun y => by
    obtain ⟨v, hv⟩ := I.surj (toUnitPt A.f y)
    exact ⟨v, (congrArg (ofUnitPt A.f) hv).trans (ofUnitPt_toUnitPt _ _)⟩
  have ha (v w) : ofUnitPt A.f (I.pt (v + w)) = A.L.mul _ (ofUnitPt A.f (I.pt v)) (ofUnitPt A.f (I.pt w)) :=
    (congrArg (ofUnitPt A.f) (hadd v w)).trans (AppellHumbert₂.UnifAux.ofUnitPt_mul (X := A) _ _)
  have he (v w) : ofUnitPt A.f (I.pt v) = ofUnitPt A.f (I.pt w) ↔ ∃ a, v = w + lat F.Ω a :=
    hinj.eq_iff.trans (pt_eq_iff F I v w)
  obtain ⟨u⟩ := AppellHumbert₂.unif.nonempty A
  obtain rfl : m = g := by
    have h := (card_two_torsion (A.L.mul _) u.Ω u.pt u.surj u.add u.eq_iff).symm.trans
      (card_two_torsion (A.L.mul _) F.Ω _ hs ha he)
    have := Nat.pow_right_injective (le_refl 2) h
    omega
  have hθ : Differentiable ℂ F.θ := differentiable_pi.2 fun i => (F.theta i).diff
  exact ⟨A.dim, ⟨F.Ω, fun v => ofUnitPt A.f (I.pt v), hs, ha, he, hol hθ F.ne I,
    fun v => chart hθ I v (F.ne v) (F.projectiveImmersion₂ v)⟩, rfl, fun _ => rfl⟩

end AbelianMotives.ClassicalResults₂.SiegelFamily
