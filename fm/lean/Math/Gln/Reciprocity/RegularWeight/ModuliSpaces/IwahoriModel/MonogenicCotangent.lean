import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.TorsionPointValuations
import Gln.Reciprocity.RegularWeight.Adeles.UnitaryGroup.Rank
section
open Polynomial TensorProduct
open scoped Classical
set_option linter.style.haveILetI false
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂.MonogenicCotangentSpace
variable {R : Type} [CommRing R] (f : R[X]) (h0 : f.eval 0 = 0)

abbrev aug : AdjoinRoot f →+* R :=
  AdjoinRoot.lift (RingHom.id R) 0 (by simpa [Polynomial.coeff_zero_eq_eval_zero] using h0)

theorem aug_mk (p : R[X]) : aug f h0 (AdjoinRoot.mk f p) = p.eval 0 := by
  simp [aug, AdjoinRoot.lift_mk, Polynomial.eval]

theorem aug_of (r : R) : aug f h0 (AdjoinRoot.of f r) = r := by simp [aug]

def dd (s : AdjoinRoot f) : R ⧸ Ideal.span {f.derivative.eval 0} :=
  Ideal.Quotient.mk _ ((Function.surjInv (AdjoinRoot.mk_surjective (g := f)) s).derivative.eval 0)

include h0 in
theorem dd_mk_eq_derivative_eval_zero (p : R[X]) : dd f (AdjoinRoot.mk f p) = Ideal.Quotient.mk _ (p.derivative.eval 0) := by
  unfold dd
  set q := Function.surjInv (AdjoinRoot.mk_surjective (g := f)) (AdjoinRoot.mk f p)
  have hq : AdjoinRoot.mk f q = AdjoinRoot.mk f p := Function.surjInv_eq _ _
  rw [AdjoinRoot.mk_eq_mk] at hq
  obtain ⟨g, hg⟩ := hq
  rw [Ideal.Quotient.eq]
  have : q.derivative.eval 0 - p.derivative.eval 0 = (q - p).derivative.eval 0 := by simp
  rw [this, hg, derivative_mul, eval_add, eval_mul, eval_mul, h0, zero_mul, add_zero]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)

abbrev derivativeQuotientModule : Module (AdjoinRoot f) (R ⧸ Ideal.span {f.derivative.eval 0}) := Module.compHom _ (aug f h0)

theorem tower : letI := derivativeQuotientModule f h0; IsScalarTower R (AdjoinRoot f) (R ⧸ Ideal.span {f.derivative.eval 0}) := by
  letI := derivativeQuotientModule f h0
  refine ⟨fun r s m => ?_⟩
  show aug f h0 (r • s) • m = r • (aug f h0 s • m)
  rw [show r • s = AdjoinRoot.of f r * s from Algebra.smul_def r s, map_mul, aug_of, mul_smul]

def der : letI := derivativeQuotientModule f h0; letI := tower f h0
    Derivation R (AdjoinRoot f) (R ⧸ Ideal.span {f.derivative.eval 0}) := by
  letI := derivativeQuotientModule f h0; letI := tower f h0
  exact {
    toFun := dd f
    map_add' := fun a b => by
      obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective a
      obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective b
      rw [← map_add, dd_mk_eq_derivative_eval_zero f h0, dd_mk_eq_derivative_eval_zero f h0, dd_mk_eq_derivative_eval_zero f h0, derivative_add, eval_add, map_add]
    map_smul' := fun r a => by
      obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective a
      have : r • AdjoinRoot.mk f p = AdjoinRoot.mk f (C r * p) := by
        rw [Algebra.smul_def, AdjoinRoot.algebraMap_eq, ← AdjoinRoot.mk_C, ← map_mul]
      rw [RingHom.id_apply, this, dd_mk_eq_derivative_eval_zero f h0, dd_mk_eq_derivative_eval_zero f h0, derivative_C_mul, eval_mul, eval_C, map_mul]
      rfl
    map_one_eq_zero' := by
      show dd f 1 = 0
      rw [← map_one (AdjoinRoot.mk f), dd_mk_eq_derivative_eval_zero f h0, derivative_one, eval_zero, map_zero]
    leibniz' := fun a b => by
      obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective a
      obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective b
      have e : ∀ (s : AdjoinRoot f) (x : R ⧸ Ideal.span {f.derivative.eval 0}), s • x = aug f h0 s • x :=
        fun _ _ => rfl
      change dd f _ = _ • dd f _ + _ • dd f _
      rw [e, e, ← map_mul, dd_mk_eq_derivative_eval_zero f h0, dd_mk_eq_derivative_eval_zero f h0, dd_mk_eq_derivative_eval_zero f h0, aug_mk, aug_mk, derivative_mul, eval_add, eval_mul,
        eval_mul]
      simp only [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, map_add, map_mul]
      ring }

theorem kaehlerDerivation_adjoinRoot_mk : letI := (aug f h0).toAlgebra; ∀ p : R[X], KaehlerDifferential.D R (AdjoinRoot f) (AdjoinRoot.mk f p) =
    AdjoinRoot.mk f p.derivative • KaehlerDifferential.D R (AdjoinRoot f) (AdjoinRoot.root f) := by
  intro p
  rw [← AdjoinRoot.aeval_eq, ← AdjoinRoot.aeval_eq, Derivation.map_aeval]

theorem tm : letI := (aug f h0).toAlgebra; ∀ (s : AdjoinRoot f) (r : R) (w : KaehlerDifferential R (AdjoinRoot f)),
    r ⊗ₜ[AdjoinRoot f] (s • w) = (aug f h0 s * r) ⊗ₜ w := by
  letI := (aug f h0).toAlgebra
  intro s r w
  rw [← TensorProduct.smul_tmul, Algebra.smul_def]
  rfl

def quotientToKaehlerTensor : letI := (aug f h0).toAlgebra; (R ⧸ Ideal.span {f.derivative.eval 0}) →ₗ[R]
    R ⊗[AdjoinRoot f] KaehlerDifferential R (AdjoinRoot f) := by
  letI := (aug f h0).toAlgebra
  refine Submodule.liftQ _ (LinearMap.toSpanSingleton R _
    ((1 : R) ⊗ₜ KaehlerDifferential.D R _ (AdjoinRoot.root f))) ?_
  refine (Submodule.span_singleton_le_iff_mem _ _).2 (LinearMap.mem_ker.2 ?_)
  rw [LinearMap.toSpanSingleton_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one, ← aug_mk f h0,
    ← mul_one (aug f h0 _), ← tm, ← kaehlerDerivation_adjoinRoot_mk, AdjoinRoot.mk_self, map_zero, TensorProduct.tmul_zero]

theorem monogenicCotangent_bet_mk : letI := (aug f h0).toAlgebra; ∀ r : R, quotientToKaehlerTensor f h0 (Ideal.Quotient.mk _ r) =
    r ⊗ₜ KaehlerDifferential.D R _ (AdjoinRoot.root f) := by
  letI := (aug f h0).toAlgebra
  intro r
  show Submodule.liftQ _ _ _ (Submodule.Quotient.mk r) = _
  rw [Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

def cotangentEvaluationMap : letI := (aug f h0).toAlgebra; letI := derivativeQuotientModule f h0
    R ⊗[AdjoinRoot f] KaehlerDifferential R (AdjoinRoot f) →ₗ[AdjoinRoot f] (R ⧸ Ideal.span {f.derivative.eval 0}) := by
  letI := (aug f h0).toAlgebra; letI := derivativeQuotientModule f h0; letI := tower f h0
  refine TensorProduct.lift (LinearMap.mk₂ _ (fun r w => r • (der f h0).liftKaehlerDifferential w) ?_ ?_ ?_ ?_)
  · intro a b w; rw [add_smul]
  · intro s r w
    show (aug f h0 s * r) • (der f h0).liftKaehlerDifferential w =
      aug f h0 s • (r • (der f h0).liftKaehlerDifferential w)
    rw [mul_smul]
  · intro r a b; rw [map_add, smul_add]
  · intro s r w
    rw [map_smul]
    show r • (aug f h0 s • (der f h0).liftKaehlerDifferential w) =
      aug f h0 s • (r • (der f h0).liftKaehlerDifferential w)
    rw [smul_smul, smul_smul, mul_comm]

theorem monogenicCotangent_alp_apply : letI := (aug f h0).toAlgebra; letI := derivativeQuotientModule f h0; letI := tower f h0
    ∀ (r : R) (w : KaehlerDifferential R (AdjoinRoot f)),
    cotangentEvaluationMap f h0 (r ⊗ₜ w) = r • (der f h0).liftKaehlerDifferential w := by
  intro r w
  rfl

theorem der_mk : ∀ p : R[X], letI := derivativeQuotientModule f h0; letI := tower f h0
    der f h0 (AdjoinRoot.mk f p) = Ideal.Quotient.mk _ (p.derivative.eval 0) := fun p => dd_mk_eq_derivative_eval_zero f h0 p

theorem omegaMono_holds : OmegaMono := by
  intro R _ f hm h0
  letI := (aug f h0).toAlgebra; letI := derivativeQuotientModule f h0; letI := tower f h0
  refine ⟨LinearEquiv.symm { quotientToKaehlerTensor f h0 with
    invFun := fun t => cotangentEvaluationMap f h0 t
    left_inv := fun m => ?_
    right_inv := fun t => ?_ }⟩
  · obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective m
    show cotangentEvaluationMap f h0 (quotientToKaehlerTensor f h0 _) = _
    rw [monogenicCotangent_bet_mk, monogenicCotangent_alp_apply, Derivation.liftKaehlerDifferential_comp_D, ← AdjoinRoot.mk_X, der_mk, derivative_X,
      eval_one, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, map_one, mul_one]
  · show quotientToKaehlerTensor f h0 (cotangentEvaluationMap f h0 t) = t
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | tmul r w =>
      have key : w ∈ Submodule.span (AdjoinRoot f) (Set.range (KaehlerDifferential.D R (AdjoinRoot f))) := by
        rw [KaehlerDifferential.span_range_derivation]; trivial
      induction key using Submodule.span_induction generalizing r with
      | mem x hx =>
        obtain ⟨s, rfl⟩ := hx
        obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective s
        rw [monogenicCotangent_alp_apply, Derivation.liftKaehlerDifferential_comp_D, der_mk, Algebra.smul_def,
          Ideal.Quotient.algebraMap_eq, ← map_mul, monogenicCotangent_bet_mk, kaehlerDerivation_adjoinRoot_mk, tm, aug_mk, mul_comm]
      | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero]
      | add a b _ _ ha hb => rw [TensorProduct.tmul_add, map_add, map_add, ha, hb]
      | smul s a _ ha => rw [tm, ha]
end IwahoriModel.IwahoriLevelModel₂.MonogenicCotangentSpace
end
end
section
open Polynomial
open scoped Classical
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂

theorem polyDer_holds : PolyDer := by
  intro R _ s hs
  rw [← Multiset.cons_erase hs, Multiset.map_cons, Multiset.prod_cons, map_zero, sub_zero, derivative_mul,
    derivative_X, one_mul, eval_add, eval_mul, eval_X, zero_mul, add_zero, eval_multiset_prod,
    Multiset.map_map, Multiset.erase_cons_head]
  congr 1
  apply Multiset.map_congr rfl
  intro a _
  simp
end IwahoriModel.IwahoriLevelModel₂
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField IsDedekindDomain
open scoped Classical
set_option linter.style.haveILetI false
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂.ZeroSectionValuation
open UnitaryShimuraModels UnitaryShimuraModels.AbS

theorem exists_isIntegralExtensionPoint (c : Ctx) {B : c.B} {p : c.P} (M : c.M B p) (y : c.D.V) : ∃ z, IsIntegralExtensionPoint c M y z := by
  obtain ⟨z, h1, h2, -⟩ := M.specialisation_spec y
  exact ⟨⟨z, h1⟩, h2⟩

theorem zeroSectionValuationMono_of (zp : ZeroSectionValuationPos) (iu : IPtUniq) : ZeroSectionValuationMono := by
  intro c ν B p p' M M' φ y y' hν hy' hφ
  obtain ⟨bdd, -⟩ := zp c ν B p' M' y' hν hy'
  have sub : ∀ r, (0 ≤ r ∧ ∀ z, IsIntegralExtensionPoint c M y z → spm (Ideal.Quotient.mk (Iν c ν r)) ≫ z.1 =
      spm (Ideal.Quotient.mk (Iν c ν r)) ≫ (0 : M.u.X.Pt (spm B.inc)).1) →
      (0 ≤ r ∧ ∀ z, IsIntegralExtensionPoint c M' y' z → spm (Ideal.Quotient.mk (Iν c ν r)) ≫ z.1 =
      spm (Ideal.Quotient.mk (Iν c ν r)) ≫ (0 : M'.u.X.Pt (spm B.inc)).1) := by
    rintro r ⟨hr, H⟩
    refine ⟨hr, fun z' hz' => ?_⟩
    obtain ⟨z, hz⟩ := exists_isIntegralExtensionPoint c M y
    have hz2 : IsIntegralExtensionPoint c M' y' (Hom.app φ _ z) := by
      unfold IsIntegralExtensionPoint at hz ⊢
      rw [Hom.app_val, ← Category.assoc, hz, Category.assoc, hφ]
    rw [iu c B p' M' y' z' _ hz' hz2, Hom.app_val, ← Category.assoc, H z hz, Category.assoc, ← Hom.app_val,
      map_zero]
  refine Real.sSup_le (fun r hr => le_csSup bdd (sub r hr)) (Real.sSup_nonneg fun r hr => hr.1)

theorem dom {A K : Type} [CommRing A] [IsDomain A] [Field K] (φ : A →+* K) (hφ : Function.Injective φ) :
    IsDominant (spm φ) := by
  constructor
  show DenseRange (PrimeSpectrum.comap φ)
  rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical, (RingHom.injective_iff_ker_eq_bot φ).1 hφ]
  exact bot_le

theorem integral_point_unique : IPtUniq := by
  intro c B p M y z z' hz hz'
  haveI := M.u.X.bundle.proper
  haveI : IsDominant (spm c.𝒪.subtype) := dom _ Subtype.val_injective
  apply Subtype.ext
  exact ext_of_isDominant_of_isSeparated M.u.X.f (by rw [z.2, z'.2]) (spm c.𝒪.subtype) (hz.trans hz'.symm)

theorem zeroSectionValuationMono_of' (zp : ZeroSectionValuationPos) : ZeroSectionValuationMono := zeroSectionValuationMono_of zp integral_point_unique
end IwahoriModel.IwahoriLevelModel₂.ZeroSectionValuation
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
noncomputable section
namespace IwahoriModel.ZeroSectionBaseChange
open UnitaryShimuraModels

theorem open_top {L : Type} [CommRing L] (p : Sp L) (hp : ∀ q : Sp L, q ⤳ p) (V : (Sp L).Opens)
    (h : p ∈ V) : V = ⊤ :=
  eq_top_iff.2 fun q _ => (hp q).mem_open V.isOpen h

theorem res_closed {L : Type} [CommRing L] [IsLocalRing L] :
    ∃ x0 : Sp (IsLocalRing.ResidueField L), ∀ q : Sp L, q ⤳ spm (IsLocalRing.residue L) x0 := by
  refine ⟨IsLocalRing.closedPoint (IsLocalRing.ResidueField L), fun q => ?_⟩
  have e : (spm (IsLocalRing.residue L)).base (IsLocalRing.closedPoint (IsLocalRing.ResidueField L) : Sp _) =
      (IsLocalRing.closedPoint L : Sp L) :=
    IsLocalRing.comap_closedPoint (IsLocalRing.residue L)
  change q ⤳ (spm (IsLocalRing.residue L)).base _
  rw [e]
  exact (PrimeSpectrum.le_iff_specializes (x := (q : PrimeSpectrum L)) (y := IsLocalRing.closedPoint L)).1
    (IsLocalRing.le_maximalIdeal (q : PrimeSpectrum L).isPrime.ne_top)

theorem eq_of_gen {R A T : Type} [CommRing R] [CommRing A] [CommRing T] (θ : R →+* A) (G : Finset A)
    (hG : @Algebra.adjoin R A _ _ θ.toAlgebra (G : Set A) = ⊤) (α β : A →+* T) (hb : α.comp θ = β.comp θ)
    (hg : ∀ g ∈ G, α g = β g) : α = β := by
  let _ := θ.toAlgebra
  let E : Subalgebra R A :=
    { RingHom.eqLocus α β with algebraMap_mem' := fun r => RingHom.congr_fun hb r }
  have hle : Algebra.adjoin R (G : Set A) ≤ E := Algebra.adjoin_le fun g hg' => hg g hg'
  ext x
  have hx : x ∈ E := hle (hG ▸ Algebra.mem_top)
  exact hx

theorem chart {R L : Type} [CommRing R] [CommRing L] [IsLocalRing L] {X : SmallScheme₄} (f : X ⟶ Sp R)
    [LocallyOfFiniteType f] (φ : R →+* L) (z₁ z₂ : Sp L ⟶ X) (h₁ : z₁ ≫ f = spm φ) (h₂ : z₂ ≫ f = spm φ)
    (E : spm (IsLocalRing.residue L) ≫ z₁ = spm (IsLocalRing.residue L) ≫ z₂) :
    ∃ D : Finset L, (∀ I : Ideal L, spm (Ideal.Quotient.mk I) ≫ z₁ = spm (Ideal.Quotient.mk I) ≫ z₂ ↔
      ∀ d ∈ D, d ∈ I) ∧ (z₁ = z₂ ↔ ∀ d ∈ D, d = 0) := by
  obtain ⟨x0, hx0⟩ := res_closed (L := L)
  have hc : z₁ (spm (IsLocalRing.residue L) x0) = z₂ (spm (IsLocalRing.residue L) x0) := by
    have := congrArg (fun g : Sp (IsLocalRing.ResidueField L) ⟶ X => g x0) E
    simpa only [Scheme.Hom.comp_apply] using this
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset (x := z₁ (spm (IsLocalRing.residue L) x0))
    (U := ⊤) trivial
  have t₁ : z₁ ⁻¹ᵁ U = ⊤ := open_top _ hx0 _ hx
  have t₂ : z₂ ⁻¹ᵁ U = ⊤ := open_top _ hx0 _ (show z₂ _ ∈ U by rw [← hc]; exact hx)
  have rg : ∀ z : Sp L ⟶ X, z ⁻¹ᵁ U = ⊤ → Set.range z ⊆ Set.range U.ι := by
    rintro z hz _ ⟨q, rfl⟩
    rw [Scheme.Opens.range_ι]
    have : q ∈ z ⁻¹ᵁ U := hz ▸ trivial
    exact this
  let a₁ := IsOpenImmersion.lift U.ι z₁ (rg z₁ t₁)
  let a₂ := IsOpenImmersion.lift U.ι z₂ (rg z₂ t₂)
  have fa₁ : a₁ ≫ U.ι = z₁ := IsOpenImmersion.lift_fac _ _ _
  have fa₂ : a₂ ≫ U.ι = z₂ := IsOpenImmersion.lift_fac _ _ _
  let e := hU.isoSpec
  let ψ₁ := Spec.preimage (a₁ ≫ e.hom)
  let ψ₂ := Spec.preimage (a₂ ≫ e.hom)
  let θ := Spec.preimage (e.inv ≫ U.ι ≫ f)
  have hθ : θ.hom.FiniteType := by
    have : LocallyOfFiniteType (Spec.map θ) := by rw [Spec.map_preimage]; infer_instance
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 this
  obtain ⟨G, hG⟩ := hθ.out
  have c₁ : θ ≫ ψ₁ = CommRingCat.ofHom φ := Spec.map_injective (by
    rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc, fa₁, h₁])
  have c₂ : θ ≫ ψ₂ = CommRingCat.ofHom φ := Spec.map_injective (by
    rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc, fa₂, h₂])
  have ha₁ : a₁ = Spec.map ψ₁ ≫ e.inv := by rw [Spec.map_preimage]; simp
  have ha₂ : a₂ = Spec.map ψ₂ ≫ e.inv := by rw [Spec.map_preimage]; simp
  have key : ∀ {T : Type} [CommRing T] (k : L →+* T),
      spm k ≫ z₁ = spm k ≫ z₂ ↔ ∀ g ∈ G, k (ψ₁.hom g) = k (ψ₂.hom g) := by
    intro T _ k
    rw [← fa₁, ← fa₂, ← Category.assoc, ← Category.assoc, cancel_mono, ha₁, ha₂, ← Category.assoc,
      ← Category.assoc, cancel_mono, ← Spec.map_comp, ← Spec.map_comp, Spec.map_inj]
    constructor
    · intro h g _
      have := congrArg (fun m => m.hom g) h
      simpa using this
    · intro h
      apply CommRingCat.hom_ext
      refine eq_of_gen θ.hom G hG _ _ ?_ ?_
      · rw [← CommRingCat.hom_comp, ← CommRingCat.hom_comp, ← Category.assoc, ← Category.assoc, c₁, c₂]
      · intro g hg
        simpa using h g hg
  refine ⟨G.image (fun g => ψ₁.hom g - ψ₂.hom g), fun I => ?_, ?_⟩
  · rw [key (Ideal.Quotient.mk I)]
    simp only [Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, Ideal.Quotient.eq]
  · have := key (RingHom.id L)
    simp only [spm, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp, RingHom.id_apply] at this
    rw [this]
    simp only [Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, sub_eq_zero]

end IwahoriModel.ZeroSectionBaseChange
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
noncomputable section
namespace IwahoriModel.ZeroSectionBaseChange
open UnitaryShimuraModels UnitaryShimuraModels.AbS IwahoriModel.IwahoriLevelModel₂

variable {c : Ctx} {ν : c.Ω → ℝ}

theorem nu_one (hν : IsNormalisedRealValuation c ν) : ν 1 = 0 := by
  have h := hν.mul 1 1 one_ne_zero one_ne_zero
  rw [mul_one] at h
  linarith

theorem le_add_of_div (hν : IsNormalisedRealValuation c ν) {a b : c.Ω} (a0 : a ≠ 0) (hs : a + b ≠ 0) (h : b / a ∈ c.𝒪) :
    ν a ≤ ν (a + b) := by
  have e : a + b = a * (1 + b / a) := by field_simp
  have u0 : 1 + b / a ≠ 0 := fun h0 => hs (by rw [e, h0, mul_zero])
  rw [e, hν.mul _ _ a0 u0]
  linarith [(hν.int _ u0).2 (add_mem (one_mem _) h)]

theorem mem_Iν (hν : IsNormalisedRealValuation c ν) {r : ℝ} (x : c.𝒪) : x ∈ Iν c ν r ↔ (x : c.Ω) = 0 ∨ r ≤ ν x := by
  refine ⟨fun hx => ?_, fun h => Ideal.subset_span h⟩
  let J : Ideal c.𝒪 :=
    { carrier := {a | (a : c.Ω) = 0 ∨ r ≤ ν a}
      zero_mem' := Or.inl rfl
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_ofPred_eq, AddMemClass.coe_add] at ha hb ⊢
        by_cases a0 : (a : c.Ω) = 0
        · rw [a0, zero_add]; exact hb
        by_cases b0 : (b : c.Ω) = 0
        · rw [b0, add_zero]; exact ha
        by_cases s0 : (a : c.Ω) + b = 0
        · exact Or.inl s0
        right
        rcases c.𝒪.mem_or_inv_mem ((b : c.Ω) / a) with h | h
        · exact (ha.resolve_left a0).trans (le_add_of_div hν a0 s0 h)
        · rw [inv_div] at h
          rw [add_comm] at s0 ⊢
          exact (hb.resolve_left b0).trans (le_add_of_div hν b0 s0 h)
      smul_mem' := by
        intro a b hb
        simp only [Set.mem_ofPred_eq, smul_eq_mul, MulMemClass.coe_mul] at hb ⊢
        by_cases a0 : (a : c.Ω) = 0
        · left; rw [a0, zero_mul]
        by_cases b0 : (b : c.Ω) = 0
        · left; rw [b0, mul_zero]
        right
        rw [hν.mul _ _ a0 b0]
        linarith [(hν.int _ a0).2 a.2, hb.resolve_left b0] }
  exact (Ideal.span_le.2 (fun a ha => ha) : Iν c ν r ≤ J) hx

theorem pos_of_max (hν : IsNormalisedRealValuation c ν) (x : c.𝒪) (hx : x ∈ IsLocalRing.maximalIdeal c.𝒪) (x0 : (x : c.Ω) ≠ 0) :
    0 < ν x := by
  by_contra hn
  have h0 : ν x = 0 := le_antisymm (not_lt.1 hn) ((hν.int _ x0).2 x.2)
  have i0 : (x : c.Ω)⁻¹ ≠ 0 := inv_ne_zero x0
  have hi : ν (x : c.Ω)⁻¹ = 0 := by
    have := hν.mul _ _ x0 i0
    rw [mul_inv_cancel₀ x0, nu_one hν, h0] at this
    linarith
  have mi : (x : c.Ω)⁻¹ ∈ c.𝒪 := (hν.int _ i0).1 hi.ge
  exact (IsLocalRing.mem_maximalIdeal _).1 hx
    (isUnit_iff_exists_inv.2 ⟨⟨_, mi⟩, Subtype.ext (by simp [x0])⟩)

theorem Iν_le_max (hν : IsNormalisedRealValuation c ν) {r : ℝ} (hr : 0 < r) : Iν c ν r ≤ IsLocalRing.maximalIdeal c.𝒪 := by
  intro x hx
  rcases (mem_Iν hν x).1 hx with h | h
  · rw [show x = 0 from Subtype.ext h]; exact zero_mem _
  · intro hu
    obtain ⟨b, hb⟩ := hu.exists_left_inv
    have e : (b : c.Ω) * x = 1 := by rw [← MulMemClass.coe_mul, hb]; rfl
    have b0 : (b : c.Ω) ≠ 0 := left_ne_zero_of_mul_eq_one e
    have x0 : (x : c.Ω) ≠ 0 := right_ne_zero_of_mul_eq_one e
    have := hν.mul _ _ b0 x0
    rw [e, nu_one hν] at this
    linarith [(hν.int _ b0).2 b.2]

theorem fin_pos (hν : IsNormalisedRealValuation c ν) (D : Finset c.𝒪) (hD : ∀ d ∈ D, d ∈ IsLocalRing.maximalIdeal c.𝒪) :
    ∃ r, 0 < r ∧ ∀ d ∈ D, d ∈ Iν c ν r := by
  induction D using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a s _ ih =>
    obtain ⟨r, rp, hr⟩ := ih fun d hd => hD d (Finset.mem_insert_of_mem hd)
    by_cases a0 : (a : c.Ω) = 0
    · refine ⟨r, rp, fun d hd => ?_⟩
      rcases Finset.mem_insert.1 hd with rfl | hd
      · exact (mem_Iν hν _).2 (Or.inl a0)
      · exact hr d hd
    · have ap := pos_of_max hν a (hD a (Finset.mem_insert_self _ _)) a0
      refine ⟨min r (ν a), lt_min rp ap, fun d hd => ?_⟩
      rcases Finset.mem_insert.1 hd with rfl | hd
      · exact (mem_Iν hν _).2 (Or.inr (min_le_right _ _))
      · rcases (mem_Iν hν d).1 (hr d hd) with h | h
        · exact (mem_Iν hν _).2 (Or.inl h)
        · exact (mem_Iν hν _).2 (Or.inr ((min_le_left _ _).trans h))

theorem zero_bc' {R R' : Type} [CommRing R] [CommRing R'] {φ : R →+* R'} {g : ℕ} {X : AbS R g} {X' : AbS R' g}
    {gA : X'.A ⟶ X.A} (hb : IsBC φ X X' gA) {T : SmallScheme₄} (t : T ⟶ Sp R') :
    (0 : X'.Pt t).1 ≫ gA = (0 : X.Pt (t ≫ spm φ)).1 := by
  have hp : ((0 : X'.Pt t).1 ≫ gA) ≫ X.f = t ≫ spm φ := by
    rw [Category.assoc, hb.pb.w, ← Category.assoc, (0 : X'.Pt t).2]
  have h := hb.add t 0 0
  rw [add_zero] at h
  let e : X.Pt (t ≫ spm φ) := ⟨_, hp⟩
  have h' : e = e + e := Subtype.ext h
  have h'' : e = 0 := by simpa using h'
  exact congrArg Subtype.val h''

theorem zero_v {R : Type} [CommRing R] {g : ℕ} (X : AbS R g) {T : SmallScheme₄} (t : T ⟶ Sp R) :
    (0 : X.Pt t).1 = t ≫ (0 : X.Pt (𝟙 _)).1 :=
  (congrArg Subtype.val (map_zero (Pt.res X t (Category.comp_id t)))).symm

end IwahoriModel.ZeroSectionBaseChange

namespace IwahoriModel
open UnitaryShimuraModels UnitaryShimuraModels.AbS IwahoriModel.IwahoriLevelModel₂ IwahoriModel.ZeroSectionBaseChange

theorem zeroSectionValuationPos_holds : ZeroSectionValuationPos := by
  intro c ν B p M y hν hy
  have := M.u.X.bundle.proper
  obtain ⟨z', h1, h2, h3⟩ := M.specialisation_spec y
  obtain ⟨z, hz, hz3⟩ : ∃ z : M.u.X.Pt (spm B.inc), IsIntegralExtensionPoint c M y z ∧
      spm (IsLocalRing.residue c.𝒪) ≫ z.1 = (M.sp y).1 ≫ M.gv := ⟨⟨z', h1⟩, h2, h3⟩
  have uq : ∀ z'', IsIntegralExtensionPoint c M y z'' → z'' = z := fun z'' h => ZeroSectionValuation.integral_point_unique c B p M y _ _ h hz
  have g0 : spm (IsLocalRing.residue c.𝒪) ≫ (0 : M.u.X.Pt (spm B.inc)).1 = (0 : M.v.X.P c.κ).1 ≫ M.gv := by
    rw [zero_bc' M.bcv.1, zero_v M.u.X (spm B.inc), zero_v M.u.X (_ ≫ _), ← Category.assoc]
    congr 1
    simp only [spm, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have gA0 : spm c.𝒪.subtype ≫ (0 : M.u.X.Pt (spm B.inc)).1 = (0 : p.X.P c.Ω).1 ≫ M.gA := by
    rw [zero_bc' M.bc, zero_v M.u.X (spm B.inc), zero_v M.u.X (_ ≫ _), ← Category.assoc]
    congr 1
    simp only [spm, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    ext x
    exact B.inc_val x
  have spE : M.sp y = 0 ↔ spm (IsLocalRing.residue c.𝒪) ≫ z.1 =
      spm (IsLocalRing.residue c.𝒪) ≫ (0 : M.u.X.Pt (spm B.inc)).1 := by
    rw [hz3, g0]
    exact ⟨fun h => by rw [h], fun h => UnitaryAlgebraSetting.pt_ext M.bcv.1 h⟩
  have zne : z ≠ 0 := by
    intro h0
    apply hy
    rw [← p.μ.ker]
    apply UnitaryAlgebraSetting.pt_ext M.bc
    rw [← hz, h0, gA0]
  have agr : ∀ r, 0 < r → spm (Ideal.Quotient.mk (Iν c ν r)) ≫ z.1 =
      spm (Ideal.Quotient.mk (Iν c ν r)) ≫ (0 : M.u.X.Pt (spm B.inc)).1 →
      spm (IsLocalRing.residue c.𝒪) ≫ z.1 = spm (IsLocalRing.residue c.𝒪) ≫ (0 : M.u.X.Pt (spm B.inc)).1 := by
    intro r hr h
    let fac : c.𝒪 ⧸ Iν c ν r →+* IsLocalRing.ResidueField c.𝒪 := Ideal.Quotient.factor (Iν_le_max hν hr)
    have e : spm (IsLocalRing.residue c.𝒪) = spm fac ≫ spm (Ideal.Quotient.mk (Iν c ν r)) := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2
    rw [e, Category.assoc, Category.assoc, h]
  unfold zv
  set S := {r : ℝ | 0 ≤ r ∧ ∀ z, IsIntegralExtensionPoint c M y z → spm (Ideal.Quotient.mk (Iν c ν r)) ≫ z.1 =
    spm (Ideal.Quotient.mk (Iν c ν r)) ≫ (0 : M.u.X.Pt (spm B.inc)).1} with hS
  have memS : ∀ r, r ∈ S ↔ (0 ≤ r ∧ spm (Ideal.Quotient.mk (Iν c ν r)) ≫ z.1 =
      spm (Ideal.Quotient.mk (Iν c ν r)) ≫ (0 : M.u.X.Pt (spm B.inc)).1) :=
    fun r => and_congr_right fun _ => ⟨fun h => h z hz, fun h z'' h'' => uq z'' h'' ▸ h⟩
  have bdd : BddAbove S := by
    by_cases hpos : ∃ r, 0 < r ∧ spm (Ideal.Quotient.mk (Iν c ν r)) ≫ z.1 =
        spm (Ideal.Quotient.mk (Iν c ν r)) ≫ (0 : M.u.X.Pt (spm B.inc)).1
    · obtain ⟨r₀, hr₀, a₀⟩ := hpos
      obtain ⟨D, hD, hD0⟩ := chart M.u.X.f B.inc z.1 _ z.2 (0 : M.u.X.Pt (spm B.inc)).2 (agr r₀ hr₀ a₀)
      obtain ⟨d, hd, d0⟩ : ∃ d ∈ D, d ≠ 0 := by
        by_contra hc
        push Not at hc
        exact zne (Subtype.ext (hD0.2 hc))
      refine ⟨ν d, fun r hr => ?_⟩
      rcases (mem_Iν hν d).1 ((hD _).1 ((memS r).1 hr).2 d hd) with h | h
      · exact absurd (Subtype.ext h) d0
      · exact h
    · push Not at hpos
      refine ⟨0, fun r hr => ?_⟩
      by_contra hlt
      push Not at hlt
      exact hpos r hlt ((memS r).1 hr).2
  refine ⟨bdd, ?_⟩
  rw [spE]
  constructor
  · intro hpos
    have ne : S.Nonempty := by
      by_contra he
      rw [Set.not_nonempty_iff_eq_empty] at he
      rw [he, Real.sSup_empty] at hpos
      exact lt_irrefl _ hpos
    obtain ⟨r, hr, hrp⟩ := exists_lt_of_lt_csSup ne hpos
    exact agr r hrp ((memS r).1 hr).2
  · intro E
    obtain ⟨D, hD, -⟩ := chart M.u.X.f B.inc z.1 _ z.2 (0 : M.u.X.Pt (spm B.inc)).2 E
    have hm : ∀ d ∈ D, d ∈ IsLocalRing.maximalIdeal c.𝒪 := (hD (IsLocalRing.maximalIdeal c.𝒪)).1 E
    obtain ⟨r, rp, hr⟩ := fin_pos hν D hm
    exact lt_of_lt_of_le rp (le_csSup bdd ((memS r).2 ⟨rp.le, (hD _).2 hr⟩))

end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix IsLocalRing
open scoped Classical
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂
open UnitarySimilitudeShimura
namespace FrameDeterminantsIsogenyFactors
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w}

theorem top_le_of_res {R : Type} [CommRing R] [IsLocalRing R] {X : SmallScheme₃} (t : Sp R ⟶ X) (U : X.Opens)
    (h : ⊤ ≤ (spectrumMap₂ (residue R) ≫ t) ⁻¹ᵁ U) : ⊤ ≤ t ⁻¹ᵁ U := by
  have h1 : (spectrumMap₂ (residue R) ≫ t) (closedPoint (ResidueField R)) ∈ U := h (Set.mem_univ _)
  have e : (spectrumMap₂ (residue R) ≫ t) (closedPoint (ResidueField R)) = t (closedPoint R) := by
    show t (PrimeSpectrum.comap (residue R) (closedPoint _)) = _
    rw [comap_closedPoint]
  have h2 : closedPoint R ∈ t ⁻¹ᵁ U := by rw [e] at h1; exact h1
  exact (IsLocalRing.closed_point_mem_iff.mp h2).ge

theorem top_le_comp {X Y Z : SmallScheme₃} (s : X ⟶ Y) (t : Y ⟶ Z) (U : Z.Opens) (h : ⊤ ≤ t ⁻¹ᵁ U) :
    ⊤ ≤ (s ≫ t) ⁻¹ᵁ U := by
  intro x _
  show (s ≫ t) x ∈ U
  rw [Scheme.Hom.comp_apply]
  exact h (Set.mem_univ (s x))

theorem gen_top {M : Model T E₀ K ψ} (v : Over k w) (p : T.Pt) (U : M.X.Opens)
    (h : ⊤ ≤ (M.red v p).1 ⁻¹ᵁ U) : ⊤ ≤ ((T.pt K p).1 ≫ M.j) ⁻¹ᵁ U := by
  have hx : ((T.pt K p).1 ≫ M.j) ≫ M.f = spectrumMap₂ (LocalizedIntegers.toQ w) := by
    rw [Category.assoc, M.pb.w, ← Category.assoc, (T.pt K p).2, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
  obtain ⟨y, hy₁, hy₂⟩ := M.red_spec v p ⟨_, hx⟩ rfl
  have := top_le_of_res y.1 U (by rw [hy₂]; exact h)
  have e : (T.pt K p).1 ≫ M.j = spectrumMap₂ (ClosureValuationRing.toQ v.P) ≫ y.1 := hy₁.symm
  rw [e]
  exact top_le_comp _ _ _ this

theorem localComponent_map_mul (a b : UnitarySimilitudeGroupType B C) : cw ψ (a * b) = cw ψ a * cw ψ b := by
  simp [UnitarySimilitudeShimura.cw, map_mul]

theorem localComponent_map_one : cw ψ (1 : UnitarySimilitudeGroupType B C) = 1 := by
  simp [UnitarySimilitudeShimura.cw]
end FrameDeterminantsIsogenyFactors
end IwahoriLevelModel₂
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂
open UnitarySimilitudeShimura
namespace FrameDeterminantsIsogenyFactors
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w}

structure IntegralScalarThetaData (M : Model T E₀ K ψ) (ν : Over k w → Qb → ℝ) (val : Over k w → T.Pt → TorsionPointQuotient k w N → ℝ) : Type 1 where
  A : Type
  U : A → M.X.Opens
  aff : ∀ a, IsAffineOpen (U a)
  cov : ∀ x, ∃ a, x ∈ U a
  g : ∀ a b, Γ(M.X, U a ⊓ U b)ˣ
  θ : T.Pt → UnitarySimilitudeGroupType B C → A → A → Qb
  θ_ne : ∀ p δ a a', ⊤ ≤ ((T.pt K p).1 ≫ M.j) ⁻¹ᵁ U a → ⊤ ≤ ((T.pt K (T.act p δ)).1 ≫ M.j) ⁻¹ᵁ U a' → θ p δ a a' ≠ 0
  θ_K : ∀ p δ a a', ∀ x ∈ K, ∀ x' ∈ K, θ (T.act p x) (x⁻¹ * δ * x') a a' = θ p δ a a'
  θ_chg : ∀ p δ a b a' b' h h', θ p δ b b' * evQ ((T.pt K p).1 ≫ M.j) h (g a b : Γ(M.X, U a ⊓ U b)) =
    θ p δ a a' * evQ ((T.pt K (T.act p δ)).1 ≫ M.j) h' (g a' b' : Γ(M.X, U a' ⊓ U b'))
  θ_mul : ∀ p δ δ' a a' a'', ⊤ ≤ ((T.pt K (T.act p δ)).1 ≫ M.j) ⁻¹ᵁ U a' →
    θ p (δ * δ') a a'' = θ p δ a a' * θ (T.act p δ) δ' a' a''
  θ_reg : ∀ δ K' (s : T.sm K') (s₀ : T.sm K) h₁ h₂ a a', ∃ Θ : Γ(T.S K', (T.t 1 K' K s s₀ h₁ ≫ M.j) ⁻¹ᵁ U a ⊓
    (T.t δ K' K s s₀ h₂ ≫ M.j) ⁻¹ᵁ U a'), ∀ p h, evQ (T.pt K' p).1 h Θ = θ p δ a a'
  θ_val : ∀ v p δ a a', IsIntegralLocalMatrix₂ (cw ψ δ⁻¹) → ⊤ ≤ (M.red v p).1 ⁻¹ᵁ U a → ⊤ ≤ (M.red v (T.act p δ)).1 ⁻¹ᵁ U a' →
    ν v (θ p δ a a') = N * ∑ᶠ x ∈ kerS ψ δ, val v p x
  θ_pi0 : ∀ v p δ a a' (c : Ew k w) (n : ℤ), 0 ≤ n → cw ψ δ⁻¹ = c • (1 : Matrix (Fin N) (Fin N) (Ew k w)) →
    Valued.v c = WithZero.exp (-n) → ⊤ ≤ (M.red v p).1 ⁻¹ᵁ U a → ⊤ ≤ (M.red v (T.act p δ)).1 ⁻¹ᵁ U a' →
    ν v (θ p δ a a') = N * n

variable {M : Model T E₀ K ψ} {ν : Over k w → Qb → ℝ} {val : Over k w → T.Pt → TorsionPointQuotient k w N → ℝ}

theorem IntegralScalarThetaData.one_eq (Θ : IntegralScalarThetaData M ν val) (p : T.Pt) (a : Θ.A) (h : ⊤ ≤ ((T.pt K p).1 ≫ M.j) ⁻¹ᵁ Θ.U a) :
    Θ.θ p 1 a a = 1 := by
  have h' : ⊤ ≤ ((T.pt K (T.act p 1)).1 ≫ M.j) ⁻¹ᵁ Θ.U a := by rw [T.act_one]; exact h
  have e := Θ.θ_mul p 1 1 a a a h'
  rw [mul_one, T.act_one] at e
  have hne := Θ.θ_ne p 1 a a h h'
  have : Θ.θ p 1 a a * Θ.θ p 1 a a = Θ.θ p 1 a a * 1 := by rw [mul_one]; exact e.symm
  exact mul_left_cancel₀ hne this

theorem IntegralScalarThetaData.pi_all (Θ : IntegralScalarThetaData M ν val) (hν : NuAx ν) (v : Over k w) (p : T.Pt) (δ : UnitarySimilitudeGroupType B C) (a a' : Θ.A) (c : Ew k w)
    (n : ℤ) (hc : cw ψ δ⁻¹ = c • (1 : Matrix (Fin N) (Fin N) (Ew k w))) (hv : Valued.v c = WithZero.exp (-n))
    (ha : ⊤ ≤ (M.red v p).1 ⁻¹ᵁ Θ.U a) (ha' : ⊤ ≤ (M.red v (T.act p δ)).1 ⁻¹ᵁ Θ.U a') :
    ν v (Θ.θ p δ a a') = N * n := by
  rcases le_or_gt 0 n with hn | hn
  · exact Θ.θ_pi0 v p δ a a' c n hn hc hv ha ha'
  have c0 : c ≠ 0 := by
    intro h0; rw [h0, map_zero] at hv; exact WithZero.zero_ne_coe hv
  have hc' : cw ψ (δ⁻¹)⁻¹ = c⁻¹ • (1 : Matrix (Fin N) (Fin N) (Ew k w)) := by
    have e1 : cw ψ δ * cw ψ δ⁻¹ = 1 := by rw [← localComponent_map_mul, mul_inv_cancel, localComponent_map_one]
    rw [inv_inv]
    calc cw ψ δ = cw ψ δ * (cw ψ δ⁻¹ * (c⁻¹ • (1 : Matrix (Fin N) (Fin N) (Ew k w)))) := by
          rw [hc, smul_mul_smul_comm, mul_one, mul_inv_cancel₀ c0, one_smul, mul_one]
      _ = c⁻¹ • (1 : Matrix (Fin N) (Fin N) (Ew k w)) := by rw [← mul_assoc, e1, one_mul]
  have hv' : Valued.v c⁻¹ = WithZero.exp (-(-n)) := by
    rw [map_inv₀, hv, ← WithZero.exp_neg]
  have hp : T.act (T.act p δ) δ⁻¹ = p := by rw [← T.act_mul, mul_inv_cancel, T.act_one]
  have ha2 : ⊤ ≤ (M.red v (T.act (T.act p δ) δ⁻¹)).1 ⁻¹ᵁ Θ.U a := by rw [hp]; exact ha
  have h2 := Θ.θ_pi0 v (T.act p δ) δ⁻¹ a' a c⁻¹ (-n) (by omega) hc' hv' ha' ha2
  have g1 := gen_top v p (Θ.U a) ha
  have g2 := gen_top v (T.act p δ) (Θ.U a') ha'
  have g3 : ⊤ ≤ ((T.pt K (T.act (T.act p δ) δ⁻¹)).1 ≫ M.j) ⁻¹ᵁ Θ.U a := by rw [hp]; exact g1
  have e := Θ.θ_mul p δ δ⁻¹ a a' a g2
  rw [mul_inv_cancel, Θ.one_eq p a g1] at e
  have n1 := Θ.θ_ne p δ a a' g1 g2
  have n2 := Θ.θ_ne (T.act p δ) δ⁻¹ a' a g2 g3
  have m := hν.mul v _ _ n1 n2
  rw [← e] at m
  have m1 : ν v 1 = 0 := by
    have := hν.mul v 1 1 one_ne_zero one_ne_zero
    rw [mul_one] at this; linarith
  rw [m1, h2] at m
  push_cast at m ⊢
  linarith

def IntegralScalarThetaData.toFrameDeterminantData (Θ : IntegralScalarThetaData M ν val) (hν : NuAx ν) : FrameDeterminantData M ν val where
  A := Θ.A
  U := Θ.U
  aff := Θ.aff
  cov := Θ.cov
  g := Θ.g
  θ := Θ.θ
  θ_ne := Θ.θ_ne
  θ_K := Θ.θ_K
  θ_chg := Θ.θ_chg
  θ_mul := Θ.θ_mul
  θ_reg := Θ.θ_reg
  θ_val := Θ.θ_val
  θ_pi := fun v p δ a a' c n hc hv ha ha' => Θ.pi_all hν v p δ a a' c n hc hv ha ha'
end FrameDeterminantsIsogenyFactors
end IwahoriLevelModel₂
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂
open UnitarySimilitudeShimura
namespace FrameDeterminantsIsogenyFactors
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w}

structure ThDat (M : Model T E₀ K ψ) (ν : Over k w → Qb → ℝ) (val : Over k w → T.Pt → TorsionPointQuotient k w N → ℝ) : Type 1 where
  A : Type
  U : A → M.X.Opens
  aff : ∀ a, IsAffineOpen (U a)
  cov : ∀ x, ∃ a, x ∈ U a
  g : ∀ a b, Γ(M.X, U a ⊓ U b)ˣ
  frame : T.Pt → A → Qb
  isog : T.Pt → UnitarySimilitudeGroupType B C → Qb
  eps : Over k w → T.Pt → ℝ
  frame_ne : ∀ p a, ⊤ ≤ ((T.pt K p).1 ≫ M.j) ⁻¹ᵁ U a → frame p a ≠ 0
  frame_K : ∀ p a, ∀ x ∈ K, frame (T.act p x) a = frame p a
  frame_chg : ∀ p a b h, frame p b * evQ ((T.pt K p).1 ≫ M.j) h (g a b : Γ(M.X, U a ⊓ U b)) = frame p a
  frame_val : ∀ v p a, ⊤ ≤ (M.red v p).1 ⁻¹ᵁ U a → ν v (frame p a) = eps v p
  isog_ne : ∀ p δ, isog p δ ≠ 0
  isog_mul : ∀ p δ δ', isog p (δ * δ') = isog p δ * isog (T.act p δ) δ'
  isog_K : ∀ p x, x ∈ K → isog p x = 1
  isog_val : ∀ v p δ, IsIntegralLocalMatrix₂ (cw ψ δ⁻¹) → ν v (isog p δ) = N * ∑ᶠ x ∈ kerS ψ δ, val v p x + eps v (T.act p δ) - eps v p
  isog_pi : ∀ v p δ (c : Ew k w) (n : ℤ), 0 ≤ n → cw ψ δ⁻¹ = c • (1 : Matrix (Fin N) (Fin N) (Ew k w)) →
    Valued.v c = WithZero.exp (-n) → ν v (isog p δ) = N * n + eps v (T.act p δ) - eps v p
  reg : ∀ δ K' (s : T.sm K') (s₀ : T.sm K) h₁ h₂ a a', ∃ Θ : Γ(T.S K', (T.t 1 K' K s s₀ h₁ ≫ M.j) ⁻¹ᵁ U a ⊓
    (T.t δ K' K s s₀ h₂ ≫ M.j) ⁻¹ᵁ U a'), ∀ p h, evQ (T.pt K' p).1 h Θ = isog p δ * frame p a / frame (T.act p δ) a'

theorem evalAtPoint_unit_ne_zero {Y : SmallScheme₃} (x : Sp Qb ⟶ Y) {U : Y.Opens} (h : ⊤ ≤ x ⁻¹ᵁ U) (u : Γ(Y, U)ˣ) :
    evQ x h (u : Γ(Y, U)) ≠ 0 := by
  unfold evQ
  exact ((u.isUnit.map (x.appLE U ⊤ h).hom).map (Scheme.ΓSpecIso (.of Qb)).hom.hom).ne_zero

theorem nu_div {ν : Over k w → Qb → ℝ} (hν : NuAx ν) (v : Over k w) {x y : Qb} (hx : x ≠ 0) (hy : y ≠ 0) :
    ν v (x / y) = ν v x - ν v y := by
  have := hν.mul v (x / y) y (div_ne_zero hx hy) hy
  rw [div_mul_cancel₀ x hy] at this
  linarith

variable {M : Model T E₀ K ψ} {ν : Over k w → Qb → ℝ} {val : Over k w → T.Pt → TorsionPointQuotient k w N → ℝ}

def ThDat.theta (Θ : ThDat M ν val) (p : T.Pt) (δ : UnitarySimilitudeGroupType B C) (a a' : Θ.A) : Qb := Θ.isog p δ * Θ.frame p a / Θ.frame (T.act p δ) a'

theorem ThDat.theta_mul (Θ : ThDat M ν val) (p : T.Pt) (δ δ' : UnitarySimilitudeGroupType B C) (a a' a'' : Θ.A)
    (h : ⊤ ≤ ((T.pt K (T.act p δ)).1 ≫ M.j) ⁻¹ᵁ Θ.U a') :
    Θ.theta p (δ * δ') a a'' = Θ.theta p δ a a' * Θ.theta (T.act p δ) δ' a' a'' := by
  have hne := Θ.frame_ne _ _ h
  unfold ThDat.theta
  rw [Θ.isog_mul, T.act_mul, div_mul_div_comm,
    show Θ.isog p δ * Θ.frame p a * (Θ.isog (T.act p δ) δ' * Θ.frame (T.act p δ) a') =
      (Θ.isog p δ * Θ.isog (T.act p δ) δ' * Θ.frame p a) * Θ.frame (T.act p δ) a' by ring,
    show Θ.frame (T.act p δ) a' * Θ.frame (T.act (T.act p δ) δ') a'' =
      Θ.frame (T.act (T.act p δ) δ') a'' * Θ.frame (T.act p δ) a' by ring, mul_div_mul_right _ _ hne]

theorem ThDat.theta_K (Θ : ThDat M ν val) (p : T.Pt) (δ : UnitarySimilitudeGroupType B C) (a a' : Θ.A) (x : UnitarySimilitudeGroupType B C) (hx : x ∈ K) (x' : UnitarySimilitudeGroupType B C)
    (hx' : x' ∈ K) : Θ.theta (T.act p x) (x⁻¹ * δ * x') a a' = Θ.theta p δ a a' := by
  unfold ThDat.theta
  have e1 : T.act (T.act p x) (x⁻¹ * δ * x') = T.act (T.act p δ) x' := by
    rw [← T.act_mul, ← T.act_mul, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
  have e2 : T.act (T.act p x) x⁻¹ = p := by rw [← T.act_mul, mul_inv_cancel, T.act_one]
  rw [e1, Θ.frame_K _ _ _ hx', Θ.frame_K _ _ _ hx, Θ.isog_mul, Θ.isog_mul, e2, Θ.isog_K _ _ (K.inv_mem hx),
    Θ.isog_K _ _ hx', one_mul, mul_one]

theorem ThDat.theta_chg (Θ : ThDat M ν val) (p : T.Pt) (δ : UnitarySimilitudeGroupType B C) (a b a' b' : Θ.A) (h h') :
    Θ.theta p δ b b' * evQ ((T.pt K p).1 ≫ M.j) h (Θ.g a b : Γ(M.X, Θ.U a ⊓ Θ.U b)) =
    Θ.theta p δ a a' * evQ ((T.pt K (T.act p δ)).1 ≫ M.j) h' (Θ.g a' b' : Γ(M.X, Θ.U a' ⊓ Θ.U b')) := by
  unfold ThDat.theta
  have c1 := Θ.frame_chg p a b h
  have c2 := Θ.frame_chg (T.act p δ) a' b' h'
  have hb' : Θ.frame (T.act p δ) b' ≠ 0 := Θ.frame_ne _ _ (le_trans h' (fun z hz => (hz : _).2))
  have hG := evalAtPoint_unit_ne_zero _ h' (Θ.g a' b')
  rw [← c1, ← c2]
  field_simp

theorem ThDat.theta_ne (Θ : ThDat M ν val) (p : T.Pt) (δ : UnitarySimilitudeGroupType B C) (a a' : Θ.A)
    (h : ⊤ ≤ ((T.pt K p).1 ≫ M.j) ⁻¹ᵁ Θ.U a) (h' : ⊤ ≤ ((T.pt K (T.act p δ)).1 ≫ M.j) ⁻¹ᵁ Θ.U a') :
    Θ.theta p δ a a' ≠ 0 :=
  div_ne_zero (mul_ne_zero (Θ.isog_ne p δ) (Θ.frame_ne p a h)) (Θ.frame_ne _ a' h')

theorem ThDat.nu_θ (Θ : ThDat M ν val) (hν : NuAx ν) (v : Over k w) (p : T.Pt) (δ : UnitarySimilitudeGroupType B C) (a a' : Θ.A)
    (ha : ⊤ ≤ (M.red v p).1 ⁻¹ᵁ Θ.U a) (ha' : ⊤ ≤ (M.red v (T.act p δ)).1 ⁻¹ᵁ Θ.U a') :
    ν v (Θ.theta p δ a a') = ν v (Θ.isog p δ) + Θ.eps v p - Θ.eps v (T.act p δ) := by
  have n1 := Θ.frame_ne p a (gen_top v p _ ha)
  have n2 := Θ.frame_ne _ a' (gen_top v _ _ ha')
  unfold ThDat.theta
  rw [nu_div hν v (mul_ne_zero (Θ.isog_ne p δ) n1) n2, hν.mul v _ _ (Θ.isog_ne p δ) n1, Θ.frame_val v p a ha,
    Θ.frame_val v _ a' ha']

def ThDat.toXTh0 (Θ : ThDat M ν val) (hν : NuAx ν) : IntegralScalarThetaData M ν val where
  A := Θ.A
  U := Θ.U
  aff := Θ.aff
  cov := Θ.cov
  g := Θ.g
  θ := Θ.theta
  θ_ne := Θ.theta_ne
  θ_K := fun p δ a a' x hx x' hx' => Θ.theta_K p δ a a' x hx x' hx'
  θ_chg := Θ.theta_chg
  θ_mul := Θ.theta_mul
  θ_reg := Θ.reg
  θ_val := fun v p δ a a' hi ha ha' => by
    rw [Θ.nu_θ hν v p δ a a' ha ha', Θ.isog_val v p δ hi]; ring
  θ_pi0 := fun v p δ a a' c n hn hc hv ha ha' => by
    rw [Θ.nu_θ hν v p δ a a' ha ha', Θ.isog_pi v p δ c n hn hc hv]; ring
end FrameDeterminantsIsogenyFactors
end IwahoriLevelModel₂
end IwahoriModel
end
end
