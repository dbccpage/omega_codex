import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycles.GeometricPointStalks
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycles.SupportFactorisation
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Modifications.AffineCharts
import Gln.Reciprocity.RegularWeight.EtaleCohomology.MiddleDegreeVanishing.ThomClassTransfer
import Gln.Reciprocity.RegularWeight.EtaleCohomology.MiddleDegreeVanishing.TowerBaseChange
import Gln.Reciprocity.RegularWeight.Schemes.SmoothSchemes.EtaleChart
import Gln.Functoriality.SmallRank.EtaleCohomology.Limits.ProetaleBaseChange
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.OffDiagonal
section
open CategoryTheory MvPolynomial TensorProduct
noncomputable section
namespace NearbyCycles
namespace TorsionFreeQuotientSurjection
section tens
variable {O Γ R : Type} [CommRing O] [CommRing Γ] [CommRing R] [Algebra O Γ] [Algebra Γ R] [Algebra O R]
  [IsScalarTower O Γ R] {k : ℕ} (σ : Fin k → Γ) (t : O)

def torsionFreeQuotientGenerator (i : Fin k) : TorsionFreeQuotientAlgebra.TFq O (NaiveChartFamily Γ σ t) := Ideal.Quotient.mk _ (NaiveChartRingTower.gen σ t i)

theorem alg_mk (a : Γ) : algebraMap Γ (TorsionFreeQuotientAlgebra.TFq O (NaiveChartFamily Γ σ t)) a =
    Ideal.Quotient.mk _ (NaiveChartRingTower.inc σ t a) := rfl

theorem tmul_alg (x : TorsionFreeQuotientAlgebra.TFq O (NaiveChartFamily Γ σ t)) (a : Γ) :
    x ⊗ₜ[Γ] (algebraMap Γ R a) = (algebraMap Γ _ a * x) ⊗ₜ[Γ] (1 : R) := by
  rw [Algebra.algebraMap_eq_smul_one (A := R) a, TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def]

theorem rel_gen (i : Fin k) : (Algebra.TensorProduct.includeRight.toRingHom : R →+* _ ⊗[Γ] R)
    (algebraMap Γ R (σ i)) * (torsionFreeQuotientGenerator σ t i ⊗ₜ[Γ] (1 : R)) =
    (Algebra.TensorProduct.includeRight.toRingHom : R →+* TorsionFreeQuotientAlgebra.TFq O (NaiveChartFamily Γ σ t) ⊗[Γ] R)
      (algebraMap O R t) := by
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  rw [tmul_alg, IsScalarTower.algebraMap_apply O Γ R t, tmul_alg, mul_one, alg_mk, alg_mk, torsionFreeQuotientGenerator,
    ← map_mul, NaiveChartRingTower.gen_rel]

def chMap : NaiveChartFamily R (fun i => algebraMap Γ R (σ i)) t →+* TorsionFreeQuotientAlgebra.TFq O (NaiveChartFamily Γ σ t) ⊗[Γ] R :=
  NaiveChartRingTower.lift (Algebra.TensorProduct.includeRight.toRingHom : R →+* _) (fun i => torsionFreeQuotientGenerator σ t i ⊗ₜ[Γ] (1 : R)) t
    (rel_gen σ t)

theorem psi_comp : (chMap σ t).comp (algebraMap R _) =
    (Algebra.TensorProduct.includeRight.toRingHom : R →+* TorsionFreeQuotientAlgebra.TFq O (NaiveChartFamily Γ σ t) ⊗[Γ] R) :=
  NaiveChartRingTower.lift_inc _ _ _ _

theorem psi_alg (r : R) : chMap σ t (algebraMap R _ r) = (1 : TorsionFreeQuotientAlgebra.TFq O (NaiveChartFamily Γ σ t)) ⊗ₜ[Γ] r :=
  RingHom.congr_fun (psi_comp σ t) r

theorem left_mem (b : TorsionFreeQuotientAlgebra.TFq O (NaiveChartFamily Γ σ t)) : b ⊗ₜ[Γ] (1 : R) ∈ (chMap (R := R) σ t).range := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective z
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨algebraMap R _ (algebraMap Γ R a), ?_⟩
    rw [psi_alg, tmul_alg, mul_one, alg_mk]; rfl
  | add p q hp hq =>
    rw [map_add, map_add, TensorProduct.add_tmul]
    exact add_mem hp hq
  | mul_X p i hp =>
    have : (Ideal.Quotient.mk _ (Ideal.Quotient.mk _ (p * X i)) : TorsionFreeQuotientAlgebra.TFq O (NaiveChartFamily Γ σ t)) ⊗ₜ[Γ] (1 : R) =
        ((Ideal.Quotient.mk _ (Ideal.Quotient.mk _ p) : TorsionFreeQuotientAlgebra.TFq O (NaiveChartFamily Γ σ t)) ⊗ₜ[Γ] (1 : R)) *
          (torsionFreeQuotientGenerator σ t i ⊗ₜ[Γ] (1 : R)) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, torsionFreeQuotientGenerator, NaiveChartRingTower.gen, ← map_mul, ← map_mul]
    rw [this]
    refine mul_mem hp ⟨NaiveChartRingTower.gen _ t i, ?_⟩
    exact NaiveChartRingTower.lift_gen _ _ _ _ i

theorem psi_surj : Function.Surjective (chMap (R := R) σ t) := by
  intro w
  induction w using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | tmul b r =>
    have : b ⊗ₜ[Γ] r = (b ⊗ₜ[Γ] (1 : R)) * ((1 : TorsionFreeQuotientAlgebra.TFq O (NaiveChartFamily Γ σ t)) ⊗ₜ[Γ] r) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [this]
    have h2 : (1 : TorsionFreeQuotientAlgebra.TFq O (NaiveChartFamily Γ σ t)) ⊗ₜ[Γ] r ∈ (chMap (R := R) σ t).range :=
      ⟨algebraMap R _ r, psi_alg σ t r⟩
    exact mul_mem (left_mem σ t b) h2
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ _ _⟩
end tens
end TorsionFreeQuotientSurjection
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace SpecMapChartAlgebra
variable {O R : Type} [CommRing O] [CommRing R] {X : SmallScheme₂}

theorem spm_gR_comp_fromSpec (g : Sp R ⟶ X) {W : X.Opens} (hW : IsAffineOpen W) (hg : ⊤ ≤ g ⁻¹ᵁ W) :
    specMapOfRingHom₂ (AffineMapRingHom.gR g hg) ≫ hW.fromSpec = g := by
  have h := IsAffineOpen.SpecMap_appLE_fromSpec g hW (isAffineOpen_top (Sp R)) hg
  have e : specMapOfRingHom₂ (AffineMapRingHom.gR g hg) = Spec.map (Scheme.ΓSpecIso (.of R)).hom ≫ Spec.map (g.appLE W ⊤ hg) := by
    rw [← Spec.map_comp]; rfl
  rw [e, Category.assoc, h, ← Category.assoc, IsAffineOpen.fromSpec_top, ← Scheme.isoSpec_Spec_hom,
    Iso.hom_inv_id, Category.id_comp]

theorem spm_algebraMap_affineOpen {K : Type} [Field K] [Algebra O K] (B : IntegralModel₂ O K) {W : B.M.Opens} (hW : IsAffineOpen W) :
    letI := TorsionFreeQuotientAlgebra.modelOpenAlgebra B W
    specMapOfRingHom₂ (algebraMap O Γ(B.M, W)) = hW.fromSpec ≫ B.f := by
  have h := IsAffineOpen.SpecMap_appLE_fromSpec B.f (isAffineOpen_top (Sp O)) hW (le_top)
  have e : (letI := TorsionFreeQuotientAlgebra.modelOpenAlgebra B W; specMapOfRingHom₂ (algebraMap O Γ(B.M, W))) =
      Spec.map (B.f.appLE ⊤ W le_top) ≫ Spec.map (Scheme.ΓSpecIso (.of O)).inv := by
    rw [← Spec.map_comp]; rfl
  rw [e, ← h, IsAffineOpen.fromSpec_top, ← Scheme.isoSpec_Spec_inv]

theorem alg_comp {K : Type} [Field K] [Algebra O K] (B : IntegralModel₂ O K) {W : B.M.Opens} (hW : IsAffineOpen W)
    (g : Sp R ⟶ B.M) (hg : ⊤ ≤ g ⁻¹ᵁ W) :
    (letI := AffineMapRingHom.specMapAlgebra g B.f; algebraMap O R) =
      (AffineMapRingHom.gR g hg).comp (letI := TorsionFreeQuotientAlgebra.modelOpenAlgebra B W; algebraMap O Γ(B.M, W)) := by
  letI := AffineMapRingHom.specMapAlgebra g B.f
  letI := TorsionFreeQuotientAlgebra.modelOpenAlgebra B W
  have h : Spec.map (CommRingCat.ofHom (algebraMap O R)) =
      Spec.map (CommRingCat.ofHom ((AffineMapRingHom.gR g hg).comp (algebraMap O Γ(B.M, W)))) := by
    rw [CommRingCat.ofHom_comp, Spec.map_comp]
    change specMapOfRingHom₂ (algebraMap O R) = specMapOfRingHom₂ (AffineMapRingHom.gR g hg) ≫ specMapOfRingHom₂ (algebraMap O Γ(B.M, W))
    rw [spm_algebraMap_affineOpen B hW, ← Category.assoc, spm_gR_comp_fromSpec g hW hg, AffineMapRingHom.specMapAlgebra_spec]
  have h2 := congrArg Spec.preimage h
  rw [Spec.preimage_map, Spec.preimage_map] at h2
  exact congrArg CommRingCat.Hom.hom h2
end SpecMapChartAlgebra
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace ChartIsoExists
variable {X Y : SmallScheme₂} {R : Type} [CommRing R]

theorem iso_exists (r : Y ⟶ X) (g : Sp R ⟶ X) {W : X.Opens} (hW : IsAffineOpen W) (hg : ⊤ ≤ g ⁻¹ᵁ W)
    (Vm : Y.Opens) {B₀ : Type} [CommRing B₀] [Algebra Γ(X, W) B₀] (ch : (Vm : SmallScheme₂) ⟶ Sp B₀) [IsIso ch]
    (hch : ch ≫ specMapOfRingHom₂ (algebraMap Γ(X, W) B₀) ≫ hW.isoSpec.inv ≫ W.ι = Vm.ι ≫ r)
    {U : SmallScheme₂} (u : U ⟶ pullback r g) [IsOpenImmersion u] (hu : Set.range u = pullback.fst r g ⁻¹' Vm) :
    letI := (AffineMapRingHom.gR g hg).toAlgebra
    ∃ e : U ≅ Sp (TensorProduct Γ(X, W) B₀ R),
      e.hom ≫ specMapOfRingHom₂ (Algebra.TensorProduct.includeRight.toRingHom : R →+* TensorProduct Γ(X, W) B₀ R) =
        u ≫ pullback.snd r g := by
  letI := (AffineMapRingHom.gR g hg).toAlgebra
  rw [IsAffineOpen.isoSpec_inv_ι] at hch
  have S := (isPullback_morphismRestrict (pullback.fst r g) Vm).paste_vert (IsPullback.of_hasPullback r g)
  have S2 : IsPullback ((pullback.fst r g ∣_ Vm) ≫ ch) (((pullback.fst r g ⁻¹ᵁ Vm).ι ≫ pullback.snd r g) ≫ 𝟙 _)
      (specMapOfRingHom₂ (algebraMap Γ(X, W) B₀) ≫ hW.fromSpec) g :=
    S.of_iso (Iso.refl _) (asIso ch) (Iso.refl _) (Iso.refl _) (by simp) (by simp)
      (by simp [hch]) (by simp)
  have hl : IsOpenImmersion.lift hW.fromSpec g (by
      rw [hW.range_fromSpec]; rintro _ ⟨p, rfl⟩; exact hg (Set.mem_univ p)) = specMapOfRingHom₂ (AffineMapRingHom.gR g hg) := by
    rw [← cancel_mono hW.fromSpec, IsOpenImmersion.lift_fac, SpecMapChartAlgebra.spm_gR_comp_fromSpec]
  have Bot : IsPullback (specMapOfRingHom₂ (AffineMapRingHom.gR g hg)) (𝟙 _) hW.fromSpec g := by
    have := IsOpenImmersion.isPullback_lift_id g hW.fromSpec (by
      rw [hW.range_fromSpec]; rintro _ ⟨p, rfl⟩; exact hg (Set.mem_univ p))
    rwa [hl] at this
  have T : IsPullback ((pullback.fst r g ∣_ Vm) ≫ ch) ((pullback.fst r g ⁻¹ᵁ Vm).ι ≫ pullback.snd r g)
      (specMapOfRingHom₂ (algebraMap Γ(X, W) B₀)) (specMapOfRingHom₂ (AffineMapRingHom.gR g hg)) := by
    refine IsPullback.of_bot S2 ?_ Bot
    rw [← cancel_mono hW.fromSpec]
    have := S2.w
    simp only [Category.assoc, Category.comp_id] at this ⊢
    rw [this, SpecMapChartAlgebra.spm_gR_comp_fromSpec]
  have P3 : IsPullback (specMapOfRingHom₂ (Algebra.TensorProduct.includeLeftRingHom : B₀ →+* TensorProduct Γ(X, W) B₀ R))
      (specMapOfRingHom₂ (Algebra.TensorProduct.includeRight.toRingHom : R →+* TensorProduct Γ(X, W) B₀ R))
      (specMapOfRingHom₂ (algebraMap Γ(X, W) B₀)) (specMapOfRingHom₂ (AffineMapRingHom.gR g hg)) :=
    isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct Γ(X, W) B₀ R)
  have e0 := IsOpenImmersion.isoOfRangeEq u (pullback.fst r g ⁻¹ᵁ Vm).ι (by rw [Scheme.Opens.range_ι, hu]; rfl)
  refine ⟨IsOpenImmersion.isoOfRangeEq u (pullback.fst r g ⁻¹ᵁ Vm).ι (by rw [Scheme.Opens.range_ι, hu]; rfl) ≪≫
    T.isoIsPullback _ _ P3, ?_⟩
  rw [Iso.trans_hom, Category.assoc, IsPullback.isoIsPullback_hom_snd, ← Category.assoc,
    IsOpenImmersion.isoOfRangeEq_hom_fac]
end ChartIsoExists
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace ChartPointEq
section cex
variable {O : Type} [CommRing O] {X Y : SmallScheme₂} {R : Type} [CommRing R]

theorem c_exists (r : Y ⟶ X) (g : Sp R ⟶ X) {W : X.Opens} (hW : IsAffineOpen W) (hg : ⊤ ≤ g ⁻¹ᵁ W)
    [Algebra O Γ(X, W)] [Algebra O R] (hsc : algebraMap O R = (AffineMapRingHom.gR g hg).comp (algebraMap O Γ(X, W)))
    {k : ℕ} (σ : Fin k → Γ(X, W)) (t : O) (Vm : Y.Opens) (ch : (Vm : SmallScheme₂) ⟶ Sp (TorsionFreeQuotientAlgebra.TFq O (NaiveChartFamily Γ(X, W) σ t)))
    [IsIso ch] (hch : ch ≫ specMapOfRingHom₂ (algebraMap Γ(X, W) (TorsionFreeQuotientAlgebra.TFq O (NaiveChartFamily Γ(X, W) σ t))) ≫ hW.isoSpec.inv ≫ W.ι =
      Vm.ι ≫ r)
    {U : SmallScheme₂} (u : U ⟶ pullback r g) [IsOpenImmersion u] (hu : Set.range u = pullback.fst r g ⁻¹' Vm) :
    ∃ c : U ⟶ Sp (NaiveChartFamily R (fun i => AffineMapRingHom.gR g hg (σ i)) t), IsClosedImmersion c ∧
      c ≫ specMapOfRingHom₂ (algebraMap R _) = u ≫ pullback.snd r g := by
  letI := (AffineMapRingHom.gR g hg).toAlgebra
  haveI : IsScalarTower O Γ(X, W) R := IsScalarTower.of_algebraMap_eq' hsc
  obtain ⟨e, he⟩ := ChartIsoExists.iso_exists r g hW hg Vm ch hch u hu
  refine ⟨e.hom ≫ specMapOfRingHom₂ (TorsionFreeQuotientSurjection.chMap (R := R) σ t), ?_, ?_⟩
  · haveI := IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom (TorsionFreeQuotientSurjection.chMap (R := R) σ t))
      (TorsionFreeQuotientSurjection.psi_surj σ t)
    infer_instance
  · have hp := TorsionFreeQuotientSurjection.psi_comp (R := R) σ t
    rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    erw [hp]
    exact he
end cex
section pts
variable {O : Type} [CommRing O] {R : Type} [CommRing R] [Algebra O R] {k : ℕ} (s : Fin k → R) (t : O)

theorem asIdeal_specMap_eq_comap {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (p : Sp B) :
    ((specMapOfRingHom₂ φ) p).asIdeal = p.asIdeal.comap φ := by
  rfl

theorem pt_eq {U : SmallScheme₂} (c : U ⟶ Sp (NaiveChartFamily R s t)) (b : U ⟶ Sp R) (hc : c ≫ specMapOfRingHom₂ (algebraMap R _) = b)
    (p : Sp (NaiveChartFamily R s t)) (y : U) (hy : b y = specMapOfRingHom₂ (algebraMap R _) p)
    (ht : algebraMap O R t ∉ (specMapOfRingHom₂ (algebraMap R (NaiveChartFamily R s t)) p).asIdeal) : c y = p := by
  have hpP : p.asIdeal.IsPrime := (show PrimeSpectrum (NaiveChartFamily R s t) from p).isPrime
  have h1 : specMapOfRingHom₂ (algebraMap R (NaiveChartFamily R s t)) (c y) = b y := by rw [← hc]; rfl
  rw [hy] at h1
  have hi : ∀ i, NaiveChartRingTower.inc s t (s i) ∉ p.asIdeal := by
    intro i hi
    apply ht
    rw [asIdeal_specMap_eq_comap]
    show NaiveChartRingTower.inc s t (algebraMap O R t) ∈ p.asIdeal
    rw [← NaiveChartRingTower.gen_rel]
    exact p.asIdeal.mul_mem_right _ hi
  have hs : (∏ j, s j) ∉ p.asIdeal.comap (NaiveChartRingTower.inc s t) := by
    intro hm
    rw [Ideal.mem_comap, map_prod] at hm
    obtain ⟨i, -, hi'⟩ := Ideal.IsPrime.prod_mem_iff.1 hm
    exact hi i hi'
  let q : PrimeSpectrum (NaiveChartFamily R s t) := c y
  have h2 : q.asIdeal.comap (NaiveChartRingTower.inc s t) = p.asIdeal.comap (NaiveChartRingTower.inc s t) :=
    congrArg PrimeSpectrum.asIdeal h1
  have := q.isPrime
  have h3 := DenominatorPrime.prime_eq s t q.asIdeal p.asIdeal h2 (by rw [h2]; exact hs)
  show q = p
  exact PrimeSpectrum.ext h3
end pts
end ChartPointEq
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace GenericFibreNonvanishing
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
theorem gen_ne (B : IntegralModel₂ O K) (z : B.M) (hz : z ∉ B.sp) (t' : O) (ht : t' ≠ 0) : t' ∉ (B.f z).asIdeal := by
  haveI := (inferInstance : Trait O K).fr
  have hz' : z ∈ Set.range B.g := by
    by_contra h; exact hz h
  obtain ⟨w, rfl⟩ := hz'
  have e : B.f (B.g w) = (specMapOfRingHom₂ (algebraMap O K)) (B.fG w) := by
    change (B.g ≫ B.f) w = (B.fG ≫ specMapOfRingHom₂ (algebraMap O K)) w
    rw [B.sq.w]
  rw [e, ChartPointEq.asIdeal_specMap_eq_comap, Ideal.mem_comap]
  intro hm
  have hp : (B.fG w).asIdeal.IsPrime := (show PrimeSpectrum K from B.fG w).isPrime
  rw [Ideal.eq_bot_of_prime (B.fG w).asIdeal, Ideal.mem_bot] at hm
  exact ht (IsFractionRing.injective O K (by rw [hm, map_zero]))
end GenericFibreNonvanishing
variable (Λ : Type) [CommRing Λ] (l : ℕ)
variable {Λ l}
theorem kzH (hM : ModelProperties Λ l) (hO : ModificationOverProperties Λ l) : KzH Λ l := by
  intro O K _ _ _ _ _ hl hL ν A J Δ S d μ s s₀ hc hsp hF hYY ht hpt tw N hN W hW hWY a hWa t σ ht0 htv hσ hY hch R _ g hg x
  letI := AffineMapRingHom.specMapAlgebra g μ.B.f
  classical
  letI hfin : Fintype {j // j ∈ S ∧ d j ≠ 0} :=
    Fintype.ofFinset (S.filter fun j => d j ≠ 0) (fun j => by rw [Finset.mem_filter]; exact Iff.rfl)
  have hg' := AffineMapRingHom.hg_of g W hg
  obtain ⟨h1, h2, h3, h4⟩ := affine_chart_clauses hM hO naiveChartIsoOverBasicOpen_holds hl hL ν A J Δ S d μ s s₀ hpt tw N hN W hW hWY a hWa t σ ht0 htv hσ hY
    hch R g hg x (Fintype.card {j // j ∈ S ∧ d j ≠ 0}) (Fintype.equivFin _).symm
  refine ⟨AffineMapRingHom.specMapAlgebra g μ.B.f, Fintype.card {j // j ∈ S ∧ d j ≠ 0},
    fun i => AffineMapRingHom.gR g hg' (σ ((Fintype.equivFin {j // j ∈ S ∧ d j ≠ 0}).symm i).1), h1, h2, h3,
    fun m t' ht' hv hd => ⟨(h4 m t' ht' hv hd).1, (h4 m t' ht' hv hd).2, ?_⟩⟩
  obtain ⟨Vm, ch, hiso, hVW, hcomm, hiff, hgen⟩ := hch m t' ht' hv hd _ (Fintype.equivFin {j // j ∈ S ∧ d j ≠ 0}).symm
  letI := TorsionFreeQuotientAlgebra.modelOpenAlgebra μ.B W
  haveI := hiso
  have hB := ((hM O K hl hL).1 (tw.μs m).B).2.2.2.2.2.2.2.2
  have hu := ChartRangeOpen.range_eq_preimage_chart tw m hB hN s s₀ W hWY Vm hVW hiff hgen g hg x
  obtain ⟨c, hcl, hcc⟩ := ChartPointEq.c_exists (tw.os m).r g hW hg' (SpecMapChartAlgebra.alg_comp μ.B hW g hg')
    (fun i => σ ((Fintype.equivFin {j // j ∈ S ∧ d j ≠ 0}).symm i).1) t' Vm ch hcomm (x.u m) hu
  refine ⟨c, hcl, hcc, ?_⟩
  intro p hp
  have hz : g (specMapOfRingHom₂ (algebraMap R _) p) ∉ μ.B.sp := hp
  have hz0 : specMapOfRingHom₂ (algebraMap R _) p ∈ Set.range x.u₀ := by
    rw [x.rg₀]; exact hsp hz
  obtain ⟨w, hw⟩ := hz0
  have hw' : w ∈ (x.u₀ ≫ g) ⁻¹' μ.B.spᶜ := by
    show g (x.u₀ w) ∈ μ.B.spᶜ
    rw [hw]; exact hz
  obtain ⟨v, hv'⟩ := (h4 m t' ht' hv hd).2 hw'
  refine ⟨x.i m v, ChartPointEq.pt_eq _ t' c (x.a m) hcc p (x.i m v) ?_ ?_⟩
  · show (x.i m ≫ x.a m) v = _
    rw [x.wi]
    show x.u₀ (x.q m v) = _
    rw [hv', hw]
  · intro hm
    apply GenericFibreNonvanishing.gen_ne μ.B _ hz t' ht'
    have e : μ.B.f (g (specMapOfRingHom₂ (algebraMap R _) p)) = specMapOfRingHom₂ (algebraMap O R) (specMapOfRingHom₂ (algebraMap R _) p) := by
      change (g ≫ μ.B.f) _ = _
      rw [h1]
    rw [e]
    exact hm
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
structure PieceWithProEtaleTest (B : IntegralModel₂ O K) {T : SmallScheme₂} (g : T ⟶ B.M) where
  B' : IntegralModel₂ O K
  r : B'.M ⟶ B.M
  d : B'.G ⟶ B.G
  [iso : IsIso d]
  w : d ≫ B.g = B'.g ≫ r
  hsp : ∀ x, r x ∈ B.sp ↔ x ∈ B'.sp
  p : TruncationPiece B'.M
  [qs : IsQuasiCompactSeparated (p.Y : SmallScheme₂)]
  hT : p.t.T = Set.univ
  hT' : p.t.T' = B'.sp
  P : SmallScheme₂
  a : P ⟶ B'.M
  ha : IsProEt a
  hF : ∀ t, a t ∉ p.F
  U : SmallScheme₂
  u : U ⟶ P
  v : U ⟶ p.Y
  sq : IsPullback v u p.Y.ι a
  b : U ⟶ T
  hb : b ≫ g = v ≫ p.Y.ι ≫ r
attribute [instance] PieceWithProEtaleTest.iso PieceWithProEtaleTest.qs
namespace PieceWithProEtaleTest
variable {B : IntegralModel₂ O K} {T : SmallScheme₂} {g : T ⟶ B.M} (x : PieceWithProEtaleTest B g)
theorem le : x.p.t.ClosedPairMapsTo x.r (genericFibrePair B) :=
  ⟨fun _ _ => trivial, fun y hy => (x.hsp y).2 (x.hT' ▸ hy)⟩
variable (Λ)
def om : DerivedArrowOver (x.p.Y.ι ≫ x.r) 0 (x.p.inn (x.B'.Ψ Λ)) (B.GenericExtensionByZero Λ) :=
  (DerivedArrowOver.cartesianArrow x.p.Y.ι (LocalisedObject x.p.t (x.B'.Ψ Λ))).comp (lo x.le (psi Λ x.r x.d x.w)) (x.p.Y.ι ≫ x.r) 0
def θ (n : ℤ) := cohomologyMapOfSquare (x.p.res (x.B'.Ψ Λ)) x.v x.a x.u x.sq.w.symm n n (zero_add n)
def ω (n : ℤ) := cohomologyMapOfSquare (x.om Λ) x.v (x.b ≫ g) (𝟙 _) (by rw [Category.id_comp, x.hb]) n n (zero_add n)
def κ (n : ℤ) := cohomologyMapOfSquare (DerivedArrowOver.cartesianArrow g (B.GenericExtensionByZero Λ)) x.b (x.b ≫ g) (𝟙 _) (Category.id_comp _) n n (zero_add n)
variable {Λ} (hU : SquareMapLaws Λ) (hP : PieceCalculus Λ) (hA : NearbyCycleTower.NearbyCycleProperties Λ O K) (hB : ∀ C : IntegralModel₂ O K, Bdd (C.Ψ Λ))
include hU hP hB in
theorem θ_bij (n : ℤ) : Function.Bijective (x.θ Λ n) :=
  SquareMapBijective.theta_bij hU hP x.p (hB _) x.a x.ha x.hF x.u x.v x.sq n
include hA in
theorem ω_bij (n : ℤ) : Function.Bijective (x.ω Λ n) :=
  SquareMapBijective.cohomologyMapOfSquare_bijective_of_cartesian _ ((DerivedArrowOver.cart_isCartesianOfDegree _ _).comp (NearbyCyclesCartesian.genericFibre_arrow_isCartesianOfDegree hA x.r x.d x.w x.hsp x.p.t x.hT x.hT' x.le) _ _) _ _ _ n
theorem κ_bij (n : ℤ) : Function.Bijective (x.κ Λ n) := SquareMapBijective.cohomologyMapOfSquare_bijective_of_cartesian _ (DerivedArrowOver.cart_isCartesianOfDegree _ _) _ _ _ n
def e (n : ℤ) : PullbackHypercohomologyAlong (x.p.ob (x.B'.Ψ Λ)) x.a n ≃ₗ[Λ] PullbackHypercohomologyAlong ((derivedEtalePullback Λ g).obj (B.GenericExtensionByZero Λ)) x.b n :=
  (LinearEquiv.ofBijective _ (x.θ_bij hU hP hB n)).trans
    ((LinearEquiv.ofBijective _ (x.ω_bij hA n)).symm.trans (LinearEquiv.ofBijective _ (x.κ_bij (Λ := Λ) n)))
theorem e_eq (n : ℤ) (y) (c) (h : x.θ Λ n y = x.ω Λ n c) : x.e hU hP hA hB n y = x.κ Λ n c := by
  have : (LinearEquiv.ofBijective _ (x.ω_bij hA n)).symm (x.θ Λ n y) = c := by
    rw [h]; exact (LinearEquiv.ofBijective _ (x.ω_bij hA n)).symm_apply_apply c
  exact congrArg (x.κ Λ n) this
include hU in
theorem res_eq {X T' T'' : SmallScheme₂} (L : D Λ X) (ξ : T'' ⟶ T') (a : T' ⟶ X) (a' : T'' ⟶ X) (h : ξ ≫ a = a') (n : ℤ) (y : PullbackHypercohomologyAlong L a n) :
    y.res ξ a' h = cohomologyMapOfSquare (DerivedArrowOver.id L) a' a ξ (h.trans (Category.comp_id _).symm) n n (zero_add n) y := by
  have := hU.spec (DerivedArrowOver.id L) a' a ξ (h.trans (Category.comp_id _).symm) (DerivedArrowOver.tr L ξ a a' h) (by
    have e1 := DerivedArrowOver.tr_comp_cart_eq_cart L ξ a a' h
    have e2 := DerivedArrowOver.comp_id (DerivedArrowOver.cartesianArrow a' L)
    have key : ∀ (f : T'' ⟶ X) (hf : f = a') (h₁ : ξ ≫ a = f) (h₂ : a' ≫ 𝟙 X = f),
        (DerivedArrowOver.tr L ξ a a' h).comp (DerivedArrowOver.cartesianArrow a L) f 0 h₁ = (DerivedArrowOver.cartesianArrow a' L).comp (DerivedArrowOver.id L) f 0 h₂ := by
      rintro _ rfl _ _; exact e1.trans e2.symm
    exact key _ (Category.comp_id _) _ _) n n (zero_add n)
  rw [this]; rfl
theorem nat (x' : PieceWithProEtaleTest B g) (s : x'.B'.M ⟶ x.B'.M) (hs : s ≫ x.r = x'.r) (φ : DerivedArrowOver s 0 (x'.B'.Ψ Λ) (x.B'.Ψ Λ))
    (hφ : φ.comp (psi Λ x.r x.d x.w) x'.r 0 hs = psi Λ x'.r x'.d x'.w) (hle : x'.p.TruncationPieceLeOver s x.p) (ht : x'.p.t.ClosedPairMapsTo s x.p.t)
    (w : (x'.p.Y : SmallScheme₂) ⟶ x.p.Y) (hw : w ≫ x.p.Y.ι = x'.p.Y.ι ≫ s) (ζ : x'.P ⟶ x.P) (hζ : ζ ≫ x.a = x'.a ≫ s)
    (ξ : x'.U ⟶ x.U) (hξ : ξ ≫ x.u = x'.u ≫ ζ) (hb : ξ ≫ x.b = x'.b) (n : ℤ) (y) :
    x'.e hU hP hA hB n (cohomologyMapOfSquare (TruncationPiece.lo x'.p x.p φ) x'.a x.a ζ hζ n n (zero_add n) y) =
      (x.e hU hP hA hB n y).res ξ x'.b hb := by
  obtain ⟨c, hc⟩ := (x.ω_bij hA n).2 (x.θ Λ n y)
  obtain ⟨a, h1, h2⟩ := loSq hP φ hle (hB _) (hB _) w hw ht
  have hv : ξ ≫ x.v = x'.v ≫ w := by
    rw [← cancel_mono x.p.Y.ι, Category.assoc, Category.assoc, hw, x.sq.w, ← Category.assoc, hξ, Category.assoc, hζ,
      ← Category.assoc, ← x'.sq.w, Category.assoc]
  have hbg : ξ ≫ x.b ≫ g = x'.b ≫ g := by rw [← Category.assoc, hb]
  have k1 : (ξ ≫ x.u) ≫ x.a = x'.v ≫ x'.p.Y.ι ≫ s := by
    rw [hξ, Category.assoc, hζ, ← Category.assoc, ← x'.sq.w, Category.assoc]
  have k2 : ξ ≫ x.b ≫ g = x'.v ≫ x'.p.Y.ι ≫ x'.r := by rw [hbg, x'.hb]
  have k3 : w ≫ x.p.Y.ι ≫ x.r = x'.p.Y.ι ≫ x'.r := by rw [← Category.assoc, hw, Category.assoc, hs]
  have o1 : a.comp (x.om Λ) (x'.p.Y.ι ≫ x'.r) 0 k3 = x'.om Λ := by
    have A := localisedArrowFunctoriality_full (Λ := Λ)
    refine (DerivedArrowOver.comp_assoc a (DerivedArrowOver.cartesianArrow x.p.Y.ι (LocalisedObject x.p.t (x.B'.Ψ Λ))) (lo x.le (psi Λ x.r x.d x.w)) hw rfl
      (by rw [Category.assoc, hs]) (add_zero 0) (add_zero 0) (add_zero 0)).symm.trans ?_
    refine (congrArg (fun z => DerivedArrowOver.comp z (lo x.le (psi Λ x.r x.d x.w)) (x'.p.Y.ι ≫ x'.r) 0
      (by rw [Category.assoc, hs])) h1).trans ?_
    refine (DerivedArrowOver.comp_assoc _ (lo ht φ) (lo x.le (psi Λ x.r x.d x.w)) rfl hs (by rw [Category.assoc, hs]) (add_zero 0)
      (add_zero 0) (add_zero 0)).trans ?_
    refine congrArg (fun z => DerivedArrowOver.comp (DerivedArrowOver.cartesianArrow x'.p.Y.ι (LocalisedObject x'.p.t (x'.B'.Ψ Λ))) z (x'.p.Y.ι ≫ x'.r) 0) ?_
    exact (A.1 x'.r hs ht x.le x'.le (m := 0) (m' := 0) φ _).trans (congrArg (lo x'.le) hφ)
  rw [x.e_eq hU hP hA hB n y c hc.symm, x'.e_eq hU hP hA hB n _ (c.res ξ (x'.b ≫ g) hbg)]
  · rw [res_eq hU, res_eq hU]
    unfold κ
    rw [hU.comp (Category.comp_id g) (add_zero 0) (DerivedArrowOver.cartesianArrow g (B.GenericExtensionByZero Λ)) (DerivedArrowOver.id _) x'.b (x'.b ≫ g) (x.b ≫ g) (𝟙 _) ξ ξ _ _
        hbg (Category.id_comp _) n n n (zero_add n) (zero_add n) (zero_add n),
      hU.comp (Category.id_comp g) (add_zero 0) (DerivedArrowOver.id _) (DerivedArrowOver.cartesianArrow g (B.GenericExtensionByZero Λ)) x'.b x.b (x.b ≫ g) ξ (𝟙 _) ξ _ _
        hbg (Category.comp_id _) n n n (zero_add n) (zero_add n) (zero_add n), DerivedArrowOver.comp_id, DerivedArrowOver.id_comp]
  · have t1 := hU.comp rfl (add_zero 0) (x'.p.res (x'.B'.Ψ Λ)) (TruncationPiece.lo x'.p x.p φ) x'.v x'.a x.a x'.u ζ (ξ ≫ x.u)
      x'.sq.w.symm hζ k1 hξ.symm n n n (zero_add n) (zero_add n) (zero_add n) y
    have t2 := hU.comp hw (add_zero 0) a (x.p.res (x.B'.Ψ Λ)) x'.v x.v x.a ξ x.u (ξ ≫ x.u)
      hv x.sq.w.symm k1 rfl n n n (zero_add n) (zero_add n) (zero_add n) y
    have t3 := hU.comp k3 (add_zero 0) a (x.om Λ) x'.v x.v (x.b ≫ g) ξ (𝟙 _) ξ
      hv (by rw [Category.id_comp, x.hb]) k2 (Category.comp_id _) n n n (zero_add n) (zero_add n) (zero_add n) c
    have t4 := hU.comp (Category.comp_id _) (add_zero 0) (x'.om Λ) (DerivedArrowOver.id (B.GenericExtensionByZero Λ)) x'.v (x'.b ≫ g) (x.b ≫ g) (𝟙 _) ξ ξ
      (by rw [Category.id_comp, x'.hb]) (hbg.trans (Category.comp_id _).symm) k2 (Category.id_comp _) n n n (zero_add n)
      (zero_add n) (zero_add n) c
    rw [DerivedArrowOver.comp_id] at t4
    rw [o1] at t3
    rw [h2] at t1
    rw [res_eq hU]
    exact t1.trans (t2.symm.trans ((congrArg _ hc.symm).trans (t3.trans t4.symm)))
end PieceWithProEtaleTest
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
namespace TorsionFreeChart
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
  {ν : TraitValuation O} {A : IntegralModel₂ O K} {J : Type} {Δ : DegreeFunctions ν A J} {S : Finset J} {d : J → ℚ} {μ : ModelModification Λ A}
theorem nonempty_schemes_over_piece_opens (tw : ModificationTower ν Δ S d μ) {N : ∀ m, Set (tw.μs m).B.M} (hN : tw.IsLowDegreeLocus N) (s s₀ : TruncationPiece μ.B.M)
    (hF : s₀.F = s.F) (hYY : s₀.Y ≤ s.Y) (hsy : tw.SystemArrowsExist (tw.Q hN s genericFibrePair) (s₀.wt (genericFibrePair _))) {T : SmallScheme₂}
    (g : T ⟶ μ.B.M) : Nonempty (tw.OpenTowerSchemes (fun m => (tw.Q hN s genericFibrePair m).Y) s₀.Y g) := by
  have hY : ∀ m (y : (tw.μs m).B.M), y ∈ (tw.Q hN s genericFibrePair m).Y → (tw.os m).r y ∈ s.Y := fun m y hy => hy.1
  have hnF : ∀ z : μ.B.M, z ∈ s.Y → z ∉ s.F := fun z hz hzF => Set.disjoint_left.1 s.dj hzF hz
  have h1 : ∀ m (z : ↥(pullback (tw.os m).r g)), g (pullback.snd (tw.os m).r g z) ∈ s₀.Y →
      pullback.fst (tw.os m).r g z ∈ (tw.Q hN s genericFibrePair m).Y := by
    intro m z hz
    have e : (tw.os m).r (pullback.fst (tw.os m).r g z) = g (pullback.snd (tw.os m).r g z) := by
      rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
    have hy : pullback.fst (tw.os m).r g z ∈ ((s₀.wt (genericFibrePair _)).pre (tw.os m).r).Y := by
      show (tw.os m).r _ ∈ s₀.Y
      rw [e]; exact hz
    refine ((hsy.2 m (pullback.fst (tw.os m).r g z)).2 hy ?_).1
    show (tw.os m).r (pullback.fst (tw.os m).r g z) ∉ s.F
    rw [e]; exact hnF _ (hYY hz)
  have h2 : ∀ m m' (h : m ≤ m') (y : (tw.μs m').B.M), y ∈ (tw.Q hN s genericFibrePair m').Y →
      (tw.st m m' h).r y ∈ (tw.Q hN s genericFibrePair m).Y := by
    intro m m' h y hy
    refine ((hsy.1 m m' h y).2 hy ?_).1
    show (tw.os m).r ((tw.st m m' h).r y) ∉ s.F
    rw [← Scheme.Hom.comp_apply, tw.st_r]
    exact hnF _ (hY m' y hy)
  let V : ∀ m, (pullback (tw.os m).r g).Opens := fun m => pullback.fst (tw.os m).r g ⁻¹ᵁ (tw.Q hN s genericFibrePair m).Y
  let V₀ : T.Opens := g ⁻¹ᵁ s₀.Y
  have hsub : ∀ m, Set.range (pullback.fst (pullback.snd (tw.os m).r g) V₀.ι) ⊆ Set.range (V m).ι := by
    rintro m _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    refine h1 m _ ?_
    have : pullback.snd (tw.os m).r g (pullback.fst (pullback.snd (tw.os m).r g) V₀.ι z) =
        V₀.ι (pullback.snd (pullback.snd (tw.os m).r g) V₀.ι z) := by
      rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
    rw [this]
    exact (pullback.snd (pullback.snd (tw.os m).r g) V₀.ι z).2
  have hsubξ : ∀ m m' (h : m ≤ m'), Set.range ((V m').ι ≫ tw.ζ g m m' h) ⊆ Set.range (V m).ι := by
    rintro m m' h _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    show pullback.fst (tw.os m).r g (tw.ζ g m m' h ((V m').ι z)) ∈ (tw.Q hN s genericFibrePair m).Y
    rw [← Scheme.Hom.comp_apply, ModificationTower.ζ, pullback.lift_fst, Scheme.Hom.comp_apply]
    exact h2 m m' h _ (z.2)
  exact ⟨{
    U := fun m => V m
    u := fun m => (V m).ι
    rg := fun m => Scheme.Opens.range_ι _
    U₀ := V₀
    u₀ := V₀.ι
    rg₀ := Scheme.Opens.range_ι _
    U₁ := fun m => pullback (pullback.snd (tw.os m).r g) V₀.ι
    i := fun m => IsOpenImmersion.lift (V m).ι _ (hsub m)
    q := fun m => pullback.snd _ _
    sq := fun m => by
      rw [IsOpenImmersion.lift_fac]
      exact IsPullback.of_hasPullback _ _
    ξ := fun m m' h => IsOpenImmersion.lift (V m).ι _ (hsubξ m m' h)
    wξ := fun m m' h => IsOpenImmersion.lift_fac _ _ _ }⟩
end TorsionFreeChart
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
namespace TowerColimitCriterion
variable {Λ : Type} [CommRing Λ]
theorem rr {T A B C D' : SmallScheme₂} {L : D Λ T} {a : A ⟶ T} {n : ℤ} (y : PullbackHypercohomologyAlong L a n) (f : B ⟶ A) (b : B ⟶ T) (f' : D' ⟶ B)
    (g : C ⟶ A) (c : C ⟶ T) (g' : D' ⟶ C) (e : D' ⟶ T) (h₁ : f ≫ a = b) (h₂ : f' ≫ b = e) (h₃ : g ≫ a = c) (h₄ : g' ≫ c = e)
    (w : f' ≫ f = g' ≫ g) : (y.res f b h₁).res f' e h₂ = (y.res g c h₃).res g' e h₄ :=
  (PullbackHypercohomologyAlong.res_res y f b f' e h₁ h₂).trans ((PullbackHypercohomologyAlong.res_congr y e w _).trans (PullbackHypercohomologyAlong.res_res y g c g' e h₃ h₄).symm)
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
  {ν : TraitValuation O} {A : IntegralModel₂ O K} {J : Type} {Δ : DegreeFunctions ν A J} {S : Finset J} {d : J → ℚ} {μ : ModelModification Λ A} {tw : ModificationTower ν Δ S d μ}
  {Y : ∀ m, (tw.μs m).B.M.Opens} {Y₀ : μ.B.M.Opens} {T : SmallScheme₂} {g : T ⟶ μ.B.M} (x : tw.OpenTowerSchemes Y Y₀ g)
theorem ζ_comp {m m' m'' : ℕ} (h : m ≤ m') (h' : m' ≤ m'') : tw.ζ g m' m'' h' ≫ tw.ζ g m m' h = tw.ζ g m m'' (h.trans h') := by
  apply pullback.hom_ext
  · simp only [ModificationTower.ζ, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, tw.st_comp]
  · simp only [ModificationTower.ζ, Category.assoc, pullback.lift_snd]
theorem ξ_comp {m m' m'' : ℕ} (h : m ≤ m') (h' : m' ≤ m'') : x.ξ m' m'' h' ≫ x.ξ m m' h = x.ξ m m'' (h.trans h') := by
  rw [← cancel_mono (x.u m), Category.assoc, x.wξ, ← Category.assoc, x.wξ, Category.assoc, ζ_comp, x.wξ]
theorem η_ex {m m' : ℕ} (h : m ≤ m') : ∃ η : x.U₁ m' ⟶ x.U₁ m, η ≫ x.i m = x.i m' ≫ x.ξ m m' h ∧ η ≫ x.q m = x.q m' := by
  have w : (x.i m' ≫ x.ξ m m' h ≫ x.u m) ≫ pullback.snd (tw.os m).r g = x.q m' ≫ x.u₀ := by
    rw [← x.wi m', ← x.wa m m' h]; simp only [Category.assoc]
  refine ⟨(x.sq m).lift _ _ w, ?_, (x.sq m).lift_snd _ _ _⟩
  rw [← cancel_mono (x.u m), Category.assoc, (x.sq m).lift_fst, Category.assoc]
theorem preimage_range_subset_range (m : ℕ) : x.a m ⁻¹' Set.range x.u₀ ⊆ Set.range (x.i m) := by
  intro z hz
  have : x.u m z ∈ Set.range (pullback.fst (pullback.snd (tw.os m).r g) x.u₀) := by
    rw [Scheme.Pullback.range_fst]
    simpa [ModificationTower.OpenTowerSchemes.a] using hz
  obtain ⟨t, ht⟩ := this
  refine ⟨(x.sq m).isoPullback.inv t, (x.u m).isOpenEmbedding.injective ?_⟩
  rw [← ht, ← (x.sq m).isoPullback_inv_fst]
  simp only [Scheme.Hom.comp_apply]
theorem colimit_condition_of_restriction_vanishing (hKL : KzL Λ) (L : D Λ T) (Z : Set T) (hZ : VanOn L Z) (m₀ : ℕ) (V : ℕ → SmallScheme₂) (b : ∀ j, V j ⟶ T)
    (hs : ∀ j, IsSeparated (b j)) (V₀ : SmallScheme₂) (b₀ : V₀ ⟶ T) (e₀ : x.U₀ ≅ V₀) (he₀ : e₀.hom ≫ b₀ = x.u₀) (lam : ∀ j, V₀ ⟶ V j)
    (wl : ∀ j, lam j ≫ b j = b₀) (c : ∀ j, x.U (m₀ + j) ⟶ V j) (hc : ∀ j, IsClosedImmersion (c j))
    (wc : ∀ j, c j ≫ b j = x.a (m₀ + j)) (rc : ∀ j, b j ⁻¹' Zᶜ ⊆ Set.range (c j))
    (hq : ∀ j, IsClosedImmersion (x.q (m₀ + j))) (rq : ∀ j, x.u₀ ⁻¹' Zᶜ ⊆ Set.range (x.q (m₀ + j)))
    (r₀ : Zᶜ ⊆ Set.range x.u₀)
    (ext : ∀ j ⦃G : SmallScheme₂⦄ (f₁ f₂ : G ⟶ V j) (w : G ⟶ V₀), f₁ ≫ b j = w ≫ b₀ → f₂ ≫ b j = w ≫ b₀ → f₁ = f₂)
    (k1 : ∀ n (z : PullbackHypercohomologyAlong L b₀ n), ∃ j, ∃ y : PullbackHypercohomologyAlong L (b j) n, y.res (lam j) b₀ (wl j) = z)
    (k2 : ∀ n j (y : PullbackHypercohomologyAlong L (b j) n), y.res (lam j) b₀ (wl j) = 0 → ∃ j', j ≤ j' ∧ ∃ (τ : V j' ⟶ V j) (w : τ ≫ b j = b j'),
      y.res τ (b j') w = 0) : x.RestrictionColimit L := by
  have wq : ∀ m, (x.q m ≫ e₀.hom) ≫ b₀ = x.q m ≫ x.u₀ := fun m => by rw [Category.assoc, he₀]
  have h1 : ∀ j, x.i (m₀ + j) ≫ c j = (x.q (m₀ + j) ≫ e₀.hom) ≫ lam j := fun j =>
    ext j _ _ (x.q (m₀ + j) ≫ e₀.hom) (by rw [Category.assoc, wc, x.wi, wq]) (by rw [Category.assoc, wl])
  have hi : e₀.inv ≫ x.u₀ = b₀ := by rw [← he₀, Iso.inv_hom_id_assoc]
  intro n
  refine ⟨fun z => ?_, fun m y hy => ?_⟩
  · obtain ⟨j, y, hy⟩ := k1 n (z.res e₀.inv b₀ hi)
    refine ⟨m₀ + j, y.res (c j) _ (wc j), ?_⟩
    refine (rr y (c j) _ _ (lam j) b₀ (x.q (m₀ + j) ≫ e₀.hom) _ (wc j) (x.wi _) (wl j) (wq _) (h1 j)).trans ?_
    rw [hy]
    refine (PullbackHypercohomologyAlong.res_res z e₀.inv b₀ _ _ hi (wq _)).trans (PullbackHypercohomologyAlong.res_congr z _ ?_ _)
    rw [Category.assoc, e₀.hom_inv_id, Category.comp_id]
  · have hm : m ≤ m₀ + m := Nat.le_add_left _ _
    obtain ⟨η, hη, hη'⟩ := η_ex x hm
    have := hc m
    have := hq m
    obtain ⟨y', hy'⟩ := ((hKL L Z hZ).1 (c m) (b m) _ (wc m) (rc m) n).2 (y.res (x.ξ m _ hm) _ (x.wa m _ hm))
    have z1 : (y.res (x.ξ m _ hm) _ (x.wa m _ hm)).res (x.i (m₀ + m)) _ (x.wi _) = 0 := by
      refine (rr y _ _ _ (x.i m) (x.q m ≫ x.u₀) η _ (x.wa m _ hm) (x.wi _) (x.wi m)
        (by rw [← Category.assoc, hη']) hη.symm).trans ?_
      rw [hy, PullbackHypercohomologyAlong.res_zero]
    have z2 : ((y'.res (lam m) b₀ (wl m)).res e₀.hom x.u₀ he₀).res (x.q (m₀ + m)) _ rfl = 0 := by
      refine (PullbackHypercohomologyAlong.res_res _ e₀.hom x.u₀ _ _ he₀ rfl).trans ?_
      refine (rr y' (c m) _ _ (lam m) b₀ (x.q (m₀ + m) ≫ e₀.hom) _ (wc m) (x.wi _) (wl m) (wq _) (h1 m)).symm.trans ?_
      exact (congrArg (fun t => PullbackHypercohomologyAlong.res t (x.i (m₀ + m)) _ (x.wi _)) hy').trans z1
    have z3 : (y'.res (lam m) b₀ (wl m)).res e₀.hom x.u₀ he₀ = 0 :=
      ((hKL L Z hZ).1 (x.q (m₀ + m)) x.u₀ _ rfl (rq m) n).1 (z2.trans (PullbackHypercohomologyAlong.res_zero _ _ rfl).symm)
    have z4 : y'.res (lam m) b₀ (wl m) = 0 :=
      ((hKL L Z hZ).1 e₀.hom b₀ _ he₀ (fun t _ => e₀.hom.surjective t) n).1 (z3.trans (PullbackHypercohomologyAlong.res_zero _ _ he₀).symm)
    obtain ⟨j, hj, τ, wτ, hτ⟩ := k2 n m y' z4
    have hj' : m₀ + m ≤ m₀ + j := Nat.add_le_add_left hj _
    refine ⟨m₀ + j, hm.trans hj', ?_⟩
    have := hs m
    have w1 : (x.ξ _ _ hj' ≫ c m) ≫ b m = x.a (m₀ + j) := by rw [Category.assoc, wc, x.wa]
    have w2 : (c j ≫ τ) ≫ b m = x.a (m₀ + j) := by rw [Category.assoc, wτ, wc]
    have e1 := (hKL L Z hZ).2 (x.ξ _ _ hj' ≫ c m) (c j ≫ τ) (b m) _ w1 w2 (x.i (m₀ + j))
      (ext m _ _ (x.q (m₀ + j) ≫ e₀.hom) (by rw [Category.assoc, w1, x.wi, wq]) (by rw [Category.assoc, w2, x.wi, wq]))
      (fun t ht => preimage_range_subset_range x _ (r₀ ht)) n y'
    refine (PullbackHypercohomologyAlong.res_congr y _ (ξ_comp x hm hj').symm _).trans ?_
    refine (PullbackHypercohomologyAlong.res_res y _ _ _ _ (x.wa m _ hm) (x.wa _ _ hj')).symm.trans ?_
    refine (congrArg (fun t => PullbackHypercohomologyAlong.res t (x.ξ _ _ hj') _ (x.wa _ _ hj')) hy'.symm).trans ?_
    refine (PullbackHypercohomologyAlong.res_res y' _ _ _ _ (wc m) (x.wa _ _ hj')).trans (e1.trans ?_)
    refine (PullbackHypercohomologyAlong.res_res y' τ (b j) (c j) _ wτ (wc j)).symm.trans ?_
    rw [hτ, PullbackHypercohomologyAlong.res_zero]
end TowerColimitCriterion
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace ExistsLevelSequence
variable {O : Type} [CommRing O] {R : Type} [CommRing R] [Algebra O R] {k : ℕ} (s : Fin k → R)
theorem unit_away (i : Fin k) : IsUnit (algebraMap R (Localization.Away (∏ j, s j)) (s i)) :=
  isUnit_of_dvd_unit (map_dvd _ (Finset.dvd_prod_of_mem s (Finset.mem_univ i)))
    (IsLocalization.Away.algebraMap_isUnit _)
def naiveChartToLocalization (t : O) : NaiveChartFamily R s t →+* Localization.Away (∏ j, s j) :=
  Ideal.Quotient.lift _ (MvPolynomial.eval₂Hom (algebraMap R _)
    fun i => (((unit_away s i).unit⁻¹ : (Localization.Away (∏ j, s j))ˣ) : Localization.Away (∏ j, s j)) *
      algebraMap R _ (algebraMap O R t)) (by
    intro a ha
    have hle : Ideal.span (Set.range fun j => MvPolynomial.C (s j) * MvPolynomial.X j -
        MvPolynomial.C (algebraMap O R t)) ≤ RingHom.ker (MvPolynomial.eval₂Hom (algebraMap R (Localization.Away (∏ j, s j)))
        fun i => (((unit_away s i).unit⁻¹ : (Localization.Away (∏ j, s j))ˣ) : Localization.Away (∏ j, s j)) *
          algebraMap R _ (algebraMap O R t)) := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_mul, MvPolynomial.eval₂Hom_C,
        MvPolynomial.eval₂Hom_X']
      rw [← mul_assoc, IsUnit.mul_val_inv, one_mul, sub_self]
    exact hle ha)
theorem naiveChartToLocalization_comp_algebraMap (t : O) : (naiveChartToLocalization s t).comp (algebraMap R (NaiveChartFamily R s t)) = algebraMap R _ := by
  ext r
  change naiveChartToLocalization s t (Ideal.Quotient.mk _ (MvPolynomial.C r)) = _
  exact MvPolynomial.eval₂_C _ _ _
def naiveChartTransition (t₁ t₂ c : O) (h : t₁ = c * t₂) : NaiveChartFamily R s t₁ →+* NaiveChartFamily R s t₂ :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (MvPolynomial.eval₂Hom MvPolynomial.C
    fun i => MvPolynomial.C (algebraMap O R c) * MvPolynomial.X i)) (by
    intro a ha
    have hle : Ideal.span (Set.range fun j => MvPolynomial.C (s j) * MvPolynomial.X j -
        MvPolynomial.C (algebraMap O R t₁)) ≤ RingHom.ker ((Ideal.Quotient.mk (Ideal.span (Set.range fun j =>
          MvPolynomial.C (s j) * MvPolynomial.X j - MvPolynomial.C (algebraMap O R t₂)))).comp
        (MvPolynomial.eval₂Hom MvPolynomial.C fun i => MvPolynomial.C (algebraMap O R c) * MvPolynomial.X i)) := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      have e : MvPolynomial.eval₂Hom MvPolynomial.C (fun i => MvPolynomial.C (algebraMap O R c) * MvPolynomial.X i)
          (MvPolynomial.C (s i) * MvPolynomial.X i - MvPolynomial.C (algebraMap O R t₁)) =
          MvPolynomial.C (algebraMap O R c) *
          (MvPolynomial.C (s i) * MvPolynomial.X i - MvPolynomial.C (algebraMap O R t₂)) := by
        simp only [map_sub, map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X']
        rw [h, map_mul, map_mul]; ring
      rw [e]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
    exact hle ha)
theorem naiveChartTransition_comp_algebraMap (t₁ t₂ c : O) (h : t₁ = c * t₂) :
    (naiveChartTransition s t₁ t₂ c h).comp (algebraMap R (NaiveChartFamily R s t₁)) = algebraMap R _ := by
  ext r
  change naiveChartTransition s t₁ t₂ c h (Ideal.Quotient.mk _ (MvPolynomial.C r)) = Ideal.Quotient.mk _ (MvPolynomial.C r)
  exact congrArg (Ideal.Quotient.mk _) (MvPolynomial.eval₂_C _ _ _)
end ExistsLevelSequence
end NearbyCycles

namespace NearbyCycles
namespace ExistsLevelSequence
variable {O : Type} [CommRing O] {R : Type} [CommRing R] [Algebra O R] {k : ℕ} (s : Fin k → R)
theorem gam_comp {G : SmallScheme₂} {B A' : Type} [CommRing B] [CommRing A'] (f : G ⟶ Sp B) (φ : A' →+* B) :
    (Scheme.ΓSpecIso (.of A')).inv ≫ Scheme.Γ.map (f ≫ specMapOfRingHom₂ φ).op =
      CommRingCat.ofHom φ ≫ (Scheme.ΓSpecIso (.of B)).inv ≫ Scheme.Γ.map f.op := by
  have h := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ)
  calc _ = ((Scheme.ΓSpecIso (.of A')).inv ≫ (Spec.map (CommRingCat.ofHom φ)).appTop) ≫ Scheme.Γ.map f.op := rfl
    _ = (CommRingCat.ofHom φ ≫ (Scheme.ΓSpecIso (.of B)).inv) ≫ Scheme.Γ.map f.op := by rw [h]
    _ = _ := Category.assoc _ _ _
theorem hom_ext_away {t : O} {G : SmallScheme₂} (f₁ f₂ : G ⟶ Sp (NaiveChartFamily R s t)) (w : G ⟶ Sp (Localization.Away (∏ j, s j)))
    (h₁ : f₁ ≫ specMapOfRingHom₂ (algebraMap R (NaiveChartFamily R s t)) = w ≫ specMapOfRingHom₂ (algebraMap R _))
    (h₂ : f₂ ≫ specMapOfRingHom₂ (algebraMap R (NaiveChartFamily R s t)) = w ≫ specMapOfRingHom₂ (algebraMap R _)) : f₁ = f₂ := by
  have e₁ := congrArg (fun f => (Scheme.ΓSpecIso (.of R)).inv ≫ Scheme.Γ.map f.op) h₁
  have e₂ := congrArg (fun f => (Scheme.ΓSpecIso (.of R)).inv ≫ Scheme.Γ.map f.op) h₂
  simp only [gam_comp] at e₁ e₂
  apply ext_to_Spec
  set ψ₁ := (Scheme.ΓSpecIso (.of (NaiveChartFamily R s t))).inv ≫ Scheme.Γ.map f₁.op
  set ψ₂ := (Scheme.ΓSpecIso (.of (NaiveChartFamily R s t))).inv ≫ Scheme.Γ.map f₂.op
  set χ := (Scheme.ΓSpecIso (.of (Localization.Away (∏ j, s j)))).inv ≫ Scheme.Γ.map w.op
  have c₁ : ∀ r : R, ψ₁.hom (algebraMap R _ r) = χ.hom (algebraMap R _ r) := fun r =>
    congrArg (fun φ => φ.hom r) e₁
  have c₂ : ∀ r : R, ψ₂.hom (algebraMap R _ r) = χ.hom (algebraMap R _ r) := fun r =>
    congrArg (fun φ => φ.hom r) e₂
  have hrel : ∀ i, (algebraMap R (NaiveChartFamily R s t) (s i)) * Ideal.Quotient.mk _ (MvPolynomial.X i) =
      algebraMap R (NaiveChartFamily R s t) (algebraMap O R t) := by
    intro i
    rw [← sub_eq_zero]
    change Ideal.Quotient.mk _ (MvPolynomial.C (s i)) * Ideal.Quotient.mk _ (MvPolynomial.X i) -
      Ideal.Quotient.mk _ (MvPolynomial.C (algebraMap O R t)) = 0
    rw [← map_mul, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span ⟨i, rfl⟩
  apply CommRingCat.hom_ext
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro r
    exact (c₁ r).trans (c₂ r).symm
  · intro i
    have hu : IsUnit (χ.hom (algebraMap R _ (s i))) := (unit_away s i).map χ.hom
    apply hu.mul_left_cancel
    have d₁ := congrArg ψ₁.hom (hrel i)
    have d₂ := congrArg ψ₂.hom (hrel i)
    rw [map_mul, c₁, c₁] at d₁
    rw [map_mul, c₂, c₂] at d₂
    exact d₁.trans d₂.symm
end ExistsLevelSequence
end NearbyCycles

namespace NearbyCycles
namespace ExistsLevelSequence
theorem seq_ex {O : Type} [CommRing O] (ν : TraitValuation O) (cs : ℕ → ℚ) (pos : ∀ m, 0 < cs m) (anti : Antitone cs)
    (lim : ∀ ε : ℚ, 0 < ε → ∃ m, cs m < ε) (m₀ : ℕ) : ∃ t u : ℕ → O, (∀ i, t i ≠ 0) ∧
    (∀ i, ν.v (t i) = cs (m₀ + i)) ∧ (∀ i, t i = u i * t (i + 1)) ∧
    (∀ a : O, a ≠ 0 → 0 < ν.v a → ∃ i, ν.v (t i) < ν.v a) ∧ ∀ i i', i ≤ i' → ∃ c, t i = c * t i' := by
  choose t ht0 htv using fun i => ν.sur (cs (m₀ + i)) (pos _).le
  have hd : ∀ i i', i ≤ i' → t i' ∣ t i := fun i i' h =>
    (ν.dvd _ _ (ht0 i') (ht0 i)).2 (by rw [htv, htv]; exact_mod_cast anti (Nat.add_le_add_left h m₀))
  choose u hu using fun i => hd i (i + 1) (Nat.le_succ i)
  refine ⟨t, u, ht0, htv, fun i => by rw [hu i, mul_comm], ?_, fun i i' h => ?_⟩
  · intro a _ ha
    obtain ⟨q, hq0, hqa⟩ := exists_rat_btwn ha
    obtain ⟨m, hm⟩ := lim q (by exact_mod_cast hq0)
    refine ⟨m, ?_⟩
    rw [htv]
    have : cs (m₀ + m) ≤ cs m := anti (Nat.le_add_left m m₀)
    have : (cs (m₀ + m) : ℝ) < q := by exact_mod_cast this.trans_lt hm
    exact this.trans hqa
  · obtain ⟨c, hc⟩ := hd i i' h
    exact ⟨c, by rw [hc, mul_comm]⟩
theorem lev_ex {J : Type} (cs : ℕ → ℚ) (anti : Antitone cs) (lim : ∀ ε : ℚ, 0 < ε → ∃ m, cs m < ε)
    (S : Finset J) (d : J → ℚ) (hd : ∀ j ∈ S, 0 ≤ d j) :
    ∃ m₀, ∀ m, m₀ ≤ m → ∀ j ∈ S, d j = 0 ∨ cs m ≤ d j := by
  have hex : ∀ j, ∃ m, 0 < d j → cs m < d j := fun j => by
    by_cases h : 0 < d j
    · obtain ⟨m, hm⟩ := lim (d j) h
      exact ⟨m, fun _ => hm⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose f hf using hex
  refine ⟨S.sup f, fun m hm j hj => ?_⟩
  rcases (hd j hj).eq_or_lt with h | h
  · exact Or.inl h.symm
  · exact Or.inr ((anti ((Finset.le_sup hj).trans hm)).trans (hf j h).le)
end ExistsLevelSequence
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
namespace SpecialFibreGenericSubset
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
theorem sp_eq (hO : ¬ IsField O) (B : IntegralModel₂ O K) {R : Type} [CommRing R] [Algebra O R] (g : Sp R ⟶ B.M)
    (hg : g ≫ B.f = specMapOfRingHom₂ (algebraMap O R)) :
    g ⁻¹' B.sp = PrimeSpectrum.zeroLocus ((maximalIdeal O).map (algebraMap O R) : Set R) := by
  have hT : Trait O K := inferInstance
  have := hT.dom
  have := hT.fr
  have r1 : Set.range B.g = B.f ⁻¹' Set.range (specMapOfRingHom₂ (algebraMap O K)) := by
    rw [← Scheme.Pullback.range_fst B.f (specMapOfRingHom₂ (algebraMap O K))]
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨z, rfl⟩
      exact ⟨B.sq.isoPullback.hom z, by rw [← Scheme.Hom.comp_apply, B.sq.isoPullback_hom_fst]⟩
    · rintro _ ⟨z, rfl⟩
      exact ⟨B.sq.isoPullback.inv z, by rw [← Scheme.Hom.comp_apply, B.sq.isoPullback_inv_fst]⟩
  have hne : maximalIdeal O ≠ ⊥ := IsLocalRing.isField_iff_maximalIdeal_eq.not.1 hO
  ext p
  have e : B.f (g p) = PrimeSpectrum.comap (algebraMap O R) p := by rw [← Scheme.Hom.comp_apply, hg]; rfl
  refine Iff.trans ?_ (show maximalIdeal O ≤ p.asIdeal.comap (algebraMap O R) ↔ _ from Ideal.map_le_iff_le_comap.symm)
  rw [Set.mem_preimage, IntegralModel₂.sp, r1, Set.mem_compl_iff, Set.mem_preimage, e]
  have key : PrimeSpectrum.comap (algebraMap O R) p ∈ Set.range (specMapOfRingHom₂ (algebraMap O K)) ↔
      p.asIdeal.comap (algebraMap O R) = ⊥ := by
    have kb : ∀ q : PrimeSpectrum K, (PrimeSpectrum.comap (algebraMap O K) q).asIdeal = ⊥ := fun q => by
      rw [PrimeSpectrum.comap_asIdeal, q.asIdeal.eq_bot_of_prime]
      exact Ideal.comap_bot_of_injective _ (IsFractionRing.injective O K)
    constructor
    · rintro ⟨q, hq⟩
      exact (congrArg PrimeSpectrum.asIdeal hq).symm.trans (kb q)
    · intro h
      exact ⟨closedPoint K, PrimeSpectrum.ext ((kb _).trans h.symm)⟩
  refine key.not.trans ?_
  rcases hT.two (p.asIdeal.comap (algebraMap O R)) (PrimeSpectrum.comap (algebraMap O R) p).2 with h | h
  · rw [h]; exact ⟨fun c => absurd rfl c, fun c => absurd (le_bot_iff.1 c) hne⟩
  · rw [h]; exact ⟨fun _ => le_rfl, fun _ => hne⟩
theorem nf (ν : TraitValuation O) : ¬ IsField O := by
  intro h
  obtain ⟨a, ha, hv⟩ := ν.sur 1 zero_le_one
  obtain ⟨b, hb, hw⟩ := ν.sur 0 le_rfl
  obtain ⟨c, hc⟩ := h.mul_inv_cancel ha
  have := (ν.dvd a b ha hb).1 ⟨c * b, by rw [← mul_assoc, hc, one_mul]⟩
  rw [hv, hw] at this
  norm_num at this
omit [Trait O K] in
theorem gen_sub {R : Type} [CommRing R] [Algebra O R] {k : ℕ} (s : Fin k → R)
    (hs : ∀ i, ∃ t₀ : O, t₀ ≠ 0 ∧ s i ∣ algebraMap O R t₀) (hT : Trait O K) :
    (PrimeSpectrum.zeroLocus ((maximalIdeal O).map (algebraMap O R) : Set R))ᶜ ⊆
      (PrimeSpectrum.basicOpen (∏ i, s i) : Set (PrimeSpectrum R)) := by
  intro p hp hm
  obtain ⟨i, -, hi⟩ := (Ideal.IsPrime.prod_mem_iff (hp := p.2)).1 hm
  obtain ⟨t, ht, c, hc⟩ := hs i
  have h1 : t ∈ p.asIdeal.comap (algebraMap O R) := by
    rw [Ideal.mem_comap, hc]; exact Ideal.mul_mem_right _ _ hi
  rcases hT.two (p.asIdeal.comap (algebraMap O R)) inferInstance with h | h
  · rw [h] at h1; exact ht h1
  · refine hp ?_
    rw [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe, Ideal.map_le_iff_le_comap, h]
end SpecialFibreGenericSubset
open SpecialFibreGenericSubset ExistsLevelSequence
theorem kzEof (Λ : Type) [CommRing Λ] {l : ℕ} (hM : ModelProperties Λ l) : ChartSystemAssembly Λ l := by
  intro hG hKL hH hK O K _ _ _ _ _ hl hL ν A J Δ S d μ s s₀ hc hsp hF hYY ht hpt tw N hN W hW hWY a hWa t σ h1 h2 h3 h4 h5 R _ g
    hg hr hsy
  obtain ⟨⟨x⟩, hx⟩ := hG O K hl hL ν A J Δ S d μ s s₀ hc hsp hF hYY ht hpt tw N hN g hg (fun z hz => hWY (hr hz)) hsy
  refine hx x ?_
  obtain ⟨_, k, s', hgf, hs', hu, hch⟩ := hH O K hl hL ν A J Δ S d μ s s₀ hc hsp hF hYY ht hpt tw N hN W hW hWY a hWa t σ
    h1 h2 h3 h4 h5 R g hr x
  have hd : ∀ j ∈ S, 0 ≤ d j := fun j hj => by
    obtain ⟨b, hb, hw⟩ := ν.sur 0 le_rfl
    have e1 := ν.mul b (t j) hb (h1 j hj)
    have e2 := (ν.dvd b (b * t j) hb (fun c => by
      have := (inferInstance : Trait O K).dom
      exact (mul_ne_zero hb (h1 j hj)) c)).1 ⟨t j, rfl⟩
    rw [e1, h2 j hj] at e2
    exact_mod_cast (le_add_iff_nonneg_right _).1 e2
  obtain ⟨m₀, hm₀⟩ := lev_ex tw.cs tw.anti tw.lim S d hd
  obtain ⟨t', u, t0, tv, tu, tl, tc⟩ := seq_ex ν tw.cs tw.pos tw.anti tw.lim m₀
  have hZe := sp_eq (nf ν) μ.B g hgf
  have hJ : VanOn (μ.B.GenericExtensionByZero Λ) μ.B.sp := (lc (genericFibrePair μ.B) (μ.B.Ψ Λ)).hι.1
  have hZ : VanOn ((derivedEtalePullback Λ g).obj (μ.B.GenericExtensionByZero Λ)) (g ⁻¹' μ.B.sp) := hJ.pull (DerivedArrowOver.cart_isCartesianOfDegree g _)
  have hb : Bdd ((derivedEtalePullback Λ g).obj (μ.B.GenericExtensionByZero Λ)) := by
    have := ((hM O K hl hL).1 μ.B).2.2.1
    have := (lc (genericFibrePair μ.B) (μ.B.Ψ Λ)).hρ.isGE 0
    exact (DerivedArrowOver.cart_isCartesianOfDegree g _).bdd ⟨0, (lc (genericFibrePair μ.B) (μ.B.Ψ Λ)).hι.isGE 0⟩
  have LK := hK O K hl hL ν R k s' t' u t0 tu tl (fun m => naiveChartToLocalization s' (t' m)) (fun m => naiveChartToLocalization_comp_algebraMap s' (t' m)) _ hb (hZe ▸ hZ)
  choose c hc1 hc2 hc3 using fun j => (hch (m₀ + j) (t' j) (t0 j) (tv j) (hm₀ _ (Nat.le_add_right _ _))).2.2
  have oi : IsOpenImmersion (specMapOfRingHom₂ (algebraMap R (Localization.Away (∏ i, s' i)))) := inferInstance
  have rg : Set.range x.u₀ = Set.range (specMapOfRingHom₂ (algebraMap R (Localization.Away (∏ i, s' i)))) :=
    hu.trans (PrimeSpectrum.localization_away_comap_range _ _).symm
  refine TowerColimitCriterion.colimit_condition_of_restriction_vanishing x hKL _ _ hZ m₀ (fun j => Sp (NaiveChartFamily R s' (t' j))) (fun j => specMapOfRingHom₂ (algebraMap R _)) (fun _ => inferInstance)
    (Sp (Localization.Away (∏ i, s' i))) (specMapOfRingHom₂ (algebraMap R _)) (IsOpenImmersion.isoOfRangeEq _ _ rg)
    (IsOpenImmersion.isoOfRangeEq_hom_fac _ _ rg) (fun j => specMapOfRingHom₂ (naiveChartToLocalization s' (t' j)))
    (fun j => by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, naiveChartToLocalization_comp_algebraMap]) c hc1 hc2 (fun j z hz => hc3 j hz)
    (fun j => (hch (m₀ + j) (t' j) (t0 j) (tv j) (hm₀ _ (Nat.le_add_right _ _))).1)
    (fun j z hz => (hch (m₀ + j) (t' j) (t0 j) (tv j) (hm₀ _ (Nat.le_add_right _ _))).2.1 hz)
    (by rw [hZe, hu]; exact gen_sub (K := K) s' hs' inferInstance) (fun j _ f₁ f₂ w => hom_ext_away s' f₁ f₂ w)
    (fun n => (LK n).1) (fun n j y hy => ?_)
  obtain ⟨j', hj, hτ⟩ := (LK n).2 j y hy
  obtain ⟨e, he⟩ := tc j j' hj
  exact ⟨j', hj, specMapOfRingHom₂ (naiveChartTransition s' _ _ e he), _, hτ _ (naiveChartTransition_comp_algebraMap s' _ _ e he)⟩
end NearbyCycles
end
end
