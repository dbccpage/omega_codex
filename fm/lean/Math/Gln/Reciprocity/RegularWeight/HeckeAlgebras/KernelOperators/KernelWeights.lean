import Gln.Reciprocity.RegularWeight.NumberFields.Places.CongruenceUnits
section

open NumberField
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open scoped Classical

noncomputable section
namespace NearbyCycles
namespace UOperatorKernelWeights
open Classicality Classicality.InteriorCohomologyKernel PhiModuleTheory.WeightedKernelStatements

section
variable {G M : Type} [Monoid G] [AddCommMonoid M] {S : Submonoid G}
theorem sum_single_at (s : Finset S) (f : S → M) {x : S} (hx : x ∈ s) :
    (∑ y ∈ s, Finsupp.single (y : G) (f y)) x = f x := by
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single x (fun y _ hy => Finsupp.single_eq_of_ne
    fun h => hy (Subtype.ext h).symm) (fun h => absurd hx h), Finsupp.single_eq_same]
theorem sum_single_off (s : Finset S) (f : S → M) {g : G} (hg : ∀ x ∈ s, (x : G) ≠ g) :
    (∑ y ∈ s, Finsupp.single (y : G) (f y)) g = 0 := by
  rw [Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun y hy => Finsupp.single_eq_of_ne fun h => hg y hy h.symm
end

theorem exU_anti {V : Type} {m : ℕ} (v₀ : V) (a : IxU m) (w : V) : Antitone (exU v₀ a w) := by
  intro i j h
  have h' : i.val ≤ j.val := h
  cases a with
  | inl u => simp only [exU]; omega
  | inr k =>
    simp only [exU]
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd ⟨h1.1, lt_of_le_of_lt h' h1.2⟩ h2
    · exact zero_le_one
    · exact le_rfl

theorem embeddedUniformizer_ne_zero₂ {l : ℕ} [Fact l.Prime] {E : Cf l} (Lc : LocalDataAtPrime l (OE E) E) (e : Lc.Emb) : piE Lc e ≠ 0 := by
  intro h
  have h1 : (Lc.τ e (Lc.ϖ (Lc.pl e) : Lc.K (Lc.pl e)) : E) = 0 := Subtype.ext h
  exact (Lc.ϖ (Lc.pl e)).ne_zero ((map_eq_zero_iff _ (Lc.τ e).toRingHom.injective).1 h1)

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U} (D : ClassicalWeightData F)

theorem act_eq (i : ℕ) (y : F.Pt.Δ) : (D.V.q i).act y = opK D i (D.W₀ y) y := by
  refine LinearMap.ext fun v => ?_
  induction v using Submodule.Quotient.induction_on with
  | H x => rfl


theorem weightMatrix_eq_prod_pow_smul [IsLocalRing (PS E 2)] {μ : F.Lc.Emb → Fin (2 * Rank.r) → ℤ} (hD : D.Ok μ) (y : F.Pt.Δ)
    (a : F.Lc.V → Fin (2 * Rank.r) → ℤ) (ha : ∀ w, Antitone (a w)) (x : F.Lc.G (2 * Rank.r)) (hx : x ∈ F.Lc.SemilocalIwahoriSubgroup (2 * Rank.r))
    (x' : F.Lc.G (2 * Rank.r)) (hx' : x' ∈ F.Lc.SemilocalIwahoriSubgroup (2 * Rank.r)) (e : (y : F.Lc.G (2 * Rank.r)) = x * F.Lc.tor a * x') :
    D.LocalWeightRep (PhiModuleTheory.LocalFactorProjections.prV F y) = (∏ e ∈ Finset.univ.filter (F.Lc.pl · = F.v₀), piE F.Lc e ^ ∑ i, μ e i * a F.v₀ i) •
      (D.W₀ y).map fun o => (o : Ql l) := by
  refine hD.rel y _ a ha x hx x' hx' e ?_
  rw [PhiModuleTheory.LocalFactorProjections.localInclusion_localProjection hD.inv]
  exact PhiModuleTheory.LocalFactorProjections.projAtPlace_apply_self _

theorem map_integralMatrix_eq_of_mem_iwahori [IsLocalRing (PS E 2)] {μ : F.Lc.Emb → Fin (2 * Rank.r) → ℤ} (hD : D.Ok μ) (y : F.Pt.Δ)
    (hy : (y : F.Lc.G (2 * Rank.r)) ∈ F.Lc.SemilocalIwahoriSubgroup (2 * Rank.r)) :
    ((D.W₀ y).map fun o => (o : Ql l)) = D.LocalWeightRep (PhiModuleTheory.LocalFactorProjections.prV F y) := by
  rw [weightMatrix_eq_prod_pow_smul D hD y 0 (fun w _ _ _ => le_rfl) y hy 1 (one_mem _) (by rw [PhiModuleTheory.IwahoriTorusMembership.tor_zero]; simp)]
  simp

end
end UOperatorKernelWeights
open Classicality

theorem kernel_weight_U_operator : PhiModuleTheory.WeightedKernelStatements.WkU := by
  intro _ l _ E L _ _ q U _ _ F D μ hF hD i a g
  have hc : (∏ e ∈ Finset.univ.filter (F.Lc.pl · = F.v₀), piE F.Lc e ^ ∑ j, μ e j * exU F.v₀ a F.v₀ j) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun e _ => zpow_ne_zero _ (UOperatorKernelWeights.embeddedUniformizer_ne_zero₂ F.Lc e)
  have hw : ∀ g, (((∏ e ∈ Finset.univ.filter (F.Lc.pl · = F.v₀), piE F.Lc e ^ ∑ j, μ e j * exU F.v₀ a F.v₀ j)⁻¹ •
      ∑ x ∈ F.Pt.rep a, MonoidAlgebra.single (x : F.Lc.G (2 * Rank.r)) (1 : Ql l)).coeff g) =
      (∏ e ∈ Finset.univ.filter (F.Lc.pl · = F.v₀), piE F.Lc e ^ ∑ j, μ e j * exU F.v₀ a F.v₀ j)⁻¹ •
      (∑ x ∈ F.Pt.rep a, Finsupp.single (x : F.Lc.G (2 * Rank.r)) (1 : Ql l)) g := by
    intro g
    rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, MonoidAlgebra.coeff_sum]
    simp only [MonoidAlgebra.coeff_single]
  by_cases hg : ∃ x ∈ F.Pt.rep a, (x : F.Lc.G (2 * Rank.r)) = g
  · obtain ⟨x, hx, rfl⟩ := hg
    right
    refine ⟨D.W₀ x, x, rfl, ?_, ?_⟩
    · obtain ⟨k, hk, k', hk', e⟩ := F.Pt.dc a x hx
      rw [hF.tt a] at e
      rw [UOperatorKernelWeights.weightMatrix_eq_prod_pow_smul D hD x _ (UOperatorKernelWeights.exU_anti _ _) k (hF.kt.1 ▸ hk) k' (hF.kt.1 ▸ hk') e, hw,
        UOperatorKernelWeights.sum_single_at _ _ hx, smul_smul, smul_eq_mul, mul_one, inv_mul_cancel₀ hc, one_smul]
    · show (∑ y ∈ F.Pt.rep a, Finsupp.single (y : F.Lc.G (2 * Rank.r)) ((D.V.q i).act y)) x = _
      rw [UOperatorKernelWeights.sum_single_at _ _ hx, UOperatorKernelWeights.act_eq]
  · left
    push Not at hg
    refine ⟨UOperatorKernelWeights.sum_single_off _ _ hg, ?_⟩
    rw [hw, UOperatorKernelWeights.sum_single_off _ _ hg, smul_zero]

theorem kernelWeightSingle_holds : PhiModuleTheory.WeightedKernelStatements.KernelWeightSingle := by
  intro _ l _ E L _ _ q U _ _ F D μ hF hD i k hk g
  by_cases hg : g = k
  · subst hg
    right
    refine ⟨D.W₀ ⟨g, F.Pt.le g hk⟩, ⟨g, F.Pt.le g hk⟩, rfl, ?_, ?_⟩
    · rw [UOperatorKernelWeights.map_integralMatrix_eq_of_mem_iwahori D hD _ (hF.kt.1 ▸ hk), MonoidAlgebra.coeff_single, Finsupp.single_eq_same, one_smul]
    · rw [Finsupp.single_eq_same, UOperatorKernelWeights.act_eq]
  · left
    exact ⟨Finsupp.single_eq_of_ne hg, by rw [MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hg]⟩

theorem kernel_weight_scalar : PhiModuleTheory.WeightedKernelStatements.WkC := by
  intro _ l _ E L _ _ q U _ _ F D μ hF hD i o g
  by_cases hg : g = 1
  · subst hg
    right
    refine ⟨o • 1, 1, rfl, ?_, ?_⟩
    · rw [MonoidAlgebra.coeff_single, Finsupp.single_eq_same, map_one, map_one]
      ext a b
      by_cases h : a = b
      · subst h; simp
      · simp [h]
    · rw [Finsupp.single_eq_same]
      refine LinearMap.ext fun v => ?_
      induction v using Submodule.Quotient.induction_on with
      | H x =>
        show Submodule.Quotient.mk _ = Submodule.Quotient.mk _
        congr 1
        funext a
        refine Eq.trans ?_ (PhiModuleTheory.WeightedKernelStatements.matL_apply_eq_sum D (o • 1) 1 x a).symm
        revert x
        change ∀ y : Fin D.d → D.M'.X, algebraMap (OE E) (PS E 2) o • y a = _
        intro y
        simp only [Matrix.smul_apply, Matrix.one_apply, Module.End.one_apply, map_one, smul_eq_mul, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single a (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
        simp
  · left
    exact ⟨Finsupp.single_eq_of_ne hg, by rw [MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hg]⟩

end NearbyCycles
end
end
section

open MvPolynomial

noncomputable section
namespace NearbyCycles.HeckeCentralizerOffDiagonalProduct

section
variable {H : Type} [Group H] (L : ArithmeticGroupCohomology.Level ℚ H) {N : ℕ} (a : L.Act (MvPolynomial (Fin N ⊕ Fin N) ℚ))

theorem mul_mem_ideal_of_mem_hecke {x y : MonoidAlgebra ℚ H} (hy : y ∈ L.hecke) (hx : x ∈ L.ideal) : x * y ∈ L.ideal := hy x hx

def commutantModuloIdeal {y : MonoidAlgebra ℚ H} (hy : y ∈ L.hecke) : Subalgebra ℚ (MvPolynomial (Fin N ⊕ Fin N) ℚ) where
  carrier := {t | a.op t * y - y * a.op t ∈ L.ideal}
  mul_mem' {s t} hs ht := by
    have key : a.op (s * t) * y - y * a.op (s * t) =
        ((a.op (s * t) - a.op s * a.op t) * y - y * (a.op (s * t) - a.op s * a.op t)) +
          (a.op s * (a.op t * y - y * a.op t) + (a.op s * y - y * a.op s) * a.op t) := by noncomm_ring
    show a.op (s * t) * y - y * a.op (s * t) ∈ L.ideal
    rw [key]
    exact add_mem (sub_mem (mul_mem_ideal_of_mem_hecke L hy (a.mul s t)) (L.ideal.mul_mem_left _ (a.mul s t)))
      (add_mem (L.ideal.mul_mem_left _ ht) (mul_mem_ideal_of_mem_hecke L (a.mem t) hs))
  add_mem' {s t} hs ht := by
    have key : a.op (s + t) * y - y * a.op (s + t) =
        ((a.op (s + t) - (a.op s + a.op t)) * y - y * (a.op (s + t) - (a.op s + a.op t))) +
          ((a.op s * y - y * a.op s) + (a.op t * y - y * a.op t)) := by noncomm_ring
    show a.op (s + t) * y - y * a.op (s + t) ∈ L.ideal
    rw [key]
    exact add_mem (sub_mem (mul_mem_ideal_of_mem_hecke L hy (a.add s t)) (L.ideal.mul_mem_left _ (a.add s t))) (add_mem hs ht)
  algebraMap_mem' c := by
    have hc : algebraMap ℚ (MonoidAlgebra ℚ H) c * y = y * algebraMap ℚ (MonoidAlgebra ℚ H) c := Algebra.commutes c y
    have key : a.op (algebraMap ℚ _ c) * y - y * a.op (algebraMap ℚ _ c) =
        ((a.op (algebraMap ℚ _ c) - algebraMap ℚ (MonoidAlgebra ℚ H) c) * y -
          y * (a.op (algebraMap ℚ _ c) - algebraMap ℚ (MonoidAlgebra ℚ H) c)) +
          (algebraMap ℚ (MonoidAlgebra ℚ H) c * y - y * algebraMap ℚ (MonoidAlgebra ℚ H) c) := by noncomm_ring
    show a.op (algebraMap ℚ _ c) * y - y * a.op (algebraMap ℚ _ c) ∈ L.ideal
    rw [key, hc, sub_self, add_zero]
    exact sub_mem (mul_mem_ideal_of_mem_hecke L hy (a.alg c)) (L.ideal.mul_mem_left _ (a.alg c))

theorem mem_commutantModuloIdeal {y : MonoidAlgebra ℚ H} (hy : y ∈ L.hecke) (t : MvPolynomial (Fin N ⊕ Fin N) ℚ) :
    t ∈ commutantModuloIdeal L a hy ↔ a.op t * y - y * a.op t ∈ L.ideal := Iff.rfl
end

def prodSubMulVariables (N : ℕ) (q : ℚ) : MvPolynomial (Fin N) ℚ :=
  ∏ z ∈ (Finset.univ : Finset (Fin N)).offDiag, ((X z.1 : MvPolynomial (Fin N) ℚ) - q • (X z.2 : MvPolynomial (Fin N) ℚ))

theorem prodSubMulVariables_symm (N : ℕ) (q : ℚ) : (prodSubMulVariables N q).IsSymmetric := by
  intro e
  rw [prodSubMulVariables, map_prod]
  simp only [map_sub, map_smul, rename_X]
  exact Finset.prod_equiv (Equiv.prodCongr e e) (by simp [Finset.mem_offDiag, e.injective.eq_iff]) (by simp)

theorem offDiagonalThetaProduct_eq_rename (N : ℕ) (q : ℚ) : Classicality.offDiagonalThetaProduct N q = rename Sum.inl (prodSubMulVariables N q) := by
  rw [prodSubMulVariables, map_prod]
  simp only [map_sub, map_smul, rename_X]
  rfl

theorem prodSubMulVariables_aeval (N : ℕ) (q : ℚ) :
    ∃ p : MvPolynomial (Fin N) ℚ, prodSubMulVariables N q = aeval (fun i : Fin N => esymm (Fin N) ℚ (i + 1)) p := by
  obtain ⟨p, hp⟩ := esymmAlgHom_fin_surjective ℚ (le_refl N) ⟨prodSubMulVariables N q, prodSubMulVariables_symm N q⟩
  exact ⟨p, by rw [← esymmAlgHom_apply, hp]⟩

theorem offDiagonalThetaProduct_mem_central {H : Type} [Group H] (L : ArithmeticGroupCohomology.Level ℚ H) {N : ℕ} (q : ℚ)
    (a : L.Act (MvPolynomial (Fin N ⊕ Fin N) ℚ)) {y : MonoidAlgebra ℚ H} (hy : y ∈ L.hecke)
    (h : ∀ i ≤ N, a.op (rename Sum.inl (esymm (Fin N) ℚ i)) * y - y * a.op (rename Sum.inl (esymm (Fin N) ℚ i)) ∈ L.ideal) :
    Classicality.offDiagonalThetaProduct N q ∈ commutantModuloIdeal L a hy := by
  obtain ⟨p, hp⟩ := prodSubMulVariables_aeval N q
  have hle : Algebra.adjoin ℚ (Set.range fun i : Fin N => rename Sum.inl (esymm (Fin N) ℚ (i + 1) : MvPolynomial (Fin N) ℚ)) ≤
      commutantModuloIdeal L a hy := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact h _ i.isLt
  apply hle
  rw [Algebra.adjoin_range_eq_range_aeval, offDiagonalThetaProduct_eq_rename, hp]
  refine ⟨p, ?_⟩
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  rfl

end NearbyCycles.HeckeCentralizerOffDiagonalProduct

namespace NearbyCycles
theorem idealizerCommutation_holds : PhiModuleTheory.HeckeIdealizerStatements.IdealizerCommutation := by
  intro H _ Iw N q e a h y hy
  exact (HeckeCentralizerOffDiagonalProduct.mem_commutantModuloIdeal _ a hy _).1 (pow_mem (HeckeCentralizerOffDiagonalProduct.offDiagonalThetaProduct_mem_central _ q a hy fun i hi => h i hi y hy) e)
end NearbyCycles
end
end
section

open scoped Classical

noncomputable section
namespace NearbyCycles.CosetRepresentativeMembership
open MonoidAlgebra

variable {H : Type} [Group H] (Iw : Subgroup H)

theorem gen_mem {k : H} (hk : k ∈ Iw) :
    (single k (1 : ℚ) - single 1 1 : MonoidAlgebra ℚ H) ∈ (ArithmeticGroupCohomology.Level.triv ℚ Iw).ideal :=
  Ideal.subset_span ⟨⟨k, hk⟩, by
    have e : (((ArithmeticGroupCohomology.Level.triv ℚ Iw).χ ⟨k, hk⟩ : ℚˣ) : ℚ) = 1 := rfl
    dsimp only; rw [e]⟩

theorem out_mem (k : Iw) (h : H ⧸ Iw) : ((k • h).out)⁻¹ * ((k : H) * h.out) ∈ Iw := by
  rw [← QuotientGroup.eq, QuotientGroup.out_eq']
  conv_lhs => rw [← QuotientGroup.out_eq' h]
  rfl

theorem key (δ : H) {k : H} (hk : k ∈ Iw) :
    (single k (1 : ℚ) - single 1 1) * ArithmeticGroupCohomology.dbl ℚ (MonoidHom.id H) Iw δ ∈ (ArithmeticGroupCohomology.Level.triv ℚ Iw).ideal := by
  unfold ArithmeticGroupCohomology.dbl
  by_cases hO : (MulAction.orbit Iw (δ : H ⧸ Iw)).Finite
  · rw [finsum_mem_eq_finite_toFinset_sum _ hO, Finset.mul_sum]
    set k' : Iw := ⟨k, hk⟩
    have hre : ∑ h ∈ hO.toFinset, (single (MonoidHom.id H h.out) (1 : ℚ) : MonoidAlgebra ℚ H) =
        ∑ h ∈ hO.toFinset, single (k' • h).out 1 := by
      refine Finset.sum_nbij' (fun h => k'⁻¹ • h) (fun h => k' • h) ?_ ?_ ?_ ?_ ?_
      · intro h hh
        simp only [Set.Finite.mem_toFinset] at hh ⊢
        obtain ⟨g, rfl⟩ := hh
        exact ⟨k'⁻¹ * g, mul_smul _ _ _⟩
      · intro h hh
        simp only [Set.Finite.mem_toFinset] at hh ⊢
        obtain ⟨g, rfl⟩ := hh
        exact ⟨k' * g, mul_smul _ _ _⟩
      · intro h _; simp
      · intro h _; simp
      · intro h _; simp
    have e : ∀ h ∈ hO.toFinset, (single k (1 : ℚ) - single 1 1) * single (MonoidHom.id H h.out) 1 =
        single (k' • h).out 1 * (single (((k' • h).out)⁻¹ * (k * h.out)) 1 - single 1 1) +
          (single (k' • h).out 1 - single (MonoidHom.id H h.out) 1) := by
      intro h _
      simp only [sub_mul, mul_sub, single_mul_single, mul_one, one_mul, MonoidHom.id_apply, mul_inv_cancel_left]
      abel
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← hre, sub_self, add_zero]
    refine Ideal.sum_mem _ fun h _ => Ideal.mul_mem_left _ _ (gen_mem Iw ?_)
    exact out_mem Iw k' h
  · rw [finsum_mem_eq_zero_of_infinite, mul_zero]
    · exact zero_mem _
    · have hs : MulAction.orbit Iw (δ : H ⧸ Iw) ∩
          Function.support (fun h : H ⧸ Iw => (single (MonoidHom.id H h.out) (1 : ℚ) : MonoidAlgebra ℚ H)) =
          MulAction.orbit Iw (δ : H ⧸ Iw) := Set.inter_eq_left.2 fun h _ => by simp
      rw [hs]; exact hO

end NearbyCycles.CosetRepresentativeMembership

namespace NearbyCycles
theorem heckeDoubleCosetInIdealizer_holds : PhiModuleTheory.HeckeIdealizerStatements.HeckeDoubleCosetInIdealizer := by
  intro H _ Iw δ x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    have e : (((ArithmeticGroupCohomology.Level.triv ℚ Iw).χ k : ℚˣ) : ℚ) = 1 := rfl
    dsimp only; rw [e]
    exact NearbyCycles.CosetRepresentativeMembership.key Iw δ k.2
  | zero => rw [zero_mul]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ _ hx
end NearbyCycles

end
end
section

open NumberField ChangeOfWeight CategoryTheory
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false

noncomputable section
namespace NearbyCycles.KernelTransport
open Classicality

section
variable {A R Γ 𝒢 σ : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] (P : HeckeMonoidDatum Γ 𝒢 σ)
  (F : ModuleCat.{0} A ⥤ Rep.{0} R Γ) [F.Additive]

theorem induced_map_zero_apply {M N : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] (v) :
    fm F (0 : M →ₗ[A] N) v = 0 := by
  unfold fm
  rw [show ModuleCat.ofHom (0 : M →ₗ[A] N) = 0 from rfl, F.map_zero]; rfl

theorem ker_tr {M₁ M₂ : FiniteCoefficientModule A P.Δ} (φ : FiniteCoefficientModule.Hom M₂ M₁) (Z₁ : 𝒢 →₀ Module.End A M₁.X) (Z₂ : 𝒢 →₀ Module.End A M₂.X)
    (hc' : ∀ x, (Z₁ x = 0 ∧ Z₂ x = 0) ∨ φ.1 ∘ₗ Z₂ x = Z₁ x ∘ₗ φ.1) (β₁ : indRep P F M₁ ⟶ indRep P F M₁) (β₂ : indRep P F M₂ ⟶ indRep P F M₂)
    (h₁ : IsKer P F M₁ Z₁ β₁) (h₂ : IsKer P F M₂ Z₂ β₂) : β₂ ≫ indMap P F φ = indMap P F φ ≫ β₁ := by
  have hc : ∀ x, φ.1 ∘ₗ Z₂ x = Z₁ x ∘ₗ φ.1 := fun x => (hc' x).elim (fun h => by rw [h.1, h.2, LinearMap.comp_zero, LinearMap.zero_comp]) id
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun f => ?_))
  refine Subtype.ext (funext fun g => ?_)
  show fm F φ.1 ((show IndS P F M₂ from β₂.hom f).1 g) =
    (show IndS P F M₁ from β₁.hom ((indMap P F φ).hom f)).1 g
  have e₂ := congrFun (h₂ f) g
  have e₁ := congrFun (h₁ ((indMap P F φ).hom f)) g
  refine (congrArg (fm F φ.1) e₂).trans (Eq.trans ?_ e₁.symm)
  show fm F φ.1 (Z₂.sum fun x ψ => fm F ψ (f.1 (g * x))) = Z₁.sum fun x ψ => fm F ψ (fm F φ.1 (f.1 (g * x)))
  rw [map_finsuppSum,
    Finsupp.sum_of_support_subset Z₂ (Finset.subset_union_right (s₁ := Z₁.support)) _ (fun _ _ => by
      rw [induced_map_zero_apply, map_zero]),
    Finsupp.sum_of_support_subset Z₁ (Finset.subset_union_left (s₂ := Z₂.support)) _ (fun _ _ => induced_map_zero_apply F _)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [functorMap_comp₂, functorMap_comp₂, hc x]
end
end NearbyCycles.KernelTransport

namespace NearbyCycles
open Classicality Classicality.InteriorCohomologyKernel PhiModuleTheory.WeightedKernelStatements NearbyCycles.KernelTransport

theorem tensorKernelTransition_holds : TensorKernelTransition := by
  intro _ l _ E L _ _ q U _ _ F D μ hF hD Z o Φ c z i i' hi K K' n β β' hK hK' hβ hβ'
  have := Φ.𝒳t.add n
  obtain ⟨B, hB, h0, h1⟩ := hK
  obtain ⟨B', hB', h0', h1'⟩ := hK'
  have hc : ∀ x, (K x = 0 ∧ K' x = 0) ∨ (quotientTransition D.V hi).1 ∘ₗ K' x = K x ∘ₗ (quotientTransition D.V hi).1 := by
    intro x
    by_cases hx : ∃ u ∈ z.coeff.support, D.inV u = x
    · right
      obtain ⟨u, hu, rfl⟩ := hx
      have e : B u = B' u := Matrix.map_injective Subtype.val_injective ((hB u hu).trans (hB' u hu).symm)
      refine LinearMap.ext fun y => ?_
      induction y using Submodule.Quotient.induction_on with
      | H y =>
        refine (congrArg (quotientTransition D.V hi).1 (h1' u hu y)).trans ?_
        refine Eq.trans ?_ (h1 u hu y).symm
        rw [e]; exact Submodule.factor_mk (D.V.anti hi) _
    · push Not at hx
      exact Or.inl ⟨h0 x hx, h0' x hx⟩
  exact ker_tr F.Pt (Φ.𝒳t.F n) (quotientTransition D.V hi) K K' hc β β' hβ hβ'

end NearbyCycles
end
end
section

open NumberField ChangeOfWeight
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false

noncomputable section
namespace NearbyCycles.InducedTrivialScalarAction
open Classicality

section
variable {A R Γ 𝒢 σ : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] (P : HeckeMonoidDatum Γ 𝒢 σ)
  (F : CategoryTheory.Functor (ModuleCat.{0} A) (Rep.{0} R Γ)) (M : FiniteCoefficientModule A P.Δ)

theorem induced_U_eq_self_of_eq_one (a : σ) (ht : (P.t a : 𝒢) = 1) (f : IndS P F M) : indU P F M a f = f := by
  have hK : ∀ x ∈ P.rep a, (x : 𝒢) ∈ P.K := fun x hx => by
    obtain ⟨k, hk, k', hk', e⟩ := P.dc a x hx
    rw [e, ht, mul_one]; exact mul_mem hk hk'
  obtain ⟨x₀, ⟨hx₀, -⟩, hu⟩ := P.uniq a 1 (one_mem _)
  have hrep : P.rep a = {x₀} := by
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨hx₀, fun x hx => hu x ⟨hx, ?_⟩⟩
    rw [ht, one_mul, mul_one]; exact inv_mem (hK x hx)
  refine Subtype.ext (funext fun g => ?_)
  show ∑ x ∈ P.rep a, fm F (M.act x) (f.1 (g * x)) = f.1 g
  rw [hrep, Finset.sum_singleton]
  have e : x₀ = ⟨(x₀ : 𝒢), P.le _ (hK x₀ hx₀)⟩ := rfl
  rw [e]
  exact f.2 _ (hK x₀ hx₀) g
theorem smul_ind (x : MvPolynomial σ R) (f : (indRep P F M).V) : x • f = indA P F M x f := rfl
theorem smul_X_triv (a : σ) (ht : (P.t a : 𝒢) = 1) (f : (indRep P F M).V) :
    (MvPolynomial.X a : MvPolynomial σ R) • f = f := by
  rw [smul_ind, indA_X]; exact induced_U_eq_self_of_eq_one P F M a ht f
end
end NearbyCycles.InducedTrivialScalarAction

namespace NearbyCycles
open Classicality Classicality.InteriorCohomologyKernel PhiModuleTheory.WeightedKernelStatements NearbyCycles.InducedTrivialScalarAction

theorem uZero_holds : HeckeUZeroIsIdentity := by
  intro _ l _ E L _ _ q U _ _ F D μ hF hD Z o Φ n i f
  have ht : (F.Pt.t (.inr 0) : F.Lc.G (2 * Rank.r)) = 1 := by
    rw [hF.tt]
    have : exU F.v₀ (.inr (0 : Fin (2 * Rank.r + 1))) = (0 : F.Lc.V → Fin (2 * Rank.r) → ℤ) := by
      funext v j; simp [exU]
    rw [this]; exact PhiModuleTheory.IwahoriTorusMembership.tor_zero F.Lc
  have hp : heckePolynomialElement Φ (MvPolynomial.X 0) n = MvPolynomial.X (.inr 0) := by
    simp [heckePolynomialElement]
  rw [hp]
  exact smul_X_triv F.Pt (Φ.𝒳t.F n) (D.V.q i) (.inr 0) ht f

end NearbyCycles
end
end
section

open NumberField
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open scoped Classical

noncomputable section
namespace NearbyCycles.IntegralMatrixAction₂
open Classicality Classicality.InteriorCohomologyKernel PhiModuleTheory.WeightedKernelStatements

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U} (D : ClassicalWeightData F)

theorem filtration_le_comap_matrixMap (i : ℕ) (B : Matrix (Fin D.d) (Fin D.d) (OE E)) (r : F.Pt.Δ) :
    D.V.F i ≤ (D.V.F i).comap (matL D B r) := fun (x : Fin D.d → D.M'.X) hx a _ => by
  show matL D B r x a ∈ D.M'.F i
  rw [matL_apply_eq_sum]
  exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (D.M'.stab i r _ (hx b trivial))

theorem matrixMap_congr_act (B : Matrix (Fin D.d) (Fin D.d) (OE E)) {r r' : F.Pt.Δ} (h : D.M'.act r = D.M'.act r') :
    matL D B r = matL D B r' :=
  LinearMap.ext fun x => funext fun a => by rw [matL_apply_eq_sum, matL_apply_eq_sum, h]

theorem kernelOperator_congr_act (i : ℕ) (B : Matrix (Fin D.d) (Fin D.d) (OE E)) {r r' : F.Pt.Δ} (h : D.M'.act r = D.M'.act r') :
    opK D i B r = opK D i B r' := by
  unfold opK
  congr 1
  exact matrixMap_congr_act D B h

theorem matrixMap_comp_eq_mul (B B' : Matrix (Fin D.d) (Fin D.d) (OE E)) (r r' : F.Pt.Δ) :
    matL D B r ∘ₗ matL D B' r' = matL D (B * B') (r * r') := by
  refine LinearMap.ext fun x => funext fun a => ?_
  simp only [LinearMap.comp_apply, matL_apply_eq_sum, map_sum, map_smul, Matrix.mul_apply, map_mul, Module.End.mul_apply,
    Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

theorem kernelOperator_mul₂ (i : ℕ) (B B' : Matrix (Fin D.d) (Fin D.d) (OE E)) (r r' : F.Pt.Δ) :
    opK D i B r * opK D i B' r' = opK D i (B * B') (r * r') := by
  rw [Module.End.mul_eq_comp]
  unfold opK
  erw [← Submodule.mapQ_comp]
  congr 1
  exact matrixMap_comp_eq_mul D B B' r r'

theorem matrixMap_add (B B' : Matrix (Fin D.d) (Fin D.d) (OE E)) (r : F.Pt.Δ) :
    matL D (B + B') r = matL D B r + matL D B' r := by
  refine LinearMap.ext fun x => funext fun a => ?_
  simp only [LinearMap.add_apply, Pi.add_apply, matL_apply_eq_sum, Matrix.add_apply, map_add, add_smul, Finset.sum_add_distrib]

theorem kernelOperator_add₃ (i : ℕ) (B B' : Matrix (Fin D.d) (Fin D.d) (OE E)) (r : F.Pt.Δ) :
    opK D i (B + B') r = opK D i B r + opK D i B' r := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun (x : Fin D.d → D.M'.X) => ?_)
  show Submodule.Quotient.mk (p := D.V.F i) (matL D (B + B') r x) =
    Submodule.Quotient.mk (p := D.V.F i) (matL D B r x) + Submodule.Quotient.mk (p := D.V.F i) (matL D B' r x)
  rw [matrixMap_add]
  rfl

theorem matrixMap_zero (r : F.Pt.Δ) : matL D 0 r = 0 :=
  LinearMap.ext fun x => funext fun a => by simp [matL_apply_eq_sum]

theorem kernelOperator_zero₂ (i : ℕ) (r : F.Pt.Δ) : opK D i 0 r = 0 := by
  unfold opK
  simp only [matrixMap_zero]
  exact Submodule.mapQ_zero _ _

theorem kernelOperator_sum {ι : Type} (i : ℕ) (s : Finset ι) (B : ι → Matrix (Fin D.d) (Fin D.d) (OE E)) (r : F.Pt.Δ) :
    opK D i (∑ j ∈ s, B j) r = ∑ j ∈ s, opK D i (B j) r := by
  induction s using Finset.induction_on with
  | empty => simpa using kernelOperator_zero₂ D i r
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, kernelOperator_add₃, ih]

theorem map_eq (B : Matrix (Fin D.d) (Fin D.d) (OE E)) :
    B.map (fun o => (o : Ql l)) = (OE E).subtype.mapMatrix B := rfl
end

section ok
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  [IsDiscreteValuationRing (OE E)] [IsLocalRing (PS E 2)] {F : UnitaryHeckeFrame l E L q U} (D : ClassicalWeightData F)
  {μ : F.Lc.Emb → Fin (2 * Rank.r) → ℤ} (hF : F.Ok) (hD : D.Ok μ)
include hF hD

omit [IsLocalRing (PS E 2)] hD in
theorem mem_delta_iff_mem_local_delta (g : F.Lc.G (2 * Rank.r)) : g ∈ F.Pt.Δ ↔ g ∈ F.Lc.IwahoriDominantMonoid (2 * Rank.r) := by rw [hF.kt.2]


theorem act_eq_act_proj_away (δ : F.Pt.Δ) (h : PhiModuleTheory.LocalFactorProjections.pjR F.Lc F.v₀ _ (δ : F.Lc.G (2 * Rank.r)) ∈ F.Pt.Δ) :
    D.M'.act δ = D.M'.act ⟨_, h⟩ := by
  have hδ := (mem_delta_iff_mem_local_delta hF _).1 δ.2
  have hz : PhiModuleTheory.LocalFactorProjections.pjZ F.Lc F.v₀ _ (δ : F.Lc.G (2 * Rank.r)) ∈ F.Pt.Δ := (mem_delta_iff_mem_local_delta hF _).2 (PhiModuleTheory.LocalFactorProjections.pjZ_pjR_mem_Dl hδ).1
  have e : δ = ⟨_, hz⟩ * ⟨_, h⟩ := Subtype.ext (PhiModuleTheory.LocalFactorProjections.projAtPlace_mul_projAwayPlace (v₀ := F.v₀) (δ : F.Lc.G (2 * Rank.r))).symm
  conv_lhs => rw [e]
  rw [map_mul, hD.triv ⟨_, hz⟩ (fun w hw => PhiModuleTheory.LocalFactorProjections.projAtPlace_apply_of_ne _ hw), one_mul]

theorem act_congr {r r' : F.Pt.Δ}
    (h : PhiModuleTheory.LocalFactorProjections.pjR F.Lc F.v₀ _ (r : F.Lc.G (2 * Rank.r)) = PhiModuleTheory.LocalFactorProjections.pjR F.Lc F.v₀ _ (r' : F.Lc.G (2 * Rank.r))) :
    D.M'.act r = D.M'.act r' := by
  have hδ := (mem_delta_iff_mem_local_delta hF _).1 r.2
  have hm : PhiModuleTheory.LocalFactorProjections.pjR F.Lc F.v₀ _ (r : F.Lc.G (2 * Rank.r)) ∈ F.Pt.Δ := (mem_delta_iff_mem_local_delta hF _).2 (PhiModuleTheory.LocalFactorProjections.pjZ_pjR_mem_Dl hδ).2
  rw [act_eq_act_proj_away D hF hD r hm, act_eq_act_proj_away D hF hD r' (h ▸ hm)]
  congr 2

theorem exists_matrix_of_weight {i : ℕ} {w : MonoidAlgebra (Ql l) (F.Lc.G (2 * Rank.r))}
    {Z : F.Lc.G (2 * Rank.r) →₀ Module.End (PS E 2) (D.V.q i).X} (hw : IsKernelOfWeight D i w Z) :
    ∃ Bf : F.Lc.G (2 * Rank.r) → Matrix (Fin D.d) (Fin D.d) (OE E), ∀ x,
      (Bf x).map (fun o => (o : Ql l)) = w.coeff x • D.LocalWeightRep (PhiModuleTheory.LocalFactorProjections.prV F x) ∧
      ((Z x = 0 ∧ w.coeff x = 0 ∧ Bf x = 0) ∨
        ∃ r : F.Pt.Δ, PhiModuleTheory.LocalFactorProjections.pjR F.Lc F.v₀ _ (r : F.Lc.G (2 * Rank.r)) = PhiModuleTheory.LocalFactorProjections.pjR F.Lc F.v₀ _ x) ∧
      ∀ r : F.Pt.Δ, PhiModuleTheory.LocalFactorProjections.pjR F.Lc F.v₀ _ (r : F.Lc.G (2 * Rank.r)) = PhiModuleTheory.LocalFactorProjections.pjR F.Lc F.v₀ _ x →
        Z x = opK D i (Bf x) r := by
  have key : ∀ x, ∃ B : Matrix (Fin D.d) (Fin D.d) (OE E),
      B.map (fun o => (o : Ql l)) = w.coeff x • D.LocalWeightRep (PhiModuleTheory.LocalFactorProjections.prV F x) ∧
      ((Z x = 0 ∧ w.coeff x = 0 ∧ B = 0) ∨
        ∃ r : F.Pt.Δ, PhiModuleTheory.LocalFactorProjections.pjR F.Lc F.v₀ _ (r : F.Lc.G (2 * Rank.r)) = PhiModuleTheory.LocalFactorProjections.pjR F.Lc F.v₀ _ x) ∧
      ∀ r : F.Pt.Δ, PhiModuleTheory.LocalFactorProjections.pjR F.Lc F.v₀ _ (r : F.Lc.G (2 * Rank.r)) = PhiModuleTheory.LocalFactorProjections.pjR F.Lc F.v₀ _ x →
        Z x = opK D i B r := by
    intro x
    rcases hw x with ⟨hZ, hw0⟩ | ⟨B, r, hr, hB, hZ⟩
    · refine ⟨0, ?_, Or.inl ⟨hZ, hw0, rfl⟩, fun r _ => by rw [hZ, kernelOperator_zero₂]⟩
      rw [hw0, zero_smul]
      ext a b
      simp
    · refine ⟨B, hB, Or.inr ⟨r, hr⟩, fun r' hr' => ?_⟩
      rw [hZ]
      exact kernelOperator_congr_act D i B (act_congr D hF hD (hr.trans hr'.symm))
  choose Bf hBf using key
  exact ⟨Bf, hBf⟩
end ok
end NearbyCycles.IntegralMatrixAction₂
end
end
section

open NumberField
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open scoped Classical

noncomputable section
namespace NearbyCycles.KernelConvolutionOperator
open ChangeOfWeight Classicality Classicality.InteriorCohomologyKernel PhiModuleTheory.WeightedKernelStatements NearbyCycles.IntegralMatrixAction₂

def doubleConvolutionSum {𝒢 Mt : Type} [Mul 𝒢] [AddCommMonoid Mt] [Mul Mt] (s s' : Finset 𝒢) (g : 𝒢) (Bf Bf' : 𝒢 → Mt) (z : Mt) : Mt :=
  ∑ x ∈ s, ∑ y ∈ s', if x * y = g then Bf x * Bf' y else z

section gen
variable {A R Γ 𝒢 σ : Type} [CommRing A] [Group Γ] [Group 𝒢] (P : HeckeMonoidDatum Γ 𝒢 σ) (M : FiniteCoefficientModule A P.Δ)

theorem endConvolution_apply (Z Z' : 𝒢 →₀ Module.End A M.X) (g : 𝒢) (s s' : Finset 𝒢) (hs : Z.support ⊆ s)
    (hs' : Z'.support ⊆ s') :
    endConvolution P M Z Z' g = ∑ x ∈ s, ∑ y ∈ s', if x * y = g then Z x * Z' y else 0 := by
  unfold endConvolution
  rw [Finsupp.sum_of_support_subset Z hs _ (fun x _ => by simp), Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finsupp.sum_of_support_subset Z' hs' _ (fun y _ => by simp), Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finsupp.single_apply]

theorem endConvolution_eq_op_doubleSum {Mt Δt : Type} [AddCommMonoid Mt] [Mul Mt] (op : Mt → Δt → Module.End A M.X) (r : Δt) (zM : Mt)
    (hsum : ∀ (t : Finset 𝒢) (f : 𝒢 → Mt), op (∑ x ∈ t, f x) r = ∑ x ∈ t, op (f x) r) (hzM : op zM r = 0)
    (Z Z' : 𝒢 →₀ Module.End A M.X) (g : 𝒢) (s s' : Finset 𝒢) (hs : Z.support ⊆ s) (hs' : Z'.support ⊆ s')
    (Bf Bf' : 𝒢 → Mt) (hpt : ∀ x y, x * y = g → Z x * Z' y = op (Bf x * Bf' y) r) :
    endConvolution P M Z Z' g = op (doubleConvolutionSum s s' g Bf Bf' zM) r := by
  rw [endConvolution_apply P M Z Z' g s s' hs hs', doubleConvolutionSum, hsum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hsum]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs with h
  exacts [hpt x y h, hzM.symm]
end gen

theorem coeff_mul_sub {S 𝒢 : Type} [Field S] [Group 𝒢] (w w' : MonoidAlgebra S 𝒢) (g : 𝒢) (s s' : Finset 𝒢)
    (hs : w.coeff.support ⊆ s) (hs' : w'.coeff.support ⊆ s') :
    (w * w').coeff g = ∑ x ∈ s, ∑ y ∈ s', if x * y = g then w.coeff x * w'.coeff y else 0 := by
  rw [MonoidAlgebra.coeff_mul, Finsupp.sum_of_support_subset _ hs _ (fun x _ => by simp)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finsupp.sum_of_support_subset _ hs' _ (fun y _ => by simp)]

section abs
variable {G Mt En S : Type} [Group G] [Ring Mt] [Ring En] [Ring S] (ρ : G →* G) (Δ : Submonoid G) (op : Mt → Δ → En)

theorem pt_gen (hmul : ∀ B B' r r', op B r * op B' r' = op (B * B') (r * r')) (hzero : ∀ r, op 0 r = 0)
    (hcg : ∀ B (r r' : Δ), ρ r = ρ r' → op B r = op B r') {x y g : G} (hxy : x * y = g) {zx zy : En} {wx wy : S}
    {bx b'y : Mt} (hx : (zx = 0 ∧ wx = 0 ∧ bx = 0) ∨ ∃ r : Δ, ρ r = ρ x) (hzx : ∀ r : Δ, ρ r = ρ x → zx = op bx r)
    (hy : (zy = 0 ∧ wy = 0 ∧ b'y = 0) ∨ ∃ r : Δ, ρ r = ρ y) (hzy : ∀ r : Δ, ρ r = ρ y → zy = op b'y r) :
    (∀ r : Δ, ρ r = ρ g → zx * zy = op (bx * b'y) r) ∧ ((¬ ∃ r : Δ, ρ r = ρ g) → zx * zy = 0 ∧ wx * wy = 0) := by
  rcases hx with ⟨h1, h2, h3⟩ | ⟨rx, hrx⟩
  · subst h1 h2 h3
    exact ⟨fun r _ => by rw [zero_mul, zero_mul, hzero], fun _ => ⟨zero_mul _, zero_mul _⟩⟩
  rcases hy with ⟨h1, h2, h3⟩ | ⟨ry, hry⟩
  · subst h1 h2 h3
    exact ⟨fun r _ => by rw [mul_zero, mul_zero, hzero], fun _ => ⟨mul_zero _, mul_zero _⟩⟩
  have hp : ρ ((rx * ry : Δ) : G) = ρ g := by rw [Submonoid.coe_mul, map_mul, hrx, hry, ← map_mul, hxy]
  refine ⟨fun r hr => ?_, fun hn => absurd ⟨rx * ry, hp⟩ hn⟩
  rw [hzx rx hrx, hzy ry hry, hmul]
  exact hcg _ _ _ (hp.trans hr.symm)

end abs

theorem zero_gen {G R : Type} [Group G] [Ring R] {g : G} (A A' : Finset G) (f : G → G → R)
    (h : ∀ x y, x * y = g → f x y = 0) : (∑ x ∈ A, ∑ y ∈ A', if x * y = g then f x y else 0) = 0 :=
  Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by
    split_ifs with hxy
    exacts [h x y hxy, rfl]

section cnv
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  [IsDiscreteValuationRing (OE E)] [IsLocalRing (PS E 2)] {F : UnitaryHeckeFrame l E L q U} (D : ClassicalWeightData F)

def HasIntegralMatrices (i : ℕ) (w : MonoidAlgebra (Ql l) (F.Lc.G (2 * Rank.r)))
    (Z : F.Lc.G (2 * Rank.r) →₀ Module.End (PS E 2) (D.V.q i).X)
    (Bf : F.Lc.G (2 * Rank.r) → Matrix (Fin D.d) (Fin D.d) (OE E)) : Prop := ∀ x,
  (Bf x).map (fun o => (o : Ql l)) = w.coeff x • D.LocalWeightRep (PhiModuleTheory.LocalFactorProjections.prV F x) ∧
  ((Z x = 0 ∧ w.coeff x = 0 ∧ Bf x = 0) ∨
    ∃ r : F.Pt.Δ, PhiModuleTheory.LocalFactorProjections.pjR F.Lc F.v₀ _ (r : F.Lc.G (2 * Rank.r)) = PhiModuleTheory.LocalFactorProjections.pjR F.Lc F.v₀ _ x) ∧
  ∀ r : F.Pt.Δ, PhiModuleTheory.LocalFactorProjections.pjR F.Lc F.v₀ _ (r : F.Lc.G (2 * Rank.r)) = PhiModuleTheory.LocalFactorProjections.pjR F.Lc F.v₀ _ x →
    Z x = opK D i (Bf x) r

variable {μ : F.Lc.Emb → Fin (2 * Rank.r) → ℤ} (hF : F.Ok) (hD : D.Ok μ) {i : ℕ}
  {w w' : MonoidAlgebra (Ql l) (F.Lc.G (2 * Rank.r))} {Z Z' : F.Lc.G (2 * Rank.r) →₀ Module.End (PS E 2) (D.V.q i).X}
  {Bf Bf' : F.Lc.G (2 * Rank.r) → Matrix (Fin D.d) (Fin D.d) (OE E)}

include hF hD in
theorem pt_mul (hB : HasIntegralMatrices D i w Z Bf) (hB' : HasIntegralMatrices D i w' Z' Bf') {g x y : F.Lc.G (2 * Rank.r)} (hxy : x * y = g) :
    (∀ r : F.Pt.Δ, PhiModuleTheory.LocalFactorProjections.pjR F.Lc F.v₀ _ (r : F.Lc.G (2 * Rank.r)) = PhiModuleTheory.LocalFactorProjections.pjR F.Lc F.v₀ _ g →
      Z x * Z' y = opK D i (Bf x * Bf' y) r) ∧
    ((¬ ∃ r : F.Pt.Δ, PhiModuleTheory.LocalFactorProjections.pjR F.Lc F.v₀ _ (r : F.Lc.G (2 * Rank.r)) = PhiModuleTheory.LocalFactorProjections.pjR F.Lc F.v₀ _ g) →
      Z x * Z' y = 0 ∧ w.coeff x * w'.coeff y = 0) :=
  pt_gen (PhiModuleTheory.LocalFactorProjections.pjR F.Lc F.v₀ (2 * Rank.r)) F.Pt.Δ (opK D i) (NearbyCycles.IntegralMatrixAction₂.kernelOperator_mul₂ D i) (NearbyCycles.IntegralMatrixAction₂.kernelOperator_zero₂ D i)
    (fun B _ _ h => NearbyCycles.IntegralMatrixAction₂.kernelOperator_congr_act D i B (NearbyCycles.IntegralMatrixAction₂.act_congr D hF hD h)) hxy (hB x).2.1 (hB x).2.2
    (hB' y).2.1 (hB' y).2.2

omit [IsDiscreteValuationRing (OE E)] [IsLocalRing (PS E 2)] in
theorem map_doubleSum_eq_coeff_smul (hB : HasIntegralMatrices D i w Z Bf) (hB' : HasIntegralMatrices D i w' Z' Bf') (g : F.Lc.G (2 * Rank.r)) :
    (doubleConvolutionSum (Z.support ∪ w.coeff.support) (Z'.support ∪ w'.coeff.support) g Bf Bf' 0).map (fun o => (o : Ql l)) =
      (w * w').coeff g • D.LocalWeightRep (PhiModuleTheory.LocalFactorProjections.prV F g) := by
  rw [doubleConvolutionSum, NearbyCycles.IntegralMatrixAction₂.map_eq, map_sum,
    coeff_mul_sub w w' g (Z.support ∪ w.coeff.support) (Z'.support ∪ w'.coeff.support)
      Finset.subset_union_right Finset.subset_union_right, Finset.sum_smul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs with hxy
  · rw [map_mul, ← NearbyCycles.IntegralMatrixAction₂.map_eq, ← NearbyCycles.IntegralMatrixAction₂.map_eq, (hB x).1, (hB' y).1, smul_mul_smul_comm,
      ← map_mul D.LocalWeightRep, ← map_mul (PhiModuleTheory.LocalFactorProjections.prV F), hxy]
  · rw [map_zero, zero_smul]

include hF hD in
theorem endConvolution_eq_opK (hB : HasIntegralMatrices D i w Z Bf) (hB' : HasIntegralMatrices D i w' Z' Bf') {g : F.Lc.G (2 * Rank.r)} (r : F.Pt.Δ)
    (hr : PhiModuleTheory.LocalFactorProjections.pjR F.Lc F.v₀ _ (r : F.Lc.G (2 * Rank.r)) = PhiModuleTheory.LocalFactorProjections.pjR F.Lc F.v₀ _ g) :
    endConvolution F.Pt (D.V.q i) Z Z' g = opK D i (doubleConvolutionSum (Z.support ∪ w.coeff.support) (Z'.support ∪ w'.coeff.support) g Bf Bf' 0) r :=
  endConvolution_eq_op_doubleSum F.Pt (D.V.q i) (opK D i) r 0 (fun t f => NearbyCycles.IntegralMatrixAction₂.kernelOperator_sum D i t f r) (NearbyCycles.IntegralMatrixAction₂.kernelOperator_zero₂ D i r) Z Z' g _ _ Finset.subset_union_left Finset.subset_union_left Bf Bf'
    fun _ _ h => (pt_mul D hF hD hB hB' h).1 r hr

include hF hD in
theorem endConvolution_eq_zero_and_coeff_eq_zero (hB : HasIntegralMatrices D i w Z Bf) (hB' : HasIntegralMatrices D i w' Z' Bf') {g : F.Lc.G (2 * Rank.r)}
    (h0 : ¬ ∃ r : F.Pt.Δ, PhiModuleTheory.LocalFactorProjections.pjR F.Lc F.v₀ _ (r : F.Lc.G (2 * Rank.r)) = PhiModuleTheory.LocalFactorProjections.pjR F.Lc F.v₀ _ g) :
    endConvolution F.Pt (D.V.q i) Z Z' g = 0 ∧ (w * w').coeff g = 0 :=
  ⟨(endConvolution_apply F.Pt (D.V.q i) Z Z' g (Z.support ∪ w.coeff.support) (Z'.support ∪ w'.coeff.support)
      Finset.subset_union_left Finset.subset_union_left).trans
    (zero_gen _ _ (fun x y => Z x * Z' y) fun _ _ h => ((pt_mul D hF hD hB hB' h).2 h0).1),
   (coeff_mul_sub w w' g (Z.support ∪ w.coeff.support) (Z'.support ∪ w'.coeff.support)
      Finset.subset_union_right Finset.subset_union_right).trans
    (zero_gen _ _ (fun x y => w.coeff x * w'.coeff y) fun _ _ h => ((pt_mul D hF hD hB hB' h).2 h0).2)⟩
end cnv
end NearbyCycles.KernelConvolutionOperator

namespace NearbyCycles

theorem kernelWeightAdd_holds : PhiModuleTheory.WeightedKernelStatements.KernelWeightAdd := by
  intro _ l _ E L _ _ q U _ _ F D μ hF hD i w w' Z Z' hw hw'
  obtain ⟨Bf, hBf⟩ := NearbyCycles.IntegralMatrixAction₂.exists_matrix_of_weight D hF hD hw
  obtain ⟨Bf', hBf'⟩ := NearbyCycles.IntegralMatrixAction₂.exists_matrix_of_weight D hF hD hw'
  intro g
  by_cases h0 : ∃ r : F.Pt.Δ, PhiModuleTheory.LocalFactorProjections.pjR F.Lc F.v₀ _ (r : F.Lc.G (2 * Rank.r)) = PhiModuleTheory.LocalFactorProjections.pjR F.Lc F.v₀ _ g
  · obtain ⟨r, hr⟩ := h0
    right
    refine ⟨Bf g + Bf' g, r, hr, ?_, ?_⟩
    · rw [NearbyCycles.IntegralMatrixAction₂.map_eq, map_add, ← NearbyCycles.IntegralMatrixAction₂.map_eq, ← NearbyCycles.IntegralMatrixAction₂.map_eq, (hBf g).1, (hBf' g).1,
        MonoidAlgebra.coeff_add, Finsupp.add_apply, add_smul]
    · rw [Finsupp.add_apply, (hBf g).2.2 r hr, (hBf' g).2.2 r hr, NearbyCycles.IntegralMatrixAction₂.kernelOperator_add₃]
  · left
    have h1 := (hBf g).2.1.resolve_right h0
    have h2 := (hBf' g).2.1.resolve_right h0
    refine ⟨?_, ?_⟩
    · simp only [Finsupp.add_apply, h1.1, h2.1, add_zero]
    · rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, h1.2.1, h2.2.1, add_zero]

theorem kernelWeightConvolution_holds : PhiModuleTheory.WeightedKernelStatements.KernelWeightConvolution := by
  intro _ l _ E L _ _ q U _ _ F D μ hF hD i w w' Z Z' hw hw'
  obtain ⟨Bf, hBf⟩ := NearbyCycles.IntegralMatrixAction₂.exists_matrix_of_weight D hF hD hw
  obtain ⟨Bf', hBf'⟩ := NearbyCycles.IntegralMatrixAction₂.exists_matrix_of_weight D hF hD hw'
  intro g
  by_cases h0 : ∃ r : F.Pt.Δ, PhiModuleTheory.LocalFactorProjections.pjR F.Lc F.v₀ _ (r : F.Lc.G (2 * Rank.r)) = PhiModuleTheory.LocalFactorProjections.pjR F.Lc F.v₀ _ g
  · obtain ⟨r, hr⟩ := h0
    exact Or.inr ⟨_, r, hr, NearbyCycles.KernelConvolutionOperator.map_doubleSum_eq_coeff_smul D hBf hBf' g, NearbyCycles.KernelConvolutionOperator.endConvolution_eq_opK D hF hD hBf hBf' r hr⟩
  · exact Or.inl (NearbyCycles.KernelConvolutionOperator.endConvolution_eq_zero_and_coeff_eq_zero D hF hD hBf hBf' h0)

end NearbyCycles
end
end
