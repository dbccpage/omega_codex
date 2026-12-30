import Gln.Reciprocity.RegularWeight.Families.ClassicalModules.LatticeFiniteness
import Gln.Reciprocity.RegularWeight.Families.Distributions.TorsionCokernel
import Gln.Reciprocity.RegularWeight.Analysis.BinomialWeights.CoefficientRing
import Gln.Reciprocity.RegularWeight.Families.DistributionModules.UnitriangularMinors
section

noncomputable section
namespace ChangeOfWeight.LeftInverseOverPID
open Module

theorem exists_projection_smul_of_smithNormalForm {O : Type} [CommRing O] [IsDomain O] {M : Type} [AddCommGroup M] [Module O M]
    {J : Type} (N : Submodule O M) {n : ℕ} (sn : Basis.SmithNormalForm N J n) :
    ∃ (d : O) (P : M →ₗ[O] N), d ≠ 0 ∧ ∀ y : N, P y = d • y := by
  classical
  let c : Fin n → O := fun i => ∏ j ∈ Finset.univ.erase i, sn.a j
  let P : M →ₗ[O] N := ∑ i, (c i • sn.bM.coord (sn.f i)).smulRight (sn.bN i)
  have key : ∀ i', P (sn.bN i') = (∏ j, sn.a j) • sn.bN i' := by
    intro i'
    simp only [P]
    rw [LinearMap.sum_apply, Finset.sum_eq_single i']
    · simp only [LinearMap.smulRight_apply, LinearMap.smul_apply, Basis.coord_apply, sn.snf i',
        map_smul, Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]
      rw [smul_smul, mul_comm, Finset.prod_erase_mul _ _ (Finset.mem_univ i')]
    · intro i _ hi
      have hne : sn.f i' ≠ sn.f i := fun h => hi (sn.f.injective h).symm
      simp only [LinearMap.smulRight_apply, LinearMap.smul_apply, Basis.coord_apply, sn.snf i',
        map_smul, Basis.repr_self, Finsupp.single_apply, if_neg hne, smul_eq_mul,
        mul_zero, zero_smul, smul_zero]
    · intro h; exact absurd (Finset.mem_univ i') h
  refine ⟨∏ j, sn.a j, P, ?_, ?_⟩
  · rw [Finset.prod_ne_zero_iff]
    intro i _ h0
    apply sn.bN.ne_zero i
    apply Subtype.ext
    rw [sn.snf i, h0, zero_smul]
    rfl
  · have h : P ∘ₗ N.subtype = (∏ j, sn.a j) • LinearMap.id :=
      sn.bN.ext fun i => by simpa using key i
    intro y
    simpa using LinearMap.congr_fun h y

theorem leftInverseUpToScalar_holds : ChangeOfWeight.LoCc.LeftInverseUpToScalar := by
  intro O _ _ _ X _ _ _ ι R hR
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := O) (M := X)
  let J : Finset ι := s.biUnion fun g => (R g).support
  have hsup : ∀ x, R x ∈ Finsupp.supported O O (J : Set ι) := by
    intro x
    have hx : x ∈ Submodule.span O (s : Set X) := hs ▸ Submodule.mem_top
    have hle : Submodule.map R (Submodule.span O (s : Set X)) ≤ Finsupp.supported O O (J : Set ι) := by
      rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨g, hg, rfl⟩
      rw [SetLike.mem_coe, Finsupp.mem_supported]
      intro i hi
      exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨g, hg, hi⟩)
    exact hle (Submodule.mem_map_of_mem hx)
  let ρ : (ι →₀ O) →ₗ[O] (J →₀ O) := Finsupp.lcomapDomain Subtype.val Subtype.val_injective
  have hinj : Function.Injective (ρ ∘ₗ R) := by
    intro x y hxy
    apply hR
    ext i
    by_cases hi : i ∈ J
    · have := DFunLike.congr_fun hxy ⟨i, hi⟩
      simpa [ρ] using this
    · rw [(Finsupp.mem_supported' _ _).1 (hsup x) i hi, (Finsupp.mem_supported' _ _).1 (hsup y) i hi]
  let N := LinearMap.range (ρ ∘ₗ R)
  obtain ⟨n, sn⟩ := Submodule.smithNormalForm (Finsupp.basisSingleOne : Basis J O (J →₀ O)) N
  obtain ⟨d, P', hd, hP'⟩ := exists_projection_smul_of_smithNormalForm N sn
  let e := LinearEquiv.ofInjective (ρ ∘ₗ R) hinj
  refine ⟨d, e.symm.toLinearMap ∘ₗ P' ∘ₗ ρ, hd, fun x => ?_⟩
  have h1 : ρ (R x) = ((e x : N) : J →₀ O) := rfl
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [h1, hP', map_smul, LinearEquiv.symm_apply_apply]

end ChangeOfWeight.LeftInverseOverPID
end
end
section

noncomputable section
namespace ChangeOfWeight.LeftInverseOverPID
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.LoFn ChangeOfWeight.LoCm ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.MinorMonomialLattice PhiModuleTheory.D Matrix

theorem mapMatrix_umat₂ {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') {m : ℕ} (ϖ : R) (s : ℕ)
    (y : ChangeOfWeight.UnipotentCoordinates.PositiveRoot m → R) : f.mapMatrix (ScaledUnipotentMatrix ϖ s y) = ScaledUnipotentMatrix (f ϖ) s (fun α => f (y α)) := by
  ext i j
  rcases lt_trichotomy i j with h | rfl | h
  · rw [RingHom.mapMatrix_apply, Matrix.map_apply, umat_apply_of_lt _ _ _ h, umat_apply_of_lt _ _ _ h]
    simp
  · simp [(isUni_umat ϖ s y).2 i, (isUni_umat (f ϖ) s fun α => f (y α)).2 i]
  · simp [(isUni_umat ϖ s y).1 h, (isUni_umat (f ϖ) s fun α => f (y α)).1 h]

section
variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O} {s : ℕ} {S : Finset L.Emb}

variable (L s S) in
abbrev CosetPolynomials : Type := Cos L s → MvPolynomial (PositiveRootVariables L S) O

def evPt (p : Pt L s S) : CosetPolynomials L s S →ₐ[O] O :=
  (MvPolynomial.aeval fun v : PositiveRootVariables L S => p.2 v.1 v.2).comp
    (Pi.evalAlgHom O (fun _ => MvPolynomial (PositiveRootVariables L S) O) p.1)

variable (s) in
def genericPointMatrix (e : S) : Matrix (Fin L.m) (Fin L.m) (CosetPolynomials L s S) :=
  Matrix.of (fun i j (c : Cos L s) => MvPolynomial.C (((L.τ e).mapMatrix c.rep : Matrix (Fin L.m) (Fin L.m) O) i j)) *
    ScaledUnipotentMatrix (fun _ => MvPolynomial.C (L.τ e L.ϖp)) s (fun α _ => MvPolynomial.X (e, α))

theorem mapMatrix_evPt_genericPointMatrix (p : Pt L s S) (e : S) :
    ((evPt p : CosetPolynomials L s S →ₐ[O] O) : CosetPolynomials L s S →+* O).mapMatrix (genericPointMatrix s e) = pointMatrixIntegral p e := by
  rw [genericPointMatrix, map_mul, mapMatrix_umat₂]
  unfold pointMatrixIntegral
  congr 1
  · ext i j
    simp [evPt]
  · congr 1
    · simp [evPt]
    · funext α
      simp [evPt]

theorem clFn_ev (lam : L.Emb → Fin L.m → ℤ) (c : ∀ e : S, Mono (wMult (lam e))) :
    ∃ Q : CosetPolynomials L s S, ∀ p, clFn lam s S c p = evPt p Q := by
  refine ⟨∏ e : S, minorMonomial (wMult (lam e)) (c e) (genericPointMatrix s e), fun p => ?_⟩
  rw [map_prod]
  unfold clFn
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [← mapMatrix_evPt_genericPointMatrix p e, minorMonomial_mapMatrix₂]
  rfl

theorem row_of_pol [Finite (Cos L s)] (Q : CosetPolynomials L s S) :
    ∃ T : CosetMonomialIndex L s S →₀ O, ∀ p, evPt p Q = T.sum fun l t => t * cosetMonomialValue L s S O l p := by
  classical
  have := Fintype.ofFinite (Cos L s)
  refine ⟨∑ c, ∑ m ∈ (Q c).support, Finsupp.single (c, m) (MvPolynomial.coeff m (Q c)), fun p => ?_⟩
  have h0 : ∀ l : CosetMonomialIndex L s S, (0 : O) * cosetMonomialValue L s S O l p = 0 := fun _ => zero_mul _
  have h1 : ∀ (l : CosetMonomialIndex L s S) (a b : O), (a + b) * cosetMonomialValue L s S O l p =
      a * cosetMonomialValue L s S O l p + b * cosetMonomialValue L s S O l p := fun _ _ _ => add_mul _ _ _
  rw [← Finsupp.sum_finsetSum_index (h := fun l t => t * cosetMonomialValue L s S O l p) h0 h1]
  have hT : ∀ c, (∑ m ∈ (Q c).support, Finsupp.single (c, m) (MvPolynomial.coeff m (Q c))).sum
      (fun l t => t * cosetMonomialValue L s S O l p) =
      ∑ m ∈ (Q c).support, MvPolynomial.coeff m (Q c) * cosetMonomialValue L s S O (c, m) p := by
    intro c
    rw [← Finsupp.sum_finsetSum_index (h := fun l t => t * cosetMonomialValue L s S O l p) h0 h1]
    exact Finset.sum_congr rfl fun m _ =>
      Finsupp.sum_single_index (h := fun l t => t * cosetMonomialValue L s S O l p) (h0 _)
  simp only [hT]
  rw [Finset.sum_eq_single p.1]
  · simp only [cosetMonomialValue, if_true]
    simp only [evPt, AlgHom.comp_apply, Pi.evalAlgHom_apply, Finsupp.prod, Algebra.algebraMap_self,
      RingHom.id_apply]
    exact MvPolynomial.eval_eq (fun v : PositiveRootVariables L S => p.2 v.1 v.2) (Q p.1)
  · intro c _ hc
    refine Finset.sum_eq_zero fun m _ => ?_
    simp [cosetMonomialValue, Ne.symm hc]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem row_of_mem [Finite (Cos L s)] (lam : L.Emb → Fin L.m → ℤ) {f : PointFunctionSpace L s S O}
    (hf : f ∈ classicalSpace lam s S) : ∃ T : CosetMonomialIndex L s S →₀ O, ∀ p, f p = T.sum fun l t => t * cosetMonomialValue L s S O l p := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    obtain ⟨Q, hQ⟩ := clFn_ev lam c
    obtain ⟨T, hT⟩ := row_of_pol (L := L) (s := s) (S := S) Q
    exact ⟨T, fun p => (hQ p).trans (hT p)⟩
  | zero => exact ⟨0, fun p => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨T1, h1⟩ := hx
    obtain ⟨T2, h2⟩ := hy
    refine ⟨T1 + T2, fun p => ?_⟩
    rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _), Pi.add_apply, h1, h2]
  | smul a x _ hx =>
    obtain ⟨T, hT⟩ := hx
    refine ⟨a • T, fun p => ?_⟩
    rw [Finsupp.sum_smul_index' (fun _ => zero_mul _), Pi.smul_apply, hT, smul_eq_mul, Finsupp.mul_sum]
    simp only [smul_eq_mul, mul_assoc]

end

end ChangeOfWeight.LeftInverseOverPID
end
end
section

namespace ChangeOfWeight.LoCc

theorem rowPHolds : ClassicalMonomialExpansion := by
  intro F _ O _ L s ϖ hL S μ h
  have : Finite (ChangeOfWeight.UnipotentCoordinates.Cos L s) := hL.hyp.fin
  exact ChangeOfWeight.LeftInverseOverPID.row_of_mem μ h.2

theorem linPHolds : LeftInverseUpToScalar := ChangeOfWeight.LeftInverseOverPID.leftInverseUpToScalar_holds

end ChangeOfWeight.LoCc

end
section

noncomputable section
namespace ChangeOfWeight.LoCc
open ChangeOfWeight PhiModuleTheory.D

theorem imLHolds : ImL := by
  intro A Δ _ _ 𝔪 p c M V g hN hA hV hVF hMF hc
  have hR := StableRangeStrictLift.isStableSubmodule_range M V g
  refine ⟨stableQuotientFiltered V _ hR, ⟨StableRangeStrictLift.liftH M V g hN, SmallSlopeQuotientStep.prH V _ hR, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
  · exact Submodule.mkQ_surjective _
  · show LinearMap.range ((LinearMap.ker g.1).liftQ g.1 le_rfl) = LinearMap.ker (LinearMap.range g.1).mkQ
    rw [Submodule.range_liftQ, Submodule.ker_mkQ]
  · exact StableRangeStrictLift.strict M V g hN 𝔪 hVF hMF
  · intro i
    refine ⟨i, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨v, hv, rfl⟩
  · intro x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change Submodule.Quotient.mk (((p : ℕ) : A) ^ c • y) = (0 : V.X ⧸ LinearMap.range g.1)
    exact (Submodule.Quotient.mk_eq_zero _).2 (hc _)

end ChangeOfWeight.LoCc

end
end
section

noncomputable section
namespace ChangeOfWeight
open ChangeOfWeight.BinomialWeightCongruence ChangeOfWeight.BinomialWeightLine ChangeOfWeight.AlgebraicCharacterApproximation IsLocalRing PhiModuleTheory.D

theorem kapExHolds : ChangeOfWeight.T.KapEx := by
  intro F _ _ O _ L s ϖ S A _ _ _ r σ p hh e c₁ d u uB ν₀ δ hL hA hS hc1 hd hcs hσ hcong
  have : CharZero O := ⟨fun a b hab => by
    have := congrArg (fun x : O => (x : F)) hab
    simpa using this⟩
  have := hL.cpl
  have := hA.cpl
  have := hA.noe
  have := hA.fin
  have hϖ := hL.ne
  let H : Subgroup (S × Fin L.m → Oˣ) := gSub (S := S) ϖ (c₁ + 1 + d) δ
  have hle : ∀ i, H ≤ goodSub ϖ (c₁ + 1 + d) (dExp (S := S) (δ i)) := fun i => iInf_le _ i
  let bw : Fin r → (H →* Aˣ) := fun i => ((Units.map (evSer (maximalIdeal A) (hσ i)).toMonoidHom).comp
    (binWeight p e c₁ d uB hS hϖ hd 0 (dExp (S := S) (δ i)))).comp (Subgroup.inclusion (hle i))
  refine ⟨H, (kapPow (A := A) (dExp (S := S) ν₀)).comp H.subtype * ∏ i, bw i, ⟨?_, ?_, ?_⟩⟩
  · refine isAnalyticJointWeight_mul ?_ (isAnalyticJointWeight_prod _ _ (fun i _ => isAnalyticJointWeight_comp_inclusion (hle i)
      (binWeight_isAnalytic p e c₁ d uB hS hϖ hd 0 _ _ (evSer_C _ (hσ i)) (fun f hf => evSer_max (hσ i) f hf))))
    exact isAnalyticJointWeight_comp_inclusion (le_top : H ≤ ⊤) (kapAlg O A ϖ (c₁ + 1 + d) (S × Fin L.m) (dExp (S := S) ν₀) hL.cpl hA.cpl
      hA.mem)
  · exact containsUnitParts_gSub δ hcs hcong
  · intro n x
    have hI : ∀ i : Fin r, σ i - algebraMap O A (ϖ ^ c₁ * (n i : O)) ∈ parI σ r (parameterValues A ϖ c₁ n) :=
      fun i => Ideal.subset_span ⟨i, i.isLt, by simp [parameterValues]⟩
    have hb : ∀ i, Units.map (Ideal.Quotient.mk (parI σ r (parameterValues A ϖ c₁ n))).toMonoidHom (bw i x) =
        kapPow (A := A ⧸ parI σ r (parameterValues A ϖ c₁ n)) (n i • dExp (S := S) (δ i)) x.1 := fun i =>
      binWeight_mod_eq_kapPow p e c₁ d uB hS hϖ hd hc1 (dExp (S := S) (δ i)) (hσ i) hA.mem _ (n i) (hI i) ⟨x.1, hle i x.2⟩
    have key : Units.map (Ideal.Quotient.mk (parI σ r (parameterValues A ϖ c₁ n))).toMonoidHom
        (((kapPow (A := A) (dExp (S := S) ν₀)).comp H.subtype * ∏ i, bw i) x) =
        kapPow (A := A ⧸ parI σ r (parameterValues A ϖ c₁ n)) (fun q : S × Fin L.m => wtN ν₀ δ n q.1.1 q.2.rev) x.1 := by
      rw [MonoidHom.mul_apply, MonoidHom.finsetProd_apply, map_mul, map_prod, MonoidHom.comp_apply, kapPow_mk,
        Finset.prod_congr rfl (fun i _ => hb i), ← kapPow_sum]
      change kapPow (dExp (S := S) ν₀) x.1 * _ = _
      rw [← kapPow_add]
      congr 2
      funext q
      simp [wtN, dExp, Finset.sum_apply]
    have := congrArg Units.val key
    exact this

end ChangeOfWeight
end
end
