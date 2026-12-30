import Gln.Reciprocity.RegularWeight.HeckeAlgebras.CosetSums.TranslatesAndDiamonds
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.NormValuationInequality
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.PatchedHeckeAlgebra
section

open ArithmeticGroupCohomology (Level dbl transl)
open scoped Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace TranslationPushforwardHecke
variable {G : Type} [Group G] {V : Type} [AddCommGroup V]

theorem transl_multisetSum_apply (X : Multiset G) (F : G → V) (g : G) :
    transl V (NormFunctor.opS ℤ X) F g = (X.map fun h => F (g * h)).sum := by
  unfold NormFunctor.opS
  induction X using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, map_add, LinearMap.add_apply, Pi.add_apply, ih,
      ArithmeticGroupCohomology.transl_single, one_smul]

theorem transl_map {P G' : Type} [Group P] [Group G'] (φ₁ : P →* G) (φ₂ : P →* G') (y : MonoidAlgebra ℤ P)
    (F₁ : G → V) (F₂ : G' → V) (x : G) (g : G') (h : ∀ p, F₁ (x * φ₁ p) = F₂ (g * φ₂ p)) :
    transl V (MonoidAlgebra.mapDomain φ₁ y) F₁ x = transl V (MonoidAlgebra.mapDomain φ₂ y) F₂ g := by
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    simp only [MonoidAlgebra.mapDomain_add, map_add, LinearMap.add_apply, Pi.add_apply, ha, hb]
  | single p r => simp only [MonoidAlgebra.mapDomain_single, ArithmeticGroupCohomology.transl_single, h]

theorem mem_sub_iff {K : Subgroup G} {F : G → V} : F ∈ (Level.triv ℤ K).sub V ↔ ∀ k ∈ K, ∀ g, F (g * k) = F g := by
  constructor
  · intro hF k hk g
    have := hF ⟨k, hk⟩ g
    have e : ((Level.triv ℤ K).χ ⟨k, hk⟩).val = 1 := rfl
    rw [e, one_smul] at this
    exact this
  · intro hF k g
    have e : ((Level.triv ℤ K).χ k).val = 1 := rfl
    rw [e, one_smul]
    exact hF k.1 k.2 g

theorem transl_ideal {K : Subgroup G} {T : MonoidAlgebra ℤ G} (hT : T ∈ (Level.triv ℤ K).ideal) {F : G → V}
    (hF : ∀ k ∈ K, ∀ g, F (g * k) = F g) : transl V T F = 0 :=
  (Level.mem_sub _).1 (mem_sub_iff.2 hF) T hT

theorem transl_congr {K : Subgroup G} {T T' : MonoidAlgebra ℤ G} (hT : T - T' ∈ (Level.triv ℤ K).ideal) {F : G → V}
    (hF : ∀ k ∈ K, ∀ g, F (g * k) = F g) : transl V T F = transl V T' F := by
  have := transl_ideal hT hF
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at this
  exact this

theorem ideal_mono {K K' : Subgroup G} (h : K ≤ K') : (Level.triv ℤ K).ideal ≤ (Level.triv ℤ K').ideal :=
  Ideal.span_le.2 (by rintro _ ⟨k, rfl⟩; exact Ideal.subset_span ⟨⟨k.1, h k.2⟩, rfl⟩)

theorem cong_mul' (L : Level ℤ G) {x x' y y' : MonoidAlgebra ℤ G} (hx : x - x' ∈ L.ideal) (hy : y - y' ∈ L.ideal)
    (h : y' ∈ L.hecke) : x * y - x' * y' ∈ L.ideal := by
  have e : x * y - x' * y' = x * (y - y') + (x - x') * y' := by noncomm_ring
  rw [e]; exact add_mem (L.ideal.mul_mem_left _ hy) (h _ hx)

theorem gen_mem {K : Subgroup G} {k : G} (hk : k ∈ K) :
    MonoidAlgebra.single k (1 : ℤ) - 1 ∈ (Level.triv ℤ K).ideal := by
  rw [MonoidAlgebra.one_def]
  exact Ideal.subset_span ⟨⟨k, hk⟩, rfl⟩

section push
variable {H : Type} [Group H]

theorem dbl_one (φ : H →* G) (K : Subgroup H) (K₂ : Subgroup G) (hK : ∀ k ∈ K, φ k ∈ K₂) :
    dbl ℤ φ K 1 - 1 ∈ (Level.triv ℤ K₂).ideal := by
  have ho : MulAction.orbit K ((1 : H) : H ⧸ K) = {((1 : H) : H ⧸ K)} := by
    ext x
    simp only [MulAction.mem_orbit_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨k, rfl⟩
      show ((k.1 * 1 : H) : H ⧸ K) = _
      exact QuotientGroup.eq.2 (by simpa using k.2)
    · rintro rfl; exact ⟨1, one_smul _ _⟩
  unfold ArithmeticGroupCohomology.dbl
  rw [ho, finsum_mem_singleton]
  have hout : ((1 : H) : H ⧸ K).out ∈ K := by
    have := QuotientGroup.eq.1 (Quotient.out_eq' ((1 : H) : H ⧸ K))
    simpa using this
  rw [MonoidAlgebra.one_def]
  exact WeightedShifting.ResidueCardinalityCongruence.single_sub_single_mem_triv_ideal₃ K₂ (by simpa using hK _ hout)

theorem comm_push (φ : H →* G) (k' : G) (hc : ∀ h, Commute k' (φ h)) (d : MonoidAlgebra ℤ H) :
    MonoidAlgebra.single k' (1 : ℤ) * MonoidAlgebra.mapDomain φ d = MonoidAlgebra.mapDomain φ d * MonoidAlgebra.single k' 1 := by
  induction d using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [MonoidAlgebra.mapDomain_add, mul_add, add_mul, ha, hb]
  | single h r =>
    rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, (hc h).eq]
    simp

theorem dbl_push_hecke (φ : H →* G) (K : Subgroup H) (K₂ : Subgroup G) (δ : H) (hK : ∀ k ∈ K, φ k ∈ K₂)
    (hdec : ∀ k ∈ K₂, ∃ κ ∈ K, ∃ k' ∈ K₂, k = φ κ * k' ∧ ∀ h, Commute k' (φ h)) :
    dbl ℤ φ K δ ∈ (Level.triv ℤ K₂).hecke := by
  set d := dbl ℤ (MonoidHom.id H) K δ
  have e : dbl ℤ φ K δ = MonoidAlgebra.mapDomain φ d := by rw [WeightedShifting.ResidueCardinalityCongruence.map_dbl, MonoidHom.comp_id]
  have hd : d ∈ (Level.triv ℤ K).hecke := by
    by_cases hO : (MulAction.orbit K (δ : H ⧸ K)).Finite
    · exact WeightedShifting.CosetSumHecke.dbl_hecke K δ hO
    · have : d = 0 := by
        show ArithmeticGroupCohomology.dbl ℤ (MonoidHom.id H) K δ = 0
        unfold ArithmeticGroupCohomology.dbl
        have hs : (MulAction.orbit K (δ : H ⧸ K) ∩ Function.support fun h : H ⧸ K =>
            MonoidAlgebra.single ((MonoidHom.id H) h.out) (1 : ℤ)).Infinite := by
          have : Function.support (fun h : H ⧸ K => MonoidAlgebra.single ((MonoidHom.id H) h.out) (1 : ℤ)) = Set.univ :=
            Set.eq_univ_of_forall fun h => by simp
          rw [this, Set.inter_univ]; exact hO
        exact finsum_mem_eq_zero_of_infinite hs
      rw [this]; exact zero_mem _
  rw [e]
  refine WeightedShifting.CosetSumHecke.hecke_of K₂ fun k hk => ?_
  obtain ⟨κ, hκ, k', hk', rfl, hc⟩ := hdec k hk
  have h1 : MonoidAlgebra.mapDomain φ ((MonoidAlgebra.single κ (1 : ℤ) - 1) * d) ∈ (Level.triv ℤ K₂).ideal :=
    WeightedShifting.ResidueCardinalityCongruence.mapDomain_mem_triv_ideal φ K K₂ hK (hd _ (gen_mem hκ))
  have e2 : MonoidAlgebra.mapDomain φ ((MonoidAlgebra.single κ (1 : ℤ) - 1) * d) =
      MonoidAlgebra.single (φ κ) 1 * MonoidAlgebra.mapDomain φ d - MonoidAlgebra.mapDomain φ d := by
    show MonoidAlgebra.mapDomainAlgHom ℤ ℤ φ _ = _
    rw [map_mul, map_sub, map_one, sub_mul, one_mul]
    simp [MonoidAlgebra.mapDomain_single]
  rw [e2] at h1
  have e3 : MonoidAlgebra.single (φ κ * k') (1 : ℤ) * MonoidAlgebra.mapDomain φ d - MonoidAlgebra.mapDomain φ d =
      MonoidAlgebra.single (φ κ) 1 * (MonoidAlgebra.mapDomain φ d * (MonoidAlgebra.single k' 1 - 1)) +
        (MonoidAlgebra.single (φ κ) 1 * MonoidAlgebra.mapDomain φ d - MonoidAlgebra.mapDomain φ d) := by
    have : MonoidAlgebra.single (φ κ * k') (1 : ℤ) = MonoidAlgebra.single (φ κ) 1 * MonoidAlgebra.single k' 1 := by
      rw [MonoidAlgebra.single_mul_single, one_mul]
    rw [this, mul_assoc, comm_push φ k' hc d]
    noncomm_ring
  rw [e3]
  exact add_mem (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (gen_mem hk'))) h1
end push
end TranslationPushforwardHecke
end IntegralDuality
end
end
section

open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa localComponentGL localToAdelicGL prodGL dbl transl Level)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace RightTranslationEvaluation
open TranslationPushforwardHecke
variable [Rank] {L : Fld} [NumberField L] [IsCMField L]

theorem eval_R {V : Type} [AddCommGroup V] (X₁ X₂ : ℕ → Multiset (GLa L Rank.r)) (N k : ℕ) (F : GLa L Rank.r → V)
    (g : GLa L Rank.r) :
    transl V (∑ a ∈ Finset.range (Rank.r + 1), ∑ b ∈ Finset.range (Rank.r + 1), if a + b = k then
      ((N : ℤ) ^ (a * (Rank.r - b))) • (NormFunctor.opS ℤ (X₁ a) * NormFunctor.opS ℤ (X₂ b)) else 0) F g =
    ∑ a ∈ Finset.range (Rank.r + 1), ∑ b ∈ Finset.range (Rank.r + 1), if a + b = k then
      N ^ (a * (Rank.r - b)) • ((X₁ a).map fun h₁ => ((X₂ b).map fun h₂ => F (g * h₁ * h₂)).sum).sum else 0 := by
  simp only [map_sum, LinearMap.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs
  · rw [map_smul, LinearMap.smul_apply, Pi.smul_apply, map_mul, Module.End.mul_apply, transl_multisetSum_apply, ← Nat.cast_pow,
      natCast_zsmul]
    congr 1
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun h₁ _ => ?_)
    rw [transl_multisetSum_apply]
  · simp

theorem rhs_eq {w : Pl L} (hwc : cP w ≠ w) (k : ℕ)
    (pB : AutomorphicCohomology.parJ (Fv L w) (2 * Rank.r) Rank.r →* GL (Fin Rank.r) (Fv L w) × GL (Fin Rank.r) (Fv L w))
    (τ : GL (Fin Rank.r) (Fv L w) →* GL (Fin Rank.r) (Fv L (cP w)))
    (hτK : ∀ g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin Rank.r), τ g ∈ SymplecticTransfer.IntegralGLSubgroup (cP w) (Fin Rank.r))
    (hτd : ∀ i, i ≤ Rank.r → MonoidAlgebra.mapDomain τ (dbl ℤ (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin Rank.r)) (UnitaryTraceFormula.tk w Rank.r i)) -
      dbl ℤ (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup (cP w) (Fin Rank.r)) (UnitaryTraceFormula.tk (cP w) Rank.r i)⁻¹ ∈
        (Level.triv ℤ (SymplecticTransfer.IntegralGLSubgroup (cP w) (Fin Rank.r))).ideal)
    (ψ : AutomorphicCohomology.parJ (Fv L w) (2 * Rank.r) Rank.r →* GLa L Rank.r)
    (hψ : ∀ g, ψ g = localToAdelicGL w (pB g).1 * localToAdelicGL (cP w) (τ (pB g).2))
    (o : MonoidAlgebra ℤ (AutomorphicCohomology.parJ (Fv L w) (2 * Rank.r) Rank.r))
    (h2 : MonoidAlgebra.mapDomain pB o - ∑ q ∈ (Finset.range (Rank.r + 1) ×ˢ Finset.range (Rank.r + 1)).filter
      (fun q => q.1 + q.2 = k), ((Ideal.absNorm w.asIdeal : ℤ) ^ (q.1 * (Rank.r - q.2))) • WeightedShifting.heckeDoubleCosetTensor ℤ w Rank.r Rank.r q.1 q.2 ∈
      (Level.triv ℤ ((SymplecticTransfer.IntegralGLSubgroup w (Fin Rank.r)).prod (SymplecticTransfer.IntegralGLSubgroup w (Fin Rank.r)))).ideal)
    (K₂ : Subgroup (GLa L Rank.r)) (hlw : ∀ κ ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin Rank.r), localToAdelicGL w κ ∈ K₂)
    (hlc : ∀ κ ∈ SymplecticTransfer.IntegralGLSubgroup (cP w) (Fin Rank.r), localToAdelicGL (cP w) κ ∈ K₂)
    (hdec : ∀ x ∈ K₂, ∃ κ ∈ SymplecticTransfer.IntegralGLSubgroup (cP w) (Fin Rank.r), ∃ x' ∈ K₂, x = localToAdelicGL (cP w) κ * x' ∧ ∀ h, Commute x' (localToAdelicGL (cP w) h))
    (X₁ X₂ : ℕ → Multiset (GLa L Rank.r))
    (hX₁ : ∀ a ≤ Rank.r, NormFunctor.opS ℤ (X₁ a) - dbl ℤ (localToAdelicGL w) (SymplecticTransfer.IntegralGLSubgroup w (Fin Rank.r)) (UnitaryTraceFormula.tk w Rank.r a) ∈ (Level.triv ℤ K₂).ideal)
    (hX₂ : ∀ b ≤ Rank.r, NormFunctor.opS ℤ (X₂ b) - dbl ℤ (localToAdelicGL (cP w)) (SymplecticTransfer.IntegralGLSubgroup (cP w) (Fin Rank.r)) (UnitaryTraceFormula.tk (cP w) Rank.r b)⁻¹ ∈
      (Level.triv ℤ K₂).ideal)
    {V : Type} [AddCommGroup V] (F : GLa L Rank.r → V) (hF : ∀ x ∈ K₂, ∀ g, F (g * x) = F g) (g : GLa L Rank.r) :
    transl V (MonoidAlgebra.mapDomain ψ o) F g =
      ∑ a ∈ Finset.range (Rank.r + 1), ∑ b ∈ Finset.range (Rank.r + 1), if a + b = k then
        Ideal.absNorm w.asIdeal ^ (a * (Rank.r - b)) • ((X₁ a).map fun h₁ => ((X₂ b).map fun h₂ => F (g * h₁ * h₂)).sum).sum
          else 0 := by
  rw [← eval_R]
  refine congrFun (transl_congr ?_ hF) g
  have hcomm : ∀ a b, Commute (localToAdelicGL w a) (((localToAdelicGL (cP w)).comp τ) b) := fun a b => WeightedShifting.SphericalDoubleCosetCongruence.loc_comm (Ne.symm hwc) a _
  let Φ : GL (Fin Rank.r) (Fv L w) × GL (Fin Rank.r) (Fv L w) →* GLa L Rank.r :=
    MonoidHom.noncommCoprod (localToAdelicGL w) ((localToAdelicGL (cP w)).comp τ) hcomm
  have e3 : MonoidAlgebra.mapDomain ψ o = MonoidAlgebra.mapDomainAlgHom ℤ ℤ Φ (MonoidAlgebra.mapDomain pB o) := by
    show _ = MonoidAlgebra.mapDomain _ _
    rw [← WeightedShifting.ResidueCardinalityCongruence.mapDomain_comp_monoidHom_eq]
    exact congrArg (fun f => MonoidAlgebra.mapDomain (R := ℤ) f o) (congrArg DFunLike.coe (MonoidHom.ext fun g => by
      rw [hψ]; simp [Φ]))
  have hΦK : ∀ z ∈ (SymplecticTransfer.IntegralGLSubgroup w (Fin Rank.r)).prod (SymplecticTransfer.IntegralGLSubgroup w (Fin Rank.r)), Φ z ∈ K₂ := fun z hz =>
    mul_mem (hlw _ (Subgroup.mem_prod.1 hz).1) (hlc _ (hτK _ (Subgroup.mem_prod.1 hz).2))
  have hm2 := WeightedShifting.ResidueCardinalityCongruence.mapDomain_mem_triv_ideal (R := ℤ) Φ _ K₂ hΦK h2
  replace hm2 : MonoidAlgebra.mapDomainAlgHom ℤ ℤ Φ _ ∈ (Level.triv ℤ K₂).ideal := hm2
  have cl : ∀ δ, MonoidAlgebra.mapDomainAlgHom ℤ ℤ Φ (MonoidAlgebra.mapDomain (MonoidHom.inl _ _)
      (dbl ℤ (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin Rank.r)) δ)) = dbl ℤ (localToAdelicGL w) (SymplecticTransfer.IntegralGLSubgroup w (Fin Rank.r)) δ := by
    intro δ
    show MonoidAlgebra.mapDomain _ _ = _
    rw [WeightedShifting.ResidueCardinalityCongruence.map_dbl, WeightedShifting.ResidueCardinalityCongruence.map_dbl]
    congr 1
    exact MonoidHom.ext fun x => by simp [Φ]
  have cr : ∀ δ, MonoidAlgebra.mapDomainAlgHom ℤ ℤ Φ (MonoidAlgebra.mapDomain (MonoidHom.inr _ _)
      (dbl ℤ (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin Rank.r)) δ)) = MonoidAlgebra.mapDomain (localToAdelicGL (cP w))
        (MonoidAlgebra.mapDomain τ (dbl ℤ (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin Rank.r)) δ)) := by
    intro δ
    show MonoidAlgebra.mapDomain _ _ = _
    rw [← WeightedShifting.ResidueCardinalityCongruence.mapDomain_comp_monoidHom_eq, ← WeightedShifting.ResidueCardinalityCongruence.mapDomain_comp_monoidHom_eq]
    exact congrArg (fun f => MonoidAlgebra.mapDomain (R := ℤ) f _)
      (congrArg DFunLike.coe (MonoidHom.ext fun x => by simp [Φ]))
  rw [map_sub, map_sum] at hm2
  simp only [WeightedShifting.heckeDoubleCosetTensor, map_smul, map_mul, cl, cr] at hm2
  have hd : ∀ i, i ≤ Rank.r → MonoidAlgebra.mapDomain (localToAdelicGL (cP w)) (MonoidAlgebra.mapDomain τ
      (dbl ℤ (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin Rank.r)) (UnitaryTraceFormula.tk w Rank.r i))) -
      dbl ℤ (localToAdelicGL (cP w)) (SymplecticTransfer.IntegralGLSubgroup (cP w) (Fin Rank.r)) (UnitaryTraceFormula.tk (cP w) Rank.r i)⁻¹ ∈ (Level.triv ℤ K₂).ideal := by
    intro i hi
    have h3 := WeightedShifting.ResidueCardinalityCongruence.mapDomain_mem_triv_ideal (R := ℤ) (localToAdelicGL (cP w)) _ K₂ hlc (hτd i hi)
    replace h3 : MonoidAlgebra.mapDomainAlgHom ℤ ℤ (localToAdelicGL (cP w)) _ ∈ (Level.triv ℤ K₂).ideal := h3
    have e : dbl ℤ (localToAdelicGL (cP w)) (SymplecticTransfer.IntegralGLSubgroup (cP w) (Fin Rank.r)) (UnitaryTraceFormula.tk (cP w) Rank.r i)⁻¹ =
        MonoidAlgebra.mapDomainAlgHom ℤ ℤ (localToAdelicGL (cP w))
          (dbl ℤ (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup (cP w) (Fin Rank.r)) (UnitaryTraceFormula.tk (cP w) Rank.r i)⁻¹) := by
      show _ = MonoidAlgebra.mapDomain _ _
      rw [WeightedShifting.ResidueCardinalityCongruence.map_dbl, MonoidHom.comp_id]
    rw [map_sub] at h3
    rw [e]
    exact h3
  have hmem : ∀ q ∈ (Finset.range (Rank.r + 1) ×ˢ Finset.range (Rank.r + 1)).filter (fun q => q.1 + q.2 = k),
      q.1 ≤ Rank.r ∧ q.2 ≤ Rank.r := fun q hq => by
    have := Finset.mem_product.1 (Finset.mem_filter.1 hq).1
    exact ⟨Nat.lt_succ_iff.1 (Finset.mem_range.1 this.1), Nat.lt_succ_iff.1 (Finset.mem_range.1 this.2)⟩
  have hsd := WeightedShifting.UnitaryGeneratorCongruence.sum_cong (Level.triv ℤ K₂).ideal ((Finset.range (Rank.r + 1) ×ˢ Finset.range (Rank.r + 1)).filter
    (fun q => q.1 + q.2 = k)) (fun q => (Ideal.absNorm w.asIdeal : ℤ) ^ (q.1 * (Rank.r - q.2)))
    (fun q => dbl ℤ (localToAdelicGL w) (SymplecticTransfer.IntegralGLSubgroup w (Fin Rank.r)) (UnitaryTraceFormula.tk w Rank.r q.1))
    (fun q => MonoidAlgebra.mapDomain (localToAdelicGL (cP w)) (MonoidAlgebra.mapDomain τ
      (dbl ℤ (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin Rank.r)) (UnitaryTraceFormula.tk w Rank.r q.2))))
    (fun q => dbl ℤ (localToAdelicGL (cP w)) (SymplecticTransfer.IntegralGLSubgroup (cP w) (Fin Rank.r)) (UnitaryTraceFormula.tk (cP w) Rank.r q.2)⁻¹)
    (fun q hq => hd q.2 (hmem q hq).2)
  have hR : ∑ q ∈ (Finset.range (Rank.r + 1) ×ˢ Finset.range (Rank.r + 1)).filter (fun q => q.1 + q.2 = k),
      (Ideal.absNorm w.asIdeal : ℤ) ^ (q.1 * (Rank.r - q.2)) • (dbl ℤ (localToAdelicGL w) (SymplecticTransfer.IntegralGLSubgroup w (Fin Rank.r)) (UnitaryTraceFormula.tk w Rank.r q.1) *
        dbl ℤ (localToAdelicGL (cP w)) (SymplecticTransfer.IntegralGLSubgroup (cP w) (Fin Rank.r)) (UnitaryTraceFormula.tk (cP w) Rank.r q.2)⁻¹) -
      ∑ a ∈ Finset.range (Rank.r + 1), ∑ b ∈ Finset.range (Rank.r + 1), (if a + b = k then
        ((Ideal.absNorm w.asIdeal : ℕ) : ℤ) ^ (a * (Rank.r - b)) • (NormFunctor.opS ℤ (X₁ a) * NormFunctor.opS ℤ (X₂ b)) else 0) ∈
      (Level.triv ℤ K₂).ideal := by
    rw [← Finset.sum_product' (f := fun a b => if a + b = k then
        ((Ideal.absNorm w.asIdeal : ℕ) : ℤ) ^ (a * (Rank.r - b)) • (NormFunctor.opS ℤ (X₁ a) * NormFunctor.opS ℤ (X₂ b)) else 0),
      ← Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun q hq => ?_
    rw [← smul_sub]
    refine Submodule.smul_of_tower_mem _ _ ?_
    have hc := cong_mul' (Level.triv ℤ K₂) (hX₁ q.1 (hmem q hq).1) (hX₂ q.2 (hmem q hq).2)
      (dbl_push_hecke (localToAdelicGL (cP w)) (SymplecticTransfer.IntegralGLSubgroup (cP w) (Fin Rank.r)) K₂ _ hlc hdec)
    rw [← neg_sub]
    exact neg_mem hc
  rw [e3]
  have := add_mem (add_mem hm2 hsd) hR
  convert this using 1
  abel
end RightTranslationEvaluation
end IntegralDuality
end
end
