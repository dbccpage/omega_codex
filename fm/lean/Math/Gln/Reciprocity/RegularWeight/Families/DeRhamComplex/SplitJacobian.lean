import Gln.Reciprocity.RegularWeight.Families.Classicality.MixedTwistedModules
import Gln.Reciprocity.RegularWeight.Families.DeRhamComplex.Charts
import Gln.Reciprocity.RegularWeight.Families.Distributions.WeightedDegrees
import Gln.Reciprocity.RegularWeight.Families.AnalyticFunctions.WeightedBounds
section

noncomputable section
namespace PhiModuleTheory.O.FormKernelRepresentation
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.RestrictedSeriesDerivative PhiModuleTheory.D PhiModuleTheory.O PhiModuleTheory.O.OffsetWeightedBounds

section
variable {A : Type} [CommRing A] {I : Ideal A} {ι : Type}

theorem pderiv_eq_zero_of_exponent_zero (f : RestrictedSeriesSubalgebra I ι) (w : ι)
    (hf : ∀ l, MvPowerSeries.coeff l (f : MvPowerSeries ι A) ≠ 0 → l w = 0) : pdR I w f = 0 := by
  apply Subtype.ext
  ext n
  rw [coe_pdR_eq_pderiv, MvPowerSeries.coeff_pderiv]
  have : MvPowerSeries.coeff (n + Finsupp.single w 1) (f : MvPowerSeries ι A) = 0 := by
    by_contra hne
    have := hf _ hne
    simp at this
  rw [this, zero_mul]
  rfl

theorem minor_zero [LinearOrder ι] {R : Type} [CommRing R] (a : ι → ι → R) (K L : Finset ι) (w : ι)
    (hw : w ∈ L) (ha : ∀ v ∈ K, a v w = 0) : finsetMinor a K L = 0 := by
  unfold finsetMinor
  split_ifs with h
  · have hr : w ∈ Set.range (L.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hw
    obtain ⟨q, hq⟩ := hr
    apply Matrix.det_eq_zero_of_column_eq_zero q
    intro p
    simp only [Matrix.of_apply, hq]
    exact ha _ (Finset.orderEmbOfFin_mem K h p)
  · rfl

variable [IsAdicComplete I A] [LinearOrder ι] [Fintype ι]

theorem pbR_mul_eq_substA_mul (y : ι → RestrictedSeriesSubalgebra I ι) (f : RestrictedSeriesSubalgebra I ι) (ω : Finset ι → RestrictedSeriesSubalgebra I ι) (L : Finset ι) :
    pbR I y (fun K => f * ω K) L = substA I y f * pbR I y ω L := by
  rw [pbR_apply_minor, pbR_apply_minor, Finset.mul_sum]
  exact Finset.sum_congr rfl fun K _ => by rw [map_mul, mul_assoc]

theorem limSum_coeff_mul_pullback (G : MvPowerSeries ι A) (y : ι → RestrictedSeriesSubalgebra I ι) (η : Finset ι → RestrictedSeriesSubalgebra I ι)
    (bF : (ι →₀ ℕ) → Finset ι → Finset ι → RestrictedSeriesSubalgebra I ι) (hbK : ∀ m K, bF m K K = restrictedMonomial₂ m)
    (hb0 : ∀ m K K', K' ≠ K → bF m K K' = 0) (L : Finset ι) (n : ι →₀ ℕ) :
    IsLimSum I (fun q : (ι →₀ ℕ) × Finset ι => MvPowerSeries.coeff q.1 (η q.2 : MvPowerSeries ι A) *
      MvPowerSeries.coeff n (G * ((pbR I y (bF q.1 q.2) L : RestrictedSeriesSubalgebra I ι) : MvPowerSeries ι A)))
      (MvPowerSeries.coeff n (G * ((pbR I y η L : RestrictedSeriesSubalgebra I ι) : MvPowerSeries ι A))) := by
  rw [MvPowerSeries.coeff_mul]
  have := isLimSum_finsum (I := I) (Finset.HasAntidiagonal.antidiagonal n)
    (fun (pq : (ι →₀ ℕ) × (ι →₀ ℕ)) (q : (ι →₀ ℕ) × Finset ι) => MvPowerSeries.coeff pq.1 G * (MvPowerSeries.coeff q.1 (η q.2 : MvPowerSeries ι A) *
      MvPowerSeries.coeff pq.2 ((pbR I y (bF q.1 q.2) L : RestrictedSeriesSubalgebra I ι) : MvPowerSeries ι A)))
    (fun (pq : (ι →₀ ℕ) × (ι →₀ ℕ)) => MvPowerSeries.coeff pq.1 G * MvPowerSeries.coeff pq.2 ((pbR I y η L : RestrictedSeriesSubalgebra I ι) : MvPowerSeries ι A))
    (fun pq _ => (pullback_coeff_limit_sum y η bF hbK hb0 L pq.2).mul_left _)
  refine IsLimSum.of_eq this fun q => ?_
  rw [MvPowerSeries.coeff_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring
end

end PhiModuleTheory.O.FormKernelRepresentation
end
end
section

noncomputable section
namespace PhiModuleTheory.O.FormKernelRepresentation
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.RestrictedSeriesDerivative PhiModuleTheory.D PhiModuleTheory.O PhiModuleTheory.O.OffsetWeightedBounds

section
variable {F : Type} [Field F] {O : Subring F} [IsLocalRing O] {L : LocalDataAtP O} {s : ℕ}
  {S D : Finset L.Emb} {A : Type} [CommRing A] {ϖ : A} {𝔪 : Ideal A} {B : Type} [CommRing B]
  [Algebra A B] [Algebra O B] {β : Type} [Fintype β] [DecidableEq β] {R : L.IntegralMatrix₂ → Matrix β β B}
  {g : L.IntegralMatrix₂ → Cos L s → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S)}
  {ch : L.IntegralMatrix₂ → Cos L s → Cos L s × (PositiveRootVariables L S → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S))}
  [IsAdicComplete (Ideal.span {algebraMap A B ϖ}) B]

omit [IsAdicComplete (Ideal.span {algebraMap A B ϖ}) B] in
theorem jac_off (h : PartialFormHypotheses L s S D ϖ 𝔪 R g ch) {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriTorusMonoid) (c : Cos L s)
    (v w : PositiveRootVariables L S) (hvw : w.1 ≠ v.1) :
    jac (Ideal.span {algebraMap A B ϖ}) (ch γ c).2 v w = 0 := by
  show pdR _ w ((ch γ c).2 v) = 0
  exact pderiv_eq_zero_of_exponent_zero _ w fun l hl => by
    by_contra hlw
    exact hvw (h.spl γ hγ c v l hl w hlw)

theorem pullback_basisForm_off_subset [LinearOrder (PositiveRootVariables L S)] [Fintype (PositiveRootVariables L S)] (h : PartialFormHypotheses L s S D ϖ 𝔪 R g ch)
    {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriTorusMonoid) (c : Cos L s) (m : PositiveRootVariables L S →₀ ℕ) (K : Finset (PositiveRootVariables L S))
    (hK : ∀ v ∈ K, v.1.1 ∈ D) (K' : Finset (PositiveRootVariables L S)) (w : PositiveRootVariables L S) (hw : w ∈ K') (hwD : w.1.1 ∉ D) :
    pbR (Ideal.span {algebraMap A B ϖ}) (ch γ c).2 (bForm L S ϖ m K) K' = 0 := by
  rw [pullback_single₂ _ _ K (bForm_ne m K) K', minor_zero _ K K' w hw (fun v hv =>
    jac_off h hγ c v w fun e => hwD (by rw [e]; exact hK v hv)), mul_zero]

theorem g_mul (h : PartialFormHypotheses L s S D ϖ 𝔪 R g ch) {γ γ' : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriTorusMonoid) (hγ' : γ' ∈ L.IwahoriTorusMonoid)
    (c : Cos L s) :
    g (γ * γ') c = g γ' c * substA (Ideal.span {algebraMap A B ϖ}) (ch γ' c).2 (g γ (ch γ' c).1) := by
  refine res_eq h.base c _ _ fun p hp => ?_
  have h2 := h.base.chart γ' hγ' c p hp
  have e : evF (Ideal.span {algebraMap A B ϖ}) (g (γ * γ') c : MvPowerSeries (PositiveRootVariables L S) B) (pointCoordsInAlgebra p) =
      evF (Ideal.span {algebraMap A B ϖ}) (g γ' c : MvPowerSeries (PositiveRootVariables L S) B) (pointCoordsInAlgebra p) *
      evF (Ideal.span {algebraMap A B ϖ}) (g γ (ch γ' c).1 : MvPowerSeries (PositiveRootVariables L S) B)
        (pointCoordsInAlgebra (ptAct γ' p)) := by
    have := h.evalMul₂ γ hγ γ' hγ' p
    unfold evP at this
    rw [hp, h2.1] at this
    exact this
  rw [MulMemClass.coe_mul, restricted_eval_mul (g γ' c).2 (substA _ _ _).2, coe_substA,
    evF_substF (fun i => ((ch γ' c).2 i).2) (g γ (ch γ' c).1).2]
  refine e.trans ?_
  congr 1
  congr 1
  funext w
  exact h2.2 w
end

end PhiModuleTheory.O.FormKernelRepresentation
end
end
section

noncomputable section
namespace PhiModuleTheory.O.FormKernelRepresentation
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.RestrictedSeriesDerivative PhiModuleTheory.D PhiModuleTheory.O PhiModuleTheory.O.OffsetWeightedBounds

section
variable {F : Type} [Field F] {O : Subring F} [IsLocalRing O] {L : LocalDataAtP O} {s : ℕ}
  {S D : Finset L.Emb} {A : Type} [CommRing A] {ϖ : A} {𝔪 : Ideal A} {B : Type} [CommRing B]
  [Algebra A B] [Algebra O B] {β : Type} [Fintype β] [DecidableEq β] {R : L.IntegralMatrix₂ → Matrix β β B}
  {g : L.IntegralMatrix₂ → Cos L s → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S)}
  {ch : L.IntegralMatrix₂ → Cos L s → Cos L s × (PositiveRootVariables L S → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S))}
  [IsAdicComplete (Ideal.span {algebraMap A B ϖ}) B] [LinearOrder (PositiveRootVariables L S)] [Fintype (PositiveRootVariables L S)]

theorem finite_partialFormDegree_le (h : PartialFormHypotheses L s S D ϖ 𝔪 R g ch) (k n : ℕ) :
    {j : FxD L s S D β k | partialFormDegree L s S D k j ≤ n}.Finite := by
  have hf := finite_formMonomialDegree_le h.base (β := β) k n
  refine (hf.preimage (f := fun j : FxD L s S D β k =>
    ((j.1, (j.2.1, ⟨j.2.2.1, j.2.2.2.1⟩)) : FIx L s S β k)) ?_).subset ?_
  · intro a _ b _ hab
    obtain ⟨a1, a2, a3⟩ := a
    obtain ⟨b1, b2, b3⟩ := b
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at hab
    obtain ⟨e1, e2, e3⟩ := hab
    subst e1 e2
    have : a3 = b3 := Subtype.ext e3
    subst this
    rfl
  · intro j hj
    exact hj

theorem partialFormKernel_mem_span_pow (h : PartialFormHypotheses L s S D ϖ 𝔪 R g ch) (k : ℕ) {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriTorusMonoid)
    (j l : FxD L s S D β k) :
    partialFormKernel L s S D ϖ R g ch k γ j l ∈
      Ideal.span {algebraMap A B ϖ ^ (partialFormDegree L s S D k l - partialFormDegree L s S D k j)} := by
  unfold partialFormKernel
  split_ifs
  · rw [Ideal.mem_span_singleton]
    apply Dvd.dvd.mul_left
    have hy : ∀ v, WtOf (algebraMap A B ϖ) (wv L S) (wv L S v) ((ch γ l.1.1).2 v : MvPowerSeries (PositiveRootVariables L S) B) :=
      fun v => of_wtB (h.base.wt γ hγ _ v)
    have hG := of_wtB (h.weight_bound_zero γ hγ l.1.1)
    rw [MulMemClass.coe_mul, pullback_single₂ (ch γ l.1.1).2 _ j.2.2.1 (bForm_ne j.1.2 j.2.2.1) l.2.2.1,
      bForm_self, MulMemClass.coe_mul]
    have := (hG.mul ((substA_mono (ch γ l.1.1).2 hy j.1.2).mul
      (wtOf_jacobian_minor (ch γ l.1.1).2 hy j.2.2.1 l.2.2.1))) l.1.2
    refine (pow_dvd_pow _ ?_).trans this
    have e1 : ((∑ v ∈ l.2.2.1, wv L S v : ℕ) : ℤ) = ∑ v ∈ l.2.2.1, (wv L S v : ℤ) := Nat.cast_sum _ _
    have e2 : ((∑ v ∈ j.2.2.1, wv L S v : ℕ) : ℤ) = ∑ v ∈ j.2.2.1, (wv L S v : ℤ) := Nat.cast_sum _ _
    unfold partialFormDegree monomialWeightedDegree₂
    push_cast
    omega
  · exact zero_mem _

open Classical in
theorem partialFormKernel_one (h : PartialFormHypotheses L s S D ϖ 𝔪 R g ch) (k : ℕ) (j l : FxD L s S D β k) :
    partialFormKernel L s S D ϖ R g ch k 1 j l = if j = l then 1 else 0 := by
  obtain ⟨h1, h2⟩ := chart_one h.base l.1.1
  unfold partialFormKernel
  rw [h1, h2, pbR_identityCoordinates, h.base.one, h.gone, one_mul]
  obtain ⟨⟨c, m⟩, b, K, hK⟩ := j
  obtain ⟨⟨c', m'⟩, b', K', hK'⟩ := l
  simp only [bForm]
  split_ifs with hc <;> by_cases hb : b' = b <;> by_cases hk : K' = K <;> by_cases hm : m' = m <;>
    simp_all [Matrix.one_apply, MvPowerSeries.coeff_monomial, Prod.ext_iff]
end

end PhiModuleTheory.O.FormKernelRepresentation
end
end
section

noncomputable section
namespace PhiModuleTheory.O.FormKernelRepresentation
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.RestrictedSeriesDerivative PhiModuleTheory.D PhiModuleTheory.O PhiModuleTheory.O.OffsetWeightedBounds

section
variable {F : Type} [Field F] {O : Subring F} [IsLocalRing O] {L : LocalDataAtP O} {s : ℕ}
  {S D : Finset L.Emb} {A : Type} [CommRing A] {ϖ : A} {𝔪 : Ideal A} {B : Type} [CommRing B]
  [Algebra A B] [Algebra O B] {β : Type} [Fintype β] [DecidableEq β] {R : L.IntegralMatrix₂ → Matrix β β B}
  {g : L.IntegralMatrix₂ → Cos L s → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S)}
  {ch : L.IntegralMatrix₂ → Cos L s → Cos L s × (PositiveRootVariables L S → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S))}
  [IsAdicComplete (Ideal.span {algebraMap A B ϖ}) B] [LinearOrder (PositiveRootVariables L S)] [Fintype (PositiveRootVariables L S)]

def partialFormIndexReorderEquiv (k : ℕ) : FxD L s S D β k ≃ Cos L s × (((PositiveRootVariables L S →₀ ℕ) × VariableSubsetsOfCard L S D k) × β) where
  toFun q := (q.1.1, ((q.1.2, q.2.2), q.2.1))
  invFun x := ((x.1, x.2.1.1), (x.2.2, x.2.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

theorem eta_off (h : PartialFormHypotheses L s S D ϖ 𝔪 R g ch) {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriTorusMonoid) (c : Cos L s)
    (G : RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S)) (k : ℕ) (m : PositiveRootVariables L S →₀ ℕ) (K : VariableSubsetsOfCard L S D k)
    (K' : Finset (PositiveRootVariables L S)) (hK' : ¬ (K'.card = k ∧ ∀ v ∈ K', v.1.1 ∈ D)) :
    G * pbR (Ideal.span {algebraMap A B ϖ}) (ch γ c).2 (bForm L S ϖ m K.1) K' = 0 := by
  by_cases hc : K'.card = k
  · have : ∃ w ∈ K', w.1.1 ∉ D := by
      by_contra hn
      push Not at hn
      exact hK' ⟨hc, hn⟩
    obtain ⟨w, hw, hwD⟩ := this
    rw [pullback_basisForm_off_subset h hγ c m K.1 K.2.2 K' w hw hwD, mul_zero]
  · rw [pullback_basisForm_eq_zero_of_card_ne _ _ _ _ (by rw [K.2.1]; exact Ne.symm hc), mul_zero]
end

end PhiModuleTheory.O.FormKernelRepresentation
end
end
section

noncomputable section
namespace PhiModuleTheory.O.FormKernelRepresentation
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.RestrictedSeriesDerivative PhiModuleTheory.D PhiModuleTheory.O PhiModuleTheory.O.OffsetWeightedBounds

section
variable {F : Type} [Field F] {O : Subring F} [IsLocalRing O] {L : LocalDataAtP O} {s : ℕ}
  {S D : Finset L.Emb} {A : Type} [CommRing A] {ϖ : A} {𝔪 : Ideal A} {B : Type} [CommRing B]
  [Algebra A B] [Algebra O B] {β : Type} [Fintype β] [DecidableEq β] {R : L.IntegralMatrix₂ → Matrix β β B}
  {g : L.IntegralMatrix₂ → Cos L s → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S)}
  {ch : L.IntegralMatrix₂ → Cos L s → Cos L s × (PositiveRootVariables L S → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S))}
  [IsAdicComplete (Ideal.span {algebraMap A B ϖ}) B] [LinearOrder (PositiveRootVariables L S)] [Fintype (PositiveRootVariables L S)]

theorem partialFormKernel_mul (h : PartialFormHypotheses L s S D ϖ 𝔪 R g ch) (k : ℕ) {γ γ' : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriTorusMonoid)
    (hγ' : γ' ∈ L.IwahoriTorusMonoid) (j l : FxD L s S D β k) :
    IsLimSum (Ideal.span {algebraMap A B ϖ})
      (fun q => partialFormKernel L s S D ϖ R g ch k γ j q * partialFormKernel L s S D ϖ R g ch k γ' q l)
      (partialFormKernel L s S D ϖ R g ch k (γ * γ') j l) := by
  classical
  obtain ⟨hc1, hc2⟩ := chart_mul h.base hγ hγ' l.1.1
  by_cases hcj : (ch γ (ch γ' l.1.1).1).1 = j.1.1
  · set η : Finset (PositiveRootVariables L S) → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S) := fun K' =>
      g γ (ch γ' l.1.1).1 * pbR _ (ch γ (ch γ' l.1.1).1).2 (bForm L S ϖ j.1.2 j.2.2.1) K' with hη
    have hX := limSum_coeff_mul_pullback (g γ' l.1.1 : MvPowerSeries (PositiveRootVariables L S) B) (ch γ' l.1.1).2 η (bForm L S ϖ)
      bForm_self (fun m K K' hK' => bForm_ne m K K' hK') l.2.2.1 l.1.2
    have hX' := isLimSum_comp_inj
      (f := fun q : (PositiveRootVariables L S →₀ ℕ) × VariableSubsetsOfCard L S D k => (q.1, q.2.1))
      (fun x y hxy => by
        obtain ⟨h1, h2⟩ := Prod.ext_iff.mp hxy
        exact Prod.ext h1 (Subtype.ext h2)) (fun x hx => by
        have hk : ¬ (x.2.card = k ∧ ∀ v ∈ x.2, v.1.1 ∈ D) := fun hk => hx ⟨(x.1, ⟨x.2, hk⟩), rfl⟩
        have : η x.2 = 0 := eta_off h hγ _ _ k j.1.2 j.2.2 x.2 hk
        rw [this]
        simp) hX
    have hP := isLimSum_prod_fin (I := Ideal.span {algebraMap A B ϖ})
      (g := fun x : ((PositiveRootVariables L S →₀ ℕ) × VariableSubsetsOfCard L S D k) × β =>
        (R γ' l.2.1 x.2 * R γ x.2 j.2.1) *
          (MvPowerSeries.coeff x.1.1 ((η x.1.2.1 : RestrictedSeriesSubalgebra _ _) : MvPowerSeries (PositiveRootVariables L S) B) *
          MvPowerSeries.coeff l.1.2 ((g γ' l.1.1 : MvPowerSeries (PositiveRootVariables L S) B) *
            ((pbR _ (ch γ' l.1.1).2 (bForm L S ϖ x.1.1 x.1.2.1) l.2.2.1 : RestrictedSeriesSubalgebra _ _) : MvPowerSeries (PositiveRootVariables L S) B))))
      fun b => hX'.mul_left (R γ' l.2.1 b * R γ b j.2.1)
    have hF := isLimSum_fiber (I := Ideal.span {algebraMap A B ϖ}) (ch γ' l.1.1).1
      (g := fun x : Cos L s × (((PositiveRootVariables L S →₀ ℕ) × VariableSubsetsOfCard L S D k) × β) =>
        if x.1 = (ch γ' l.1.1).1 then (R γ' l.2.1 x.2.2 * R γ x.2.2 j.2.1) *
          (MvPowerSeries.coeff x.2.1.1 ((η x.2.1.2.1 : RestrictedSeriesSubalgebra _ _) : MvPowerSeries (PositiveRootVariables L S) B) *
          MvPowerSeries.coeff l.1.2 ((g γ' l.1.1 : MvPowerSeries (PositiveRootVariables L S) B) *
            ((pbR _ (ch γ' l.1.1).2 (bForm L S ϖ x.2.1.1 x.2.1.2.1) l.2.2.1 : RestrictedSeriesSubalgebra _ _) :
              MvPowerSeries (PositiveRootVariables L S) B))) else 0)
      (fun a m ha => by simp only [if_neg ha]) (IsLimSum.of_eq hP fun x => by simp only [if_true])
    have hE := PhiModuleTheory.D.NullFamilyProducts.isLimSum_equiv _ (partialFormIndexReorderEquiv k) hF
    have hV : partialFormKernel L s S D ϖ R g ch k (γ * γ') j l = ∑ b, (R γ' l.2.1 b * R γ b j.2.1) *
        MvPowerSeries.coeff l.1.2 ((g γ' l.1.1 : MvPowerSeries (PositiveRootVariables L S) B) *
          ((pbR _ (ch γ' l.1.1).2 η l.2.2.1 : RestrictedSeriesSubalgebra _ _) : MvPowerSeries (PositiveRootVariables L S) B)) := by
      unfold partialFormKernel
      rw [if_pos (hc1.trans hcj), hc2, ← pbR_comp, g_mul h hγ hγ', mul_assoc, ← pbR_mul_eq_substA_mul,
        h.base.mul γ hγ γ' hγ', Matrix.mul_apply, Finset.sum_mul, MulMemClass.coe_mul]
    rw [hV]
    refine IsLimSum.of_eq hE fun q => ?_
    obtain ⟨⟨cq, mq⟩, bq, Kq⟩ := q
    simp only [partialFormIndexReorderEquiv, Equiv.coe_fn_mk]
    unfold partialFormKernel
    by_cases hq : cq = (ch γ' l.1.1).1
    · subst hq
      dsimp only
      simp only [hcj, if_true, hη, MulMemClass.coe_mul]
      ring
    · dsimp only
      simp [hq, Ne.symm hq]
  · have hz : partialFormKernel L s S D ϖ R g ch k (γ * γ') j l = 0 := by
      unfold partialFormKernel; rw [if_neg (by rw [hc1]; exact hcj)]
    rw [hz]
    refine IsLimSum.of_eq (isLimSum_of_support (I := Ideal.span {algebraMap A B ϖ})
      (g := fun _ : FxD L s S D β k => (0 : B)) ∅ fun _ _ => rfl) fun q => ?_
    unfold partialFormKernel
    by_cases hq : (ch γ' l.1.1).1 = q.1.1
    · rw [if_neg (by rw [← hq]; exact hcj), zero_mul]
    · rw [if_neg hq, mul_zero]
end

end PhiModuleTheory.O.FormKernelRepresentation
end
end
section

noncomputable section
namespace PhiModuleTheory.O.FormKernelRepresentation
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.RestrictedSeriesDerivative PhiModuleTheory.D PhiModuleTheory.O PhiModuleTheory.O.OffsetWeightedBounds

section
variable {A : Type} [CommRing A] {I : Ideal A} {ι : Type}

theorem evF_finsetMinor [IsAdicComplete I A] [LinearOrder ι] (M : ι → ι → RestrictedSeriesSubalgebra I ι) (K L : Finset ι) (x : ι → A) :
    evF I ((finsetMinor M K L : RestrictedSeriesSubalgebra I ι) : MvPowerSeries ι A) x =
      finsetMinor (fun v w => evF I (M v w : MvPowerSeries ι A) x) K L := by
  have e : ∀ f : RestrictedSeriesSubalgebra I ι, evF I (f : MvPowerSeries ι A) x = evI I x f := fun f => rfl
  rw [e]
  unfold finsetMinor
  split_ifs with h
  · rw [AlgHom.map_det]
    congr 1
  · exact map_zero _

theorem eval_subst_monomial [IsAdicComplete I A] (y : ι → RestrictedSeriesSubalgebra I ι) (m : ι →₀ ℕ) (x : ι → A) :
    evF I ((substA I y (restrictedMonomial₂ m) : RestrictedSeriesSubalgebra I ι) : MvPowerSeries ι A) x =
      m.prod fun v e => evF I (y v : MvPowerSeries ι A) x ^ e := by
  rw [coe_substA, evF_substF (fun i => (y i).2) (restrictedMonomial₂ m).2 x]
  show evF I ((MvPolynomial.monomial m (1 : A) : MvPolynomial ι A) : MvPowerSeries ι A) _ = _
  rw [evF_coe_mvPolynomial, MvPolynomial.aeval_monomial, map_one, one_mul]
end

end PhiModuleTheory.O.FormKernelRepresentation
end
end
section

noncomputable section
namespace PhiModuleTheory.O.FormReindexChain
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.NullFamilyForms ChangeOfWeight.RestrictedSeriesDerivative PhiModuleTheory.D PhiModuleTheory.O

section
variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O} {s : ℕ} {S : Finset L.Emb}

theorem xNew_loc (γ : L.IntegralMatrix₂) (p q : Pt L s S) (e : S) (h1 : q.1 = p.1) (h2 : q.2 e = p.2 e) :
    xNew γ q e = xNew γ p e := by
  have hP : PointMatrix q e = PointMatrix p e := by
    unfold PointMatrix
    rw [h1, h2]
  unfold xNew
  rw [hP, h1]

def truncatePointAtEmbedding (e₀ : S) (p : Pt L s S) : Pt L s S := (p.1, fun e a => if e = e₀ then p.2 e a else 0)

theorem pointAction_truncatePointAtEmbedding (γ : L.IntegralMatrix₂) (e₀ : S) (p : Pt L s S) :
    (ptAct γ (truncatePointAtEmbedding e₀ p)).2 e₀ = (ptAct γ p).2 e₀ :=
  xNew_loc γ p (truncatePointAtEmbedding e₀ p) e₀ rfl (by funext a; simp [truncatePointAtEmbedding])

variable {A : Type} [CommRing A] {ϖ : A} {𝔪 : Ideal A} {B : Type} [CommRing B]
  [Algebra A B] [Algebra O B]

open Classical in
def truncateSeriesAtEmbedding (e₀ : S) (f : RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S)) :
    RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S) :=
  ⟨fun l => if ∀ w, l w ≠ 0 → w.1 = e₀ then MvPowerSeries.coeff l (f : MvPowerSeries (PositiveRootVariables L S) B) else 0,
    fun k => (f.2 k).subset fun l hl => by
      by_contra hn
      apply hl
      show (if ∀ w, l w ≠ 0 → w.1 = e₀ then MvPowerSeries.coeff l (f : MvPowerSeries (PositiveRootVariables L S) B) else 0) ∈ _
      split_ifs
      · simpa using hn
      · exact zero_mem _⟩

omit [Algebra O B] in
open Classical in
theorem coeff_truncateSeriesAtEmbedding (e₀ : S) (f : RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S)) (l : PositiveRootVariables L S →₀ ℕ) :
    MvPowerSeries.coeff l (truncateSeriesAtEmbedding e₀ f : MvPowerSeries (PositiveRootVariables L S) B) =
      if ∀ w, l w ≠ 0 → w.1 = e₀ then MvPowerSeries.coeff l (f : MvPowerSeries (PositiveRootVariables L S) B) else 0 := rfl

theorem pointCoordsInAlgebra_truncatePointAtEmbedding (e₀ : S) (p : Pt L s S) (w : PositiveRootVariables L S) :
    OffsetWeightedBounds.pointCoordsInAlgebra (B := B) (truncatePointAtEmbedding e₀ p) w = if w.1 = e₀ then OffsetWeightedBounds.pointCoordsInAlgebra p w else 0 := by
  simp only [OffsetWeightedBounds.pointCoordsInAlgebra, truncatePointAtEmbedding]
  split_ifs <;> simp

theorem eval_truncateSeriesAtEmbedding (e₀ : S) (f : RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S)) (p : Pt L s S) :
    evF (Ideal.span {algebraMap A B ϖ}) (truncateSeriesAtEmbedding e₀ f : MvPowerSeries (PositiveRootVariables L S) B) (OffsetWeightedBounds.pointCoordsInAlgebra p) =
      evF (Ideal.span {algebraMap A B ϖ}) (f : MvPowerSeries (PositiveRootVariables L S) B) (OffsetWeightedBounds.pointCoordsInAlgebra (truncatePointAtEmbedding e₀ p)) := by
  classical
  unfold evF
  congr 1
  funext l
  rw [coeff_truncateSeriesAtEmbedding]
  split_ifs with hP
  · congr 1
    unfold monomialValue₄
    refine Finsupp.prod_congr fun w hw => ?_
    rw [pointCoordsInAlgebra_truncatePointAtEmbedding, if_pos (hP w (Finsupp.mem_support_iff.mp hw))]
  · push Not at hP
    obtain ⟨w, hw, hw'⟩ := hP
    have : monomialValue₄ (OffsetWeightedBounds.pointCoordsInAlgebra (B := B) (truncatePointAtEmbedding e₀ p)) l = 0 := by
      unfold monomialValue₄ Finsupp.prod
      refine Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hw) ?_
      show OffsetWeightedBounds.pointCoordsInAlgebra (B := B) (truncatePointAtEmbedding e₀ p) w ^ l w = 0
      rw [pointCoordsInAlgebra_truncatePointAtEmbedding, if_neg hw', zero_pow hw]
    rw [this, mul_zero, zero_mul]

theorem spl_of [IsLocalRing O] {β : Type} [Fintype β] [DecidableEq β] {R : L.IntegralMatrix₂ → Matrix β β B}
    {ch : L.IntegralMatrix₂ → Cos L s → Cos L s × (PositiveRootVariables L S → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S))}
    (h : FHyp L s S ϖ 𝔪 R ch) {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriTorusMonoid) (c : Cos L s) (v : PositiveRootVariables L S) :
    OnlyIn L S (fun w => w.1 = v.1) ((ch γ c).2 v : MvPowerSeries (PositiveRootVariables L S) B) := by
  classical
  have heq : (ch γ c).2 v = truncateSeriesAtEmbedding v.1 ((ch γ c).2 v) := by
    refine OffsetWeightedBounds.res_eq h c _ _ fun p hp => ?_
    rw [eval_truncateSeriesAtEmbedding]
    have h1 := (h.chart γ hγ c p hp).2 v
    have h2 := (h.chart γ hγ c (truncatePointAtEmbedding v.1 p) hp).2 v
    rw [pointAction_truncatePointAtEmbedding] at h2
    exact h1.symm.trans h2
  intro l hl w hw
  rw [heq, coeff_truncateSeriesAtEmbedding] at hl
  by_contra hn
  exact hl (if_neg fun hP => hn (hP w hw))
end

end PhiModuleTheory.O.FormReindexChain
end
end
section

noncomputable section
namespace PhiModuleTheory.O.FormReindexChain
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.NullFamilyForms ChangeOfWeight.RestrictedSeriesDerivative PhiModuleTheory.D PhiModuleTheory.O

section
variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O} {s : ℕ} {S : Finset L.Emb}
  {A : Type} [CommRing A] {ϖ : A} {𝔪 : Ideal A} {B : Type} [CommRing B] [Algebra A B] [Algebra O B]

theorem evalAtPoint_one [IsAdicComplete (Ideal.span {algebraMap A B ϖ}) B] (p : Pt L s S) :
    evP L s S ϖ (1 : RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S)) p = 1 := by
  unfold evP
  rw [OneMemClass.coe_one]
  exact PhiModuleTheory.D.SeriesLiftLimit.restrictedEval_one _

theorem partialFormHypothesis_one [IsLocalRing O] {β : Type} [Fintype β] [DecidableEq β] {R : L.IntegralMatrix₂ → Matrix β β B}
    {ch : L.IntegralMatrix₂ → Cos L s → Cos L s × (PositiveRootVariables L S → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S))}
    (h : FHyp L s S ϖ 𝔪 R ch) (D : Finset L.Emb) : PartialFormHypotheses L s S D ϖ 𝔪 R (fun _ _ => 1) ch where
  base := h
  spl _ hγ c v := spl_of h hγ c v
  par _ _ _ := by
    classical
    intro l hl w hw
    by_cases h0 : l = 0
    · subst h0
      simp at hw
    · exact absurd (by rw [OneMemClass.coe_one, MvPowerSeries.coeff_one, if_neg h0]) hl
  weight_bound_zero _ _ _ := by
    have := ChangeOfWeight.LoFn.hasWeightedBound_C (ϖ := algebraMap A B ϖ) (w := wv L S) 0 (1 : B)
    simpa using this
  gone _ := rfl
  evalMul₂ _ _ _ _ p := by
    have := h.cpl
    simp only [evalAtPoint_one, mul_one]
end

section
variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O} {s : ℕ} {S : Finset L.Emb}
  {B : Type} [CommRing B] [Algebra O B]

theorem twistedWeight_self_smul {β : Type} (lam : L.Emb → Fin L.m → ℤ) (RA : L.IntegralMatrix₂ → Matrix β β B) (γ : L.IntegralMatrix₂) :
    (fun p => twW L s S B lam lam γ p • RA γ) = clW B β (fun e : S => lam e) RA γ := by
  funext p
  simp [twW, clW]

theorem twistedWeight_weightOffSubset_eq_one (lam : L.Emb → Fin L.m → ℤ) (γ : L.IntegralMatrix₂) (p : Pt L s S) :
    twW L s S B (offD L S lam) (offD L S lam) γ p = 1 := by
  simp [twW, offD, kapPow]
end

theorem domLe_refl {m : ℕ} (a : Fin m → ℤ) : DomLe a a := ⟨rfl, fun _ => le_rfl⟩

theorem inBox_refl {m : ℕ} (a : Fin m → ℤ) : InBox a a := fun k => ⟨k, k, by omega, by omega⟩

theorem chainOf_mono {A Δ : Type} [CommRing A] [Monoid Δ] {M : ProfiniteCoefficientModule A Δ} {P Q : ProfiniteCoefficientModule A Δ → Prop}
    (h : ChainOf M P) (hPQ : ∀ X, P X → Q X) : ChainOf M Q := by
  obtain ⟨n, Mc, G, h0, hs, hP, hses⟩ := h
  exact ⟨n, Mc, G, h0, hs, fun j hj => hPQ _ (hP j hj), hses⟩

end PhiModuleTheory.O.FormReindexChain
end
end
