import Gln.Reciprocity.RegularWeight.Families.Classicality.PoincareStatements
import Gln.Reciprocity.RegularWeight.Families.DeRhamComplex.WeightedBounds
import Gln.Reciprocity.RegularWeight.Families.Distributions.AdicSums
import Gln.Reciprocity.RegularWeight.Families.Classicality.DoubleCosetTorsion
import Gln.Reciprocity.RegularWeight.Families.DistributionModules.Filtration
section

noncomputable section
namespace PhiModuleTheory.O.OffsetWeightedBounds
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.RestrictedSeriesDerivative PhiModuleTheory.D PhiModuleTheory.O

section
variable {F : Type} [Field F] {O : Subring F} [IsLocalRing O] {L : LocalDataAtP O} {s : ℕ}
  {S : Finset L.Emb} {A : Type} [CommRing A] {ϖ : A} {𝔪 : Ideal A} {B : Type} [CommRing B]
  [Algebra A B] [Algebra O B] {β : Type} [Fintype β] [DecidableEq β] {R : L.IntegralMatrix₂ → Matrix β β B}
  {ch : L.IntegralMatrix₂ → Cos L s → Cos L s × (PositiveRootVariables L S → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S))}

def pointCoordsInAlgebra (p : Pt L s S) : PositiveRootVariables L S → B := fun w => algebraMap O B (p.2 w.1 w.2)

def ptZero (c : Cos L s) : Pt L s S := (c, fun _ _ => 0)

theorem ptZero_fst (c : Cos L s) : (ptZero (S := S) c).1 = c := rfl

theorem res_eq (h : FHyp L s S ϖ 𝔪 R ch) (c : Cos L s)
    (f g : RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S))
    (hfg : ∀ p : Pt L s S, p.1 = c → evF (Ideal.span {algebraMap A B ϖ}) (f : MvPowerSeries (PositiveRootVariables L S) B) (pointCoordsInAlgebra p) =
      evF (Ideal.span {algebraMap A B ϖ}) (g : MvPowerSeries (PositiveRootVariables L S) B) (pointCoordsInAlgebra p)) : f = g := by
  classical
  haveI := h.cpl
  have : Finite (Cos L s) := h.hyp.fin
  set cc : CosetMonomialIndex L s S → B := fun l => if l.1 = c then
    MvPowerSeries.coeff l.2 (f : MvPowerSeries (PositiveRootVariables L S) B) - MvPowerSeries.coeff l.2 (g : MvPowerSeries (PositiveRootVariables L S) B) else 0
  have hnull : IsNull (Ideal.span {algebraMap A B ϖ}) cc := fun k => by
    refine ((Set.finite_univ (α := Cos L s)).prod ((f.2 k).union (g.2 k))).subset fun l hl => ?_
    refine ⟨Set.mem_univ _, ?_⟩
    by_contra hn
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hn
    apply hl
    show cc l ∈ Ideal.span {algebraMap A B ϖ} ^ k
    simp only [cc]
    split_ifs
    · exact sub_mem hn.1 hn.2
    · exact zero_mem _
  have hsum : ∀ p, IsLimSum (Ideal.span {algebraMap A B ϖ}) (fun l => cc l * cosetMonomialValue L s S B l p) 0 := by
    intro p
    by_cases hp : p.1 = c
    · refine isLimSum_fiber c (fun a m ha => by simp [cc, ha]) ?_
      have h1 := isLimSum_nsum (IsRes.isNull_terms f.2 (pointCoordsInAlgebra p))
      have h2 := isLimSum_nsum (IsRes.isNull_terms g.2 (pointCoordsInAlgebra p))
      have h3 := h1.add (h2.mul_left (-1))
      have e : evF (Ideal.span {algebraMap A B ϖ}) (f : MvPowerSeries (PositiveRootVariables L S) B) (pointCoordsInAlgebra p) + -1 * evF (Ideal.span {algebraMap A B ϖ}) (g : MvPowerSeries (PositiveRootVariables L S) B) (pointCoordsInAlgebra p) = 0 := by
        rw [hfg p hp]; ring
      unfold evF at e
      rw [e] at h3
      refine IsLimSum.of_eq h3 fun m => ?_
      simp only [cc, cosetMonomialValue, hp, if_true, Pi.add_apply]
      unfold monomialValue₄ pointCoordsInAlgebra
      ring
    · simpa using (isLimSum_of_support (I := Ideal.span {algebraMap A B ϖ}) (g := fun l => cc l * cosetMonomialValue L s S B l p) ∅ fun l _ => by
        simp only [cc, cosetMonomialValue]
        split_ifs with h1 h2
        · exact absurd (h2.trans h1) hp
        · simp
        · simp
        · simp)
  have hz := h.ev cc hnull hsum
  apply Subtype.ext
  ext m
  have := congrFun hz (c, m)
  simp only [cc, if_true, Pi.zero_apply] at this
  exact sub_eq_zero.mp this
end

end PhiModuleTheory.O.OffsetWeightedBounds
end
end
section

noncomputable section
namespace PhiModuleTheory.O.OffsetWeightedBounds
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.RestrictedSeriesDerivative PhiModuleTheory.D PhiModuleTheory.O

section
variable {F : Type} [Field F] {O : Subring F} [IsLocalRing O] {L : LocalDataAtP O} {s : ℕ}
  {S : Finset L.Emb} {A : Type} [CommRing A] {ϖ : A} {𝔪 : Ideal A} {B : Type} [CommRing B]
  [Algebra A B] [Algebra O B] {β : Type} [Fintype β] [DecidableEq β] {R : L.IntegralMatrix₂ → Matrix β β B}
  {ch : L.IntegralMatrix₂ → Cos L s → Cos L s × (PositiveRootVariables L S → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S))}
  [IsAdicComplete (Ideal.span {algebraMap A B ϖ}) B]

theorem chart_one (h : FHyp L s S ϖ 𝔪 R ch) (c : Cos L s) :
    (ch 1 c).1 = c ∧ (ch 1 c).2 = identityCoordinates := by
  have hone := (monoid_action_lower_cocycle (S := S) (s := s) h.hyp.hJ h.hyp.hϖ h.hyp.hτ h.hyp.hτu).1
  have hc := h.chart 1 L.IwahoriTorusMonoid.one_mem c
  refine ⟨?_, funext fun v => res_eq h c _ _ fun p hp => ?_⟩
  · have := (hc (ptZero c) rfl).1
    rw [hone] at this
    exact this.symm
  · have := (hc p hp).2 v
    rw [hone] at this
    show _ = evF _ (MvPowerSeries.X v) (pointCoordsInAlgebra p)
    rw [restricted_eval_X]
    exact this.symm

theorem chart_mul (h : FHyp L s S ϖ 𝔪 R ch) {γ γ' : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriTorusMonoid) (hγ' : γ' ∈ L.IwahoriTorusMonoid)
    (c : Cos L s) :
    (ch (γ * γ') c).1 = (ch γ (ch γ' c).1).1 ∧
    (ch (γ * γ') c).2 = fun v => substA (Ideal.span {algebraMap A B ϖ}) (ch γ' c).2
      ((ch γ (ch γ' c).1).2 v) := by
  have hm := (monoid_action_lower_cocycle (S := S) (s := s) h.hyp.hJ h.hyp.hϖ h.hyp.hτ h.hyp.hτu).2.1 γ hγ γ' hγ'
  have h1 := h.chart (γ * γ') (L.IwahoriTorusMonoid.mul_mem hγ hγ') c
  have h2 := h.chart γ' hγ' c
  have h3 := h.chart γ hγ (ch γ' c).1
  refine ⟨?_, funext fun v => res_eq h c _ _ fun p hp => ?_⟩
  · have e1 := (h1 (ptZero c) rfl).1
    rw [(hm (ptZero c)).1] at e1
    rw [← e1]
    exact (h3 _ (h2 (ptZero c) rfl).1).1
  · have e1 : evF (Ideal.span {algebraMap A B ϖ}) (((ch (γ * γ') c).2 v : RestrictedSeriesSubalgebra _ _) : MvPowerSeries (PositiveRootVariables L S) B)
        (pointCoordsInAlgebra p) = algebraMap O B ((ptAct γ (ptAct γ' p)).2 v.1 v.2) := by
      rw [← (hm p).1]; exact ((h1 p hp).2 v).symm
    have e3 : algebraMap O B ((ptAct γ (ptAct γ' p)).2 v.1 v.2) =
        evF (Ideal.span {algebraMap A B ϖ}) (((ch γ (ch γ' c).1).2 v : RestrictedSeriesSubalgebra _ _) : MvPowerSeries (PositiveRootVariables L S) B)
          (pointCoordsInAlgebra (ptAct γ' p)) := (h3 _ (h2 p hp).1).2 v
    rw [e1, e3, coe_substA, evF_substF (fun i => ((ch γ' c).2 i).2) ((ch γ (ch γ' c).1).2 v).2]
    congr 1
    funext w
    exact (h2 p hp).2 w
end

end PhiModuleTheory.O.OffsetWeightedBounds
end
end
section

noncomputable section
namespace PhiModuleTheory.O.OffsetWeightedBounds
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.RestrictedSeriesDerivative PhiModuleTheory.D PhiModuleTheory.O

section
variable {F : Type} [Field F] {O : Subring F} [IsLocalRing O] {L : LocalDataAtP O} {s : ℕ}
  {S : Finset L.Emb} {A : Type} [CommRing A] {ϖ : A} {𝔪 : Ideal A} {B : Type} [CommRing B]
  [Algebra A B] [Algebra O B] {β : Type} [Fintype β] [DecidableEq β] {R : L.IntegralMatrix₂ → Matrix β β B}
  {ch : L.IntegralMatrix₂ → Cos L s → Cos L s × (PositiveRootVariables L S → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S))}
  [IsAdicComplete (Ideal.span {algebraMap A B ϖ}) B] [LinearOrder (PositiveRootVariables L S)] [Fintype (PositiveRootVariables L S)]

theorem one_le_variableWeight (v : PositiveRootVariables L S) : 1 ≤ wv L S v := by
  unfold wv ChangeOfWeight.UnipotentCoordinates.PositiveRoot.ht
  have := Fin.lt_def.mp v.2.2
  omega

theorem finite_formMonomialDegree_le (h : FHyp L s S ϖ 𝔪 R ch) (k n : ℕ) :
    {j : FIx L s S β k | formMonomialDegree L s S k j ≤ n}.Finite := by
  have : Finite (Cos L s) := h.hyp.fin
  have hm : {m : PositiveRootVariables L S →₀ ℕ | weightedDegree (wv L S) m ≤ n}.Finite := by
    refine ((Set.Finite.pi (t := fun _ : PositiveRootVariables L S => Set.Iic n) fun _ => Set.finite_Iic n).preimage
      Finsupp.equivFunOnFinite.injective.injOn).subset fun m hm => ?_
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, Set.mem_Iic, true_implies]
    intro v
    refine le_trans ?_ hm
    show m v ≤ m.sum fun i k => wv L S i * k
    by_cases hv : v ∈ m.support
    · refine le_trans ?_ (Finset.single_le_sum (f := fun i => wv L S i * m i) (fun _ _ => Nat.zero_le _) hv)
      have := one_le_variableWeight v
      show m v ≤ wv L S v * m v
      nlinarith
    · rw [Finsupp.notMem_support_iff.mp hv]; exact Nat.zero_le _
  refine ((Set.finite_univ.prod hm).prod Set.finite_univ).subset fun j hj => ?_
  simp only [Set.mem_setOf_eq] at hj
  unfold formMonomialDegree monomialWeightedDegree₂ at hj
  exact ⟨⟨Set.mem_univ _, le_trans (Nat.le_add_right _ _) hj⟩, Set.mem_univ _⟩

theorem formKernel_mem_span_pow (h : FHyp L s S ϖ 𝔪 R ch) (k : ℕ) {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriTorusMonoid) (j l : FIx L s S β k) :
    fKer L s S ϖ R ch k γ j l ∈ Ideal.span {algebraMap A B ϖ ^ (formMonomialDegree L s S k l - formMonomialDegree L s S k j)} := by
  unfold fKer
  split_ifs
  · rw [Ideal.mem_span_singleton]
    apply Dvd.dvd.mul_left
    have := pullback_coeff_dvd (ch γ l.1.1).2 (fun v => of_wtB (h.wt γ hγ _ v))
      (bForm L S ϖ j.1.2 j.2.2.1) j.1.2 j.2.2.1 (by unfold bForm; rw [if_pos rfl])
      (fun K' hK' => by unfold bForm; rw [if_neg hK']) l.2.2.1 l.1.2
    unfold formMonomialDegree monomialWeightedDegree₂
    exact this
  · exact zero_mem _

open Classical in
theorem formKernel_one (h : FHyp L s S ϖ 𝔪 R ch) (k : ℕ) (j l : FIx L s S β k) :
    fKer L s S ϖ R ch k 1 j l = if j = l then 1 else 0 := by
  obtain ⟨h1, h2⟩ := chart_one h l.1.1
  unfold fKer
  rw [h1, h2, pbR_identityCoordinates, h.one]
  obtain ⟨⟨c, m⟩, b, K, hK⟩ := j
  obtain ⟨⟨c', m'⟩, b', K', hK'⟩ := l
  simp only [bForm]
  split_ifs with hc <;> by_cases hb : b' = b <;> by_cases hk : K' = K <;> by_cases hm : m' = m <;>
    simp_all [Matrix.one_apply, MvPowerSeries.coeff_monomial, Prod.ext_iff]
end

end PhiModuleTheory.O.OffsetWeightedBounds
end
end
section

noncomputable section
namespace PhiModuleTheory.O.OffsetWeightedBounds
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.RestrictedSeriesDerivative PhiModuleTheory.D PhiModuleTheory.O

section
variable {B : Type} [CommRing B] {I : Ideal B}

theorem isLimSum_comp_inj {J J' : Type} {f : J' → J} (hf : Function.Injective f) {g : J → B} {L : B}
    (h0 : ∀ x, x ∉ Set.range f → g x = 0) (h : IsLimSum I g L) : IsLimSum I (fun x => g (f x)) L := by
  classical
  intro k
  obtain ⟨S, hS, hSL⟩ := h k
  refine ⟨S.preimage f hf.injOn, fun x hx => hS _ fun hm => hx (Finset.mem_preimage.mpr hm), ?_⟩
  rwa [Finset.sum_preimage f S hf.injOn g fun x _ hx => h0 x hx]
end

section
variable {F : Type} [Field F] {O : Subring F} [IsLocalRing O] {L : LocalDataAtP O} {s : ℕ}
  {S : Finset L.Emb} {A : Type} [CommRing A] {ϖ : A} {𝔪 : Ideal A} {B : Type} [CommRing B]
  [Algebra A B] [Algebra O B] {β : Type} [Fintype β] [DecidableEq β] {R : L.IntegralMatrix₂ → Matrix β β B}
  {ch : L.IntegralMatrix₂ → Cos L s → Cos L s × (PositiveRootVariables L S → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S))}
  [IsAdicComplete (Ideal.span {algebraMap A B ϖ}) B] [LinearOrder (PositiveRootVariables L S)] [Fintype (PositiveRootVariables L S)]

def formIndexReorderEquiv (k : ℕ) : FIx L s S β k ≃
    Cos L s × (((PositiveRootVariables L S →₀ ℕ) × {K : Finset (PositiveRootVariables L S) // K.card = k}) × β) where
  toFun q := (q.1.1, ((q.1.2, q.2.2), q.2.1))
  invFun x := ((x.1, x.2.1.1), (x.2.2, x.2.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

omit [IsLocalRing O] [LinearOrder (PositiveRootVariables L S)] [Fintype (PositiveRootVariables L S)] in
theorem bForm_self (l : PositiveRootVariables L S →₀ ℕ) (K : Finset (PositiveRootVariables L S)) :
    bForm (B := B) L S ϖ l K K = restrictedMonomial₂ l := by
  unfold bForm; rw [if_pos rfl]; rfl

omit [IsLocalRing O] [LinearOrder (PositiveRootVariables L S)] [Fintype (PositiveRootVariables L S)] in
theorem bForm_ne (l : PositiveRootVariables L S →₀ ℕ) (K K' : Finset (PositiveRootVariables L S)) (h : K' ≠ K) :
    bForm (B := B) L S ϖ l K K' = 0 := by
  unfold bForm; rw [if_neg h]
omit [IsLocalRing O] [Fintype β] [LinearOrder (PositiveRootVariables L S)] in
theorem pullback_basisForm_eq_zero_of_card_ne (y : PositiveRootVariables L S → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S)) (l : PositiveRootVariables L S →₀ ℕ)
    (K K' : Finset (PositiveRootVariables L S)) (h : K.card ≠ K'.card) [LinearOrder (PositiveRootVariables L S)] :
    pbR (Ideal.span {algebraMap A B ϖ}) y (bForm L S ϖ l K) K' = 0 := by
  rw [pullback_single₂ y _ K (bForm_ne l K) K']
  unfold finsetMinor
  rw [dif_neg h, mul_zero]

theorem formKernel_mul (h : FHyp L s S ϖ 𝔪 R ch) (k : ℕ) {γ γ' : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriTorusMonoid) (hγ' : γ' ∈ L.IwahoriTorusMonoid)
    (j l : FIx L s S β k) :
    IsLimSum (Ideal.span {algebraMap A B ϖ})
      (fun q => fKer L s S ϖ R ch k γ j q * fKer L s S ϖ R ch k γ' q l)
      (fKer L s S ϖ R ch k (γ * γ') j l) := by
  classical
  obtain ⟨hc1, hc2⟩ := chart_mul h hγ hγ' l.1.1
  by_cases hcj : (ch γ (ch γ' l.1.1).1).1 = j.1.1
  · have hX := pullback_coeff_limit_sum (ch γ' l.1.1).2
      (pbR _ (ch γ (ch γ' l.1.1).1).2 (bForm L S ϖ j.1.2 j.2.2.1)) (bForm L S ϖ)
      bForm_self (fun m K K' hK' => bForm_ne m K K' hK') l.2.2.1 l.1.2
    have hX' := isLimSum_comp_inj
      (f := fun q : (PositiveRootVariables L S →₀ ℕ) × {K : Finset (PositiveRootVariables L S) // K.card = k} => (q.1, q.2.1))
      (fun x y hxy => by
        obtain ⟨h1, h2⟩ := Prod.ext_iff.mp hxy
        exact Prod.ext h1 (Subtype.ext h2)) (fun x hx => by
        have hk : x.2.card ≠ k := fun hk => hx ⟨(x.1, ⟨x.2, hk⟩), rfl⟩
        rw [pullback_basisForm_eq_zero_of_card_ne _ _ _ _ (by rw [j.2.2.2]; exact Ne.symm hk)]
        simp) hX
    have hP := isLimSum_prod_fin (I := Ideal.span {algebraMap A B ϖ})
      (g := fun x : ((PositiveRootVariables L S →₀ ℕ) × {K : Finset (PositiveRootVariables L S) // K.card = k}) × β =>
        (R γ' l.2.1 x.2 * R γ x.2 j.2.1) *
          (MvPowerSeries.coeff x.1.1 ((pbR _ (ch γ (ch γ' l.1.1).1).2 (bForm L S ϖ j.1.2 j.2.2.1)
            x.1.2.1 : RestrictedSeriesSubalgebra _ _) : MvPowerSeries (PositiveRootVariables L S) B) *
          MvPowerSeries.coeff l.1.2 ((pbR _ (ch γ' l.1.1).2 (bForm L S ϖ x.1.1 x.1.2.1) l.2.2.1 :
            RestrictedSeriesSubalgebra _ _) : MvPowerSeries (PositiveRootVariables L S) B)))
      fun b => hX'.mul_left (R γ' l.2.1 b * R γ b j.2.1)
    have hF := isLimSum_fiber (I := Ideal.span {algebraMap A B ϖ}) (ch γ' l.1.1).1
      (g := fun x : Cos L s × (((PositiveRootVariables L S →₀ ℕ) × {K : Finset (PositiveRootVariables L S) // K.card = k}) × β) =>
        if x.1 = (ch γ' l.1.1).1 then (R γ' l.2.1 x.2.2 * R γ x.2.2 j.2.1) *
          (MvPowerSeries.coeff x.2.1.1 ((pbR _ (ch γ (ch γ' l.1.1).1).2 (bForm L S ϖ j.1.2 j.2.2.1)
            x.2.1.2.1 : RestrictedSeriesSubalgebra _ _) : MvPowerSeries (PositiveRootVariables L S) B) *
          MvPowerSeries.coeff l.1.2 ((pbR _ (ch γ' l.1.1).2 (bForm L S ϖ x.2.1.1 x.2.1.2.1) l.2.2.1 :
            RestrictedSeriesSubalgebra _ _) : MvPowerSeries (PositiveRootVariables L S) B)) else 0)
      (fun a m ha => by simp only [if_neg ha]) (IsLimSum.of_eq hP fun x => by simp only [if_true])
    have hE := PhiModuleTheory.D.NullFamilyProducts.isLimSum_equiv _ (formIndexReorderEquiv k) hF
    have hV : fKer L s S ϖ R ch k (γ * γ') j l = ∑ b, (R γ' l.2.1 b * R γ b j.2.1) *
        MvPowerSeries.coeff l.1.2 ((pbR _ (ch γ' l.1.1).2
          (pbR _ (ch γ (ch γ' l.1.1).1).2 (bForm L S ϖ j.1.2 j.2.2.1)) l.2.2.1 : RestrictedSeriesSubalgebra _ _) :
            MvPowerSeries (PositiveRootVariables L S) B) := by
      unfold fKer
      rw [if_pos (hc1.trans hcj), hc2, ← pbR_comp, h.mul γ hγ γ' hγ', Matrix.mul_apply, Finset.sum_mul]
    rw [hV]
    refine IsLimSum.of_eq hE fun q => ?_
    obtain ⟨⟨cq, mq⟩, bq, Kq⟩ := q
    simp only [formIndexReorderEquiv, Equiv.coe_fn_mk]
    unfold fKer
    by_cases hq : cq = (ch γ' l.1.1).1
    · subst hq
      dsimp only
      simp only [hcj, if_true, eq_self_iff_true]
      ring
    · dsimp only
      simp [hq, Ne.symm hq]
  · have hz : fKer L s S ϖ R ch k (γ * γ') j l = 0 := by
      unfold fKer; rw [if_neg (by rw [hc1]; exact hcj)]
    rw [hz]
    refine IsLimSum.of_eq (isLimSum_of_support (I := Ideal.span {algebraMap A B ϖ})
      (g := fun _ : FIx L s S β k => (0 : B)) ∅ fun _ _ => rfl) fun q => ?_
    unfold fKer
    by_cases hq : (ch γ' l.1.1).1 = q.1.1
    · rw [if_neg (by rw [← hq]; exact hcj), zero_mul]
    · rw [if_neg hq, mul_zero]
end

end PhiModuleTheory.O.OffsetWeightedBounds
end
end
section

namespace PhiModuleTheory.O
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D

theorem formKer : FormKer := by
  intro F _ O _ L s S _ _ A _ ϖ 𝔪 B _ _ _ _ β _ _ R ch h k
  exact {
    lev := OffsetWeightedBounds.finite_formMonomialDegree_le h k
    cpl := h.cpl
    mem := h.mem
    fin := h.fin
    wt := fun δ j l => OffsetWeightedBounds.formKernel_mem_span_pow h k δ.2 j l
    one := fun j l => by
      show (j = l → fKer L s S ϖ R ch k 1 j l = 1) ∧ (j ≠ l → fKer L s S ϖ R ch k 1 j l = 0)
      rw [OffsetWeightedBounds.formKernel_one h k j l]
      exact ⟨fun hjl => if_pos hjl, fun hjl => if_neg hjl⟩
    mul := fun δ δ' j l => OffsetWeightedBounds.formKernel_mul h k δ.2 δ'.2 j l }

end PhiModuleTheory.O
end
section

namespace PhiModuleTheory.O
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.NullFamilyForms ChangeOfWeight.RestrictedSeriesDerivative PhiModuleTheory.D PhiModuleTheory.O.BasisFormRows

theorem torsT0 : TorsT0 := by
  intro F _ O _ L s S _ _ A _ ϖ 𝔪 B _ _ _ _ β _ _ R ch p c M ε bd hF hDM hbd hch hP
  classical
  let _ : Fintype (Cos L s) := @Fintype.ofFinite _ hF.hyp.fin
  choose k0 M' hk using hch
  choose Q hQ using hP
  have isAffineOpen_coverInter : ∀ (c' : Cos L s) v, affineSeriesMap (I := Ideal.span {algebraMap A B ϖ}) (k0 c') (M' c') v ∈
      PolynomialRestrictedSeries (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S) := fun c' v => aff_mem _ _ v
  have hbF : ∀ (l : PositiveRootVariables L S →₀ ℕ) (K : Finset (PositiveRootVariables L S)), bForm (B := B) L S ϖ l K =
      basisRestrictedForm (I := Ideal.span {algebraMap A B ϖ}) l K := by
    intro l K
    funext K'
    unfold bForm basisRestrictedForm
    by_cases h : K' = K
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
  have hdMat : ∀ n (j : FIx L s S β n) i, dMat (B := B) L s S ϖ n j i = deRhamMatrixEntry j i := by
    intro n j i
    simp only [dMat, deRhamMatrixEntry, hbF, coeff_dRes', coeffs_basisRestrictedForm]
    split_ifs <;> rfl
  have hK : ∀ n (j l : FIx L s S β n), fKer L s S ϖ R ch n L.t0 j l =
      GmMat (fun c' => (ch L.t0 c').1) (R L.t0)
        (fun c' l K => rho (algebraMap A B ϖ) (coeffs (pbR (Ideal.span {algebraMap A B ϖ})
          (affineSeriesMap (k0 c') (M' c')) (basisRestrictedForm l K)))) j l := by
    intro n j l
    simp only [fKer, GmMat, hbF, pullback_affine_chart (algebraMap A B ϖ) (k0 _) (M' _) _ (hk _), coeff_rhoRes]
  have hsm : ∀ (b : B), ((p : ℕ) : A) ^ c • b = (p : B) ^ c * b := fun b => by
    rw [Algebra.smul_def, map_pow, map_natCast]
  refine ⟨fun x hx => ?_, fun k x hx => ?_⟩
  · refine ⟨(ε 1).symm (fun i => pair ϖ (GmMat (fun c' => (ch L.t0 c').1) (R L.t0)
      (fun c' l K => hmt Q (coeffs (pbR (Ideal.span {algebraMap A B ϖ}) (affineSeriesMap (k0 c') (M' c')) (basisRestrictedForm l K))))
      i) (ε 0 x)), ?_⟩
    apply (ε 0).injective
    funext j'
    rw [hbd 0 _ j', LinearEquiv.apply_symm_apply, LinearEquiv.map_smul, Pi.smul_apply, (hDM 0).act, hsm]
    unfold pair
    simp only [hdMat, hK]
    exact hom0 _ _ _ isAffineOpen_coverInter hQ (ε 0 x) hx j'
  · have hker : ∀ m : FIx L s S β k, adicSum₂ (Ideal.span {algebraMap A B ϖ})
        (fun l => deRhamMatrixEntry m l * ε (k + 1) x l) = 0 := by
      intro m
      have h := hbd k x m
      rw [LinearMap.mem_ker.mp hx, map_zero] at h
      unfold pair at h
      simp only [hdMat] at h
      exact h.symm
    refine ⟨(ε (k + 1 + 1)).symm (fun i => pair ϖ (GmMat (fun c' => (ch L.t0 c').1) (R L.t0)
      (fun c' l K => hmt Q (coeffs (pbR (Ideal.span {algebraMap A B ϖ}) (affineSeriesMap (k0 c') (M' c')) (basisRestrictedForm l K))))
      i) (ε (k + 1) x)), ?_⟩
    apply (ε (k + 1)).injective
    funext j'
    rw [hbd (k + 1) _ j', LinearEquiv.apply_symm_apply, LinearEquiv.map_smul, Pi.smul_apply,
      (hDM (k + 1)).act, hsm]
    unfold pair
    simp only [hdMat, hK]
    exact homotopy_formula_succ _ _ _ isAffineOpen_coverInter hQ (ε (k + 1) x) hker j'

end PhiModuleTheory.O
end
section

noncomputable section
namespace PhiModuleTheory.O
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.NullFamilyForms ChangeOfWeight.RestrictedSeriesDerivative PhiModuleTheory.D

namespace DeRhamCokernelTorsion

section
variable {F : Type} [Field F] {O : Subring F} (L : LocalDataAtP O) (s : ℕ) (S : Finset L.Emb)
  {A : Type} [CommRing A] {B : Type} [CommRing B] [Algebra A B] [Algebra O B] (ϖ : A)
  [LinearOrder (PositiveRootVariables L S)] [Fintype (PositiveRootVariables L S)] [IsAdicComplete (Ideal.span {algebraMap A B ϖ}) B]

omit [Algebra O B] in
theorem pullback_const_one (y : PositiveRootVariables L S → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S)) :
    pbR _ y (bForm (B := B) L S ϖ 0 ∅) ∅ = 1 := by
  have e := OffsetWeightedBounds.pullback_single₂ (I := Ideal.span {algebraMap A B ϖ}) y (bForm (B := B) L S ϖ 0 ∅) ∅
    (fun K' h => by unfold bForm; exact if_neg h) ∅
  rw [e]
  have h1 : bForm (B := B) L S ϖ 0 ∅ ∅ = 1 := by
    unfold bForm
    rw [if_pos rfl]
    apply Subtype.ext
    simp
  rw [h1, map_one, one_mul]
  simp only [finsetMinor]
  have : IsEmpty (Fin (∅ : Finset (PositiveRootVariables L S)).card) := by rw [Finset.card_empty]; infer_instance
  rw [dif_pos trivial]
  exact Matrix.det_isEmpty

variable {β : Type} [Fintype β] [DecidableEq β]

omit [Algebra O B] [Fintype β] [DecidableEq β] in
theorem fKer_const (R : L.IntegralMatrix₂ → Matrix β β B)
    (ch : L.IntegralMatrix₂ → Cos L s → Cos L s × (PositiveRootVariables L S → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S)))
    (γ : L.IntegralMatrix₂) (j l : FIx L s S β 0) (hj : j.1.2 = 0) (hl : l.1.2 ≠ 0) :
    fKer L s S ϖ R ch 0 γ j l = 0 := by
  unfold fKer
  split_ifs with h
  · have hjK : j.2.2.1 = ∅ := Finset.card_eq_zero.1 j.2.2.2
    have hlK : l.2.2.1 = ∅ := Finset.card_eq_zero.1 l.2.2.2
    rw [hjK, hlK, hj, pullback_const_one]
    simp [MvPowerSeries.coeff_one, hl]
  · rfl

omit [IsAdicComplete (Ideal.span {algebraMap A B ϖ}) B] [Fintype β] [DecidableEq β] [Algebra O B] in
theorem dMat_const (j : FIx L s S β 0) (hj : j.1.2 = 0) (l : FIx L s S β 1) :
    dMat (B := B) L s S ϖ 0 j l = 0 := by
  by_contra h
  obtain ⟨-, -, u, -, -, hm⟩ := BasisFormCoefficients.dMat_ne L s S ϖ 0 j l h
  rw [hj] at hm
  have := congrArg (fun f : PositiveRootVariables L S →₀ ℕ => f u) hm
  simp at this

end

end DeRhamCokernelTorsion
end PhiModuleTheory.O
end
end
section

noncomputable section
namespace PhiModuleTheory.O
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.NullFamilyForms ChangeOfWeight.RestrictedSeriesDerivative PhiModuleTheory.D

namespace DeRhamCokernelTorsion

section
variable {F : Type} [Field F] {O : Subring F} [IsLocalRing O] (L : LocalDataAtP O) (s : ℕ) (S : Finset L.Emb)
  {A : Type} [CommRing A] (ϖ : A) {𝔪 : Ideal A} {B : Type} [CommRing B] [Algebra A B] [Algebra O B]
  [LinearOrder (PositiveRootVariables L S)] [Fintype (PositiveRootVariables L S)] [IsAdicComplete (Ideal.span {algebraMap A B ϖ}) B]
  {β : Type} [Fintype β] [DecidableEq β]

omit [IsLocalRing O] [Algebra O B] [LinearOrder (PositiveRootVariables L S)] [Fintype (PositiveRootVariables L S)] [Fintype β] [DecidableEq β] in
def kZero {M0 : ProfiniteCoefficientModule A L.IwahoriTorusMonoid} (ε0 : M0.X ≃ₗ[A] (FIx L s S β 0 → B)) : Submodule A M0.X where
  carrier := {x | ∀ j : FIx L s S β 0, j.1.2 = 0 → ε0 x j = 0}
  add_mem' := fun {a b} ha hb j hj => by rw [map_add, Pi.add_apply, ha j hj, hb j hj, add_zero]
  zero_mem' := fun j _ => by rw [map_zero]; rfl
  smul_mem' := fun c x hx j hj => by rw [map_smul, Pi.smul_apply, hx j hj, smul_zero]

omit [IsLocalRing O] [Algebra O B] [LinearOrder (PositiveRootVariables L S)] [Fintype (PositiveRootVariables L S)] [Fintype β] [DecidableEq β] in
theorem mem_kZero {M0 : ProfiniteCoefficientModule A L.IwahoriTorusMonoid} (ε0 : M0.X ≃ₗ[A] (FIx L s S β 0 → B)) (x : M0.X) :
    x ∈ kZero L s S ε0 ↔ ∀ j : FIx L s S β 0, j.1.2 = 0 → ε0 x j = 0 := Iff.rfl

omit [IsLocalRing O] [Algebra O B] [Fintype β] [DecidableEq β] in
theorem kZero_stable (R : L.IntegralMatrix₂ → Matrix β β B)
    (ch : L.IntegralMatrix₂ → Cos L s → Cos L s × (PositiveRootVariables L S → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S)))
    {M0 : ProfiniteCoefficientModule A L.IwahoriTorusMonoid} (ε0 : M0.X ≃ₗ[A] (FIx L s S β 0 → B))
    (hM : IsDistributionModule ϖ 𝔪 (formMonomialDegree L s S 0) (fun γ => fKer L s S ϖ R ch 0 γ.1) M0 ε0) :
    IsStableSubmodule₅ M0 (kZero L s S ε0) := by
  intro δ x hx j hj
  rw [hM.act δ x j]
  unfold pair
  rw [nsum_eq_sum_of_support_subset ∅ fun l _ => ?_]
  · simp
  · by_cases hl : l.1.2 = 0
    · rw [hx l hl, mul_zero]
    · rw [fKer_const L s S ϖ R ch δ.1 j l hj hl, zero_mul]

omit [IsLocalRing O] [Algebra O B] [Fintype β] [DecidableEq β] in
theorem range_le_kZero {M1 M0 : ProfiniteCoefficientModule A L.IwahoriTorusMonoid} (ε0 : M0.X ≃ₗ[A] (FIx L s S β 0 → B))
    (ε1 : M1.X ≃ₗ[A] (FIx L s S β 1 → B)) (bd0 : ProfiniteCoefficientModule.Hom M1 M0)
    (hbd : ∀ x j', ε0 (bd0.1 x) j' = pair ϖ (dMat L s S ϖ 0 j') (ε1 x)) :
    LinearMap.range bd0.1 ≤ kZero L s S ε0 := by
  rintro _ ⟨x, rfl⟩ j hj
  rw [hbd, show dMat (B := B) L s S ϖ 0 j = 0 from funext (dMat_const L s S ϖ j hj),
    NullFamilyRows.pair_zero_left]

theorem bd_ex (R : L.IntegralMatrix₂ → Matrix β β B)
    (ch : L.IntegralMatrix₂ → Cos L s → Cos L s × (PositiveRootVariables L S → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S)))
    (hF : FHyp L s S ϖ 𝔪 R ch) (M : ℕ → ProfiniteCoefficientModule A L.IwahoriTorusMonoid) (ε : ∀ k, (M k).X ≃ₗ[A] (FIx L s S β k → B))
    (hK : ∀ k, Ker A L.IwahoriTorusMonoid ϖ 𝔪 B (FIx L s S β k) (formMonomialDegree L s S k) (fun γ => fKer L s S ϖ R ch k γ.1))
    (hM : ∀ k, IsDistributionModule ϖ 𝔪 (formMonomialDegree L s S k) (fun γ => fKer L s S ϖ R ch k γ.1) (M k) (ε k)) :
    ∃ bd : ∀ k, ProfiniteCoefficientModule.Hom (M (k + 1)) (M k),
      ∀ k x j', ε k ((bd k).1 x) j' = pair ϖ (dMat L s S ϖ k j') (ε (k + 1) x) := by
  choose bd hbd using fun k => homK A L.IwahoriTorusMonoid ϖ 𝔪 B _ _ _ _ _ _ (M (k + 1)) (M k) (ε (k + 1)) (ε k)
    (dMat L s S ϖ k) (hK (k + 1)) (hK k) (hM (k + 1)) (hM k)
    (deRham_hom F O L s S A ϖ 𝔪 B β R ch hF k).1 (fun δ j' l => (deRham_hom F O L s S A ϖ 𝔪 B β R ch hF k).2.2 δ j' l)
  exact ⟨bd, hbd⟩

omit [IsLocalRing O] [Algebra O B] [Fintype β] [DecidableEq β] in
theorem bd_bd (M : ℕ → ProfiniteCoefficientModule A L.IwahoriTorusMonoid) (ε : ∀ k, (M k).X ≃ₗ[A] (FIx L s S β k → B))
    (bd : ∀ k, ProfiniteCoefficientModule.Hom (M (k + 1)) (M k))
    (hbd : ∀ k x j', ε k ((bd k).1 x) j' = pair ϖ (dMat L s S ϖ k j') (ε (k + 1) x)) :
    ∀ k x, (bd k).1 ((bd (k + 1)).1 x) = 0 := by
  intro k x
  apply (ε k).injective
  funext j'
  rw [hbd, map_zero]
  rw [show ε (k + 1) ((bd (k + 1)).1 x) = fun l => pair ϖ (dMat L s S ϖ (k + 1) l) (ε (k + 1 + 1) x) from
    funext fun l => hbd (k + 1) x l]
  rw [AdicPairingComposition.pair_comp ϖ (BasisFormCoefficients.dMat_null L s S ϖ k j') (fun l => BasisFormCoefficients.dMat_null L s S ϖ (k + 1) l)]
  rw [show (fun m => pair ϖ (dMat (B := B) L s S ϖ k j') (fun l => dMat (B := B) L s S ϖ (k + 1) l m)) = 0
    from funext fun m => dMat_dMat L s S ϖ k j' m, NullFamilyRows.pair_zero_left]
  rfl

omit [IsLocalRing O] [Algebra O B] [IsAdicComplete (Ideal.span {algebraMap A B ϖ}) B] [Fintype β]
  [DecidableEq β] [LinearOrder (PositiveRootVariables L S)] in
theorem subsingleton_forms_of_card_lt (k : ℕ) (hk : Fintype.card (PositiveRootVariables L S) < k) (M : ProfiniteCoefficientModule A L.IwahoriTorusMonoid)
    (ε : M.X ≃ₗ[A] (FIx L s S β k → B)) : Subsingleton M.X := by
  have : IsEmpty (FIx L s S β k) :=
    ⟨fun j => absurd (j.2.2.2 ▸ Finset.card_le_univ j.2.2.1) (not_le.2 hk)⟩
  exact ε.toEquiv.subsingleton

end

end DeRhamCokernelTorsion
end PhiModuleTheory.O
end
end
