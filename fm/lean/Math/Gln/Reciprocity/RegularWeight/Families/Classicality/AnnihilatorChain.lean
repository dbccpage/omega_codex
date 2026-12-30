import Gln.Reciprocity.RegularWeight.Families.Classicality.MixedTwistedModules
import Gln.Reciprocity.RegularWeight.Families.DistributionModules.UnitriangularMinors
import Gln.Reciprocity.RegularWeight.Families.Distributions.ConcretePoints
import Gln.Reciprocity.RegularWeight.Families.DistributionModules.Filtration
import Gln.Reciprocity.RegularWeight.Families.Classicality.DoubleCosetTorsion
import Gln.Reciprocity.RegularWeight.Families.DeRhamComplex.ExteriorDerivative
import Gln.Reciprocity.RegularWeight.Families.Classicality.TwistedExponents
section

noncomputable section
namespace PhiModuleTheory.O
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.MinorMonomialLattice PhiModuleTheory.D

namespace ClassicalAnnihilatorChain

section
variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O} {s : ℕ} {S : Finset L.Emb}

theorem clV_top (B : Type) [CommRing B] [Algebra O B] (β : Type) [DecidableEq β] (μ : S → Fin L.m → ℤ)
    (r : ℕ) : clV (s := s) (S := S) B β μ r ⊆ clV (s := s) (S := S) B β μ s := by
  rintro f ⟨φ, ch, b₀, rfl⟩
  refine ⟨fun c => φ (MonomialClassicalSubspace.cosetChangeLevel L s r c), ch, b₀, ?_⟩
  have key : ∀ p : Pt L s S, MonomialClassicalSubspace.cosetChangeLevel L s r (levelCoset s p) = levelCoset r p := fun p => by
    rw [show levelCoset s p = p.1 from p.1.mk_rep]; rfl
  funext p b
  simp only [key]

theorem ident_empty {B : Type} [CommRing B] [Algebra O B] (hE : IsEmpty L.Emb)
    (cf : CosetMonomialIndex L s S → B) (h : ∀ p, IsLimSum (Ideal.span {(0 : B)}) (fun l => cf l * cosetMonomialValue L s S B l p) 0) :
    cf = 0 := by
  classical
  have : IsEmpty S := ⟨fun e => hE.false e.1⟩
  funext ⟨c, m⟩
  have hm : ∀ m' : PositiveRootVariables L S →₀ ℕ, m' = 0 := fun m' => Subsingleton.elim _ _
  let p : Pt L s S := (c, fun e => isEmptyElim e)
  have hev : ∀ l : CosetMonomialIndex L s S, cosetMonomialValue L s S B l p = if c = l.1 then 1 else 0 := by
    rintro ⟨c', m'⟩
    rw [hm m']
    simp [cosetMonomialValue, p]
  obtain ⟨T, hT1, hT2⟩ := h p 1
  rw [pow_one, Ideal.span_singleton_eq_bot.2 rfl] at hT1 hT2
  rw [hm m]
  show cf (c, 0) = 0
  have hg : ∀ l : CosetMonomialIndex L s S, cf l * cosetMonomialValue L s S B l p = if l = (c, 0) then cf (c, 0) else 0 := by
    rintro ⟨c', m'⟩
    rw [hev, hm m']
    by_cases hc : c = c'
    · subst hc; simp
    · simp [hc, Ne.symm hc]
  by_cases hin : ((c, 0) : CosetMonomialIndex L s S) ∈ T
  · have := Ideal.mem_bot.1 hT2
    simp only [hg, sub_zero, Finset.sum_ite_eq', if_pos hin] at this
    exact this
  · have := Ideal.mem_bot.1 (hT1 (c, 0) hin)
    simpa [hg] using this
end

end ClassicalAnnihilatorChain

open ClassicalAnnihilatorChain PhiModuleTheory.D.AnnihilatorStability in
theorem classicalAnnihilatorChain_holds : ClassicalAnnihilatorChain₂ := by
  intro F _ O _ L s S A _ ϖ 𝔪 B _ _ _ _ β _ _ lam RA P KP εP Tp _ U 𝔇 t ϖO hL _ hinj hϖO hτ hlam hK hM
    hRep hD hcls
  classical
  have hid : ∀ c : CosetMonomialIndex L s S → B, IsNull (Ideal.span {algebraMap A B ϖ}) c →
      (∀ p, IsLimSum (Ideal.span {algebraMap A B ϖ}) (fun l => c l * cosetMonomialValue L s S B l p) 0) → c = 0 := by
    by_cases hπ : algebraMap A B ϖ = 0
    · have hE : IsEmpty L.Emb := ⟨fun e => hL.hτ e (zero_dvd_iff.1 (by
        have h0 : ϖO = 0 := hinj (by rw [hϖO, hπ, map_zero])
        simpa [h0] using hτ e))⟩
      intro c _ h
      rw [hπ] at h
      exact ident_empty hE c h
    · exact PositiveRootVariablesFinite.ident_c L s S hK.cpl hπ hϖO
  obtain ⟨hsub, _, hact⟩ := annK A L.IwahoriTorusMonoid ϖ 𝔪 B (CosetMonomialIndex L s S) (Pt L s S) β (fun jb => monomialWeightedDegree₂ L s S jb.1)
    (cosetMonomialValue L s S B) KP P εP hK hM hid
  have hrows : ∀ r, ∀ f ∈ clV (s := s) (S := S) B β (fun e : S => lam e) r, ∃ T, Rows ϖ (cosetMonomialValue L s S B) f T :=
    fun r => MonomialClassicalSubspace.rows_clV L s S ϖ B β _ r hL.fin
  have hst := clSt F O L s S B β (fun e : S => lam e) RA hL (fun e => hlam e) hinj
  choose Nr hNr using fun r => hsub (clV (s := s) (S := S) B β (fun e : S => lam e) (min r s))
  have hmem : ∀ r x, x ∈ Nr r ↔
      x ∈ AnnihilatorDistributions ϖ (cosetMonomialValue L s S B) P εP (clV (s := s) (S := S) B β (fun e : S => lam e) (min r s)) :=
    fun r x => by rw [← (hNr r).1]; rfl
  have hstb : ∀ r, IsStableSubmodule₅ P (Nr r) := by
    intro r
    refine isStableSubmodule_of_generators P (Nr r) fun γ hγ x hx => ?_
    rw [hmem] at hx ⊢
    refine hact γ (ptAct γ.1) (clW B β _ RA γ.1) (hRep γ) _ _ (hrows _) ?_ x hx
    rcases hγ with hγ | hγ
    · exact hst.1 γ.1 hγ (min r s) (min_le_right _ _)
    · exact hst.2.1 γ.1 hγ (min r s) (min_le_right _ _)
  have ht0s : ∀ r < s, ∀ x ∈ Nr r, P.act ⟨L.t0, L.t0_mem⟩ x ∈ Nr (r + 1) := by
    intro r hr x hx
    rw [hmem] at hx ⊢
    rw [min_eq_left hr.le] at hx
    rw [min_eq_left (Nat.succ_le_of_lt hr)]
    exact hact ⟨L.t0, L.t0_mem⟩ (ptAct L.t0) (clW B β _ RA L.t0) (hRep _) _ _ (hrows _)
      (hst.2.2 r hr) x hx
  refine ⟨Nr, hstb, fun r => ?_, fun r _ x hx => ?_, fun r hr δ hδ x hx => ?_⟩
  · rw [(hNr r).1]
    rcases le_total r s with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, Set.Subset.antisymm (MonomialClassicalSubspace.clV_mono hL.hϖ B β _ h) (clV_top B β _ r)]
  · rw [hmem] at hx ⊢
    exact annihilator_anti₂ ϖ _ P εP (MonomialClassicalSubspace.clV_mono hL.hϖ B β _ (min_le_min_right s (Nat.le_succ r))) hx
  · obtain ⟨k, k', _, _, rfl⟩ := (hD.2.1 δ).1 hδ
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
    exact hstb (r + 1) k _ (ht0s r hr _ (hstb r k' x hx))

end PhiModuleTheory.O
end
end
section

noncomputable section
namespace PhiModuleTheory.O
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D PhiModuleTheory.D.WeightedCoefficientBounds PhiModuleTheory.O.CosetChartExistence

theorem fHypEx : FHypEx := by
  intro F _ O _ L s S _ _ A _ ϖ 𝔪 B _ _ _ _ _ β _ _ R ϖO hyp hcm hinj hϖO hdiv hmem hfin hπ0 hR1 hRm
  classical
  have hex : ∀ (γ : L.IntegralMatrix₂) (c : Cos L s), ∃ Y : PositiveRootVariables L S → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S),
      (γ ∈ L.IwahoriTorusMonoid → (∀ v, CoBd (algebraMap A B ϖ) (wv L S) 0 (wv L S v) (Y v : MvPowerSeries (PositiveRootVariables L S) B)) ∧
        ∀ p : Pt L s S, p.1 = c → ∀ v, algebraMap O B ((ptAct γ p).2 v.1 v.2) =
          evF (Ideal.span {algebraMap A B ϖ}) (Y v : MvPowerSeries (PositiveRootVariables L S) B)
            fun w => algebraMap O B (p.2 w.1 w.2)) ∧
      (γ = L.t0 → ∃ (k₀ : PositiveRootVariables L S → B) (M' : PositiveRootVariables L S → PositiveRootVariables L S → B), ∀ v,
        (Y v : MvPowerSeries (PositiveRootVariables L S) B) = MvPowerSeries.C (k₀ v) +
          ∑ w, MvPowerSeries.C (algebraMap A B ϖ * M' v w) * MvPowerSeries.X w) := by
    intro γ c
    by_cases ht : γ = L.t0
    · obtain ⟨k₀, M', hb, he⟩ := t0_chart (S := S) hyp hϖO hdiv c
      refine ⟨fun v => ⟨_, coBd_null (PositiveRootVariablesFinite.finite_setOf_wdeg_wv_le L S) (hb v)⟩, fun _ => ⟨hb, fun p hp v => ?_⟩,
        fun _ => ⟨k₀, M', fun v => rfl⟩⟩
      rw [ht]; exact he p hp v
    · by_cases hd : γ ∈ L.IwahoriTorusMonoid
      · obtain ⟨Y0, hb, he⟩ := hasChartOnCosets_of_mem_dl (S := S) hyp hcm hϖO hdiv hd c
        exact ⟨fun v => ⟨Y0 v, coBd_null (PositiveRootVariablesFinite.finite_setOf_wdeg_wv_le L S) (hb v)⟩, fun _ => ⟨hb, he⟩,
          fun h => absurd h ht⟩
      · exact ⟨0, fun h => absurd h hd, fun h => absurd h ht⟩
  choose Y hY using hex
  refine ⟨fun γ c => (cosAct L s γ c, Y γ c), ?_, fun c' => (hY L.t0 c').2 rfl⟩
  exact
    { hyp := hyp
      cpl := inferInstance
      mem := hmem
      fin := hfin
      ne := hπ0
      one := hR1
      mul := hRm
      chart := fun γ hγ c p hp => ⟨by rw [← hp]; rfl, fun v => ((hY γ c).1 hγ).2 p hp v⟩
      wt := fun γ hγ c v l => by
        have h := ((hY γ c).1 hγ).1 v l
        rw [Nat.add_zero] at h
        exact h
      ev := fun cf hc h => PositiveRootVariablesFinite.ident_c L s S inferInstance hπ0 hϖO cf hc h }

end PhiModuleTheory.O
end
end
section

noncomputable section
namespace PhiModuleTheory.O.PartialDeRhamMatrix
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.NullFamilyForms ChangeOfWeight.RestrictedSeriesDerivative PhiModuleTheory.D

section
variable {F : Type} [Field F] {O : Subring F} (L : LocalDataAtP O) (s : ℕ) (S D : Finset L.Emb)
  {A : Type} [CommRing A] {B : Type} [CommRing B] [Algebra A B] (ϖ : A)
  [LinearOrder (PositiveRootVariables L S)] [Fintype (PositiveRootVariables L S)] {β : Type}

theorem shape_of_subsetDeRhamMatrix_ne_zero (k : ℕ) (j : FxD L s S D β k) (l : FxD L s S D β (k + 1))
    (h : partialDeRhamMatrix₂ (B := B) L s S D ϖ k j l ≠ 0) :
    l.1.1 = j.1.1 ∧ l.2.1 = j.2.1 ∧
      ∃ u ∈ l.2.2.1, l.2.2.1.erase u = j.2.2.1 ∧ l.1.2 + Finsupp.single u 1 = j.1.2 := by
  unfold partialDeRhamMatrix₂ at h
  split_ifs at h with hc
  · exact ⟨hc.1, hc.2, BasisFormCoefficients.exists_erase_of_deRham_coeff_ne_zero L S ϖ _ _ _ _ h⟩
  · exact absurd rfl h

def lowerFormIndex₂ {k : ℕ} (l : FxD L s S D β (k + 1)) (u : {u : PositiveRootVariables L S // u ∈ l.2.2.1}) : FxD L s S D β k :=
  ((l.1.1, l.1.2 + Finsupp.single u.1 1),
    (l.2.1, ⟨l.2.2.1.erase u.1, by rw [Finset.card_erase_of_mem u.2, l.2.2.2.1]; rfl,
      fun v hv => l.2.2.2.2 v (Finset.mem_of_mem_erase hv)⟩))

def upD {k : ℕ} (j : FxD L s S D β k) (u : {u : PositiveRootVariables L S // u ∉ j.2.2.1 ∧ u.1.1 ∈ D}) :
    FxD L s S D β (k + 1) :=
  ((j.1.1, j.1.2 - Finsupp.single u.1 1),
    (j.2.1, ⟨insert u.1 j.2.2.1, by rw [Finset.card_insert_of_notMem u.2.1, j.2.2.2.1],
      fun v hv => by
        rcases Finset.mem_insert.mp hv with e | e
        · rw [e]; exact u.2.2
        · exact j.2.2.2.2 v e⟩))

theorem lowerFormIndex_injOn {k : ℕ} (l : FxD L s S D β (k + 1)) :
    Set.InjOn (lowerFormIndex₂ L s S D l) (Finset.univ : Finset {u : PositiveRootVariables L S // u ∈ l.2.2.1}) :=
  fun a _ b _ e => Subtype.ext (Finsupp.single_left_injective one_ne_zero
    (add_left_cancel (congrArg (fun x : FxD L s S D β k => x.1.2) e)))

theorem upperFormIndex_injOn {k : ℕ} (j : FxD L s S D β k) :
    Set.InjOn (upD L s S D j) (Finset.univ : Finset {u : PositiveRootVariables L S // u ∉ j.2.2.1 ∧ u.1.1 ∈ D}) := by
  intro a _ b _ e
  have e' : insert a.1 j.2.2.1 = insert b.1 j.2.2.1 :=
    congrArg (fun x : FxD L s S D β (k + 1) => x.2.2.1) e
  have h := Finset.mem_insert_self a.1 j.2.2.1
  rw [e', Finset.mem_insert] at h
  rcases h with h | h
  · exact Subtype.ext h
  · exact absurd h a.2.1

theorem exists_lowerFormIndex_of_subsetDeRhamMatrix_ne_zero {k : ℕ} (j : FxD L s S D β k) (l : FxD L s S D β (k + 1))
    (h : partialDeRhamMatrix₂ (B := B) L s S D ϖ k j l ≠ 0) : ∃ u, lowerFormIndex₂ L s S D l u = j := by
  obtain ⟨h1, h2, u, hu, he, hm⟩ := shape_of_subsetDeRhamMatrix_ne_zero L s S D ϖ k j l h
  exact ⟨⟨u, hu⟩, Prod.ext (Prod.ext h1 hm) (Prod.ext h2 (Subtype.ext he))⟩

theorem exists_upperFormIndex_of_subsetDeRhamMatrix_ne_zero {k : ℕ} (j : FxD L s S D β k) (l : FxD L s S D β (k + 1))
    (h : partialDeRhamMatrix₂ (B := B) L s S D ϖ k j l ≠ 0) : ∃ u, upD L s S D j u = l := by
  obtain ⟨h1, h2, u, hu, he, hm⟩ := shape_of_subsetDeRhamMatrix_ne_zero L s S D ϖ k j l h
  have hK : u ∉ j.2.2.1 := by rw [← he]; exact Finset.notMem_erase u _
  refine ⟨⟨u, hK, l.2.2.2.2 u hu⟩, Prod.ext (Prod.ext h1.symm ?_) (Prod.ext h2.symm (Subtype.ext ?_))⟩
  · show j.1.2 - Finsupp.single u 1 = l.1.2
    rw [← hm, add_tsub_cancel_right]
  · show insert u j.2.2.1 = l.2.2.1
    rw [← he, Finset.insert_erase hu]

theorem isNull_subsetDeRhamMatrix (k : ℕ) (j : FxD L s S D β k) :
    IsNull (Ideal.span {algebraMap A B ϖ}) (partialDeRhamMatrix₂ (B := B) L s S D ϖ k j) :=
  BasisFormCoefficients.isNull_image _ Finset.univ (upD L s S D j) fun l hl => by
    obtain ⟨u, hu⟩ := exists_upperFormIndex_of_subsetDeRhamMatrix_ne_zero L s S D ϖ j l hl
    exact ⟨u, Finset.mem_univ _, hu⟩

theorem subsetDeRhamMatrix_eq_zero_of_degree_ne (k : ℕ) (j : FxD L s S D β k) (l : FxD L s S D β (k + 1))
    (h : partialFormDegree L s S D k j ≠ partialFormDegree L s S D (k + 1) l) : partialDeRhamMatrix₂ (B := B) L s S D ϖ k j l = 0 := by
  by_contra hne
  obtain ⟨-, -, u, hu, he, hm⟩ := shape_of_subsetDeRhamMatrix_ne_zero L s S D ϖ k j l hne
  apply h
  unfold partialFormDegree monomialWeightedDegree₂
  rw [← hm, BasisFormCoefficients.wdeg_add_single_one, ← he, ← Finset.add_sum_erase l.2.2.1 (wv L S) hu]
  ring

theorem subsetDeRhamMatrix_lowerFormIndex {k : ℕ} (l : FxD L s S D β (k + 1)) (u : {u : PositiveRootVariables L S // u ∈ l.2.2.1}) :
    partialDeRhamMatrix₂ (B := B) L s S D ϖ k (lowerFormIndex₂ L s S D l u) l = insertionSign₂ u.1 l.2.2.1 * ((l.1.2 u.1 : B) + 1) := by
  unfold partialDeRhamMatrix₂
  rw [if_pos ⟨rfl, rfl⟩]
  exact BasisFormCoefficients.deRham_coeff_eq L S ϖ _ _ u.1 u.2

theorem subsetDeRhamMatrix_upperFormIndex {k : ℕ} (j : FxD L s S D β k) (u : {u : PositiveRootVariables L S // u ∉ j.2.2.1 ∧ u.1.1 ∈ D}) :
    partialDeRhamMatrix₂ (B := B) L s S D ϖ k j (upD L s S D j u) =
      MvPowerSeries.coeff (j.1.2 - Finsupp.single u.1 1)
        ((dRes (bForm L S ϖ j.1.2 j.2.2.1) (insert u.1 j.2.2.1) :
          RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S)) : MvPowerSeries (PositiveRootVariables L S) B) := by
  unfold partialDeRhamMatrix₂
  rw [if_pos ⟨rfl, rfl⟩]
  rfl
end

end PhiModuleTheory.O.PartialDeRhamMatrix
end
end
section

noncomputable section
namespace PhiModuleTheory.O.PartialDeRhamMatrix
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.NullFamilyForms ChangeOfWeight.RestrictedSeriesDerivative PhiModuleTheory.D

section
variable {B : Type} [CommRing B] {I : Ideal B} {ι : Type}

omit [CommRing B] in
theorem sum_restrict {C : Type} [AddCommMonoid C] [Fintype ι] [DecidableEq ι] (P : ι → Prop)
    [DecidablePred P] (K : Finset ι) (F : ι → C) (hF : ∀ u, u ∉ K → ¬ P u → F u = 0) :
    ∑ u : {u // u ∉ K}, F u.1 = ∑ u : {u // u ∉ K ∧ P u}, F u.1 := by
  rw [← Finset.sum_subtype (Finset.univ.filter (fun u => u ∉ K)) (fun u => by simp) F,
    ← Finset.sum_subtype (Finset.univ.filter (fun u => u ∉ K ∧ P u)) (fun u => by simp) F]
  symm
  apply Finset.sum_subset
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx.1
  · intro x hx hx'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hx hx'
    exact hF x hx (hx' hx)

theorem coeff_mul_sum {X : Type} (G : RestrictedSeriesSubalgebra I ι) (s : Finset X) (c : X → B)
    (ω : X → Finset ι → RestrictedSeriesSubalgebra I ι) (M : Finset ι) (n : ι →₀ ℕ) :
    MvPowerSeries.coeff n ((G * (∑ x ∈ s, c x • ω x) M : RestrictedSeriesSubalgebra I ι) : MvPowerSeries ι B) =
      ∑ x ∈ s, c x * MvPowerSeries.coeff n ((G * ω x M : RestrictedSeriesSubalgebra I ι) : MvPowerSeries ι B) := by
  rw [Finset.sum_apply, Finset.mul_sum, AddSubmonoidClass.coe_finsetSum, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Pi.smul_apply, mul_smul_comm, Subalgebra.coe_smul, MvPowerSeries.coeff_smul]
end

section
variable {F : Type} [Field F] {O : Subring F} (L : LocalDataAtP O) (S D : Finset L.Emb)
  {A : Type} [CommRing A] {B : Type} [CommRing B] [Algebra A B] (ϖ : A)

theorem pderiv_eq_zero_of_free_of_subset_variables (G : RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S))
    (hG : OnlyIn L S (fun w => w.1.1 ∉ D) (G : MvPowerSeries (PositiveRootVariables L S) B)) (u : PositiveRootVariables L S) (hu : u.1.1 ∈ D) :
    pdR _ u G = 0 :=
  pderiv_eq_zero_of_coeff G u fun l hl => by
    by_contra hne
    exact hG l hl u hne hu

theorem jac_spl (y : PositiveRootVariables L S → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S))
    (hy : ∀ v, OnlyIn L S (fun w => w.1 = v.1) (y v : MvPowerSeries (PositiveRootVariables L S) B)) (u w : PositiveRootVariables L S)
    (hu : u.1.1 ∉ D) (hw : w.1.1 ∈ D) : jac _ y u w = 0 :=
  pderiv_eq_zero_of_coeff (y u) w fun l hl => by
    by_contra hne
    have e := hy u l hl w hne
    rw [e] at hw
    exact hu hw

variable [LinearOrder (PositiveRootVariables L S)] [Fintype (PositiveRootVariables L S)] [IsAdicComplete (Ideal.span {algebraMap A B ϖ}) B]

theorem pullback_basisForm_eq_zero_of_variable_off (y : PositiveRootVariables L S → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S))
    (hy : ∀ v, OnlyIn L S (fun w => w.1 = v.1) (y v : MvPowerSeries (PositiveRootVariables L S) B))
    (m : PositiveRootVariables L S →₀ ℕ) (K M : Finset (PositiveRootVariables L S)) (u : PositiveRootVariables L S) (hu : u ∈ K) (huD : u.1.1 ∉ D)
    (hM : ∀ w ∈ M, w.1.1 ∈ D) : pbR _ y (bForm (B := B) L S ϖ m K) M = 0 := by
  rw [formPullback_single _ _ K M fun K' h => by unfold bForm; exact if_neg h,
    finsetMinor_row_zero _ K M u hu fun w hw => jac_spl L S D ϖ y hy u w huD (hM w hw), mul_zero]
end

end PhiModuleTheory.O.PartialDeRhamMatrix
end
end
section

noncomputable section
namespace PhiModuleTheory.O.PartialDeRhamMatrix
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.NullFamilyForms ChangeOfWeight.RestrictedSeriesDerivative PhiModuleTheory.D

section
variable {F : Type} [Field F] {O : Subring F} (L : LocalDataAtP O) (s : ℕ) (S D : Finset L.Emb)
  {A : Type} [CommRing A] {B : Type} [CommRing B] [Algebra A B] (ϖ : A)
  [LinearOrder (PositiveRootVariables L S)] [Fintype (PositiveRootVariables L S)] [IsAdicComplete (Ideal.span {algebraMap A B ϖ}) B]
  {β : Type}

theorem dRes_bForm_exp {k : ℕ} (j' : FxD L s S D β k) :
    dRes (bForm (B := B) L S ϖ j'.1.2 j'.2.2.1) = ∑ u : {u : PositiveRootVariables L S // u ∉ j'.2.2.1},
      MvPowerSeries.coeff (j'.1.2 - Finsupp.single u.1 1)
        ((dRes (bForm L S ϖ j'.1.2 j'.2.2.1) (insert u.1 j'.2.2.1) :
          RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S)) : MvPowerSeries (PositiveRootVariables L S) B) •
        bForm L S ϖ (j'.1.2 - Finsupp.single u.1 1) (insert u.1 j'.2.2.1) := by
  have h := BasisFormCoefficients.dRes_bForm_expand (B := B) L s S ϖ
    ((j'.1, (j'.2.1, ⟨j'.2.2.1, j'.2.2.2.1⟩)) : FIx L s S β k)
  simp only [BasisFormCoefficients.dMat_up] at h
  exact h
theorem pairing_subsetDeRhamMatrix_formKernel (R : L.IntegralMatrix₂ → Matrix β β B)
    (g : L.IntegralMatrix₂ → Cos L s → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S))
    (ch : L.IntegralMatrix₂ → Cos L s → Cos L s × (PositiveRootVariables L S → RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S)))
    (k : ℕ) (γ : L.IntegralMatrix₂)
    (hsp : ∀ c v, OnlyIn L S (fun w => w.1 = v.1) ((ch γ c).2 v : MvPowerSeries (PositiveRootVariables L S) B))
    (hpar : ∀ c, OnlyIn L S (fun w => w.1.1 ∉ D) (g γ c : MvPowerSeries (PositiveRootVariables L S) B))
    (j' : FxD L s S D β k) (l : FxD L s S D β (k + 1)) :
    pair ϖ (partialFormKernel L s S D ϖ R g ch k γ j') (fun i => partialDeRhamMatrix₂ L s S D ϖ k i l) =
      pair ϖ (partialDeRhamMatrix₂ L s S D ϖ k j') (fun i => partialFormKernel L s S D ϖ R g ch (k + 1) γ i l) := by
  unfold pair
  rw [BasisFormCoefficients.adicSum_eq_sum_of_support_image _ Finset.univ (lowerFormIndex₂ L s S D l) (lowerFormIndex_injOn L s S D l) ?hz1,
    BasisFormCoefficients.adicSum_eq_sum_of_support_image _ Finset.univ (upD L s S D j') (upperFormIndex_injOn L s S D j') ?hz2]
  case hz1 =>
    intro i hi
    obtain ⟨u, hu⟩ := exists_lowerFormIndex_of_subsetDeRhamMatrix_ne_zero L s S D ϖ i l (right_ne_zero_of_mul hi)
    exact ⟨u, Finset.mem_univ _, hu⟩
  case hz2 =>
    intro i hi
    obtain ⟨u, hu⟩ := exists_upperFormIndex_of_subsetDeRhamMatrix_ne_zero L s S D ϖ j' i (left_ne_zero_of_mul hi)
    exact ⟨u, Finset.mem_univ _, hu⟩
  simp only [subsetDeRhamMatrix_lowerFormIndex, subsetDeRhamMatrix_upperFormIndex]
  by_cases hP : (ch γ l.1.1).1 = j'.1.1
  · have e1 : ∀ u, partialFormKernel L s S D ϖ R g ch k γ j' (lowerFormIndex₂ L s S D l u) = R γ l.2.1 j'.2.1 *
        MvPowerSeries.coeff (l.1.2 + Finsupp.single u.1 1)
          ((g γ l.1.1 * pbR (Ideal.span {algebraMap A B ϖ}) (ch γ l.1.1).2 (bForm L S ϖ j'.1.2 j'.2.2.1)
            (l.2.2.1.erase u.1) : RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S)) :
              MvPowerSeries (PositiveRootVariables L S) B) := fun u => by
      unfold partialFormKernel; exact if_pos hP
    have e2 : ∀ u, partialFormKernel L s S D ϖ R g ch (k + 1) γ (upD L s S D j' u) l = R γ l.2.1 j'.2.1 *
        MvPowerSeries.coeff l.1.2
          ((g γ l.1.1 * pbR (Ideal.span {algebraMap A B ϖ}) (ch γ l.1.1).2
            (bForm L S ϖ (j'.1.2 - Finsupp.single u.1 1) (insert u.1 j'.2.2.1))
            l.2.2.1 : RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S)) :
              MvPowerSeries (PositiveRootVariables L S) B) := fun u => by
      unfold partialFormKernel; exact if_pos hP
    simp only [e1, e2]
    have hG : ∀ u ∈ l.2.2.1, pdR _ u (g γ l.1.1) = 0 := fun u hu =>
      pderiv_eq_zero_of_free_of_subset_variables L S D ϖ _ (hpar l.1.1) u (l.2.2.2.2 u hu)
    trans R γ l.2.1 j'.2.1 * MvPowerSeries.coeff l.1.2
      ((g γ l.1.1 * pbR (Ideal.span {algebraMap A B ϖ}) (ch γ l.1.1).2
        (dRes (bForm L S ϖ j'.1.2 j'.2.2.1)) l.2.2.1 : RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S)) :
          MvPowerSeries (PositiveRootVariables L S) B)
    · rw [← dRes_pbR_comm, ← dRes_mul_left _ _ _ hG, BasisFormCoefficients.coeff_dRes, Finset.mul_sum,
        ← Finset.sum_coe_sort l.2.2.1]
      exact Finset.sum_congr rfl fun u _ => by ring
    · conv_lhs => rw [dRes_bForm_exp L s S D ϖ j']
      rw [BasisFormCoefficients.formPullback_sum, coeff_mul_sum, Finset.mul_sum]
      refine (sum_restrict (fun u : PositiveRootVariables L S => u.1.1 ∈ D) j'.2.2.1 (fun u => R γ l.2.1 j'.2.1 *
        (MvPowerSeries.coeff (j'.1.2 - Finsupp.single u 1)
          ((dRes (bForm L S ϖ j'.1.2 j'.2.2.1) (insert u j'.2.2.1) :
            RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S)) : MvPowerSeries (PositiveRootVariables L S) B) *
          MvPowerSeries.coeff l.1.2 ((g γ l.1.1 * pbR (Ideal.span {algebraMap A B ϖ}) (ch γ l.1.1).2
            (bForm L S ϖ (j'.1.2 - Finsupp.single u 1) (insert u j'.2.2.1)) l.2.2.1 :
              RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S)) : MvPowerSeries (PositiveRootVariables L S) B))) ?_).trans ?_
      swap
      · exact Finset.sum_congr rfl fun u _ => by ring
      intro u _ huD
      rw [pullback_basisForm_eq_zero_of_variable_off L S D ϖ _ (hsp l.1.1) _ _ _ u (Finset.mem_insert_self u _) huD l.2.2.2.2,
        mul_zero, ZeroMemClass.coe_zero, map_zero, mul_zero, mul_zero]
  · have e1 : ∀ u, partialFormKernel L s S D ϖ R g ch k γ j' (lowerFormIndex₂ L s S D l u) = 0 := fun u => by
      unfold partialFormKernel; exact if_neg hP
    have e2 : ∀ u, partialFormKernel L s S D ϖ R g ch (k + 1) γ (upD L s S D j' u) l = 0 := fun u => by
      unfold partialFormKernel; exact if_neg hP
    simp only [e1, e2, zero_mul, mul_zero, Finset.sum_const_zero]
end

end PhiModuleTheory.O.PartialDeRhamMatrix
end
end
section

noncomputable section
namespace PhiModuleTheory.O.PartialDeRhamMatrix
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.NullFamilyForms ChangeOfWeight.RestrictedSeriesDerivative PhiModuleTheory.D

section
variable {F : Type} [Field F] {O : Subring F} (L : LocalDataAtP O) (s : ℕ) (S D : Finset L.Emb)
  {A : Type} [CommRing A] {B : Type} [CommRing B] [Algebra A B] (ϖ : A)
  [LinearOrder (PositiveRootVariables L S)] [Fintype (PositiveRootVariables L S)] [IsAdicComplete (Ideal.span {algebraMap A B ϖ}) B]
  {β : Type}

theorem subsetDeRhamMatrix_mul_self_entry (k : ℕ) (j : FxD L s S D β k) (m : FxD L s S D β (k + 1 + 1)) :
    adicSum₂ (Ideal.span {algebraMap A B ϖ})
      (fun i => partialDeRhamMatrix₂ (B := B) L s S D ϖ k j i * partialDeRhamMatrix₂ L s S D ϖ (k + 1) i m) = 0 := by
  rw [BasisFormCoefficients.adicSum_eq_sum_of_support_image _ Finset.univ (lowerFormIndex₂ L s S D m) (lowerFormIndex_injOn L s S D m) fun i hi => by
    obtain ⟨u, hu⟩ := exists_lowerFormIndex_of_subsetDeRhamMatrix_ne_zero L s S D ϖ i m (right_ne_zero_of_mul hi)
    exact ⟨u, Finset.mem_univ _, hu⟩]
  simp only [subsetDeRhamMatrix_lowerFormIndex]
  by_cases hc : m.1.1 = j.1.1 ∧ m.2.1 = j.2.1
  · have e : ∀ w, partialDeRhamMatrix₂ (B := B) L s S D ϖ k j (lowerFormIndex₂ L s S D m w) =
        MvPowerSeries.coeff (m.1.2 + Finsupp.single w.1 1)
          ((dRes (bForm L S ϖ j.1.2 j.2.2.1) (m.2.2.1.erase w.1) :
            RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S)) : MvPowerSeries (PositiveRootVariables L S) B) := fun w => by
      unfold partialDeRhamMatrix₂; exact if_pos hc
    simp only [e]
    have h0 : MvPowerSeries.coeff m.1.2 ((dRes (dRes (bForm (B := B) L S ϖ j.1.2 j.2.2.1)) m.2.2.1 :
        RestrictedSeriesSubalgebra (Ideal.span {algebraMap A B ϖ}) (PositiveRootVariables L S)) : MvPowerSeries (PositiveRootVariables L S) B) = 0 := by
      rw [dRes_dRes, Pi.zero_apply, ZeroMemClass.coe_zero, map_zero]
    rw [BasisFormCoefficients.coeff_dRes, ← Finset.sum_coe_sort m.2.2.1] at h0
    exact (Finset.sum_congr rfl fun w _ => by ring).trans h0
  · have e : ∀ w, partialDeRhamMatrix₂ (B := B) L s S D ϖ k j (lowerFormIndex₂ L s S D m w) = 0 := fun w => by
      unfold partialDeRhamMatrix₂; exact if_neg hc
    simp only [e, zero_mul, Finset.sum_const_zero]
theorem pairing_subsetDeRhamMatrix_comp_self (k : ℕ) (j : FxD L s S D β k) (x : FxD L s S D β (k + 1 + 1) → B) :
    pair ϖ (partialDeRhamMatrix₂ (B := B) L s S D ϖ k j) (fun i => pair ϖ (partialDeRhamMatrix₂ L s S D ϖ (k + 1) i) x) = 0 := by
  classical
  unfold pair
  have hT1 : ∀ i ∉ Finset.univ.image (upD L s S D j), partialDeRhamMatrix₂ (B := B) L s S D ϖ k j i = 0 := by
    intro i hi
    by_contra hne
    obtain ⟨u, hu⟩ := exists_upperFormIndex_of_subsetDeRhamMatrix_ne_zero L s S D ϖ j i hne
    exact hi (Finset.mem_image.mpr ⟨u, Finset.mem_univ _, hu⟩)
  have hin : ∀ i ∈ Finset.univ.image (upD L s S D j),
      adicSum₂ (Ideal.span {algebraMap A B ϖ}) (fun m => partialDeRhamMatrix₂ L s S D ϖ (k + 1) i m * x m) =
        ∑ m ∈ (Finset.univ.image (upD L s S D j)).biUnion (fun i => Finset.univ.image (upD L s S D i)),
          partialDeRhamMatrix₂ L s S D ϖ (k + 1) i m * x m := by
    intro i hi
    refine nsum_eq_sum_of_support_subset _ fun m hm => ?_
    by_contra hne
    obtain ⟨v, hv⟩ := exists_upperFormIndex_of_subsetDeRhamMatrix_ne_zero L s S D ϖ i m (left_ne_zero_of_mul hne)
    exact hm (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_image.mpr ⟨v, Finset.mem_univ _, hv⟩⟩)
  rw [nsum_eq_sum_of_support_subset (Finset.univ.image (upD L s S D j)) fun i hi => by rw [hT1 i hi, zero_mul],
    Finset.sum_congr rfl fun i hi => congrArg (fun t => partialDeRhamMatrix₂ L s S D ϖ k j i * t) (hin i hi)]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun m _ => ?_
  simp only [← mul_assoc]
  rw [← Finset.sum_mul, ← nsum_eq_sum_of_support_subset (I := Ideal.span {algebraMap A B ϖ}) (Finset.univ.image (upD L s S D j)) fun i hi => by
    rw [hT1 i hi, zero_mul], subsetDeRhamMatrix_mul_self_entry L s S D ϖ k j m, zero_mul]
end

end PhiModuleTheory.O.PartialDeRhamMatrix
end
end
section

namespace PhiModuleTheory.O

theorem partialDifferentialEquivariant_holds : PartialDeRhamDifferentialEquivariant := by
  intro F _ O _ L s S D _ _ A _ ϖ 𝔪 B _ _ _ _ β _ _ R g ch h k
  exact ⟨fun j' => PartialDeRhamMatrix.isNull_subsetDeRhamMatrix L s S D ϖ k j',
    fun j' j hd => PartialDeRhamMatrix.subsetDeRhamMatrix_eq_zero_of_degree_ne L s S D ϖ k j' j hd,
    fun j x => PartialDeRhamMatrix.pairing_subsetDeRhamMatrix_comp_self L s S D ϖ k j x,
    fun δ j' l => PartialDeRhamMatrix.pairing_subsetDeRhamMatrix_formKernel L s S D ϖ R g ch k δ.1 (h.spl δ.1 δ.2) (h.par δ.1 δ.2) j' l⟩

end PhiModuleTheory.O
end
section

noncomputable section
namespace PhiModuleTheory.O
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D PhiModuleTheory.D.WeightDivisibleSeries PhiModuleTheory.O.TwistedExponentWeight PhiModuleTheory.O.PositiveRootIwahoriAnalytic

namespace IwahoriTwistedCocycle

variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O} {s : ℕ} {S : Finset L.Emb}
  {B : Type} [CommRing B] [Algebra O B]

theorem twistedWeight_congr {lam i i' : L.Emb → Fin L.m → ℤ} (h : ∀ e ∈ S, i e = i' e) (γ : L.IntegralMatrix₂) (p : Pt L s S) :
    twW L s S B lam i γ p = twW L s S B lam i' γ p := by
  have h' : ∀ e : S, i e = i' e := fun e => h e e.2
  simp only [twW, h']

theorem iwahori_twistedWeight_mul_eq_eval [IsLocalRing O] {A : Type} [CommRing A] [Algebra A B] {ϖ : A} {ϖO : O} (hh : Hyp L s)
    (hCM : T.ClaimMat) (hdiv : ∀ e, ϖO ∣ L.τ e L.ϖp) (hϖO : algebraMap O B ϖO = algebraMap A B ϖ)
    [IsAdicComplete (Ideal.span {algebraMap A B ϖ}) B] {β : Type} (lam i : L.Emb → Fin L.m → ℤ)
    (r : β → β → B) {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriSet₂) (c : Cos L s) :
    ∃ G : β → β → MvPowerSeries (PositiveRootVariables L S) B,
      (∀ b' b l, algebraMap A B ϖ ^ weightedDegree (wv L S) l ∣ MvPowerSeries.coeff l (G b' b)) ∧
      ∀ p : Pt L s S, p.1 = c → ∀ b' b, twW L s S B lam i γ p * r b' b =
        evF (Ideal.span {algebraMap A B ϖ}) (G b' b) fun v => algebraMap O B (p.2 v.1 v.2) := by
  obtain ⟨G, hG, hGe⟩ := exists_weightDivisible_series_kapPow (S := S) hh hCM hdiv hϖO (fun q => i q.1 q.2.rev) hγ c
  have hϖm : algebraMap A B ϖ ∈ Ideal.span {algebraMap A B ϖ} := Ideal.mem_span_singleton_self _
  have hw : ∀ v : PositiveRootVariables L S, 0 < wv L S v := fun v => ht_pos v.2
  have : Finite (PositiveRootVariables L S) := inferInstanceAs (Finite (S × {p : Fin L.m × Fin L.m // p.1 < p.2}))
  have hGr : IsRes (Ideal.span {algebraMap A B ϖ}) G := isRestricted_of_isWeightDivisible hϖm hw hG
  refine ⟨fun b' b => MvPowerSeries.C (r b' b) * G, fun b' b l => ?_, fun p hp b' b => ?_⟩
  · rw [MvPowerSeries.coeff_C_mul]
    exact dvd_mul_of_dvd_right (hG l) _
  · rw [restricted_eval_mul (isRes_C _) hGr, restricted_eval_C, hGe p hp, twistedWeight_of_mem_iwahori lam i hh hγ p, mul_comm]

theorem domLe_refl {m : ℕ} (a : Fin m → ℤ) : DomLe a a := ⟨rfl, fun _ => le_rfl⟩

end IwahoriTwistedCocycle

open IwahoriTwistedCocycle

theorem partEx : PartEx := by
  intro F _ O _ L s S A _ ϖ 𝔪 B _ _ _ _ β _ _ lam i R ϖO hh hCM hϖO hdiv hmem hcpl hfin hne _ hU hR1 hRm hi
  classical
  have := hcpl
  let i' : L.Emb → Fin L.m → ℤ := fun e => if e ∈ S then i e else lam e
  have hi' : ∀ e, DomLe (i' e) (lam e) := fun e => by
    by_cases he : e ∈ S
    · simp only [i', if_pos he]; exact hi e he
    · simp only [i', if_neg he]; exact domLe_refl _
  have hT : ∀ γ p, twW L s S B lam i γ p = twW L s S B lam i' γ p :=
    twistedWeight_congr fun e he => (if_pos he).symm
  let W : L.IntegralMatrix₂ → Pt L s S → Matrix β β B := fun γ p => twW L s S B lam i γ p • R γ
  have h1 : ∀ p, W 1 p = 1 := fun p => by
    simp only [W, twistedWeight_one lam i hh p, hR1, one_smul]
  have hmul : ∀ γ ∈ L.IwahoriTorusMonoid, ∀ γ' ∈ L.IwahoriTorusMonoid, ∀ p, W (γ * γ') p = W γ' p * W γ (ptAct γ' p) :=
    fun γ hγ γ' hγ' p => by
      simp only [W, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hRm γ hγ γ' hγ', hT]
      rw [twistedWeight_mul lam i' hh hU hi' hγ hγ' p, mul_comm]
  have hiw : ∀ γ ∈ L.IwahoriSet₂, ∀ c : Cos L s, ∃ G : β → β → MvPowerSeries (PositiveRootVariables L S) B,
      (∀ b' b l, MvPowerSeries.coeff l (G b' b) ∈
        Ideal.span {algebraMap A B ϖ ^ (weightedDegree (wv L S) l + (fun _ : β => (0 : ℕ)) b' -
          (fun _ : β => (0 : ℕ)) b)}) ∧
      ∀ p : Pt L s S, p.1 = c → ∀ b' b, W γ p b' b =
        evF (Ideal.span {algebraMap A B ϖ}) (G b' b) fun v => algebraMap O B (p.2 v.1 v.2) :=
    fun γ hγ c => by
      obtain ⟨G, hG, hGe⟩ := iwahori_twistedWeight_mul_eq_eval hh hCM hdiv hϖO lam i (R γ) hγ c
      refine ⟨G, fun b' b l => ?_, fun p hp b' b => hGe p hp b' b⟩
      simp only [Nat.add_zero, Nat.sub_zero]
      exact Ideal.mem_span_singleton.mpr (hG b' b l)
  have htor : ∀ g ∈ L.TpS, ∀ c : Cos L s, ∃ W₀ : Matrix β β B,
      (∀ b' b, W₀ b' b ∈ Ideal.span {algebraMap A B ϖ ^ ((fun _ : β => (0 : ℕ)) b' -
        (fun _ : β => (0 : ℕ)) b)}) ∧ ∀ p : Pt L s S, p.1 = c → W g p = W₀ :=
    fun g hg c => ⟨W g ⟨c, fun _ _ => 0⟩, fun _ _ => by simp, fun p _ => by
      show twW L s S B lam i g p • R g = twW L s S B lam i g ⟨c, fun _ _ => 0⟩ • R g
      rw [twistedWeight_eq_of_mem_torus lam i hh hg p ⟨c, fun _ _ => 0⟩]⟩
  have ht0 : ∀ c : Cos L s, ∃ W₀ : Matrix β β B,
      (∀ b' b, W₀ b' b ∈ Ideal.span {algebraMap A B ϖ ^ (fun _ : β => (0 : ℕ)) b'} ∧
        ((fun _ : β => (0 : ℕ)) b < (fun _ : β => (0 : ℕ)) b' → W₀ b' b = 0)) ∧
      ∀ p : Pt L s S, p.1 = c → W L.t0 p = W₀ := fun c => by
    have ht : L.t0 ∈ L.TpS := ⟨fun i => L.ϖp ^ (L.m - 1 - (i : ℕ)), L.m - 1, fun i j h =>
      pow_dvd_pow _ (Nat.sub_le_sub_left h _), fun i => pow_dvd_pow _ (Nat.sub_le _ _), rfl⟩
    obtain ⟨W₀, -, hW⟩ := htor L.t0 ht c
    exact ⟨W₀, fun _ _ => ⟨by simp, fun h => absurd h (lt_irrefl 0)⟩, hW⟩
  obtain ⟨K, hK, hRep, -, -⟩ := conK F O L s S A ϖ 𝔪 B ϖO β (fun _ => 0) W hh hCM hϖO hdiv
    hmem hcpl hfin hne h1 hmul hiw htor ht0
  obtain ⟨M, ε, hM⟩ := exists_distributionModule A L.IwahoriTorusMonoid ϖ 𝔪 B _ (fun jb => monomialWeightedDegree₂ L s S jb.1) K hK
  exact ⟨M, K, ε, hK, hM, hRep⟩

end PhiModuleTheory.O

end
end
