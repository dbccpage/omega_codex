import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobalAtP.WeilRecurrence
import Gln.Reciprocity.RegularWeight.NumberFields.Places.CMAndTotallyReal
section
open scoped NumberField Classical Pointwise
open NumberField CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl)
noncomputable section
namespace RegularReciprocity.RamifiedCyclicExtension

def DegRel : Prop := ∀ (l : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (Q : Ideal Zb), Q.IsMaximal → (l : Zb) ∈ Q →
  (Gal K).relIndex (Ine Q) ≠ 0 ∧ (Gal K).relIndex (Ine Q) ≤ PerfectRingCohomology.deg l K Q

def RamCyc : Prop := ∀ (l : ℕ) [Fact l.Prime] (a : ℕ) (Q : Ideal Zb), Q.IsMaximal → (l : Zb) ∈ Q →
  l ^ a * (l - 1) ≤ (Gal (AutomorphyLiftingStatement.cyc (l ^ (a + 1)))).relIndex (Ine Q)

theorem fix_cyc {n : ℕ} {s : G} (h : s ∈ Gal (AutomorphyLiftingStatement.cyc n)) (z : Qb) (hz : z ^ n = 1) : s z = z :=
  AutomorphyLiftingStatement.mem_Gal_cyc.1 h z hz

theorem cyc_norm {n : ℕ} (g : G) {s : G} (h : s ∈ Gal (AutomorphyLiftingStatement.cyc n)) : g * s * g⁻¹ ∈ Gal (AutomorphyLiftingStatement.cyc n) :=
  AutomorphyLiftingStatement.mem_Gal_cyc.2 fun z hz => by
    have e : (g⁻¹ z) ^ n = 1 := by rw [← map_pow, hz, map_one]
    simp only [AlgEquiv.mul_apply, fix_cyc h _ e]
    simp

theorem galP_le_normalizer {K : Fld} [NumberField K] [IsCMField K] : RegularReciprocity.GalP K ≤ Subgroup.normalizer (Gal K : Set G) := by
  have hs := fun {c : G} (hc : St.IsComplexConjugationElement c) => ComplexConjugationOnCM.cc_stab (k := K) (Or.inr inferInstance) hc
  refine sup_le Subgroup.le_normalizer ((Subgroup.closure_le _).2 fun c hc => ?_)
  refine Subgroup.mem_normalizer_iff.2 fun s => ⟨fun h => (ComplexConjugationOnCM.conj_gal (hs hc) h).2, fun h => ?_⟩
  have := (ComplexConjugationOnCM.conj_gal (hs hc) h).1
  simpa [mul_assoc] using this

theorem conj_in {K : Fld} [NumberField K] [IsCMField K] {h : G} (hh : h ∈ RegularReciprocity.GalP K) {s : G} (hs : s ∈ Gal K) :
    h⁻¹ * s * h ∈ Gal K := by
  have := (Subgroup.mem_normalizer_iff.1 (inv_mem (galP_le_normalizer hh)) s).1 hs
  simpa using this

theorem inertia_smul_le_cyclotomic {K : Fld} [NumberField K] [IsCMField K] {P : Ideal Zb} {n : ℕ} {h : G} (hh : h ∈ RegularReciprocity.GalP K)
    (hi : Ine P ⊓ Gal K ≤ Gal (AutomorphyLiftingStatement.cyc n)) : Ine (h • P) ⊓ Gal K ≤ Gal (AutomorphyLiftingStatement.cyc n) := by
  rintro s ⟨s1, s2⟩
  have a := hi ⟨DworkFamily.R.Z.conj_mem_inertia_of_mem_smul s1, conj_in hh s2⟩
  have := cyc_norm h a
  simpa [mul_assoc] using this

theorem deg_big (dr : DegRel) (rc : RamCyc) {l : ℕ} [Fact l.Prime] (a : ℕ) {K : Fld} [NumberField K] {Q : Ideal Zb}
    (hQ : Q.IsMaximal) (hl : (l : Zb) ∈ Q) (hi : Ine Q ⊓ Gal K ≤ Gal (AutomorphyLiftingStatement.cyc (l ^ (a + 1)))) :
    l ^ a * (l - 1) ≤ PerfectRingCohomology.deg l K Q := by
  obtain ⟨h0, h1⟩ := dr l K Q hQ hl
  refine (rc l a Q hQ hl).trans (le_trans ?_ h1)
  have e : (Gal K).relIndex (Ine Q) = (Gal K ⊓ Ine Q).relIndex (Ine Q) := (Subgroup.inf_relIndex_right _ _).symm
  rw [e] at h0 ⊢
  exact Subgroup.relIndex_le_of_le_left (fun s hs => hi ⟨hs.2, hs.1⟩) h0

end RegularReciprocity.RamifiedCyclicExtension
end
end
section
open scoped NumberField Classical Pointwise
open NumberField
open CharactersWithLocalConditions WeilDeligneTheory UnitaryTraceFormula
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl)
noncomputable section
namespace RegularReciprocity.RamifiedCyclicExtension

def ExistsCMFieldFrobeniusStep (k : Fld) (P : Ideal Zb) (g : G) (N : Fld) : Prop :=
  ∃ (K : Fld) (_ : NumberField K) (_ : IsCMField K) (E : Fld) (_ : k ≤ K), IsFrob K P g ∧ Ine P ⊓ Gal K ≤ Gal N ∧
    ImaginaryQuadratic E ∧ E ≤ K ∧ Dec P ≤ Gal E

theorem step_cm (fu : RestrictedParameterSupport.FrobUp) (fc : AutomorphyLifting.TrivialMonodromyCompatibility.ExistsCMFieldWithFrobenius) (qf : UnitaryTraceFormula.QuadraticStepExistence) {l : ℕ} (hlp : l.Prime) (k : Fld) [NumberField k]
    [IsCMField k] {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) {g : G} {N : Fld} {d : ℕ} (gk : g ∈ Gal k)
    (gc : ∀ x : Zb, g • x - x ^ (GaloisComparison.qq k P ^ d) ∈ P) (fN : FiniteDimensional ℚ N) (gN : GalOver k N) (dpos : 0 < d) :
    ExistsCMFieldFrobeniusStep k P g N := by
  obtain ⟨K1, n1, hk1, c1, f1, i1⟩ := fc k P g N d hP gk gc fN gN dpos
  obtain ⟨R₀, hR₀⟩ := (qf K1).2
  obtain ⟨K2, n2, c2, m, δ, η, q, -, -⟩ := hR₀ (insert l R₀) ∅ K1 (fun x hx => by simp [hx]) inferInstance
    (RestrictedParameterSupport.galOver_self K1)
  obtain ⟨s, σ, C⟩ := q.cyc
  have hD : Dec P ≤ Gal (IntermediateField.adjoin ℚ {δ}) := q.spl l (by simp) hlp P hP hl
  have f2 : IsFrob K2 P g := fu K1 K2 P g C.le hP f1 (q.at' P hD (WeilDeligneTheory.frob_loc f1))
  have hsq : δ ^ 2 = -(m : Qb) := by
    have := q.sq
    simpa using this
  refine ⟨K2, n2, c2, IntermediateField.adjoin ℚ {δ}, hk1.trans C.le, f2, fun s hs => i1 ⟨hs.1, Gal_anti C.le hs.2⟩,
    ⟨m, δ, q.pr.1.pos, hsq, rfl⟩, ?_, hD⟩
  exact IntermediateField.adjoin_le_iff.2 (by
    intro x hx
    rw [Set.mem_singleton_iff.1 hx]
    exact q.mem)

theorem step_tr (fu : RestrictedParameterSupport.FrobUp) (fa : TotallyRealModularity.TotallyRealFieldWithFrobeniusPower) (qf : UnitaryTraceFormula.QuadraticStepExistence) (cs : RestrictedParameterSupport.CmSup) {l : ℕ} (hlp : l.Prime)
    (k : Fld) [NumberField k] [IsTotallyReal k] {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) {g : G}
    {N : Fld} {d : ℕ} (gk : g ∈ Gal k) (gc : ∀ x : Zb, g • x - x ^ (GaloisComparison.qq k P ^ d) ∈ P) (fN : FiniteDimensional ℚ N)
    (gN : GalOver k N) (dpos : 0 < d) : ExistsCMFieldFrobeniusStep k P g N := by
  obtain ⟨K1, hk1, fd1, tr1, f1, -, i1⟩ := fa k P g N d hP gk gc fN gN dpos
  have : NumberField K1 := { to_finiteDimensional := fd1 }
  obtain ⟨δ', hδ'⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : Qb) two_pos
  have hE' : ImaginaryQuadratic (IntermediateField.adjoin ℚ {δ'}) := ⟨1, δ', one_pos, by simpa using hδ', rfl⟩
  obtain ⟨fdC, cmC⟩ := cs K1 _ ⟨fd1, tr1⟩ hE'
  have : NumberField ↥(K1 ⊔ IntermediateField.adjoin ℚ {δ'}) := { to_finiteDimensional := fdC }
  obtain ⟨R₀, hR₀⟩ := (qf (K1 ⊔ IntermediateField.adjoin ℚ {δ'})).2
  obtain ⟨K', nK', cK', m, δ, η, q, -, -⟩ := hR₀ (insert l R₀) ∅ _ (fun x hx => by simp [hx]) inferInstance
    (RestrictedParameterSupport.galOver_self _)
  have hsq : δ ^ 2 = -(m : Qb) := by
    have := q.sq
    simpa using this
  have hE : ImaginaryQuadratic (IntermediateField.adjoin ℚ {δ}) := ⟨m, δ, q.pr.1.pos, hsq, rfl⟩
  have hD : Dec P ≤ Gal (IntermediateField.adjoin ℚ {δ}) := q.spl l (by simp) hlp P hP hl
  obtain ⟨fd2, cm2⟩ := cs K1 _ ⟨fd1, tr1⟩ hE
  have : NumberField ↥(K1 ⊔ IntermediateField.adjoin ℚ {δ}) := { to_finiteDimensional := fd2 }
  have f2 : IsFrob (K1 ⊔ IntermediateField.adjoin ℚ {δ}) P g :=
    fu K1 _ P g le_sup_left hP f1 (mem_Gal_sup.2 ⟨f1.1, hD (WeilDeligneTheory.frob_loc f1).1⟩)
  exact ⟨_, inferInstance, cm2, IntermediateField.adjoin ℚ {δ}, hk1.trans le_sup_left, f2,
    fun s hs => i1 ⟨hs.1, Gal_anti le_sup_left hs.2⟩, hE, le_sup_right, hD⟩

end RegularReciprocity.RamifiedCyclicExtension
end
end
section
open scoped NumberField Classical Pointwise
open NumberField CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
noncomputable section
namespace RegularReciprocity.RamifiedCyclicExtension

def ExJ : Prop := ∀ (l : ℕ) [Fact l.Prime] (Q : Ideal Zb), Q.IsMaximal → (l : Zb) ∈ Q → ∃ j : Qb →+* Ql l, LocalLiftingRing.Induces j Q

def embeddingTwist {l : ℕ} [Fact l.Prime] (K : Fld) (j : Qb →+* Ql l) (σ : G) : K →+* Ql l :=
  (j.comp σ.toRingEquiv.toRingHom).comp (algebraMap K Qb)

theorem embeddingTwist_mem_of_mem_inertia {l : ℕ} [Fact l.Prime] (K : Fld) {Q : Ideal Zb} {j : Qb →+* Ql l} (hj : LocalLiftingRing.Induces j Q) {σ : G}
    (hσ : σ ∈ Ine Q) : embeddingTwist K j σ ∈ PerfectRingCohomology.Emb l K Q := by
  have gP : σ • Q = Q := Ine_le_Dec Q hσ
  refine ⟨j.comp σ.toRingEquiv.toRingHom, fun x => ?_, fun a => rfl⟩
  rw [← Ideal.smul_mem_pointwise_smul_iff (a := σ), gP, hj]
  simp only [RingHom.comp_apply]
  exact Iff.rfl

theorem embeddingTwist_eq_iff {l : ℕ} [Fact l.Prime] (K : Fld) (j : Qb →+* Ql l) {σ τ : G} :
    embeddingTwist K j σ = embeddingTwist K j τ ↔ σ⁻¹ * τ ∈ Gal K := by
  constructor
  · intro e
    refine mem_Gal.2 fun x hx => ?_
    have e1 := RingHom.congr_fun e ⟨x, hx⟩
    simp only [embeddingTwist, RingHom.comp_apply] at e1
    have e2 := j.injective e1
    simp only [AlgEquiv.mul_apply]
    change σ x = τ x at e2
    rw [← e2]; simp
  · intro h
    ext a
    simp only [embeddingTwist, RingHom.comp_apply]
    congr 1
    have := mem_Gal.1 h (a : Qb) a.2
    simp only [AlgEquiv.mul_apply] at this
    change σ a = τ a
    conv_lhs => rw [← this]
    simp

theorem degRel_of (ej : ExJ) : DegRel := by
  intro l _ K _ Q hQ hl
  obtain ⟨j, hj⟩ := ej l Q hQ hl
  let H := (Gal K).subgroupOf (Ine Q)
  let F : Ine Q ⧸ H → PerfectRingCohomology.Emb l K Q := Quotient.lift
    (fun σ : Ine Q => (⟨embeddingTwist K j σ, embeddingTwist_mem_of_mem_inertia K hj σ.2⟩ : PerfectRingCohomology.Emb l K Q)) (fun a b hab => by
      apply Subtype.ext
      refine (embeddingTwist_eq_iff K j).2 ?_
      have := (QuotientGroup.leftRel_apply).1 hab
      simpa [H, Subgroup.mem_subgroupOf] using this)
  have inj : Function.Injective F := by
    intro x y e
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    apply QuotientGroup.eq.2
    have e1 : embeddingTwist K j a = embeddingTwist K j b := congrArg Subtype.val e
    simpa [H, Subgroup.mem_subgroupOf] using (embeddingTwist_eq_iff K j).1 e1
  have fin : Finite (PerfectRingCohomology.Emb l K Q) := Set.toFinite _
  have : Finite (Ine Q ⧸ H) := Finite.of_injective F inj
  have hc := Nat.card_le_card_of_injective F inj
  refine ⟨Subgroup.index_ne_zero_of_finite, ?_⟩
  show H.index ≤ _
  rw [Subgroup.index]
  exact hc.trans (Nat.card_coe_set_eq _).le

end RegularReciprocity.RamifiedCyclicExtension
end
end
section
open scoped NumberField Classical Pointwise
open NumberField CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
noncomputable section
namespace RegularReciprocity.RamifiedCyclicExtension

def RamIdx : Prop := ∀ (k : Fld) [NumberField k] (P : Ideal Zb) [P.IsMaximal],
  (P.under (𝓞 k)).ramificationIdx (𝓞 ℚ) = (Gal k).relIndex (Ine P)

theorem ram_z (K : Type) [Field K] [NumberField K] (r : Ideal (𝓞 K)) [r.IsPrime] :
    r.ramificationIdx ℤ = r.ramificationIdx (𝓞 ℚ) := by
  have e2 := Ideal.ramificationIdx_tower (R := ℤ) (q := r.under (𝓞 ℚ)) (r := r)
  haveI : Algebra.FormallyUnramified ℤ (𝓞 ℚ) :=
    Algebra.FormallyUnramified.of_surjective (Algebra.ofId ℤ (𝓞 ℚ)) (fun x => ⟨Rat.ringOfIntegersEquiv x, by
      have := map_intCast Rat.ringOfIntegersEquiv.symm (Rat.ringOfIntegersEquiv x)
      simp only [Int.cast_id, RingEquiv.symm_apply_apply] at this
      simpa [Algebra.ofId_apply] using this.symm⟩)
  have e3 : (r.under (𝓞 ℚ)).ramificationIdx ℤ = 1 := Ideal.ramificationIdx_eq_one _ _
  rw [e2, e3, one_mul]

theorem ramCyc_of (ri : RamIdx) (dr : DegRel) : RamCyc := by
  intro l _ a Q hQ hl
  have hlp : l.Prime := Fact.out
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb (l ^ (a + 1))
  haveI hc : IsCyclotomicExtension {l ^ (a + 1)} ℚ (IntermediateField.adjoin ℚ {ζ}) :=
    hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  haveI : NumberField (IntermediateField.adjoin ℚ {ζ}) := IsCyclotomicExtension.numberField {l ^ (a + 1)} ℚ _
  have hle : IntermediateField.adjoin ℚ {ζ} ≤ AutomorphyLiftingStatement.cyc (l ^ (a + 1)) :=
    IntermediateField.adjoin_simple_le_iff.2 (IntermediateField.subset_adjoin ℚ _ hζ.pow_eq_one)
  have hne : (Gal (AutomorphyLiftingStatement.cyc (l ^ (a + 1)))).relIndex (Ine Q) ≠ 0 := by
    haveI : NeZero (l ^ (a + 1)) := ⟨pow_ne_zero _ hlp.ne_zero⟩
    exact (dr l _ Q hQ hl).1
  refine le_trans ?_ (Subgroup.relIndex_le_of_le_left (fun h hh => Gal_anti hle hh) hne)
  haveI := hQ
  rw [← ri (IntermediateField.adjoin ℚ {ζ}) Q]
  haveI : (Q.under (𝓞 (IntermediateField.adjoin ℚ {ζ}))).IsPrime := Ideal.IsPrime.under _ _
  haveI lo : (Q.under (𝓞 (IntermediateField.adjoin ℚ {ζ}))).LiesOver (Ideal.span {(l : ℤ)}) := by
    rw [Ideal.liesOver_iff]
    refine Ideal.IsMaximal.eq_of_le (Int.ideal_span_isMaximal_of_prime l) Ideal.IsPrime.ne_top' ?_
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, algebraMap_int_eq, map_natCast]
    show algebraMap _ Zb (l : 𝓞 (IntermediateField.adjoin ℚ {ζ})) ∈ Q
    rw [map_natCast]
    exact hl
  have e1 := IsCyclotomicExtension.Rat.ramificationIdx_eq_of_prime_pow (p := l) (k := a)
    (K := IntermediateField.adjoin ℚ {ζ}) (Q.under (𝓞 (IntermediateField.adjoin ℚ {ζ})))
  rw [← ram_z, e1]

end RegularReciprocity.RamifiedCyclicExtension
end
end
