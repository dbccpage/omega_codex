import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UnramifiedQuotient
import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChange.CuspidalAlongTowers
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.CuspFormDefs
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InductiveStep
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineLiftingRings.Statement
import Gln.Reciprocity.RegularWeight.Statements.LocalGlobalCompatibility.ParametricShiftingStatements
section
open scoped NumberField Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement GaloisComparison
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace EmbeddingsAgreeSubfield
variable {p : ℕ} [Fact p.Prime]

theorem exists_aut (i j : Qb →+* ℂ) : ∃ g : G, ∀ x, i (g x) = j x := by
  let _ : Algebra Qb ℂ := i.toAlgebra
  have : IsScalarTower ℚ Qb ℂ := IsScalarTower.of_algebraMap_eq fun x => by simp
  let ψ : Qb →ₐ[ℚ] ℂ := j.toRatAlgHom
  exact ⟨ψ.restrictNormal' Qb, fun x => ψ.restrictNormal_commutes Qb x⟩

theorem indP (j : Qb →+* Ql p) : ∃ P : Ideal Zb, P.IsMaximal ∧ (p : Zb) ∈ P ∧ LocalLiftingRing.Induces j P := by
  let P₀ : Ideal Zb :=
    { carrier := {x | ‖j x‖ < 1}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_add] at *
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)
      zero_mem' := by simp
      smul_mem' := fun c x hx => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul, norm_mul] at *
        exact mul_lt_one_of_nonneg_of_lt_one_right (LocalLiftingRing.B.norm_int j c) (norm_nonneg _) hx }
  have m : ∀ x, x ∈ P₀ ↔ ‖j x‖ < 1 := fun _ => Iff.rfl
  have pr : P₀.IsPrime := ⟨by rw [Ne, Ideal.eq_top_iff_one, m]; simp, fun {a b} hab => by
    by_contra! c
    simp only [m, map_mul, norm_mul, not_lt] at hab c
    exact absurd hab (not_lt.2 (one_le_mul_of_one_le_of_one_le c.1 c.2))⟩
  have hp : (p : Zb) ∈ P₀ := by rw [m]; simpa using LocalLiftingRing.B.norm_p
  have mx : P₀.IsMaximal := by
    refine CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := ℤ) _ ?_
    refine (Ideal.IsPrime.comap _).isMaximal fun c => ?_
    have : (p : ℤ) ∈ P₀.comap (algebraMap ℤ Zb) := by simpa using hp
    rw [c] at this
    exact (Fact.out : p.Prime).ne_zero (by simpa using this)
  exact ⟨P₀, mx, hp, m⟩

theorem under_eq {L : Fld} (ι : Ql p ≃+* ℂ) (φ : Qb →+* ℂ) (P : Ideal Zb)
    (hP : LocalLiftingRing.Induces (ι.symm.toRingHom.comp φ) P) (a : Ideal (𝓞 L))
    (ha : ∀ x : 𝓞 L, x ∈ a ↔ ‖ι.symm (φ ((x : L) : Qb))‖ < 1) : P.under (𝓞 L) = a := by
  ext x
  rw [Ideal.under_def, Ideal.mem_comap, hP, ha]
  rfl

theorem agree {L k₀ : Fld} (hk : k₀ ≤ L) (H : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Dec P ≤ Gal k₀)
    (ι : Ql p ≃+* ℂ) (φ₁ φ₂ : Qb →+* ℂ) (P₁ P₂ : Ideal Zb) [P₁.IsMaximal] [P₂.IsMaximal] (hp : (p : Zb) ∈ P₁)
    (h₁ : LocalLiftingRing.Induces (ι.symm.toRingHom.comp φ₁) P₁) (h₂ : LocalLiftingRing.Induces (ι.symm.toRingHom.comp φ₂) P₂)
    (hu : P₁.under (𝓞 L) = P₂.under (𝓞 L)) : ∀ x ∈ k₀, φ₁ x = φ₂ x := by
  obtain ⟨g, hg⟩ := exists_aut φ₁ φ₂
  have e2 : P₂ = g⁻¹ • P₁ := by
    ext x
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv, h₂, h₁]
    simp only [RingHom.comp_apply, coe_smul, hg]
  obtain ⟨h, hh, e3⟩ := trans_primes L P₁ P₂ hu
  have hd : h⁻¹ * g⁻¹ ∈ Dec P₁ := by
    show (h⁻¹ * g⁻¹) • P₁ = P₁
    rw [mul_smul, ← e2, e3, inv_smul_smul]
  have hg' : g⁻¹ ∈ Gal k₀ := by
    have := (Gal k₀).mul_mem (Gal_anti hk hh) (H P₁ inferInstance hp hd)
    simpa using this
  intro x hx
  rw [← hg, mem_Gal.1 ((Gal k₀).inv_mem_iff.1 hg') x hx]

theorem agree_emb {L k₀ : Fld} [NumberField L] (hk : k₀ ≤ L)
    (H : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Dec P ≤ Gal k₀) (ι : Ql p ≃+* ℂ) (τ₁ τ₂ : L →+* ℂ)
    (a : Ideal (𝓞 L)) (h₁ : ∀ x : 𝓞 L, x ∈ a ↔ ‖ι.symm (τ₁ (x : L))‖ < 1)
    (h₂ : ∀ x : 𝓞 L, x ∈ a ↔ ‖ι.symm (τ₂ (x : L))‖ < 1) :
    ∀ x : k₀, τ₁ (IntermediateField.inclusion hk x) = τ₂ (IntermediateField.inclusion hk x) := by
  obtain ⟨φ₁, e₁⟩ := exists_ext L τ₁
  obtain ⟨φ₂, e₂⟩ := exists_ext L τ₂
  obtain ⟨P₁, m₁, p₁, i₁⟩ := indP (ι.symm.toRingHom.comp φ₁)
  obtain ⟨P₂, m₂, p₂, i₂⟩ := indP (ι.symm.toRingHom.comp φ₂)
  have u₁ := under_eq ι φ₁ P₁ i₁ a fun x => by rw [h₁, e₁]
  have u₂ := under_eq ι φ₂ P₂ i₂ a fun x => by rw [h₂, e₂]
  intro x
  have := agree hk H ι φ₁ φ₂ P₁ P₂ p₁ i₁ i₂ (u₁.trans u₂.symm) x x.2
  rw [← e₁, ← e₂]
  exact this
end EmbeddingsAgreeSubfield
end WeightedShifting
end
end
section
open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace RealOnSubfieldConjugation
variable {p : ℕ} [Fact p.Prime]

theorem real_on {L k₀ : Fld} (hk₀ : k₀ ≤ PolarisedDeformation.kp L) (hk : k₀ ≤ L) (τ : L →+* ℂ) (x : k₀) :
    (starRingEnd ℂ) (τ (AutomorphicRepresentationsGL.incl hk x)) = τ (AutomorphicRepresentationsGL.incl hk x) := by
  obtain ⟨φ, e⟩ := exists_ext L τ
  obtain ⟨c, hc⟩ := exists_conj φ
  have hx : (x : Qb) ∈ IntermediateField.fixedField (Subgroup.closure {c : G | PolarisedDeformation.GreenbergWilesCohomology.Conj c}) :=
    (hk₀.trans inf_le_right) x.2
  have fix : c x = x := (IntermediateField.mem_fixedField_iff _ _).1 hx c (Subgroup.subset_closure ⟨φ, hc⟩)
  have e1 : τ (AutomorphicRepresentationsGL.incl hk x) = φ x := (e _).symm
  rw [e1, ← hc, fix]

theorem conj_bad {L : Fld} [NumberField L] [IsCMField L] (ι : Ql p ≃+* ℂ) (τ : L →+* ℂ) (a : Pl L)
    (h₁ : ∀ x : 𝓞 L, x ∈ a.asIdeal ↔ ‖ι.symm (τ (x : L))‖ < 1)
    (h₂ : ∀ x : 𝓞 L, x ∈ a.asIdeal ↔ ‖ι.symm (((starRingEnd ℂ).comp τ) (x : L))‖ < 1) : conjPlace L a = a := by
  apply IsDedekindDomain.HeightOneSpectrum.ext
  ext y
  show IsCMField.ringOfIntegersComplexConj L y ∈ a.asIdeal ↔ y ∈ a.asIdeal
  rw [h₁, h₂ y, IsCMField.coe_ringOfIntegersComplexConj, IsCMField.complexEmbedding_complexConj]
  rfl

theorem two_le {L k₀ : Fld} [NumberField L] [IsCMField L] (hk₀ : k₀ ≤ PolarisedDeformation.kp L) (hk : k₀ ≤ L)
    (h2 : Module.finrank ℚ k₀ = 2) (H : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Dec P ≤ Gal k₀)
    (ι : Ql p ≃+* ℂ) (a : Pl L) (ha : conjPlace L a ≠ a) :
    2 * (Finset.univ.filter fun τ : L →+* ℂ => ∀ x : 𝓞 L, x ∈ a.asIdeal ↔ ‖ι.symm (τ (x : L))‖ < 1).card ≤
      Fintype.card (AutomorphicRepresentationsGL.CP L) := by
  have : FiniteDimensional ℚ k₀ := Module.finite_of_finrank_eq_succ h2
  have : NumberField k₀ := nf k₀
  set T := Finset.univ.filter fun τ : L →+* ℂ => ∀ x : 𝓞 L, x ∈ a.asIdeal ↔ ‖ι.symm (τ (x : L))‖ < 1 with hT
  rcases T.eq_empty_or_nonempty with e | ⟨τ₀, hτ₀⟩
  · rw [e]; simp
  let R := Finset.univ.filter fun τ' : L →+* ℂ => τ'.comp (AutomorphicRepresentationsGL.incl hk) = τ₀.comp (AutomorphicRepresentationsGL.incl hk)
  have cR : R.card = k₀.relfinrank L := CyclicBaseChange.E.GL2BaseChangeComposition.card_over hk _
  let cj : (L →+* ℂ) → (L →+* ℂ) := fun τ => (starRingEnd ℂ).comp τ
  have inj : Function.Injective cj := fun τ τ' e => RingHom.ext fun x => by
    have := RingHom.congr_fun e x
    exact (starRingEnd ℂ).injective this
  have m0 := (Finset.mem_filter.1 hτ₀).2
  have sub1 : T ⊆ R := fun τ hτ => Finset.mem_filter.2 ⟨Finset.mem_univ _, RingHom.ext fun x =>
    EmbeddingsAgreeSubfield.agree_emb hk H ι τ τ₀ a.asIdeal (Finset.mem_filter.1 hτ).2 m0 x⟩
  have sub2 : T.image cj ⊆ R := fun τ hτ => by
    obtain ⟨τ', h', rfl⟩ := Finset.mem_image.1 hτ
    have := (Finset.mem_filter.1 (sub1 h')).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, RingHom.ext fun x => ?_⟩
    show (starRingEnd ℂ) (τ' (AutomorphicRepresentationsGL.incl hk x)) = τ₀ (AutomorphicRepresentationsGL.incl hk x)
    rw [real_on hk₀ hk]
    exact RingHom.congr_fun this x
  have dis : Disjoint T (T.image cj) := by
    rw [Finset.disjoint_left]
    intro τ hτ hτ'
    obtain ⟨τ', h', e⟩ := Finset.mem_image.1 hτ'
    apply ha
    refine conj_bad ι τ' a (Finset.mem_filter.1 h').2 ?_
    rw [show (starRingEnd ℂ).comp τ' = τ from e]
    exact (Finset.mem_filter.1 hτ).2
  have c1 : T.card + (T.image cj).card ≤ R.card := by
    rw [← Finset.card_union_of_disjoint dis]
    exact Finset.card_le_card (Finset.union_subset sub1 sub2)
  rw [Finset.card_image_of_injective _ inj, cR] at c1
  have e1 : Module.finrank ℚ k₀ * k₀.relfinrank L = Module.finrank ℚ L := by
    rw [← IntermediateField.relfinrank_bot_left, ← IntermediateField.relfinrank_bot_left,
      IntermediateField.relfinrank_mul_relfinrank bot_le hk]
  have e2 : Module.finrank ℚ L = 2 * Fintype.card (AutomorphicRepresentationsGL.CP L) := by
    rw [NumberField.IsTotallyComplex.finrank L]
    congr 1
    unfold InfinitePlace.nrComplexPlaces
    convert rfl
  rw [h2] at e1
  omega
end RealOnSubfieldConjugation
end WeightedShifting
end
end
section
open scoped NumberField Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace GaloisMovePlaces
variable {p : ℕ} [Fact p.Prime]

theorem smul_max (g : G) (P : Ideal Zb) [P.IsMaximal] (hp : (p : Zb) ∈ P) :
    (g • P).IsMaximal ∧ (p : Zb) ∈ g • P := by
  have hgp : (p : Zb) ∈ g • P := by
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    have e : g⁻¹ • (p : Zb) = p := map_natCast (MulSemiringAction.toRingHom G Zb g⁻¹) p
    rw [e]; exact hp
  have : (g • P).IsPrime := (Ideal.IsPrime.smul_iff g).2 inferInstance
  refine ⟨?_, hgp⟩
  refine CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := ℤ) _ ?_
  refine (Ideal.IsPrime.comap _).isMaximal fun c => ?_
  have : (p : ℤ) ∈ (g • P).comap (algebraMap ℤ Zb) := by simpa using hgp
  rw [c] at this
  exact (Fact.out : p.Prime).ne_zero (by simpa using this)

theorem gal_of_over {L k₀ : Fld} (hk : k₀ ≤ L) (H : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Dec P ≤ Gal k₀)
    (P Q : Ideal Zb) [P.IsMaximal] [Q.IsPrime] (hp : (p : Zb) ∈ P) (hu : P.under (𝓞 L) = Q.under (𝓞 L))
    (h : G) (hQ : Q = h • P) : h ∈ Gal k₀ := by
  obtain ⟨h', hh', e⟩ := trans_primes L P Q hu
  have hd : h'⁻¹ * h ∈ Dec P := by
    show (h'⁻¹ * h) • P = P
    rw [mul_smul, ← hQ, e, inv_smul_smul]
  have := (Gal k₀).mul_mem (Gal_anti hk hh') (H P inferInstance hp hd)
  simpa using this

theorem exists_move {k₀ : Fld} (h2 : Module.finrank ℚ k₀ = 2) : ∃ g : G, g ∉ Gal k₀ := by
  by_contra! hc
  have hle : k₀ ≤ ⊥ := fun x hx => mem_of_fixed fun g _ => mem_Gal.1 (hc g) x hx
  have e : k₀ = ⊥ := le_bot_iff.1 hle
  subst e
  rw [IntermediateField.finrank_bot] at h2
  omega

theorem cc_of_conj {L : Fld} [NumberField L] [IsCMField L] (φ : Qb →+* ℂ) (c : G)
    (hc : ∀ x, φ (c x) = (starRingEnd ℂ) (φ x)) (x : L) :
    c (x : Qb) = ((IsCMField.complexConj L x : L) : Qb) := by
  apply φ.injective
  rw [hc]
  have := IsCMField.complexEmbedding_complexConj (K := L) (φ.comp (algebraMap L Qb)) x
  exact this.symm

end GaloisMovePlaces
end WeightedShifting
end
end
section
open scoped NumberField Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace OtherPlaceOver
variable {p : ℕ} [Fact p.Prime]

theorem oth {L k₀ : Fld} [NumberField L] [IsCMField L] (hk₀ : k₀ ≤ PolarisedDeformation.kp L) (hk : k₀ ≤ L)
    (h2 : Module.finrank ℚ k₀ = 2) (H : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Dec P ≤ Gal k₀)
    (w : Pl L) (hw : (p : 𝓞 L) ∈ w.asIdeal) :
    ∃ w₁ : Pl L, (p : 𝓞 L) ∈ w₁.asIdeal ∧ w₁ ≠ w ∧ w₁ ≠ conjPlace L w := by
  obtain ⟨P, hP, e⟩ := exists_over w
  have hpP : (p : Zb) ∈ P := (nat_mem_under L P p).1 (by rw [← e] at hw; exact hw)
  obtain ⟨g, hg⟩ := GaloisMovePlaces.exists_move h2
  obtain ⟨mx, hgp⟩ := GaloisMovePlaces.smul_max g P hpP
  refine ⟨placeUnderMaximalIdeal₃ L (g • P), (nat_mem_under L _ p).2 hgp, fun e1 => hg ?_, fun e1 => hg ?_⟩
  · exact GaloisMovePlaces.gal_of_over hk H P (g • P) hpP (congrArg HeightOneSpectrum.asIdeal (e.trans e1.symm)) g rfl
  · let φ : Qb →+* ℂ := (IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ).toRingHom
    obtain ⟨c, hc⟩ := exists_conj φ
    have hcG : c ∈ Gal k₀ := mem_Gal.2 fun x hx => (IntermediateField.mem_fixedField_iff _ _).1
      ((hk₀.trans inf_le_right) hx) c (Subgroup.subset_closure ⟨φ, hc⟩)
    obtain ⟨mc, hcp⟩ := GaloisMovePlaces.smul_max c P hpP
    have hcu : (c • P).under (𝓞 L) = (conjPlace L w).asIdeal := by
      ext y
      rw [Ideal.under_def, Ideal.mem_comap, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
      have ey : c⁻¹ • algebraMap (𝓞 L) Zb y =
          algebraMap (𝓞 L) Zb (IsCMField.ringOfIntegersComplexConj L y) := by
        apply RingOfIntegers.ext
        rw [coe_smul, coe_alg, coe_alg, IsCMField.coe_ringOfIntegersComplexConj]
        have h1 := GaloisMovePlaces.cc_of_conj φ c hc (IsCMField.complexConj L (y : L))
        rw [IsCMField.complexConj_apply_apply] at h1
        rw [← h1, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
      rw [ey]
      show _ ↔ IsCMField.ringOfIntegersComplexConj L y ∈ w.asIdeal
      rw [← e]
      exact Iff.rfl
    have hgc := GaloisMovePlaces.gal_of_over hk H (c • P) (g • P) hcp
      (hcu.trans (congrArg HeightOneSpectrum.asIdeal e1).symm) (g * c⁻¹) (by rw [mul_smul, inv_smul_smul])
    simpa using (Gal k₀).mul_mem hgc hcG

theorem two {L : Fld} [NumberField L] (ι : Ql p ≃+* ℂ) (N : ℕ) (hN : 2 ≤ N)
    (hdeg : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → N ≤ PerfectRingCohomology.deg p L P) (w : Pl L)
    (hw : (p : 𝓞 L) ∈ w.asIdeal) : ∃ τ τ' : L →+* ℂ, τ ≠ τ' ∧
      (∀ x : 𝓞 L, x ∈ w.asIdeal ↔ ‖ι.symm (τ x)‖ < 1) ∧ ∀ x : 𝓞 L, x ∈ w.asIdeal ↔ ‖ι.symm (τ' x)‖ < 1 := by
  obtain ⟨P, hP, e⟩ := exists_over w
  have hpP : (p : Zb) ∈ P := (nat_mem_under L P p).1 (by rw [← e] at hw; exact hw)
  have h1 : 1 < (PerfectRingCohomology.Emb p L P).ncard := lt_of_lt_of_le (by omega) (hdeg P hP hpP)
  obtain ⟨hnt, -⟩ := Set.one_lt_ncard_iff_nontrivial_and_finite.1 h1
  obtain ⟨σ, hσ, σ', hσ', ne⟩ := hnt
  have ov : ∀ s ∈ PerfectRingCohomology.Emb p L P, ∀ x : 𝓞 L, x ∈ w.asIdeal ↔ ‖ι.symm (ι.toRingHom.comp s (x : L))‖ < 1 := by
    rintro s ⟨j, hj, hjs⟩ x
    rw [← e]
    show algebraMap (𝓞 L) Zb x ∈ P ↔ _
    rw [hj, coe_alg, hjs]
    simp
  refine ⟨ι.toRingHom.comp σ, ι.toRingHom.comp σ', fun h => ne ?_, ov σ hσ, ov σ' hσ'⟩
  ext x
  have := RingHom.congr_fun h x
  simpa using this
end OtherPlaceOver
end WeightedShifting
end
end
section
open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace SplitPlaceSubfield

theorem bs_even_of_bs_odd₂ {L : Fld} [NumberField L] [IsCMField L] {m : ℕ} (h : UnitaryTraceFormula.IsLargeCMField L (2 * m + 1)) :
    UnitaryTraceFormula.IsLargeCMField L (2 * m) := by
  obtain ⟨⟨u, b⟩, c1, c2⟩ := h
  refine ⟨⟨u, fun w hw => le_trans ?_ (b w hw)⟩, by omega, c2⟩
  exact pow_le_pow_left₀ (by positivity) (Nat.cast_le.2 (by omega)) 2

theorem ne_of_split {L E₀ : Fld} [NumberField L] [IsCMField L] (w : Pl L) (h : UnitarySimilitudeShimura.SplitE E₀ w) :
    UnitaryLift.cP w ≠ w := by
  obtain ⟨x, hx, -, hx'⟩ := h
  intro e
  apply hx'
  show x ∈ (UnitaryLift.cP w).asIdeal
  rw [e]
  exact hx
end SplitPlaceSubfield

theorem goodOf_holds : GoodOf := by
  intro L _ _ m l _ ι E₀ S hm hF
  obtain ⟨k₀, hk₀, h2, H⟩ := hF.real
  have hk : k₀ ≤ L := hk₀.trans inf_le_left
  have bs := SplitPlaceSubfield.bs_even_of_bs_odd₂ hF.bl.2.1
  refine ⟨⟨hF.bl.1, bs, fun w hw => ⟨SplitPlaceSubfield.ne_of_split w (hF.split w hw).1, (hF.split w hw).2⟩,
    fun a ha => ?_⟩, fun hdeg => ⟨⟨E₀, hF.bl⟩, bs, hF.bl.2.2, fun w hw => ?_, fun w hw => ?_⟩⟩
  · exact RealOnSubfieldConjugation.two_le hk₀ hk h2 H ι a (hF.bl.2.2 a ha)
  · obtain ⟨w₁, h1, n1, n2⟩ := OtherPlaceOver.oth hk₀ hk h2 H w hw
    exact ⟨w₁, h1, n1, n2⟩
  · obtain ⟨τ, τ', ne, o1, o2⟩ := OtherPlaceOver.two ι (2 * m) (by omega) hdeg w hw
    exact ⟨τ, τ', ne, o1, o2⟩
end WeightedShifting
end
end
