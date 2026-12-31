import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.GeneralLinearStatements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.Families.UnitTorsion.ProductPointApproximation
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SiegelParabolic.IwahoriCompletion
import Gln.Reciprocity.RegularWeight.AutomorphicForms.QuasiSplitUnitary.LatticeQuotient
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SiegelParabolic.BlockCalculus
section

open MvPolynomial
set_option linter.unusedVariables false

noncomputable section
namespace Classicality
namespace OccurrenceCorrespondence
section
variable {A Γ : Type} [CommRing A] [Group Γ] {U : Ultrafilter ℕ} {R R' : ℕ → Type} [∀ n, CommRing (R n)] [∀ n, CommRing (R' n)]
  {𝒳 : PrimeToPFunctor A Γ U R} {𝒴 : PrimeToPFunctor A Γ U R'} (τ : ∀ n X, ((𝒳.F n).obj X).V →+ ((𝒴.F n).obj X).V)
  (τ' : ∀ n X, ((𝒴.F n).obj X).V →+ ((𝒳.F n).obj X).V)

theorem cor_zero (n : ℕ) : Cor τ τ' n 0 0 :=
  ⟨fun X v => by rw [zero_smul, zero_smul, map_zero], fun X v => by rw [zero_smul, zero_smul, map_zero]⟩
theorem cor_one (n : ℕ) : Cor τ τ' n 1 1 :=
  ⟨fun X v => by rw [one_smul, one_smul], fun X v => by rw [one_smul, one_smul]⟩
theorem cor_add {n : ℕ} {r s : R n} {r' s' : R' n} (h : Cor τ τ' n r r') (h' : Cor τ τ' n s s') :
    Cor τ τ' n (r + s) (r' + s') :=
  ⟨fun X v => by rw [add_smul, map_add, h.1, h'.1, add_smul], fun X v => by rw [add_smul, map_add, h.2, h'.2, add_smul]⟩
theorem cor_mul {n : ℕ} {r s : R n} {r' s' : R' n} (h : Cor τ τ' n r r') (h' : Cor τ τ' n s s') :
    Cor τ τ' n (r * s) (r' * s') :=
  ⟨fun X v => by rw [mul_smul, h.1, h'.1, mul_smul], fun X v => by rw [mul_smul, h.2, h'.2, mul_smul]⟩
theorem cor_neg {n : ℕ} {r : R n} {r' : R' n} (h : Cor τ τ' n r r') : Cor τ τ' n (-r) (-r') :=
  ⟨fun X v => by rw [neg_smul, map_neg, h.1, neg_smul], fun X v => by rw [neg_smul, map_neg, h.2, neg_smul]⟩
theorem cor_sum {n : ℕ} {ι : Type} (s : Finset ι) (f : ι → R n) (g : ι → R' n) (h : ∀ i ∈ s, Cor τ τ' n (f i) (g i)) :
    Cor τ τ' n (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact cor_zero τ τ' n
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact cor_add τ τ' (h i (Finset.mem_insert_self i s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

open scoped Classical in
def relatedCoeffSubring (σ : Type) : Subring ((∀ n, MvPolynomial σ (R n)) × ∀ n, MvPolynomial σ (R' n)) where
  carrier := {p | CoeffwiseRelated σ (Cor τ τ') p.1 p.2}
  mul_mem' := fun {p q} hp hq n d => by
    show Cor τ τ' n (coeff d (p.1 n * q.1 n)) (coeff d (p.2 n * q.2 n))
    rw [CompatibilityTheory.MvPolynomial.coeff_mul, CompatibilityTheory.MvPolynomial.coeff_mul]
    exact cor_sum τ τ' _ _ _ fun x _ => cor_mul τ τ' (hp n x.1) (hq n x.2)
  one_mem' := fun n d => by
    show Cor τ τ' n (coeff d (1 : MvPolynomial σ (R n))) (coeff d (1 : MvPolynomial σ (R' n)))
    rw [CompatibilityTheory.MvPolynomial.coeff_one, CompatibilityTheory.MvPolynomial.coeff_one]
    split_ifs
    · exact cor_one τ τ' n
    · exact cor_zero τ τ' n
  add_mem' := fun {p q} hp hq n d => by
    show Cor τ τ' n (coeff d (p.1 n + q.1 n)) (coeff d (p.2 n + q.2 n))
    rw [CompatibilityTheory.MvPolynomial.coeff_add, CompatibilityTheory.MvPolynomial.coeff_add]
    exact cor_add τ τ' (hp n d) (hq n d)
  zero_mem' := fun n d => by
    show Cor τ τ' n (coeff d (0 : MvPolynomial σ (R n))) (coeff d (0 : MvPolynomial σ (R' n)))
    rw [CompatibilityTheory.MvPolynomial.coeff_zero, CompatibilityTheory.MvPolynomial.coeff_zero]
    exact cor_zero τ τ' n
  neg_mem' := fun {p} hp n d => by
    show Cor τ τ' n (coeff d (-p.1 n)) (coeff d (-p.2 n))
    rw [CompatibilityTheory.MvPolynomial.coeff_neg, CompatibilityTheory.MvPolynomial.coeff_neg]
    exact cor_neg τ τ' (hp n d)

theorem rel_surj (h4 : ∀ n r', ∃ r, Cor τ τ' n r r') (σ : Type) (b' : ∀ n, MvPolynomial σ (R' n)) :
    ∃ b, CoeffwiseRelated σ (Cor τ τ') b b' := by
  classical
  choose r hr using h4
  let f : ∀ n, R' n → R n := fun n x => if x = 0 then 0 else r n x
  have hf : ∀ n, f n 0 = 0 := fun n => by simp [f]
  have hc : ∀ n d, coeff d (∑ e ∈ (b' n).support, monomial e (f n (coeff e (b' n)))) = f n (coeff d (b' n)) := fun n d => by
    rw [CompatibilityTheory.MvPolynomial.coeff_sum]
    simp only [CompatibilityTheory.MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.1 h, hf]
  refine ⟨fun n => ∑ e ∈ (b' n).support, monomial e (f n (coeff e (b' n))), fun n d => ?_⟩
  show Cor τ τ' n (coeff d (∑ e ∈ (b' n).support, monomial e (f n (coeff e (b' n))))) (coeff d (b' n))
  rw [hc]
  by_cases h : coeff d (b' n) = 0
  · rw [h, hf]; exact cor_zero τ τ' n
  · simp only [f, h, if_false]; exact hr n _
end
end OccurrenceCorrespondence

open OccurrenceCorrespondence in
theorem occurrenceForPoints_holds : T.OccurrenceForPoints := by
  intro hO hS A Γ 𝒢 σ Y _ _ _ _ U R _ 𝒳 P 𝒜 ℬ R' _ 𝒴 τ τ' c₀ M a u K _ _ ζ hc hD hOcc
  classical
  obtain ⟨h1, h2, h3, h4, h5⟩ := hD
  have hnot : cR σ (fun n => (c₀ : R n)) ∉ RingHom.ker ζ := by
    rw [RingHom.mem_ker]
    have e : cR σ (fun n => (c₀ : R n)) = (c₀ : ∀ n, MvPolynomial σ (R n)) := funext fun n => by simp [cR]
    rw [e, map_natCast]
    exact_mod_cast hc.ne'
  obtain ⟨z', hz', hOcc', hrel⟩ := hO hS A Γ 𝒢 σ Y U R 𝒳 P 𝒜 ℬ R' 𝒴 τ τ' (fun n => (c₀ : R n)) M a u (RingHom.ker ζ)
    (RingHom.ker_isPrime ζ) h1 h2 h3 hnot h4 h5 hOcc
  have hsurj := rel_surj τ τ' h4 σ
  let f : relatedCoeffSubring τ τ' σ →+* (∀ n, MvPolynomial σ (R' n)) := (RingHom.snd _ _).comp (relatedCoeffSubring τ τ' σ).subtype
  let g : relatedCoeffSubring τ τ' σ →+* K := ζ.comp ((RingHom.fst _ _).comp (relatedCoeffSubring τ τ' σ).subtype)
  let finv : (∀ n, MvPolynomial σ (R' n)) → relatedCoeffSubring τ τ' σ := fun b' => ⟨((hsurj b').choose, b'), (hsurj b').choose_spec⟩
  have hfi : Function.RightInverse finv f := fun b' => rfl
  have hker : RingHom.ker f ≤ RingHom.ker g := by
    intro x hx
    rw [RingHom.mem_ker] at hx
    have h0 : x.1.2 = 0 := hx
    exact (hrel x.1.1 x.1.2 x.2).2 (by rw [h0]; exact z'.zero_mem)
  let ζ' := (RingHom.liftOfRightInverse f finv hfi) ⟨g, hker⟩
  have hval : ∀ b b', CoeffwiseRelated σ (Cor τ τ') b b' → ζ' b' = ζ b := fun b b' h =>
    RingHom.liftOfRightInverse_comp_apply f finv hfi ⟨g, hker⟩ ⟨(b, b'), h⟩
  have hk : RingHom.ker ζ' = z' := by
    ext b'
    obtain ⟨b, hb⟩ := hsurj b'
    rw [RingHom.mem_ker, hval b b' hb, ← RingHom.mem_ker]
    exact hrel b b' hb
  exact ⟨ζ', hk ▸ hOcc', hval, hsurj⟩
end Classicality
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
set_option linter.unusedVariables false

noncomputable section
namespace Classicality
namespace OccurrencePointExtension
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem ext_pt (fd : FiniteDimensional ℚ_[l] E) {B : Type} [CommRing B] (α : OE E →+* B) (z : Ideal B) [hz : z.IsPrime]
    (hfin : ((Ideal.Quotient.mk z).comp α).Finite) (S : Type) [CommRing S] (f : S →+* B) (ζ₀ : S →+* Ql l)
    (α₀ : OE E →+* S) (hf : f.comp α₀ = α) (h0 : ∀ o, ζ₀ (α₀ o) = o) (hk : RingHom.ker ζ₀ = z.comap f) :
    ∃ ζ' : B →+* Ql l, RingHom.ker ζ' = z ∧ IsIntegralPoint₂ α ζ' ∧ ζ'.comp f = ζ₀ := by
  let q := Ideal.Quotient.mk z
  let J₀ := RingHom.ker ζ₀
  haveI : J₀.IsPrime := RingHom.ker_isPrime ζ₀
  let g : S ⧸ J₀ →+* Ql l := RingHom.kerLift ζ₀
  have hg : Function.Injective g := RingHom.kerLift_injective ζ₀
  let qm : S ⧸ J₀ →+* B ⧸ z := Ideal.quotientMap z f (le_of_eq hk)
  have hqm : Function.Injective qm := Ideal.quotientMap_injective' (le_of_eq hk.symm)
  have hint0 : (q.comp α).IsIntegral := RingHom.IsIntegral.of_finite hfin
  have e0 : q.comp α = qm.comp ((Ideal.Quotient.mk J₀).comp α₀) := by
    ext o
    show q (α o) = q (f (α₀ o))
    rw [← hf]
    rfl
  have hint : qm.IsIntegral := RingHom.IsIntegral.tower_top _ _ (e0 ▸ hint0)
  letI : Algebra (S ⧸ J₀) (B ⧸ z) := qm.toAlgebra
  letI : Algebra (S ⧸ J₀) (Ql l) := g.toAlgebra
  haveI : Algebra.IsIntegral (S ⧸ J₀) (B ⧸ z) := ⟨hint⟩
  haveI : Module.IsTorsionFree (S ⧸ J₀) (B ⧸ z) := Module.isTorsionFree_iff_algebraMap_injective.mpr hqm
  haveI : Module.IsTorsionFree (S ⧸ J₀) (Ql l) := Module.isTorsionFree_iff_algebraMap_injective.mpr hg
  let L := IsAlgClosed.lift (R := S ⧸ J₀) (S := B ⧸ z) (M := Ql l)
  have hLf : ∀ s, L (q (f s)) = ζ₀ s := fun s => by
    have e : q (f s) = algebraMap (S ⧸ J₀) (B ⧸ z) (Ideal.Quotient.mk J₀ s) := rfl
    rw [e, L.commutes]
    rfl
  have hLα : ∀ o, L (q (α o)) = o := fun o => by
    rw [← hf]
    exact (hLf (α₀ o)).trans (h0 o)
  have hb : RingHom.ker L.toRingHom = ⊥ := by
    refine Ideal.eq_bot_of_comap_eq_bot (R := S ⧸ J₀) ?_
    ext a
    simp only [Ideal.mem_comap, RingHom.mem_ker, Ideal.mem_bot]
    constructor
    · intro h
      apply hg
      rw [map_zero]
      have := L.commutes a
      exact this.symm.trans h
    · rintro rfl
      simp
  have hL : Function.Injective L := (RingHom.injective_iff_ker_eq_bot L.toRingHom).2 hb
  refine ⟨L.toRingHom.comp q, ?_, ⟨hLα, ?_⟩, RingHom.ext hLf⟩
  · ext t
    rw [RingHom.mem_ker, RingHom.comp_apply]
    constructor
    · intro h
      have : q t = 0 := hL (h.trans (map_zero L).symm)
      exact Ideal.Quotient.eq_zero_iff_mem.1 this
    · intro h
      show L (q t) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.2 h, map_zero]
  · letI : Algebra (OE E) (B ⧸ z) := (q.comp α).toAlgebra
    haveI : Module.Finite (OE E) (B ⧸ z) := hfin
    obtain ⟨n, v, hv⟩ := Module.Finite.exists_fin (R := OE E) (M := B ⧸ z)
    haveI := fd
    let A' : Cf l := IntermediateField.adjoin ℚ_[l] (Set.range fun i => L (v i))
    haveI : FiniteDimensional ℚ_[l] A' :=
      IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
    refine ⟨E ⊔ A', inferInstance, fun t => ?_⟩
    rw [LocalLiftingRing.mem_coefficientRing_iff]
    have htop : q t ∈ Submodule.span (OE E) (Set.range v) := hv ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (OE E)).1 htop
    have hsm : ∀ i, L (c i • v i) = (c i : Ql l) * L (v i) := fun i => by
      rw [Algebra.smul_def, map_mul]
      congr 1
      exact hLα (c i)
    constructor
    · show L (q t) ∈ E ⊔ A'
      rw [← hc, map_sum]
      refine sum_mem fun i _ => ?_
      rw [hsm]
      exact mul_mem (le_sup_left (a := E) (b := A') (c i).2.1)
        (le_sup_right (a := E) (b := A') (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩))
    · obtain ⟨P, hP, hPe⟩ := hint0 (q t)
      refine LyingOverPointExistence.norm_root_le (OE E).subtype (fun b => (LocalLiftingRing.mem_coefficientRing_iff.1 b.2).2) P hP _ ?_
      have h1 := Polynomial.hom_eval₂ P (q.comp α) L.toRingHom (q t)
      rw [hPe, map_zero] at h1
      have h2 : L.toRingHom.comp (q.comp α) = (OE E).subtype := RingHom.ext hLα
      rw [h2] at h1
      exact h1.symm
end OccurrencePointExtension

open OccurrencePointExtension in
theorem ptOf_holds : T.PtOf := by
  intro hF R _ U l _ E α T j z hfd hz hα hU hZ
  haveI := LocalLiftingRing.noethO hfd
  haveI := hz
  obtain ⟨I, c, hIf, hIk, -⟩ := hF (OE E) (∀ n, R n) (T.L U j) α l hU
  obtain ⟨x, hx⟩ : ∃ x : T.L U j, ∀ b, b • x = 0 → b ∈ z := by
    by_contra h
    apply hZ
    intro x
    by_contra h'
    exact h ⟨x, fun b hb => by_contra fun hbz => h' ⟨b, hbz, hb⟩⟩
  have hl : ((l : ℕ) : ∀ n, R n) ∉ z := by
    intro h
    have h1 : (l : OE E) ∈ z.comap α := by rw [Ideal.mem_comap, map_natCast]; exact h
    rw [hα, Ideal.mem_bot] at h1
    have h2 := congrArg (fun o : OE E => (o : Ql l)) h1
    simp only [SubringClass.coe_natCast, ZeroMemClass.coe_zero, Nat.cast_eq_zero] at h2
    exact (Fact.out : l.Prime).ne_zero h2
  have hIz : I ≤ z := fun t ht => by
    rcases hz.mem_or_mem (hx _ (hIk t ht x)) with h2 | h2
    · exact absurd (hz.mem_of_pow_mem c h2) hl
    · exact h2
  have hfin : ((Ideal.Quotient.mk z).comp α).Finite := by
    have e : (Ideal.Quotient.mk z).comp α = (Ideal.Quotient.factor hIz).comp ((Ideal.Quotient.mk I).comp α) := by
      ext o
      rfl
    rw [e]
    exact RingHom.Finite.comp (RingHom.Finite.of_surjective _ (Ideal.Quotient.factor_surjective hIz)) hIf
  obtain ⟨ζ, h1, h2, -⟩ := ext_pt hfd α z hfin (OE E) α (OE E).subtype (RingHom.id _) (by ext; rfl) (fun o => rfl)
    (by rw [hα]; exact (RingHom.injective_iff_ker_eq_bot _).1 Subtype.val_injective)
  exact ⟨ζ, h1, h2, fun S _ f ζ₀ α₀ hf h0 hk => ext_pt hfd α z hfin S f ζ₀ α₀ hf h0 hk⟩
end Classicality
end
end
section

open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL IsLev)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent unitaryProductLevel₂ siegel)
open NormFunctor (LvJ levelAwayFromPrime IsHyperspecialOutsideLevel)
open scoped Classical

noncomputable section
namespace UnitaryCusps
namespace LevelExistenceStatement
open IwahoriCompletionComparison

theorem levExN_holds : Classicality.T.LevExN := by
  intro _ L _ _ l _ O E _ _ _ _ Lc pv κ 𝒢 S J hL hU hS hG hJ hw₀
  obtain ⟨w₀, h₀, hw₀', p₀, hp, hpw, hbox⟩ := hw₀
  obtain ⟨N, hN1, hN2⟩ := exists_N J hG.lev w₀ p₀ hp
  have hsub : UnitaryTraceFormula.ovP L l ⊆ S := fun w hw => hG.ell w hw
  have hfin : (UnitaryTraceFormula.ovP L l).Finite := S.finite_toSet.subset hsub
  refine ⟨gl_part 𝒢 hL J hJ, unitaryLevelFamily 𝒢 S J N, ⟨hG, ⟨hfin.toFinset, Set.Finite.coe_toFinset hfin, ?_⟩, prA_mem_prodGL_of_mem_unitaryLevelFamily hL S J N hG hJ hN1,
    unitaryLevelFamily_sec hL S J N hG hJ⟩, mem_prodUU_unitaryLevelFamily_iff hL S J N, fun v => ⟨⟨unitaryLevelFamily_pv hL S J N v, unitaryLevelFamily_cP_pv hL S J N v⟩, ?_⟩⟩
  · refine ⟨unitaryLevelFamily_lev hL S J N hG, fun w hw => ?_, hS, by simpa using hsub, fun w => ?_, by simp,
      neat_of_deep_component S J N hG _ w₀ (unitaryLevelFamily_off hL S J N w₀ hw₀' h₀) p₀ hp hpw hbox hN2⟩
    · exact unitaryLevelFamily_out hL S J N w (fun h => hw (hsub h)) hw
    · simp only [Set.Finite.mem_toFinset]
      constructor
      · intro h
        obtain ⟨v, e | e⟩ := (hL.mem _).1 h
        · exact (hL.mem _).2 ⟨v, Or.inr (by rw [← e, UnitaryLift.conjPlace_conjPlace₆])⟩
        · exact (hL.mem _).2 ⟨v, Or.inl (by rw [← UnitaryLift.conjPlace_conjPlace₆ w, e, UnitaryLift.conjPlace_conjPlace₆])⟩
      · intro h
        obtain ⟨v, e | e⟩ := (hL.mem _).1 h
        · exact (hL.mem _).2 ⟨v, Or.inr (by rw [e])⟩
        · exact (hL.mem _).2 ⟨v, Or.inl (by rw [e, UnitaryLift.conjPlace_conjPlace₆])⟩
  · have hne : w₀ ≠ pv v := fun e => hw₀' ((hL.mem _).2 ⟨v, Or.inl e⟩)
    exact neat_of_deep_component S J N hG _ w₀ (by rw [Function.update_of_ne hne]; exact unitaryLevelFamily_off hL S J N w₀ hw₀' h₀) p₀ hp hpw hbox hN2
end LevelExistenceStatement

theorem levExN : Classicality.T.LevExN := LevelExistenceStatement.levExN_holds
end UnitaryCusps
end
end
section

open ChangeOfWeight Filter CategoryTheory NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open ArithmeticGroupCohomology (GLa GLq)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq siegel unitaryLocalComponent IsLocalUnitaryEmbedding)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace T
namespace AntitoneExponents

theorem split_of_loc [Rank] {L : Fld} [NumberField L] [IsCMField L] (hr : 0 < Rank.r) {w : AdelicSymplecticBasics.Pl L}
    {j : GL (Fin (2 * Rank.r)) (AdelicSymplecticBasics.Fv L w) →* UUa L} (hj : IsLocalUnitaryEmbedding w j) : cP w ≠ w := by
  intro h
  obtain ⟨a⟩ : Nonempty (Fin (2 * Rank.r)) := ⟨⟨0, by omega⟩⟩
  let u : (AdelicSymplecticBasics.Fv L w)ˣ := Units.mk0 2 two_ne_zero
  let g := Matrix.GeneralLinearGroup.scalar (Fin (2 * Rank.r)) u
  have e1 := AutomorphicCohomology.UnitaryLatticeDatum.ent_c (j g) w a a
  rw [hj.self] at e1
  have e2 : (unitaryLocalComponent (cP w) (j g)).val a a = 2 := by
    rw [h, hj.self]; simp [g, u]
  rw [e2, show g⁻¹ = Matrix.GeneralLinearGroup.scalar (Fin (2 * Rank.r)) u⁻¹ from (map_inv _ u).symm] at e1
  simp [u, Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply] at e1
  rw [map_ofNat] at e1
  norm_num at e1

theorem exU_anti {V : Type} {m : ℕ} (v₀ : V) (a : IxU m) (v : V) : Antitone (exU v₀ a v) := by
  intro i j hij
  have h : i.val ≤ j.val := hij
  cases a with
  | inl _ => simp only [exU]; omega
  | inr k =>
    simp only [exU]
    split_ifs with h1 h2 <;> first | omega | exact absurd ⟨h1.1, by omega⟩ h2

theorem exU_st {V : Type} {m : ℕ} (v₀ : V) (v : V) : StrictAnti (exU (m := m) v₀ (.inl ()) v) := by
  intro i j hij
  have h : i.val < j.val := hij
  simp only [exU]; omega

theorem leviExponent_antitone {V : Type} {m : ℕ} (b : IxG V m) (v : V × Bool) : Antitone (exG b v) := by
  intro i j hij
  have h : i.val ≤ j.val := hij
  rcases b with _ | x | x
  · simp only [exG]; split_ifs <;> omega
  · simp only [exG]
    split_ifs with h1 h2 <;> first | omega | exact absurd ⟨h1.1, by omega⟩ h2
  · simp only [exG]; split_ifs <;> omega

end AntitoneExponents

theorem upBOf_holds : UpperBoundOfSiegelInputs := by
  intro hG hN hNu hU hZ hGl hIw _ l _ E L _ _ q U _ _ F Z hF hZk
  have hr : 0 < Rank.r := by have := hF.two; omega
  have hϖ : F.ϖ ∈ F.I := Ideal.subset_span rfl
  have hl : ((l : OE E)) ∈ F.I := by
    have h1 := hF.coefficientConditions.pm
    rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer _).1 hF.coefficientConditions.irr] at h1
    exact h1
  have hmid : AutomorphicCohomology.middleDegree L - 1 = Fintype.card (AutomorphicRepresentationsGL.CP L) * Rank.r ^ 2 - 1 := by rw [AutomorphicCohomology.middleDegree, mul_comm]
  obtain ⟨hg0, hg1, hg2, -⟩ := hG L Rank.r l (q + q) 1 U F.Λ₂ F.𝒬₂ F.J F.S F.ix₂ (OE E) (OE E) (F.Lc.dbl.G Rank.r)
    (IxG F.Lc.V Rank.r) F.I (fun _ => F.ϖ) Z.c₂ Z.Pk₂ F.PG F.Gl.jG hr hF.generalLinearData hF.lev.good hF.generalLinearAtP₂ (fun _ => hϖ) hl
  obtain ⟨ν₀, ν, hνd, hsur, hfin⟩ := hNu L Rank.r hr
  have hn := hN L Rank.r l (q + q) 1 U F.Λ₂ F.𝒬₂ F.J F.S F.ix₂ (OE E) (OE E) (F.Lc.dbl.G Rank.r)
    (IxG F.Lc.V Rank.r) F.I (fun _ => F.ϖ) Z.c₂ Z.Pk₂ F.PG F.Gl.jG hr hF.generalLinearData hF.lev.good hF.generalLinearAtP₂ (fun _ => hϖ) hl _ ν₀ ν hνd hfin
  obtain ⟨S₀, hS₀, hShp⟩ := hF.lev.shp
  obtain ⟨hu0, hu1, -⟩ := hU L l q 1 U F.Λ F.S S₀ F.Jt F.𝒬t F.twistedPlaceIndex (OE E) (OE E) (F.Lc.G (2 * Rank.r)) (IxU Rank.r) F.I
    (fun _ => F.ϖ) Z.ct Z.Pkt F.Pt F.Gl.jU hr hF.unr hF.unitaryGlobal hS₀ hShp hF.conditionAtPlace (fun _ => hϖ) hl
  have hcond : ∀ n i, ∀ a ≤ Rank.r, 0 < a → (∃ j, F.ix₂ n j = ((F.twistedPlaceIndex n i).1, a, true)) ∧
      ∃ j, F.ix₂ n j = (cP (F.twistedPlaceIndex n i).1, a, false) := by
    intro n i a ha ha0
    obtain ⟨hS, hne, -, j, hj, -⟩ := hF.unitaryGlobal.ops n i
    have hsp := AntitoneExponents.split_of_loc hr hj
    have hcc : ∀ x : AdelicSymplecticBasics.Pl L, cP (cP x) = x := fun x => UnitaryLift.conjPlace_conjPlace₆ x
    have hinj : ∀ x y : AdelicSymplecticBasics.Pl L, cP x = cP y → x = y := fun x y h => by rw [← hcc x, h, hcc]
    have hΛ : ∀ x : AdelicSymplecticBasics.Pl L, (∀ b, x ≠ F.Λ.w n b ∧ x ≠ cP (F.Λ.w n b)) → ∀ b, x ≠ F.Λ₂.w n b := by
      intro x hx b
      induction b using Fin.addCases with
      | left b0 => obtain ⟨e, -⟩ := hF.dbl.fst n b0; rw [← e]; exact (hx b0).1
      | right b0 => obtain ⟨e, -⟩ := hF.dbl.snd n b0; rw [← e]; exact (hx b0).2
    constructor
    · exact hF.all₂ n _ a true hS hsp (hΛ _ hne) ha
    · refine hF.all₂ n _ a false ?_ ?_ ?_ ha
      · intro h; exact hS (by have := (hShp.split _ h).2; rwa [hcc] at this)
      · rw [hcc]; exact fun h => hsp h.symm
      · exact hΛ _ fun b => ⟨fun h => (hne b).2 (by rw [← h, hcc]), fun h => (hne b).1 (hinj _ _ h)⟩
  have hz := hZ L l q U F.Λ F.Λ₂ F.S F.J F.Jt F.𝒬t F.𝒬₂ F.twistedPlaceIndex F.ix₂ (OE E) E F.Lc F.pv F.κ F.Gl hr hF.unr hF.loc hF.dbl
    hF.unitaryGlobal hF.generalLinearData hF.lev hcond (OE E) (OE E) (IxU Rank.r) F.I 1 1 (fun _ => F.ϖ) (fun _ => F.ϖ) Z.ct Z.c₂ Z.Pkt Z.Pk₂ Z.ρ Z.ρW
    F.Pt hF.pk hZk.eqv.1 (fun _ => hϖ) (fun _ => hϖ) hl hZk.rho hZk.rhoW hZk.rhoP hF.conditionAtPlace
  obtain ⟨-, -, hsec, -, hblk, hlev, hinj, hlat, -⟩ := (hGl L l (OE E) E F.Lc F.pv F.κ hF.loc).2 F.Gl
  exact {
    g0 := by rw [hmid]; exact hg0
    gc := ⟨_, hg1, hg2⟩
    un := ⟨ν, hsur, by rw [hmid]; exact hn⟩
    uu := ⟨_, hu0, hu1⟩
    zig := hz
    cellCondition := fun o ho => {
      mpos := hr
      sec := hsec
      iot := MonoidHom.ext fun γ => by
        show F.Pt.ι (γ : UUq L) = ((F.Gl.ιP γ) : F.Lc.G (2 * Rank.r))
        rw [hF.conditionAtPlace.iot]; exact (F.Gl.hιP γ).symm
      blk := fun γ v i j => by rw [hF.generalLinearAtP₂.iot]; exact hblk γ v i j
      lev := hlev
      injU := hinj
      lat := hlat
      kt := hF.kt
      kg := hF.kg
      tt := fun a => ⟨hF.tt a, AntitoneExponents.exU_anti _ a⟩
      st := AntitoneExponents.exU_st _
      tg := fun b => by rw [hF.tg b]; exact Submonoid.subset_closure ⟨_, AntitoneExponents.leviExponent_antitone b, rfl⟩
      hm := fun a => ⟨(SiegelParabolicTorusWeights.imageIndexMultiset F.v₀ o a).toList, by rw [Multiset.coe_toList]; convert SiegelParabolicTorusWeights.toFinsupp_imageIndexMultiset F.v₀ o a, by
        rw [← SiegelParabolicTorusWeights.exponent_imageIndexMultiset F.v₀ o ho a]
        simp only [hF.tg]
        rw [SiegelParabolicTorusWeights.tor_list]
        congr 1
        rw [show ∀ s, SiegelParabolicTorusWeights.exS s = (s.map exG).sum from fun s => rfl]
        conv_lhs => rw [← Multiset.coe_toList (SiegelParabolicTorusWeights.imageIndexMultiset F.v₀ o a)]
        rw [Multiset.map_coe, Multiset.sum_coe]⟩ }
    dim := by
      obtain ⟨b, -, -, hb⟩ := hF.loc.bas
      exact SiegelParabolicTorusWeights.card_eq_sum F.Lc _ _ hb }

end T
end Classicality
end
end
