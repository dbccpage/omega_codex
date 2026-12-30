import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.EtaleSheaves
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.GluingLemmas
import Gln.Functoriality.SmallRank.EtaleCohomology.StrictHenselization.PointsOfSites
import Gln.Functoriality.SmallRank.EtaleCohomology.StrictHenselization.ProetalePresentation
import Mathlib.FieldTheory.KummerExtension
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.GroupTheory.Perm.Cycle.Type
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ProjectiveObjects
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.FiniteMorphisms
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.OffDiagonal
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.AffineSpace
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Set.Finite.Lemmas
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ExtAsArrows
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.LongExactSequence
section
open IsLocalRing Polynomial
namespace NearbyCycles
def AbsInt : Prop := ∀ (K' R : Type) [Field K'] [CommRing R] [EtaleCohomologyTheory.SH R] (B : ValuationSubring K') (n : R →+* B),
  Function.Injective n → (maximalIdeal B).comap n = maximalIdeal R →
  (∀ x : K', ∃ q : R[X], (∃ i, IsUnit (q.coeff i)) ∧ q.eval₂ (B.subtype.comp n) x = 0) → n.IsIntegral
def AbsDeg (l : ℕ) : Prop := l.Prime → ∀ (K' R : Type) [Field K'] [IsAlgClosed K'] [CharZero K'] [CommRing R] [EtaleCohomologyTheory.SH R]
  (B : ValuationSubring K') (n : R →+* B) (L : Subfield K'), (maximalIdeal B).comap n = maximalIdeal R → n.IsIntegral →
  (∀ r, (n r : K') ∈ L) → IsUnit (l : R) → (∃ ζ ∈ L, IsPrimitiveRoot ζ l) →
  (∀ x : K', x ≠ 0 → ∃ c ∈ L, B.valuation x = B.valuation c) → Algebra.IsAlgebraic L K' →
  ∀ M : IntermediateField L K', FiniteDimensional L M → ¬ l ∣ Module.finrank L M
end NearbyCycles
end
section
open IsLocalRing Polynomial
noncomputable section
namespace NearbyCycles
namespace ValuationRingMembership

variable {R K : Type} [CommRing R] [Field K] [Algebra R K]

theorem mem_or_inv_mem (C : Subalgebra R K) [IsLocalRing C]
    (hcl : ∀ y : K, IsIntegral C y → y ∈ C) (x : K) :
    ∀ (d : ℕ) (p : C[X]), p.natDegree ≤ d → (∃ i, IsUnit (p.coeff i)) → aeval x p = 0 →
      x ∈ C ∨ x⁻¹ ∈ C := by
  intro d
  induction d with
  | zero =>
    intro p hd ⟨i, hi⟩ h0
    exfalso
    have hp := eq_C_of_natDegree_le_zero hd
    rw [hp, aeval_C] at h0
    have h00 : p.coeff 0 = 0 := by
      apply Subtype.ext
      simpa using h0
    rcases Nat.eq_zero_or_pos i with rfl | hi'
    · rw [h00] at hi
      exact not_isUnit_zero hi
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hd hi')] at hi
      exact not_isUnit_zero hi
  | succ d ih =>
    intro p hd hu h0
    by_cases hle : p.natDegree ≤ d
    · exact ih p hle hu h0
    have hnd : p.natDegree = d + 1 := by omega
    have hlc : p.leadingCoeff = p.coeff (d + 1) := by rw [leadingCoeff, hnd]
    have ht : ((p.coeff (d + 1) : K) * x) ∈ C := hcl _ (by
      have := isIntegral_leadingCoeff_smul p x h0
      rw [hlc, Algebra.smul_def] at this
      simpa using this)
    set t : C := ⟨(p.coeff (d + 1) : K) * x, ht⟩ with htdef
    set p' := p.eraseLead + Polynomial.C t * X ^ d with hp'
    have hc1 : ∀ i, i < d → p'.coeff i = p.coeff i := by
      intro i hi
      rw [hp', coeff_add, eraseLead_coeff, coeff_C_mul_X_pow, hnd, if_neg (by omega),
        if_neg (by omega), add_zero]
    have hc2 : p'.coeff d = p.coeff d + t := by
      rw [hp', coeff_add, eraseLead_coeff, coeff_C_mul_X_pow, hnd, if_neg (by omega), if_pos rfl]
    have hdeg : p'.natDegree ≤ d := by
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact (eraseLead_natDegree_le p).trans (by omega)
      · exact natDegree_C_mul_X_pow_le _ _
    have hev : aeval x p' = 0 := by
      have e1 := eraseLead_add_monomial_natDegree_leadingCoeff p
      rw [hnd, hlc] at e1
      rw [← e1, map_add, aeval_monomial] at h0
      rw [hp', map_add, map_mul, aeval_C, map_pow, aeval_X]
      have e2 : algebraMap C K t = (p.coeff (d + 1) : K) * x := rfl
      have e3 : algebraMap C K (p.coeff (d + 1)) = (p.coeff (d + 1) : K) := rfl
      rw [e2]
      rw [e3] at h0
      linear_combination h0
    by_cases hu' : ∃ i, IsUnit (p'.coeff i)
    · exact ih p' hdeg hu' hev
    simp only [not_exists] at hu'
    obtain ⟨i, hi⟩ := hu
    rcases lt_trichotomy i d with h | rfl | h
    · exact absurd (hc1 i h ▸ hi) (hu' i)
    ·
      right
      have htu : IsUnit t := by
        by_contra hnt
        have h1 : p'.coeff i ∈ nonunits C := hu' i
        have h2 : -t ∈ nonunits C := fun h => hnt (by simpa using h)
        have h3 := IsLocalRing.nonunits_add h1 h2
        rw [hc2, add_neg_cancel_right] at h3
        exact h3 hi
      obtain ⟨s, hs⟩ := htu.exists_right_inv
      have hs' : (p.coeff (i + 1) : K) * x * (s : K) = 1 := congrArg Subtype.val hs
      have : ((p.coeff (i + 1) : K) * (s : K)) = x⁻¹ :=
        eq_inv_of_mul_eq_one_left (by linear_combination hs')
      rw [← this]
      exact mul_mem (p.coeff (i + 1)).2 s.2
    · rcases Nat.lt_or_ge (d + 1) i with h' | h'
      · rw [coeff_eq_zero_of_natDegree_lt (by omega)] at hi
        exact absurd hi not_isUnit_zero
      · have hid : i = d + 1 := by omega
        subst hid
        left
        obtain ⟨s, hs⟩ := hi.exists_left_inv
        have hs' : (s : K) * (p.coeff (d + 1) : K) = 1 := congrArg Subtype.val hs
        have : (s : K) * (t : K) = x := by
          rw [htdef]
          change (s : K) * ((p.coeff (d + 1) : K) * x) = x
          linear_combination x * hs'
        rw [← this]
        exact mul_mem s.2 t.2

end ValuationRingMembership

open ValuationRingMembership in
theorem absInt : AbsInt := by
  intro K' R _ _ _ B n _ hloc polarization_condition
  let _ : Algebra R K' := (B.subtype.comp n).toAlgebra
  have hCB : ∀ y : K', IsIntegral R y → y ∈ B := by
    intro y ⟨q, hm, hq⟩
    have hi : IsIntegral B y := ⟨q.map n, hm.map n, by rw [eval₂_map]; exact hq⟩
    obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi
    rw [← hw]
    exact w.2
  have : IsLocalRing (integralClosure R K') :=
    IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun c => by
      obtain ⟨w, hw, h | h⟩ := EtaleCohomologyTheory.hens_unit (A := R) (L := K') c.2
      · left
        exact IsUnit.of_mul_eq_one (a := c) ⟨w, hw⟩ (Subtype.ext h)
      · right
        exact IsUnit.of_mul_eq_one (a := 1 - c) ⟨w, hw⟩ (Subtype.ext (by simpa using h))
  have hcl : ∀ y : K', IsIntegral (integralClosure R K') y → y ∈ integralClosure R K' :=
    fun y hy => isIntegral_trans y hy
  have hkey : ∀ x : K', x ∈ integralClosure R K' ∨ x⁻¹ ∈ integralClosure R K' := by
    intro x
    obtain ⟨q, ⟨i, hi⟩, hq⟩ := polarization_condition x
    refine mem_or_inv_mem _ hcl x _ (q.map (algebraMap R (integralClosure R K'))) le_rfl
      ⟨i, ?_⟩ ?_
    · rw [coeff_map]
      exact hi.map _
    · rw [aeval_def, eval₂_map, ← IsScalarTower.algebraMap_eq]
      exact hq
  let φ : integralClosure R K' →+* B :=
    { toFun := fun y => ⟨y.1, hCB _ y.2⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }
  have hφn : φ.comp (algebraMap R (integralClosure R K')) = n :=
    RingHom.ext fun _ => Subtype.ext rfl
  have hP : (maximalIdeal B).comap φ = maximalIdeal (integralClosure R K') := by
    have : ((maximalIdeal B).comap φ).IsPrime := Ideal.comap_isPrime _ _
    have : ((maximalIdeal B).comap φ).IsMaximal := by
      apply CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := R)
      rw [Ideal.comap_comap, hφn, hloc]
      exact maximalIdeal.isMaximal R
    exact IsLocalRing.eq_maximalIdeal this
  intro b
  by_cases hb : (b : K') ∈ integralClosure R K'
  · obtain ⟨q, hm, hq⟩ := hb
    exact ⟨q, hm, Subtype.ext ((Polynomial.hom_eval₂ q n B.subtype b).trans hq)⟩
  exfalso
  have hinv := (hkey b).resolve_left hb
  have hb0 : (b : K') ≠ 0 := fun h => hb (h ▸ zero_mem _)
  set y : integralClosure R K' := ⟨(b : K')⁻¹, hinv⟩ with hy
  have hyu : ¬ IsUnit y := by
    intro hu
    obtain ⟨w, hw⟩ := hu.exists_right_inv
    have hw' : (b : K')⁻¹ * (w : K') = 1 := congrArg Subtype.val hw
    have : (w : K') = b := by
      field_simp at hw'
      exact hw'
    exact hb (this ▸ w.2)
  have hym : y ∈ maximalIdeal (integralClosure R K') := (mem_maximalIdeal _).2 hyu
  rw [← hP, Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff] at hym
  exact hym (IsUnit.of_mul_eq_one b (Subtype.ext (inv_mul_cancel₀ hb0)))

end NearbyCycles
end
end
section
open IsLocalRing Polynomial
noncomputable section
namespace NearbyCycles
namespace StrictlyHenselianNormalDomain

theorem core (l : ℕ) (hl : 1 < l) {K' R : Type} [Field K'] [CommRing R] [EtaleCohomologyTheory.SH R]
    (B : ValuationSubring K') (n : R →+* B) (L : Subfield K') (hnI : n.IsIntegral)
    (hnL : ∀ r, (n r : K') ∈ L) (hlu : IsUnit (l : R)) (M : IntermediateField L K')
    (σ : M ≃ₐ[L] M) (u : M) (hu0 : u ≠ 0) (hu : (u : K') ∈ B) (hu' : (u : K')⁻¹ ∈ B) (ζ : M)
    (hζ : IsPrimitiveRoot ζ l) (hσζ : σ ζ = ζ) (hσu : σ u = ζ * u) : False := by
  let D : Subring M :=
    { carrier := {y | (y : K') ∈ B ∧ σ y = y}
      mul_mem' := fun {a b} ha hb => ⟨by simp [mul_mem ha.1 hb.1], by rw [map_mul, ha.2, hb.2]⟩
      one_mem' := ⟨by simp [B.one_mem], map_one σ⟩
      add_mem' := fun {a b} ha hb => ⟨by simp [add_mem ha.1 hb.1], by rw [map_add, ha.2, hb.2]⟩
      zero_mem' := ⟨by simp [B.zero_mem], map_zero σ⟩
      neg_mem' := fun {a} ha => ⟨by simpa using neg_mem ha.1, by rw [map_neg, ha.2]⟩ }
  have unitD : ∀ a : D, (a : M) ≠ 0 → ((a : M) : K')⁻¹ ∈ B → IsUnit a := by
    intro a ha0 hai
    let b : D := ⟨(a : M)⁻¹, by simpa using hai, by rw [map_inv₀, a.2.2]⟩
    exact IsUnit.of_mul_eq_one b (Subtype.ext (mul_inv_cancel₀ ha0))
  let g : R →+* L := (B.subtype.comp n).codRestrict L hnL
  let ιM : R →+* M := (algebraMap L M).comp g
  let ιD : R →+* D := ιM.codRestrict D (fun r => ⟨(n r).2, AlgEquiv.commutes σ (g r)⟩)
  let _ : Algebra R D := ιD.toAlgebra
  let j : D →+* K' := (IntermediateField.val M).toRingHom.comp D.subtype
  have hj : Function.Injective j := Subtype.val_injective.comp Subtype.val_injective
  have hjι : j.comp ιD = B.subtype.comp n := RingHom.ext fun _ => rfl
  have : Algebra.IsIntegral R D := ⟨fun y => by
    obtain ⟨p, hm, hp⟩ := hnI ⟨((y : M) : K'), y.2.1⟩
    refine ⟨p, hm, hj ?_⟩
    rw [map_zero]
    change j (eval₂ ιD y p) = 0
    rw [Polynomial.hom_eval₂, hjι]
    have := Polynomial.hom_eval₂ p n B.subtype ⟨((y : M) : K'), y.2.1⟩
    rw [hp, map_zero] at this
    exact this.symm⟩
  have : IsLocalRing D := IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => by
    rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (⟨((a : M) : K'), a.2.1⟩ : B) with h | h
    · left
      obtain ⟨w, hw⟩ := h.exists_right_inv
      have hw' : ((a : M) : K') * (w : K') = 1 := congrArg Subtype.val hw
      have h0 : ((a : M) : K') ≠ 0 := left_ne_zero_of_mul_eq_one hw'
      refine unitD a (fun h => h0 (by simp [h])) ?_
      rw [inv_eq_of_mul_eq_one_right hw']
      exact w.2
    · right
      obtain ⟨w, hw⟩ := h.exists_right_inv
      have hw' : (1 - ((a : M) : K')) * (w : K') = 1 := congrArg Subtype.val hw
      have h0 : (1 - ((a : M) : K')) ≠ 0 := left_ne_zero_of_mul_eq_one hw'
      refine unitD (1 - a) (fun h => h0 (by simpa using congrArg (fun z : M => (z : K')) h)) ?_
      have e : (((1 - a : D) : M) : K') = 1 - ((a : M) : K') := by simp
      rw [e, inv_eq_of_mul_eq_one_right hw']
      exact w.2
  have : EtaleCohomologyTheory.SH D := EtaleCohomologyTheory.sh_of_isIntegral (R := R)
  have hlD : ((l : ℕ) : ResidueField D) ≠ 0 := by
    have h1 := hlu.map (algebraMap R D)
    rw [map_natCast] at h1
    have h2 := h1.map (residue D)
    rw [map_natCast] at h2
    exact h2.ne_zero
  have hσul : σ (u ^ l) = u ^ l := by rw [map_pow, hσu, mul_pow, hζ.pow_eq_one, one_mul]
  let w : D := ⟨u ^ l, by simpa using B.pow_mem hu l, hσul⟩
  have hw : IsUnit w := unitD w (pow_ne_zero _ hu0) (by show ((u ^ l : M) : K')⁻¹ ∈ B; simpa using B.pow_mem hu' l)
  obtain ⟨v, hv⟩ := EtaleCohomologyTheory.sh_roots l hlD w hw
  have hv' : (v : M) ^ l = u ^ l := congrArg Subtype.val hv
  have hv0 : (v : M) ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega)] at hv'
    exact pow_ne_zero l hu0 hv'.symm
  have hr : (u * (v : M)⁻¹) ^ l = 1 := by
    rw [mul_pow, ← hv', inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hv0)]
  have : NeZero l := ⟨by omega⟩
  obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one hr
  have hu2 : u = ζ ^ i * v := by
    rw [hi]
    field_simp
  have hσu2 : σ u = u := by
    rw [hu2, map_mul, map_pow, hσζ, v.2.2]
  rw [hσu] at hσu2
  have : ζ = 1 := by
    have := mul_right_cancel₀ hu0 (hσu2.trans (one_mul u).symm)
    exact this
  exact hζ.ne_one hl this

end StrictlyHenselianNormalDomain

open StrictlyHenselianNormalDomain in
theorem absDeg (l : ℕ) : AbsDeg l := by
  intro hl K' R _ _ _ _ _ B n L _ hnI hnL hlu ⟨ζ, hζL, hζ⟩ hval halg M _ hdvd
  have : Fact l.Prime := ⟨hl⟩
  have : CharZero L := RingHom.charZero (algebraMap L K')
  have : IsAlgClosure L K' := ⟨inferInstance, halg⟩
  set M' := IntermediateField.normalClosure L M K' with hM'
  have hdvd' : l ∣ Nat.card (M' ≃ₐ[L] M') := by
    rw [IsGalois.card_aut_eq_finrank]
    exact hdvd.trans
      (IntermediateField.finrank_dvd_of_le_right (IntermediateField.le_normalClosure M))
  obtain ⟨σ, hσ⟩ := exists_prime_orderOf_dvd_card' l hdvd'
  set ζL : L := ⟨ζ, hζL⟩ with hζLdef
  have hζL' : IsPrimitiveRoot ζL l :=
    hζ.of_map_of_injective (f := L.subtype) Subtype.val_injective
  have hroot : IsRoot (minpoly L σ.toLinearMap) ζL := by
    rw [minpoly_algEquiv_toLinearMap σ (isOfFinOrder_of_finite σ), hσ]
    simp [hζL'.pow_eq_one]
  obtain ⟨a, ha⟩ := (Module.End.hasEigenvalue_of_isRoot hroot).exists_hasEigenvector
  have hσa : σ a = algebraMap L M' ζL * a := by
    rw [← Algebra.smul_def, ← ha.apply_eq_smul]
    rfl
  have ha0 : a ≠ 0 := ha.2
  have ha0' : (a : K') ≠ 0 := fun h => ha0 (Subtype.ext h)
  obtain ⟨c, hcL, hc⟩ := hval (a : K') ha0'
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero] at hc
    exact ha0' ((Valuation.zero_iff _).1 hc)
  set cM : M' := algebraMap L M' ⟨c, hcL⟩ with hcMdef
  have hcM : (cM : K') = c := rfl
  have hcM0 : cM ≠ 0 := fun h => hc0 (by rw [← hcM, h]; rfl)
  set u : M' := a * cM⁻¹ with hudef
  have huK : (u : K') = (a : K') * c⁻¹ := by
    rw [hudef, IntermediateField.coe_mul, IntermediateField.coe_inv, hcM]
  have hvc : B.valuation c ≠ 0 := fun h => hc0 ((Valuation.zero_iff _).1 h)
  have hv1 : B.valuation (u : K') = 1 := by
    rw [huK, map_mul, map_inv₀, hc, mul_inv_cancel₀ hvc]
  have hu : (u : K') ∈ B := (B.valuation_le_one_iff _).1 hv1.le
  have hu' : (u : K')⁻¹ ∈ B := (B.valuation_le_one_iff _).1 (by rw [map_inv₀, hv1, inv_one])
  have hu0 : u ≠ 0 := mul_ne_zero ha0 (inv_ne_zero hcM0)
  have hσu : σ u = algebraMap L M' ζL * u := by
    rw [hudef, map_mul, map_inv₀, hσa, hcMdef, AlgEquiv.commutes]
    ring
  exact core l hl.one_lt B n L hnI hnL hlu M' σ u hu0 hu hu' (algebraMap L M' ζL)
    (hζL'.map_of_injective (algebraMap L M').injective) (σ.commutes ζL) hσu

end NearbyCycles
end
end
section
open CategoryTheory Limits Pretriangulated DerivedCategory
noncomputable section
namespace NearbyCycles
namespace ProjectiveHomHomologyComparison
section proj
variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]

def thetaA (P : A) (M : DerivedCategory A) (g : (singleFunctor A 0).obj P ⟶ M) :
    P ⟶ (homologyFunctor A 0).obj M :=
  (singleFunctorCompHomologyFunctorIso A 0).inv.app P ≫ (homologyFunctor A 0).map g

theorem thetaA_comp (P : A) {M M' : DerivedCategory A} (g : (singleFunctor A 0).obj P ⟶ M) (u : M ⟶ M') :
    thetaA P M' (g ≫ u) = thetaA P M g ≫ (homologyFunctor A 0).map u := by
  simp [thetaA]

theorem thetaA_single_map (P F : A) (u : P ⟶ F) :
    thetaA P ((singleFunctor A 0).obj F) ((singleFunctor A 0).map u) =
      u ≫ (singleFunctorCompHomologyFunctorIso A 0).inv.app F := by
  have := (singleFunctorCompHomologyFunctorIso A 0).inv.naturality u
  simp only [Functor.id_map, Functor.comp_map] at this
  rw [thetaA, ← this]

omit [Abelian A] [HasDerivedCategory A] in
theorem bij_post_iso {P X Y : A} (e : X ⟶ Y) [IsIso e] : Function.Bijective fun u : P ⟶ X => u ≫ e :=
  ⟨fun a b h => by simpa using congrArg (· ≫ inv e) h, fun w => ⟨w ≫ inv e, by simp⟩⟩

theorem thetaA_single_bijective (P F : A) : Function.Bijective (thetaA P ((singleFunctor A 0).obj F)) := by
  have hg : Function.Bijective fun u : P ⟶ F => (singleFunctor A 0).map u :=
    ⟨(singleFunctor A 0).map_injective, (singleFunctor A 0).map_surjective⟩
  rw [← Function.Bijective.of_comp_iff _ hg]
  have : (thetaA P ((singleFunctor A 0).obj F) ∘ fun u : P ⟶ F => (singleFunctor A 0).map u) =
      fun u => u ≫ (singleFunctorCompHomologyFunctorIso A 0).inv.app F := by
    funext u; exact thetaA_single_map P F u
  rw [this]
  exact bij_post_iso _

theorem thetaA_transfer (P : A) {M M' : DerivedCategory A} (u : M ⟶ M')
    (hu : Function.Bijective fun g : (singleFunctor A 0).obj P ⟶ M => g ≫ u)
    [IsIso ((homologyFunctor A 0).map u)] :
    Function.Bijective (thetaA P M) ↔ Function.Bijective (thetaA P M') := by
  have e : (thetaA P M' ∘ fun g => g ≫ u) = (fun w => w ≫ (homologyFunctor A 0).map u) ∘ thetaA P M := by
    funext g; exact thetaA_comp P g u
  constructor
  · intro h
    have h2 := (bij_post_iso ((homologyFunctor A 0).map u)).comp h
    rw [← e] at h2
    exact (Function.Bijective.of_comp_iff _ hu).1 h2
  · intro h
    have h2 := h.comp hu
    rw [e] at h2
    exact (Function.Bijective.of_comp_iff' (bij_post_iso _) _).1 h2

theorem inj_of {P M M' : DerivedCategory A} (u : M ⟶ M') (h : ∀ v : P ⟶ M, v ≫ u = 0 → v = 0) :
    Function.Injective fun v : P ⟶ M => v ≫ u := by
  intro a b hab
  rw [← sub_eq_zero]
  apply h
  rw [Preadditive.sub_comp]
  exact sub_eq_zero.2 hab

theorem thetaA_bij_ge (P : A) [Projective P] (Y : DerivedCategory A) [Y.IsGE 0] :
    Function.Bijective (thetaA P Y) := by
  obtain ⟨X, Y', hX, hY, f, g, k, mem⟩ := TStructure.t.exists_triangle Y 0 1 rfl
  have : X.IsLE 0 := ⟨hX⟩
  have : Y'.IsGE 1 := ⟨hY⟩
  have mem' := inv_rot_of_distTriang _ mem
  have hY2 : Y'⟦(-1 : ℤ)⟧.IsGE 2 := TStructure.t.isGE_shift Y' 1 (-1) 2
  have : X.IsGE 0 := TStructure.t.isGE₂ _ mem' 0 (TStructure.t.isGE_of_ge (Y'⟦(-1 : ℤ)⟧) 0 2)
    (inferInstanceAs (Y.IsGE 0))
  obtain ⟨F, ⟨e⟩⟩ := X.exists_iso_singleFunctor_obj_of_isGE_of_isLE 0
  have hX0 : Function.Bijective (thetaA P X) :=
    (thetaA_transfer P e.hom ⟨fun a b h => by simpa using congrArg (· ≫ e.inv) h,
      fun w => ⟨w ≫ e.inv, by simp⟩⟩).2 (thetaA_single_bijective P F)
  have hm : Mono ((homologyFunctor A 0).map f) := by
    exact (HomologySequence.mono_homologyMap_mor₁_iff _ mem (-1) 0).2
      ((Y'.isZero_of_isGE 1 (-1) (by norm_num)).eq_of_src _ _)
  have he : Epi ((homologyFunctor A 0).map f) := by
    exact (HomologySequence.epi_homologyMap_mor₁_iff _ mem 0).2
      ((Y'.isZero_of_isGE 1 0 (by norm_num)).eq_of_tgt _ _)
  have : IsIso ((homologyFunctor A 0).map f) := isIso_of_mono_of_epi _
  refine (thetaA_transfer P f ⟨inj_of f fun v hv => ?_, fun w => ?_⟩).1 hX0
  · obtain ⟨z, hz⟩ := Triangle.coyoneda_exact₂ _ mem' v hv
    obtain rfl : z = 0 := TStructure.t.zero_of_isLE_of_isGE z 0 2 (by norm_num) inferInstance hY2
    rw [hz]; exact zero_comp
  · obtain ⟨u, hu⟩ := Triangle.coyoneda_exact₂ _ mem w
      (TStructure.t.zero_of_isLE_of_isGE _ 0 1 (by norm_num) inferInstance ⟨hY⟩)
    exact ⟨u, hu.symm⟩

theorem thetaA_bij (P : A) [Projective P] (M : DerivedCategory A) : Function.Bijective (thetaA P M) := by
  obtain ⟨X, Y, hX, hY, f, g, k, mem⟩ := TStructure.t.exists_triangle M (-1) 0 (by norm_num)
  have : X.IsLE (-1) := ⟨hX⟩
  have : Y.IsGE 0 := ⟨hY⟩
  have : X⟦(1 : ℤ)⟧.IsLE (-2) := TStructure.t.isLE_shift X (-1) 1 (-2)
  have hm : Mono ((homologyFunctor A 0).map g) := by
    exact (HomologySequence.mono_homologyMap_mor₂_iff _ mem 0).2
      ((X.isZero_of_isLE (-1) 0 (by norm_num)).eq_of_src _ _)
  have he : Epi ((homologyFunctor A 0).map g) := by
    exact (HomologySequence.epi_homologyMap_mor₂_iff _ mem 0 1).2
      ((X.isZero_of_isLE (-1) 1 (by norm_num)).eq_of_tgt _ _)
  have : IsIso ((homologyFunctor A 0).map g) := isIso_of_mono_of_epi _
  refine (thetaA_transfer P g ⟨inj_of g fun v hv => ?_, fun w => ?_⟩).2 (thetaA_bij_ge P Y)
  · obtain ⟨z, hz⟩ := Triangle.coyoneda_exact₂ _ mem v hv
    obtain rfl : z = 0 := EtaleCohomologyTheory.proj_zero_3a P X (-1) (by norm_num) z
    rw [hz]; exact zero_comp
  · obtain ⟨u, hu⟩ := Triangle.coyoneda_exact₃ _ mem w
      (EtaleCohomologyTheory.proj_zero_3a P (X⟦(1 : ℤ)⟧) (-2) (by norm_num) _)
    exact ⟨u, hu.symm⟩

end proj

section exact
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]
  (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

def homologyMapNatIso (n : ℤ) : F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ HomologicalComplex.homologyFunctor B _ n ≅
    HomologicalComplex.homologyFunctor A _ n ⋙ F :=
  NatIso.ofComponents (fun K => (K.sc n).mapHomologyIso F)
    (fun f => ShortComplex.mapHomologyIso_hom_naturality ((HomologicalComplex.shortComplexFunctor A _ n).map f) F)

def hIso (n : ℤ) : F.mapDerivedCategory ⋙ homologyFunctor B n ≅ homologyFunctor A n ⋙ F :=
  Localization.liftNatIso Q (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
    (Q ⋙ F.mapDerivedCategory ⋙ homologyFunctor B n) (Q ⋙ homologyFunctor A n ⋙ F) _ _
    ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight F.mapDerivedCategoryFactors _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (homologyFunctorFactors B n) ≪≫ homologyMapNatIso F n ≪≫
      Functor.isoWhiskerRight (homologyFunctorFactors A n).symm F ≪≫ Functor.associator _ _ _)

end exact
end ProjectiveHomHomologyComparison
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace PointBijectionVanishing
variable {Λ : Type} [CommRing Λ]

theorem bij_pts {Ω : Type} [Field Ω] [IsAlgClosed Ω] {X : SmallScheme₂} (p : X ⟶ Sp Ω) [IsProper p]
    {ι : Type} [Finite ι] (s : ι → (Sp Ω ⟶ X)) (hs : ∀ j, s j ≫ p = 𝟙 _) (hinj : Function.Injective s)
    (K : D Λ X) (hv : VanOn K (⋃ j, Set.range (s j))ᶜ) (e : ∀ j, DerivedArrowOver (s j) 0 (done Λ (Sp Ω)) K)
    (he : ∀ j, (e j).IsCartesianOfDegree) (n : ℤ) :
    Function.Bijective fun (c : EtaleHypercohomology K n) (j : ι) => (e j).act c n := by
  have hcl : ∀ j, IsClosedImmersion (s j) := fun j => isClosedImmersion_of_section_c3 p (s j) (hs j)
  have hTc : IsClosed (⋃ j, Set.range (s j)) :=
    isClosed_iUnion_of_finite fun j => (have := hcl j; (s j).isClosedEmbedding.isClosed_range)
  have hTf : (⋃ j, Set.range (s j)).Finite := Set.finite_iUnion fun j =>
    (Set.finite_singleton ((s j) (IsLocalRing.closedPoint Ω))).subset (by
      rintro _ ⟨w, rfl⟩
      rw [Subsingleton.elim w (IsLocalRing.closedPoint Ω)]
      rfl)
  obtain ⟨Z, i, hi, hr⟩ := res_exists_closed hTc
  have hinjI : Function.Injective i := i.isClosedEmbedding.injective
  have : Finite Z := by
    have : Finite (Set.range i) := by rw [hr]; exact hTf.to_subtype
    exact Finite.of_injective (fun z => (⟨i z, z, rfl⟩ : Set.range i)) fun a b h => hinjI (congrArg Subtype.val h)
  haveI : LocallyQuasiFinite (i ≫ p) := LocallyQuasiFinite.of_finite_preimage_singleton _ fun _ => Set.toFinite _
  haveI : IsFinite (i ≫ p) := IsFinite.of_locallyQuasiFinite _
  have hlift : ∀ j, ∃ y : Sp Ω ⟶ Z, y ≫ i = s j := fun j =>
    lift_closed4j (s j) (by rw [hr]; exact Set.mem_iUnion.2 ⟨j, _, rfl⟩)
  choose t ht using hlift
  have htS : ∀ j, t j ≫ (i ≫ p) = 𝟙 _ := fun j => by rw [← Category.assoc, ht, hs]
  let σ : ι → {x : Sp Ω ⟶ Z // x ≫ (i ≫ p) = 𝟙 _} := fun j => ⟨t j, htS j⟩
  have hσ : Function.Bijective σ := by
    constructor
    · intro a b h
      apply hinj
      rw [← ht a, ← ht b]
      exact congrArg (· ≫ i) (congrArg Subtype.val h)
    · intro x
      obtain ⟨-, -, hp⟩ := finite_discrete_existsUnique_section (i ≫ p)
      have hm : i (x.1 (IsLocalRing.closedPoint Ω)) ∈ ⋃ j, Set.range (s j) := by rw [← hr]; exact ⟨_, rfl⟩
      obtain ⟨j, w, hw⟩ := Set.mem_iUnion.1 hm
      refine ⟨j, ?_⟩
      have h1 : (t j) (IsLocalRing.closedPoint Ω) = x.1 (IsLocalRing.closedPoint Ω) := by
        apply hinjI
        rw [← hw, Subsingleton.elim w (IsLocalRing.closedPoint Ω), ← ht j]
        rfl
      exact (hp (x.1 (IsLocalRing.closedPoint Ω))).unique h1 rfl
  obtain ⟨-, hF⟩ := HH_finite_scheme_bijective_points (Λ := Λ) (i ≫ p) ((derivedEtalePullback Λ i).obj K) n
  have hpush : (DerivedArrowOver.cartesianArrow i K).IsPush := (DerivedArrowOver.cart_isCartesianOfDegree i K).isPush_closed (by rw [hr]; exact hv)
  have h1 : Function.Bijective fun c : EtaleHypercohomology K n => (DerivedArrowOver.cartesianArrow i K).act c n := hpush.acyc n n (zero_add n)
  have hα : ∀ j, ∃ α : DerivedArrowOver (t j) 0 (done Λ (Sp Ω)) ((derivedEtalePullback Λ i).obj K), α.comp (DerivedArrowOver.cartesianArrow i K) (s j) 0 (ht j) = e j :=
    fun j => ((DerivedArrowOver.cart_isCartesianOfDegree i K).bij (t j) (s j) (ht j) 0 0 (add_zero 0) _).2 (e j)
  choose α hα using hα
  have hβ : ∀ j, ∃ β : DerivedArrowOver (𝟙 (Sp Ω)) 0 (done Λ (Sp Ω)) ((derivedEtalePullback Λ (t j)).obj ((derivedEtalePullback Λ i).obj K)),
      β.comp (DerivedArrowOver.cartesianArrow (t j) _) (t j) 0 (Category.id_comp _) = α j :=
    fun j => ((DerivedArrowOver.cart_isCartesianOfDegree (t j) _).bij (𝟙 _) (t j) (Category.id_comp _) 0 0 (add_zero 0) _).2 (α j)
  choose β hβ using hβ
  have hαc : ∀ j, (α j).IsCartesianOfDegree := fun j =>
    DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (by rw [hα j]; exact he j) (DerivedArrowOver.cart_isCartesianOfDegree i K)
  have hβc : ∀ j, (β j).IsCartesianOfDegree := fun j =>
    DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (by rw [hβ j]; exact hαc j) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hβa : ∀ j, Function.Bijective fun c : EtaleHypercohomology ((derivedEtalePullback Λ (t j)).obj ((derivedEtalePullback Λ i).obj K)) n => (β j).act c n :=
    fun j => ((DerivedArrowOver.isCartesianOfDegree_iff_acyc (β j)).1 (hβc j)) n n (zero_add n)
  have key : ∀ (c : EtaleHypercohomology K n) j, (e j).act c n =
      (β j).act ((DerivedArrowOver.cartesianArrow (t j) ((derivedEtalePullback Λ i).obj K)).act ((DerivedArrowOver.cartesianArrow i K).act c n) n) n := by
    intro c j
    rw [DerivedArrowOver.act_act _ _ _ (Category.id_comp (t j)) (zero_add n) (zero_add n) (add_zero 0), hβ j,
      DerivedArrowOver.act_act _ _ _ (ht j) (zero_add n) (zero_add n) (add_zero 0), hα j]
  let P : {x : Sp Ω ⟶ Z // x ≫ (i ≫ p) = 𝟙 _} → Type 1 := fun x => EtaleHypercohomology ((derivedEtalePullback Λ x.1).obj ((derivedEtalePullback Λ i).obj K)) n
  have h3 : Function.Bijective (fun (y : ∀ x, P x) (j : ι) => y (σ j)) := by
    constructor
    · intro y y' h
      funext x
      obtain ⟨j, rfl⟩ := hσ.2 x
      exact congrFun h j
    · intro z
      have hz : ∀ j' j (h : σ j' = σ j), (h ▸ z j' : P (σ j)) = z j := by
        intro j' j h
        obtain rfl := hσ.1 h
        rfl
      exact ⟨fun x => ((hσ.2 x).choose_spec ▸ z (hσ.2 x).choose : P x), funext fun j => hz _ j _⟩
  have h4 : Function.Bijective (fun (z : ∀ j, P (σ j)) (j : ι) => (β j).act (z j) n) :=
    ⟨fun z z' h => funext fun j => (hβa j).1 (congrFun h j),
      fun w => ⟨fun j => ((hβa j).2 (w j)).choose, funext fun j => ((hβa j).2 (w j)).choose_spec⟩⟩
  have hcomp : (fun (c : EtaleHypercohomology K n) (j : ι) => (e j).act c n) =
      (fun (z : ∀ j, P (σ j)) (j : ι) => (β j).act (z j) n) ∘ (fun (y : ∀ x, P x) (j : ι) => y (σ j)) ∘
        (fun c' (x : {x : Sp Ω ⟶ Z // x ≫ (i ≫ p) = 𝟙 _}) => (DerivedArrowOver.cartesianArrow x.1 ((derivedEtalePullback Λ i).obj K)).act c' n) ∘
        (fun c => (DerivedArrowOver.cartesianArrow i K).act c n) := by
    funext c j
    exact key c j
  rw [hcomp]
  exact h4.comp (h3.comp (hF.comp h1))

theorem van_off {Ω : Type} [Field Ω] [IsAlgClosed Ω] {X : SmallScheme₂} (p : X ⟶ Sp Ω) [IsProper p]
    {ι : Type} [Finite ι] (s : ι → (Sp Ω ⟶ X)) (hs : ∀ j, s j ≫ p = 𝟙 _) (K : D Λ X)
    (h : ∀ y : Sp Ω ⟶ X, y ≫ p = 𝟙 _ → (∀ j, y ≠ s j) → IsZero ((derivedEtalePullback Λ y).obj K)) :
    VanOn K (⋃ j, Set.range (s j))ᶜ := by
  have hcl : ∀ j, IsClosedImmersion (s j) := fun j => isClosedImmersion_of_section_c3 p (s j) (hs j)
  have hTc : IsClosed (⋃ j, Set.range (s j)) :=
    isClosed_iUnion_of_finite fun j => (have := hcl j; (s j).isClosedEmbedding.isClosed_range)
  let U : X.Opens := ⟨(⋃ j, Set.range (s j))ᶜ, hTc.isOpen_compl⟩
  have hU : IsZero ((derivedEtalePullback Λ U.ι).obj K) := by
    refine isZero_of_closed (U.ι ≫ p) _ fun y hy => ?_
    refine (h (y ≫ U.ι) (by rw [Category.assoc, hy]) fun j hj => ?_).of_iso ((derivedPullbackCompIso Λ y U.ι _ rfl).app K)
    have hmem : (y ≫ U.ι) (IsLocalRing.closedPoint Ω) ∈ Set.range U.ι := ⟨_, rfl⟩
    rw [Scheme.Opens.range_ι, hj] at hmem
    exact hmem (Set.mem_iUnion.2 ⟨j, _, rfl⟩)
  intro z hz
  have hr : Set.range z.x ⊆ Set.range U.ι := by
    rintro _ ⟨w, rfl⟩
    rw [Scheme.Opens.range_ι, Subsingleton.elim w (IsLocalRing.closedPoint z.Ω)]
    exact hz
  exact ((derivedEtalePullback Λ (IsOpenImmersion.lift U.ι z.x hr)).map_isZero hU).of_iso
    ((derivedPullbackCompIso Λ _ U.ι z.x (IsOpenImmersion.lift_fac _ _ _)).app K).symm

end PointBijectionVanishing
end NearbyCycles
end
end
section
noncomputable section
namespace NearbyCycles
namespace SumOverLifts
open Classical in
theorem sum_lifts {Λ : Type} [CommRing Λ] {M A B : Type*} (P : M → Prop) (red : M → A) (gen : M → B)
    {SA : Set A} {SB : Set B} (hA : SA.Finite) (hB : SB.Finite) (FA : A → Λ) (FB : B → Λ) (mK : B → Λ)
    (hF : ∀ z, P z → FA (red z) = FB (gen z)) (hred : ∀ z, P z → red z ∈ SA) (hgen : ∀ z, P z → gen z ∈ SB)
    (hinj : ∀ z z', P z → P z' → FB (gen z) ≠ 0 → gen z = gen z' → z = z')
    (hsurj : ∀ b ∈ SB, FB b ≠ 0 → ∃ z, P z ∧ gen z = b) :
    ∑ᶠ a : SA, (∑ᶠ z : {z // P z ∧ red z = a.1}, mK (gen z.1)) * FA a.1 = ∑ᶠ b : SB, mK b * FB b := by
  set N : Set M := {z | P z ∧ FB (gen z) ≠ 0} with hNdef
  have hinjN : Set.InjOn gen N := fun z hz z' hz' e => hinj z z' hz.1 hz'.1 hz.2 e
  have hN : N.Finite := Set.Finite.of_injOn (fun z hz => hgen z hz.1) hinjN hB
  have hR : ∑ᶠ b : SB, mK b * FB b = ∑ z ∈ hN.toFinset, mK (gen z) * FB (gen z) := by
    rw [finsum_set_coe_eq_finsum_mem (f := fun b => mK b * FB b) SB, finsum_mem_eq_finite_toFinset_sum _ hB]
    rw [← Finset.sum_image (f := fun b => mK b * FB b) (fun z hz z' hz' e =>
      hinjN ((Set.Finite.mem_toFinset hN).1 hz) ((Set.Finite.mem_toFinset hN).1 hz') e)]
    symm
    apply Finset.sum_subset
    · intro b hb
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hb
      exact (Set.Finite.mem_toFinset hB).2 (hgen z ((Set.Finite.mem_toFinset hN).1 hz).1)
    · intro b hb hb'
      by_contra hne
      have h0 : FB b ≠ 0 := fun h => hne (by rw [h, mul_zero])
      obtain ⟨z, hz, rfl⟩ := hsurj b ((Set.Finite.mem_toFinset hB).1 hb) h0
      exact hb' (Finset.mem_image.2 ⟨z, (Set.Finite.mem_toFinset hN).2 ⟨hz, h0⟩, rfl⟩)
  have hT : ∀ a : A, (∑ᶠ z : {z // P z ∧ red z = a}, mK (gen z.1)) * FA a =
      ∑ z ∈ hN.toFinset.filter (fun z => red z = a), mK (gen z) * FA (red z) := by
    intro a
    by_cases ha : FA a = 0
    · rw [ha, mul_zero]
      symm
      apply Finset.sum_eq_zero
      intro z hz
      rw [(Finset.mem_filter.1 hz).2, ha, mul_zero]
    · have hset : {z | P z ∧ red z = a} = ↑(hN.toFinset.filter (fun z => red z = a)) := by
        ext z
        simp only [Set.mem_ofPred_eq, Finset.coe_filter, Set.Finite.mem_toFinset, hNdef]
        constructor
        · rintro ⟨hz, rfl⟩
          exact ⟨⟨hz, by rw [← hF z hz]; exact ha⟩, rfl⟩
        · rintro ⟨⟨hz, -⟩, e⟩
          exact ⟨hz, e⟩
      have e1 : (∑ᶠ z : {z // P z ∧ red z = a}, mK (gen z.1)) = ∑ᶠ z ∈ {z | P z ∧ red z = a}, mK (gen z) :=
        finsum_set_coe_eq_finsum_mem (f := fun z => mK (gen z)) {z | P z ∧ red z = a}
      rw [e1, hset, finsum_mem_coe_finset, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro z hz
      rw [(Finset.mem_filter.1 hz).2]
  have hL : ∑ᶠ a : SA, (∑ᶠ z : {z // P z ∧ red z = a.1}, mK (gen z.1)) * FA a.1 =
      ∑ a ∈ hA.toFinset, ∑ z ∈ hN.toFinset.filter (fun z => red z = a), mK (gen z) * FA (red z) := by
    rw [finsum_set_coe_eq_finsum_mem (f := fun a => (∑ᶠ z : {z // P z ∧ red z = a}, mK (gen z.1)) * FA a) SA,
      finsum_mem_eq_finite_toFinset_sum _ hA]
    exact Finset.sum_congr rfl fun a _ => hT a
  rw [hL, hR, Finset.sum_fiberwise_of_maps_to (fun z hz =>
    (Set.Finite.mem_toFinset hA).2 (hred z ((Set.Finite.mem_toFinset hN).1 hz).1))]
  apply Finset.sum_congr rfl
  intro z hz
  rw [hF z ((Set.Finite.mem_toFinset hN).1 hz).1]

end SumOverLifts
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace CartesianArrowShift
variable {Λ : Type} [CommRing Λ] {X Y : SmallScheme₂}

theorem exists_shift (M : D Λ X) (k : ℤ) : ∃ (M' : D Λ X) (σ : DerivedArrowOver (𝟙 X) k M' M), σ.IsCartesianOfDegree :=
  ⟨M⟦-k⟧, DerivedArrowOver.ofD ((shiftFunctorCompIsoId (D Λ X) (-k) k (by omega)).inv.app M), ofD_isCartesianOfDegree _ inferInstance⟩

theorem isZero_pullback_iff_of_cartesian {f : X ⟶ Y} {n : ℤ} {K : D Λ X} {L : D Λ Y} {φ : DerivedArrowOver f n K L} (h : φ.IsCartesianOfDegree) :
    IsZero ((derivedEtalePullback Λ f).obj L) ↔ IsZero K := by
  have : IsIso (φ.hom : (derivedEtalePullback Λ f).obj L ⟶ K⟦n⟧) := h
  constructor
  · intro hz
    have h1 : IsZero (K⟦n⟧) := hz.of_iso (asIso φ.hom).symm
    exact ((shiftFunctor (D Λ X) (-n)).map_isZero h1).of_iso
      ((shiftFunctorCompIsoId (D Λ X) n (-n) (by omega)).app K).symm
  · intro hz
    exact ((shiftFunctor (D Λ X) n).map_isZero hz).of_iso (asIso φ.hom)

theorem vanOn_iff_of_cartesian {n : ℤ} {K L : D Λ X} {φ : DerivedArrowOver (𝟙 X) n K L} (h : φ.IsCartesianOfDegree) (T : Set X) :
    VanOn L T ↔ VanOn K T := by
  have key : ∀ x : GPt X, (IsZero ((derivedEtalePullback Λ x.x).obj L) ↔ IsZero ((derivedEtalePullback Λ x.x).obj K)) := by
    intro x
    have hc : ((DerivedArrowOver.cartesianArrow x.x K).comp φ x.x n (by simp) (by simp)).IsCartesianOfDegree :=
      (DerivedArrowOver.cart_isCartesianOfDegree x.x K).comp h (by simp) (by simp)
    exact isZero_pullback_iff_of_cartesian hc
  exact ⟨fun hL x hx => (key x).1 (hL x hx), fun hK x hx => (key x).2 (hK x hx)⟩

theorem univ_all {T : Set X} {W N : D Λ X} {ι : DerivedArrowOver (𝟙 X) 0 W N}
    (h : ∀ ⦃M : D Λ X⦄, VanOn M T → ∀ β : DerivedArrowOver (𝟙 X) 0 W M, ∃! m : DerivedArrowOver (𝟙 X) 0 N M, ι.comp m (𝟙 X) 0 = β)
    ⦃M : D Λ X⦄ (hM : VanOn M T) (k : ℤ) :
    Function.Bijective fun m : DerivedArrowOver (𝟙 X) k N M => ι.comp m (𝟙 X) k (by simp) (by simp) := by
  obtain ⟨M', σ, hσ⟩ := exists_shift M k
  have hM' : VanOn M' T := (vanOn_iff_of_cartesian hσ T).1 hM
  have b0 : Function.Bijective fun m : DerivedArrowOver (𝟙 X) 0 N M' => ι.comp m (𝟙 X) 0 :=
    ⟨fun a b hab => (h hM' _).unique rfl hab.symm, fun β => (h hM' β).exists⟩
  have eN := hσ.bij (𝟙 X) (𝟙 X) (by simp) 0 k (zero_add k) N
  have eW := hσ.bij (𝟙 X) (𝟙 X) (by simp) 0 k (zero_add k) W
  have comm : ((fun m : DerivedArrowOver (𝟙 X) k N M => ι.comp m (𝟙 X) k (by simp) (by simp)) ∘
      fun a : DerivedArrowOver (𝟙 X) 0 N M' => a.comp σ (𝟙 X) k (by simp) (zero_add k)) =
      (fun a : DerivedArrowOver (𝟙 X) 0 W M' => a.comp σ (𝟙 X) k (by simp) (zero_add k)) ∘
      fun m : DerivedArrowOver (𝟙 X) 0 N M' => ι.comp m (𝟙 X) 0 := by
    funext a
    simp only [Function.comp_apply]
    rw [DerivedArrowOver.comp_assoc (ef := 𝟙 X) (fg := 𝟙 X) (efg := 𝟙 X) (a := 0) (b := k) (c := k) ι a σ (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp)]
  have hb : Function.Bijective (((fun m : DerivedArrowOver (𝟙 X) k N M => ι.comp m (𝟙 X) k (by simp) (by simp)) ∘
      fun a : DerivedArrowOver (𝟙 X) 0 N M' => a.comp σ (𝟙 X) k (by simp) (zero_add k))) := by
    rw [comm]; exact eW.comp b0
  exact (Function.Bijective.of_comp_iff _ eN).1 hb

theorem isCartesianOfDegree_of_inv {K K' : D Λ X} {n : ℤ} (α : DerivedArrowOver (𝟙 X) n K K') (β : DerivedArrowOver (𝟙 X) (-n) K' K)
    (h1 : α.comp β (𝟙 X) 0 (by simp) (add_neg_cancel n) = DerivedArrowOver.id K)
    (h2 : β.comp α (𝟙 X) 0 (by simp) (neg_add_cancel n) = DerivedArrowOver.id K') : α.IsCartesianOfDegree := by
  refine DerivedArrowOver.isCartesianOfDegree_of_bij α fun m k hk J => ?_
  rw [Function.bijective_iff_has_inverse]
  refine ⟨fun γ => γ.comp β (𝟙 X) m (by simp) (by omega), fun γ => ?_, fun γ => ?_⟩
  · dsimp only
    rw [DerivedArrowOver.comp_assoc (ef := 𝟙 X) (fg := 𝟙 X) (efg := 𝟙 X) (a := k) (b := 0) (c := m) γ α β (by simp) (by simp)
      (by simp) hk (add_neg_cancel n) (by omega), h1, DerivedArrowOver.comp_id]
  · dsimp only
    rw [DerivedArrowOver.comp_assoc (ef := 𝟙 X) (fg := 𝟙 X) (efg := 𝟙 X) (a := m) (b := 0) (c := k) γ β α (by simp) (by simp)
      (by simp) (by omega) (neg_add_cancel n) (by omega), h2, DerivedArrowOver.comp_id]

end CartesianArrowShift
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace TruncationVanishing
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂}

theorem isZero_of_id {K : D Λ X} (h : DerivedArrowOver.id K = 0) : IsZero K := by
  have h0 : DerivedArrowOver.id K = DerivedArrowOver.ofD₀ (0 : K ⟶ K) := by
    rw [h]; unfold DerivedArrowOver.ofD₀; rw [ShiftedHom.mk₀_zero]; exact (map_zero (DerivedArrowOver.ofDEquiv K K 0)).symm
  have hc : (DerivedArrowOver.ofD₀ (0 : K ⟶ K)).IsCartesianOfDegree := h0 ▸ DerivedArrowOver.id_isCartesianOfDegree K
  have : IsIso (0 : K ⟶ K) := (DerivedArrowOver.ofD₀_isCartesianOfDegree _).1 hc
  exact IsZero.of_mono_zero K K

theorem exists_cartesian_inverse {K L : D Λ X} {φ : DerivedArrowOver (𝟙 X) 0 K L} (h : φ.IsCartesianOfDegree) : ∃ ψ : DerivedArrowOver (𝟙 X) 0 L K, ψ.IsCartesianOfDegree := by
  have hb := h.bij (𝟙 X) (𝟙 X) (by simp) 0 0 rfl
  obtain ⟨ψ, hψ⟩ := (hb L).2 (DerivedArrowOver.id L)
  dsimp only at hψ
  have h2 : φ.comp ψ (𝟙 X) 0 = DerivedArrowOver.id K := by
    apply (hb K).1
    dsimp only
    rw [DerivedArrowOver.comp_assoc (ef := 𝟙 X) (fg := 𝟙 X) (efg := 𝟙 X) (a := 0) (b := 0) (c := 0) φ ψ φ (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp), hψ, DerivedArrowOver.comp_id, DerivedArrowOver.id_comp]
  exact ⟨ψ, CartesianArrowShift.isCartesianOfDegree_of_inv (n := 0) ψ φ hψ h2⟩

theorem trunc_van {K₁ E K₃ : D Λ X} (T : Tri K₁ E K₃) (a : ℤ) [K₁.IsLE a] [K₃.IsGE (a + 1)] {S : Set X}
    (hE : VanOn E S) : VanOn K₁ S := by
  intro x hx
  obtain ⟨T', -⟩ := Tri.exists_pull (T' := T) x.x (DerivedArrowOver.cartesianArrow x.x K₁) (DerivedArrowOver.cartesianArrow x.x E) (DerivedArrowOver.cartesianArrow x.x K₃)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hc : T'.c.IsCartesianOfDegree := T'.isCartesianOfDegree_c_iff.2 (hE x hx)
  have : ((derivedEtalePullback Λ x.x).obj K₁).IsGE (a + 2) := EtaleCohomologyTheory.IsCartesianOfDegree.isGE hc (a + 1) (a + 2) (by ring)
  exact (DerivedCategory.TStructure.t).isZero _ a (a + 2) (by omega)

theorem isZero_of_test {E : D Λ X} {S : Set X} (hb : Bdd E) (hv : VanOn E S)
    (h : ∀ ⦃M : D Λ X⦄ (a b : ℤ), M.IsGE a → M.IsLE b → VanOn M S → ∀ z : DerivedArrowOver (𝟙 X) 0 E M, z = 0) : IsZero E := by
  obtain ⟨a₀, ha₀⟩ := hb
  have step : ∀ c : ℤ, E.IsGE c → E.IsGE (c + 1) := by
    intro c hc
    obtain ⟨K₁, K₃, T, h1, h3, hge, -⟩ := exists_trunc E c
    have : K₁.IsGE c := hge c hc
    have hv1 := trunc_van T c hv
    have ha : T.a = 0 := h c c inferInstance h1 hv1 T.a
    obtain ⟨y, hy⟩ := T.ex₁ (-1) 0 (by norm_num) K₁ (DerivedArrowOver.id K₁) (by rw [ha, DerivedArrowOver.zero_comp])
    have hy0 : y = 0 := DerivedArrowOver.eq_zero_of_le y (c + 1) c (by omega)
    rw [hy0, DerivedArrowOver.comp_zero] at hy
    have hz : IsZero K₁ := isZero_of_id hy.symm
    obtain ⟨ψ, hψ⟩ := exists_cartesian_inverse (T.isCartesianOfDegree_b_iff.2 hz)
    exact EtaleCohomologyTheory.IsCartesianOfDegree.isGE hψ (c + 1) (c + 1) (add_zero _)
  have hall : ∀ n : ℕ, E.IsGE (a₀ + n) := by
    intro n
    induction n with
    | zero => simpa using ha₀
    | succ n ih => have := step _ ih; push_cast; rwa [← add_assoc]
  refine isZero_of_small E fun x _ => (isZero_iff_hypercohomology _).2 fun n => ?_
  have hge : ((derivedEtalePullback Λ x.x).obj E).IsGE (a₀ + (n - a₀ + 1).toNat) := inferInstance
  exact (isGE_iff_hypercohomology _ _).1 hge n (by omega)

end TruncationVanishing
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace SupportedArrowBijection
variable {Λ : Type} [CommRing Λ] {V Vs : SmallScheme₂}

theorem isZero_at {i : Vs ⟶ V} {n : ℤ} {K : D Λ Vs} {L : D Λ V} {φ : DerivedArrowOver i n K L} (hφ : φ.IsCartesianOfDegree) (y : GPt Vs) :
    IsZero ((derivedEtalePullback Λ (y.x ≫ i)).obj L) ↔ IsZero ((derivedEtalePullback Λ y.x).obj K) := by
  have hc : ((DerivedArrowOver.cartesianArrow y.x K).comp φ (y.x ≫ i) n rfl (by simp)).IsCartesianOfDegree := (DerivedArrowOver.cart_isCartesianOfDegree _ _).comp hφ rfl (by simp)
  exact CartesianArrowShift.isZero_pullback_iff_of_cartesian hc

theorem comp_bijective_of_supported (i : Vs ⟶ V) [IsClosedImmersion i] {W : D Λ V} {φW : DerivedArrowOver i 0 (done Λ Vs) W} (hφW : φW.IsPush)
    {Ps : D Λ Vs} [Ps.IsGE 0] [Ps.IsLE 0] (β : DerivedArrowOver (𝟙 Vs) 2 (done Λ Vs) Ps) {S : Set V} {Ss : Set Vs}
    (hS : i.base ⁻¹' S = Ss) (hPs : VanOn Ps Ssᶜ)
    (hβ : ∀ ⦃M : D Λ Vs⦄ (a b : ℤ), M.IsGE a → M.IsLE b → VanOn M Ssᶜ → ∀ (m k : ℤ) (hk : 2 + m = k),
      Function.Bijective fun c : DerivedArrowOver (𝟙 Vs) m Ps M => β.comp c (𝟙 Vs) k (by simp) hk) :
    ∃ (P : D Λ V) (q : DerivedArrowOver (𝟙 V) 2 W P), P.IsGE 0 ∧ P.IsLE 0 ∧ VanOn P Sᶜ ∧
      ∀ ⦃M : D Λ V⦄ (a b : ℤ), M.IsGE a → M.IsLE b → VanOn M Sᶜ → ∀ (m k : ℤ) (hk : 2 + m = k),
        Function.Bijective fun c : DerivedArrowOver (𝟙 V) m P M => q.comp c (𝟙 V) k (by simp) hk := by
  obtain ⟨P, φP, hφP, hge, hle⟩ := exists_push_integral i Ps
  have hφPc : φP.IsCartesianOfDegree := hφP.isCartesianOfDegree_closed
  obtain ⟨q, hq⟩ := (hφW.bij (𝟙 V) i (by simp) 2 2 (by simp) P).2 (β.comp φP i 2 (by simp) (by simp))
  dsimp only at hq
  refine ⟨P, q, hge 0 inferInstance, hle 0 inferInstance, ?_, ?_⟩
  · intro x hx
    by_cases hr : x.pt ∈ Set.range i
    · obtain ⟨v, hv⟩ := hr
      obtain ⟨y, hy, -⟩ := exists_small v
      have h1 : IsZero ((derivedEtalePullback Λ y.x).obj Ps) := hPs y (by rw [hy, ← hS]; exact fun h => hx (by rw [← hv]; exact h))
      exact isZero_of_pt_eq P (y.map i) x (by rw [← hv, ← hy]; rfl) ((isZero_at hφPc y).2 h1)
    · exact hφP.vanOn_closed x hr
  · intro M a b ha hb hM m k hk
    have hMs : VanOn ((derivedEtalePullback Λ i).obj M) Ssᶜ := by
      intro y hy
      have h0 : y.pt ∉ Ss := hy
      rw [← hS] at h0
      exact (isZero_at (DerivedArrowOver.cart_isCartesianOfDegree i M) y).1 (hM (y.map i) h0)
    have hG := hβ a b inferInstance inferInstance hMs m k hk
    have hA1 := hφP.bij (𝟙 V) i (by simp) m m (zero_add m) M
    have hA2 := (DerivedArrowOver.cart_isCartesianOfDegree i M).bij (𝟙 Vs) i (by simp) m m (add_zero m) Ps
    have hB1 := hφW.bij (𝟙 V) i (by simp) k k (zero_add k) M
    let H : DerivedArrowOver i m Ps M → DerivedArrowOver i k (done Λ Vs) M := fun u => β.comp u i k (by simp) hk
    have e2 : (fun c : DerivedArrowOver (𝟙 Vs) k (done Λ Vs) ((derivedEtalePullback Λ i).obj M) => c.comp (DerivedArrowOver.cartesianArrow i M) i k (by simp) (add_zero k)) ∘
        (fun c : DerivedArrowOver (𝟙 Vs) m Ps ((derivedEtalePullback Λ i).obj M) => β.comp c (𝟙 Vs) k (by simp) hk) =
        H ∘ fun c : DerivedArrowOver (𝟙 Vs) m Ps ((derivedEtalePullback Λ i).obj M) => c.comp (DerivedArrowOver.cartesianArrow i M) i m (by simp) (add_zero m) := by
      funext c
      simp only [Function.comp_apply, H]
      rw [DerivedArrowOver.comp_assoc (ef := 𝟙 Vs) (fg := i) (efg := i) (a := k) (b := m) (c := k) β c (DerivedArrowOver.cartesianArrow i M) (by simp)
        (by simp) (by simp) hk (add_zero m) (add_zero k)]
    have hH : Function.Bijective H := by
      have := ((DerivedArrowOver.cart_isCartesianOfDegree i M).bij (𝟙 Vs) i (by simp) k k (add_zero k) (done Λ Vs)).comp hG
      rw [e2] at this
      exact (Function.Bijective.of_comp_iff H hA2).1 this
    have e1 : (fun ψ : DerivedArrowOver (𝟙 V) k W M => φW.comp ψ i k (by simp) (zero_add k)) ∘
        (fun c : DerivedArrowOver (𝟙 V) m P M => q.comp c (𝟙 V) k (by simp) hk) =
        H ∘ fun ψ : DerivedArrowOver (𝟙 V) m P M => φP.comp ψ i m (by simp) (zero_add m) := by
      funext ψ
      simp only [Function.comp_apply, H]
      rw [← DerivedArrowOver.comp_assoc (ef := i) (fg := 𝟙 V) (efg := i) (a := 2) (b := k) (c := k) φW q ψ (by simp) (by simp)
        (by simp) (by simp) hk hk, hq,
        DerivedArrowOver.comp_assoc (ef := i) (fg := i) (efg := i) (a := 2) (b := m) (c := k) β φP ψ (by simp) (by simp) (by simp)
        (by simp) (by simp) hk]
    have := hH.comp hA1
    rw [← e1] at this
    exact (Function.Bijective.of_comp_iff' hB1 _).1 this

end SupportedArrowBijection
end NearbyCycles
end
end
