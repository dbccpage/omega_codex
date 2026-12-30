import Mathlib
import Gln.Reciprocity.RegularWeight.Statements.EndStatements.GlobalReciprocity
import Gln.Reciprocity.RegularWeight.Statements.Reciprocity.IndependentFormulation
import Mathlib.LinearAlgebra.Matrix.Charpoly.Univ
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Instances.Matrix
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.Statement
section
namespace RegularReciprocity
namespace SatakeBaseChange

theorem exists_finset_enumeration_multiset {α : Type*} (s : Multiset α) (a0 : α) : ∃ (t : Finset ℕ) (c : ℕ → α),
    (∀ (M : Type*) [AddCommMonoid M] (f : α → M), ∑ i ∈ t, f (c i) = (s.map f).sum) ∧ ∀ i ∈ t, c i ∈ s := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨∅, fun _ => a0, fun M _ f => by simp, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | cons a s ih =>
    obtain ⟨t, c, h1, h2⟩ := ih
    set N := t.sup id + 1 with hN
    have hNt : N ∉ t := fun h => by
      have := Finset.le_sup (f := id) h
      simp only [id] at this
      omega
    refine ⟨insert N t, fun i => if i = N then a else c i, fun M _ f => ?_, fun i hi => ?_⟩
    · rw [Finset.sum_insert hNt, Multiset.map_cons, Multiset.sum_cons, ← h1 M f]
      simp only [if_true]
      congr 1
      exact Finset.sum_congr rfl fun i hi => by simp only [if_neg (show i ≠ N from fun e => hNt (e ▸ hi))]
    · rcases Finset.mem_insert.1 hi with rfl | hi
      · simp
      · simp only [if_neg (show i ≠ N from fun e => hNt (e ▸ hi))]
        exact Multiset.mem_cons_of_mem (h2 i hi)

end SatakeBaseChange
end RegularReciprocity
end
section
open scoped NumberField Polynomial Matrix
open Polynomial NumberField IsDedekindDomain DworkFamily.St
noncomputable section
namespace RegularReciprocity.ReciprocityStatementComparison
variable {p n : ℕ} [Fact p.Prime]

theorem ext_emb (F : Fld) (τ : F →+* Ql p) : ∃ j : Qb →+* Ql p, j.comp (algebraMap F Qb) = τ := by
  letI : Algebra F (Ql p) := τ.toAlgebra
  haveI : Algebra.IsAlgebraic F Qb := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  refine ⟨(IsAlgClosed.lift (M := Ql p) (R := F) (S := Qb)).toRingHom, ?_⟩
  ext x
  exact (IsAlgClosed.lift (M := Ql p) (R := F) (S := Qb)).commutes x

theorem q_pos {F : Fld} [NumberField F] (v : RamanujanSelberg.Pl F) : 0 < RamanujanSelberg.q v := by
  unfold RamanujanSelberg.q
  have : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  exact_mod_cast Nat.pos_of_ne_zero this

theorem coef_eq (q : ℝ) (hq : 0 < q) (e : ℤ) (hn : 1 ≤ n) (z : ℂ) :
    (Real.sqrt q : ℂ) ^ ((n : ℤ) - 1 - e) * z =
      (Real.sqrt q : ℂ) ^ (n - 1) * (z * ((q ^ (-((e : ℝ) / 2)) : ℝ) : ℂ)) := by
  have ht : 0 < Real.sqrt q := Real.sqrt_pos.2 hq
  have h1 : (q ^ (-((e : ℝ) / 2)) : ℝ) = Real.sqrt q ^ (-e) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_mul hq.le]
    congr 1; push_cast; ring
  have hT : (Real.sqrt q : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  rw [h1, Complex.ofReal_zpow]
  have h2 : ((n : ℤ) - 1 - e) = ((n - 1 : ℕ) : ℤ) + (-e) := by
    rw [Nat.cast_sub hn]; push_cast; ring
  rw [h2, zpow_add₀ hT, zpow_natCast]; ring

theorem hecke_eq {F : Fld} [NumberField F] (v : RamanujanSelberg.Pl F) (e : ℤ) (hn : 1 ≤ n) (a : Multiset ℂ) :
    St.heckePoly ((n : ℤ) - 1 - e) v a = (a.map fun z => X - C ((Real.sqrt (RamanujanSelberg.q v) : ℂ) ^ (n - 1) *
      (z * (RamanujanSelberg.q v ^ (-((e : ℝ) / 2)) : ℝ)))).prod := by
  unfold St.heckePoly
  congr 1; apply Multiset.map_congr rfl; intro z _
  rw [coef_eq _ (q_pos v) e hn]

def toAut {F : Fld} [NumberField F] (φ : RamanujanSelberg.G F n → ℂ) (h : RamanujanSelberg.IsCuspForm φ) (e : ℤ) : RegularReciprocityRestated.Aut F n :=
  ⟨φ, h, (e : ℝ) / 2⟩

theorem match_iff {F : Fld} [NumberField F] (ι : Ql p ≃+* ℂ) (φ : RamanujanSelberg.G F n → ℂ) (h : RamanujanSelberg.IsCuspForm φ) (e : ℤ)
    (hn : 1 ≤ n) (ρ : Rep p n) (P : Ideal Zb) (v : RamanujanSelberg.Pl F) (a : Multiset ℂ) :
    St.MatchAt ι e ρ P v a ↔ RegularReciprocityRestated.Match ι ρ (toAut φ h e) P v a := by
  unfold St.MatchAt RegularReciprocityRestated.Match toAut
  simp only
  rw [← hecke_eq v e hn]
  refine forall_congr' fun f => imp_congr_right fun _ => ?_
  constructor
  · intro h'; rw [h', Polynomial.map_map]
    have : ι.toRingHom.comp ι.symm.toRingHom = RingHom.id ℂ := by ext x; simp
    rw [this, Polynomial.map_id]
  · intro h'
    have := congrArg (Polynomial.map ι.symm.toRingHom) h'
    rw [Polynomial.map_map] at this
    have h3 : ι.symm.toRingHom.comp ι.toRingHom = RingHom.id (Ql p) := by ext x; simp
    rw [h3, Polynomial.map_id] at this; exact this

theorem attached_iff_attached_toAut {F : Fld} [NumberField F] (ι : Ql p ≃+* ℂ) (φ : RamanujanSelberg.G F n → ℂ) (h : RamanujanSelberg.IsCuspForm φ) (e : ℤ)
    (hn : 1 ≤ n) (ρ : Rep p n) : St.AttachedAlmostEverywhere ι φ e ρ ↔ RegularReciprocityRestated.Attached ι ρ (toAut φ h e) := by
  unfold St.AttachedAlmostEverywhere RegularReciprocityRestated.Attached
  simp only [match_iff ι φ h e hn]
  rfl

end RegularReciprocity.ReciprocityStatementComparison
end
end
section
open Polynomial
noncomputable section
namespace RegularReciprocity
namespace NilpotentOfCharpoly
theorem charpoly_coeff_eq_eval_univ₂ {K : Type} [CommRing K] {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (i : ℕ) :
    M.charpoly.coeff i = MvPolynomial.eval (fun ij : Fin n × Fin n => M ij.1 ij.2)
      (MvPolynomial.map (Int.castRingHom K) ((Matrix.charpoly.univ ℤ (Fin n)).coeff i)) := by
  rw [MvPolynomial.eval_map, ← MvPolynomial.coe_eval₂Hom, Matrix.charpoly.univ_coeff_eval₂Hom]
  rfl
theorem continuousOn_charpoly_coeff {K : Type} [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] {X : Type} [TopologicalSpace X]
    {n : ℕ} {f : X → Matrix (Fin n) (Fin n) K} {s : Set X} (h : ContinuousOn f s) (i : ℕ) :
    ContinuousOn (fun x => (f x).charpoly.coeff i) s := by
  rw [show (fun x => (f x).charpoly.coeff i) = fun x => _ from funext fun x => charpoly_coeff_eq_eval_univ₂ (f x) i]
  refine (MvPolynomial.continuous_eval _).comp_continuousOn ?_
  refine continuousOn_pi.2 fun ij => ?_
  exact (continuous_apply ij.2).comp_continuousOn ((continuous_apply ij.1).comp_continuousOn h)
theorem isNilpotent_sub_one_of_charpoly_eq {K : Type} [Field K] {n : ℕ} {M M' : Matrix (Fin n) (Fin n) K} (e : M.charpoly = M'.charpoly)
    (h : IsNilpotent (M' - 1)) : IsNilpotent (M - 1) := by
  have s : ∀ A : Matrix (Fin n) (Fin n) K, (A - 1).charpoly = A.charpoly.comp (X + C 1) := fun A => by
    rw [← Matrix.charpoly_sub_scalar]; simp
  have e1 : (M - 1).charpoly = (M' - 1).charpoly := by rw [s, s, e]
  have h2 := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent h
  rw [isNilpotent_iff_eq_zero, sub_eq_zero, Fintype.card_fin] at h2
  refine ⟨n, ?_⟩
  have ch := Matrix.aeval_self_charpoly (M - 1)
  rwa [e1, h2, map_pow, aeval_X] at ch
end NilpotentOfCharpoly
end RegularReciprocity
end
end
section
open scoped NumberField Pointwise
open DworkFamily.St NumberField
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.SplitDegreeOnePrimes

theorem exists_anti (L : Fld) [NumberField L] [IsCMField L] :
    ∃ y : Zb, y ≠ 0 ∧ ∃ hy : (y : Qb) ∈ L, ((IsCMField.complexConj L ⟨(y : Qb), hy⟩ : L) : Qb) = -(y : Qb) := by
  have hne := IsCMField.complexConj_ne_one L
  obtain ⟨x, hx⟩ : ∃ x : L, IsCMField.complexConj L x ≠ x := by
    by_contra h
    push Not at h
    exact hne (AlgEquiv.ext h)
  set z : L := x - IsCMField.complexConj L x with hz
  have hz0 : z ≠ 0 := sub_ne_zero.2 (Ne.symm hx)
  have hcz : IsCMField.complexConj L z = -z := by
    rw [hz, map_sub, IsCMField.complexConj_apply_apply]; ring
  obtain ⟨d, hd, hint⟩ := exists_integral_multiples ℤ ℚ (L := L) {z}
  have hi : IsIntegral ℤ (d • z) := hint z (Finset.mem_singleton_self z)
  have hi' : IsIntegral ℤ (((d • z : L)) : Qb) := hi.algebraMap
  refine ⟨⟨_, hi'⟩, ?_, (d • z : L).2, ?_⟩
  · intro h
    have h1 : (((d • z : L)) : Qb) = 0 := congrArg Subtype.val h
    have h2 : (d • z : L) = 0 := by exact_mod_cast h1
    rcases smul_eq_zero.1 h2 with h3 | h3
    · exact hd h3
    · exact hz0 h3
  · show ((IsCMField.complexConj L (d • z) : L) : Qb) = -(((d • z : L)) : Qb)
    rw [map_zsmul, hcz, smul_neg]; rfl

theorem exists_nat_dvd (y : Zb) (hy : y ≠ 0) : ∃ m : ℕ, m ≠ 0 ∧ ∃ w : Zb, (m : Zb) = y * w := by
  have hint : IsIntegral ℤ (y : Qb) := y.2
  have hy' : (y : Qb) ≠ 0 := fun h => hy (Subtype.ext h)
  set p := minpoly ℤ (y : Qb) with hp
  have hc : p.coeff 0 ≠ 0 := by
    have h1 := minpoly.coeff_zero_ne_zero (A := ℚ) hint.tower_top hy'
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint, Polynomial.coeff_map] at h1
    intro h; apply h1; rw [← hp, h]; simp
  obtain ⟨q, hq⟩ := (Polynomial.X_dvd_sub_C (p := p))
  have ha : Polynomial.aeval y p = 0 := by
    apply FaithfulSMul.algebraMap_injective Zb Qb
    rw [map_zero, ← Polynomial.aeval_algebraMap_apply]
    exact minpoly.aeval ℤ _
  have hpq : p = Polynomial.X * q + Polynomial.C (p.coeff 0) := by rw [← hq]; ring
  have he : (p.coeff 0 : Zb) = y * (-(Polynomial.aeval y q)) := by
    have := ha; rw [hpq] at this
    simp only [map_add, map_mul, Polynomial.aeval_X, eq_intCast, map_intCast] at this
    linear_combination this
  refine ⟨(p.coeff 0).natAbs, Int.natAbs_ne_zero.2 hc, ?_⟩
  have hcast : (((p.coeff 0).natAbs : ℕ) : Zb) = ((((p.coeff 0).natAbs : ℤ)) : Zb) := (Int.cast_natCast _).symm
  rcases Int.natAbs_eq (p.coeff 0) with h | h
  · exact ⟨-(Polynomial.aeval y q), by rw [hcast, ← h, he]⟩
  · refine ⟨Polynomial.aeval y q, ?_⟩
    have h' : ((p.coeff 0).natAbs : ℤ) = -(p.coeff 0) := by omega
    rw [hcast, h', Int.cast_neg, he]; ring

theorem exists_prime_mem (P : Ideal Zb) [P.IsPrime] (m : ℕ) (hm : m ≠ 0) (h : (m : Zb) ∈ P) :
    ∃ p ∈ m.primeFactors, (p : Zb) ∈ P := by
  rw [← Nat.prod_factorization_pow_eq_self hm, Finsupp.prod, Nat.cast_prod,
    Ideal.IsPrime.prod_mem_iff] at h
  obtain ⟨p, hp, hmem⟩ := h
  rw [Nat.cast_pow] at hmem
  exact ⟨p, by simpa using hp, Ideal.IsPrime.mem_of_pow_mem inferInstance _ hmem⟩

end RegularReciprocity.SplitDegreeOnePrimes
end
end
section
open scoped NumberField Pointwise Polynomial
open DworkFamily.St NumberField Polynomial
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.SplitDegreeOnePrimes

theorem smul_bot (s : AbsGaloisRat) (a : 𝓞 (⊥ : Fld)) :
    s • (algebraMap (𝓞 (⊥ : Fld)) Zb a) = algebraMap (𝓞 (⊥ : Fld)) Zb a := by
  apply Subtype.ext
  show s ((a : (⊥ : Fld)) : Qb) = ((a : (⊥ : Fld)) : Qb)
  obtain ⟨r, hr⟩ := IntermediateField.mem_bot.1 (a : (⊥ : Fld)).2
  rw [← hr]; exact s.commutes r

theorem cong_bot (P : Ideal Zb) (hP : P.IsMaximal) (f : AbsGaloisRat) (hf : IsFrob ⊥ P f) (y : Zb) (hy : f • y = y) :
    ∃ a : 𝓞 (⊥ : Fld), y - algebraMap (𝓞 (⊥ : Fld)) Zb a ∈ P := by
  classical
  have : P.IsPrime := hP.isPrime
  let : Field (Zb ⧸ P) := Ideal.Quotient.field P
  set q := qN ⊥ P with hq
  have hfr := hf.2
  have hroot : ∀ x : Zb, f • x = x → (Ideal.Quotient.mk P x) ^ q - Ideal.Quotient.mk P x = 0 := by
    intro x hx
    have h := hfr x
    rw [hx] at h
    rw [← map_pow, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    have := P.neg_mem h
    simpa using this
  have hq0 : q ≠ 0 := by
    intro h0
    have h := hfr 0
    rw [smul_zero, ← hq, h0, pow_zero, zero_sub] at h
    exact hP.ne_top (Ideal.eq_top_of_isUnit_mem _ (P.neg_mem_iff.1 h) isUnit_one)
  have hfin : Finite (𝓞 (⊥ : Fld) ⧸ P.under (𝓞 (⊥ : Fld))) := Nat.finite_of_card_ne_zero hq0
  have : (P.under (𝓞 (⊥ : Fld))).IsPrime := Ideal.IsPrime.under _ P
  have : Nontrivial (𝓞 (⊥ : Fld) ⧸ P.under (𝓞 (⊥ : Fld))) := Ideal.Quotient.nontrivial_iff.2 Ideal.IsPrime.ne_top'
  have hq1 : 1 < q := Finite.one_lt_card
  let := Fintype.ofFinite (𝓞 (⊥ : Fld) ⧸ P.under (𝓞 (⊥ : Fld)))
  let Q := Ideal.quotientMap P (algebraMap (𝓞 (⊥ : Fld)) Zb) le_rfl
  have hQ : Function.Injective Q := Ideal.quotientMap_injective
  let T : Finset (Zb ⧸ P) := Finset.univ.image Q
  have hT : T.card = q := by
    rw [Finset.card_image_of_injective _ hQ, Finset.card_univ, hq, qN, Nat.card_eq_fintype_card]
  have hTr : ∀ t ∈ T, t ^ q - t = 0 := by
    intro t ht
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective u
    exact hroot _ (smul_bot f a)
  by_contra hne
  push Not at hne
  have hyT : Ideal.Quotient.mk P y ∉ T := by
    intro h
    obtain ⟨u, -, hu⟩ := Finset.mem_image.1 h
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective u
    exact hne a (Ideal.Quotient.eq.1 hu.symm)
  have hp0 : (X ^ q - X : (Zb ⧸ P)[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero _ hq1
  have hsub : (insert (Ideal.Quotient.mk P y) T).val ⊆ (X ^ q - X : (Zb ⧸ P)[X]).roots := by
    intro t ht
    rw [Polynomial.mem_roots hp0, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
    rcases Finset.mem_insert.1 ht with h | h
    · rw [h]; exact hroot y hy
    · exact hTr t h
  have hc := Polynomial.card_le_degree_of_subset_roots hsub
  rw [Finset.card_insert_of_notMem hyT, hT, FiniteField.X_pow_card_sub_X_natDegree_eq _ hq1] at hc
  omega

theorem split_main (L : Fld) (hL : ∃ _ : NumberField L, IsCMField L) : ∃ B1 : Finset ℕ,
    ∀ (P : Ideal Zb) (f : AbsGaloisRat), P.IsMaximal → Off B1 P → IsFrob ⊥ P f → f ∈ Gal L →
      ∀ (_ : NumberField L) (_ : IsCMField L), IsSplitInCMField L P := by
  obtain ⟨hN, hC⟩ := hL
  obtain ⟨y, hy0, hyL, hcy⟩ := exists_anti L
  obtain ⟨m, hm, w, hw⟩ := exists_nat_dvd y hy0
  refine ⟨insert 2 m.primeFactors, ?_⟩
  intro P f hP hoff hf hfL _ _ s hs hsc
  have hPp : P.IsPrime := hP.isPrime
  have hfy : f • y = y := Subtype.ext ((IntermediateField.mem_fixingSubgroup_iff L f).1 hfL _ hyL)
  obtain ⟨a, ha⟩ := cong_bot P hP f hf y hfy
  have hsy : s • y = -y := Subtype.ext ((hsc ⟨_, hyL⟩).trans hcy)
  have h1 : s • (y - algebraMap (𝓞 (⊥ : Fld)) Zb a) ∈ P := by
    have hsP : s • P = P := hs
    rw [← hsP]; exact Ideal.smul_mem_pointwise_smul _ _ _ ha
  rw [smul_sub, hsy, smul_bot] at h1
  have h2 : (2 : Zb) * y ∈ P := by
    have h3 := P.sub_mem ha h1
    convert h3 using 1; ring
  rcases hPp.mem_or_mem h2 with h | h
  · exact hoff 2 (Finset.mem_insert_self _ _) Nat.prime_two (by exact_mod_cast h)
  · have hmP : (m : Zb) ∈ P := by rw [hw]; exact P.mul_mem_right w h
    obtain ⟨p, hp, hpP⟩ := exists_prime_mem P m hm hmP
    exact hoff p (Finset.mem_insert_of_mem hp) (Nat.prime_of_mem_primeFactors hp) hpP

end RegularReciprocity.SplitDegreeOnePrimes
end
end
