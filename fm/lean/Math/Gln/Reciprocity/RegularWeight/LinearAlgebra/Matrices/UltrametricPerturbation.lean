import Mathlib
import Gln.ForMathlib.Compatibility.ShortNames
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.RingTheory.PowerSeries.Derivative
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.TorsionFields
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.TransportToPlaces
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.PointMapAdditivity
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Topology.MetricSpace.Contracting
section

open scoped BigOperators

namespace ReciprocityAssembly.A.BlockRestrictionDetPerturbation.UltrametricDetPerturbation
variable {K : Type} [NormedField K] [IsUltrametricDist K]

theorem norm_b_le {a b : K} {ε : ℝ} (e1 : ε < 1) (ha : ‖a‖ ≤ 1) (hb : ‖b - a‖ ≤ ε) : ‖b‖ ≤ 1 := by
  have h := IsUltrametricDist.norm_add_le_max (b - a) a
  rw [sub_add_cancel] at h
  exact h.trans (max_le (hb.trans e1.le) ha)

theorem prod_close {ι : Type} (s : Finset ι) (a b : ι → K) (ε : ℝ) (e0 : 0 ≤ ε) (e1 : ε < 1)
    (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, ‖b i - a i‖ ≤ ε) : ‖∏ i ∈ s, b i - ∏ i ∈ s, a i‖ ≤ ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using e0
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    have hbj : ‖b j‖ ≤ 1 := norm_b_le e1 (ha j) (hb j)
    have hpa : ‖∏ i ∈ s, a i‖ ≤ 1 := by
      rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => ha i)
    have e : b j * ∏ i ∈ s, b i - a j * ∏ i ∈ s, a i =
        b j * (∏ i ∈ s, b i - ∏ i ∈ s, a i) + (b j - a j) * ∏ i ∈ s, a i := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hbj).trans ih
    · rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hpa).trans (hb j)

theorem sum_le {ι : Type} (s : Finset ι) (f : ι → K) (ε : ℝ) (e0 : 0 ≤ ε) (h : ∀ i, ‖f i‖ ≤ ε) :
    ‖∑ i ∈ s, f i‖ ≤ ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using e0
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h j) ih)

theorem det_close {ι : Type} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι K) (ε : ℝ)
    (e0 : 0 ≤ ε) (e1 : ε < 1) (hA : ∀ i j, ‖A i j‖ ≤ 1) (hB : ∀ i j, ‖B i j - A i j‖ ≤ ε) :
    ‖B.det - A.det‖ ≤ ε := by
  rw [Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
  refine sum_le _ _ ε e0 fun σ => ?_
  rw [← smul_sub]
  have hp := prod_close Finset.univ (fun i => A (σ i) i) (fun i => B (σ i) i) ε e0 e1
    (fun i => hA _ _) (fun i => hB _ _)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · rw [h, one_smul]; exact hp
  · rw [h, Units.neg_smul, one_smul, norm_neg]; exact hp

end ReciprocityAssembly.A.BlockRestrictionDetPerturbation.UltrametricDetPerturbation
end
section

open scoped Matrix

namespace DeRhamReciprocity.N.CurveWithPrescribedPoles.RankTwoDualAdjugate

def quarterTurnMatrix₂ (K : Type) [Field K] : Matrix (Fin 2) (Fin 2) K := !![0, 1; -1, 0]
def quarterTurnMatrixInv (K : Type) [Field K] : Matrix (Fin 2) (Fin 2) K := !![0, -1; 1, 0]

def quarterTurnGL (K : Type) [Field K] : GL (Fin 2) K :=
  ⟨quarterTurnMatrix₂ K, quarterTurnMatrixInv K, by ext i j; fin_cases i <;> fin_cases j <;> simp [quarterTurnMatrix₂, quarterTurnMatrixInv, Matrix.mul_apply],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [quarterTurnMatrix₂, quarterTurnMatrixInv, Matrix.mul_apply]⟩

theorem quarterTurnGL_val (K : Type) [Field K] : (quarterTurnGL K).val = quarterTurnMatrix₂ K := rfl
theorem quarterTurnGL_inv_val (K : Type) [Field K] : (quarterTurnGL K)⁻¹.val = quarterTurnMatrixInv K := rfl

theorem dual_eq {K : Type} [Field K] (A : GL (Fin 2) K) (e : K) (hd : A.val.det * e = 1) :
    (A⁻¹).valᵀ = e • (quarterTurnMatrix₂ K * A.val * quarterTurnMatrixInv K) := by
  have hne : A.val.det ≠ 0 := by intro h; rw [h, zero_mul] at hd; exact zero_ne_one hd
  have he : e = A.val.det⁻¹ := by field_simp; linear_combination hd
  rw [Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv', he]
  ext i j
  simp only [Matrix.smul_apply, Matrix.transpose_apply, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two, quarterTurnMatrix₂, quarterTurnMatrixInv] <;> ring

theorem multiset_eq_zero_one_of_card_two_of_symm (M : Multiset ℤ) (hc : M.card = 2) (hb : ∀ a ∈ M, 0 ≤ a ∧ a ≤ 1)
    (hs : ∀ i : ℤ, (M.map fun a => -a).count i = M.count (i + 1)) : M = {0, 1} := by
  obtain ⟨a, b, rfl⟩ : ∃ a b, M = {a, b} := by
    rcases Multiset.card_eq_two.mp hc with ⟨a, b, h⟩; exact ⟨a, b, h⟩
  have ha := hb a (by simp)
  have hb' := hb b (by simp)
  have h0 := hs 0
  have h1 := hs (-1)
  have hab : (a = 0 ∨ a = 1) ∧ (b = 0 ∨ b = 1) := by omega
  rcases hab with ⟨rfl | rfl, rfl | rfl⟩ <;> simp_all [Multiset.count_cons] <;> decide

end DeRhamReciprocity.N.CurveWithPrescribedPoles.RankTwoDualAdjugate
end
section

open IsDedekindDomain

namespace DeRhamReciprocity.N.CurveWithPrescribedPoles.PrimePowerChineseRemainder

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

theorem fin_N {N : R} (hN : N ≠ 0) : {v : HeightOneSpectrum R | N ∈ v.asIdeal}.Finite := by
  refine (Ideal.finite_factors (I := Ideal.span {N})
    (by rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact hN)).subset fun v hv => ?_
  simp only [Set.mem_setOf_eq] at hv ⊢
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]; exact hv

theorem pow_le {N : R} (hN : N ≠ 0) (S : Finset (HeightOneSpectrum R))
    (hS : ∀ v : HeightOneSpectrum R, N ∈ v.asIdeal → v ∈ S) :
    ∃ k, (∏ v ∈ S, v.asIdeal) ^ k ≤ Ideal.span {N} := by
  apply Ideal.exists_pow_le_of_le_radical_of_fg _ (IsNoetherian.noetherian _)
  rw [Ideal.radical_eq_sInf]
  refine le_sInf fun J ⟨hJ, hp⟩ => ?_
  have hN' : N ∈ J := hJ (Ideal.mem_span_singleton_self N)
  have hne : J ≠ ⊥ := fun h => hN (by rw [h] at hN'; exact (Submodule.mem_bot R).1 hN')
  let v : HeightOneSpectrum R := ⟨J, hp, hne⟩
  exact Ideal.prod_le_inf.trans (Finset.inf_le (f := fun w : HeightOneSpectrum R => w.asIdeal) (hS v hN'))

theorem not_mem_of {v : HeightOneSpectrum R} {y : R} (h : y - 1 ∈ v.asIdeal) : y ∉ v.asIdeal := fun hy =>
  v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using v.asIdeal.sub_mem hy h))

theorem exists_chineseRemainder_element (N c : R) (hN : N ≠ 0) (u : HeightOneSpectrum R → Prop) [DecidablePred u]
    (T : Finset (HeightOneSpectrum R)) (hT : ∀ v ∈ T, N ∉ v.asIdeal) :
    ∃ y s t : R, (∀ v : HeightOneSpectrum R, N ∈ v.asIdeal → u v → y ∉ v.asIdeal) ∧
      (∀ v : HeightOneSpectrum R, N ∈ v.asIdeal → ¬ u v → s ∉ v.asIdeal) ∧ s * y = N * t ∧
      ∀ v ∈ T, y - c ∈ v.asIdeal := by
  classical
  set S := (fin_N hN).toFinset
  have hS : ∀ v, v ∈ S ↔ N ∈ v.asIdeal := fun v => by simp [S]
  obtain ⟨k, hk⟩ := pow_le hN S (fun v h => (hS v).2 h)
  have hcop : ∀ (A : Finset (HeightOneSpectrum R)), ∀ v ∈ A, ∀ w ∈ A, v ≠ w → v.asIdeal ≠ w.asIdeal :=
    fun _ v _ w _ h e => h (HeightOneSpectrum.ext e)
  obtain ⟨y, hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := S ∪ T)
    (fun v : HeightOneSpectrum R => v.asIdeal) (fun v => if v ∈ T then 1 else if u v then 1 else k)
    (fun v _ => v.prime) (hcop _) (fun v => if v.1 ∈ T then c else if u v.1 then 1 else 0)
  obtain ⟨s, hs⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := S)
    (fun v : HeightOneSpectrum R => v.asIdeal) (fun v => if u v then k else 1)
    (fun v _ => v.prime) (hcop _) (fun v => if u v.1 then 0 else 1)
  have nT : ∀ v, N ∈ v.asIdeal → v ∉ T := fun v h hv => hT v hv h
  have hv' : ∀ v ∈ S, s * y ∈ v.asIdeal ^ k := fun v hv => by
    have hNv := (hS v).1 hv
    by_cases huv : u v
    · have := hs v hv
      simp only [huv, if_true, sub_zero] at this
      exact Ideal.mul_mem_right _ _ this
    · have := hy v (Finset.mem_union_left _ hv)
      simp only [nT v hNv, huv, if_false, sub_zero] at this
      exact Ideal.mul_mem_left _ _ this
  have hsy : s * y ∈ Ideal.span {N} := by
    apply hk
    rw [← Finset.prod_pow]
    have e := HeightOneSpectrum.inf_pow_eq_prod S (fun _ => k) id (fun v _ w _ h => h)
    simp only [id] at e
    rw [← e]
    have : Ideal.span {s * y} ≤ S.inf fun v => v.asIdeal ^ k :=
      Finset.le_inf fun v hv => (Ideal.span_singleton_le_iff_mem _).2 (hv' v hv)
    exact (Ideal.span_singleton_le_iff_mem _).1 this
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 hsy
  refine ⟨y, s, t, fun v hN hu => not_mem_of ?_, fun v hN hu => not_mem_of ?_, by rw [← ht, mul_comm],
    fun v hv => ?_⟩
  · have := hy v (Finset.mem_union_left _ ((hS v).2 hN))
    simpa [nT v hN, hu] using this
  · have := hs v ((hS v).2 hN)
    simpa [hu] using this
  · have := hy v (Finset.mem_union_right _ hv)
    simpa [hv] using this

end DeRhamReciprocity.N.CurveWithPrescribedPoles.PrimePowerChineseRemainder
end
section

open LaurentPolynomial

namespace DeRhamReciprocity.N.LabelledPlaceCharacter

def smM (s t : Multiset ℤ) : Multiset ℤ := s.bind fun a => t.map (a + ·)

def blockWeightMultiset (β : Multiset ℕ) : Multiset ℤ :=
  β.bind fun b => (Multiset.range b).map fun i : ℕ => (b : ℤ) - 1 - 2 * i

def sumsetListProd (l : List (Multiset ℤ)) : Multiset ℤ := l.foldr smM {0}

def labelledPlaceWeights (s : ℕ) (t : Option (Fin s)) : Multiset ℤ :=
  sumsetListProd (List.ofFn fun t' : Fin s => if t = some t' then blockWeightMultiset {t'.val + 2} else Multiset.replicate (t'.val + 2) 0)

noncomputable def chH : Multiset ℤ →+ LaurentPolynomial ℤ where
  toFun m := (m.map fun z => T z).sum
  map_zero' := by simp
  map_add' a b := by simp [Multiset.map_add]

theorem multisetCharacter_apply (m : Multiset ℤ) : chH m = (m.map fun z => T z).sum := rfl

theorem multisetCharacter_cons (a : ℤ) (m : Multiset ℤ) : chH (a ::ₘ m) = T a + chH m := by
  simp [multisetCharacter_apply]

theorem multisetCharacter_coeff (m : Multiset ℤ) (z : ℤ) : (chH m).coeff z = (m.count z : ℤ) := by
  induction m using Multiset.induction_on with
  | empty => simp [multisetCharacter_apply]
  | cons a m ih =>
    rw [multisetCharacter_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih, Multiset.count_cons]
    have hT : (T a : LaurentPolynomial ℤ).coeff = Finsupp.single a 1 := rfl
    rw [hT, Finsupp.single_apply]
    by_cases h : z = a
    · subst h; simp; ring
    · have h' : a ≠ z := Ne.symm h
      simp [h, h']

theorem multisetCharacter_injective : Function.Injective chH := by
  intro a b h
  ext z
  have := congrArg (fun x => AddMonoidAlgebra.coeff x z) h
  simp only [multisetCharacter_coeff] at this
  exact_mod_cast this

theorem multisetCharacter_map_add (x : ℤ) (b : Multiset ℤ) : chH (b.map (x + ·)) = T x * chH b := by
  induction b using Multiset.induction_on with
  | empty => simp
  | cons y b ih => rw [Multiset.map_cons, multisetCharacter_cons, multisetCharacter_cons, ih, T_add, mul_add]

theorem multisetCharacter_sumset (a b : Multiset ℤ) : chH (smM a b) = chH a * chH b := by
  induction a using Multiset.induction_on with
  | empty => simp [smM]
  | cons x a ih =>
    have e : smM (x ::ₘ a) b = b.map (x + ·) + smM a b := by simp [smM, Multiset.cons_bind]
    rw [e, map_add, ih, multisetCharacter_map_add, multisetCharacter_cons, add_mul]

theorem multisetCharacter_replicate_zero (k : ℕ) : chH (Multiset.replicate k 0) = (k : LaurentPolynomial ℤ) := by
  simp [multisetCharacter_apply, Multiset.map_replicate, T_zero]

theorem chH_sumsetListProd (l : List (Multiset ℤ)) : chH (sumsetListProd l) = (l.map chH).prod := by
  induction l with
  | nil => simp [sumsetListProd, multisetCharacter_apply, T_zero]
  | cons a l ih =>
    have e : sumsetListProd (a :: l) = smM a (sumsetListProd l) := rfl
    rw [e, multisetCharacter_sumset, ih, List.map_cons, List.prod_cons]

theorem wtsL_multiset_add (β β' : Multiset ℕ) : blockWeightMultiset (β + β') = blockWeightMultiset β + blockWeightMultiset β' := by
  simp [blockWeightMultiset]

theorem wtsL_singleton_succ (k : ℕ) : blockWeightMultiset {k + 1} = (-(k : ℤ)) ::ₘ (blockWeightMultiset {k}).map (1 + ·) := by
  simp only [blockWeightMultiset, Multiset.singleton_bind, Multiset.range_succ, Multiset.map_cons, Multiset.map_map]
  congr 1
  · push_cast; ring
  · refine Multiset.map_congr rfl fun i _ => ?_
    simp only [Function.comp]; push_cast; ring

noncomputable def chS (k : ℕ) : LaurentPolynomial ℤ := chH (blockWeightMultiset {k})

theorem symPowerCharacter_zero : chS 0 = 0 := by simp [chS, blockWeightMultiset]

theorem symPowerCharacter_succ (k : ℕ) : chS (k + 1) = T (-(k : ℤ)) + T 1 * chS k := by
  rw [chS, wtsL_singleton_succ, multisetCharacter_cons, multisetCharacter_map_add]; rfl

theorem symPowerCharacter_one : chS 1 = 1 := by rw [symPowerCharacter_succ, symPowerCharacter_zero]; simp [T_zero]

noncomputable def labelledPlaceCharacter₂ (s : ℕ) (t : Option (Fin s)) : LaurentPolynomial ℤ :=
  ∏ t' : Fin s, if t = some t' then chS (t'.val + 2) else (((t'.val + 2 : ℕ)) : LaurentPolynomial ℤ)

theorem chH_labelledPlaceWeights (s : ℕ) (t : Option (Fin s)) : chH (labelledPlaceWeights s t) = labelledPlaceCharacter₂ s t := by
  rw [labelledPlaceWeights, chH_sumsetListProd, List.map_ofFn, List.prod_ofFn, labelledPlaceCharacter₂]
  refine Finset.prod_congr rfl fun t' _ => ?_
  simp only [Function.comp]
  split_ifs
  · rfl
  · exact multisetCharacter_replicate_zero _

end DeRhamReciprocity.N.LabelledPlaceCharacter
end
section

open LaurentPolynomial

namespace DeRhamReciprocity.N.SymPowerCharacterIdentities
open DeRhamReciprocity.N.LabelledPlaceCharacter

noncomputable def chT (k : ℕ) : LaurentPolynomial ℤ := ∑ i ∈ Finset.range k, ((k - i : ℕ) : LaurentPolynomial ℤ) * chS i

noncomputable def chU (k : ℕ) : LaurentPolynomial ℤ := ∑ i ∈ Finset.range (k + 1), chS i

theorem symPowerCharacter_two : chS 2 = T (-1) + T 1 := by
  rw [symPowerCharacter_succ, symPowerCharacter_one]; simp

theorem symPowerCharacter_two_mul_succ (k : ℕ) : chS 2 * chS (k + 1) = chS (k + 2) + chS k := by
  have h1 := symPowerCharacter_succ (k + 1)
  have h2 := symPowerCharacter_succ k
  have e1 : (T (-1) : LaurentPolynomial ℤ) * T (-(k : ℤ)) = T (-((k + 1 : ℕ) : ℤ)) := by
    rw [← T_add]; congr 1; push_cast; ring
  have e2 : (T (-1) : LaurentPolynomial ℤ) * T 1 = 1 := by rw [← T_add]; simp [T_zero]
  rw [symPowerCharacter_two, h1, h2]
  linear_combination chS k * e2 + e1

theorem two_sub_two_mul_symPowerCharacterSum (k : ℕ) : (chS 2 - 2) * chU k = chS (k + 1) - chS k - 1 := by
  induction k with
  | zero => simp [chU, symPowerCharacter_zero, symPowerCharacter_one]
  | succ k ih =>
    have e : chU (k + 1) = chU k + chS (k + 1) := Finset.sum_range_succ _ _
    rw [e, mul_add, ih]
    linear_combination symPowerCharacter_two_mul_succ k

theorem weightedSymPowerCharacter_succ (k : ℕ) : chT (k + 1) = chT k + chU k := by
  have e : chT (k + 1) = ∑ i ∈ Finset.range (k + 1), ((((k - i : ℕ) : LaurentPolynomial ℤ)) * chS i + chS i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have : k + 1 - i = (k - i) + 1 := by omega
    rw [this]; push_cast; ring
  rw [e, Finset.sum_add_distrib, Finset.sum_range_succ, chT, chU]
  simp

theorem chS_sub (k : ℕ) : chS k - (k : LaurentPolynomial ℤ) = (chS 2 - 2) * chT k := by
  induction k with
  | zero => simp [symPowerCharacter_zero, chT]
  | succ k ih =>
    rw [weightedSymPowerCharacter_succ, mul_add, ← ih, two_sub_two_mul_symPowerCharacterSum]
    push_cast; ring

theorem symPowerCharacter_sub_mul_weighted_comm (n k : ℕ) : (chS n - n) * chT k = (chS k - k) * chT n := by
  rw [chS_sub, chS_sub]; ring

theorem sum_range_eq_weightedSymPowerCharacter (k n : ℕ) (h : k ≤ n) :
    ∑ i ∈ Finset.range n, ((k - i : ℕ) : LaurentPolynomial ℤ) * chS i = chT k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Finset.sum_range_add, chT]
  simp

end DeRhamReciprocity.N.SymPowerCharacterIdentities
end
section

open LaurentPolynomial

namespace DeRhamReciprocity.N.BlockMultiplicityBound
open DeRhamReciprocity.N.LabelledPlaceCharacter DeRhamReciprocity.N.SymPowerCharacterIdentities

def lb (s i : ℕ) : Option (Fin s) := if h : 2 ≤ i ∧ i - 2 < s then some ⟨i - 2, h.2⟩ else none

theorem natCast_mul_lamb_some (s : ℕ) (t0 : Fin s) :
    (((t0.val + 2 : ℕ)) : LaurentPolynomial ℤ) * labelledPlaceCharacter₂ s (some t0) = labelledPlaceCharacter₂ s none * chS (t0.val + 2) := by
  have hQ : ∀ t : Option (Fin s), labelledPlaceCharacter₂ s t = (if t = some t0 then chS (t0.val + 2) else
      ((t0.val + 2 : ℕ) : LaurentPolynomial ℤ)) * ∏ t' ∈ Finset.univ.erase t0,
      (if t = some t' then chS (t'.val + 2) else ((t'.val + 2 : ℕ) : LaurentPolynomial ℤ)) :=
    fun t => (Finset.mul_prod_erase _ _ (Finset.mem_univ t0)).symm
  rw [hQ (some t0), hQ none]
  have e : ∀ t' ∈ Finset.univ.erase t0, (if (some t0 : Option (Fin s)) = some t' then chS (t'.val + 2) else
      ((t'.val + 2 : ℕ) : LaurentPolynomial ℤ)) = (if (none : Option (Fin s)) = some t' then chS (t'.val + 2)
      else ((t'.val + 2 : ℕ) : LaurentPolynomial ℤ)) := by
    intro t' ht'
    have : t0 ≠ t' := fun h => (Finset.mem_erase.mp ht').1 h.symm
    simp [this]
  rw [Finset.prod_congr rfl e]
  simp only [if_true, reduceCtorEq, if_false]
  ring

theorem natCast_mul_lamb_lb (s i : ℕ) (hi : i ≤ s + 1) :
    (i : LaurentPolynomial ℤ) * labelledPlaceCharacter₂ s (lb s i) = labelledPlaceCharacter₂ s none * chS i := by
  rcases Nat.lt_or_ge i 2 with h | h
  · have e : lb s i = none := by simp [lb]; omega
    rw [e]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · simp [symPowerCharacter_zero]
    · simp [symPowerCharacter_one]
  · have h2 : i - 2 < s := by omega
    have e : lb s i = some ⟨i - 2, h2⟩ := by simp [lb, h, h2]
    have hi2 : i = (i - 2) + 2 := by omega
    rw [e]
    have := natCast_mul_lamb_some s ⟨i - 2, h2⟩
    simp only at this
    rw [← hi2] at this
    exact this

theorem sum_get {α M : Type} [AddCommMonoid M] (l : List α) (c : ℕ) (h : c = l.length) (F : α → M) :
    ∑ i : Fin c, F (l.get (Fin.cast h i)) = (l.map F).sum := by
  subst h
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_get
  · simp
  · intro k h1 h2; simp

theorem sum_flatMap {α β M : Type} [AddCommMonoid M] (l : List α) (f : α → List β) (F : β → M) :
    ((l.flatMap f).map F).sum = (l.map fun a => ((f a).map F).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

theorem sum_range_list {M : Type} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

def gg (β : Multiset ℕ) (i : ℕ) : ℕ := (β.map fun k => k - i).sum

theorem gg_cons_eq_sub_add (a : ℕ) (β : Multiset ℕ) (i : ℕ) : gg (a ::ₘ β) i = (a - i) + gg β i := by simp [gg]

theorem gg_eq_zero_or_add_le_sum (β : Multiset ℕ) (i : ℕ) : gg β i = 0 ∨ gg β i + i ≤ β.sum := by
  induction β using Multiset.induction_on with
  | empty => simp [gg]
  | cons a β ih => rw [gg_cons_eq_sub_add, Multiset.sum_cons]; omega

theorem multisetCount_le_sub_of_sum_eq (β : Multiset ℕ) (n i : ℕ) (h : β.sum = n) : gg β i ≤ n - i := by
  have := gg_eq_zero_or_add_le_sum β i; omega

end DeRhamReciprocity.N.BlockMultiplicityBound
end
section

open LaurentPolynomial

namespace DeRhamReciprocity.N.PlaceListBlocks
open DeRhamReciprocity.N.LabelledPlaceCharacter DeRhamReciprocity.N.SymPowerCharacterIdentities DeRhamReciprocity.N.BlockMultiplicityBound

def blockSizePlaces (n g g' i : ℕ) : List (Bool × Bool × ℕ) :=
  List.replicate (i * (n * (g - min g g'))) (true, false, i) ++
  List.replicate (i * (n * (g' - min g g'))) (false, true, i) ++
  List.replicate (i * (n * (n - i - max g g'))) (false, false, i) ++
  List.replicate (i * (n * min g g')) (true, true, i)

def rightPlaceList (n : ℕ) (β β' : Multiset ℕ) : List (Bool × Bool × ℕ) :=
  (List.range n).flatMap fun i => blockSizePlaces n (gg β i) (gg β' i) i

def leftPlaceList (n : ℕ) : List ℕ := (List.range n).flatMap fun i => List.replicate (i * (n * (n - i))) i

theorem len_eq (n : ℕ) (β β' : Multiset ℕ) (h : β.sum = n) (h' : β'.sum = n) :
    (rightPlaceList n β β').length = (leftPlaceList n).length := by
  simp only [rightPlaceList, leftPlaceList, List.length_flatMap]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  have b1 := multisetCount_le_sub_of_sum_eq β n i h
  have b2 := multisetCount_le_sub_of_sum_eq β' n i h'
  simp only [blockSizePlaces, List.length_append, List.length_replicate]
  have hq : (gg β i - min (gg β i) (gg β' i)) + (gg β' i - min (gg β i) (gg β' i)) +
      (n - i - max (gg β i) (gg β' i)) + min (gg β i) (gg β' i) = n - i := by omega
  conv_rhs => rw [← hq]
  ring

noncomputable def SymPowerPlaceCharacter₂ (n : ℕ) (b : Bool) : LaurentPolynomial ℤ := if b then chS n else (n : LaurentPolynomial ℤ)

theorem blk_val (n g g' N i : ℕ) (hg : g ≤ N) (hg' : g' ≤ N) (Sn a d s : LaurentPolynomial ℤ)
    (hL : (i : LaurentPolynomial ℤ) * a = d * s) :
    ((i * (n * (g - min g g')) : ℕ) : LaurentPolynomial ℤ) * (Sn * a) +
      ((i * (n * (g' - min g g')) : ℕ) : LaurentPolynomial ℤ) * ((n : LaurentPolynomial ℤ) * a) +
      ((i * (n * (N - max g g')) : ℕ) : LaurentPolynomial ℤ) * ((n : LaurentPolynomial ℤ) * a) +
      ((i * (n * min g g') : ℕ) : LaurentPolynomial ℤ) * (Sn * a) =
    (n : LaurentPolynomial ℤ) * d * s * ((g : LaurentPolynomial ℤ) * Sn + ((N - g : ℕ) : LaurentPolynomial ℤ) * n) := by
  rcases le_total g g' with h | h
  · rw [min_eq_left h, max_eq_right h, Nat.sub_self]
    push_cast [Nat.cast_sub h, Nat.cast_sub hg', Nat.cast_sub hg]
    linear_combination ((n : LaurentPolynomial ℤ) * ((g : LaurentPolynomial ℤ) * Sn +
      ((N : LaurentPolynomial ℤ) - g) * n)) * hL
  · rw [min_eq_right h, max_eq_left h, Nat.sub_self]
    push_cast [Nat.cast_sub h, Nat.cast_sub hg]
    linear_combination ((n : LaurentPolynomial ℤ) * ((g : LaurentPolynomial ℤ) * Sn +
      ((N : LaurentPolynomial ℤ) - g) * n)) * hL

theorem blk_val2 (n g g' N i : ℕ) (hg : g ≤ N) (hg' : g' ≤ N) (Sn a d s : LaurentPolynomial ℤ)
    (hL : (i : LaurentPolynomial ℤ) * a = d * s) :
    ((i * (n * (g - min g g')) : ℕ) : LaurentPolynomial ℤ) * ((n : LaurentPolynomial ℤ) * a) +
      ((i * (n * (g' - min g g')) : ℕ) : LaurentPolynomial ℤ) * (Sn * a) +
      ((i * (n * (N - max g g')) : ℕ) : LaurentPolynomial ℤ) * ((n : LaurentPolynomial ℤ) * a) +
      ((i * (n * min g g') : ℕ) : LaurentPolynomial ℤ) * (Sn * a) =
    (n : LaurentPolynomial ℤ) * d * s * ((g' : LaurentPolynomial ℤ) * Sn + ((N - g' : ℕ) : LaurentPolynomial ℤ) * n) := by
  rcases le_total g g' with h | h
  · rw [min_eq_left h, max_eq_right h, Nat.sub_self]
    push_cast [Nat.cast_sub h, Nat.cast_sub hg']
    linear_combination ((n : LaurentPolynomial ℤ) * ((g' : LaurentPolynomial ℤ) * Sn +
      ((N : LaurentPolynomial ℤ) - g') * n)) * hL
  · rw [min_eq_right h, max_eq_left h, Nat.sub_self]
    push_cast [Nat.cast_sub h, Nat.cast_sub hg, Nat.cast_sub hg']
    linear_combination ((n : LaurentPolynomial ℤ) * ((g' : LaurentPolynomial ℤ) * Sn +
      ((N : LaurentPolynomial ℤ) - g') * n)) * hL

end DeRhamReciprocity.N.PlaceListBlocks
end
section

open LaurentPolynomial

namespace DeRhamReciprocity.N.CharacterSumIdentity
open DeRhamReciprocity.N.LabelledPlaceCharacter DeRhamReciprocity.N.SymPowerCharacterIdentities DeRhamReciprocity.N.BlockMultiplicityBound DeRhamReciprocity.N.PlaceListBlocks

noncomputable def WeightedSymPowerCharacterSum (n : ℕ) (β : Multiset ℕ) : LaurentPolynomial ℤ := ∑ i ∈ Finset.range n, (gg β i : LaurentPolynomial ℤ) * chS i

theorem blockSizePlaces_sum_fst (n g g' i : ℕ) (hg : g ≤ n - i) (hg' : g' ≤ n - i) (hi : i ≤ n + 1) :
    ((blockSizePlaces n g g' i).map fun x => SymPowerPlaceCharacter₂ n x.1 * labelledPlaceCharacter₂ n (lb n x.2.2)).sum =
      (n : LaurentPolynomial ℤ) * labelledPlaceCharacter₂ n none * chS i *
        ((g : LaurentPolynomial ℤ) * chS n + ((n - i - g : ℕ) : LaurentPolynomial ℤ) * n) := by
  rw [← blk_val n g g' (n - i) i hg hg' (chS n) (labelledPlaceCharacter₂ n (lb n i)) (labelledPlaceCharacter₂ n none) (chS i) (natCast_mul_lamb_lb n i hi)]
  simp [blockSizePlaces, List.map_append, List.map_replicate, List.sum_append, List.sum_replicate, nsmul_eq_mul, SymPowerPlaceCharacter₂]
  ring

theorem blockSizePlaces_sum_snd (n g g' i : ℕ) (hg : g ≤ n - i) (hg' : g' ≤ n - i) (hi : i ≤ n + 1) :
    ((blockSizePlaces n g g' i).map fun x => SymPowerPlaceCharacter₂ n x.2.1 * labelledPlaceCharacter₂ n (lb n x.2.2)).sum =
      (n : LaurentPolynomial ℤ) * labelledPlaceCharacter₂ n none * chS i *
        ((g' : LaurentPolynomial ℤ) * chS n + ((n - i - g' : ℕ) : LaurentPolynomial ℤ) * n) := by
  rw [← blk_val2 n g g' (n - i) i hg hg' (chS n) (labelledPlaceCharacter₂ n (lb n i)) (labelledPlaceCharacter₂ n none) (chS i) (natCast_mul_lamb_lb n i hi)]
  simp [blockSizePlaces, List.map_append, List.map_replicate, List.sum_append, List.sum_replicate, nsmul_eq_mul, SymPowerPlaceCharacter₂]
  ring

theorem fold_sum (n : ℕ) (β : Multiset ℕ) (h : β.sum = n) :
    ∑ i ∈ Finset.range n, (n : LaurentPolynomial ℤ) * labelledPlaceCharacter₂ n none * chS i *
        ((gg β i : LaurentPolynomial ℤ) * chS n + ((n - i - gg β i : ℕ) : LaurentPolynomial ℤ) * n) =
      (n : LaurentPolynomial ℤ) * labelledPlaceCharacter₂ n none * (chS n * WeightedSymPowerCharacterSum n β + (n : LaurentPolynomial ℤ) * (chT n - WeightedSymPowerCharacterSum n β)) := by
  rw [WeightedSymPowerCharacterSum, chT]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.cast_sub (multisetCount_le_sub_of_sum_eq β n i h)]
  ring

theorem rightPlaceList_sum1 (n : ℕ) (β β' : Multiset ℕ) (h : β.sum = n) (h' : β'.sum = n) :
    ((rightPlaceList n β β').map fun x => SymPowerPlaceCharacter₂ n x.1 * labelledPlaceCharacter₂ n (lb n x.2.2)).sum =
      (n : LaurentPolynomial ℤ) * labelledPlaceCharacter₂ n none * (chS n * WeightedSymPowerCharacterSum n β + (n : LaurentPolynomial ℤ) * (chT n - WeightedSymPowerCharacterSum n β)) := by
  rw [rightPlaceList, sum_flatMap, sum_range_list, ← fold_sum n β h]
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.mp hi
  exact blockSizePlaces_sum_fst n _ _ i (multisetCount_le_sub_of_sum_eq β n i h) (multisetCount_le_sub_of_sum_eq β' n i h') (by omega)

theorem rightPlaceList_sum2 (n : ℕ) (β β' : Multiset ℕ) (h : β.sum = n) (h' : β'.sum = n) :
    ((rightPlaceList n β β').map fun x => SymPowerPlaceCharacter₂ n x.2.1 * labelledPlaceCharacter₂ n (lb n x.2.2)).sum =
      (n : LaurentPolynomial ℤ) * labelledPlaceCharacter₂ n none * (chS n * WeightedSymPowerCharacterSum n β' + (n : LaurentPolynomial ℤ) * (chT n - WeightedSymPowerCharacterSum n β')) := by
  rw [rightPlaceList, sum_flatMap, sum_range_list, ← fold_sum n β' h']
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.mp hi
  exact blockSizePlaces_sum_snd n _ _ i (multisetCount_le_sub_of_sum_eq β n i h) (multisetCount_le_sub_of_sum_eq β' n i h') (by omega)

theorem leftPlaceList_sum (n : ℕ) (P : LaurentPolynomial ℤ) :
    ((leftPlaceList n).map fun j => P * labelledPlaceCharacter₂ n (lb n j)).sum = P * ((n : LaurentPolynomial ℤ) * labelledPlaceCharacter₂ n none * chT n) := by
  rw [leftPlaceList, sum_flatMap, sum_range_list, chT, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hL := natCast_mul_lamb_lb n i (by have := Finset.mem_range.mp hi; omega)
  simp only [List.map_replicate, List.sum_replicate, nsmul_eq_mul]
  push_cast
  linear_combination (P * (n : LaurentPolynomial ℤ) * ((n - i : ℕ) : LaurentPolynomial ℤ)) * hL

theorem weightedSymPowerCharacterSum_eq_sum_map (n : ℕ) (β : Multiset ℕ) (h : ∀ k ∈ β, k ≤ n) : WeightedSymPowerCharacterSum n β = (β.map chT).sum := by
  induction β using Multiset.induction_on with
  | empty => simp [WeightedSymPowerCharacterSum, gg]
  | cons a β ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ← ih fun k hk => h k (Multiset.mem_cons_of_mem hk), WeightedSymPowerCharacterSum, WeightedSymPowerCharacterSum,
      ← sum_range_eq_weightedSymPowerCharacter a n (h a (Multiset.mem_cons_self a β)), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [gg_cons_eq_sub_add]; push_cast; ring

theorem key (n : ℕ) (β : Multiset ℕ) :
    ((β.map chS).sum - (β.sum : LaurentPolynomial ℤ)) * chT n = (chS n - n) * (β.map chT).sum := by
  induction β using Multiset.induction_on with
  | empty => simp
  | cons a β ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    rw [Nat.cast_add]
    linear_combination ih - symPowerCharacter_sub_mul_weighted_comm n a

theorem chH_wtsL_eq_sum_map_chS (β : Multiset ℕ) : chH (blockWeightMultiset β) = (β.map chS).sum := by
  induction β using Multiset.induction_on with
  | empty => simp [blockWeightMultiset]
  | cons a β ih =>
    rw [← Multiset.singleton_add, wtsL_multiset_add, map_add, ih, Multiset.map_add, Multiset.sum_add]
    simp [chS]

theorem main_id (n : ℕ) (β : Multiset ℕ) (h : β.sum = n) :
    chH (blockWeightMultiset β) * ((n : LaurentPolynomial ℤ) * labelledPlaceCharacter₂ n none * chT n) =
      (n : LaurentPolynomial ℤ) * labelledPlaceCharacter₂ n none * (chS n * WeightedSymPowerCharacterSum n β + (n : LaurentPolynomial ℤ) * (chT n - WeightedSymPowerCharacterSum n β)) := by
  have hk : ∀ k ∈ β, k ≤ n := fun k hk => h ▸ Multiset.le_sum_of_mem hk
  have := key n β
  rw [h] at this
  rw [chH_wtsL_eq_sum_map_chS, weightedSymPowerCharacterSum_eq_sum_map n β hk]
  linear_combination ((n : LaurentPolynomial ℤ) * labelledPlaceCharacter₂ n none) * this

end DeRhamReciprocity.N.CharacterSumIdentity
end
section

open scoped Classical
noncomputable section
namespace DeRhamReciprocity.TateCurveTheta
variable {p : ℕ} [Fact p.Prime]
def HasL (a : ℤ → ℂ_[p]) (f : ℂ_[p]ˣ → ℂ_[p]) : Prop := ∀ u : ℂ_[p]ˣ, HasSum (fun n : ℤ => a n * ((u ^ n : ℂ_[p]ˣ) : ℂ_[p])) (f u)
def Jet (F : ℕ → ℂ_[p]ˣ → ℂ_[p]) : Prop := ∃ a : ℤ → ℂ_[p], ∀ k, HasL (fun n => (n : ℂ_[p]) ^ k * a n) (F k)
def tay (F : ℕ → ℂ_[p]ˣ → ℂ_[p]) : PowerSeries ℂ_[p] := PowerSeries.mk fun k => F k 1 / (k.factorial : ℂ_[p])
def InV (q : ℂ_[p]ˣ) (d : ℕ) (c : ℂ_[p]) (f : ℂ_[p]ˣ → ℂ_[p]) : Prop :=
  (∃ a, HasL a f) ∧ ∀ u : ℂ_[p]ˣ, f (q * u) * (u : ℂ_[p]) ^ d = c * f u
def thetaLogDerivIterate (k : ℕ) (q : ℂ_[p]) (u : ℂ_[p]ˣ) : ℂ_[p] :=
  ∑' n : ℤ, (n : ℂ_[p]) ^ k * ((-1) ^ n * q ^ (n * (n - 1) / 2).toNat) * ((u ^ n : ℂ_[p]ˣ) : ℂ_[p])
def ssk (k : ℕ) (q : ℂ_[p]) : ℂ_[p] := ∑' n : ℤ, ((n : ℂ_[p]) - 1 / 2) ^ k * ((-1) ^ n * q ^ (n * (n - 1) / 2).toNat)
def thetaThirdCoefficientRatio (q : ℂ_[p]) : ℂ_[p] := ssk 3 q / (6 * ssk 1 q)
def thetaFifthCoefficientRatio (q : ℂ_[p]) : ℂ_[p] := ssk 5 q / (120 * ssk 1 q)
def gam (q : ℂ_[p]) : ℂ_[p] := ssk 7 q / (5040 * ssk 1 q)
def tateG2 (q : ℂ_[p]) : ℂ_[p] := -240 * (thetaFifthCoefficientRatio q - thetaThirdCoefficientRatio q ^ 2 / 2)
def tateG3 (q : ℂ_[p]) : ℂ_[p] := -840 * (gam q - thetaThirdCoefficientRatio q * thetaFifthCoefficientRatio q + thetaThirdCoefficientRatio q ^ 3 / 3)
def curveCondition (q : ℂ_[p]) : WeierstrassCurve ℂ_[p] := ⟨0, 0, 0, -tateG2 q / 4, -tateG3 q / 4⟩
def tateXNumerator (q : ℂ_[p]) (u : ℂ_[p]ˣ) : ℂ_[p] := thetaLogDerivIterate 1 q u ^ 2 - thetaLogDerivIterate 0 q u * thetaLogDerivIterate 2 q u + 2 * thetaThirdCoefficientRatio q * thetaLogDerivIterate 0 q u ^ 2
def tateYNumerator (q : ℂ_[p]) (u : ℂ_[p]ˣ) : ℂ_[p] :=
  -(thetaLogDerivIterate 0 q u ^ 2 * thetaLogDerivIterate 3 q u - 3 * thetaLogDerivIterate 0 q u * thetaLogDerivIterate 1 q u * thetaLogDerivIterate 2 q u + 2 * thetaLogDerivIterate 1 q u ^ 3) / 2
def tateXCoordinate (q : ℂ_[p]) (u : ℂ_[p]ˣ) : ℂ_[p] := tateXNumerator q u / thetaLogDerivIterate 0 q u ^ 2
def tateYCoordinate (q : ℂ_[p]) (u : ℂ_[p]ˣ) : ℂ_[p] := tateYNumerator q u / thetaLogDerivIterate 0 q u ^ 3
def tpt (q : ℂ_[p]) (u : ℂ_[p]ˣ) : (curveCondition q).toAffine.Point :=
  if h : thetaLogDerivIterate 0 q u ≠ 0 ∧ (curveCondition q).toAffine.Nonsingular (tateXCoordinate q u) (tateYCoordinate q u) then .some _ _ h.2 else 0
variable (p)
def LaurentSeriesProperties : Prop :=
  (∀ (a b : ℤ → ℂ_[p]) f g, HasL a f → HasL b g → HasL (fun n => ∑' m : ℤ, a m * b (n - m)) (fun u => f u * g u)) ∧
  (∀ (a : ℤ → ℂ_[p]) f (q z : ℂ_[p]ˣ), ‖(q : ℂ_[p])‖ < 1 → HasL a f →
    (∀ u : ℂ_[p]ˣ, (∀ m : ℤ, u ≠ z * q ^ m) → f u = 0) → a = 0) ∧
  (∀ (a : ℤ → ℂ_[p]) f, HasL a f → ∃ F, Jet F ∧ F 0 = f) ∧
  (∀ F G : ℕ → ℂ_[p]ˣ → ℂ_[p], Jet F → Jet G → (F 0 = G 0 → F = G) ∧ Jet (fun k => F (k + 1)) ∧
    tay (fun k => F (k + 1)) = CompatibilityTheory.PowerSeries.derivative ℂ_[p] (tay F) ∧
    (∀ c, Jet (fun k u => F k u + c * G k u) ∧ tay (fun k u => F k u + c * G k u) = tay F + PowerSeries.C c * tay G) ∧
    ∃ H, Jet H ∧ (H 0 = fun u => F 0 u * G 0 u) ∧ tay H = tay F * tay G)
def ThetaFunctionProperties : Prop := ∀ q : ℂ_[p]ˣ, ‖(q : ℂ_[p])‖ < 1 → Jet (fun k => thetaLogDerivIterate k (q : ℂ_[p])) ∧
  (∀ z : ℂ_[p]ˣ, InV q 1 (-z) fun u => thetaLogDerivIterate 0 (q : ℂ_[p]) (u * z⁻¹)) ∧
  (∀ u : ℂ_[p]ˣ, thetaLogDerivIterate 0 (q : ℂ_[p]) u = 0 ↔ ∃ m : ℤ, u = q ^ m) ∧ thetaLogDerivIterate 1 (q : ℂ_[p]) 1 = ssk 1 q ∧ ssk 1 (q : ℂ_[p]) ≠ 0 ∧
  InV q 2 1 (tateXNumerator (q : ℂ_[p])) ∧ InV q 3 (-1) (tateYNumerator (q : ℂ_[p])) ∧ tateXNumerator (q : ℂ_[p]) 1 ≠ 0 ∧ tateYNumerator (q : ℂ_[p]) 1 ≠ 0 ∧
  (∀ u : ℂ_[p]ˣ, tateXCoordinate (q : ℂ_[p]) u⁻¹ = tateXCoordinate (q : ℂ_[p]) u ∧ tateYCoordinate (q : ℂ_[p]) u⁻¹ = -tateYCoordinate (q : ℂ_[p]) u) ∧
  ∀ u : ℂ_[p]ˣ, tateXCoordinate (q : ℂ_[p]) (q * u) = tateXCoordinate (q : ℂ_[p]) u ∧ tateYCoordinate (q : ℂ_[p]) (q * u) = tateYCoordinate (q : ℂ_[p]) u
def Div : Prop := ∀ q : ℂ_[p]ˣ, ‖(q : ℂ_[p])‖ < 1 →
  (∀ (d : ℕ) (c : ℂ_[p]) (f : ℂ_[p]ˣ → ℂ_[p]) (z : ℂ_[p]ˣ), c ≠ 0 → InV q (d + 1) c f → f z = 0 →
    ∃ g, InV q d (-c * (z⁻¹ : ℂ_[p]ˣ)) g ∧ ∀ u, f u = thetaLogDerivIterate 0 (q : ℂ_[p]) (u * z⁻¹) * g u) ∧
  (∀ (c : ℂ_[p]) (f : ℂ_[p]ˣ → ℂ_[p]), InV q 0 c f → f = 0 ∨
    ∃ (m : ℤ) (κ : ℂ_[p]), κ ≠ 0 ∧ c = (q ^ m : ℂ_[p]ˣ) ∧ ∀ u : ℂ_[p]ˣ, f u = κ * (u ^ m : ℂ_[p]ˣ)) ∧
  ∀ (c : ℂ_[p]ˣ) (f : ℂ_[p]ˣ → ℂ_[p]), InV q 1 c f → ∃ κ, ∀ u, f u = κ * thetaLogDerivIterate 0 (q : ℂ_[p]) (u * (-c)⁻¹)
def Ode : Prop := ∀ q : ℂ_[p]ˣ, ‖(q : ℂ_[p])‖ < 1 → ∀ u : ℂ_[p]ˣ, tateYNumerator (q : ℂ_[p]) u ^ 2 = tateXNumerator (q : ℂ_[p]) u ^ 3 -
  tateG2 (q : ℂ_[p]) / 4 * tateXNumerator (q : ℂ_[p]) u * thetaLogDerivIterate 0 (q : ℂ_[p]) u ^ 4 - tateG3 (q : ℂ_[p]) / 4 * thetaLogDerivIterate 0 (q : ℂ_[p]) u ^ 6
def Hom : Prop := ∀ q : ℂ_[p]ˣ, ‖(q : ℂ_[p])‖ < 1 → (curveCondition (q : ℂ_[p])).Δ ≠ 0 →
  (∀ u v : ℂ_[p]ˣ, tpt (q : ℂ_[p]) (u * v) = tpt (q : ℂ_[p]) u + tpt (q : ℂ_[p]) v) ∧
  ∀ u : ℂ_[p]ˣ, tpt (q : ℂ_[p]) u = 0 ↔ ∃ m : ℤ, u = q ^ m
def Jsl : Prop := ∃ C : ℝ, ∀ (K : Subfield ℂ_[p]) (j : ℂ_[p]), IsClosed (K : Set ℂ_[p]) → j ∈ K → C < ‖j‖ →
  ∃ q : ℂ_[p]ˣ, (q : ℂ_[p]) ∈ K ∧ ‖(q : ℂ_[p])‖ < 1 ∧ (curveCondition (q : ℂ_[p])).Δ ≠ 0 ∧ tateG2 (q : ℂ_[p]) ∈ K ∧ tateG3 (q : ℂ_[p]) ∈ K ∧
    (curveCondition (q : ℂ_[p])).c₄ ^ 3 / (curveCondition (q : ℂ_[p])).Δ = j
def Eqv : Prop := ∀ (s : ℂ_[p] →+* ℂ_[p]) (q u : ℂ_[p]ˣ), Continuous s → ‖(q : ℂ_[p])‖ < 1 → s q = q →
  (∀ k, s (thetaLogDerivIterate k (q : ℂ_[p]) u) = thetaLogDerivIterate k (q : ℂ_[p]) (Units.map s.toMonoidHom u)) ∧
  s (tateXCoordinate (q : ℂ_[p]) u) = tateXCoordinate (q : ℂ_[p]) (Units.map s.toMonoidHom u) ∧
  s (tateYCoordinate (q : ℂ_[p]) u) = tateYCoordinate (q : ℂ_[p]) (Units.map s.toMonoidHom u)
end DeRhamReciprocity.TateCurveTheta
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DeRhamReciprocity.N
def TateModuleIsKummerExtension : Prop := ∀ (p : ℕ) [Fact p.Prime], ∃ C : ℝ, ∀ (M : Fld) (W : WeierstrassCurve Qb) e (ρ : Rep 2 ℤ_[p])
  (j : Qb →+* Ql p), EllipticTateModule.IsEllipticCurveOver M W → EllipticTateModule.Tate M W e ρ → C < ‖j (W.c₄ ^ 3 / W.Δ)‖ →
  ∃ (H : Subgroup (PadicHodge.Γ p)) (q ζ : ℕ → PadicHodge.Qp p) (X : GL (Fin 2) ℤ_[p]) (c : PadicHodge.Γ p → ℤ_[p]),
    IsOpen (H : Set (PadicHodge.Γ p)) ∧ (∀ γ ∈ H, PadicHodge.res j γ ∈ Gal M) ∧ q 0 ≠ 0 ∧ ‖q 0‖ < 1 ∧ (∀ γ ∈ H, γ (q 0) = q 0) ∧
    (∀ n, q (n + 1) ^ p = q n) ∧ (∀ n, IsPrimitiveRoot (ζ n) (p ^ n) ∧ ζ (n + 1) ^ p = ζ n) ∧
    ∀ γ ∈ H, (X * ρ (PadicHodge.res j γ) * X⁻¹).val = !![(EllipticTateModule.ez p (PadicHodge.res j γ) : ℤ_[p]), c γ; 0, 1] ∧
      ∀ n, γ (q n) = ζ n ^ (c γ).appr n * q n
def TateUOf : Prop := EllipticTateModule.T.TateModuleExistence → (∀ (p : ℕ) [Fact p.Prime], TateCurveTheta.ThetaFunctionProperties p ∧ TateCurveTheta.Hom p ∧ TateCurveTheta.Jsl p ∧ TateCurveTheta.Eqv p) → TateModuleIsKummerExtension
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DeRhamReciprocity.N.IteratedPthRoots
variable (p : ℕ) [Fact p.Prime]

abbrev cj : PadicHodge.Qp p →+* ℂ_[p] := algebraMap (PadicHodge.Qp p) ℂ_[p]

def TateModelExists : Prop := TateCurveTheta.Jsl p → ∃ C : ℝ, ∀ (M : Fld) (W : WeierstrassCurve Qb) (j : Qb →+* Ql p),
  EllipticTateModule.IsEllipticCurveOver M W → C < ‖j (W.c₄ ^ 3 / W.Δ)‖ →
  ∃ (q : PadicHodge.Qp p) (E : WeierstrassCurve (PadicHodge.Qp p)) (V : WeierstrassCurve.VariableChange (PadicHodge.Qp p)),
    q ≠ 0 ∧ ‖q‖ < 1 ∧ V • W.map j = E ∧ E.map (cj p) = TateCurveTheta.curveCondition (cj p q) ∧ (TateCurveTheta.curveCondition (cj p q)).Δ ≠ 0

def OpenStabiliserSubgroupExists : Prop := ∀ (j : Qb →+* Ql p) (M : Fld) (s : Finset (PadicHodge.Qp p)), FiniteDimensional ℚ M →
  ∃ H : Subgroup (PadicHodge.Γ p), IsOpen (H : Set (PadicHodge.Γ p)) ∧ (∀ γ ∈ H, PadicHodge.res j γ ∈ Gal M) ∧
    ∀ γ ∈ H, ∀ x ∈ s, γ x = x

def Rts : Prop := ∀ q : PadicHodge.Qp p, q ≠ 0 → ∃ qs ζ : ℕ → PadicHodge.Qp p, qs 0 = q ∧ (∀ n, qs (n + 1) ^ p = qs n) ∧
  ∀ n, IsPrimitiveRoot (ζ n) (p ^ n) ∧ ζ (n + 1) ^ p = ζ n

def Psi : Prop := ∀ (M : Fld) (W : WeierstrassCurve Qb) (j : Qb →+* Ql p) (E : WeierstrassCurve (PadicHodge.Qp p))
  (V : WeierstrassCurve.VariableChange (PadicHodge.Qp p)) (Y : WeierstrassCurve ℂ_[p]), EllipticTateModule.IsEllipticCurveOver M W → V • W.map j = E → E.map (cj p) = Y →
  ∃ ψ : EllipticTateModule.Pt W →+ EllipticTateModule.Pt Y, Function.Injective ψ ∧ ∀ γ : PadicHodge.Γ p, PadicHodge.res j γ ∈ Gal M →
    V.map (γ : PadicHodge.Qp p →+* PadicHodge.Qp p) = V → ∀ P, ψ (EllipticTateModule.act W (PadicHodge.res j γ) P) = EllipticTateModule.pm Y Y (PadicHodge.σC γ) (ψ P)

def Tor : Prop := TateCurveTheta.Hom p → ∀ (q : ℂ_[p]ˣ) (qs ζ : ℕ → ℂ_[p]ˣ), ‖(q : ℂ_[p])‖ < 1 → (TateCurveTheta.curveCondition (q : ℂ_[p])).Δ ≠ 0 →
  qs 0 = q → (∀ n, qs (n + 1) ^ p = qs n) → (∀ n, IsPrimitiveRoot (ζ n) (p ^ n)) → ∀ n : ℕ,
    (∀ P : EllipticTateModule.Pt (TateCurveTheta.curveCondition (q : ℂ_[p])), p ^ n • P = 0 →
      ∃ a b : ℤ, P = a • TateCurveTheta.tpt (q : ℂ_[p]) (ζ n) + b • TateCurveTheta.tpt (q : ℂ_[p]) (qs n)) ∧
    ∀ a b : ℤ, a • TateCurveTheta.tpt (q : ℂ_[p]) (ζ n) + b • TateCurveTheta.tpt (q : ℂ_[p]) (qs n) = 0 →
      (p : ℤ) ^ n ∣ a ∧ (p : ℤ) ^ n ∣ b

def TatePointEquivariance₂ : Prop := TateCurveTheta.Eqv p → ∀ (s : ℂ_[p] →+* ℂ_[p]) (q u : ℂ_[p]ˣ), Continuous s → ‖(q : ℂ_[p])‖ < 1 → s q = q →
  (TateCurveTheta.curveCondition (q : ℂ_[p])).map s = TateCurveTheta.curveCondition (q : ℂ_[p]) →
  EllipticTateModule.pm (TateCurveTheta.curveCondition (q : ℂ_[p])) (TateCurveTheta.curveCondition (q : ℂ_[p])) s (TateCurveTheta.tpt (q : ℂ_[p]) u) =
    TateCurveTheta.tpt (q : ℂ_[p]) (Units.map s.toMonoidHom u)

def Cyc : Prop := ∀ (j : Qb →+* Ql p) (γ : PadicHodge.Γ p) (n : ℕ) (ζ : PadicHodge.Qp p), ζ ^ (p ^ n) = 1 →
  γ ζ = ζ ^ (PadicInt.toZModPow n (EllipticTateModule.ez p (PadicHodge.res j γ) : ℤ_[p])).val

def KummerCocycle₂ : Prop := ∀ (γ : PadicHodge.Γ p) (qs ζ : ℕ → PadicHodge.Qp p), qs 0 ≠ 0 → γ (qs 0) = qs 0 →
  (∀ n, qs (n + 1) ^ p = qs n) → (∀ n, IsPrimitiveRoot (ζ n) (p ^ n) ∧ ζ (n + 1) ^ p = ζ n) →
  ∃ c : ℤ_[p], ∀ n, γ (qs n) = ζ n ^ c.appr n * qs n

def InjectiveOntoPrimePowerTorsion : Prop := ∀ (W : WeierstrassCurve Qb) (Y : WeierstrassCurve ℂ_[p]) (ψ : EllipticTateModule.Pt W →+ EllipticTateModule.Pt Y),
  W.Δ ≠ 0 → Y.Δ ≠ 0 → Function.Injective ψ → ∀ (n : ℕ) (Q : EllipticTateModule.Pt Y), p ^ n • Q = 0 →
    ∃ P, p ^ n • P = 0 ∧ ψ P = Q

def All : Prop := TateModelExists p ∧ OpenStabiliserSubgroupExists p ∧ Rts p ∧ Psi p ∧ Tor p ∧ TatePointEquivariance₂ p ∧ Cyc p ∧ KummerCocycle₂ p ∧ InjectiveOntoPrimePowerTorsion p

end DeRhamReciprocity.N.IteratedPthRoots
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DeRhamReciprocity.N.TatePointContinuity
variable {p : ℕ} [Fact p.Prime]

theorem tatePoint_pow (hH : TateCurveTheta.Hom p) (q : ℂ_[p]ˣ) (hq : ‖(q : ℂ_[p])‖ < 1) (hΔ : (TateCurveTheta.curveCondition (q : ℂ_[p])).Δ ≠ 0)
    (u : ℂ_[p]ˣ) (k : ℕ) : TateCurveTheta.tpt (q : ℂ_[p]) (u ^ k) = k • TateCurveTheta.tpt (q : ℂ_[p]) u := by
  induction k with
  | zero =>
    simp only [pow_zero]
    exact ((hH q hq hΔ).2 1).2 ⟨0, by simp⟩
  | succ k ih => rw [pow_succ, (hH q hq hΔ).1, ih, succ_nsmul]

theorem val_nsmul {A : Type} [AddCommGroup A] (m a : ℕ) (t : A) (h : m • t = 0) :
    ((a : ZMod m).val) • t = a • t := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [ZMod.val_natCast]
  · have : NeZero m := ⟨hm.ne'⟩
    rw [ZMod.val_natCast]
    have h0 : (m * (a / m)) • t = 0 := by
      rw [mul_nsmul, h, nsmul_zero]
    conv_rhs => rw [← Nat.mod_add_div a m, add_nsmul, h0, add_zero]

theorem map_gal (M : Fld) (W : WeierstrassCurve Qb) (hO : EllipticTateModule.IsEllipticCurveOver M W) (g : G) (hg : g ∈ Gal M) :
    W.map (g : Qb →+* Qb) = W := by
  have key : ∀ x ∈ M, g x = x := fun x hx =>
    (IntermediateField.mem_fixingSubgroup_iff M g).1 hg x hx
  ext <;> simp [key _ hO.a₁, key _ hO.a₂, key _ hO.a₃, key _ hO.a₄, key _ hO.a₆]

theorem comp_res (j : Qb →+* Ql p) (γ : PadicHodge.Γ p) :
    (γ : PadicHodge.Qp p →+* PadicHodge.Qp p).comp j = j.comp (PadicHodge.res j γ : Qb →+* Qb) := by
  ext x; simp [PadicHodge.res_spec]

theorem map_j (M : Fld) (W : WeierstrassCurve Qb) (hO : EllipticTateModule.IsEllipticCurveOver M W) (j : Qb →+* Ql p) (γ : PadicHodge.Γ p)
    (hg : PadicHodge.res j γ ∈ Gal M) : (W.map j).map (γ : PadicHodge.Qp p →+* PadicHodge.Qp p) = W.map j := by
  rw [WeierstrassCurve.map_map, comp_res, ← WeierstrassCurve.map_map, map_gal M W hO _ hg]

theorem map_E (W₀ E : WeierstrassCurve (PadicHodge.Qp p)) (V : WeierstrassCurve.VariableChange (PadicHodge.Qp p)) (γ : PadicHodge.Γ p)
    (hE : V • W₀ = E) (hW : W₀.map (γ : PadicHodge.Qp p →+* PadicHodge.Qp p) = W₀) (hV : V.map (γ : PadicHodge.Qp p →+* PadicHodge.Qp p) = V) :
    E.map (γ : PadicHodge.Qp p →+* PadicHodge.Qp p) = E := by
  rw [← hE, ← WeierstrassCurve.map_variableChange, hW, hV]

theorem comp_σC (γ : PadicHodge.Γ p) :
    (PadicHodge.σC γ).comp (IteratedPthRoots.cj p) = (IteratedPthRoots.cj p).comp (γ : PadicHodge.Qp p →+* PadicHodge.Qp p) := by
  ext x; exact PadicHodge.σC_coe γ x

theorem map_Y (E : WeierstrassCurve (PadicHodge.Qp p)) (Y : WeierstrassCurve ℂ_[p]) (γ : PadicHodge.Γ p)
    (hE : E.map (γ : PadicHodge.Qp p →+* PadicHodge.Qp p) = E) (hY : E.map (IteratedPthRoots.cj p) = Y) : Y.map (PadicHodge.σC γ) = Y := by
  rw [← hY, WeierstrassCurve.map_map, comp_σC, ← WeierstrassCurve.map_map, hE]

theorem cont_σC (γ : PadicHodge.Γ p) : Continuous (PadicHodge.σC γ) :=
  (AddMonoidHomClass.isometry_of_norm (PadicHodge.σC γ) (PadicHodge.norm_σC γ)).continuous

theorem zpow_appr (c : ℤ_[p]) (n : ℕ) : PadicInt.toZModPow n c = (c.appr n : ZMod (p ^ n)) := rfl

end DeRhamReciprocity.N.TatePointContinuity
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DeRhamReciprocity.N.TatePointEquivariance

theorem pointMap_comp₂ {K₁ K₂ K₃ : Type} [Field K₁] [Field K₂] [Field K₃] (W₁ : WeierstrassCurve K₁)
    (W₂ : WeierstrassCurve K₂) (W₃ : WeierstrassCurve K₃) (σ : K₁ →+* K₂) (τ : K₂ →+* K₃)
    (h2 : W₁.map σ = W₂) (h3 : W₂.map τ = W₃) (P : EllipticTateModule.Pt W₁) :
    EllipticTateModule.pm W₂ W₃ τ (EllipticTateModule.pm W₁ W₂ σ P) = EllipticTateModule.pm W₁ W₃ (τ.comp σ) P := by
  subst h2 h3
  cases P with
  | zero => rfl
  | some x y h =>
    have h1 : (W₁.map σ).toAffine.Nonsingular (σ x) (σ y) :=
      (WeierstrassCurve.Affine.map_nonsingular (W := W₁.toAffine) σ.injective x y).2 h
    have h1' : ((W₁.map σ).map τ).toAffine.Nonsingular (τ (σ x)) (τ (σ y)) :=
      (WeierstrassCurve.Affine.map_nonsingular (W := (W₁.map σ).toAffine) τ.injective _ _).2 h1
    have h1'' : ((W₁.map σ).map τ).toAffine.Nonsingular ((τ.comp σ) x) ((τ.comp σ) y) := h1'
    simp only [EllipticTateModule.pm, dif_pos h1, dif_pos h1'']
    rw [dif_pos h1']
    rfl

variable {p : ℕ} [Fact p.Prime]

theorem f1_eqv (M : Fld) (W : WeierstrassCurve Qb) (hO : EllipticTateModule.IsEllipticCurveOver M W) (j : Qb →+* Ql p) (γ : PadicHodge.Γ p)
    (hg : PadicHodge.res j γ ∈ Gal M) (P : EllipticTateModule.Pt W) :
    EllipticTateModule.pm W (W.map j) j (EllipticTateModule.act W (PadicHodge.res j γ) P) =
      EllipticTateModule.pm (W.map j) (W.map j) (γ : PadicHodge.Qp p →+* PadicHodge.Qp p) (EllipticTateModule.pm W (W.map j) j P) := by
  have e1 := pointMap_comp₂ W W (W.map j) (PadicHodge.res j γ : Qb →+* Qb) j (TatePointContinuity.map_gal M W hO _ hg) rfl P
  have e2 := pointMap_comp₂ W (W.map j) (W.map j) j (γ : PadicHodge.Qp p →+* PadicHodge.Qp p) rfl
    (TatePointContinuity.map_j M W hO j γ hg) P
  rw [e2, TatePointContinuity.comp_res, ← e1]
  rfl

theorem f3_eqv (E : WeierstrassCurve (PadicHodge.Qp p)) (Y : WeierstrassCurve ℂ_[p]) (γ : PadicHodge.Γ p)
    (hE : E.map (γ : PadicHodge.Qp p →+* PadicHodge.Qp p) = E) (hY : E.map (IteratedPthRoots.cj p) = Y) (R : EllipticTateModule.Pt E) :
    EllipticTateModule.pm E Y (IteratedPthRoots.cj p) (EllipticTateModule.pm E E (γ : PadicHodge.Qp p →+* PadicHodge.Qp p) R) =
      EllipticTateModule.pm Y Y (PadicHodge.σC γ) (EllipticTateModule.pm E Y (IteratedPthRoots.cj p) R) := by
  rw [pointMap_comp₂ E E Y _ _ hE hY, pointMap_comp₂ E Y Y _ _ hY (TatePointContinuity.map_Y E Y γ hE hY), TatePointContinuity.comp_σC]

theorem psi_holds : IteratedPthRoots.Psi p := by
  intro M W j E V Y hO hE hY
  have hPM := EllipticTateModule.pointMap_additivity_holds
  obtain ⟨i1, a1, -⟩ := (hPM Qb (Ql p) W).1 j (W.map j) rfl
  obtain ⟨e, -, he⟩ := (hPM (PadicHodge.Qp p) (PadicHodge.Qp p) (W.map j)).2 V E hE.symm
  obtain ⟨i3, a3, -⟩ := (hPM (PadicHodge.Qp p) ℂ_[p] E).1 (IteratedPthRoots.cj p) Y hY.symm
  refine ⟨AddMonoidHom.mk' (fun P => EllipticTateModule.pm E Y (IteratedPthRoots.cj p) (e.symm (EllipticTateModule.pm W (W.map j) j P)))
    (fun P Q => by simp only [a1, map_add, a3]), ?_, ?_⟩
  · intro P Q h
    exact i1 (e.symm.injective (i3 h))
  · intro γ hg hV P
    have hW := TatePointContinuity.map_j M W hO j γ hg
    have hEγ := TatePointContinuity.map_E _ E V γ hE hW hV
    show EllipticTateModule.pm E Y (IteratedPthRoots.cj p) (e.symm (EllipticTateModule.pm W (W.map j) j (EllipticTateModule.act W (PadicHodge.res j γ) P))) = _
    rw [f1_eqv M W hO j γ hg]
    have h2 : ∀ Q, e.symm (EllipticTateModule.pm (W.map j) (W.map j) (γ : PadicHodge.Qp p →+* PadicHodge.Qp p) Q) =
        EllipticTateModule.pm E E (γ : PadicHodge.Qp p →+* PadicHodge.Qp p) (e.symm Q) := by
      intro Q
      apply e.injective
      rw [he _ hW hV, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    rw [h2, f3_eqv E Y γ hEγ hY]
    rfl

end DeRhamReciprocity.N.TatePointEquivariance
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DeRhamReciprocity.N.TateModuleBasis
variable {p : ℕ} [Fact p.Prime]

section
variable (qC : ℂ_[p]ˣ) (qsC ζC : ℕ → ℂ_[p]ˣ)

def tt (n : ℕ) (i : Fin 2) : EllipticTateModule.Pt (TateCurveTheta.curveCondition (qC : ℂ_[p])) := TateCurveTheta.tpt (qC : ℂ_[p]) (![ζC n, qsC n] i)

variable {qC qsC ζC}

theorem compatibleRoot_pow_prime_pow (h0 : qsC 0 = qC) (hqs : ∀ n, qsC (n + 1) ^ p = qsC n) (n : ℕ) : qsC n ^ (p ^ n) = qC := by
  induction n with
  | zero => simp [h0]
  | succ n ih => rw [pow_succ', pow_mul, hqs, ih]

theorem tt_tors (hH : TateCurveTheta.Hom p) (hq : ‖(qC : ℂ_[p])‖ < 1) (hΔ : (TateCurveTheta.curveCondition (qC : ℂ_[p])).Δ ≠ 0)
    (h0 : qsC 0 = qC) (hqs : ∀ n, qsC (n + 1) ^ p = qsC n) (hζ : ∀ n, IsPrimitiveRoot (ζC n) (p ^ n))
    (n : ℕ) (i : Fin 2) : p ^ n • tt qC qsC ζC n i = 0 := by
  unfold tt
  rw [← TatePointContinuity.tatePoint_pow hH qC hq hΔ]
  apply ((hH qC hq hΔ).2 _).2
  fin_cases i
  · exact ⟨0, by simp [(hζ n).pow_eq_one]⟩
  · exact ⟨1, by simp [compatibleRoot_pow_prime_pow h0 hqs]⟩

structure TateParameterHypotheses (qC : ℂ_[p]ˣ) (qsC ζC : ℕ → ℂ_[p]ˣ) : Prop where
  hq : ‖(qC : ℂ_[p])‖ < 1
  hΔ : (TateCurveTheta.curveCondition (qC : ℂ_[p])).Δ ≠ 0
  h0 : qsC 0 = qC
  hqs : ∀ n, qsC (n + 1) ^ p = qsC n
  hζ : ∀ n, IsPrimitiveRoot (ζC n) (p ^ n)
  hζs : ∀ n, ζC (n + 1) ^ p = ζC n

variable (hH : TateCurveTheta.Hom p) (hP : TateParameterHypotheses qC qsC ζC) (hS : IteratedPthRoots.InjectiveOntoPrimePowerTorsion p)
  {W : WeierstrassCurve Qb} (hW : W.Δ ≠ 0) (ψ : EllipticTateModule.Pt W →+ EllipticTateModule.Pt (TateCurveTheta.curveCondition (qC : ℂ_[p])))
  (hψ : Function.Injective ψ)
include hH hP hS hW hψ

theorem ex_pre (n : ℕ) (i : Fin 2) : ∃ P, p ^ n • P = 0 ∧ ψ P = tt qC qsC ζC n i :=
  hS W _ ψ hW hP.hΔ hψ n _ (tt_tors hH hP.hq hP.hΔ hP.h0 hP.hqs hP.hζ n i)

def eb (n : ℕ) (i : Fin 2) : EllipticTateModule.Pt W := Classical.choose (ex_pre hH hP hS hW ψ hψ n i)

theorem eb_torsion_and_map_eq_tt (n : ℕ) (i : Fin 2) : p ^ n • eb hH hP hS hW ψ hψ n i = 0 ∧
    ψ (eb hH hP hS hW ψ hψ n i) = tt qC qsC ζC n i :=
  Classical.choose_spec (ex_pre hH hP hS hW ψ hψ n i)

theorem bas_eb_of_tor (hT : IteratedPthRoots.Tor p) : EllipticTateModule.Bas p (eb hH hP hS hW ψ hψ) where
  zero i := by simpa using (eb_torsion_and_map_eq_tt hH hP hS hW ψ hψ 0 i).1
  succ n i := by
    apply hψ
    rw [map_nsmul, (eb_torsion_and_map_eq_tt hH hP hS hW ψ hψ _ i).2, (eb_torsion_and_map_eq_tt hH hP hS hW ψ hψ _ i).2]
    unfold tt
    rw [← TatePointContinuity.tatePoint_pow hH qC hP.hq hP.hΔ]
    fin_cases i
    · simp [hP.hζs]
    · simp [hP.hqs]
  span n P hP' := by
    obtain ⟨a, b, hab⟩ := (hT hH qC qsC ζC hP.hq hP.hΔ hP.h0 hP.hqs hP.hζ n).1 (ψ P)
      (by rw [← map_nsmul, hP', map_zero])
    refine ⟨![a, b], hψ ?_⟩
    rw [hab, map_sum, Fin.sum_univ_two]
    simp only [map_zsmul, (eb_torsion_and_map_eq_tt hH hP hS hW ψ hψ _ _).2]
    rfl
  free n c hc := by
    have h := congrArg ψ hc
    rw [map_sum, Fin.sum_univ_two, map_zero] at h
    simp only [map_zsmul, (eb_torsion_and_map_eq_tt hH hP hS hW ψ hψ _ _).2] at h
    have := (hT hH qC qsC ζC hP.hq hP.hΔ hP.h0 hP.hqs hP.hζ n).2 (c 0) (c 1) h
    intro i; fin_cases i
    · exact this.1
    · exact this.2

theorem mx_eb_upper_triangular (f : EllipticTateModule.Pt W → EllipticTateModule.Pt W) (a c : ℤ_[p])
    (hfz : ∀ n, ψ (f (eb hH hP hS hW ψ hψ n 0)) =
      TateCurveTheta.tpt (qC : ℂ_[p]) (ζC n ^ (PadicInt.toZModPow n a).val))
    (hfq : ∀ n, ψ (f (eb hH hP hS hW ψ hψ n 1)) = TateCurveTheta.tpt (qC : ℂ_[p]) (ζC n ^ c.appr n * qsC n)) :
    EllipticTateModule.Mx p (eb hH hP hS hW ψ hψ) f !![a, c; 0, 1] := by
  intro n j'
  have ht := tt_tors hH hP.hq hP.hΔ hP.h0 hP.hqs hP.hζ n
  apply hψ
  rw [map_sum, Fin.sum_univ_two]
  simp only [map_nsmul, (eb_torsion_and_map_eq_tt hH hP hS hW ψ hψ _ _).2]
  obtain rfl | rfl : j' = 0 ∨ j' = 1 := by fin_cases j' <;> simp
  · rw [hfz, TatePointContinuity.tatePoint_pow hH qC hP.hq hP.hΔ]
    simp [tt]
  · rw [hfq, (hH qC hP.hq hP.hΔ).1, TatePointContinuity.tatePoint_pow hH qC hP.hq hP.hΔ]
    have e1 := TatePointContinuity.val_nsmul (p ^ n) (c.appr n) _ (ht 0)
    have e2 := TatePointContinuity.val_nsmul (p ^ n) 1 _ (ht 1)
    rw [Nat.cast_one, one_nsmul] at e2
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, map_one, TatePointContinuity.zpow_appr]
    rw [e1, e2]
    rfl

end
end DeRhamReciprocity.N.TateModuleBasis
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DeRhamReciprocity.N.TateUniformizationConjugation
variable {p : ℕ} [Fact p.Prime]

theorem units_map_completionMapToCp (γ : PadicHodge.Γ p) (x y : PadicHodge.Qp p) (hx : x ≠ 0) (hy : y ≠ 0) (h : γ x = y) :
    Units.map (PadicHodge.σC γ).toMonoidHom (Units.mk0 (IteratedPthRoots.cj p x) ((map_ne_zero _).2 hx)) =
      Units.mk0 (IteratedPthRoots.cj p y) ((map_ne_zero _).2 hy) := by
  ext
  simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, Units.val_mk0]
  rw [← h]
  exact PadicHodge.σC_coe γ x

theorem vmap (V : WeierstrassCurve.VariableChange (PadicHodge.Qp p)) (γ : PadicHodge.Γ p)
    (h : ∀ x ∈ ({(V.u : PadicHodge.Qp p), V.r, V.s, V.t} : Finset (PadicHodge.Qp p)), γ x = x) :
    V.map (γ : PadicHodge.Qp p →+* PadicHodge.Qp p) = V := by
  ext <;> simp [WeierstrassCurve.VariableChange.map, h]

theorem asm (htex : EllipticTateModule.T.TateModuleExistence) (hta : EllipticTateModule.T.TA)
    (hK : ∀ (p : ℕ) [Fact p.Prime], TateCurveTheta.ThetaFunctionProperties p ∧ TateCurveTheta.Hom p ∧ TateCurveTheta.Jsl p ∧ TateCurveTheta.Eqv p)
    (hA : ∀ (p : ℕ) [Fact p.Prime], IteratedPthRoots.All p) : TateModuleIsKummerExtension := by
  intro p _
  obtain ⟨-, hH, hJ, hEv⟩ := hK p
  obtain ⟨hMdl, hOpn, hRts, hPsi, hTor, hEqP, hCyc, apply_eq_root_pow_mul, hSur⟩ := hA p
  obtain ⟨C, hC⟩ := hMdl hJ
  refine ⟨C, ?_⟩
  intro M W e ρ j hO hT hCj
  obtain ⟨q, E, V, hq0, hq1, hVE, hEY, hΔ⟩ := hC M W j hO hCj
  obtain ⟨qs, ζ, hqs0, hqs, hζ⟩ := hRts q hq0
  obtain ⟨ψ, hψ, hψe⟩ := hPsi M W j E V _ hO hVE hEY
  obtain ⟨H, hHo, hHM, hHs⟩ := hOpn j M {q, (V.u : PadicHodge.Qp p), V.r, V.s, V.t} hO.fd
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hqs_ne : ∀ n, qs n ≠ 0 := by
    intro n
    induction n with
    | zero => rw [hqs0]; exact hq0
    | succ n ih =>
      intro h; apply ih; rw [← hqs n, h, zero_pow hp0]
  have hζ_ne : ∀ n, ζ n ≠ 0 := fun n => (hζ n).1.ne_zero (pow_ne_zero _ hp0)
  let qC : ℂ_[p]ˣ := Units.mk0 (IteratedPthRoots.cj p q) ((map_ne_zero _).2 hq0)
  let qsC : ℕ → ℂ_[p]ˣ := fun n => Units.mk0 (IteratedPthRoots.cj p (qs n)) ((map_ne_zero _).2 (hqs_ne n))
  let ζC : ℕ → ℂ_[p]ˣ := fun n => Units.mk0 (IteratedPthRoots.cj p (ζ n)) ((map_ne_zero _).2 (hζ_ne n))
  have hP : TateModuleBasis.TateParameterHypotheses qC qsC ζC :=
    { hq := by simpa [qC, IteratedPthRoots.cj, ← PadicComplex.coe_eq, PadicComplex.norm_extends] using hq1
      hΔ := hΔ
      h0 := Units.ext (by simp [qsC, qC, hqs0])
      hqs := fun n => Units.ext (by simp [qsC, ← map_pow, hqs])
      hζ := fun n => IsPrimitiveRoot.coe_units_iff.1 ((hζ n).1.map_of_injective (IteratedPthRoots.cj p).injective)
      hζs := fun n => Units.ext (by simp [ζC, ← map_pow, (hζ n).2]) }
  let ψ' : EllipticTateModule.Pt W →+ EllipticTateModule.Pt (TateCurveTheta.curveCondition (qC : ℂ_[p])) := ψ
  have hB' := TateModuleBasis.bas_eb_of_tor hH hP hSur hO.ne ψ' hψ hTor
  obtain ⟨X, hX⟩ := ((hta p (EllipticTateModule.Pt W)).2 e hT.1).2.2.2.2.1 _ hB'
  have hq' : ∀ γ ∈ H, γ (qs 0) = qs 0 := fun γ hγ => by rw [hqs0]; exact hHs γ hγ q (by simp)
  let c : PadicHodge.Γ p → ℤ_[p] := fun γ => if h : γ (qs 0) = qs 0 then
    Classical.choose (apply_eq_root_pow_mul γ qs ζ (hqs_ne 0) h hqs hζ) else 0
  refine ⟨H, qs, ζ, X, c, hHo, hHM, hqs_ne 0, by rw [hqs0]; exact hq1, hq', hqs, hζ, ?_⟩
  intro γ hγ
  have hc : ∀ n, γ (qs n) = ζ n ^ (c γ).appr n * qs n := by
    simp only [c, dif_pos (hq' γ hγ)]
    exact Classical.choose_spec (apply_eq_root_pow_mul γ qs ζ (hqs_ne 0) (hq' γ hγ) hqs hζ)
  refine ⟨?_, hc⟩
  have hg := hHM γ hγ
  have hV : V.map (γ : PadicHodge.Qp p →+* PadicHodge.Qp p) = V :=
    vmap V γ (fun x hx => hHs γ hγ x (Finset.mem_insert_of_mem hx))
  have hW := TatePointContinuity.map_j M W hO j γ hg
  have hEγ := TatePointContinuity.map_E _ E V γ hVE hW hV
  have hYσ := TatePointContinuity.map_Y E _ γ hEγ hEY
  have hσq : PadicHodge.σC γ (qC : ℂ_[p]) = qC := by
    show PadicHodge.σC γ ((q : PadicHodge.Qp p) : ℂ_[p]) = ((q : PadicHodge.Qp p) : ℂ_[p])
    rw [PadicHodge.σC_coe, hHs γ hγ q (by simp)]
  have hpt : ∀ u, EllipticTateModule.pm _ _ (PadicHodge.σC γ) (TateCurveTheta.tpt (qC : ℂ_[p]) u) =
      TateCurveTheta.tpt (qC : ℂ_[p]) (Units.map (PadicHodge.σC γ).toMonoidHom u) := fun u =>
    hEqP hEv (PadicHodge.σC γ) qC u (TatePointContinuity.cont_σC γ) hP.hq hσq hYσ
  let f : EllipticTateModule.Pt W →+ EllipticTateModule.Pt W := AddMonoidHom.mk' (EllipticTateModule.act W (PadicHodge.res j γ)) ((htex M W hO).1 _ hg)
  have hspec := TateModuleBasis.eb_torsion_and_map_eq_tt hH hP hSur hO.ne ψ' hψ
  have hfz : ∀ n, ψ' (f (TateModuleBasis.eb hH hP hSur hO.ne ψ' hψ n 0)) = TateCurveTheta.tpt (qC : ℂ_[p])
      (ζC n ^ (PadicInt.toZModPow n (EllipticTateModule.ez p (PadicHodge.res j γ) : ℤ_[p])).val) := by
    intro n
    have h1 := hCyc j γ n (ζ n) (hζ n).1.pow_eq_one
    show ψ (EllipticTateModule.act W _ _) = _
    rw [hψe γ hg hV]
    show EllipticTateModule.pm (TateCurveTheta.curveCondition (qC : ℂ_[p])) (TateCurveTheta.curveCondition (qC : ℂ_[p])) (PadicHodge.σC γ) (ψ' _) = _
    rw [(hspec n 0).2]
    simp only [TateModuleBasis.tt, Matrix.cons_val_zero]
    rw [hpt, units_map_completionMapToCp γ (ζ n) _ (hζ_ne n) (pow_ne_zero _ (hζ_ne n)) h1]
    congr 1
    ext
    simp [ζC, map_pow]
  have hfq : ∀ n, ψ' (f (TateModuleBasis.eb hH hP hSur hO.ne ψ' hψ n 1)) = TateCurveTheta.tpt (qC : ℂ_[p])
      (ζC n ^ (c γ).appr n * qsC n) := by
    intro n
    show ψ (EllipticTateModule.act W _ _) = _
    rw [hψe γ hg hV]
    show EllipticTateModule.pm (TateCurveTheta.curveCondition (qC : ℂ_[p])) (TateCurveTheta.curveCondition (qC : ℂ_[p])) (PadicHodge.σC γ) (ψ' _) = _
    rw [(hspec n 1).2]
    simp only [TateModuleBasis.tt, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hpt, units_map_completionMapToCp γ (qs n) _ (hqs_ne n)
      (mul_ne_zero (pow_ne_zero _ (hζ_ne n)) (hqs_ne n)) (hc n)]
    congr 1
    ext
    simp [ζC, qsC, map_pow]
  have hMc := TateModuleBasis.mx_eb_upper_triangular hH hP hSur hO.ne ψ' hψ f (EllipticTateModule.ez p (PadicHodge.res j γ) : ℤ_[p]) (c γ) hfz hfq
  have hMρ : EllipticTateModule.Mx p e f (ρ (PadicHodge.res j γ)).val := hT.2 _ hg
  have hM' := hX f _ hMρ
  obtain ⟨M0, -, huniq⟩ := ((hta p (EllipticTateModule.Pt W)).2 _ hB').1 f
  rw [Units.val_mul, Units.val_mul]
  exact (huniq _ hM').trans (huniq _ hMc).symm

end DeRhamReciprocity.N.TateUniformizationConjugation
end
end
section

namespace DeRhamReciprocity.N.TateUniformizationAssembly

theorem tateUOf_of_all (hA : ∀ (p : ℕ) [Fact p.Prime], IteratedPthRoots.TateModelExists p ∧ IteratedPthRoots.OpenStabiliserSubgroupExists p ∧ IteratedPthRoots.Rts p ∧
    IteratedPthRoots.Tor p ∧ IteratedPthRoots.TatePointEquivariance₂ p ∧ IteratedPthRoots.Cyc p ∧ IteratedPthRoots.KummerCocycle₂ p ∧ IteratedPthRoots.InjectiveOntoPrimePowerTorsion p) : TateUOf := by
  intro htex hK
  refine TateUniformizationConjugation.asm htex EllipticTateModule.ta hK fun p _ => ?_
  obtain ⟨a, b, c, d, e, f, g, h⟩ := hA p
  exact ⟨a, b, c, TatePointEquivariance.psi_holds, d, e, f, g, h⟩

end DeRhamReciprocity.N.TateUniformizationAssembly

end
section

open scoped Classical
noncomputable section
namespace DeRhamReciprocity.TateCurveTheta
namespace TatePointInverse
variable {p : ℕ} [Fact p.Prime]

def inQ (q u : ℂ_[p]ˣ) : Prop := ∃ m : ℤ, u = q ^ m

theorem hasLaurentExpansion_add_mul {a b : ℤ → ℂ_[p]} {f g : ℂ_[p]ˣ → ℂ_[p]} (c : ℂ_[p]) (hf : HasL a f) (hg : HasL b g) :
    HasL (fun n => a n + c * b n) (fun u => f u + c * g u) := by
  intro u
  convert (hf u).add ((hg u).mul_left c) using 1
  funext n; ring

theorem thetaSpace_add_mul_mem {q : ℂ_[p]ˣ} {d : ℕ} {c : ℂ_[p]} {f g : ℂ_[p]ˣ → ℂ_[p]} (k : ℂ_[p])
    (hf : InV q d c f) (hg : InV q d c g) : InV q d c (fun u => f u + k * g u) := by
  obtain ⟨⟨a, ha⟩, hf2⟩ := hf
  obtain ⟨⟨b, hb⟩, hg2⟩ := hg
  refine ⟨⟨_, hasLaurentExpansion_add_mul k ha hb⟩, fun u => ?_⟩
  have h1 := hf2 u
  have h2 := hg2 u
  linear_combination h1 + k * h2

theorem thetaSpace_mul_mem (hL : LaurentSeriesProperties p) {q : ℂ_[p]ˣ} {d e : ℕ} {c c' : ℂ_[p]} {f g : ℂ_[p]ˣ → ℂ_[p]}
    (hf : InV q d c f) (hg : InV q e c' g) : InV q (d + e) (c * c') (fun u => f u * g u) := by
  obtain ⟨⟨a, ha⟩, hf2⟩ := hf
  obtain ⟨⟨b, hb⟩, hg2⟩ := hg
  refine ⟨⟨_, hL.1 a b f g ha hb⟩, fun u => ?_⟩
  have h1 := hf2 u
  have h2 := hg2 u
  show f (q * u) * g (q * u) * (u : ℂ_[p]) ^ (d + e) = c * c' * (f u * g u)
  rw [pow_add]
  linear_combination (g (q * u) * (u : ℂ_[p]) ^ e) * h1 + c * f u * h2

theorem theta_mem_thetaSpace (hT : ThetaFunctionProperties p) {q : ℂ_[p]ˣ} (hq : ‖(q:ℂ_[p])‖ < 1) :
    InV q 1 (-1) (fun u => thetaLogDerivIterate 0 (q:ℂ_[p]) u) := by
  have h := (hT q hq).2.1 1
  simpa using h

theorem theta_eq_zero_iff₂ (hT : ThetaFunctionProperties p) {q : ℂ_[p]ˣ} (hq : ‖(q:ℂ_[p])‖ < 1) (u : ℂ_[p]ˣ) :
    thetaLogDerivIterate 0 (q:ℂ_[p]) u = 0 ↔ inQ q u := (hT q hq).2.2.1 u

theorem eqn (hT : ThetaFunctionProperties p) (hO : Ode p) {q : ℂ_[p]ˣ} (hq : ‖(q:ℂ_[p])‖ < 1) {u : ℂ_[p]ˣ}
    (hu : thetaLogDerivIterate 0 (q:ℂ_[p]) u ≠ 0) :
    tateYCoordinate (q:ℂ_[p]) u ^ 2 = tateXCoordinate (q:ℂ_[p]) u ^ 3 - tateG2 (q:ℂ_[p]) / 4 * tateXCoordinate (q:ℂ_[p]) u - tateG3 (q:ℂ_[p]) / 4 := by
  have h := hO q hq u
  unfold tateXCoordinate tateYCoordinate
  field_simp
  linear_combination 4 * h

theorem tateCoordinates_nonsingular (hT : ThetaFunctionProperties p) (hO : Ode p) {q : ℂ_[p]ˣ} (hq : ‖(q:ℂ_[p])‖ < 1) (hΔ : (curveCondition (q:ℂ_[p])).Δ ≠ 0)
    {u : ℂ_[p]ˣ} (hu : thetaLogDerivIterate 0 (q:ℂ_[p]) u ≠ 0) :
    (curveCondition (q:ℂ_[p])).toAffine.Nonsingular (tateXCoordinate (q:ℂ_[p]) u) (tateYCoordinate (q:ℂ_[p]) u) := by
  rw [← WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ,
    WeierstrassCurve.Affine.equation_iff]
  have h := eqn hT hO hq hu
  simp only [curveCondition]
  linear_combination h

theorem inQ_zpow_mul_iff (q u : ℂ_[p]ˣ) (m : ℤ) : inQ q (q ^ m * u) ↔ inQ q u := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k - m, by rw [zpow_sub, ← hk, mul_comm (q ^ m) u, mul_inv_cancel_right]⟩
  · rintro ⟨k, hk⟩
    exact ⟨m + k, by rw [hk, zpow_add]⟩

theorem inv_mem_qPowers_iff (q u : ℂ_[p]ˣ) : inQ q u⁻¹ ↔ inQ q u := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨-k, by rw [zpow_neg, ← hk, inv_inv]⟩
  · rintro ⟨k, hk⟩
    exact ⟨-k, by rw [zpow_neg, hk]⟩

theorem xco_yco_zpow_mul (hT : ThetaFunctionProperties p) {q : ℂ_[p]ˣ} (hq : ‖(q:ℂ_[p])‖ < 1) (u : ℂ_[p]ˣ) (m : ℤ) :
    tateXCoordinate (q:ℂ_[p]) (q ^ m * u) = tateXCoordinate (q:ℂ_[p]) u ∧ tateYCoordinate (q:ℂ_[p]) (q ^ m * u) = tateYCoordinate (q:ℂ_[p]) u := by
  have hP := fun v => (hT q hq).2.2.2.2.2.2.2.2.2.2 v
  refine Int.induction_on m ?_ ?_ ?_
  · simp
  · intro i ih
    have e : q ^ ((i : ℤ) + 1) * u = q * (q ^ (i : ℤ) * u) := by rw [zpow_add_one]; group
    rw [e, (hP _).1, (hP _).2]
    exact ih
  · intro i ih
    have e : q ^ (-(i : ℤ)) * u = q * (q ^ (-(i : ℤ) - 1) * u) := by rw [zpow_sub_one]; group
    rw [e, (hP _).1, (hP _).2] at ih
    exact ih

theorem tatePoint_eq_some (hT : ThetaFunctionProperties p) (hO : Ode p) {q : ℂ_[p]ˣ} (hq : ‖(q:ℂ_[p])‖ < 1) (hΔ : (curveCondition (q:ℂ_[p])).Δ ≠ 0)
    {u : ℂ_[p]ˣ} (hu : thetaLogDerivIterate 0 (q:ℂ_[p]) u ≠ 0) :
    tpt (q:ℂ_[p]) u = .some _ _ (tateCoordinates_nonsingular hT hO hq hΔ hu) := by
  unfold tpt
  rw [dif_pos ⟨hu, tateCoordinates_nonsingular hT hO hq hΔ hu⟩]

theorem tatePoint_eq_zero_of_theta_eq_zero {q : ℂ_[p]ˣ} {u : ℂ_[p]ˣ} (hu : thetaLogDerivIterate 0 (q:ℂ_[p]) u = 0) : tpt (q:ℂ_[p]) u = 0 := by
  unfold tpt
  rw [dif_neg]
  exact fun h => h.1 hu

theorem some_eq {W : WeierstrassCurve.Affine ℂ_[p]} {x y x' y' : ℂ_[p]} (h : W.Nonsingular x y)
    (h' : W.Nonsingular x' y') (hx : x = x') (hy : y = y') : WeierstrassCurve.Affine.Point.some _ _ h = .some _ _ h' := by
  subst hx hy; rfl

theorem tpt_zpow_mul (hT : ThetaFunctionProperties p) (hO : Ode p) {q : ℂ_[p]ˣ} (hq : ‖(q:ℂ_[p])‖ < 1) (hΔ : (curveCondition (q:ℂ_[p])).Δ ≠ 0)
    (u : ℂ_[p]ˣ) (m : ℤ) : tpt (q:ℂ_[p]) (q ^ m * u) = tpt (q:ℂ_[p]) u := by
  by_cases hu : thetaLogDerivIterate 0 (q:ℂ_[p]) u = 0
  · have h2 : thetaLogDerivIterate 0 (q:ℂ_[p]) (q ^ m * u) = 0 := by
      rw [theta_eq_zero_iff₂ hT hq, inQ_zpow_mul_iff]; exact (theta_eq_zero_iff₂ hT hq u).1 hu
    rw [tatePoint_eq_zero_of_theta_eq_zero hu, tatePoint_eq_zero_of_theta_eq_zero h2]
  · have h2 : thetaLogDerivIterate 0 (q:ℂ_[p]) (q ^ m * u) ≠ 0 := by
      rw [Ne, theta_eq_zero_iff₂ hT hq, inQ_zpow_mul_iff, ← theta_eq_zero_iff₂ hT hq]; exact hu
    rw [tatePoint_eq_some hT hO hq hΔ hu, tatePoint_eq_some hT hO hq hΔ h2]
    exact some_eq _ _ (xco_yco_zpow_mul hT hq u m).1 (xco_yco_zpow_mul hT hq u m).2

theorem tatePoint_inv (hT : ThetaFunctionProperties p) (hO : Ode p) {q : ℂ_[p]ˣ} (hq : ‖(q:ℂ_[p])‖ < 1) (hΔ : (curveCondition (q:ℂ_[p])).Δ ≠ 0)
    (u : ℂ_[p]ˣ) : tpt (q:ℂ_[p]) u⁻¹ = -tpt (q:ℂ_[p]) u := by
  by_cases hu : thetaLogDerivIterate 0 (q:ℂ_[p]) u = 0
  · have h2 : thetaLogDerivIterate 0 (q:ℂ_[p]) u⁻¹ = 0 := by
      rw [theta_eq_zero_iff₂ hT hq, inv_mem_qPowers_iff]; exact (theta_eq_zero_iff₂ hT hq u).1 hu
    rw [tatePoint_eq_zero_of_theta_eq_zero hu, tatePoint_eq_zero_of_theta_eq_zero h2]; rfl
  · have h2 : thetaLogDerivIterate 0 (q:ℂ_[p]) u⁻¹ ≠ 0 := by
      rw [Ne, theta_eq_zero_iff₂ hT hq, inv_mem_qPowers_iff, ← theta_eq_zero_iff₂ hT hq]; exact hu
    rw [tatePoint_eq_some hT hO hq hΔ hu, tatePoint_eq_some hT hO hq hΔ h2, WeierstrassCurve.Affine.Point.neg_some]
    have hs := (hT q hq).2.2.2.2.2.2.2.2.2.1 u
    refine some_eq _ _ hs.1 ?_
    rw [hs.2]; simp [curveCondition]

theorem tatePoint_ne_zero {q : ℂ_[p]ˣ} (hT : ThetaFunctionProperties p) (hO : Ode p) (hq : ‖(q:ℂ_[p])‖ < 1) (hΔ : (curveCondition (q:ℂ_[p])).Δ ≠ 0)
    {u : ℂ_[p]ˣ} (hu : thetaLogDerivIterate 0 (q:ℂ_[p]) u ≠ 0) : tpt (q:ℂ_[p]) u ≠ 0 := by
  rw [tatePoint_eq_some hT hO hq hΔ hu]; exact WeierstrassCurve.Affine.Point.some_ne_zero _

end TatePointInverse
end DeRhamReciprocity.TateCurveTheta
end
end
section

open scoped Classical
noncomputable section
namespace DeRhamReciprocity.TateCurveTheta
namespace TateCoordinateVieta
open TatePointInverse
variable {p : ℕ} [Fact p.Prime]

theorem th_one (hT : ThetaFunctionProperties p) {q : ℂ_[p]ˣ} (hq : ‖(q:ℂ_[p])‖ < 1) : thetaLogDerivIterate 0 (q:ℂ_[p]) 1 = 0 :=
  (theta_eq_zero_iff₂ hT hq 1).2 ⟨0, by simp⟩

theorem xnum_eq_xco_mul_thk_sq {q u : ℂ_[p]ˣ} (hu : thetaLogDerivIterate 0 (q:ℂ_[p]) u ≠ 0) : tateXNumerator (q:ℂ_[p]) u = tateXCoordinate (q:ℂ_[p]) u * thetaLogDerivIterate 0 (q:ℂ_[p]) u ^ 2 := by
  rw [tateXCoordinate]; field_simp

theorem ynum_eq_yco_mul_thk_cube {q u : ℂ_[p]ˣ} (hu : thetaLogDerivIterate 0 (q:ℂ_[p]) u ≠ 0) : tateYNumerator (q:ℂ_[p]) u = tateYCoordinate (q:ℂ_[p]) u * thetaLogDerivIterate 0 (q:ℂ_[p]) u ^ 3 := by
  rw [tateYCoordinate]; field_simp

theorem theta_mul_theta_mem_thetaSpace (hL : LaurentSeriesProperties p) (hT : ThetaFunctionProperties p) {q : ℂ_[p]ˣ} (hq : ‖(q:ℂ_[p])‖ < 1) :
    InV q 2 1 (fun t => thetaLogDerivIterate 0 (q:ℂ_[p]) t * thetaLogDerivIterate 0 (q:ℂ_[p]) t) := by
  have h1 := thetaSpace_mul_mem hL (theta_mem_thetaSpace hT hq) (theta_mem_thetaSpace hT hq)
  have e : ((-1 : ℂ_[p]) * -1) = 1 := by norm_num
  rw [e] at h1
  exact h1

theorem xeq (hL : LaurentSeriesProperties p) (hT : ThetaFunctionProperties p) (hD : Div p) {q : ℂ_[p]ˣ} (hq : ‖(q:ℂ_[p])‖ < 1) {u v : ℂ_[p]ˣ}
    (hu : thetaLogDerivIterate 0 (q:ℂ_[p]) u ≠ 0) (hv : thetaLogDerivIterate 0 (q:ℂ_[p]) v ≠ 0) (h : tateXCoordinate (q:ℂ_[p]) u = tateXCoordinate (q:ℂ_[p]) v) :
    inQ q (u * v⁻¹) ∨ inQ q (u * v) := by
  set f : ℂ_[p]ˣ → ℂ_[p] := fun t => tateXNumerator (q:ℂ_[p]) t + (-tateXCoordinate (q:ℂ_[p]) v) * (thetaLogDerivIterate 0 (q:ℂ_[p]) t * thetaLogDerivIterate 0 (q:ℂ_[p]) t) with hfd
  have hf : InV q 2 1 f := thetaSpace_add_mul_mem _ (hT q hq).2.2.2.2.2.1 (theta_mul_theta_mem_thetaSpace hL hT hq)
  have hfv : f v = 0 := by simp only [hfd]; rw [xnum_eq_xco_mul_thk_sq hv]; ring
  have hfu : f u = 0 := by simp only [hfd]; rw [xnum_eq_xco_mul_thk_sq hu, h]; ring
  obtain ⟨g, hg, hfg⟩ := (hD q hq).1 1 1 f v one_ne_zero hf hfv
  by_cases huv : thetaLogDerivIterate 0 (q:ℂ_[p]) (u * v⁻¹) = 0
  · exact Or.inl ((theta_eq_zero_iff₂ hT hq _).1 huv)
  have hgu : g u = 0 := by
    have := hfg u
    rw [hfu] at this
    exact (mul_eq_zero.1 this.symm).resolve_left huv
  have hc : (-1 * ((v⁻¹ : ℂ_[p]ˣ) : ℂ_[p])) ≠ 0 := by simp
  obtain ⟨k, hk, hgk⟩ := (hD q hq).1 0 _ g u hc hg hgu
  rcases (hD q hq).2.1 _ k hk with h0 | ⟨m, κ, -, hcm, -⟩
  · exfalso
    have e1 := hfg 1
    rw [hgk 1, h0] at e1
    simp only [hfd, th_one hT hq] at e1
    simp at e1
    exact (hT q hq).2.2.2.2.2.2.2.1 e1
  · right
    refine ⟨-m, ?_⟩
    have e : (u * v)⁻¹ = q ^ m := by
      apply Units.ext
      rw [← hcm]
      simp [mul_comm]
    rw [zpow_neg, ← e, inv_inv]

theorem vieta {K : Type*} [Field K] {A B lam mu x1 x2 x3 : K} (h12 : x1 ≠ x2) (h13 : x1 ≠ x3)
    (h23 : x2 ≠ x3) (e1 : (lam * x1 + mu) ^ 2 = x1 ^ 3 + A * x1 + B)
    (e2 : (lam * x2 + mu) ^ 2 = x2 ^ 3 + A * x2 + B) (e3 : (lam * x3 + mu) ^ 2 = x3 ^ 3 + A * x3 + B) :
    x3 = lam ^ 2 - x1 - x2 := by
  have f12 : x1 ^ 2 + x1 * x2 + x2 ^ 2 + A - lam ^ 2 * (x1 + x2) - 2 * lam * mu = 0 := by
    have : (x1 - x2) * (x1 ^ 2 + x1 * x2 + x2 ^ 2 + A - lam ^ 2 * (x1 + x2) - 2 * lam * mu) = 0 := by
      linear_combination e2 - e1
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 h12)
  have f13 : x1 ^ 2 + x1 * x3 + x3 ^ 2 + A - lam ^ 2 * (x1 + x3) - 2 * lam * mu = 0 := by
    have : (x1 - x3) * (x1 ^ 2 + x1 * x3 + x3 ^ 2 + A - lam ^ 2 * (x1 + x3) - 2 * lam * mu) = 0 := by
      linear_combination e3 - e1
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 h13)
  have : (x2 - x3) * (x1 + x2 + x3 - lam ^ 2) = 0 := by linear_combination f12 - f13
  have h := (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 h23)
  linear_combination h

end TateCoordinateVieta
end DeRhamReciprocity.TateCurveTheta
end
end
section

open scoped Classical
noncomputable section
namespace DeRhamReciprocity.TateCurveTheta
namespace TatePointChord
open TatePointInverse TateCoordinateVieta
variable {p : ℕ} [Fact p.Prime]

theorem chord (hL : LaurentSeriesProperties p) (hT : ThetaFunctionProperties p) (hD : Div p) {q : ℂ_[p]ˣ} (hq : ‖(q:ℂ_[p])‖ < 1) {a b : ℂ_[p]ˣ}
    (ha : thetaLogDerivIterate 0 (q:ℂ_[p]) a ≠ 0) (hb : thetaLogDerivIterate 0 (q:ℂ_[p]) b ≠ 0) (h1 : ¬ inQ q (a * b⁻¹)) (lam mu : ℂ_[p])
    (hla : tateYCoordinate (q:ℂ_[p]) a = lam * tateXCoordinate (q:ℂ_[p]) a + mu) (hlb : tateYCoordinate (q:ℂ_[p]) b = lam * tateXCoordinate (q:ℂ_[p]) b + mu) :
    tateYNumerator (q:ℂ_[p]) (a * b)⁻¹ + (-lam) * (tateXNumerator (q:ℂ_[p]) (a * b)⁻¹ * thetaLogDerivIterate 0 (q:ℂ_[p]) (a * b)⁻¹) +
      (-mu) * (thetaLogDerivIterate 0 (q:ℂ_[p]) (a * b)⁻¹ * thetaLogDerivIterate 0 (q:ℂ_[p]) (a * b)⁻¹ * thetaLogDerivIterate 0 (q:ℂ_[p]) (a * b)⁻¹) = 0 := by
  set L : ℂ_[p]ˣ → ℂ_[p] := fun t => tateYNumerator (q:ℂ_[p]) t + (-lam) * (tateXNumerator (q:ℂ_[p]) t * thetaLogDerivIterate 0 (q:ℂ_[p]) t) +
      (-mu) * (thetaLogDerivIterate 0 (q:ℂ_[p]) t * thetaLogDerivIterate 0 (q:ℂ_[p]) t * thetaLogDerivIterate 0 (q:ℂ_[p]) t) with hLd
  have hx1 : InV q 3 (-1) (fun t => tateXNumerator (q:ℂ_[p]) t * thetaLogDerivIterate 0 (q:ℂ_[p]) t) := by
    have h := thetaSpace_mul_mem hL (hT q hq).2.2.2.2.2.1 (theta_mem_thetaSpace hT hq)
    rw [one_mul] at h
    exact h
  have hx2 : InV q 3 (-1) (fun t => thetaLogDerivIterate 0 (q:ℂ_[p]) t * thetaLogDerivIterate 0 (q:ℂ_[p]) t * thetaLogDerivIterate 0 (q:ℂ_[p]) t) := by
    have h := thetaSpace_mul_mem hL (theta_mul_theta_mem_thetaSpace hL hT hq) (theta_mem_thetaSpace hT hq)
    rw [one_mul] at h
    exact h
  have hLv : InV q 3 (-1) L := thetaSpace_add_mul_mem _ (thetaSpace_add_mul_mem _ (hT q hq).2.2.2.2.2.2.1 hx1) hx2
  have hLa : L a = 0 := by
    simp only [hLd]; rw [xnum_eq_xco_mul_thk_sq ha, ynum_eq_yco_mul_thk_cube ha, hla]; ring
  have hLb : L b = 0 := by
    simp only [hLd]; rw [xnum_eq_xco_mul_thk_sq hb, ynum_eq_yco_mul_thk_cube hb, hlb]; ring
  obtain ⟨g1, hg1, hLg1⟩ := (hD q hq).1 2 (-1) L a (by norm_num) hLv hLa
  have hba : thetaLogDerivIterate 0 (q:ℂ_[p]) (b * a⁻¹) ≠ 0 := by
    rw [Ne, theta_eq_zero_iff₂ hT hq, ← inv_mem_qPowers_iff, mul_inv, inv_inv, mul_comm]
    exact h1
  have hg1b : g1 b = 0 := by
    have := hLg1 b
    rw [hLb] at this
    exact (mul_eq_zero.1 this.symm).resolve_left hba
  have hc : (-(-1) * ((a⁻¹ : ℂ_[p]ˣ) : ℂ_[p])) ≠ 0 := by simp
  obtain ⟨g2, hg2, hg12⟩ := (hD q hq).1 1 _ g1 b hc hg1 hg1b
  have hg2' : InV q 1 (((-(a⁻¹ * b⁻¹) : ℂ_[p]ˣ) : ℂ_[p]) ) g2 := by
    convert hg2 using 2
    push_cast; ring
  obtain ⟨κ, hκ⟩ := (hD q hq).2.2 _ g2 hg2'
  have e : (a * b)⁻¹ * (-(-(a⁻¹ * b⁻¹)))⁻¹ = 1 := by
    rw [neg_neg, ← mul_inv, inv_eq_one, ← mul_inv, mul_inv_cancel]
  have := hLg1 (a * b)⁻¹
  rw [hg12, hκ, e, th_one hT hq] at this
  simpa [hLd] using this

end TatePointChord
end DeRhamReciprocity.TateCurveTheta
end
end
section

open scoped Classical
noncomputable section
namespace DeRhamReciprocity.TateCurveTheta
namespace TatePointCollinearSum
open TatePointInverse TateCoordinateVieta TatePointChord
variable {p : ℕ} [Fact p.Prime]

theorem tatePoint_mul_of_generic (hL : LaurentSeriesProperties p) (hT : ThetaFunctionProperties p) (hD : Div p) (hO : Ode p) {q : ℂ_[p]ˣ} (hq : ‖(q:ℂ_[p])‖ < 1)
    (hΔ : (curveCondition (q:ℂ_[p])).Δ ≠ 0) {a b : ℂ_[p]ˣ} (ha : ¬ inQ q a) (hb : ¬ inQ q b) (hab : ¬ inQ q (a * b))
    (h1 : ¬ inQ q (a * b⁻¹)) (h2 : ¬ inQ q (a ^ 2 * b)) (h3 : ¬ inQ q (a * b ^ 2)) :
    tpt (q:ℂ_[p]) (a * b) = tpt (q:ℂ_[p]) a + tpt (q:ℂ_[p]) b := by
  have ta : thetaLogDerivIterate 0 (q:ℂ_[p]) a ≠ 0 := fun h => ha ((theta_eq_zero_iff₂ hT hq a).1 h)
  have tb : thetaLogDerivIterate 0 (q:ℂ_[p]) b ≠ 0 := fun h => hb ((theta_eq_zero_iff₂ hT hq b).1 h)
  have tab : thetaLogDerivIterate 0 (q:ℂ_[p]) (a * b) ≠ 0 := fun h => hab ((theta_eq_zero_iff₂ hT hq _).1 h)
  have tw : thetaLogDerivIterate 0 (q:ℂ_[p]) (a * b)⁻¹ ≠ 0 := fun h => hab ((inv_mem_qPowers_iff q _).1 ((theta_eq_zero_iff₂ hT hq _).1 h))
  have x12 : tateXCoordinate (q:ℂ_[p]) a ≠ tateXCoordinate (q:ℂ_[p]) b := fun h => (xeq hL hT hD hq ta tb h).elim h1 hab
  have x13 : tateXCoordinate (q:ℂ_[p]) a ≠ tateXCoordinate (q:ℂ_[p]) (a * b) := fun h => (xeq hL hT hD hq tab ta h.symm).elim
    (fun h' => hb (by rwa [mul_comm a b, mul_inv_cancel_right] at h'))
    (fun h' => h2 (by rwa [mul_right_comm, ← pow_two] at h'))
  have x23 : tateXCoordinate (q:ℂ_[p]) b ≠ tateXCoordinate (q:ℂ_[p]) (a * b) := fun h => (xeq hL hT hD hq tab tb h.symm).elim
    (fun h' => ha (by rwa [mul_inv_cancel_right] at h'))
    (fun h' => h3 (by rwa [mul_assoc, ← pow_two] at h'))
  obtain ⟨lam, hlam⟩ : ∃ l : ℂ_[p], l = (tateYCoordinate (q:ℂ_[p]) a - tateYCoordinate (q:ℂ_[p]) b) / (tateXCoordinate (q:ℂ_[p]) a - tateXCoordinate (q:ℂ_[p]) b) := ⟨_, rfl⟩
  obtain ⟨mu, hmu⟩ : ∃ m : ℂ_[p], m = tateYCoordinate (q:ℂ_[p]) a - lam * tateXCoordinate (q:ℂ_[p]) a := ⟨_, rfl⟩
  have hl : lam * (tateXCoordinate (q:ℂ_[p]) a - tateXCoordinate (q:ℂ_[p]) b) = tateYCoordinate (q:ℂ_[p]) a - tateYCoordinate (q:ℂ_[p]) b := by
    rw [hlam, div_mul_cancel₀ _ (sub_ne_zero.2 x12)]
  have hla : tateYCoordinate (q:ℂ_[p]) a = lam * tateXCoordinate (q:ℂ_[p]) a + mu := by rw [hmu]; ring
  have hlb : tateYCoordinate (q:ℂ_[p]) b = lam * tateXCoordinate (q:ℂ_[p]) b + mu := by rw [hmu]; linear_combination hl
  have hch := chord hL hT hD hq ta tb h1 lam mu hla hlb
  rw [xnum_eq_xco_mul_thk_sq tw, ynum_eq_yco_mul_thk_cube tw] at hch
  have hw : tateYCoordinate (q:ℂ_[p]) (a * b)⁻¹ = lam * tateXCoordinate (q:ℂ_[p]) (a * b)⁻¹ + mu := by
    have h0 : thetaLogDerivIterate 0 (q:ℂ_[p]) (a * b)⁻¹ ^ 3 * (tateYCoordinate (q:ℂ_[p]) (a * b)⁻¹ - lam * tateXCoordinate (q:ℂ_[p]) (a * b)⁻¹ - mu) = 0 := by
      linear_combination hch
    have h00 := (mul_eq_zero.1 h0).resolve_left (pow_ne_zero 3 tw)
    linear_combination h00
  have hs := (hT q hq).2.2.2.2.2.2.2.2.2.1 (a * b)
  rw [hs.1, hs.2] at hw
  have ea := eqn hT hO hq ta
  have eb := eqn hT hO hq tb
  have eab := eqn hT hO hq tab
  have hx3 := vieta (A := -tateG2 (q:ℂ_[p]) / 4) (B := -tateG3 (q:ℂ_[p]) / 4) x12 x13 x23
    (by rw [← hla]; linear_combination ea) (by rw [← hlb]; linear_combination eb)
    (by rw [← hw]; linear_combination eab)
  rw [tatePoint_eq_some hT hO hq hΔ tab, tatePoint_eq_some hT hO hq hΔ ta, tatePoint_eq_some hT hO hq hΔ tb,
    WeierstrassCurve.Affine.Point.add_of_X_ne x12]
  apply some_eq
  · rw [WeierstrassCurve.Affine.slope_of_X_ne x12, ← hlam, hx3]
    simp only [WeierstrassCurve.Affine.addX, curveCondition]
    ring
  · rw [WeierstrassCurve.Affine.slope_of_X_ne x12, ← hlam]
    simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX, curveCondition]
    linear_combination -hw - lam * hx3 - hmu

end TatePointCollinearSum
end DeRhamReciprocity.TateCurveTheta
end
end
section

open scoped Classical
noncomputable section
namespace DeRhamReciprocity.TateCurveTheta
namespace TateGenericParameterChoice
variable {p : ℕ} [Fact p.Prime]

theorem sq_fin (c : ℂ_[p]) : {x : ℂ_[p] | x ^ 2 = c}.Countable := by
  refine Set.Finite.countable (Set.Finite.subset (Polynomial.nthRoots 2 c).toFinset.finite_toSet ?_)
  intro x hx
  simp only [Finset.mem_coe, Multiset.mem_toFinset]
  exact (Polynomial.mem_nthRoots (by norm_num)).2 hx

theorem not_countable_padicComplex : ¬ (Set.univ : Set ℂ_[p]).Countable := by
  intro h
  have h1 := continuum_le_cardinal_of_nontriviallyNormedField ℂ_[p]
  have h2 : Cardinal.mk ℂ_[p] ≤ Cardinal.aleph0 :=
    Cardinal.mk_le_aleph0_iff.2 (Set.countable_univ_iff.1 h)
  exact absurd (h1.trans h2) (not_le.2 Cardinal.aleph0_lt_continuum)

theorem choose_w (S : Set ℂ_[p]ˣ) (hS : S.Countable) : ∃ w : ℂ_[p]ˣ, w ∉ S ∧ w ^ 2 ∉ S := by
  set T : Set ℂ_[p] := {0} ∪ (Units.val '' S ∪ ⋃ s ∈ S, {x : ℂ_[p] | x ^ 2 = (s : ℂ_[p])}) with hT
  have hTc : T.Countable :=
    (Set.countable_singleton 0).union ((hS.image _).union (hS.biUnion fun s _ => sq_fin _))
  obtain ⟨x, hx⟩ : ∃ x, x ∉ T := by
    by_contra hc
    simp only [not_exists, not_not] at hc
    exact not_countable_padicComplex (hTc.mono fun y _ => hc y)
  have hx0 : x ≠ 0 := fun h => hx (Or.inl h)
  refine ⟨Units.mk0 x hx0, fun h => hx (Or.inr (Or.inl ⟨_, h, rfl⟩)), fun h => hx ?_⟩
  refine Or.inr (Or.inr (Set.mem_iUnion₂.2 ⟨_, h, ?_⟩))
  simp

end TateGenericParameterChoice
end DeRhamReciprocity.TateCurveTheta
end
end
section

open scoped Classical
noncomputable section
namespace DeRhamReciprocity.TateCurveTheta
namespace TatePointAdditivity
open TatePointInverse TatePointCollinearSum TateGenericParameterChoice
variable {p : ℕ} [Fact p.Prime]

theorem gen (hL : LaurentSeriesProperties p) (hT : ThetaFunctionProperties p) (hD : Div p) (hO : Ode p) {q : ℂ_[p]ˣ} (hq : ‖(q:ℂ_[p])‖ < 1)
    (hΔ : (curveCondition (q:ℂ_[p])).Δ ≠ 0) {u v : ℂ_[p]ˣ} (hu : ¬ inQ q u) (hv : ¬ inQ q v) (huv : ¬ inQ q (u * v)) :
    tpt (q:ℂ_[p]) (u * v) = tpt (q:ℂ_[p]) u + tpt (q:ℂ_[p]) v := by
  set A : Set ℂ_[p]ˣ := {1, u, u⁻¹, u ^ 2, u * v, u * v⁻¹, u * v ^ 2, (u * v)⁻¹, (u * v) ^ 2, u ^ 2 * v}
    with hA
  set S : Set ℂ_[p]ˣ := ⋃ a ∈ A, Set.range (fun m : ℤ => a⁻¹ * q ^ m) with hS
  have hSc : S.Countable := (Set.toFinite A).countable.biUnion fun a _ => Set.countable_range _
  obtain ⟨w, hw1, hw2⟩ := choose_w S hSc
  have key : ∀ (k : ℕ) (a : ℂ_[p]ˣ), (k = 1 ∨ k = 2) → a ∈ A → ∀ x, x = w ^ k * a → ¬ inQ q x := by
    rintro k a hk ha x hx ⟨m, hm⟩
    have e : w ^ k = a⁻¹ * q ^ m := by rw [← hm, hx, mul_comm (w ^ k) a, inv_mul_cancel_left]
    have hm' : w ^ k ∈ S := Set.mem_iUnion₂.2 ⟨a, ha, m, e.symm⟩
    rcases hk with rfl | rfl
    · exact hw1 (by simpa using hm')
    · exact hw2 hm'
  have t1 := tatePoint_mul_of_generic hL hT hD hO hq hΔ (a := w) (b := u)
    (key 1 1 (Or.inl rfl) (by simp [hA]) _ (by simp)) hu
    (key 1 u (Or.inl rfl) (by simp [hA]) _ (by simp))
    (key 1 u⁻¹ (Or.inl rfl) (by simp [hA]) _ (by simp))
    (key 2 u (Or.inr rfl) (by simp [hA]) _ rfl)
    (key 1 (u ^ 2) (Or.inl rfl) (by simp [hA]) _ (by simp))
  have t2 := tatePoint_mul_of_generic hL hT hD hO hq hΔ (a := w * u) (b := v)
    (key 1 u (Or.inl rfl) (by simp [hA]) _ (by simp)) hv
    (key 1 (u * v) (Or.inl rfl) (by simp [hA]) _ (Units.ext (by push_cast; ring)))
    (key 1 (u * v⁻¹) (Or.inl rfl) (by simp [hA]) _ (Units.ext (by push_cast; ring)))
    (key 2 (u ^ 2 * v) (Or.inr rfl) (by simp [hA]) _ (Units.ext (by push_cast; ring)))
    (key 1 (u * v ^ 2) (Or.inl rfl) (by simp [hA]) _ (Units.ext (by push_cast; ring)))
  have t3 := tatePoint_mul_of_generic hL hT hD hO hq hΔ (a := w) (b := u * v)
    (key 1 1 (Or.inl rfl) (by simp [hA]) _ (by simp)) huv
    (key 1 (u * v) (Or.inl rfl) (by simp [hA]) _ (by simp))
    (key 1 (u * v)⁻¹ (Or.inl rfl) (by simp [hA]) _ (by simp))
    (key 2 (u * v) (Or.inr rfl) (by simp [hA]) _ rfl)
    (key 1 ((u * v) ^ 2) (Or.inl rfl) (by simp [hA]) _ (by simp))
  rw [← mul_assoc, t2, t1, add_assoc] at t3
  exact (add_left_cancel t3).symm

end TatePointAdditivity

variable (p : ℕ) [Fact p.Prime]

theorem hom_of : LaurentSeriesProperties p → ThetaFunctionProperties p → Div p → Ode p → Hom p := by
  intro hL hT hD hO q hq hΔ
  refine ⟨fun u v => ?_, fun u => ?_⟩
  · by_cases hu : TatePointInverse.inQ q u
    · obtain ⟨m, rfl⟩ := hu
      rw [TatePointInverse.tpt_zpow_mul hT hO hq hΔ v m, TatePointInverse.tatePoint_eq_zero_of_theta_eq_zero ((TatePointInverse.theta_eq_zero_iff₂ hT hq _).2 ⟨m, rfl⟩), zero_add]
    by_cases hv : TatePointInverse.inQ q v
    · obtain ⟨m, rfl⟩ := hv
      rw [mul_comm, TatePointInverse.tpt_zpow_mul hT hO hq hΔ u m,
        TatePointInverse.tatePoint_eq_zero_of_theta_eq_zero ((TatePointInverse.theta_eq_zero_iff₂ hT hq _).2 ⟨m, rfl⟩), add_zero]
    by_cases huv : TatePointInverse.inQ q (u * v)
    · have h0 := TatePointInverse.tatePoint_eq_zero_of_theta_eq_zero ((TatePointInverse.theta_eq_zero_iff₂ hT hq _).2 huv)
      obtain ⟨m, hm⟩ := huv
      have e : v = q ^ m * u⁻¹ := by rw [← hm, mul_comm u v, mul_inv_cancel_right]
      rw [h0, e, TatePointInverse.tpt_zpow_mul hT hO hq hΔ, TatePointInverse.tatePoint_inv hT hO hq hΔ, add_neg_cancel]
    exact TatePointAdditivity.gen hL hT hD hO hq hΔ hu hv huv
  · constructor
    · intro h
      by_contra hn
      exact TatePointInverse.tatePoint_ne_zero hT hO hq hΔ (fun h0 => hn ((TatePointInverse.theta_eq_zero_iff₂ hT hq u).1 h0)) h
    · intro h
      exact TatePointInverse.tatePoint_eq_zero_of_theta_eq_zero ((TatePointInverse.theta_eq_zero_iff₂ hT hq u).2 h)

theorem hom_holds (hL : LaurentSeriesProperties p) (hT : ThetaFunctionProperties p) (hD : Div p) (hO : Ode p) : Hom p := hom_of p hL hT hD hO

end DeRhamReciprocity.TateCurveTheta

end
end
section

noncomputable section
namespace DeRhamReciprocity.TateCurveTheta.ThetaMomentBound
variable {p : ℕ} [Fact p.Prime]

def Gd (r0 : ℝ) (F : ℂ_[p] → ℂ_[p]) (F1 : ℂ_[p]) (B : ℝ) : Prop :=
  ∀ x y : ℂ_[p], ‖x‖ ≤ r0 → ‖y‖ ≤ r0 → ‖F x - F y - F1 * (x - y)‖ ≤ B * max ‖x‖ ‖y‖ * ‖x - y‖

def GdE (r0 : ℝ) (F : ℂ_[p] → ℂ_[p]) (F1 : ℂ_[p]) : Prop := ∃ B : ℝ, 0 ≤ B ∧ Gd r0 F F1 B

variable (p)
def FirstOrderExpansionMul : Prop := ∀ (r0 : ℝ) (F G : ℂ_[p] → ℂ_[p]) (F1 G1 : ℂ_[p]), r0 ≤ 1 → GdE r0 F F1 → GdE r0 G G1 →
  GdE r0 (fun x => F x * G x) (F 0 * G1 + F1 * G 0)
def ThetaSeriesFirstOrder : Prop := ∀ k : ℕ, GdE (1 / 2) (ssk k : ℂ_[p] → ℂ_[p]) ((3 / 2) ^ k - (-3 / 2) ^ k) ∧
  ssk k (0 : ℂ_[p]) = (-1 / 2) ^ k - (1 / 2) ^ k

end DeRhamReciprocity.TateCurveTheta.ThetaMomentBound
end
end
section

open Filter Topology
noncomputable section
namespace DeRhamReciprocity.TateCurveTheta.PadicThetaSummability

theorem ex_ge (n : ℤ) (N : ℕ) (h : 2 * N + 1 ≤ n.natAbs) : N * n.natAbs ≤ (n * (n - 1) / 2).toNat := by
  have ha : ((n.natAbs : ℕ) : ℤ) = |n| := Int.natCast_natAbs n
  have h1 : (n.natAbs : ℤ) * ((n.natAbs : ℤ) - 1) ≤ n * (n - 1) := by
    rw [ha]
    rcases abs_cases n with ⟨h2, _⟩ | ⟨h2, _⟩ <;> rw [h2] <;> nlinarith
  have h2 : (2 * N : ℤ) * n.natAbs ≤ (n.natAbs : ℤ) * ((n.natAbs : ℤ) - 1) := by
    have : (2 * N : ℤ) + 1 ≤ n.natAbs := by exact_mod_cast h
    nlinarith
  have h3 : (N : ℤ) * n.natAbs ≤ n * (n - 1) / 2 := by
    rw [Int.le_ediv_iff_mul_le (by norm_num)]; linarith
  have h4 : ((N * n.natAbs : ℕ) : ℤ) ≤ n * (n - 1) / 2 := by rw [Nat.cast_mul]; exact h3
  omega

theorem zpow_le_max (t : ℝ) (ht : 0 < t) (n : ℤ) : t ^ n ≤ (max t t⁻¹) ^ n.natAbs := by
  rcases Int.natAbs_eq n with h | h
  · rw [h, zpow_natCast, Int.natAbs_natCast]
    exact pow_le_pow_left₀ ht.le (le_max_left _ _) _
  · rw [h, zpow_neg, zpow_natCast, Int.natAbs_neg, Int.natAbs_natCast, ← inv_pow]
    exact pow_le_pow_left₀ (inv_pos.2 ht).le (le_max_right _ _) _

theorem tendsto_aux (ρ t : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ < 1) (ht : 0 < t) :
    Tendsto (fun n : ℤ => ρ ^ (n * (n - 1) / 2).toNat * t ^ n) cofinite (𝓝 0) := by
  set T := max t t⁻¹ with hT
  have hT0 : 0 < T := lt_of_lt_of_le ht (le_max_left _ _)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ρ ^ N * T ≤ 1 / 2 := by
    have : Tendsto (fun N : ℕ => ρ ^ N * T) atTop (𝓝 (0 * T)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).mul_const T
    rw [zero_mul] at this
    exact (this.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1 / 2))).exists
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K, hK⟩ : ∃ K : ℕ, (1 / 2 : ℝ) ^ K < ε :=
    exists_pow_lt_of_lt_one hε (by norm_num)
  rw [Filter.eventually_cofinite]
  apply ((Set.finite_Ioo (-(K + 2 * N + 1 : ℤ)) (K + 2 * N + 1)).subset)
  intro n hn
  simp only [Set.mem_ofPred_eq] at hn
  by_contra hc
  apply hn
  have ha : K + 2 * N + 1 ≤ n.natAbs := by
    simp only [Set.mem_Ioo, not_and_or, not_lt] at hc
    omega
  have hb : 0 ≤ ρ ^ (n * (n - 1) / 2).toNat * t ^ n := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hb]
  calc ρ ^ (n * (n - 1) / 2).toNat * t ^ n ≤ ρ ^ (N * n.natAbs) * T ^ n.natAbs := by
        apply mul_le_mul (pow_le_pow_of_le_one h0 h1.le (ex_ge n N (by omega)))
          (zpow_le_max t ht n) (zpow_nonneg ht.le _) (by positivity)
    _ = (ρ ^ N * T) ^ n.natAbs := by rw [pow_mul, mul_pow]
    _ ≤ (1 / 2) ^ n.natAbs := pow_le_pow_left₀ (by positivity) hN _
    _ ≤ (1 / 2) ^ K := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ < ε := hK

variable {p : ℕ} [Fact p.Prime]

theorem norm_term (q : ℂ_[p]) (u : ℂ_[p]ˣ) (c : ℤ → ℂ_[p]) (n : ℤ) :
    ‖c n * ((-1) ^ n * q ^ (n * (n - 1) / 2).toNat) * ((u ^ n : ℂ_[p]ˣ) : ℂ_[p])‖ =
      ‖c n‖ * (‖q‖ ^ (n * (n - 1) / 2).toNat * ‖(u : ℂ_[p])‖ ^ n) := by
  rw [norm_mul, norm_mul, norm_mul, Units.val_zpow_eq_zpow_val, norm_zpow, norm_zpow, norm_neg,
    norm_one, one_zpow, norm_pow, one_mul, mul_assoc]

theorem summable_bounded_mul_theta_term (q : ℂ_[p]) (hq : ‖q‖ < 1) (u : ℂ_[p]ˣ) (c : ℤ → ℂ_[p]) (M : ℝ)
    (hc : ∀ n, ‖c n‖ ≤ M) :
    Summable (fun n : ℤ => c n * ((-1) ^ n * q ^ (n * (n - 1) / 2).toNat) * ((u ^ n : ℂ_[p]ˣ) : ℂ_[p])) := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  have ht : 0 < ‖(u : ℂ_[p])‖ := norm_pos_iff.2 u.ne_zero
  have h := (tendsto_aux ‖q‖ ‖(u : ℂ_[p])‖ (norm_nonneg _) hq ht).const_mul M
  rw [mul_zero] at h
  apply squeeze_zero_norm _ h
  intro n
  rw [norm_term]
  exact mul_le_mul_of_nonneg_right (hc n) (by positivity)

theorem norm_intCast_pow_le_one (k : ℕ) (n : ℤ) : ‖((n : ℂ_[p]) ^ k)‖ ≤ 1 := by
  rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one ℂ_[p] n)

theorem norm_half_le (k : ℕ) (n : ℤ) : ‖((n : ℂ_[p]) - 1 / 2) ^ k‖ ≤ max 1 ‖(1 / 2 : ℂ_[p])‖ ^ k := by
  rw [norm_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max ?_ ?_)
  · exact IsUltrametricDist.norm_intCast_le_one ℂ_[p] n
  · rw [norm_neg]

theorem summable_pow_mul_theta_term (k : ℕ) (q : ℂ_[p]) (hq : ‖q‖ < 1) (u : ℂ_[p]ˣ) :
    Summable (fun n : ℤ => (n : ℂ_[p]) ^ k * ((-1) ^ n * q ^ (n * (n - 1) / 2).toNat) * ((u ^ n : ℂ_[p]ˣ) : ℂ_[p])) :=
  summable_bounded_mul_theta_term q hq u _ 1 (norm_intCast_pow_le_one k)

theorem summable_shifted_pow_mul_thetaCoeff (k : ℕ) (q : ℂ_[p]) (hq : ‖q‖ < 1) :
    Summable (fun n : ℤ => ((n : ℂ_[p]) - 1 / 2) ^ k * ((-1) ^ n * q ^ (n * (n - 1) / 2).toNat)) := by
  have h := summable_bounded_mul_theta_term q hq 1 _ _ (norm_half_le k)
  simpa using h

end DeRhamReciprocity.TateCurveTheta.PadicThetaSummability
end
end
section

noncomputable section
namespace DeRhamReciprocity.TateCurveTheta.PadicThetaEquivariance
open DeRhamReciprocity.TateCurveTheta.PadicThetaSummability
variable {p : ℕ} [Fact p.Prime]

theorem map_thk_of_continuous_of_fixed (s : ℂ_[p] →+* ℂ_[p]) (hs : Continuous s) (q : ℂ_[p]) (hq : ‖q‖ < 1) (hsq : s q = q)
    (u : ℂ_[p]ˣ) (k : ℕ) : s (thetaLogDerivIterate k q u) = thetaLogDerivIterate k q (Units.map s.toMonoidHom u) := by
  unfold thetaLogDerivIterate
  rw [(summable_pow_mul_theta_term k q hq u).map_tsum s hs]
  congr 1; funext n
  simp [Units.val_zpow_eq_zpow_val, map_zpow₀, hsq]

theorem map_ssk_of_continuous_of_fixed (s : ℂ_[p] →+* ℂ_[p]) (hs : Continuous s) (q : ℂ_[p]) (hq : ‖q‖ < 1) (hsq : s q = q)
    (k : ℕ) : s (ssk k q) = ssk k q := by
  unfold ssk
  rw [(summable_shifted_pow_mul_thetaCoeff k q hq).map_tsum s hs]
  congr 1; funext n
  simp [map_zpow₀, hsq, map_ofNat]

theorem map_alp_of_continuous_of_fixed (s : ℂ_[p] →+* ℂ_[p]) (hs : Continuous s) (q : ℂ_[p]) (hq : ‖q‖ < 1) (hsq : s q = q) :
    s (thetaThirdCoefficientRatio q) = thetaThirdCoefficientRatio q := by
  unfold thetaThirdCoefficientRatio; simp [map_div₀, map_ssk_of_continuous_of_fixed s hs q hq hsq, map_ofNat]

theorem map_tateXCoordinate (s : ℂ_[p] →+* ℂ_[p]) (hs : Continuous s) (q : ℂ_[p]) (hq : ‖q‖ < 1) (hsq : s q = q)
    (u : ℂ_[p]ˣ) : s (tateXCoordinate q u) = tateXCoordinate q (Units.map s.toMonoidHom u) := by
  unfold tateXCoordinate tateXNumerator
  simp [map_div₀, map_thk_of_continuous_of_fixed s hs q hq hsq, map_alp_of_continuous_of_fixed s hs q hq hsq, map_ofNat]

theorem map_tateYCoordinate (s : ℂ_[p] →+* ℂ_[p]) (hs : Continuous s) (q : ℂ_[p]) (hq : ‖q‖ < 1) (hsq : s q = q)
    (u : ℂ_[p]ˣ) : s (tateYCoordinate q u) = tateYCoordinate q (Units.map s.toMonoidHom u) := by
  unfold tateYCoordinate tateYNumerator
  simp [map_div₀, map_thk_of_continuous_of_fixed s hs q hq hsq, map_ofNat]

end DeRhamReciprocity.TateCurveTheta.PadicThetaEquivariance

end
end
section

open Filter Topology
noncomputable section
namespace DeRhamReciprocity.TateCurveTheta.PadicLipschitzInversion
open DeRhamReciprocity.TateCurveTheta.ThetaMomentBound
variable {p : ℕ} [Fact p.Prime]

theorem norm_sub_le_of_quadraticApprox {r0 B : ℝ} {F : ℂ_[p] → ℂ_[p]} {F1 : ℂ_[p]} (hr : r0 ≤ 1) (hB : 0 ≤ B) (h : Gd r0 F F1 B)
    {x y : ℂ_[p]} (hx : ‖x‖ ≤ r0) (hy : ‖y‖ ≤ r0) : ‖F x - F y‖ ≤ (‖F1‖ + B) * ‖x - y‖ := by
  have h1 := h x y hx hy
  have hm : max ‖x‖ ‖y‖ ≤ 1 := (max_le hx hy).trans hr
  have h2 : ‖F x - F y‖ ≤ ‖F x - F y - F1 * (x - y)‖ + ‖F1 * (x - y)‖ := by
    have := norm_add_le (F x - F y - F1 * (x - y)) (F1 * (x - y)); simpa using this
  rw [norm_mul] at h2
  have h3 : B * max ‖x‖ ‖y‖ * ‖x - y‖ ≤ B * ‖x - y‖ := by
    have := mul_le_mul_of_nonneg_left hm hB
    nlinarith [norm_nonneg (x - y)]
  nlinarith

theorem norm_sub_linear_le_of_quadraticApprox {r0 B : ℝ} {F : ℂ_[p] → ℂ_[p]} {F1 : ℂ_[p]} (h : Gd r0 F F1 B) (hr : 0 ≤ r0)
    {x : ℂ_[p]} (hx : ‖x‖ ≤ r0) : ‖F x - F 0 - F1 * x‖ ≤ B * ‖x‖ * ‖x‖ := by
  have := h x 0 hx (by simpa using hr)
  simpa [max_eq_left (norm_nonneg x)] using this

theorem solve {r0 BD BE r1 : ℝ} (hr01 : r0 ≤ 1) (D E : ℂ_[p] → ℂ_[p]) (D1 E1 ε : ℂ_[p])
    (hBD : 0 ≤ BD) (hBE : 0 ≤ BE) (hD : Gd r0 D D1 BD) (hE : Gd r0 E E1 BE) (hD0 : D 0 = 0)
    (hD1 : D1 ≠ 0) (hr1 : 0 ≤ r1) (hr1r0 : r1 ≤ r0) (hr1D : BD * r1 ≤ ‖D1‖ / 4)
    (K : Subfield ℂ_[p]) (hK : IsClosed (K : Set ℂ_[p])) (hKD : ∀ x ∈ K, D x ∈ K)
    (hKE : ∀ x ∈ K, E x ∈ K) (hD1K : D1 ∈ K) (hεK : ε ∈ K)
    (hε1 : ‖ε‖ * (‖E1‖ + BE) ≤ ‖D1‖ / 4) (hε2 : ‖ε‖ * ‖E 0‖ ≤ r1 * ‖D1‖ / 2) :
    ∃ q ∈ K, ‖q‖ ≤ r1 ∧ D q = ε * E q := by
  set T : ℂ_[p] → ℂ_[p] := fun x => (ε * E x - (D x - D1 * x)) / D1 with hT
  have hn1 : 0 < ‖D1‖ := norm_pos_iff.2 hD1
  have hlip : ∀ x y : ℂ_[p], ‖x‖ ≤ r1 → ‖y‖ ≤ r1 → ‖T x - T y‖ ≤ ‖x - y‖ / 2 := by
    intro x y hx hy
    have e1 : T x - T y = (ε * (E x - E y) - (D x - D y - D1 * (x - y))) / D1 := by
      simp only [hT]; field_simp; ring
    have h1 := norm_sub_le_of_quadraticApprox hr01 hBE hE (hx.trans hr1r0) (hy.trans hr1r0)
    have h2 := hD x y (hx.trans hr1r0) (hy.trans hr1r0)
    have hm : max ‖x‖ ‖y‖ ≤ r1 := max_le hx hy
    have h3 : ‖ε * (E x - E y) - (D x - D y - D1 * (x - y))‖ ≤ ‖D1‖ / 2 * ‖x - y‖ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul]
      have h4 : ‖ε‖ * ‖E x - E y‖ ≤ ‖ε‖ * ((‖E1‖ + BE) * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      have h5 : BD * max ‖x‖ ‖y‖ * ‖x - y‖ ≤ BD * r1 * ‖x - y‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hBD) (norm_nonneg _)
      nlinarith [norm_nonneg (x - y)]
    rw [e1, norm_div, div_le_iff₀ hn1]
    nlinarith
  set S : Set ℂ_[p] := {x | x ∈ K ∧ ‖x‖ ≤ r1} with hS
  have hSc : IsClosed S := hK.inter (isClosed_le continuous_norm continuous_const)
  have hT0 : ‖T 0‖ ≤ r1 / 2 := by
    simp only [hT, hD0, mul_zero, sub_zero, norm_div, norm_mul]
    rw [div_le_iff₀ hn1]; linarith
  have hmap : Set.MapsTo T S S := by
    intro x hx
    refine ⟨?_, ?_⟩
    · simp only [hT]
      exact K.div_mem (K.sub_mem (K.mul_mem hεK (hKE x hx.1))
        (K.sub_mem (hKD x hx.1) (K.mul_mem hD1K hx.1))) hD1K
    · have h0 : ‖(0 : ℂ_[p])‖ ≤ r1 := by simpa using hr1
      have := hlip x 0 hx.2 h0
      rw [sub_zero] at this
      calc ‖T x‖ = ‖(T x - T 0) + T 0‖ := by rw [sub_add_cancel]
        _ ≤ ‖T x - T 0‖ + ‖T 0‖ := norm_add_le _ _
        _ ≤ r1 := by linarith [hx.2]
  have hcon : ContractingWith (1 / 2 : NNReal) (hmap.restrict T S S) := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, ?_⟩
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    simp only [Set.MapsTo.val_restrict_apply]
    have := hlip a b a.2.2 b.2.2
    push_cast; linarith
  have h0S : (0 : ℂ_[p]) ∈ S := ⟨K.zero_mem, by simpa using hr1⟩
  obtain ⟨q, hqS, hq, -⟩ := hcon.exists_fixedPoint' hSc.isComplete hmap h0S (edist_ne_top _ _)
  refine ⟨q, hqS.1, hqS.2, ?_⟩
  have hq' : T q = q := hq
  simp only [hT] at hq'
  rw [div_eq_iff hD1] at hq'
  linear_combination -hq'

end DeRhamReciprocity.TateCurveTheta.PadicLipschitzInversion
end
end
section

noncomputable section
namespace DeRhamReciprocity.TateCurveTheta.FirstOrderExpansionAlgebra
open DeRhamReciprocity.TateCurveTheta.ThetaMomentBound DeRhamReciprocity.TateCurveTheta.PadicLipschitzInversion
variable {p : ℕ} [Fact p.Prime]

theorem hasQuadraticApprox_const (r0 : ℝ) (c : ℂ_[p]) : GdE r0 (fun _ => c) 0 :=
  ⟨0, le_rfl, fun x y _ _ => by simp⟩

theorem hasQuadraticApprox_id (r0 : ℝ) : GdE r0 (fun x : ℂ_[p] => x) 1 :=
  ⟨0, le_rfl, fun x y _ _ => by simp⟩

theorem hasQuadraticApprox_congr {r0 : ℝ} {F G : ℂ_[p] → ℂ_[p]} {F1 G1 : ℂ_[p]} (h : GdE r0 F F1) (hG : ∀ x, G x = F x)
    (h1 : G1 = F1) : GdE r0 G G1 := by
  obtain ⟨B, hB, h⟩ := h
  exact ⟨B, hB, fun x y hx hy => by rw [hG, hG, h1]; exact h x y hx hy⟩

theorem hasQuadraticApprox_add {r0 : ℝ} {F G : ℂ_[p] → ℂ_[p]} {F1 G1 : ℂ_[p]} (hF : GdE r0 F F1) (hG : GdE r0 G G1) :
    GdE r0 (fun x => F x + G x) (F1 + G1) := by
  obtain ⟨B, hB, hF⟩ := hF
  obtain ⟨C, hC, hG⟩ := hG
  refine ⟨B + C, by linarith, fun x y hx hy => ?_⟩
  have e : F x + G x - (F y + G y) - (F1 + G1) * (x - y) =
      (F x - F y - F1 * (x - y)) + (G x - G y - G1 * (x - y)) := by ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have := hF x y hx hy; have := hG x y hx hy
  nlinarith

theorem hasQuadraticApprox_const_mul {r0 : ℝ} {F : ℂ_[p] → ℂ_[p]} {F1 : ℂ_[p]} (c : ℂ_[p]) (hF : GdE r0 F F1) :
    GdE r0 (fun x => c * F x) (c * F1) := by
  obtain ⟨B, hB, hF⟩ := hF
  refine ⟨‖c‖ * B, by positivity, fun x y hx hy => ?_⟩
  have e : c * F x - c * F y - c * F1 * (x - y) = c * (F x - F y - F1 * (x - y)) := by ring
  rw [e, norm_mul, mul_assoc, mul_assoc]
  have := hF x y hx hy
  rw [mul_assoc] at this
  exact mul_le_mul_of_nonneg_left this (norm_nonneg c)

theorem hasQuadraticApprox_mul {r0 : ℝ} (hr : r0 ≤ 1) (hr0 : 0 ≤ r0) {F G : ℂ_[p] → ℂ_[p]} {F1 G1 : ℂ_[p]}
    (hF : GdE r0 F F1) (hG : GdE r0 G G1) :
    GdE r0 (fun x => F x * G x) (F 0 * G1 + F1 * G 0) := by
  obtain ⟨B, hB, hF⟩ := hF
  obtain ⟨C, hC, hG⟩ := hG
  set a := ‖F 0‖; set b := ‖F1‖; set c := ‖G 0‖; set e := ‖G1‖
  refine ⟨(a + b + B) * C + (c + e + C) * B + (b + B) * e + (e + C) * b, by positivity,
    fun x y hx hy => ?_⟩
  have h0 : ‖(0 : ℂ_[p])‖ ≤ r0 := by simpa using hr0
  set m := max ‖x‖ ‖y‖
  set d := ‖x - y‖
  have hxm : ‖x‖ ≤ m := le_max_left _ _
  have hym : ‖y‖ ≤ m := le_max_right _ _
  have hm1 : m ≤ 1 := (max_le hx hy).trans hr
  have hd : 0 ≤ d := norm_nonneg _
  have hm : 0 ≤ m := (norm_nonneg x).trans hxm
  have lF : ‖F x - F 0‖ ≤ (b + B) * m := by
    have := norm_sub_le_of_quadraticApprox hr hB hF hx h0; rw [sub_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_left hxm (by positivity))
  have lG : ‖G y - G 0‖ ≤ (e + C) * m := by
    have := norm_sub_le_of_quadraticApprox hr hC hG hy h0; rw [sub_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_left hym (by positivity))
  have nF : ‖F x‖ ≤ a + b + B := by
    have h1 : ‖F x‖ ≤ ‖F x - F 0‖ + a := by
      have := norm_add_le (F x - F 0) (F 0); rwa [sub_add_cancel] at this
    have : (b + B) * m ≤ (b + B) * 1 := mul_le_mul_of_nonneg_left hm1 (by positivity)
    linarith
  have nG : ‖G y‖ ≤ c + e + C := by
    have h1 : ‖G y‖ ≤ ‖G y - G 0‖ + c := by
      have := norm_add_le (G y - G 0) (G 0); rwa [sub_add_cancel] at this
    have : (e + C) * m ≤ (e + C) * 1 := mul_le_mul_of_nonneg_left hm1 (by positivity)
    linarith
  have eF := hF x y hx hy
  have eG := hG x y hx hy
  have iden : F x * G x - F y * G y - (F 0 * G1 + F1 * G 0) * (x - y) =
      F x * (G x - G y - G1 * (x - y)) + G y * (F x - F y - F1 * (x - y)) +
      (F x - F 0) * G1 * (x - y) + (G y - G 0) * F1 * (x - y) := by ring
  rw [iden]
  have t1 : ‖F x * (G x - G y - G1 * (x - y))‖ ≤ (a + b + B) * (C * m * d) := by
    rw [norm_mul]; exact mul_le_mul nF eG (norm_nonneg _) (by positivity)
  have t2 : ‖G y * (F x - F y - F1 * (x - y))‖ ≤ (c + e + C) * (B * m * d) := by
    rw [norm_mul]; exact mul_le_mul nG eF (norm_nonneg _) (by positivity)
  have t3 : ‖(F x - F 0) * G1 * (x - y)‖ ≤ (b + B) * m * e * d := by
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right lF (norm_nonneg _)) hd
  have t4 : ‖(G y - G 0) * F1 * (x - y)‖ ≤ (e + C) * m * b * d := by
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right lG (norm_nonneg _)) hd
  refine norm_add₄_le.trans ?_
  calc _ ≤ (a + b + B) * (C * m * d) + (c + e + C) * (B * m * d) + (b + B) * m * e * d +
        (e + C) * m * b * d := by linarith
    _ = _ := by ring

end DeRhamReciprocity.TateCurveTheta.FirstOrderExpansionAlgebra

namespace DeRhamReciprocity.TateCurveTheta.ThetaMomentBound
theorem firstOrderExpansionMul_holds (p : ℕ) [Fact p.Prime] : FirstOrderExpansionMul p := by
  intro r0 F G F1 G1 hr hF hG
  by_cases hr0 : 0 ≤ r0
  · exact FirstOrderExpansionAlgebra.hasQuadraticApprox_mul hr hr0 hF hG
  · refine ⟨0, le_rfl, fun x y hx _ => ?_⟩
    exact absurd ((norm_nonneg x).trans hx) hr0
end DeRhamReciprocity.TateCurveTheta.ThetaMomentBound
end
end
section

open Filter Topology
noncomputable section
namespace DeRhamReciprocity.TateCurveTheta.ThetaSeriesFirstJets
open DeRhamReciprocity.TateCurveTheta.ThetaMomentBound DeRhamReciprocity.TateCurveTheta.FirstOrderExpansionAlgebra
variable {p : ℕ} [Fact p.Prime]

def HasFirstOrderJet (F : ℂ_[p] → ℂ_[p]) (a a1 : ℂ_[p]) : Prop := F 0 = a ∧ GdE (1 / 2) F a1

theorem hasFirstOrderJet_mul {F G : ℂ_[p] → ℂ_[p]} {a a1 b b1 : ℂ_[p]} (hF : HasFirstOrderJet F a a1) (hG : HasFirstOrderJet G b b1) :
    HasFirstOrderJet (fun x => F x * G x) (a * b) (a * b1 + a1 * b) := by
  refine ⟨by simp [hF.1, hG.1], ?_⟩
  have := hasQuadraticApprox_mul (by norm_num) (by norm_num) hF.2 hG.2
  rwa [hF.1, hG.1] at this

theorem hasFirstOrderJet_add {F G : ℂ_[p] → ℂ_[p]} {a a1 b b1 : ℂ_[p]} (hF : HasFirstOrderJet F a a1) (hG : HasFirstOrderJet G b b1) :
    HasFirstOrderJet (fun x => F x + G x) (a + b) (a1 + b1) :=
  ⟨by simp [hF.1, hG.1], hasQuadraticApprox_add hF.2 hG.2⟩

theorem hasFirstOrderJet_const_mul {F : ℂ_[p] → ℂ_[p]} {a a1 : ℂ_[p]} (c : ℂ_[p]) (hF : HasFirstOrderJet F a a1) :
    HasFirstOrderJet (fun x => c * F x) (c * a) (c * a1) :=
  ⟨by simp [hF.1], hasQuadraticApprox_const_mul c hF.2⟩

theorem hasFirstOrderJet_sub {F G : ℂ_[p] → ℂ_[p]} {a a1 b b1 : ℂ_[p]} (hF : HasFirstOrderJet F a a1) (hG : HasFirstOrderJet G b b1) :
    HasFirstOrderJet (fun x => F x - G x) (a - b) (a1 - b1) := by
  have h := hasFirstOrderJet_add hF (hasFirstOrderJet_const_mul (-1) hG)
  refine ⟨by simp [hF.1, hG.1], hasQuadraticApprox_congr h.2 (fun x => by ring) (by ring)⟩

theorem jt_of_eq_of_eq {F : ℂ_[p] → ℂ_[p]} {a a1 b b1 : ℂ_[p]} (hF : HasFirstOrderJet F a a1) (ha : a = b) (ha1 : a1 = b1) :
    HasFirstOrderJet F b b1 := by subst ha ha1; exact hF

def thetaG2Numerator (x : ℂ_[p]) : ℂ_[p] := -2 * (ssk 5 x * ssk 1 x) + 10 / 3 * (ssk 3 x * ssk 3 x)
def thetaG3Numerator (x : ℂ_[p]) : ℂ_[p] := -(1 / 6) * (ssk 7 x * (ssk 1 x * ssk 1 x)) +
  7 / 6 * (ssk 3 x * (ssk 5 x * ssk 1 x)) - 35 / 27 * (ssk 3 x * (ssk 3 x * ssk 3 x))
def thetaDiscriminantNumerator (x : ℂ_[p]) : ℂ_[p] := thetaG2Numerator x * (thetaG2Numerator x * thetaG2Numerator x) - 27 * (thetaG3Numerator x * thetaG3Numerator x)
def thetaJInvariantNumerator (x : ℂ_[p]) : ℂ_[p] := 1728 * (thetaG2Numerator x * (thetaG2Numerator x * thetaG2Numerator x))

theorem jt_ssk_of_thetaSeriesFirstOrder (h : ThetaSeriesFirstOrder p) (k : ℕ) :
    HasFirstOrderJet (ssk k : ℂ_[p] → ℂ_[p]) ((-1 / 2) ^ k - (1 / 2) ^ k) ((3 / 2) ^ k - (-3 / 2) ^ k) :=
  ⟨(h k).2, (h k).1⟩

theorem exists_jt_thetaG2Numerator (h : ThetaSeriesFirstOrder p) : ∃ a1 : ℂ_[p], HasFirstOrderJet (thetaG2Numerator : ℂ_[p] → ℂ_[p]) (1 / 12) a1 := by
  have := hasFirstOrderJet_add (hasFirstOrderJet_const_mul (-2) (hasFirstOrderJet_mul (jt_ssk_of_thetaSeriesFirstOrder h 5) (jt_ssk_of_thetaSeriesFirstOrder h 1)))
    (hasFirstOrderJet_const_mul (10 / 3) (hasFirstOrderJet_mul (jt_ssk_of_thetaSeriesFirstOrder h 3) (jt_ssk_of_thetaSeriesFirstOrder h 3)))
  exact ⟨_, jt_of_eq_of_eq this (by norm_num) rfl⟩

theorem jt_dpol_and_exists_jt_epol (h : ThetaSeriesFirstOrder p) : HasFirstOrderJet (thetaDiscriminantNumerator : ℂ_[p] → ℂ_[p]) 0 1 ∧ ∃ e1 : ℂ_[p], HasFirstOrderJet (thetaJInvariantNumerator : ℂ_[p] → ℂ_[p]) 1 e1 := by
  have h2 := hasFirstOrderJet_add (hasFirstOrderJet_const_mul (-2) (hasFirstOrderJet_mul (jt_ssk_of_thetaSeriesFirstOrder h 5) (jt_ssk_of_thetaSeriesFirstOrder h 1)))
    (hasFirstOrderJet_const_mul (10 / 3) (hasFirstOrderJet_mul (jt_ssk_of_thetaSeriesFirstOrder h 3) (jt_ssk_of_thetaSeriesFirstOrder h 3)))
  have h3 := hasFirstOrderJet_sub (hasFirstOrderJet_add (hasFirstOrderJet_const_mul (-(1 / 6)) (hasFirstOrderJet_mul (jt_ssk_of_thetaSeriesFirstOrder h 7) (hasFirstOrderJet_mul (jt_ssk_of_thetaSeriesFirstOrder h 1) (jt_ssk_of_thetaSeriesFirstOrder h 1))))
    (hasFirstOrderJet_const_mul (7 / 6) (hasFirstOrderJet_mul (jt_ssk_of_thetaSeriesFirstOrder h 3) (hasFirstOrderJet_mul (jt_ssk_of_thetaSeriesFirstOrder h 5) (jt_ssk_of_thetaSeriesFirstOrder h 1)))))
    (hasFirstOrderJet_const_mul (35 / 27) (hasFirstOrderJet_mul (jt_ssk_of_thetaSeriesFirstOrder h 3) (hasFirstOrderJet_mul (jt_ssk_of_thetaSeriesFirstOrder h 3) (jt_ssk_of_thetaSeriesFirstOrder h 3))))
  have hd := hasFirstOrderJet_sub (hasFirstOrderJet_mul h2 (hasFirstOrderJet_mul h2 h2)) (hasFirstOrderJet_const_mul 27 (hasFirstOrderJet_mul h3 h3))
  have he := hasFirstOrderJet_const_mul 1728 (hasFirstOrderJet_mul h2 (hasFirstOrderJet_mul h2 h2))
  exact ⟨jt_of_eq_of_eq hd (by norm_num) (by norm_num), ⟨_, jt_of_eq_of_eq he (by norm_num) rfl⟩⟩

end DeRhamReciprocity.TateCurveTheta.ThetaSeriesFirstJets
end
end
section

noncomputable section
namespace DeRhamReciprocity.TateCurveTheta.TateCurveRationality
open DeRhamReciprocity.TateCurveTheta.ThetaMomentBound DeRhamReciprocity.TateCurveTheta.ThetaSeriesFirstJets
variable {p : ℕ} [Fact p.Prime]

theorem ssk_mem_closed_subfield (K : Subfield ℂ_[p]) (hK : IsClosed (K : Set ℂ_[p])) (k : ℕ) {x : ℂ_[p]} (hx : x ∈ K) :
    ssk k x ∈ K := by
  unfold ssk
  by_cases hs : Summable (fun n : ℤ => ((n : ℂ_[p]) - 1 / 2) ^ k * ((-1) ^ n * x ^ (n * (n - 1) / 2).toNat))
  · refine hK.mem_of_tendsto hs.hasSum (Filter.Eventually.of_forall fun s => K.sum_mem fun n _ => ?_)
    have h2 : (2 : ℂ_[p]) ∈ K := by simpa [one_add_one_eq_two] using K.add_mem K.one_mem K.one_mem
    exact K.mul_mem (K.pow_mem (K.sub_mem (intCast_mem K n) (K.div_mem K.one_mem h2)) _)
      (K.mul_mem (K.zpow_mem (K.neg_mem K.one_mem) n) (K.pow_mem hx _))
  · rw [tsum_eq_zero_of_not_summable hs]; exact K.zero_mem

theorem pol_mem (K : Subfield ℂ_[p]) (hK : IsClosed (K : Set ℂ_[p])) {x : ℂ_[p]} (hx : x ∈ K) :
    thetaDiscriminantNumerator x ∈ K ∧ thetaJInvariantNumerator x ∈ K ∧ thetaG2Numerator x ∈ K ∧ thetaG3Numerator x ∈ K ∧ ssk 1 x ∈ K := by
  have hm := fun k => ssk_mem_closed_subfield K hK k hx
  have c := fun r : ℚ => SubfieldClass.ratCast_mem K r
  have k1 : (-2 : ℂ_[p]) ∈ K := by simpa using c (-2)
  have k2 : (10 / 3 : ℂ_[p]) ∈ K := by simpa using c (10 / 3)
  have k3 : (-(1 / 6) : ℂ_[p]) ∈ K := by simpa using c (-(1 / 6))
  have k4 : (7 / 6 : ℂ_[p]) ∈ K := by simpa using c (7 / 6)
  have k5 : (35 / 27 : ℂ_[p]) ∈ K := by simpa using c (35 / 27)
  have k6 : (27 : ℂ_[p]) ∈ K := by simpa using c 27
  have k7 : (1728 : ℂ_[p]) ∈ K := by simpa using c 1728
  have h2 : thetaG2Numerator x ∈ K := K.add_mem (K.mul_mem k1 (K.mul_mem (hm 5) (hm 1)))
    (K.mul_mem k2 (K.mul_mem (hm 3) (hm 3)))
  have h3 : thetaG3Numerator x ∈ K := K.sub_mem (K.add_mem (K.mul_mem k3 (K.mul_mem (hm 7) (K.mul_mem (hm 1) (hm 1))))
    (K.mul_mem k4 (K.mul_mem (hm 3) (K.mul_mem (hm 5) (hm 1)))))
    (K.mul_mem k5 (K.mul_mem (hm 3) (K.mul_mem (hm 3) (hm 3))))
  exact ⟨K.sub_mem (K.mul_mem h2 (K.mul_mem h2 h2)) (K.mul_mem k6 (K.mul_mem h3 h3)),
    K.mul_mem k7 (K.mul_mem h2 (K.mul_mem h2 h2)), h2, h3, hm 1⟩

theorem g_eq {x : ℂ_[p]} (h : ssk 1 x ≠ 0) :
    tateG2 x = thetaG2Numerator x / ssk 1 x ^ 2 ∧ tateG3 x = thetaG3Numerator x / ssk 1 x ^ 3 := by
  unfold tateG2 tateG3 thetaThirdCoefficientRatio thetaFifthCoefficientRatio gam thetaG2Numerator thetaG3Numerator
  constructor <;> field_simp <;> ring

theorem crv_discriminant_and_c4_eq (x : ℂ_[p]) :
    (curveCondition x).Δ = tateG2 x ^ 3 - 27 * tateG3 x ^ 2 ∧ (curveCondition x).c₄ = 12 * tateG2 x := by
  constructor <;>
  simp [curveCondition, WeierstrassCurve.Δ, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈] <;> ring

theorem ne_of_close {u a : ℂ_[p]} (h : ‖u - a‖ < ‖a‖) : u ≠ 0 := by
  rintro rfl; simp at h

end DeRhamReciprocity.TateCurveTheta.TateCurveRationality
end
end
section

noncomputable section
namespace DeRhamReciprocity.TateCurveTheta.TateParameterOfJ
open DeRhamReciprocity.TateCurveTheta.ThetaMomentBound DeRhamReciprocity.TateCurveTheta.ThetaSeriesFirstJets DeRhamReciprocity.TateCurveTheta.TateCurveRationality DeRhamReciprocity.TateCurveTheta.PadicLipschitzInversion
variable {p : ℕ} [Fact p.Prime]

theorem jsl_of_thetaSeriesFirstOrder (h : ThetaSeriesFirstOrder p) : Jsl p := by
  obtain ⟨⟨hD0, BD, hBD, hD⟩, e1, hE0, BE, hBE, hE⟩ := jt_dpol_and_exists_jt_epol h
  obtain ⟨hs0, B1, hB1, hs⟩ := jt_ssk_of_thetaSeriesFirstOrder h 1
  have hs0' : ssk 1 (0 : ℂ_[p]) = -1 := by rw [hs0]; norm_num
  set a : ℝ := ‖((3 / 2 : ℂ_[p]) ^ 1 - (-3 / 2) ^ 1)‖ with ha
  have ha0 : 0 ≤ a := norm_nonneg _
  set L : ℝ := a + B1 + ‖e1‖ + BE + BD + 1 with hL
  have hL1 : 1 ≤ L := by have := norm_nonneg e1; have := norm_nonneg ((3 / 2 : ℂ_[p]) ^ 1 - (-3 / 2) ^ 1); linarith
  have hL0 : 0 < L := by linarith
  set r1 : ℝ := 1 / (4 * L) with hr1
  have hr1L : r1 * L = 1 / 4 := by rw [hr1]; field_simp
  have hr10 : 0 ≤ r1 := by positivity
  have hr1q : r1 ≤ 1 / 4 := by nlinarith
  refine ⟨8 * L ^ 2, fun K j hK hj hCj => ?_⟩
  have hjpos : 0 < ‖j‖ := lt_of_le_of_lt (by positivity) hCj
  have hj0 : j ≠ 0 := norm_pos_iff.1 hjpos
  have hεn : ‖j⁻¹‖ * (8 * L ^ 2) ≤ 1 := by
    rw [norm_inv, inv_mul_le_iff₀ hjpos]; linarith
  have hε0 : 0 ≤ ‖j⁻¹‖ := norm_nonneg _
  have hε1 : ‖j⁻¹‖ * (‖e1‖ + BE) ≤ ‖(1 : ℂ_[p])‖ / 4 := by
    rw [norm_one]
    have h1 : ‖e1‖ + BE ≤ 2 * L ^ 2 := by nlinarith [norm_nonneg e1, norm_nonneg ((3 / 2 : ℂ_[p]) ^ 1 - (-3 / 2) ^ 1)]
    nlinarith
  have hε2 : ‖j⁻¹‖ * ‖thetaJInvariantNumerator (0 : ℂ_[p])‖ ≤ r1 * ‖(1 : ℂ_[p])‖ / 2 := by
    rw [hE0, norm_one, mul_one, mul_one]
    have : r1 * (8 * L ^ 2) = 2 * L := by rw [hr1]; field_simp; ring
    nlinarith
  have hBDr : BD * r1 ≤ ‖(1 : ℂ_[p])‖ / 4 := by
    rw [norm_one]; have : BD ≤ L := by linarith [norm_nonneg e1, ha0]
    nlinarith
  obtain ⟨q, hqK, hqr, hDq⟩ := solve (r0 := 1 / 2) (by norm_num) thetaDiscriminantNumerator thetaJInvariantNumerator 1 e1 j⁻¹ hBD hBE hD hE hD0
    one_ne_zero hr10 (by linarith) hBDr K hK (fun x hx => (pol_mem K hK hx).1)
    (fun x hx => (pol_mem K hK hx).2.1) K.one_mem (K.inv_mem hj) hε1 hε2
  have hqr' : ‖q‖ ≤ 1 / 2 := by linarith
  have h00 : ‖(0 : ℂ_[p])‖ ≤ 1 / 2 := by simp
  have hLr : L * r1 = 1 / 4 := by linarith
  have hsq : ssk 1 q ≠ 0 := by
    apply ne_of_close (a := -1)
    have h1 := norm_sub_le_of_quadraticApprox (by norm_num) hB1 hs hqr' h00
    rw [sub_zero, hs0', ← ha] at h1
    rw [norm_neg, norm_one]
    have h2 : (a + B1) * ‖q‖ ≤ (a + B1) * r1 := mul_le_mul_of_nonneg_left hqr (by positivity)
    have h3 : (a + B1) * r1 ≤ L * r1 := mul_le_mul_of_nonneg_right (by linarith [norm_nonneg e1]) hr10
    linarith
  have hEq : thetaJInvariantNumerator q ≠ 0 := by
    apply ne_of_close (a := 1)
    have h1 := norm_sub_le_of_quadraticApprox (by norm_num) hBE hE hqr' h00
    rw [sub_zero, hE0] at h1
    rw [norm_one]
    have h2 : (‖e1‖ + BE) * ‖q‖ ≤ (‖e1‖ + BE) * r1 := mul_le_mul_of_nonneg_left hqr (by positivity)
    have h3 : (‖e1‖ + BE) * r1 ≤ L * r1 := mul_le_mul_of_nonneg_right (by linarith) hr10
    linarith
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [hD0, hE0, mul_one] at hDq
    exact inv_ne_zero hj0 hDq.symm
  have hP := pol_mem K hK hqK
  have hΔ : (curveCondition q).Δ = thetaDiscriminantNumerator q / ssk 1 q ^ 6 := by
    rw [(crv_discriminant_and_c4_eq q).1, (g_eq hsq).1, (g_eq hsq).2]; unfold thetaDiscriminantNumerator; field_simp
  have hc : (curveCondition q).c₄ ^ 3 = thetaJInvariantNumerator q / ssk 1 q ^ 6 := by
    rw [(crv_discriminant_and_c4_eq q).2, (g_eq hsq).1]; unfold thetaJInvariantNumerator; field_simp; ring
  refine ⟨Units.mk0 q hq0, ?_⟩
  simp only [Units.val_mk0]
  refine ⟨hqK, by linarith, ?_, ?_, ?_, ?_⟩
  · rw [hΔ]
    exact div_ne_zero (by rw [hDq]; exact mul_ne_zero (inv_ne_zero hj0) hEq) (pow_ne_zero _ hsq)
  · rw [(g_eq hsq).1]; exact K.div_mem hP.2.2.1 (K.pow_mem hP.2.2.2.2 _)
  · rw [(g_eq hsq).2]; exact K.div_mem hP.2.2.2.1 (K.pow_mem hP.2.2.2.2 _)
  · rw [hc, hΔ, hDq]
    field_simp

end DeRhamReciprocity.TateCurveTheta.TateParameterOfJ
end
end
