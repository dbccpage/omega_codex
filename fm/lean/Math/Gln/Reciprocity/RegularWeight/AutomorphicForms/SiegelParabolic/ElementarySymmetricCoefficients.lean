import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.ConjugatePlaces
section

open ChangeOfWeight MvPolynomial
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace EsymmPreimageCoefficients
open ExponentKillingStatements SingleMonomialInvariance BlockProductMonomial ThetaExponentKilling
variable {T : Type} [CommRing T] {q m M : ℕ} (K : Fin (q + q))
def cf (y : LevelLaurentRing T (q + q) m M) : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex (q + q) m) M →₀ T := AddMonoidAlgebra.coeff y
theorem eq_sum_single_coeff (y : LevelLaurentRing T (q + q) m M) : y = ∑ p ∈ (cf y).support, singleTerm₂ T q m M p (cf y p) :=
  (AddMonoidAlgebra.sum_coeff_single y).symm
def allOnesExponent : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => 1
theorem esymm_top_eq_prod_laurent (t : Fin m → LevelLaurentRing T (q + q) m M) : NormFunctor.elementarySymmetricValue t m = ∏ b, t b := by
  unfold NormFunctor.elementarySymmetricValue
  have h : (Finset.univ : Finset (Fin m)).powersetCard m = {Finset.univ} := by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin m))
  rw [h, Finset.sum_singleton]
theorem em_eq : NormFunctor.elementarySymmetricValue (fun b => ((levelLaurentUnit T (q + q) m M (K, b) : (LevelLaurentRing T (q + q) m M)ˣ) : LevelLaurentRing T (q + q) m M)) m =
    singleTerm₂ T q m M (eK K allOnesExponent) 1 := by
  rw [esymm_top_eq_prod_laurent, ← prod_t, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [allOnesExponent]
theorem kilE_eK_of_notMem (Bd Bt : Set (Fin (q + q))) (hK : K ∉ Bt) (e : Fin m →₀ ℕ) :
    killExponents Bd Bt (eK (M := M) K e) = eK K e := by
  ext ⟨i, a⟩
  · simp [killExponents, eK]
  · by_cases h : i = K
    · subst h; simp [killExponents, eK, hK]
    · simp [killExponents, eK, h]
theorem isInvariant_single_allOnes (c : T) : IsInv (singleTerm₂ T q m M (eK K allOnesExponent) c) := by
  intro w
  rw [weyl_smul_single]
  congr 1
theorem map_aeval_esymm (f : LevelLaurentRing T (q + q) m M →+* LevelLaurentRing T (q + q) m M) (Q : MvPolynomial (Fin m) (LevelLaurentRing T (q + q) m M)) :
    map f (aeval (fun i : Fin m => esymm (Fin m) (LevelLaurentRing T (q + q) m M) (i + 1)) Q) =
      aeval (fun i : Fin m => esymm (Fin m) (LevelLaurentRing T (q + q) m M) (i + 1)) (map f Q) := by
  rw [aeval_def, aeval_def, eval₂_map, eval₂_comp_left]
  congr 1
  · ext r : 1
    simp [algebraMap_eq]
  · funext i
    simp [map_esymm]
theorem coeff_fix (f : LevelLaurentRing T (q + q) m M →+* LevelLaurentRing T (q + q) m M) (Q : MvPolynomial (Fin m) (LevelLaurentRing T (q + q) m M))
    (h : map f (aeval (fun i : Fin m => esymm (Fin m) (LevelLaurentRing T (q + q) m M) (i + 1)) Q) =
      aeval (fun i : Fin m => esymm (Fin m) (LevelLaurentRing T (q + q) m M) (i + 1)) Q) (d : Fin m →₀ ℕ) :
    f (coeff d Q) = coeff d Q := by
  have hi := esymmAlgHom_injective (LevelLaurentRing T (q + q) m M) (σ := Fin m) (n := m) (by simp)
  have e : map f Q = Q := by
    apply hi
    apply Subtype.ext
    rw [esymmAlgHom_apply, esymmAlgHom_apply, ← map_aeval_esymm, h]
  rw [← coeff_map, e]
end EsymmPreimageCoefficients
end Classicality
end
end
section

open ChangeOfWeight MvPolynomial
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace InvariantGenerationStep
open ExponentKillingStatements SingleMonomialInvariance BlockProductMonomial ThetaExponentKilling EsymmPreimageCoefficients
variable {T : Type} [CommRing T] {q m M : ℕ}
theorem kil_blkS_eq_kil_succ_kil_singleton (k : ℕ) (hk : k < q) (y : LevelLaurentRing T (q + q) m M) :
    killExponentsRingHom T q m M ∅ (upperBlocks₂ q k) y = killExponentsRingHom T q m M ∅ (upperBlocks₂ q (k + 1)) (killExponentsRingHom T q m M ∅ {Fin.natAdd q ⟨k, hk⟩} y) := by
  induction y using ind with
  | h0 => simp
  | ha a b h1 h2 => rw [map_add, h1, h2, map_add, map_add]
  | hs p c =>
    rw [kil_sgl_eq_sgl_kilE, kil_sgl_eq_sgl_kilE, kil_sgl_eq_sgl_kilE]
    congr 1
    ext ⟨i, a⟩
    · simp [killExponents]
    · simp only [killExponents, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      have e : (i, a).1 ∈ ({Fin.natAdd q ⟨k, hk⟩} : Set (Fin (q + q))) ↔ i.val = q + k := by
        rw [Set.mem_singleton_iff, Fin.ext_iff]; simp; omega
      have hb : ∀ j, (i, a).1 ∈ upperBlocks₂ q j ↔ q + j ≤ i.val := fun j => Iff.rfl
      rcases Nat.lt_or_ge i.val (q + k) with h | h
      · rw [if_neg (fun hh => by have := (hb k).1 hh; omega), if_neg (fun hh => by have := (hb (k + 1)).1 hh; omega),
          if_neg (fun hh => by have := e.1 hh; omega)]
      · rcases Nat.eq_or_lt_of_le h with h2 | h2
        · rw [if_pos ((hb k).2 h), if_neg (fun hh => by have := (hb (k + 1)).1 hh; omega), if_pos (e.2 h2.symm)]
        · rw [if_pos ((hb k).2 h), if_pos ((hb (k + 1)).2 (by omega))]
theorem xi_esymm (K : Fin (q + q)) (a : ℕ) :
    xi T q m M K (esymm (Fin m) (LevelLaurentRing T (q + q) m M) a) =
      NormFunctor.elementarySymmetricValue (fun b => ((levelLaurentUnit T (q + q) m M (K, b) : (LevelLaurentRing T (q + q) m M)ˣ) : LevelLaurentRing T (q + q) m M)) a := by
  rw [esymm, map_sum]
  unfold NormFunctor.elementarySymmetricValue
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_prod]
  refine Finset.prod_congr rfl fun b _ => ?_
  simp [xi]
theorem xi_aeval (K : Fin (q + q)) (Q : MvPolynomial (Fin m) (LevelLaurentRing T (q + q) m M)) :
    xi T q m M K (aeval (fun i : Fin m => esymm (Fin m) (LevelLaurentRing T (q + q) m M) (i + 1)) Q) =
      eval₂ (RingHom.id _) (fun i : Fin m => xi T q m M K (esymm (Fin m) (LevelLaurentRing T (q + q) m M) (i + 1))) Q := by
  rw [aeval_def, eval₂_comp_left]
  congr 1
  ext r : 1
  simp [xi, algebraMap_eq]
theorem step_holds : GenStep := by
  intro T _ q m M S k hk hE hU IH y hy h0 hk1
  set K : Fin (q + q) := Fin.natAdd q ⟨k, hk⟩ with hKdef
  have hKv : K.val = q + k := by simp [hKdef]; omega
  have hK0 : K ∈ upperBlocks₂ q 0 := show q + 0 ≤ K.val by omega
  have hK1 : K ∉ upperBlocks₂ q (k + 1) := fun h => by have : q + (k + 1) ≤ K.val := h; omega
  set E := singleTerm₂ T q m M (eK K allOnesExponent) 1 with hEdef
  have hEm := em_eq (T := T) (M := M) (m := m) K
  have hEi : IsInv E := isInvariant_single_allOnes K 1
  set u := singleTerm₂ T q m M (-(eK K allOnesExponent)) 1 with hudef
  have huE : u * E = 1 := by rw [hudef, hEdef, single_mul_single_laurent, neg_add_cancel, mul_one, diamondLaurent_single_zero_one_eq_one]
  have huS : u ∈ S := hU u (GenerationAssembly.inv_inv T q m M E u hEi huE) (by rw [hEm]; exact huE)
  have hkE : ∀ Bd Bt, K ∉ Bt → killExponentsRingHom T q m M Bd Bt E = E := fun Bd Bt h => by rw [hEdef, kil_sgl_eq_sgl_kilE, kilE_eK_of_notMem K Bd Bt h]
  set N : ℕ := ∑ p ∈ (cf y).support, ∑ a, (p.2 (K, a)).natAbs with hNdef
  have hsum : y * E ^ N = ∑ p ∈ (cf y).support, singleTerm₂ T q m M (killExponents (upperBlocks₂ q 0) ∅ p + N • eK K allOnesExponent) (cf y p) := by
    conv_lhs => rw [← h0, eq_sum_single_coeff y]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [kil_sgl_eq_sgl_kilE, hEdef, single_one_pow_laurent, single_mul_single_laurent, mul_one]
  have hxi : xi T q m M K (theta T q m M K (y * E ^ N)) = y * E ^ N := by
    rw [hsum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun p hp => xi_theta K _ _ (fun a => ?_) (fun a => ?_)
    · simp [killExponents, eK, hK0]
    · have hb : (p.2 (K, a)).natAbs ≤ N :=
        le_trans (Finset.single_le_sum (f := fun a => (p.2 (K, a)).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))
          (Finset.single_le_sum (f := fun p : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex (q + q) m) M => ∑ a, (p.2 (K, a)).natAbs)
            (fun _ _ => Nat.zero_le _) hp)
      simp [killExponents, eK, allOnesExponent]
      omega
  have hyi : IsInv (y * E ^ N) := fun w => by rw [smul_mul', smul_pow', hy w, hEi w]
  set P := theta T q m M K (y * E ^ N) with hPdef
  have hsym : ∀ σ : Equiv.Perm (Fin m), rename σ P = P := by
    intro σ
    have h := theta_smul K (Pi.mulSingle K σ) (y * E ^ N)
    rw [hyi _, theta_fix, Pi.mulSingle_eq_same] at h
    exact h.symm
  have hmw : ∀ w : NormFunctor.WQ (q + q) m, map (MulSemiringAction.toRingHom _ _ w) P = P := by
    intro w
    have h := theta_smul K w (y * E ^ N)
    rw [hyi w] at h
    have h2 := congrArg (rename (w K).symm) h
    rw [rename_rename, hsym (w K).symm] at h2
    have e : ((w K).symm ∘ (w K)) = id := funext fun x => (w K).symm_apply_apply x
    rw [e, rename_id_apply] at h2
    exact h2.symm
  have hk0 : map (killExponentsRingHom T q m M (upperBlocks₂ q 0) ∅) P = P := by
    rw [hPdef, ← theta_kil_eq_map_theta K _ _ (Set.notMem_empty K), map_mul, map_pow, h0, hkE _ _ (Set.notMem_empty K)]
  have hk1' : map (killExponentsRingHom T q m M ∅ (upperBlocks₂ q (k + 1))) P = P := by
    rw [hPdef, ← theta_kil_eq_map_theta K _ _ hK1, map_mul, map_pow, hk1, hkE _ _ hK1]
  have hkK : map (killExponentsRingHom T q m M ∅ {K}) P = P := map_kill_theta K _
  have hPs : P ∈ symmetricSubalgebra (Fin m) (LevelLaurentRing T (q + q) m M) := (mem_symmetricSubalgebra P).2 hsym
  obtain ⟨Q, hQ⟩ := esymmAlgHom_surjective (LevelLaurentRing T (q + q) m M) (σ := Fin m) (n := m) (by simp) ⟨P, hPs⟩
  have hQP : aeval (fun i : Fin m => esymm (Fin m) (LevelLaurentRing T (q + q) m M) (i + 1)) Q = P := by
    rw [← esymmAlgHom_apply, hQ]
  have hcS : ∀ d, coeff d Q ∈ S := by
    intro d
    refine IH _ (fun w => ?_) ?_ ?_
    · exact coeff_fix (MulSemiringAction.toRingHom _ _ w) Q (by rw [hQP]; exact hmw w) d
    · exact coeff_fix _ Q (by rw [hQP]; exact hk0) d
    · rw [kil_blkS_eq_kil_succ_kil_singleton k hk, coeff_fix _ Q (by rw [hQP]; exact hkK) d, coeff_fix _ Q (by rw [hQP]; exact hk1') d]
  have hyS : y * E ^ N ∈ S := by
    rw [← hxi, ← hQP, xi_aeval, eval₂_eq]
    refine Subring.sum_mem _ fun d _ => S.mul_mem (hcS d) (Subring.prod_mem _ fun i _ => S.pow_mem ?_ _)
    rw [xi_esymm]
    exact hE _ (by omega) (by omega)
  have e : y = (y * E ^ N) * u ^ N := by rw [mul_assoc, ← mul_pow, mul_comm E u, huE, one_pow, mul_one]
  rw [e]
  exact S.mul_mem hyS (S.pow_mem huS N)
end InvariantGenerationStep
end Classicality
end
end
section

open ChangeOfWeight MvPolynomial
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace MonomialEvaluation
variable {T : Type} [CommRing T] {q q' m M : ℕ}
variable (T q' m M) in
def sg (p : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex q' m) M) (c : T) : LevelLaurentRing T q' m M := AddMonoidAlgebra.single p c
theorem laurentMonomial_mul₂ (a b : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex q' m) M) (c c' : T) :
    sg T q' m M a c * sg T q' m M b c' = sg T q' m M (a + b) (c * c') := AddMonoidAlgebra.single_mul_single a b c c'
theorem monomial_zero_one₂ : sg T q' m M 0 1 = 1 := AddMonoidAlgebra.one_def.symm
theorem monomial_one_pow (a : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex q' m) M) (n : ℕ) : sg T q' m M a 1 ^ n = sg T q' m M (n • a) 1 := by
  induction n with
  | zero => rw [pow_zero, zero_smul, monomial_zero_one₂]
  | succ n ih => rw [pow_succ, ih, laurentMonomial_mul₂, mul_one, succ_nsmul]
theorem prod_monomial_one {ι : Type} (s : Finset ι) (a : ι → NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex q' m) M) :
    ∏ b ∈ s, sg T q' m M (a b) 1 = sg T q' m M (∑ b ∈ s, a b) 1 := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, monomial_zero_one₂]
  | insert b s hb ih => rw [Finset.prod_insert hb, Finset.sum_insert hb, ih, laurentMonomial_mul₂, mul_one]
theorem laurentDeltaUnit_eq_monomial (z : PlaceRankIndex q' m) :
    ((laurentDeltaUnit T q' m M z : (LevelLaurentRing T q' m M)ˣ) : LevelLaurentRing T q' m M) = sg T q' m M (fun z' => if z' = z then 1 else 0, 0) 1 := by
  unfold laurentDeltaUnit NormFunctor.DiamondLaurentRing.diamondLaurentDeltaUnit sg
  show AddMonoidAlgebra.single _ _ = _
  congr
  ext z'
  simp [Pi.single_apply]
theorem laurentTUnit_eq_monomial (z : PlaceRankIndex q' m) :
    ((levelLaurentUnit T q' m M z : (LevelLaurentRing T q' m M)ˣ) : LevelLaurentRing T q' m M) = sg T q' m M (0, fun z' => if z' = z then 1 else 0) 1 := by
  unfold levelLaurentUnit NormFunctor.DiamondLaurentRing.tUnit sg
  show AddMonoidAlgebra.single _ _ = _
  congr
  ext z'
  simp [Pi.single_apply]
theorem laurentTUnit_inv_eq_monomial (z : PlaceRankIndex q' m) :
    (((levelLaurentUnit T q' m M z)⁻¹ : (LevelLaurentRing T q' m M)ˣ) : LevelLaurentRing T q' m M) = sg T q' m M (0, fun z' => if z' = z then -1 else 0) 1 := by
  unfold levelLaurentUnit NormFunctor.DiamondLaurentRing.tUnit sg
  show AddMonoidAlgebra.single _ _ = _
  congr
  ext z'
  by_cases h : z' = z <;> simp [Pi.single_apply, h]
variable (M) in
def spt (z' : PlaceRankIndex q' m) (a : ZMod M) (b : ℤ) : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex q' m) M :=
  (fun x => if x = z' then a else 0, fun x => if x = z' then b else 0)
variable (A : Type) [CommRing A]
def mono (e : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex q m) M) : MvPolynomial (PlaceRankIndex q m × Fin 3) A :=
  ∏ z, X (z, 0) ^ (e.1 z).val * X (z, 1) ^ (e.2 z).toNat * X (z, 2) ^ (-e.2 z).toNat
def generatorEvaluation (pos : PlaceRankIndex q m → PlaceRankIndex q' m) (o : A →+* LevelLaurentRing T q' m M) : MvPolynomial (PlaceRankIndex q m × Fin 3) A →+* LevelLaurentRing T q' m M :=
  eval₂Hom o fun x => if x.2 = 0 then ((laurentDeltaUnit T q' m M (pos x.1) : (LevelLaurentRing T q' m M)ˣ) : LevelLaurentRing T q' m M)
    else if x.2 = 1 then ((levelLaurentUnit T q' m M (pos x.1) : (LevelLaurentRing T q' m M)ˣ) : LevelLaurentRing T q' m M)
    else (((levelLaurentUnit T q' m M (pos x.1))⁻¹ : (LevelLaurentRing T q' m M)ˣ) : LevelLaurentRing T q' m M)
theorem generatorEval_monomial (pos : PlaceRankIndex q m → PlaceRankIndex q' m) (o : A →+* LevelLaurentRing T q' m M) (hv : ∀ _ : PlaceRankIndex q m, ∀ x : ZMod M, ((x.val : ℕ) : ZMod M) = x)
    (e : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex q m) M) : generatorEvaluation A pos o (mono A e) = sg T q' m M (∑ z, spt M (pos z) (e.1 z) (e.2 z)) 1 := by
  unfold mono
  rw [map_prod, ← prod_monomial_one]
  refine Finset.prod_congr rfl fun z _ => ?_
  simp only [map_mul, map_pow, generatorEvaluation, coe_eval₂Hom, eval₂_X]
  simp only [show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, if_true, if_false]
  rw [laurentDeltaUnit_eq_monomial, laurentTUnit_eq_monomial, laurentTUnit_inv_eq_monomial, monomial_one_pow, monomial_one_pow, monomial_one_pow, laurentMonomial_mul₂, laurentMonomial_mul₂, mul_one, mul_one]
  congr 1
  ext x
  · by_cases h : x = pos z <;> simp [spt, h, hv z]
  · by_cases h : x = pos z
    · simp [spt, h]; omega
    · simp [spt, h]
end MonomialEvaluation
end Classicality
end
end
section

open ChangeOfWeight MvPolynomial
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace CoefficientDecomposition
open MonomialEvaluation
variable {T : Type} [CommRing T] {q q' m M : ℕ}
theorem laurent_induction_on_monomial {P : LevelLaurentRing T q' m M → Prop} (y : LevelLaurentRing T q' m M) (h0 : P 0) (ha : ∀ a b, P a → P b → P (a + b))
    (hs : ∀ p c, P (sg T q' m M p c)) : P y :=
  AddMonoidAlgebra.induction_linear (motive := P) y h0 ha hs
def cf1 (y : LevelLaurentRing T q' m M) : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex q' m) M →₀ T := AddMonoidAlgebra.coeff y
theorem eq_sum_monomial_coeff (y : LevelLaurentRing T q' m M) : y = ∑ p ∈ (cf1 y).support, sg T q' m M p (cf1 y p) :=
  (AddMonoidAlgebra.sum_coeff_single y).symm
theorem weyl_smul_monomial (w : NormFunctor.WQ q' m) (p : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex q' m) M) (c : T) :
    w • sg T q' m M p c = sg T q' m M (NormFunctor.DiamondLaurentRing.exponentPermEquiv _ w p) c := NormFunctor.DiamondLaurentRing.smul_single _ w p c
theorem coeff_weyl_smul (w : NormFunctor.WQ q' m) (y : LevelLaurentRing T q' m M) (p : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex q' m) M) :
    cf1 (w • y) (NormFunctor.DiamondLaurentRing.exponentPermEquiv _ w p) = cf1 y p := by
  induction y using laurent_induction_on_monomial with
  | h0 => rw [smul_zero]; rfl
  | ha a b h1 h2 =>
    rw [smul_add]
    show (AddMonoidAlgebra.coeff (w • a) + AddMonoidAlgebra.coeff (w • b)) _ = (AddMonoidAlgebra.coeff a + AddMonoidAlgebra.coeff b) _
    rw [Finsupp.add_apply, Finsupp.add_apply]
    exact congrArg₂ (· + ·) h1 h2
  | hs p' c =>
    rw [weyl_smul_monomial]
    show Finsupp.single _ c _ = Finsupp.single p' c p
    rw [Finsupp.single_apply, Finsupp.single_apply]
    simp only [(NormFunctor.DiamondLaurentRing.exponentPermEquiv _ w).injective.eq_iff]
theorem sum_monomial_eq₂ (p : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex q' m) M) {ι : Type} (s : Finset ι) (f : ι → T) :
    ∑ i ∈ s, sg T q' m M p (f i) = sg T q' m M p (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact (AddMonoidAlgebra.single_zero _).symm
  | insert b s hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, ih]; exact (AddMonoidAlgebra.single_add _ _ _).symm
theorem algebraMap_mul_monomial (t : T) (p : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex q' m) M) (c : T) :
    algebraMap T (LevelLaurentRing T q' m M) t * sg T q' m M p c = sg T q' m M p (t * c) := by
  rw [show algebraMap T (LevelLaurentRing T q' m M) t = sg T q' m M 0 t from rfl, laurentMonomial_mul₂, zero_add]
section lam
variable {σ R : Type} [CommRing R]
variable (σ R q' m M) in
def lam (μ : σ →₀ ℕ) : LevelLaurentRing (MvPolynomial σ R) q' m M →+ LevelLaurentRing (MvPolynomial σ R) q' m M :=
  (Finsupp.liftAddHom fun p =>
    { toFun := fun c => sg (MvPolynomial σ R) q' m M p (C (coeff μ c))
      map_zero' := by simp only [coeff_zero, C_0]; exact AddMonoidAlgebra.single_zero _
      map_add' := fun a b => by simp only [coeff_add, C_add]; exact AddMonoidAlgebra.single_add _ _ _ }).comp
    AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom
theorem lambda_apply_formula (μ : σ →₀ ℕ) (p : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex q' m) M) (c : MvPolynomial σ R) :
    lam q' m M σ R μ (sg _ q' m M p c) = sg _ q' m M p (C (coeff μ c)) := by
  show Finsupp.liftAddHom _ (Finsupp.single p c) = _
  rw [Finsupp.liftAddHom_apply_single]; rfl
theorem lam_smul (μ : σ →₀ ℕ) (w : NormFunctor.WQ q' m) (y : LevelLaurentRing (MvPolynomial σ R) q' m M) :
    lam q' m M σ R μ (w • y) = w • lam q' m M σ R μ y := by
  induction y using laurent_induction_on_monomial with
  | h0 => simp
  | ha a b h1 h2 => rw [smul_add, map_add, map_add, h1, h2, smul_add]
  | hs p c => rw [weyl_smul_monomial, lambda_apply_formula, lambda_apply_formula, weyl_smul_monomial]
theorem lam_dec (y : LevelLaurentRing (MvPolynomial σ R) q' m M) :
    y = ∑ μ ∈ (cf1 y).support.biUnion (fun p => (cf1 y p).support),
      algebraMap _ (LevelLaurentRing (MvPolynomial σ R) q' m M) (monomial μ (1 : R)) * lam q' m M σ R μ y := by
  set U := (cf1 y).support.biUnion (fun p => (cf1 y p).support)
  have h1 : ∀ μ, algebraMap _ (LevelLaurentRing (MvPolynomial σ R) q' m M) (monomial μ (1 : R)) * lam q' m M σ R μ y =
      ∑ p ∈ (cf1 y).support, sg _ q' m M p (monomial μ (coeff μ (cf1 y p))) := by
    intro μ
    conv_lhs => rw [eq_sum_monomial_coeff y]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [lambda_apply_formula, algebraMap_mul_monomial, mul_comm, C_mul_monomial, mul_one]
  rw [Finset.sum_congr rfl (fun μ _ => h1 μ), Finset.sum_comm]
  conv_lhs => rw [eq_sum_monomial_coeff y]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [sum_monomial_eq₂]
  congr 1
  have hs : (cf1 y p).support ⊆ U := Finset.subset_biUnion_of_mem (fun p => (cf1 y p).support) hp
  conv_lhs => rw [← support_sum_monomial_coeff (cf1 y p)]
  exact Finset.sum_subset hs (fun μ _ hμ => by rw [notMem_support_iff.1 hμ, monomial_zero])
end lam
end CoefficientDecomposition
end Classicality
end
end
section

open ChangeOfWeight MvPolynomial
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace ExponentSupportSum
open MonomialEvaluation
variable {q q' m M : ℕ}
theorem sum_pointExponent_eq_self (pos : PlaceRankIndex q m → PlaceRankIndex q' m) (hinj : Function.Injective pos) (p : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex q' m) M)
    (hp : ∀ x, (∀ z, pos z ≠ x) → p.1 x = 0 ∧ p.2 x = 0) : ∑ z, spt M (pos z) (p.1 (pos z)) (p.2 (pos z)) = p := by
  ext x
  · simp only [spt, Prod.fst_sum, Finset.sum_apply]
    by_cases hx : ∃ z, pos z = x
    · obtain ⟨z0, rfl⟩ := hx
      rw [Finset.sum_eq_single z0 (fun z _ hz => if_neg (fun h => hz (hinj h.symm)) ) (by simp)]
      simp
    · simp only [not_exists] at hx
      rw [(hp x hx).1]
      exact Finset.sum_eq_zero fun z _ => if_neg (fun h => hx z h.symm)
  · simp only [spt, Prod.snd_sum, Finset.sum_apply]
    by_cases hx : ∃ z, pos z = x
    · obtain ⟨z0, rfl⟩ := hx
      rw [Finset.sum_eq_single z0 (fun z _ hz => if_neg (fun h => hz (hinj h.symm)) ) (by simp)]
      simp
    · simp only [not_exists] at hx
      rw [(hp x hx).2]
      exact Finset.sum_eq_zero fun z _ => if_neg (fun h => hx z h.symm)
variable (q m) in
def cPos (z : PlaceRankIndex q m) : PlaceRankIndex (q + q) m := (Fin.castAdd q z.1, z.2)
theorem cPos_inj : Function.Injective (cPos q m) := by
  intro a b h
  simp only [cPos, Prod.mk.injEq] at h
  exact Prod.ext (Fin.castAdd_injective _ _ h.1) h.2
def res (p : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex (q + q) m) M) : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex q m) M := (fun z => p.1 (cPos q m z), fun z => p.2 (cPos q m z))
def wExt (w : NormFunctor.WQ q m) : NormFunctor.WQ (q + q) m := fun i => if h : i.val < q then w ⟨i.val, h⟩ else 1
theorem res_eqv (w : NormFunctor.WQ q m) (p : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex (q + q) m) M) :
    NormFunctor.DiamondLaurentRing.exponentPermEquiv _ w (res p) = res (NormFunctor.DiamondLaurentRing.exponentPermEquiv _ (wExt w) p) := by
  have e : ∀ z : PlaceRankIndex q m, (wExt w)⁻¹ • cPos q m z = cPos q m (w⁻¹ • z) := by
    intro z
    show ((Fin.castAdd q z.1), ((wExt w) (Fin.castAdd q z.1))⁻¹ z.2) = (Fin.castAdd q z.1, (w z.1)⁻¹ z.2)
    simp [wExt]
  ext z
  · show p.1 (cPos q m (w⁻¹ • z)) = p.1 ((wExt w)⁻¹ • cPos q m z)
    rw [e]
  · show p.2 (cPos q m (w⁻¹ • z)) = p.2 ((wExt w)⁻¹ • cPos q m z)
    rw [e]
end ExponentSupportSum
end Classicality
end
end
section

open ChangeOfWeight MvPolynomial NumberField
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace InvariantAlgebraMembership
open T InvariantMapsStatements ExponentKillingStatements MonomialEvaluation CoefficientDecomposition ExponentSupportSum
section
variable {F : Type} [Field F] [NumberField F] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {Λ₂ : AuxiliaryLocalData F l (q + q) U}
  {ℋ ℋ₂ : Type} [Group ℋ] [Group ℋ₂] {A : Type} [CommRing A] (𝒬 : GlobalLevelData Λ m ℋ) (𝒬₂ : GlobalLevelData Λ₂ m ℋ₂) (J : Ideal A) (n : ℕ)
theorem evalAtQ_eq_generatorEval (p : MvPolynomial (PlaceRankIndex q m × Fin 3) A) : evQ 𝒬 J n p = generatorEvaluation A id (𝒬.o J n) p := rfl
theorem evalAtQ_embed_eq_generatorEval (p : MvPolynomial (PlaceRankIndex q m × Fin 3) A) : evQ 𝒬₂ J n (embedVariablesDouble A q m p) = generatorEvaluation A (cPos q m) (𝒬₂.o J n) p := by
  unfold evQ embedVariablesDouble generatorEvaluation
  simp only [coe_eval₂Hom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, eval₂_rename]
  rfl
theorem mem_of (y : 𝒬₂.R J n) (hy : IsInv y) (hg : (⟨y, hy⟩ : 𝒬₂.WeylInvariantLevelRing J n) ∈ InvariantGenerators 𝒬 𝒬₂ J n) :
    y ∈ (Subring.closure (InvariantGenerators 𝒬 𝒬₂ J n)).map (InvariantRing.val _ _) :=
  ⟨⟨y, hy⟩, Subring.subset_closure hg, rfl⟩
theorem inv_alg (t : 𝒬₂.T J n) : IsInv (algebraMap (𝒬₂.T J n) (𝒬₂.R J n) t) := fun w => NormFunctor.DiamondLaurentRing.smul_alg _ w t
theorem alg_mem (t : 𝒬₂.T J n) : algebraMap (𝒬₂.T J n) (𝒬₂.R J n) t ∈ (Subring.closure (InvariantGenerators 𝒬 𝒬₂ J n)).map (InvariantRing.val _ _) := by
  induction t using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨a0, rfl⟩ := Ideal.Quotient.mk_surjective a
    refine mem_of 𝒬 𝒬₂ J n _ (inv_alg 𝒬₂ J n _) (Or.inl (Or.inl (Or.inl (Or.inr ⟨C a0, ⟨𝒬.o J n a0, fun w => NormFunctor.DiamondLaurentRing.smul_alg _ w _⟩, ?_, ?_⟩))))
    · show 𝒬.o J n a0 = evQ 𝒬 J n (C a0)
      simp [evQ]
    · show algebraMap (𝒬₂.T J n) (𝒬₂.R J n) (C (Ideal.Quotient.mk (J ^ Λ₂.κ n) a0)) = evQ 𝒬₂ J n (embedVariablesDouble A q m (C a0))
      simp [evQ, embedVariablesDouble, GlobalLevelData.o]
  | add a b ha hb => rw [map_add]; exact Subring.add_mem _ ha hb
  | mul_X p i hp =>
    rw [map_mul]
    refine Subring.mul_mem _ hp (mem_of 𝒬 𝒬₂ J n _ (inv_alg 𝒬₂ J n _) (Or.inl (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)))))
end
end InvariantAlgebraMembership
end Classicality
end
end
section

open ChangeOfWeight MvPolynomial NumberField
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace BlockExponentSum
open T InvariantMapsStatements ExponentKillingStatements MonomialEvaluation CoefficientDecomposition ExponentSupportSum InvariantAlgebraMembership
theorem nz {F : Type} [Field F] [NumberField F] {l q : ℕ} {U : Ultrafilter ℕ} (Λ : AuxiliaryLocalData F l q U) (n : ℕ) (z : Fin q) :
    NeZero (l ^ n) := by
  have h := (Λ.tw n z).dvd
  constructor
  intro h0
  rw [h0, zero_dvd_iff] at h
  have h1 : Ideal.absNorm (Λ.w n z).asIdeal ≠ 0 := fun e => (Λ.w n z).ne_bot (Ideal.absNorm_eq_zero_iff.1 e)
  have h2 : Ideal.absNorm (Λ.w n z).asIdeal ≠ 1 := fun e => (Λ.w n z).isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 e)
  omega
section
variable {F : Type} [Field F] [NumberField F] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {Λ₂ : AuxiliaryLocalData F l (q + q) U}
  {ℋ ℋ₂ : Type} [Group ℋ] [Group ℋ₂] {A : Type} [CommRing A] (𝒬 : GlobalLevelData Λ m ℋ) (𝒬₂ : GlobalLevelData Λ₂ m ℋ₂) (J : Ideal A) (n : ℕ)
def kb (p : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex (q + q) m) (l ^ n)) : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex (q + q) m) (l ^ n) :=
  killExponents (upperBlocks₂ q 0) ∅ (killExponents ∅ (upperBlocks₂ q 0) p)
theorem kb_eq_zero_of_ne_cPos (p : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex (q + q) m) (l ^ n)) (x : PlaceRankIndex (q + q) m) (hx : ∀ z, cPos q m z ≠ x) :
    (kb n p).1 x = 0 ∧ (kb n p).2 x = 0 := by
  have hq : x.1 ∈ upperBlocks₂ q 0 := by
    show q + 0 ≤ x.1.val
    by_contra h
    exact hx (⟨x.1.val, by omega⟩, x.2) (Prod.ext (Fin.ext rfl) rfl)
  simp [kb, killExponents, hq]
theorem y_sum (y : 𝒬₂.R J n) (h0 : killExponentsRingHom _ q m _ (upperBlocks₂ q 0) ∅ y = y) (h1 : killExponentsRingHom _ q m _ ∅ (upperBlocks₂ q 0) y = y) :
    y = ∑ p ∈ (cf1 y).support, sg (𝒬₂.T J n) (q + q) m (l ^ n) (kb n p) (cf1 y p) := by
  conv_lhs => rw [← h0, ← h1, eq_sum_monomial_coeff y]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  exact (congrArg _ (SingleMonomialInvariance.kil_sgl_eq_sgl_kilE _ _ _ _)).trans (SingleMonomialInvariance.kil_sgl_eq_sgl_kilE _ _ _ _)
end
end BlockExponentSum
end Classicality
end
end
section

open ChangeOfWeight MvPolynomial NumberField
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace GenerationBaseCase
open T InvariantMapsStatements ExponentKillingStatements MonomialEvaluation CoefficientDecomposition ExponentSupportSum InvariantAlgebraMembership BlockExponentSum
section
variable {F : Type} [Field F] [NumberField F] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {Λ₂ : AuxiliaryLocalData F l (q + q) U}
  {ℋ ℋ₂ : Type} [Group ℋ] [Group ℋ₂] {A : Type} [CommRing A] (𝒬 : GlobalLevelData Λ m ℋ) (𝒬₂ : GlobalLevelData Λ₂ m ℋ₂) (J : Ideal A) (n : ℕ)
theorem lam_mem (hv : ∀ _ : PlaceRankIndex q m, ∀ x : ZMod (l ^ n), ((x.val : ℕ) : ZMod (l ^ n)) = x) (y : 𝒬₂.R J n) (hy : IsInv y)
    (h0 : killExponentsRingHom _ q m _ (upperBlocks₂ q 0) ∅ y = y) (h1 : killExponentsRingHom _ q m _ ∅ (upperBlocks₂ q 0) y = y) (μ : 𝒬₂.I n →₀ ℕ) :
    lam (q + q) m (l ^ n) (𝒬₂.I n) (A ⧸ J ^ Λ₂.κ n) μ y ∈ (Subring.closure (InvariantGenerators 𝒬 𝒬₂ J n)).map (InvariantRing.val _ _) := by
  set s := (cf1 y).support with hs
  set c : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex (q + q) m) (l ^ n) → A ⧸ J ^ Λ₂.κ n := fun p => coeff μ (cf1 y p) with hc
  set a : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex (q + q) m) (l ^ n) → A :=
    fun p => Function.surjInv (Ideal.Quotient.mk_surjective (I := J ^ Λ₂.κ n)) (c p) with ha
  have hac : ∀ p, Ideal.Quotient.mk (J ^ Λ₂.κ n) (a p) = c p := fun p => Function.surjInv_eq _ _
  set pp : MvPolynomial (PlaceRankIndex q m × Fin 3) A := ∑ p ∈ s, C (a p) * mono A (res (kb n p)) with hpp
  have hlam : lam (q + q) m (l ^ n) (𝒬₂.I n) (A ⧸ J ^ Λ₂.κ n) μ y =
      ∑ p ∈ s, sg (𝒬₂.T J n) (q + q) m (l ^ n) (kb n p) (C (c p)) := by
    conv_lhs => rw [y_sum 𝒬₂ J n y h0 h1]
    rw [map_sum]
    exact Finset.sum_congr rfl fun p _ => lambda_apply_formula _ _ _
  have hev2 : evQ 𝒬₂ J n (embedVariablesDouble A q m pp) = lam (q + q) m (l ^ n) (𝒬₂.I n) (A ⧸ J ^ Λ₂.κ n) μ y := by
    rw [evalAtQ_embed_eq_generatorEval, hlam, hpp, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_mul, generatorEval_monomial A _ _ hv, show (∑ z, spt (l ^ n) (cPos q m z) ((res (kb n p)).1 z) ((res (kb n p)).2 z)) = kb n p
      from sum_pointExponent_eq_self _ cPos_inj _ (kb_eq_zero_of_ne_cPos n p)]
    rw [show generatorEvaluation A (cPos q m) (𝒬₂.o J n) (C (a p)) = algebraMap (𝒬₂.T J n) (𝒬₂.R J n) (C (Ideal.Quotient.mk (J ^ Λ₂.κ n) (a p)))
      from by simp [generatorEvaluation, GlobalLevelData.o]]
    rw [algebraMap_mul_monomial, mul_one, hac]
  have hev1 : evQ 𝒬 J n pp = ∑ p ∈ s, sg (𝒬.T J n) q m (l ^ n) (res (kb n p)) (C (Ideal.Quotient.mk (J ^ Λ.κ n) (a p))) := by
    rw [evalAtQ_eq_generatorEval, hpp, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_mul, generatorEval_monomial A _ _ hv, show (∑ z, spt (l ^ n) (id z) ((res (kb n p)).1 z) ((res (kb n p)).2 z)) = res (kb n p)
      from sum_pointExponent_eq_self id Function.injective_id _ (fun x hx => absurd rfl (hx x))]
    rw [show generatorEvaluation A id (𝒬.o J n) (C (a p)) = algebraMap (𝒬.T J n) (𝒬.R J n) (C (Ideal.Quotient.mk (J ^ Λ.κ n) (a p)))
      from by simp [generatorEvaluation, GlobalLevelData.o]]
    rw [algebraMap_mul_monomial, mul_one]
  have hcf : ∀ (w : NormFunctor.WQ (q + q) m) p, cf1 y (NormFunctor.DiamondLaurentRing.exponentPermEquiv _ w p) = cf1 y p := fun w p => by
    conv_lhs => rw [← hy w]
    exact coeff_weyl_smul w y p
  have hinv1 : ∀ w : NormFunctor.WQ q m, w • evQ 𝒬 J n pp = evQ 𝒬 J n pp := by
    intro w
    rw [hev1, Finset.smul_sum]
    simp only [weyl_smul_monomial]
    have e1 : ∀ p : NormFunctor.DiamondLaurentRing.DiamondLaurentExponent (PlaceRankIndex (q + q) m) (l ^ n), NormFunctor.DiamondLaurentRing.exponentPermEquiv _ w (res (kb n p)) = res (kb n (NormFunctor.DiamondLaurentRing.exponentPermEquiv _ (wExt w) p)) := fun p => by
      rw [res_eqv]; congr 1
    refine Finset.sum_equiv (NormFunctor.DiamondLaurentRing.exponentPermEquiv _ (wExt w)).toEquiv (fun p => ?_) (fun p _ => ?_)
    · simp only [hs, Finsupp.mem_support_iff, AddEquiv.toEquiv_eq_coe, AddEquiv.coe_toEquiv, hcf]
    · rw [e1 p]
      simp only [AddEquiv.toEquiv_eq_coe, AddEquiv.coe_toEquiv, ha, hc, hcf]
  exact mem_of 𝒬 𝒬₂ J n _ (fun w => by rw [← lam_smul, hy w])
    (Or.inl (Or.inl (Or.inl (Or.inr ⟨pp, ⟨evQ 𝒬 J n pp, hinv1⟩, rfl, hev2.symm⟩))))
end
theorem base_holds : GenBase := by
  intro F _ _ l q m U Λ Λ₂ ℋ ℋ₂ _ _ A _ 𝒬 𝒬₂ J n hm y hy h0 h1
  have hv : ∀ _ : PlaceRankIndex q m, ∀ x : ZMod (l ^ n), ((x.val : ℕ) : ZMod (l ^ n)) = x := fun z x => by
    have := nz Λ n z.1; exact ZMod.natCast_zmod_val x
  have key := Subring.sum_mem ((Subring.closure (InvariantGenerators 𝒬 𝒬₂ J n)).map (InvariantRing.val _ _))
    (t := (cf1 y).support.biUnion fun p => (cf1 y p).support)
    (f := fun μ => algebraMap (𝒬₂.T J n) (𝒬₂.R J n) (monomial μ (1 : A ⧸ J ^ Λ₂.κ n)) * lam (q + q) m (l ^ n) (𝒬₂.I n) _ μ y)
    (fun μ _ => Subring.mul_mem _ (alg_mem 𝒬 𝒬₂ J n _) (lam_mem 𝒬 𝒬₂ J n hv y hy h0 h1 μ))
  rwa [← lam_dec] at key
end GenerationBaseCase
end Classicality
end
end
