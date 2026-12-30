import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCuspForms.RestrictionAndNorms
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.SplitPolynomialNorms
import Gln.Reciprocity.RegularWeight.Families.UnitTorsion.FamilyAtAuxiliaryPrimes
section

open scoped Classical
noncomputable section
namespace Classicality
namespace InvariantSubalgebraIdeal
open BlockPolynomialFamilyDefs WeylRelabelSymmetricInvariants
variable {O : Type} [CommRing O] {q N : ℕ}
variable (B : Finset (Fin N)) (τ : PlaceRankIndex q N → Oˣ) (g2 : Fin q → Polynomial O) (l n : ℕ)

theorem u_act (w : NormFunctor.WQ q N) (z : PlaceRankIndex q N) : weylLaurentAction O w (uV B τ g2 l n z) = uV B τ g2 l n (w • z) := by
  rw [uV, uV, idempotentApprox, idempotentApprox, map_mul, map_pow, tInv_act, ← Polynomial.aeval_algHom_apply, t_act]
  obtain ⟨i, a⟩ := z; rfl

theorem genericPoly_map_action (w : NormFunctor.WQ q N) (i : Fin q) :
    (generatingProduct B τ g2 l n i).map (weylLaurentAction O w).toRingHom = generatingProduct B τ g2 l n i := by
  simp only [generatingProduct, Polynomial.map_prod, Polynomial.map_add, Polynomial.map_one, Polynomial.map_mul,
    Polynomial.map_X, Polynomial.map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, u_act, smul_pair]
  exact Equiv.prod_comp (w i) (fun a => 1 + Polynomial.X * Polynomial.C (uV B τ g2 l n (i, a)))

theorem piD_mem_invariants (η : O) (i : Fin q) : piD B τ g2 l n η i ∈ BlockInvariantSubalgebra O B := by
  intro w _
  have h1 : ∀ (P : Polynomial (LaurentRingAtQ O q N)) (x : LaurentRingAtQ O q N),
      weylLaurentAction O w (P.eval x) = (P.map (weylLaurentAction O w).toRingHom).eval (weylLaurentAction O w x) := fun P x => by
    rw [Polynomial.eval_map]; exact Polynomial.hom_eval₂ P (RingHom.id _) (weylLaurentAction O w).toRingHom x
  have h2 : (generatingProduct B τ g2 l n i).divX.map (weylLaurentAction O w).toRingHom = ((generatingProduct B τ g2 l n i).map (weylLaurentAction O w).toRingHom).divX := by
    ext k; simp [Polynomial.coeff_divX, Polynomial.coeff_map]
  rw [piD, h1, h2, genericPoly_map_action, AlgHom.commutes]

theorem wD_mem_invariants (η : O) (K : ℕ) (i : Fin q) : wD B τ g2 l n η K i ∈ BlockInvariantSubalgebra O B := by
  have hp := piD_mem_invariants B τ g2 l n η i
  unfold wD
  refine Subalgebra.add_mem _ (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
    (Subalgebra.sum_mem _ fun _ _ => Subalgebra.pow_mem _ (Subalgebra.neg_mem _
      (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) hp)) _)) (Subalgebra.sum_mem _ fun k _ => ?_)
  refine Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (Subalgebra.neg_mem _
    (Subalgebra.one_mem _)) _) (Subalgebra.pow_mem _ (Subalgebra.algebraMap_mem _ _) _)) (Subalgebra.pow_mem _ hp _)

theorem xD_mem_invariants (η : O) (K : ℕ) (b' : ℕ → O) (i : Fin q) : xD B τ g2 l n η K b' i ∈ BlockInvariantSubalgebra O B :=
  Subalgebra.sum_mem _ fun k _ => Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
    (Subalgebra.pow_mem _ (wD_mem_invariants B τ g2 l n η K i) _)

def gens (ϖ : O) : Set (BlockInvariantSubring O q B) :=
  {blockInvariantConstants O q B ϖ} ∪ Set.range fun x => (⟨blockEsymmSub B τ x, phiL_mem_blockInvariantSubalgebra B τ x⟩ : BlockInvariantSubring O q B)

def JdI (ϖ : O) : Ideal (BlockInvariantSubring O q B) := Ideal.span (gens B τ ϖ)

theorem exists_expansion_mod_pow (ϖ : O) (j K : ℕ) (P C : LaurentRingAtQ O q N)
    (h : ∃ v : BlockInvariantSubring O q B, v ∈ JdI B τ ϖ ^ j ⊔ Ideal.span {blockInvariantConstants O q B (ϖ ^ K)} ∧ (v : LaurentRingAtQ O q N) = P - C) :
    ∃ (r : ℕ) (x : Fin r → LaurentRingAtQ O q N) (g : Fin r → Fin j → LaurentRingAtQ O q N) (y : LaurentRingAtQ O q N),
      (∀ s, BlkInv B (x s)) ∧ BlkInv B y ∧ (∀ s k, g s k = algebraMap _ _ ϖ ∨ ∃ x', g s k = blockEsymmSub B τ x') ∧
      P = C + ∑ s, x s * ∏ k, g s k + algebraMap O (LaurentRingAtQ O q N) (ϖ ^ K) * y := by
  obtain ⟨v, hv, hvP⟩ := h
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hb
  rw [JdI, Ideal.span, Submodule.span_pow] at ha
  obtain ⟨r, f, g, hfg⟩ := Submodule.mem_span_set'.1 ha
  have hg : ∀ s, ∃ h : Fin j → gens B τ ϖ, ∏ k, (h k).1 = (g s).1 := fun s => by
    obtain ⟨h, hh⟩ := Set.mem_pow.1 (g s).2
    exact ⟨h, by rw [← hh, List.prod_ofFn]⟩
  choose h hh using hg
  refine ⟨r, fun s => (f s).1, fun s k => (h s k).1.1, c.1, fun s => (f s).2, c.2, fun s k => ?_, ?_⟩
  · rcases (h s k).2 with e | ⟨x, e⟩
    · left; show ((h s k).1 : LaurentRingAtQ O q N) = _; rw [Set.mem_singleton_iff.1 e]; rfl
    · right; exact ⟨x, by show ((h s k).1 : LaurentRingAtQ O q N) = _; rw [← e]⟩
  · have e1 : P = C + (P - C) := by ring
    rw [e1, ← hvP, add_assoc, ← hfg]
    congr 1
    simp only [← hh, smul_eq_mul]
    push_cast
    simp only [mul_comm, add_right_inj]
    rw [cst_coe, map_pow]

end InvariantSubalgebraIdeal
end Classicality
end
end
section

open scoped Classical
open Polynomial
noncomputable section
namespace Classicality
namespace BlockPolynomialInclusion
open BlockPolynomialFamilyDefs WeylRelabelSymmetricInvariants InvariantSubalgebraIdeal
variable {O : Type} [CommRing O] {q N : ℕ} (B : Finset (Fin N)) (τ : PlaceRankIndex q N → Oˣ) (i : Fin q) (b : Bool)

abbrev incl (O : Type) [CommRing O] (q : ℕ) (B : Finset (Fin N)) : BlockInvariantSubring O q B →+* LaurentRingAtQ O q N := (BlockInvariantSubring O q B).subtype

def fBlk : (BlockInvariantSubring O q B)[X] :=
  ∑ j ∈ Finset.range ((blockOrCompl B b).card + 1), (-1) ^ j *
    (C ⟨((blockOrCompl B b).val.map fun a => laurentVar O (i, a)).esymm j, esymm_mem B i b j⟩ * X ^ ((blockOrCompl B b).card - j))

theorem vieta {R : Type} [CommRing R] (S : Finset (Fin N)) (t : Fin N → R) :
    ∏ a ∈ S, (X - C (t a)) = ∑ j ∈ Finset.range (S.card + 1), (-1) ^ j *
      (C ((S.val.map t).esymm j) * X ^ (S.card - j)) := by
  have : (S.val.map fun a => X - C (t a)) = ((S.val.map t).map fun x => X - C x) := by
    rw [Multiset.map_map]; rfl
  rw [Finset.prod_eq_multiset_prod, this, Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.card_map]
  rfl

theorem blockPoly_map_eq_prod : (fBlk B i b).map (incl O q B) = ∏ a ∈ blockOrCompl B b, (X - C (laurentVar O (i, a))) := by
  rw [vieta, fBlk]
  simp [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_neg]
  rfl

theorem blockPoly_monic [Nontrivial O] : (fBlk (q := q) (O := O) B i b).Monic := by
  refine Polynomial.monic_of_injective (f := incl O q B) Subtype.val_injective ?_
  rw [blockPoly_map_eq_prod]
  exact monic_prod_of_monic _ _ fun a _ => monic_X_sub_C _

theorem blkPol_map : (blkPol B τ i b).map (blockInvariantConstants O q B) =
    ∑ j ∈ Finset.range ((blockOrCompl B b).card + 1), (-1) ^ j *
      (C (blockInvariantConstants O q B (((blockOrCompl B b).val.map fun a => (τ (i, a) : O)).esymm j)) * X ^ ((blockOrCompl B b).card - j)) := by
  have h1 : blkPol B τ i b = ∏ a ∈ blockOrCompl B b, (X - C (τ (i, a) : O)) := rfl
  have h2 : (∏ a ∈ blockOrCompl B b, (X - C (τ (i, a) : O))).map (blockInvariantConstants O q B) =
      ∏ a ∈ blockOrCompl B b, (X - C (blockInvariantConstants O q B (τ (i, a) : O))) := by
    simp only [Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
  rw [h1, h2, vieta (R := BlockInvariantSubring O q B) (blockOrCompl B b) (fun a => blockInvariantConstants O q B (τ (i, a) : O))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [esymm_hom (blockInvariantConstants O q B), Multiset.map_map, Function.comp_def]

theorem blockPoly_sub (ϖ : O) : fBlk (q := q) B i b - (blkPol B τ i b).map (blockInvariantConstants O q B) ∈
    Ideal.map C (JdI B τ ϖ) := by
  have keyId : ∀ (s : Finset ℕ) (F G : ℕ → (BlockInvariantSubring O q B)[X]), (∀ j ∈ s, F j - G j ∈ Ideal.map C (JdI B τ ϖ)) →
      ∑ j ∈ s, F j - ∑ j ∈ s, G j ∈ Ideal.map C (JdI B τ ϖ) := fun s F G h => by
    rw [← Finset.sum_sub_distrib]; exact Ideal.sum_mem _ h
  rw [blkPol_map, fBlk]
  refine keyId _ _ _ fun j hj => ?_
  rw [← mul_sub, ← sub_mul, ← map_sub]
  refine Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem C (Ideal.subset_span (Or.inr ?_))))
  have hj' : j < N + 1 := by
    have := Finset.card_le_univ (blockOrCompl B b); rw [Fintype.card_fin] at this; simp at hj; omega
  exact ⟨(i, b, ⟨j, hj'⟩), Subtype.ext (by simp [blockEsymmSub, blockOrCompl, cst_coe])⟩

end BlockPolynomialInclusion
end Classicality
end
end
section

open scoped Classical
open Polynomial
noncomputable section
namespace Classicality
namespace InvariantIdealPowers
open BlockPolynomialFamilyDefs WeylRelabelSymmetricInvariants InvariantSubalgebraIdeal BlockPolynomialInclusion
variable {O : Type} [CommRing O] {q N : ℕ} (B : Finset (Fin N)) (τ : PlaceRankIndex q N → Oˣ) (i : Fin q)

def KdI (ϖ : O) (k : ℕ) (b : Bool) : Ideal (BlockInvariantSubring O q B)[X] := Ideal.map C (JdI B τ ϖ ^ k) ⊔ Ideal.span {fBlk B i b}

theorem sup_pow_le {R : Type} [CommRing R] (I J : Ideal R) (k : ℕ) : (I ⊔ J) ^ (k + 1) ≤ I ^ (k + 1) ⊔ J := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    calc (I ⊔ J) ^ (k + 1) * (I ⊔ J) ≤ (I ^ (k + 1) ⊔ J) * (I ⊔ J) := Ideal.mul_mono_left ih
      _ ≤ I ^ (k + 1 + 1) ⊔ J := by
        refine Ideal.mul_le.2 fun a ha b hb => ?_
        obtain ⟨a1, ha1, a2, ha2, rfl⟩ := Submodule.mem_sup.1 ha
        obtain ⟨b1, hb1, b2, hb2, rfl⟩ := Submodule.mem_sup.1 hb
        have e : (a1 + a2) * (b1 + b2) = a1 * b1 + (a1 * b2 + a2 * (b1 + b2)) := by ring
        rw [e]
        refine Ideal.add_mem _ (Ideal.mem_sup_left ?_) (Ideal.mem_sup_right (Ideal.add_mem _
          (Ideal.mul_mem_left _ _ hb2) (Ideal.mul_mem_right _ _ ha2)))
        rw [pow_succ I (k + 1)]; exact Ideal.mul_mem_mul ha1 hb1

theorem ideal_one_pow_succ_le (ϖ : O) (b : Bool) (k : ℕ) : KdI B τ i ϖ 1 b ^ (k + 1) ≤ KdI B τ i ϖ (k + 1) b := by
  unfold KdI
  rw [pow_one]
  refine (sup_pow_le _ _ k).trans (sup_le_sup_right ?_ _)
  rw [Ideal.map_pow]

theorem l_mem (ϖ : O) (b : Bool) (l : ℕ) (hl : ϖ ∣ (l : O)) : ((l : (BlockInvariantSubring O q B)[X])) ∈ KdI B τ i ϖ 1 b := by
  obtain ⟨c, hc⟩ := hl
  have : ((l : (BlockInvariantSubring O q B)[X])) = C (blockInvariantConstants O q B ϖ) * C (blockInvariantConstants O q B c) := by
    rw [← map_mul, ← map_mul, ← hc, map_natCast, map_natCast]
  rw [this, KdI, pow_one]
  exact Ideal.mem_sup_left (Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem C (Ideal.subset_span (Or.inl rfl))))

theorem pow_one_sub (hP : FamilyConstructionStatements.PowCongruenceImproves) {R : Type} [CommRing R] (I : Ideal R) (l : ℕ) (hl : (l : R) ∈ I) (x : R)
    (hx : x - 1 ∈ I) (n : ℕ) : x ^ (l ^ n) - 1 ∈ I ^ (n + 1) := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [show x ^ l ^ (n + 1) = (x ^ l ^ n) ^ l by rw [pow_succ, pow_mul]]
    exact hP R I l (n + 1) _ hl (by omega) ih


variable (g1 g2 : Fin q → Polynomial O) (ϖ : O) (l : ℕ)

def ePol : (BlockInvariantSubring O q B)[X] := (g2 i * blkPol B τ i false).map (blockInvariantConstants O q B)

theorem e_one (hg : g1 i * blkPol B τ i true + g2 i * blkPol B τ i false = 1) :
    ePol B τ i g2 - 1 ∈ KdI B τ i ϖ 1 true := by
  have h1 : ePol B τ i g2 - 1 = -((g1 i).map (blockInvariantConstants O q B) * fBlk B i true) +
      (g1 i).map (blockInvariantConstants O q B) * (fBlk B i true - (blkPol B τ i true).map (blockInvariantConstants O q B)) := by
    have := congrArg (Polynomial.map (blockInvariantConstants O q B)) hg
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one] at this
    rw [ePol, ← this]; ring
  rw [h1, KdI, pow_one]
  exact Ideal.add_mem _ (Ideal.mem_sup_right (Ideal.neg_mem_iff _ |>.2 (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))))
    (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (blockPoly_sub B τ i true ϖ)))

theorem e_zero : ePol B τ i g2 ∈ KdI B τ i ϖ 1 false := by
  have h1 : ePol B τ i g2 = (g2 i).map (blockInvariantConstants O q B) * fBlk B i false -
      (g2 i).map (blockInvariantConstants O q B) * (fBlk B i false - (blkPol B τ i false).map (blockInvariantConstants O q B)) := by
    rw [ePol, Polynomial.map_mul]; ring
  rw [h1, KdI, pow_one]
  exact Ideal.sub_mem _ (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)))
    (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (blockPoly_sub B τ i false ϖ)))

theorem eps_true (hP : FamilyConstructionStatements.PowCongruenceImproves) (hg : g1 i * blkPol B τ i true + g2 i * blkPol B τ i false = 1)
    (hl : ϖ ∣ (l : O)) (n : ℕ) : ePol B τ i g2 ^ (l ^ n) - 1 ∈ KdI B τ i ϖ (n + 1) true :=
  ideal_one_pow_succ_le B τ i ϖ true n (pow_one_sub hP _ l (l_mem B τ i ϖ true l hl) _ (e_one B τ i g1 g2 ϖ hg) n)

theorem eps_false (hl2 : 2 ≤ l) (n : ℕ) : ePol B τ i g2 ^ (l ^ n) ∈ KdI B τ i ϖ (n + 1) false := by
  have hn : n < l ^ n := Nat.lt_pow_self (by omega)
  exact ideal_one_pow_succ_le B τ i ϖ false n (Ideal.pow_le_pow_right (by omega) (Ideal.pow_mem_pow (e_zero B τ i g2 ϖ) _))

end InvariantIdealPowers
end Classicality
end
end
section

open scoped Classical
open Polynomial
noncomputable section
namespace Classicality
namespace NormValueEvaluation
open BlockPolynomialFamilyDefs WeylRelabelSymmetricInvariants InvariantSubalgebraIdeal BlockPolynomialInclusion InvariantIdealPowers SplitPolynomialNorm
variable {O : Type} [CommRing O] [Nontrivial O] {q N : ℕ} (B : Finset (Fin N)) (τ : PlaceRankIndex q N → Oˣ) (i : Fin q)
  (g2 : Fin q → Polynomial O) (l n : ℕ)

theorem nrm_val (hR : FamilyConstructionStatements.NormEqResultant) (b : Bool) (F : (BlockInvariantSubring O q B)[X]) :
    ((normAlongMonic (fBlk B i b) (blockOrCompl B b).card F : BlockInvariantSubring O q B) : LaurentRingAtQ O q N) =
      ∏ a ∈ blockOrCompl B b, (F.map (incl O q B)).eval (laurentVar O (i, a)) :=
  nrm_eq hR (incl O q B) (blockOrCompl B b) (fun a => laurentVar O (i, a)) (fBlk B i b) (blockPoly_monic B i b) (blockPoly_map_eq_prod B i b) F

omit [Nontrivial O] in
theorem eps_eval (a : Fin N) :
    ((ePol B τ i g2 ^ (l ^ n)).map (incl O q B)).eval (laurentVar O (i, a)) = idempotentApprox B τ g2 l n (i, a) := by
  have h : (incl O q B).comp (blockInvariantConstants O q B) = algebraMap O (LaurentRingAtQ O q N) := RingHom.ext fun _ => rfl
  rw [ePol, Polynomial.map_pow, Polynomial.map_map, h, eval_pow, eval_map, idempotentApprox, Polynomial.aeval_def]

omit [Nontrivial O] in
theorem t_tInv (z : PlaceRankIndex q N) : laurentVar O z * tInv O z = 1 := by
  rw [laurentVar, tInv, AddMonoidAlgebra.single_mul_single, add_neg_cancel, one_mul]; rfl

theorem prod_tInv_mem_invariants (hR : FamilyConstructionStatements.NormEqResultant) (b : Bool) : (∏ a ∈ blockOrCompl B b, tInv O (i, a)) ∈ BlockInvariantSubalgebra O B := by
  have h1 : ((normAlongMonic (fBlk B i b) (blockOrCompl B b).card X : BlockInvariantSubring O q B) : LaurentRingAtQ O q N) = ∏ a ∈ blockOrCompl B b, laurentVar O (i, a) := by
    rw [nrm_val B i hR b]; simp
  have hx : (∏ a ∈ blockOrCompl B b, laurentVar O (i, a)) ∈ BlockInvariantSubalgebra O B := by
    have := (normAlongMonic (fBlk (O := O) (q := q) B i b) (blockOrCompl B b).card X).2; rw [h1] at this; exact this
  refine inv_mem hx ?_
  rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun a _ => t_tInv _

theorem U_eq (hR : FamilyConstructionStatements.NormEqResultant) (b : Bool) (η : O) : ∃ U : BlockInvariantSubring O q B,
    (U : LaurentRingAtQ O q N) = ∏ a ∈ blockOrCompl B b, (1 + algebraMap O _ η * uV B τ g2 l n (i, a)) ∧
    ∀ 𝔞 : Ideal (BlockInvariantSubring O q B), (X + C (blockInvariantConstants O q B η) * ePol B τ i g2 ^ (l ^ n)) - X ∈ Ideal.map C 𝔞 ⊔ Ideal.span {fBlk B i b} →
      U - 1 ∈ 𝔞 := by
  let T : BlockInvariantSubring O q B := ⟨_, prod_tInv_mem_invariants B i hR b⟩
  refine ⟨T * normAlongMonic (fBlk B i b) (blockOrCompl B b).card (X + C (blockInvariantConstants O q B η) * ePol B τ i g2 ^ (l ^ n)), ?_, fun 𝔞 h => ?_⟩
  · rw [Subring.coe_mul, nrm_val B i hR b, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ => ?_
    simp only [Polynomial.map_add, Polynomial.map_mul, map_X, map_C, eval_add, eval_mul, eval_X, eval_C,
      eps_eval, uV]
    have := t_tInv (O := O) (i, a)
    change tInv O (i, a) * (laurentVar O (i, a) + algebraMap O _ η * idempotentApprox B τ g2 l n (i, a)) = _
    linear_combination this
  · have hTX : T * normAlongMonic (fBlk B i b) (blockOrCompl B b).card X = 1 := by
      apply Subtype.ext
      rw [Subring.coe_mul, nrm_val B i hR b, ← Finset.prod_mul_distrib]
      simp only [map_X, eval_X, Subring.coe_one]
      exact Finset.prod_eq_one fun a _ => by rw [mul_comm]; exact t_tInv _
    have := nrm_cong (fBlk B i b) (blockPoly_monic B i b) (blockOrCompl B b).card 𝔞 _ X h
    rw [show T * normAlongMonic (fBlk B i b) (blockOrCompl B b).card (X + C (blockInvariantConstants O q B η) * ePol B τ i g2 ^ (l ^ n)) - 1 =
      T * (normAlongMonic (fBlk B i b) (blockOrCompl B b).card (X + C (blockInvariantConstants O q B η) * ePol B τ i g2 ^ (l ^ n)) -
        normAlongMonic (fBlk B i b) (blockOrCompl B b).card X) by rw [mul_sub, hTX]]
    exact Ideal.mul_mem_left _ _ this

theorem V_eq (hR : FamilyConstructionStatements.NormEqResultant) (b : Bool) (c : BlockInvariantSubring O q B) : ∃ V : BlockInvariantSubring O q B,
    (V : LaurentRingAtQ O q N) = ∏ a ∈ blockOrCompl B b, (1 + (c : LaurentRingAtQ O q N) * idempotentApprox B τ g2 l n (i, a)) ∧
    ∀ (𝔞 : Ideal (BlockInvariantSubring O q B)) (d : BlockInvariantSubring O q B), (1 + C c * ePol B τ i g2 ^ (l ^ n)) - C d ∈ Ideal.map C 𝔞 ⊔ Ideal.span {fBlk B i b} →
      V - d ^ (blockOrCompl B b).card ∈ 𝔞 := by
  refine ⟨normAlongMonic (fBlk B i b) (blockOrCompl B b).card (1 + C c * ePol B τ i g2 ^ (l ^ n)), ?_, fun 𝔞 d h => ?_⟩
  · rw [nrm_val B i hR b]
    refine Finset.prod_congr rfl fun a _ => ?_
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one, map_C, eval_add, eval_mul, eval_one,
      eval_C, eps_eval]
    rfl
  · have hd : normAlongMonic (fBlk B i b) (blockOrCompl B b).card (C d) = d ^ (blockOrCompl B b).card := by
      apply Subtype.ext
      rw [nrm_val B i hR b]; simp; rfl
    have := nrm_cong (fBlk B i b) (blockPoly_monic B i b) (blockOrCompl B b).card 𝔞 _ _ h
    rwa [hd] at this

end NormValueEvaluation
end Classicality
end
end
section

open scoped Classical
open Polynomial
noncomputable section
namespace Classicality
namespace DivXEvaluationCongruence
open BlockPolynomialFamilyDefs WeylRelabelSymmetricInvariants InvariantSubalgebraIdeal GeometricBinomialIdentity
variable {O : Type} [CommRing O] {q N : ℕ} (B : Finset (Fin N)) (τ : PlaceRankIndex q N → Oˣ) (g2 : Fin q → Polynomial O)
  (l n : ℕ)

theorem fact (ϖ : O) (η' : Fin q → O) (b' : Fin q → ℕ → O) (κ : ℕ → ℕ) (i : Fin q) (a : Fin N) :
    1 + algebraMap O (LaurentRingAtQ O q N) ϖ * cD B τ g2 l ϖ η' b' κ n (i, a) 0 =
      (1 + algebraMap O _ (ϖ * η' i) * uV B τ g2 l n (i, a)) *
        (1 + algebraMap O _ ϖ * xD B τ g2 l n (ϖ * η' i) (κ n) (b' i) i * idempotentApprox B τ g2 l n (i, a)) := by
  simp only [cD, uV, map_mul]; ring

theorem divX_eval {R : Type} [CommRing R] (p : R[X]) (x : R) : p.eval x = 1 + x * p.divX.eval x + (p.coeff 0 - 1) := by
  conv_lhs => rw [← divX_mul_X_add p]
  simp only [eval_add, eval_mul, eval_X, eval_C]; ring

theorem coeff_prod {R : Type} [CommRing R] {ι : Type} (S : Finset ι) (c : ι → R) :
    (∏ a ∈ S, (1 + X * C (c a))).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, eval_prod]; simp

theorem pi_eq (η : O) (i : Fin q) : ∏ a, (1 + algebraMap O (LaurentRingAtQ O q N) η * uV B τ g2 l n (i, a)) =
    1 + algebraMap O _ η * piD B τ g2 l n η i := by
  have h := divX_eval (generatingProduct B τ g2 l n i) (algebraMap O _ η)
  rw [generatingProduct, coeff_prod, sub_self, add_zero] at h
  rw [piD, generatingProduct, ← h, eval_prod]
  simp only [eval_add, eval_one, eval_mul, eval_X, eval_C]

theorem zeta_eq (η : O) (i : Fin q) : ∏ a ∈ B, (1 + η * ((τ (i, a))⁻¹ : Oˣ)) = 1 + η * blockProdDivXEval B τ η i := by
  have h := divX_eval (∏ a ∈ B, (1 + X * C (((τ (i, a))⁻¹ : Oˣ) : O))) η
  rw [coeff_prod, sub_self, add_zero] at h
  rw [blockProdDivXEval, ← h, eval_prod]
  simp only [eval_add, eval_one, eval_mul, eval_X, eval_C]

theorem bin_mod (ϖ η' : O) (m : ℕ) (c : ℕ → O) (hb : IsTruncatedBinomialRoot ϖ (ϖ * η') m c) (K : ℕ) (i : Fin q) :
    ∃ Z ∈ BlockInvariantSubalgebra O B, (1 + algebraMap O (LaurentRingAtQ O q N) (ϖ * η') * piD B τ g2 l n (ϖ * η') i) *
      (1 + algebraMap O _ ϖ * xD B τ g2 l n (ϖ * η') K c i) ^ m -
        algebraMap O _ (∏ a ∈ B, (1 + ϖ * η' * ((τ (i, a))⁻¹ : Oˣ))) = algebraMap O _ (ϖ ^ K) * Z := by
  set η := ϖ * η' with hη
  set W := wD B τ g2 l n η K i with hW
  set p' := piD B τ g2 l n η i with hp'
  obtain ⟨y, hy⟩ := bin_apply ϖ η m c hb K W
  have hx : xD B τ g2 l n η K c i = ∑ k ∈ Finset.range K, algebraMap O (LaurentRingAtQ O q N) (c k) * W ^ (k + 1) := rfl
  have hH : algebraMap O (LaurentRingAtQ O q N) η * ∑ k ∈ Finset.range K, (-1) ^ (k + 1) * algebraMap O _ η ^ k * p' ^ (k + 1) =
      -(algebraMap O _ η * p') * ∑ k ∈ Finset.range K, (-(algebraMap O _ η * p')) ^ k := by
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  have hkey := keyId (1 + algebraMap O (LaurentRingAtQ O q N) η * p') p' (algebraMap O _ (∏ a ∈ B, (1 + η * ((τ (i, a))⁻¹ : Oˣ))))
    (algebraMap O _ (blockProdDivXEval B τ η i)) (algebraMap O _ η) W _ _ K rfl
    (by rw [zeta_eq, map_add, map_one, map_mul]) rfl (geom _ K) hH
  have hyW : Polynomial.aeval W y ∈ BlockInvariantSubalgebra O B := by
    rw [show W = (BlockInvariantSubalgebra O B).val ⟨W, wD_mem_invariants B τ g2 l n η K i⟩ from rfl, Polynomial.aeval_algHom_apply]
    exact (Polynomial.aeval (⟨W, wD_mem_invariants B τ g2 l n η K i⟩ : BlockInvariantSubalgebra O B) y).2
  have hπ : 1 + algebraMap O (LaurentRingAtQ O q N) η * p' ∈ BlockInvariantSubalgebra O B :=
    Subalgebra.add_mem _ (Subalgebra.one_mem _) (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
      (piD_mem_invariants B τ g2 l n η i))
  refine ⟨(1 + algebraMap O _ η * p' - algebraMap O _ (∏ a ∈ B, (1 + η * ((τ (i, a))⁻¹ : Oˣ)))) *
      (-(algebraMap O _ η' * p')) ^ K + (1 + algebraMap O _ η * p') * algebraMap O _ ϖ * Polynomial.aeval W y, ?_, ?_⟩
  · refine Subalgebra.add_mem _ (Subalgebra.mul_mem _ (Subalgebra.sub_mem _ hπ (Subalgebra.algebraMap_mem _ _))
      (Subalgebra.pow_mem _ (Subalgebra.neg_mem _ (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
        (piD_mem_invariants B τ g2 l n η i))) _)) (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ hπ (Subalgebra.algebraMap_mem _ _)) hyW)
  · rw [hx, hy]
    rw [hη] at hkey ⊢
    simp only [map_mul, map_pow] at hkey ⊢
    linear_combination hkey

end DivXEvaluationCongruence
end Classicality
end
end
section

open scoped Classical
open Polynomial Filter
noncomputable section
namespace Classicality
namespace InvariantCongruenceAssembly
open BlockPolynomialFamilyDefs WeylRelabelSymmetricInvariants InvariantSubalgebraIdeal BlockPolynomialInclusion InvariantIdealPowers SplitPolynomialNorm NormValueEvaluation DivXEvaluationCongruence

theorem clC_of (hP : FamilyConstructionStatements.PowCongruenceImproves) (hR : FamilyConstructionStatements.NormEqResultant) : FamilyConstructionStatements.ClC := by
  intro O _ _ q m N B τ g1 g2 l ϖ η' b' κ hg hcard hl2 hl hbin j
  rw [Filter.eventually_atTop]
  refine ⟨j, fun n hn i b => ?_⟩
  refine exists_expansion_mod_pow B τ ϖ j (κ n) _ _ ?_
  let X1 : BlockInvariantSubring O q B := ⟨xD B τ g2 l n (ϖ * η' i) (κ n) (b' i) i, xD_mem_invariants B τ g2 l n (ϖ * η' i) (κ n) (b' i) i⟩
  let cv : BlockInvariantSubring O q B := blockInvariantConstants O q B ϖ * X1
  have hP1 : ∀ S : Finset (Fin N), ∏ a ∈ S, (1 + algebraMap O (LaurentRingAtQ O q N) ϖ * cD B τ g2 l ϖ η' b' κ n (i, a) 0) =
      (∏ a ∈ S, (1 + algebraMap O _ (ϖ * η' i) * uV B τ g2 l n (i, a))) *
        ∏ a ∈ S, (1 + (cv : LaurentRingAtQ O q N) * idempotentApprox B τ g2 l n (i, a)) := by
    intro S; rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun a _ => by rw [fact]; rfl
  have hJ : JdI B τ ϖ ^ (n + 1) ≤ JdI B τ ϖ ^ j := Ideal.pow_le_pow_right (by omega)
  obtain ⟨UF, hUF, hUF1⟩ := U_eq B τ i g2 l n hR false (ϖ * η' i)
  have hu : UF - 1 ∈ JdI B τ ϖ ^ (n + 1) := hUF1 _ (by
    rw [add_sub_cancel_left]; exact Ideal.mul_mem_left _ _ (eps_false B τ i g2 ϖ l hl2 n))
  cases b with
  | false =>
    obtain ⟨V, hV, hV1⟩ := V_eq B τ i g2 l n hR false cv
    have hv : V - 1 ∈ JdI B τ ϖ ^ (n + 1) := by
      have := hV1 _ 1 (by
        rw [map_one, add_sub_cancel_left]; exact Ideal.mul_mem_left _ _ (eps_false B τ i g2 ϖ l hl2 n))
      rwa [one_pow] at this
    refine ⟨UF * V - 1, Ideal.mem_sup_left (hJ ?_), ?_⟩
    · have e : UF * V - 1 = (UF - 1) * V + (V - 1) := by ring
      rw [e]; exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hu) hv
    · simp only [blockOrCompl, Bool.false_eq_true, if_false] at hUF hV
      simp only [Bool.false_eq_true, if_false, map_one]
      rw [AddSubgroupClass.coe_sub, Subring.coe_mul, Subring.coe_one, hUF, hV, hP1]
  | true =>
    obtain ⟨UT, hUT, -⟩ := U_eq B τ i g2 l n hR true (ϖ * η' i)
    obtain ⟨V, hV, hV1⟩ := V_eq B τ i g2 l n hR true cv
    have hv : V - (1 + cv) ^ m ∈ JdI B τ ϖ ^ (n + 1) := by
      have := hV1 _ (1 + cv) (by
        rw [show (1 + C cv * ePol B τ i g2 ^ (l ^ n)) - C (1 + cv) = C cv * (ePol B τ i g2 ^ (l ^ n) - 1) by
          rw [map_add, map_one]; ring]
        exact Ideal.mul_mem_left _ _ (eps_true B τ i g1 g2 ϖ l hP (hg i) hl n))
      rwa [show (blockOrCompl B true).card = m from hcard] at this
    have hPi : 1 + algebraMap O (LaurentRingAtQ O q N) (ϖ * η' i) * piD B τ g2 l n (ϖ * η' i) i ∈ BlockInvariantSubalgebra O B :=
      Subalgebra.add_mem _ (Subalgebra.one_mem _) (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
        (piD_mem_invariants B τ g2 l n _ i))
    let Pi : BlockInvariantSubring O q B := ⟨_, hPi⟩
    have hUU : UT * UF = Pi := by
      apply Subtype.ext
      rw [Subring.coe_mul, hUT, hUF]
      simp only [blockOrCompl, if_true, Bool.false_eq_true, if_false]
      rw [Finset.prod_mul_prod_compl, pi_eq]
    obtain ⟨Z, hZ, hZe⟩ := bin_mod B τ g2 l n ϖ (η' i) m (b' i) (hbin i) (κ n) i
    have hZ' : Pi * (1 + cv) ^ m - blockInvariantConstants O q B (∏ a ∈ B, (1 + ϖ * η' i * ((τ (i, a))⁻¹ : Oˣ))) =
        blockInvariantConstants O q B (ϖ ^ κ n) * ⟨Z, hZ⟩ := by
      apply Subtype.ext
      simp only [AddSubgroupClass.coe_sub, Subring.coe_mul, SubmonoidClass.coe_pow, Subring.coe_add, Subring.coe_one, cst_coe]
      exact hZe
    refine ⟨UT * V - blockInvariantConstants O q B (∏ a ∈ B, (1 + ϖ * η' i * ((τ (i, a))⁻¹ : Oˣ))), ?_, ?_⟩
    · have e : UT * V - blockInvariantConstants O q B (∏ a ∈ B, (1 + ϖ * η' i * ((τ (i, a))⁻¹ : Oˣ))) =
          (UT * (-(UF - 1)) * V + Pi * (V - (1 + cv) ^ m)) +
            (Pi * (1 + cv) ^ m - blockInvariantConstants O q B (∏ a ∈ B, (1 + ϖ * η' i * ((τ (i, a))⁻¹ : Oˣ)))) := by
        rw [← hUU]; ring
      rw [e, hZ']
      refine Ideal.add_mem _ (Ideal.mem_sup_left (hJ (Ideal.add_mem _ ?_ (Ideal.mul_mem_left _ _ hv))))
        (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)))
      exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ ((Ideal.neg_mem_iff _).2 hu))
    · simp only [blockOrCompl, if_true] at hUT hV
      simp only [if_true]
      rw [AddSubgroupClass.coe_sub, Subring.coe_mul, hUT, hV, cst_coe, hP1]

end InvariantCongruenceAssembly

theorem clC_holds : FamilyConstructionStatements.ClC := InvariantCongruenceAssembly.clC_of PowerCongruenceResultantNorm.powL PowerCongruenceResultantNorm.normEqResultant_holds

end Classicality
end
end
section

namespace Classicality
namespace UnitTorsionInputs
theorem familyAtQExists_holds : T.FamilyAtQExists := familyAtQExists_of_clB_of_clC clB_holds clC_holds
end UnitTorsionInputs
end Classicality
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa siegel)
open NormFunctor (diamondEliminationIdeal)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace BlockPositionRelations
open SectionRestrictionMapDefs
theorem posB_surj (m : ℕ) (k : Fin (2 * m)) : ∃ b a, k = posB m b a := by
  by_cases hk : k.val < m
  · exact ⟨false, ⟨k.val, hk⟩, Fin.ext (by simp [posB])⟩
  · exact ⟨true, ⟨k.val - m, by omega⟩, Fin.ext (by simp [posB]; omega)⟩
section
variable [Rank] {L : Fld} [NumberField L] [IsCMField L] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U} {Λ₂ : AuxiliaryLocalData L l (q + q) U}
  {S : Finset (Pl L)} {Jt : AutomorphicCohomology.LocalLevelFamily L} {𝒬t : GlobalLevelData Λ (2 * Rank.r) (hU l S Jt)} {𝒬₂ : GlobalLevelData Λ₂ Rank.r (GLa L Rank.r)}
  {twistedPlaceIndex : ∀ n, 𝒬t.I n → Pl L × ℕ} {ix₂ : ∀ n, 𝒬₂.I n → Pl L × ℕ × Bool}
  {O' A : Type} [CommRing O'] [CommRing A] [Algebra O' A] {J : Ideal A} {h h₂ : ℕ} {η : Fin h → A} {η₂ : Fin h₂ → A}
  {c : ℕ → PlaceRankIndex q (2 * Rank.r) → Fin h → LaurentRingAtQ O' q (2 * Rank.r)} {c₂ : ℕ → PlaceRankIndex (q + q) Rank.r → Fin h₂ → LaurentRingAtQ O' (q + q) Rank.r}
  {ρ : ∀ n, 𝒬t.R J n →+* 𝒬₂.R J n}
theorem rel_mem (hR : IsRho 𝒬t 𝒬₂ twistedPlaceIndex ix₂ J ρ) (hP : IsImageFamily 𝒬t 𝒬₂ J ρ (𝒬t.P J η c) (𝒬₂.P J η₂ c₂)) (n : ℕ) (z : PlaceRankIndex q (2 * Rank.r)) :
    ρ n ((𝒬t.δ J n z : 𝒬t.R J n) - 1 - 𝒬t.P J η c n z) ∈ diamondEliminationIdeal (𝒬₂.δ J n) (𝒬₂.P J η₂ c₂ n) := by
  obtain ⟨i, k⟩ := z
  obtain ⟨b, a, rfl⟩ := posB_surj _ k
  cases b
  · rw [map_sub, map_sub, map_one, (hR.fst n i a).1, ← (hP n i a).1]
    exact Ideal.subset_span ⟨(Fin.castAdd q i, a), rfl⟩
  · have h1 := (hR.snd n i a).1
    have h2 := (hP n i a).2
    have e : ρ n ((𝒬t.δ J n (i, posB _ true a) : 𝒬t.R J n) - 1 - 𝒬t.P J η c n (i, posB _ true a)) =
        -(ρ n (𝒬t.δ J n (i, posB _ true a)) * (1 + ρ n (𝒬t.P J η c n (i, posB _ true a)))) *
          ((𝒬₂.δ J n (Fin.natAdd q i, a.rev) : 𝒬₂.R J n) - 1 - 𝒬₂.P J η₂ c₂ n (Fin.natAdd q i, a.rev)) := by
      rw [map_sub, map_sub, map_one]
      linear_combination (1 + ρ n (𝒬t.P J η c n (i, posB _ true a))) * h1 - ρ n (𝒬t.δ J n (i, posB _ true a)) * h2
    rw [e]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨(Fin.natAdd q i, a.rev), rfl⟩)
end
end BlockPositionRelations
end Classicality
end
end
