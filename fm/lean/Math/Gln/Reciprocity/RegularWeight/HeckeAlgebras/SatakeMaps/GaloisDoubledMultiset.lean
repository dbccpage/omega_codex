import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeMaps.ElementarySymmetric
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeMaps.DoubleSumReindexing
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
import Gln.Functoriality.SmallRank.AutomorphicForms.WeakLifts.SatakeParameters
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.Topology
import Mathlib
import Gln.Reciprocity.RegularWeight.GroupTheory.Characters.Division
import Gln.Reciprocity.RegularWeight.RepresentationTheory.Semisimple.CharacterSplitting
import Gln.Reciprocity.RegularWeight.Statements.LocalGlobalCompatibility.HeckeRingsGaloisPoints
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryFaces.InductionCases
import Gln.Reciprocity.RegularWeight.Algebra.CommutativeRings.UniversalResultant
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.LimitRepresentation
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeMaps.ScaledMultisetPolynomials
import Gln.Reciprocity.RegularWeight.NumberFields.CMFields.SplitPrimeChebotarev
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeMaps.LocalHeckeOperators
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace SatakeEvaluation

theorem iota_residueCardUnit_eq {F : Fld} [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (w : Pl F)
    (hp : (p : 𝓞 F) ∉ w.asIdeal) : ι (algebraMap (Ol p) (Ql p) ((qu p w : (Ol p)ˣ) : Ol p)) = ((SymplecticTransfer.qv w : ℝ) : ℂ) := by
  have := UnitPowerTwist.unitPow p ι w hp 1
  simpa using this

theorem residueCard_ne_zero {F : Fld} [NumberField F] (w : Pl F) : ((SymplecticTransfer.qv w : ℝ) : ℂ) ≠ 0 := by
  simp only [SymplecticTransfer.qv, ne_eq, Complex.ofReal_eq_zero, Nat.cast_eq_zero, Ideal.absNorm_eq_zero_iff]
  exact w.ne_bot

end SatakeEvaluation

theorem satEv_holds : GaloisOfStatements.SatEv := by
  intro F _ _ p _ ι n P S j hn hS hov hsph x
  obtain ⟨⟨w, hw1, hw2⟩, k⟩ := x
  have hc1 : cP w ∉ S := fun h => hw1 (by simpa [UnitaryLift.conjPlace_conjPlace₆] using (hS _ h).2)
  have hc2 : cP (cP w) ≠ cP w := by rw [UnitaryLift.conjPlace_conjPlace₆]; exact fun h => hw2 h.symm
  have hpw : (p : 𝓞 F) ∉ w.asIdeal := fun h => hw1 (hov (show w ∈ UnitaryTraceFormula.ovP F p from h))
  have hpc : (p : 𝓞 F) ∉ (cP w).asIdeal := fun h => hc1 (hov (show cP w ∈ UnitaryTraceFormula.ovP F p from h))
  have cs : Multiset.card (AutomorphicTensorProduct.sat (P.loc w)) = n := BaseChangeAndInduction.sat_card BaseChangeAndInduction.Main.glob P hn (hsph w hw1)
  have cs' : Multiset.card (AutomorphicTensorProduct.sat (P.loc (cP w))) = n := BaseChangeAndInduction.sat_card BaseChangeAndInduction.Main.glob P hn (hsph _ hc1)
  have hq := SatakeEvaluation.residueCard_ne_zero w
  have qc : SymplecticTransfer.qv (cP w) = SymplecticTransfer.qv w := UnitaryLift.residueCard_conjPlace₅ w
  have hk : (k : ℕ) ≤ 2 * n := by have := k.2; omega
  simp only [siegelSatake, AlgHom.comp_apply, aeval_X, map_sum]
  have twC : ∀ c, tw p n S j (C c) = C c := fun c => by simp [tw, MvPolynomial.algebraMap_eq]
  have thC : ∀ c, thP p ι n S P (C c) = algebraMap (Ol p) (Ql p) c := fun c => by simp [thP]
  set s := AutomorphicTensorProduct.sat (P.loc w) with hs
  set s' := (AutomorphicTensorProduct.sat (P.loc (cP w))).map (·⁻¹) with hs'
  have cs'' : Multiset.card s' = n := by rw [hs', Multiset.card_map, cs']
  set q : ℂ := ((SymplecticTransfer.qv w : ℝ) : ℂ) with hqdef
  have rhs : UnitaryTraceFormula.ev w (2 * n) k (GaloisOfStatements.doubledSatakeMultiset n P j w) = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (k : ℕ),
      (fun a b => q ^ ((((k : ℕ) * (2 * n - k) : ℕ) : ℂ) / 2) * ((q ^ ((n : ℂ) / 2 + j)) ^ a * s.esymm a) *
        ((q ^ (-((n : ℂ) / 2 + j))) ^ b * s'.esymm b)) x.1 x.2 := by
    rw [UnitaryTraceFormula.ev, GaloisOfStatements.doubledSatakeMultiset, EsymmResidueUnit.esymm_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [EsymmResidueUnit.esymm_map_mul, EsymmResidueUnit.esymm_map_mul]
    ring
  rw [rhs]
  refine Eq.trans ?_ (SatakeDoubleSumReindex.dblSum (fun a b => q ^ ((((k : ℕ) * (2 * n - k) : ℕ) : ℂ) / 2) * ((q ^ ((n : ℂ) / 2 + j)) ^ a * s.esymm a) * ((q ^ (-((n : ℂ) / 2 + j))) ^ b * s'.esymm b)) (n := n) (k := k) ?_)
  · refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
    simp only [Finset.mem_range] at ha hb
    split_ifs with h
    · simp only [map_mul, twC, thC, map_pow]
      rw [SatakeEvaluation.iota_residueCardUnit_eq p ι w hpw,
        UnitPowerTwist.thTw p ι n S P j w ⟨hw1, hw2⟩ hpw a (by omega) true,
        UnitPowerTwist.thTw p ι n S P j (cP w) ⟨hc1, hc2⟩ hpc b (by omega) false]
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [UnitaryTraceFormula.ev, UnitaryTraceFormula.ev, qc, ← h]
      linear_combination (s.esymm a * s'.esymm b) * SatakeDoubleSumReindex.keyPow q hq n a b j (by omega) (by omega)
    · simp
  · intro a b _ hab
    rcases hab with hab | hab
    · simp [EsymmResidueUnit.esymm_eq_zero s (show Multiset.card s < a by omega)]
    · simp [EsymmResidueUnit.esymm_eq_zero s' (show Multiset.card s' < b by omega)]

end WeightedShifting
end
end
section
noncomputable section
namespace WeightedShifting
namespace ShiftSumPigeonhole

def S (u : ℤ → ℤ) (R : ℤ) (k : ℤ) : ℤ := ∑ j ∈ Finset.Icc (-R) k, u j

lemma S_low (u : ℤ → ℤ) (R k : ℤ) (hk : k < -R) : S u R k = 0 := by
  rw [S, Finset.Icc_eq_empty (by omega)]; simp

lemma S_step (u : ℤ → ℤ) (R : ℤ) (hu : ∀ k, k < -R → u k = 0) (k : ℤ) : S u R k = S u R (k - 1) + u k := by
  by_cases hk : -R ≤ k
  · have e : Finset.Icc (-R) k = insert k (Finset.Icc (-R) (k - 1)) := by ext j; simp; omega
    rw [S, S, e, Finset.sum_insert (by simp), add_comm]
  · rw [S_low u R k (by omega), S_low u R (k - 1) (by omega), hu k (by omega)]; simp

lemma S_high (u : ℤ → ℤ) (R : ℤ) (hu : ∀ k, R < k → u k = 0) (hu' : ∀ k, k < -R → u k = 0) :
    ∀ k, R ≤ k → S u R k = S u R R := by
  intro k hk
  induction k, hk using Int.le_induction with
  | base => rfl
  | succ k hk ih => rw [S_step u R hu' (k + 1), add_sub_cancel_right, ih, hu _ (by omega), add_zero]

lemma int_ind (P : ℤ → Prop) (m : ℤ) (h0 : ∀ k, k < m → P k) (hs : ∀ k, P (k - 1) → P k) : ∀ k, P k := by
  have h : ∀ n : ℕ, P (m + n) := by
    intro n
    induction n with
    | zero => simpa using hs m (h0 (m - 1) (by omega))
    | succ n ih => exact hs _ (by push_cast; simpa [add_sub_cancel_right, ← add_assoc] using ih)
  intro k
  by_cases hk : k < m
  · exact h0 k hk
  · have := h (k - m).toNat
    rwa [Int.toNat_of_nonneg (by omega), add_sub_cancel] at this

lemma pigeon (N : ℕ) (g : ℤ → ℤ) (W : Finset ℤ) (hc : W.card = N + 1) (h0 : ∀ k ∈ W, 0 ≤ g k)
    (hm : ∑ k ∈ W, g k ≤ N) : ∃ k ∈ W, g k = 0 := by
  by_contra hne
  simp only [not_exists, not_and] at hne
  have : ∑ k ∈ W, (1 : ℤ) ≤ ∑ k ∈ W, g k :=
    Finset.sum_le_sum fun k hk => by have := h0 k hk; have := hne k hk; omega
  rw [Finset.sum_const, hc] at this
  simp at this; omega

lemma shift_sum (g : ℤ → ℤ) (p q t : ℤ) :
    ∑ k ∈ Finset.Icc p q, g (k - t) = ∑ j ∈ Finset.Icc (p - t) (q - t), g j := by
  refine Finset.sum_nbij' (fun k => k - t) (fun j => j + t) ?_ ?_ ?_ ?_ ?_ <;> intros <;> simp_all <;> omega

end ShiftSumPigeonhole
end WeightedShifting
end
end
section
noncomputable section
namespace WeightedShifting
namespace NonnegShiftDecomposition
open ShiftSumPigeonhole

theorem exists_nonneg_shift_decomposition (N L : ℕ) (R : ℤ) (f : ℕ → ℤ → ℤ) (hL : N + 1 ≤ L)
    (hnn : ∀ i ≤ L, ∀ k, 0 ≤ f i k)
    (hlo : ∀ i ≤ L, ∀ k, k < -R → f i k = 0) (hhi : ∀ i ≤ L, ∀ k, R < k → f i k = 0)
    (hmass : ∀ i ≤ L, ∀ W : Finset ℤ, ∑ k ∈ W, f i k ≤ N)
    (hrel : ∀ i ≤ L, ∀ k : ℤ, f i (k - 1) + f 1 k + f 0 (k - i) = f i k + f 0 (k - 1) + f 1 (k - i)) :
    ∃ a b : ℤ → ℤ, (∀ k, 0 ≤ a k) ∧ (∀ k, 0 ≤ b k) ∧ ∀ i ≤ L, ∀ k, f i k = a k + b (k - i) := by
  set u : ℤ → ℤ := fun k => f 0 k - f 1 k with hu
  have hulo : ∀ k, k < -R → u k = 0 := fun k hk => by
    simp only [hu, hlo 0 (by omega) k hk, hlo 1 (by omega) k hk, sub_zero]
  have huhi : ∀ k, R < k → u k = 0 := fun k hk => by
    simp only [hu, hhi 0 (by omega) k hk, hhi 1 (by omega) k hk, sub_zero]
  have hA : ∀ i ≤ L, ∀ k, f 0 k - f i k = S u R k - S u R (k - i) := by
    intro i hi
    refine int_ind (fun k => f 0 k - f i k = S u R k - S u R (k - i)) (-R) ?_ ?_
    · intro k hk
      rw [hlo 0 (by omega) k hk, hlo i hi k hk, S_low _ _ _ hk, S_low _ _ _ (by omega)]
    · intro k ih
      have e1 := S_step u R hulo k
      have e2 := S_step u R hulo (k - i)
      have e3 := hrel i hi k
      simp only [hu] at e1 e2
      rw [show k - 1 - (i : ℤ) = k - i - 1 by ring] at ih
      linear_combination ih - e1 + e2 + e3
  have hhiS := S_high u R huhi hulo
  have hstep : ∀ i, i + 1 ≤ L → ∀ k, f (i + 1) k = f i k - u (k - i) := fun i hi k => by
    have e1 := hA (i + 1) hi k
    have e2 := hA i (by omega) k
    have e3 := S_step u R hulo (k - i)
    rw [show k - ((i + 1 : ℕ) : ℤ) = k - i - 1 by push_cast; ring] at e1
    linear_combination e2 - e1 - e3
  set W := Finset.Icc (-R) (R + L)
  have hsu : ∀ i ≤ L, ∑ k ∈ W, u (k - i) = S u R R := fun i hi => by
    rw [shift_sum, S]
    symm
    refine Finset.sum_subset (fun j hj => ?_) (fun j hj hj' => ?_)
    · simp only [Finset.mem_Icc] at hj ⊢; omega
    · simp only [Finset.mem_Icc, not_and_or, not_le] at hj'
      rcases hj' with h | h
      · exact hulo j h
      · exact huhi j h
  have hsumi : ∀ i ≤ L, ∑ k ∈ W, f i k = ∑ k ∈ W, f 0 k - i * S u R R := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      rw [Finset.sum_congr rfl fun k _ => hstep i hi k, Finset.sum_sub_distrib, ih (by omega), hsu i (by omega)]
      push_cast; ring
  have hc : S u R R = 0 := by
    have e := hsumi (N + 1) hL
    have m1 := hmass (N + 1) hL W
    have m0 := hmass 0 (by omega) W
    have p1 : 0 ≤ ∑ k ∈ W, f (N + 1) k := Finset.sum_nonneg fun k _ => hnn _ hL k
    have p0 : 0 ≤ ∑ k ∈ W, f 0 k := Finset.sum_nonneg fun k _ => hnn _ (by omega) k
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · push_cast at e; nlinarith
    · push_cast at e; nlinarith
  set b := S u R with hb
  have hf : ∀ i ≤ L, ∀ k, f i k = (f 0 k - b k) + b (k - i) := fun i hi k => by
    have := hA i hi k; linarith
  refine ⟨fun k => f 0 k - b k, b, ?_, ?_, hf⟩
  · have desc : ∀ y, f 0 y - b y < 0 → ∃ y', y' < y ∧ f 0 y' - b y' < 0 := by
      intro y hy
      obtain ⟨y', hy', h0⟩ := pigeon N (f 0) (Finset.Ico (y - (N + 1)) y) (by simp)
        (fun k _ => hnn 0 (by omega) k) (hmass 0 (by omega) _)
      simp only [Finset.mem_Ico] at hy'
      have hi : (y - y').toNat ≤ L := by omega
      have e := hf _ hi y
      have e2 := hnn _ hi y
      rw [show y - (((y - y').toNat : ℕ) : ℤ) = y' by omega] at e
      exact ⟨y', hy'.2, by linarith⟩
    have key : ∀ n : ℕ, ∀ y, y < -R + n → 0 ≤ f 0 y - b y := by
      intro n
      induction n with
      | zero => intro y hy; rw [hlo 0 (by omega) y (by simpa using hy), hb, S_low _ _ _ (by simpa using hy)]; simp
      | succ n ih =>
        intro y hy
        by_cases h : y < -R + n
        · exact ih y h
        · by_contra hneg
          obtain ⟨y', h1, h2⟩ := desc y (by linarith)
          have := ih y' (by omega)
          linarith
    intro y
    exact key (y + R + 1).toNat y (by omega)
  · have asc : ∀ z, b z < 0 → ∃ z', z < z' ∧ b z' < 0 := by
      intro z hz
      obtain ⟨z', hz', h0⟩ := pigeon N (f 0) (Finset.Ioc z (z + (N + 1))) (by simp)
        (fun k _ => hnn 0 (by omega) k) (hmass 0 (by omega) _)
      simp only [Finset.mem_Ioc] at hz'
      have hi : (z' - z).toNat ≤ L := by omega
      have e := hf _ hi z'
      have e2 := hnn _ hi z'
      have e3 := hf 0 (by omega) z'
      rw [show z' - (((z' - z).toNat : ℕ) : ℤ) = z by omega] at e
      simp only [Nat.cast_zero, sub_zero] at e3
      exact ⟨z', hz'.1, by linarith⟩
    have key : ∀ n : ℕ, ∀ z, R - n < z → 0 ≤ b z := by
      intro n
      induction n with
      | zero => intro z hz; rw [hhiS z (by simp at hz; omega), hc]
      | succ n ih =>
        intro z hz
        by_cases h : R - n < z
        · exact ih z h
        · by_contra hneg
          obtain ⟨z', h1, h2⟩ := asc z (by linarith)
          have := ih z' (by omega)
          linarith
    intro z
    exact key (R - z + 1).toNat z (by omega)

end NonnegShiftDecomposition
end WeightedShifting
end
end
section
noncomputable section
open scoped Classical
namespace WeightedShifting
namespace MultisetLocalDecomposition

variable {X : Type} (T : ℤ → X → X)

lemma inj_T (hT : ∀ j k x, T j (T k x) = T (j + k) x) (h0 : ∀ x, T 0 x = x) (j : ℤ) :
    Function.Injective (T j) := fun a b e => by
  have := congrArg (T (-j)) e
  rwa [hT, hT, neg_add_cancel, h0, h0] at this

lemma count_map (hT : ∀ j k x, T j (T k x) = T (j + k) x) (h0 : ∀ x, T 0 x = x) (P : Multiset X) (j : ℤ)
    (z : X) : (P.map (T j)).count z = P.count (T (-j) z) := by
  conv_lhs => rw [show z = T j (T (-j) z) by rw [hT, add_neg_cancel, h0]]
  exact Multiset.count_map_eq_count' _ _ (inj_T T hT h0 j) _

lemma orbit (hT : ∀ j k x, T j (T k x) = T (j + k) x) (L : ℕ) (M : ℕ → Multiset X)
    (hfree : ∀ i ≤ L, ∀ x ∈ M i, ∀ k : ℤ, T k x = x → k = 0) (x : X) :
    (∀ i ≤ L, ∀ k, T k x ∉ M i) ∨ Function.Injective (fun k => T k x) := by
  by_cases h : ∃ i ≤ L, ∃ k, T k x ∈ M i
  · right
    obtain ⟨i, hi, j, hj⟩ := h
    intro k k' e
    simp only at e
    have e2 : T (k - k') (T j x) = T j x := by
      rw [hT, show k - k' + j = (j - k') + k by ring, ← hT, e, hT, sub_add_cancel]
    have := hfree i hi _ hj _ e2
    omega
  · left
    intro i hi k hk
    exact h ⟨i, hi, k, hk⟩

lemma sum_count_le (M : Multiset X) (s : Finset X) : ∑ y ∈ s, M.count y ≤ Multiset.card M := by
  calc ∑ y ∈ s, M.count y ≤ ∑ y ∈ s ∪ M.toFinset, M.count y :=
        Finset.sum_le_sum_of_subset Finset.subset_union_left
    _ = Multiset.card M := Multiset.sum_count_eq_card fun a ha =>
        Finset.mem_union_right _ (Multiset.mem_toFinset.2 ha)

lemma local_dec (hT : ∀ j k x, T j (T k x) = T (j + k) x) (h0 : ∀ x, T 0 x = x) (N L : ℕ)
    (M : ℕ → Multiset X) (hL : N + 1 ≤ L) (hfree : ∀ i ≤ L, ∀ x ∈ M i, ∀ k : ℤ, T k x = x → k = 0)
    (hcard : ∀ i ≤ L, Multiset.card (M i) ≤ N)
    (hrel : ∀ i ≤ L, (M i).map (T 1) + M 1 + (M 0).map (T i) = M i + (M 0).map (T 1) + (M 1).map (T i))
    (x : X) : ∃ a b : ℤ → ℤ, (∀ k, 0 ≤ a k) ∧ (∀ k, 0 ≤ b k) ∧
      (∀ i ≤ L, ∀ k, ((M i).count (T k x) : ℤ) = a k + b (k - i)) ∧ ∃ B : ℤ, ∀ k < B, (M 0).count (T k x) = 0 := by
  rcases orbit T hT L M hfree x with h | hinj
  · refine ⟨fun _ => 0, fun _ => 0, fun _ => le_rfl, fun _ => le_rfl, fun i hi k => ?_, 0, fun k _ => ?_⟩
    · simp [Multiset.count_eq_zero.2 (h i hi k)]
    · exact Multiset.count_eq_zero.2 (h 0 (by omega) k)
  set S := (Finset.range (L + 1)).biUnion fun i => (M i).toFinset
  have hfin : ((fun k => T k x) ⁻¹' (S : Set X)).Finite := S.finite_toSet.preimage hinj.injOn
  obtain ⟨R1, hR1⟩ := hfin.bddAbove
  obtain ⟨R2, hR2⟩ := hfin.bddBelow
  set R := max R1 (-R2)
  have hz : ∀ i ≤ L, ∀ k, (k < -R ∨ R < k) → (M i).count (T k x) = 0 := fun i hi k hk => by
    by_contra hne
    have hm : k ∈ (fun k => T k x) ⁻¹' (S : Set X) := by
      simp only [Set.mem_preimage, Finset.mem_coe, S, Finset.mem_biUnion, Finset.mem_range,
        Multiset.mem_toFinset]
      exact ⟨i, by omega, Multiset.count_ne_zero.1 hne⟩
    have := hR1 hm; have := hR2 hm; omega
  obtain ⟨a, b, ha, hb, hab⟩ := NonnegShiftDecomposition.exists_nonneg_shift_decomposition N L R (fun i k => ((M i).count (T k x) : ℤ)) hL
    (fun i _ k => Nat.cast_nonneg _)
    (fun i hi k hk => by simp only [hz i hi k (Or.inl hk), Nat.cast_zero])
    (fun i hi k hk => by simp only [hz i hi k (Or.inr hk), Nat.cast_zero])
    (fun i hi W => by
      rw [← Nat.cast_sum]
      have := sum_count_le (M i) (W.map ⟨_, hinj⟩)
      rw [Finset.sum_map] at this
      exact_mod_cast this.trans (hcard i hi))
    (fun i hi k => by
      have := congrArg (Multiset.count (T k x)) (hrel i hi)
      simp only [Multiset.count_add, count_map T hT h0, hT] at this
      rw [show -1 + k = k - 1 by ring, show -(i : ℤ) + k = k - i by ring] at this
      exact_mod_cast this)
  exact ⟨a, b, ha, hb, hab, -R, fun k hk => hz 0 (by omega) k (Or.inl hk)⟩

end MultisetLocalDecomposition
end WeightedShifting
end
end
section
noncomputable section
open scoped Classical
namespace WeightedShifting
namespace TwistMultisetCombinatorics
open MultisetLocalDecomposition

lemma uniq (f0 f1 a b a' b' : ℤ → ℤ) (B : ℤ) (hlo : ∀ k < B, f0 k = 0) (ha : ∀ k, 0 ≤ a k)
    (hb : ∀ k, 0 ≤ b k) (ha' : ∀ k, 0 ≤ a' k) (hb' : ∀ k, 0 ≤ b' k) (e0 : ∀ k, f0 k = a k + b k)
    (e0' : ∀ k, f0 k = a' k + b' k) (e1 : ∀ k, f1 k = a k + b (k - 1)) (e1' : ∀ k, f1 k = a' k + b' (k - 1)) :
    b = b' := by
  funext k
  refine ShiftSumPigeonhole.int_ind (fun k => b k = b' k) B (fun k hk => ?_) (fun k ih => ?_) k
  · have := e0 k; have := e0' k; have := hlo k hk; have := ha k; have := hb k; have := ha' k; have := hb' k
    show b k = b' k
    omega
  · have := e0 k; have := e0' k; have := e1 k; have := e1' k
    show b k = b' k
    have ih' : b (k - 1) = b' (k - 1) := ih
    omega

theorem comb : CharacterDivision.Comb := by
  intro X T N L M hT h0 hL hfree hcard hrel
  choose a b ha hb hab hB using local_dec T hT h0 N L M hL hfree hcard hrel
  have glue : ∀ x m, b (T m x) 0 = b x m := by
    intro x m
    obtain ⟨B', hB'⟩ := hB (T m x)
    have key : b (T m x) = fun k => b x (k + m) :=
      uniq (fun k => ((M 0).count (T k (T m x)) : ℤ)) (fun k => ((M 1).count (T k (T m x)) : ℤ))
        (a (T m x)) (b (T m x)) (fun k => a x (k + m)) (fun k => b x (k + m)) B'
        (fun k hk => by simp only [hB' k hk, Nat.cast_zero]) (ha _) (hb _) (fun k => ha x _) (fun k => hb x _)
        (fun k => by have := hab (T m x) 0 (by omega) k; simpa using this)
        (fun k => by have := hab x 0 (by omega) (k + m); simpa [hT] using this)
        (fun k => by have := hab (T m x) 1 (by omega) k; simpa using this)
        (fun k => by
          have := hab x 1 (by omega) (k + m)
          simp only [hT, Nat.cast_one] at this ⊢
          rw [this, show k + m - 1 = k - 1 + m by ring])
    simpa using congrFun key 0
  have hcnt : ∀ i ≤ L, ∀ x, ((M i).count x : ℤ) = a x 0 + b (T (-(i : ℤ)) x) 0 := by
    intro i hi x
    have := hab x i hi 0
    rw [h0, zero_sub] at this
    rw [this, glue]
  have hA : ∀ y, (a y 0).toNat ≠ 0 → y ∈ (M 0).toFinset := fun y hy => by
    have := hcnt 0 (by omega) y; have := hb (T (-((0 : ℕ) : ℤ)) y) 0
    rw [Multiset.mem_toFinset, ← Multiset.count_ne_zero]; omega
  have hBs : ∀ y, (b y 0).toNat ≠ 0 → y ∈ (M 0).toFinset := fun y hy => by
    have e := hcnt 0 (by omega) y; have := ha y 0
    simp only [Nat.cast_zero, neg_zero, h0] at e
    rw [Multiset.mem_toFinset, ← Multiset.count_ne_zero]; omega
  refine ⟨Finsupp.toMultiset (Finsupp.onFinset _ _ hA), Finsupp.toMultiset (Finsupp.onFinset _ _ hBs),
    fun i hi => Multiset.ext.2 fun z => ?_⟩
  rw [Multiset.count_add, count_map T hT h0, Finsupp.count_toMultiset, Finsupp.count_toMultiset,
    Finsupp.onFinset_apply, Finsupp.onFinset_apply]
  have := hcnt i hi z; have := ha z 0; have := hb (T (-(i : ℤ)) z) 0
  omega

end TwistMultisetCombinatorics
end WeightedShifting
end
end
section
namespace WeightedShifting

theorem div_holds : Div :=
  CharacterDivisionAssembly.asm TwistMultisetCombinatorics.comb SemisimpleCharacterSplit.split TwistActionFreeness.twIrr TwistActionFreeness.twFree

end WeightedShifting

end
section
namespace WeightedShifting
theorem galoisOfCuspForm_of_genericElementNonzero (hI : ∀ n, 0 < n → InteriorTorsionGalois n) (hF : FlagStd) (hP : ParKillG) (hB : IntegralDuality.BdK) (hN : HochschildSerreIdealPower) (hA : SphericalOperatorsAct)
    (hE : EigPi) (hS : PureSat) (nu : TwistCharacterExistence.NuEx) (ps : PtSum) (core : CyclotomicTwistStatements.Core)
    (ell : GaloisOfStatements.ExistsEll) (sp : GaloisOfStatements.SatPar) (se : GaloisOfStatements.SatEv) (gz : GaloisOfStatements.GenericElementNonzero) : GaloisOfCuspForm :=
  galOf_holds ell sp se gz (torsionGaloisInduction_holds hI hF hP hB hN (famProd_holds ps) (twK_holds nu) hA) (twK_holds nu) hE hS hA
    UnitaryTraceFormula.galoisLimitsAndTwists_holds (divGal_holds core) div_holds multisetEqOfPowerSumsEq_holds
end WeightedShifting
end
section
namespace WeightedShifting
theorem galoisOfCuspForm_of_interiorTorsionGalois (hI : ∀ n, 0 < n → InteriorTorsionGalois n) (hP : ParKillG) (hB : IntegralDuality.BdK) (hN : HochschildSerreIdealPower) (hE : EigPi) (hS : PureSat) : GaloisOfCuspForm :=
  galoisOfCuspForm_of_genericElementNonzero hI flagStd_holds hP hB hN actG_holds hE hS (NormCharacterExistence.nuEx_holds NormCongruenceProof.normCg_holds) PointSum₂.ptSum_holds
    CyclotomicTwistCore.core_holds SplitPrimeSatakeParameter.existsEll_holds SplitPrimeSatakeParameter.satPar_holds satEv_holds (GenericElementNonzero₂.genericElementNonzero_holds satEv_holds)
end WeightedShifting
end
