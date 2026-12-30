import Gln.Reciprocity.RegularWeight.LinearAlgebra.LUDecomposition.IwahoriLocalRing
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.DoubleCosets.PositiveTorus
import Gln.Reciprocity.RegularWeight.Families.Classicality.StrictMapsAndIsogenies
section

noncomputable section
open Matrix ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LowerUpperIntegrality

namespace ChangeOfWeight
namespace LoLq

def incl {F : Type} [Field F] (O : ValuationSubring F) : O →+* F where
  toFun x := (x : F)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem incl_inj {F : Type} [Field F] (O : ValuationSubring F) {m : ℕ}
    {A B : Matrix (Fin m) (Fin m) O} (h : (incl O).mapMatrix A = (incl O).mapMatrix B) : A = B := by
  ext i j
  exact congrFun (congrFun h i) j

theorem fac_p_aux : ChangeOfWeight.LocalMatrixDictionary.T.IwahoriFactorisation₂ := by
  intro F _ O ϖ m g hϖ hϖi hg
  have hϖ0 : ϖ ≠ 0 := by
    rintro rfl; apply hϖi; rw [_root_.inv_zero]; exact O.zero_mem
  let ϖ' : O := ⟨ϖ, hϖ⟩
  have hnu : ¬ IsUnit ϖ' := by
    rintro ⟨u, hu⟩
    apply hϖi
    have h3 := Subtype.ext_iff.mp u.mul_inv
    rw [MulMemClass.coe_mul, OneMemClass.coe_one, hu] at h3
    rw [inv_eq_of_mul_eq_one_right h3]; exact (((u⁻¹ : Oˣ) : O)).2
  have hJ : ∀ y, IsUnit (ϖ' * y + 1) := by
    intro y
    by_contra h
    have h1 : ϖ' * y + 1 ∈ IsLocalRing.maximalIdeal O := (IsLocalRing.mem_maximalIdeal _).2 h
    have h2 : ϖ' * y ∈ IsLocalRing.maximalIdeal O :=
      Ideal.mul_mem_right _ _ ((IsLocalRing.mem_maximalIdeal _).2 hnu)
    have h3 := Ideal.sub_mem _ h1 h2
    rw [add_sub_cancel_left] at h3
    exact (IsLocalRing.mem_maximalIdeal _).1 h3 isUnit_one
  let g' : Matrix (Fin m) (Fin m) O := fun i j => ⟨g.val i j, (hg i j).1⟩
  let h' : Matrix (Fin m) (Fin m) O := fun i j => ⟨(g⁻¹).val i j, (hg i j).2.1⟩
  have eg : (incl O).mapMatrix g' = g.val := by ext i j; rfl
  have eh : (incl O).mapMatrix h' = (g⁻¹).val := by ext i j; rfl
  have hgh : g' * h' = 1 := incl_inj O (by rw [map_mul, map_one, eg, eh, Units.mul_inv])
  have hdet : IsUnit g'.det := Matrix.isUnit_det_of_right_inverse hgh
  have hbel : BelowIn g' ϖ' := by
    intro i j hij
    rw [Ideal.mem_span_singleton']
    refine ⟨⟨g.val i j * ϖ⁻¹, (hg i j).2.2 hij⟩, Subtype.ext ?_⟩
    show g.val i j * ϖ⁻¹ * ϖ = g.val i j
    rw [inv_mul_cancel_right₀ hϖ0]
  obtain ⟨N, B, hN, hB, -, -, he⟩ := ChangeOfWeight.GoodLowerTriangular.iwahori_UL_jacobson hJ hdet hbel
  have hNd : IsUnit N.det := by
    rw [Matrix.det_of_isUpperTriangular hN.1]
    simp [hN.2]
  let n : GL (Fin m) F := ⟨(incl O).mapMatrix N, (incl O).mapMatrix N⁻¹,
    by rw [← map_mul, Matrix.mul_nonsing_inv _ hNd, map_one],
    by rw [← map_mul, Matrix.nonsing_inv_mul _ hNd, map_one]⟩
  have hni : (n⁻¹ * g).val = (incl O).mapMatrix B := by
    show (incl O).mapMatrix N⁻¹ * g.val = _
    rw [← eg, he, ← map_mul, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hNd, Matrix.one_mul]
  refine ⟨n, fun i j => ⟨(N i j).2, ((N⁻¹) i j).2⟩, fun i j hij => ?_, fun i => ?_, fun i j hij => ?_⟩
  · show ((N i j : O) : F) = 0
    rw [hN.1 hij]; rfl
  · show ((N i i : O) : F) = 1
    rw [hN.2 i]; rfl
  · rw [hni]
    show ((B i j : O) : F) = 0
    rw [hB hij]; rfl

end LoLq
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace LocalMatrixDictionary

theorem facPHolds : T.IwahoriFactorisation₂ := ChangeOfWeight.LoLq.fac_p_aux

theorem resFinHolds : T.ResFin := by
  intro p _ O E _ _ _ _ LC v
  exact ChangeOfWeight.LoLq.res_fin_of (LC.Ov v) (LC.ϖ v) (LC.mem v) (LC.fac v) (LC.bs v) (LC.int v)

end LocalMatrixDictionary
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace LocalMatrixDictionary
open Matrix

section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  (L : Classicality.LocalDataAtPrime p O E) (m : ℕ)

theorem ϖ_mem (v : L.V) : ((L.ϖ v : (L.K v)ˣ) : L.K v) ∈ L.Ov v := (L.mem v).1
theorem ϖ_ne (v : L.V) : ((L.ϖ v : (L.K v)ˣ) : L.K v) ≠ 0 := Units.ne_zero _
theorem uniformizer_inv_notMem_valuationRing (v : L.V) : ((L.ϖ v : (L.K v)ˣ) : L.K v)⁻¹ ∉ L.Ov v := by
  have := (L.mem v).2; rwa [Units.val_inv_eq_inv_val] at this

def IwahoriSubgroupLocal : Subgroup (L.G m) where
  carrier := {g | ∀ v, IsIwahoriElement (L.Ov v) ((L.ϖ v : (L.K v)ˣ) : L.K v) (g v)}
  mul_mem' := fun ha hb v => isIwahoriElement_mul (ha v) (hb v)
  one_mem' := fun v => isIwahoriElement_one
  inv_mem' := fun ha v => isIwahoriElement_inv (ϖ_mem L v) (ϖ_ne L v) (ha v)

theorem iwahori_eq_iwahoriSubgroupLocal : L.SemilocalIwahoriSubgroup m = IwahoriSubgroupLocal L m := by
  unfold Classicality.LocalDataAtPrime.SemilocalIwahoriSubgroup
  have : {g : L.G m | ∀ v i j, (g v).val i j ∈ L.Ov v ∧ (g v)⁻¹.val i j ∈ L.Ov v ∧
      (j < i → (g v).val i j * ((L.ϖ v)⁻¹ : (L.K v)ˣ) ∈ L.Ov v)} = (IwahoriSubgroupLocal L m : Set (L.G m)) := by
    ext g; simp only [Set.mem_setOf_eq, IwahoriSubgroupLocal, Subgroup.coe_set_mk, Units.val_inv_eq_inv_val]; rfl
  rw [this, Subgroup.closure_eq]

theorem mem_iwahori_iff_isIwahoriElement {g : L.G m} : g ∈ L.SemilocalIwahoriSubgroup m ↔ ∀ v, IsIwahoriElement (L.Ov v) ((L.ϖ v : (L.K v)ˣ) : L.K v) (g v) := by
  rw [iwahori_eq_iwahoriSubgroupLocal]; rfl

def IntegralUnipotentSubgroup : Subgroup (L.G m) where
  carrier := {g | ∀ v, IsUpperUnipotentIwahori (L.Ov v) ((L.ϖ v : (L.K v)ˣ) : L.K v) (g v)}
  mul_mem' := fun ha hb v => uni_mul (ha v) (hb v)
  one_mem' := fun v => uni_one
  inv_mem' := fun ha v => uni_inv (ϖ_mem L v) (ϖ_ne L v) (ha v)

def LowerTriangularSet : Set (L.G m) := {g | ∀ v, IsLowerTriangularIwahori (L.Ov v) ((L.ϖ v : (L.K v)ˣ) : L.K v) (g v)}
def DominantDiagonalSet : Set (L.G m) := {g | ∀ v, IsDominantDiagonal (L.Ov v) (g v)}

theorem iwAx : IwAx (L.SemilocalIwahoriSubgroup m) (IntegralUnipotentSubgroup L m) (LowerTriangularSet L m) (DominantDiagonalSet L m) where
  nle := fun g hg => (mem_iwahori_iff_isIwahoriElement L m).2 fun v => (hg v).1
  fac := by
    intro k hk
    have hk' := (mem_iwahori_iff_isIwahoriElement L m).1 hk
    choose n hn using fun v => facPHolds (L.K v) (L.Ov v) _ m (k v) (ϖ_mem L v) (uniformizer_inv_notMem_valuationRing L v) (hk' v)
    have hU : n ∈ IntegralUnipotentSubgroup L m := fun v =>
      ⟨fun i j => ⟨((hn v).1 i j).1, ((hn v).1 i j).2, fun hij => by rw [(hn v).2.1 i j hij, zero_mul]; exact zero_mem _⟩,
        (hn v).2.1, (hn v).2.2.1⟩
    refine ⟨n, hU, n⁻¹ * k, fun v => ⟨isIwahoriElement_mul (isIwahoriElement_inv (ϖ_mem L v) (ϖ_ne L v) (hU v).1) (hk' v), ?_⟩, by group⟩
    exact (hn v).2.2.2
  conjN := fun t ht n hn v => conj_uni (ϖ_mem L v) (ϖ_ne L v) (ht v) (hn v)
  conjL := fun t ht l hl => (mem_iwahori_iff_isIwahoriElement L m).2 fun v => conj_low (ϖ_mem L v) (ϖ_ne L v) (ht v) (hl v)
  back := fun t ht n hn h v => back_uni (ht v) (hn v) ((mem_iwahori_iff_isIwahoriElement L m).1 h v)
  mulT := fun s hs t ht v => dom_mul (hs v) (ht v)

end
end LocalMatrixDictionary
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace LocalMatrixDictionary
open Matrix

theorem diag2_val {F : Type} [Field F] {m : ℕ} {t s x : GL (Fin m) F} {d e : Fin m → F} (hd : ∀ i, d i ≠ 0)
    (et : t.val = diagonal d) (es : s.val = diagonal e) (i j : Fin m) :
    (t⁻¹ * x * s).val i j = (d i)⁻¹ * x.val i j * e j := by
  rw [Units.val_mul, Units.val_mul, diag_inv_val hd et, es, diag_conj_apply]

theorem zpow_eq_zero {F : Type} [Field F] {O : ValuationSubring F} {ϖ : Fˣ} (h1 : (ϖ : F) ∈ O)
    (h2 : ((ϖ : F))⁻¹ ∉ O) {c : ℤ} (hc : ((ϖ ^ c : Fˣ) : F) ∈ O) (hc' : ((ϖ ^ (-c) : Fˣ) : F) ∈ O) : c = 0 := by
  have key : ∀ c : ℤ, 0 < c → ((ϖ ^ (-c) : Fˣ) : F) ∉ O := fun c hc h => h2 (by
    have e : ((ϖ : F))⁻¹ = ((ϖ ^ (-c) : Fˣ) : F) * (ϖ : F) ^ (c - 1).toNat := by
      rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, Int.toNat_of_nonneg (by omega), ← _root_.zpow_add,
        show -c + (c - 1) = -1 by ring, _root_.zpow_neg_one, Units.val_inv_eq_inv_val]
    rw [e]; exact mul_mem h (pow_mem h1 _))
  rcases lt_trichotomy c 0 with h | h | h
  · exact absurd (by rwa [neg_neg] : ((ϖ ^ (-(-c)) : Fˣ) : F) ∈ O) (key (-c) (by omega))
  · exact h
  · exact absurd hc' (key c h)

section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  (L : Classicality.LocalDataAtPrime p O E) {m : ℕ}

theorem tor_val (a : L.V → Fin m → ℤ) (v : L.V) :
    (L.tor a v).val = diagonal fun i => ((L.ϖ v ^ a v i : (L.K v)ˣ) : L.K v) := rfl

theorem tor_mem (a : L.V → Fin m → ℤ) (ha : ∀ v, Antitone (a v)) : L.tor a ∈ DominantDiagonalSet L m := by
  intro v
  refine ⟨_, fun i => Units.ne_zero _, tor_val L a v, fun i j hij => ?_⟩
  rw [← Units.val_inv_eq_inv_val, ← Units.val_mul, ← _root_.zpow_neg, ← _root_.zpow_add]
  obtain ⟨k, hk⟩ : ∃ k : ℕ, a v i + -a v j = k := ⟨(a v i - a v j).toNat, by have := ha v hij; omega⟩
  rw [hk, zpow_natCast, Units.val_pow_eq_pow_val]; exact pow_mem (ϖ_mem L v) _

theorem tor_mul (a b : L.V → Fin m → ℤ) : L.tor a * L.tor b = L.tor (a + b) := by
  funext v; apply Units.ext
  rw [Pi.mul_apply, Units.val_mul, tor_val, tor_val, tor_val, diagonal_mul_diagonal]
  congr 1; funext i; rw [← Units.val_mul, ← _root_.zpow_add]; rfl

theorem tor_zero : L.tor (0 : L.V → Fin m → ℤ) = 1 := by
  funext v; apply Units.ext
  rw [tor_val]; simp

theorem tor_uniq {a b : L.V → Fin m → ℤ} (hb : ∀ v, Antitone (b v)) {k k' : L.G m} (hk : k ∈ L.SemilocalIwahoriSubgroup m)
    (hk' : k' ∈ L.SemilocalIwahoriSubgroup m) (h : L.tor a = k * L.tor b * k') : a = b := by
  obtain ⟨n, hn, k'', hk'', e⟩ := (iwAx L m).doubleCoset_exists_rep_left_factor (tor_mem L b hb) hk hk'
  rw [e] at h
  have h1 : (L.tor b)⁻¹ * n⁻¹ * L.tor a ∈ L.SemilocalIwahoriSubgroup m := by rw [h]; convert hk'' using 1; group
  have h2 : (L.tor a)⁻¹ * n * L.tor b ∈ L.SemilocalIwahoriSubgroup m := by rw [h]; convert inv_mem hk'' using 1; group
  have hn' := inv_mem hn
  funext v i
  have e1 := ((mem_iwahori_iff_isIwahoriElement L m).1 h1 v i i).1
  have e2 := ((mem_iwahori_iff_isIwahoriElement L m).1 h2 v i i).1
  have hd1 : ((n v)⁻¹).val i i = 1 := (hn' v).2.2 i
  change ((L.tor b v)⁻¹ * (n v)⁻¹ * L.tor a v).val i i ∈ L.Ov v at e1
  change ((L.tor a v)⁻¹ * n v * L.tor b v).val i i ∈ L.Ov v at e2
  rw [diag2_val (fun i => Units.ne_zero _) (tor_val L b v) (tor_val L a v), hd1, mul_one,
    ← Units.val_inv_eq_inv_val, ← Units.val_mul, ← _root_.zpow_neg, ← _root_.zpow_add] at e1
  rw [diag2_val (fun i => Units.ne_zero _) (tor_val L a v) (tor_val L b v), (hn v).2.2 i, mul_one,
    ← Units.val_inv_eq_inv_val, ← Units.val_mul, ← _root_.zpow_neg, ← _root_.zpow_add] at e2
  have := zpow_eq_zero (ϖ_mem L v) (uniformizer_inv_notMem_valuationRing L v) e1 (by rwa [neg_add, neg_neg, add_comm])
  omega

end
end LocalMatrixDictionary
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace LocalMatrixDictionary
open Matrix

section
variable {F : Type} [Field F] {O : ValuationSubring F} {ϖ : Fˣ} {m : ℕ}

theorem cong_conj (h1 : (ϖ : F) ∈ O) {n n' : GL (Fin m) F} (hn : IsUpperUnipotentIwahori O (ϖ : F) n) (hn' : IsUpperUnipotentIwahori O (ϖ : F) n') (c : ℕ)
    (hc : ∀ i j, ∃ z ∈ O, n'.val i j - n.val i j = z * (ϖ : F) ^ c) (a : Fin m → ℤ) (hac : ∀ i j, a i - a j ≤ c)
    {t : GL (Fin m) F} (ht : t.val = diagonal fun i => ((ϖ ^ a i : Fˣ) : F)) (i j : Fin m) :
    (t⁻¹ * (n⁻¹ * n') * t).val i j ∈ O := by
  have hu := uni_mul (uni_inv h1 (Units.ne_zero ϖ) hn) hn'
  have hd : ∀ i, ((ϖ ^ a i : Fˣ) : F) ≠ 0 := fun i => Units.ne_zero _
  rw [diag2_val hd ht ht]
  rcases lt_trichotomy i j with hij | rfl | hij
  · choose z hz hze using hc
    have e0 : ((n⁻¹).val * n.val) i j = 0 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_apply_ne (ne_of_lt hij)]
    have e : (n⁻¹ * n').val i j = (ϖ : F) ^ c * ∑ k, (n⁻¹).val i k * z k j := by
      have e1 : (n⁻¹ * n').val i j = ((n⁻¹).val * n'.val) i j - ((n⁻¹).val * n.val) i j := by
        rw [e0, sub_zero, Units.val_mul]
      rw [e1, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← mul_sub, hze]; ring
    have hw : ∑ k, (n⁻¹).val i k * z k j ∈ O :=
      sum_mem fun k _ => mul_mem ((uni_inv h1 (Units.ne_zero ϖ) hn).1 i k).1 (hz k j)
    rw [e]
    obtain ⟨l, hl⟩ : ∃ l : ℕ, (c : ℤ) + (-a i + a j) = l := ⟨(c - a i + a j).toNat, by have := hac i j; omega⟩
    have : ((ϖ ^ a i : Fˣ) : F)⁻¹ * ((ϖ : F) ^ c * ∑ k, (n⁻¹).val i k * z k j) * ((ϖ ^ a j : Fˣ) : F) =
        (∑ k, (n⁻¹).val i k * z k j) * ((ϖ ^ ((c : ℤ) + (-a i + a j)) : Fˣ) : F) := by
      rw [_root_.zpow_add, _root_.zpow_add, _root_.zpow_neg, zpow_natCast]
      simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]; ring
    rw [this, hl, zpow_natCast, Units.val_pow_eq_pow_val]
    exact mul_mem hw (pow_mem h1 _)
  · rw [hu.2.2, mul_one, inv_mul_cancel₀ (hd i)]; exact one_mem _
  · rw [hu.2.1 i j hij]; simp

end

section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  (L : Classicality.LocalDataAtPrime p O E) (m : ℕ)

theorem exp_bound (a : L.V → Fin m → ℤ) : ∃ c : ℕ, ∀ v i j, a v i - a v j ≤ c := by
  refine ⟨∑ v, ∑ i, ∑ j, (a v i - a v j).toNat, fun v i j => ?_⟩
  have h1 : (a v i - a v j).toNat ≤ ∑ v, ∑ i, ∑ j, (a v i - a v j).toNat :=
    (Finset.single_le_sum (f := fun j => (a v i - a v j).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
      ((Finset.single_le_sum (f := fun i => ∑ j, (a v i - a v j).toNat) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)).trans
        (Finset.single_le_sum (f := fun v => ∑ i, ∑ j, (a v i - a v j).toNat) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ v)))
  have h2 := Int.self_le_toNat (a v i - a v j)
  have h3 : ((a v i - a v j).toNat : ℤ) ≤ ((∑ v, ∑ i, ∑ j, (a v i - a v j).toNat : ℕ) : ℤ) := by exact_mod_cast h1
  omega

theorem coset_fin (a : L.V → Fin m → ℤ) (ha : ∀ v, Antitone (a v)) :
    {q : L.G m ⧸ L.SemilocalIwahoriSubgroup m | ∃ k ∈ L.SemilocalIwahoriSubgroup m, q = ((k * L.tor a : L.G m) : L.G m ⧸ L.SemilocalIwahoriSubgroup m)}.Finite := by
  classical
  obtain ⟨c, hc⟩ := exp_bound L m a
  let ϖ' : ∀ v, L.Ov v := fun v => ⟨_, ϖ_mem L v⟩
  let I : ∀ v, Ideal (L.Ov v) := fun v => Ideal.span {ϖ' v} ^ c
  have hfin : ∀ v, Finite (L.Ov v ⧸ I v) := fun v => by
    have := resFinHolds p O E L v
    exact Ideal.finite_quotient_pow ⟨{ϖ' v}, by simp⟩ c
  let f : L.G m → ∀ v, Fin m → Fin m → L.Ov v ⧸ I v := fun g v i j =>
    if h : (g v).val i j ∈ L.Ov v then Ideal.Quotient.mk (I v) ⟨_, h⟩ else 0
  have hcong : ∀ x ∈ IntegralUnipotentSubgroup L m, ∀ y ∈ IntegralUnipotentSubgroup L m, f x = f y → ∀ v i j,
      ∃ z ∈ L.Ov v, (y v).val i j - (x v).val i j = z * ((L.ϖ v : (L.K v)ˣ) : L.K v) ^ c := by
    intro x hx y hy h v i j
    have e := congrFun (congrFun (congrFun h v) i) j
    simp only [f, dif_pos ((hx v).1 i j).1, dif_pos ((hy v).1 i j).1] at e
    rw [Ideal.Quotient.eq] at e
    rw [show I v = Ideal.span {ϖ' v ^ c} from Ideal.span_singleton_pow _ _] at e
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 e
    refine ⟨-(z : L.K v), neg_mem z.2, ?_⟩
    have := congrArg Subtype.val hz
    simp only [ϖ', SubmonoidClass.coe_pow, MulMemClass.coe_mul, AddSubgroupClass.coe_sub] at this
    rw [neg_mul, this]; ring
  have key : ∀ n ∈ IntegralUnipotentSubgroup L m, ∀ n' ∈ IntegralUnipotentSubgroup L m, f n = f n' →
      ((n * L.tor a : L.G m) : L.G m ⧸ L.SemilocalIwahoriSubgroup m) = ((n' * L.tor a : L.G m) : L.G m ⧸ L.SemilocalIwahoriSubgroup m) := by
    intro n hn n' hn' h
    rw [QuotientGroup.eq, show (n * L.tor a)⁻¹ * (n' * L.tor a) = (L.tor a)⁻¹ * (n⁻¹ * n') * L.tor a by group,
      mem_iwahori_iff_isIwahoriElement]
    intro v i j
    have hu := uni_mul (uni_inv (ϖ_mem L v) (ϖ_ne L v) (hn v)) (hn' v)
    refine ⟨cong_conj (ϖ_mem L v) (hn v) (hn' v) c (hcong n hn n' hn' h v) (a v) (hc v) (tor_val L a v) i j, ?_,
      fun hij => ?_⟩
    · change (((L.tor a v)⁻¹ * ((n v)⁻¹ * n' v) * L.tor a v)⁻¹).val i j ∈ _
      rw [show ((L.tor a v)⁻¹ * ((n v)⁻¹ * n' v) * L.tor a v)⁻¹ = (L.tor a v)⁻¹ * ((n' v)⁻¹ * n v) * L.tor a v by group]
      exact cong_conj (ϖ_mem L v) (hn' v) (hn v) c (hcong n' hn' n hn h.symm v) (a v) (hc v) (tor_val L a v) i j
    · change ((L.tor a v)⁻¹ * ((n v)⁻¹ * n' v) * L.tor a v).val i j * _ ∈ _
      rw [diag2_val (fun i => Units.ne_zero _) (tor_val L a v) (tor_val L a v), hu.2.1 i j hij]; simp
  have hS : {q : L.G m ⧸ L.SemilocalIwahoriSubgroup m | ∃ k ∈ L.SemilocalIwahoriSubgroup m, q = ((k * L.tor a : L.G m) : L.G m ⧸ L.SemilocalIwahoriSubgroup m)} ⊆
      (fun n => ((n * L.tor a : L.G m) : L.G m ⧸ L.SemilocalIwahoriSubgroup m)) '' (IntegralUnipotentSubgroup L m : Set (L.G m)) := by
    rintro q ⟨k, hk, rfl⟩
    obtain ⟨n, hn, k'', hk'', e⟩ := (iwAx L m).doubleCoset_exists_rep_left_factor (tor_mem L a ha) hk (one_mem _)
    refine ⟨n, hn, ?_⟩
    rw [mul_one] at e
    simp only [e]
    exact (QuotientGroup.mk_mul_of_mem _ hk'').symm
  refine Set.Finite.subset (((Set.range f).toFinite).image fun z =>
    if h : ∃ n ∈ IntegralUnipotentSubgroup L m, f n = z then ((h.choose * L.tor a : L.G m) : L.G m ⧸ L.SemilocalIwahoriSubgroup m) else ((1 : L.G m) : L.G m ⧸ L.SemilocalIwahoriSubgroup m)) (hS.trans ?_)
  rintro q ⟨n, hn, rfl⟩
  refine ⟨f n, ⟨n, rfl⟩, ?_⟩
  have h : ∃ n' ∈ IntegralUnipotentSubgroup L m, f n' = f n := ⟨n, hn, rfl⟩
  simp only [dif_pos h]
  exact key _ h.choose_spec.1 _ hn h.choose_spec.2

end

end LocalMatrixDictionary
end ChangeOfWeight
end
end
