import Gln.Reciprocity.RegularWeight.Families.Classicality.ChangeOfCoefficients
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.LocalBase
import Gln.Reciprocity.RegularWeight.PadicGroups.Iwahori.LocalDatum

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField IsLocalRing
open AdelicSymplecticBasics (Fv)
open UnitaryLift (cP)

noncomputable section
namespace NearbyCycles
namespace LocalDataCountTorus
variable {l : ℕ} [Fact l.Prime]

theorem cnt_eq {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[l] E] (LA : Classicality.LocalDataAtPrime l O E) (v : LA.V) :
    (Finset.univ.filter fun e => LA.pl e = v).card = LA.d v := by
  have h := LA.nrm v (fun u => algebraMap ℚ_[l] (LA.K u) 2)
  rw [Algebra.norm_algebraMap_of_basis (LA.bs v)] at h
  simp only [AlgHom.commutes, Finset.prod_const, Fintype.card_fin] at h
  rw [← map_pow] at h
  have h2 := (algebraMap ℚ_[l] E).injective h
  have h3 : ((2 ^ LA.d v : ℕ) : ℚ_[l]) = ((2 ^ (Finset.univ.filter fun e => LA.pl e = v).card : ℕ) : ℚ_[l]) := by
    push_cast; exact h2
  exact (Nat.pow_right_injective le_rfl (Nat.cast_injective h3)).symm

theorem deg_pos {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[l] E] (LA : Classicality.LocalDataAtPrime l O E) (v : LA.V) :
    0 < LA.d v := by
  rcases Nat.eq_zero_or_pos (LA.d v) with h | h
  · exfalso
    have hs : Subsingleton (LA.K v) := by
      have := (LA.bs v).repr.toEquiv.subsingleton_congr
      rw [this]
      have : IsEmpty (Fin (LA.d v)) := by rw [h]; exact Fin.isEmpty'
      infer_instance
    exact zero_ne_one (Subsingleton.elim (0 : LA.K v) 1)
  · exact h

theorem tor_ex {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[l] E] {O' : Subring E} {LB : ChangeOfWeight.LocalDataAtP O'}
    {LC : Classicality.LocalDataAtPrime l O E} (D : PhiModuleTheory.D.LocalDataDictionary O' LB LC) (a : LC.V → Fin LB.m → ℤ) (ha : ∀ v, Antitone (a v) ∧ 0 ≤ a v) :
    ∃ δ : LB.IwahoriTorusMonoid, (D.φ δ : LC.G LB.m) = LC.tor a := by
  let pv : ∀ v, LC.Ov v := fun v => ⟨(LC.ϖ v : LC.K v), (LC.mem v).1⟩
  let n : LC.V → Fin LB.m → ℕ := fun v i => (a v i).toNat
  let d : Fin LB.m → LB.Op := fun i => D.op.symm (fun v => pv v ^ n v i)
  have hϖ : D.op LB.ϖp = pv := funext fun v => Subtype.ext (D.op_ϖ v)
  let k : ℕ := ∑ v, ∑ i, n v i
  have hk : ∀ v i, n v i ≤ k := fun v i =>
    (Finset.single_le_sum (f := fun i => n v i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun v => ∑ i, n v i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))
  have h1 : ∀ i j : Fin LB.m, i ≤ j → d j ∣ d i := by
    intro i j hij
    have hn : ∀ v, n v j ≤ n v i := fun v => Int.toNat_le_toNat ((ha v).1 hij)
    refine ⟨D.op.symm (fun v => pv v ^ (n v i - n v j)), D.op.injective ?_⟩
    simp only [d, map_mul, RingEquiv.apply_symm_apply]
    funext v
    simp only [Pi.mul_apply, ← pow_add]
    congr 1
    have := hn v
    omega
  have h2 : ∀ i, d i ∣ LB.ϖp ^ k := by
    intro i
    refine ⟨D.op.symm (fun v => pv v ^ (k - n v i)), D.op.injective ?_⟩
    simp only [d, map_mul, map_pow, RingEquiv.apply_symm_apply, hϖ]
    funext v
    simp only [Pi.mul_apply, Pi.pow_apply, ← pow_add]
    congr 1
    have := hk v i
    omega
  have hmem : Matrix.diagonal d ∈ LB.IwahoriTorusMonoid := Submonoid.subset_closure (Or.inr ⟨d, k, h1, h2, rfl⟩)
  refine ⟨⟨Matrix.diagonal d, hmem⟩, ?_⟩
  funext v
  apply Units.ext
  ext i j
  rw [D.φ_eq]
  simp only [Classicality.LocalDataAtPrime.tor, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simp only [if_true, d, RingEquiv.apply_symm_apply]
    have e1 : a v i = ((n v i : ℕ) : ℤ) := (Int.toNat_of_nonneg ((ha v).2 i)).symm
    rw [e1, zpow_natCast, Units.val_pow_eq_pow_val]
    rfl
  · simp only [hij, if_false, map_zero]
    rfl

theorem cls_ex (hP : ChangeOfWeight.T.LocPEx) {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[l] E] {O' : Subring E}
    {LB : ChangeOfWeight.LocalDataAtP O'} {LC : Classicality.LocalDataAtPrime l O E} (D : PhiModuleTheory.D.LocalDataDictionary O' LB LC) (t : LB.IwahoriDoubleCoset₃) :
    ∃ (δ : LB.IwahoriTorusMonoid) (a : LC.V → Fin LB.m → ℤ), LB.cls δ = t ∧ (∀ v, Antitone (a v) ∧ 0 ≤ a v) ∧
      (D.φ δ : LC.G LB.m) = LC.tor a := by
  obtain ⟨P, e, -, -, hφ, htor, -, hdc, -⟩ := hP l O E O' LB LC D (LC.G LB.m) (MonoidHom.id _)
  obtain ⟨a, ha, hta⟩ := htor t
  refine ⟨e (P.t t), a, ?_, ha, by rw [hφ, hta]⟩
  exact (hdc (P.t t) t).1 ⟨1, P.K.one_mem, 1, P.K.one_mem, by simp⟩

end LocalDataCountTorus
end NearbyCycles
