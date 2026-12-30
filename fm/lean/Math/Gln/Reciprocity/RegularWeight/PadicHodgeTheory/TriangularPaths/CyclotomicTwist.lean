import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableLattices.TensorWithLattice
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.DworkArgument
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.DeRhamCoefficients
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Statements
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.MaxToDeRham
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.AinfCompleteness
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TriangularPaths.LinearPath
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.GaloisActionSpecialisation
section

open scoped TensorProduct Matrix Kronecker
open PadicHodge PadicHodge.Z BreuilKisin

namespace SemistableCompatibility
noncomputable section
variable {p : ℕ} [Fact p.Prime]

namespace CyclotomicTwistWeightBound
variable {n n' : ℕ}

theorem eps_add (g : Γ p) (a b : ℤ) :
    ((epsL g ^ (a + b) : (Qp p)ˣ) : Qp p) = ((epsL g ^ a : (Qp p)ˣ) : Qp p) * ((epsL g ^ b : (Qp p)ˣ) : Qp p) := by
  rw [zpow_add, Units.val_mul]

theorem cyclotomicTwist_add (a b : ℤ) (ρ : LRep p n) : twL a (twL b ρ) = twL (a + b) ρ := by
  funext g; ext1
  rw [tateTwist_val, tateTwist_val, tateTwist_val, smul_smul, eps_add]

theorem cyclotomicTwist_zero₂ (ρ : LRep p n) : twL 0 ρ = ρ := by
  funext g; ext1
  rw [tateTwist_val]; simp

theorem cyclotomicTwist_neg_cancel (c : ℤ) (ρ : LRep p n) : twL c (twL (-c) ρ) = ρ := by
  rw [cyclotomicTwist_add, add_neg_cancel, cyclotomicTwist_zero₂]

theorem kronecker_smul_left (s : Qp p) (M : Matrix (Fin n) (Fin n) (Qp p)) (M' : Matrix (Fin n') (Fin n') (Qp p)) :
    reindexedKronecker₂ (s • M) M' = s • reindexedKronecker₂ M M' := by
  ext i j; simp [reindexedKronecker₂, mul_assoc]

theorem kronecker_smul_right (s : Qp p) (M : Matrix (Fin n) (Fin n) (Qp p)) (M' : Matrix (Fin n') (Fin n') (Qp p)) :
    reindexedKronecker₂ M (s • M') = s • reindexedKronecker₂ M M' := by
  ext i j; simp [reindexedKronecker₂, mul_left_comm]

theorem isTensorOn_cyclotomicTwist_left {S : Set (Γ p)} {ρ : LRep p n} {σ : LRep p n'} {τ : LRep p (n * n')} (a : ℤ)
    (h : IsTensorOn S ρ σ τ) : IsTensorOn S (twL a ρ) σ (twL a τ) := fun g hg => by
  rw [tateTwist_val, tateTwist_val, h g hg, kronecker_smul_left]

theorem isTen_twist_right {S : Set (Γ p)} {ρ : LRep p n} {σ : LRep p n'} {τ : LRep p (n * n')} (a : ℤ)
    (h : IsTensorOn S ρ σ τ) : IsTensorOn S ρ (twL a σ) (twL a τ) := fun g hg => by
  rw [tateTwist_val, tateTwist_val, h g hg, kronecker_smul_right]

theorem ht_tw (hL : T.HodgeTateDeRhamProperties p) (H : Subgroup (Γ p)) (ρ : LRep p n) (c : ℤ) (γ : Γ p) (M : Multiset ℤ) :
    HasHT H (twL c ρ) γ M ↔ HasHT H ρ γ (M.map (· + c)) := by
  have e := (hL.twist n H ρ (twL c ρ) c fun g _ => tateTwist_val c ρ g).2.2.2 γ
  constructor
  · intro h i
    obtain ⟨j, rfl⟩ : ∃ j, i = j + c := ⟨i - c, by ring⟩
    rw [Multiset.count_map_eq_count' _ _ (add_left_injective c), h j, e]
  · intro h i
    rw [e, ← h, Multiset.count_map_eq_count' _ _ (add_left_injective c)]

theorem ht_iff (hL : T.HodgeTateDeRhamProperties p) {H : Subgroup (Γ p)} {ρ ρ' : LRep p n} (c : ℤ)
    (h : ∀ γ M, HasHT H ρ γ M ↔ HasHT H ρ' γ M) (γ : Γ p) (M : Multiset ℤ) :
    HasHT H (twL c ρ) γ M ↔ HasHT H (twL c ρ') γ M := by
  rw [ht_tw hL, ht_tw hL, h]

theorem exists_hodgeTateWeight_bound (hL : T.HodgeTateDeRhamProperties p) {H : Subgroup (Γ p)} {ρ : LRep p n} (h : DeR H ρ) : ∃ c : ℕ, ∀ γ (i : ℤ),
    Module.finrank (Qp p) (HodgeTateSpace H ρ γ i) ≠ 0 → -c ≤ i ∧ i ≤ c := by
  choose M _ hM using (hL.hodgeTateOfDeRham _ _ _ h).2
  have : Finite (Γ p ⧸ H) := H.quotient_finite_of_isOpen h.1.1
  obtain ⟨c, hc⟩ := (Set.finite_range fun q : Γ p ⧸ H => ((M q.out).map Int.natAbs).sum).bddAbove
  refine ⟨c, fun γ i hi => ?_⟩
  obtain ⟨g, hg⟩ := QuotientGroup.mk_out_eq_mul H γ
  rw [← hL.dep n H ρ γ g g.2, ← hg, ← hM, Multiset.count_ne_zero] at hi
  have := (Multiset.le_sum_of_mem (Multiset.mem_map_of_mem Int.natAbs hi)).trans (hc ⟨_, rfl⟩)
  omega

theorem swt (hL : T.HodgeTateDeRhamProperties p) {H : Subgroup (Γ p)} {ρ : LRep p n} {c0 C : ℕ} (hc : c0 ≤ C)
    (hb : ∀ γ (i : ℤ), Module.finrank (Qp p) (HodgeTateSpace H ρ γ i) ≠ 0 → -c0 ≤ i ∧ i ≤ c0) (s : SSt H ρ) :
    SWt H (twL (-(C : ℤ)) ρ) (Set.Icc 0 (2 * C : ℕ)) := by
  have Tw := hL.twist n H ρ _ (-(C : ℤ)) fun g _ => tateTwist_val _ ρ g
  refine ⟨Tw.2.1 s, fun γ i hi => ?_⟩
  rw [Tw.2.2.2] at hi
  have := hb γ _ hi
  simp only [Set.mem_Icc]; push_cast; omega

end CyclotomicTwistWeightBound

open CyclotomicTwistWeightBound in
theorem semistableSwapAllWeights_of (h0 : T.SemistableSwapBoundedWeights p) (hL : PadicHodge.T.HodgeTateDeRhamProperties p) (hN : T.SemistableRepLaws p) (hR2 : T.OrbitConnectedTensorTwistLaws p) : T.SemistableSwapAllWeights p := by
  intro n n' a b H r B J J' s1 s2 i1 i2 t1 t2 ha hab
  obtain ⟨cr, hcr⟩ := exists_hodgeTateWeight_bound hL (hN.dR _ _ _ s1)
  obtain ⟨cB, hcB⟩ := exists_hodgeTateWeight_bound hL (hN.dR _ _ _ s2)
  obtain ⟨C, hCr, hCB⟩ : ∃ C : ℕ, cr ≤ C ∧ cB ≤ C := ⟨max cr cB, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨H', χ0, ψ0, G₀, hH, k1, k2, k3, k4, k5, k6, k7⟩ := h0 n n' a b (2 * C) H (twL (-(C : ℤ)) r)
    (twL (-(C : ℤ)) B) J J' (swt hL hCr hcr s1) (swt hL hCB hcB s2) (i1.tw _) (i2.tw _)
    (hR2.tyw _ _ _ _ _ t1) (hR2.tyw _ _ _ _ _ t2) ha hab
  have eχ := tateTwist_diagonal (C : ℤ) χ0
  have eψ := tateTwist_diagonal (C : ℤ) ψ0
  refine ⟨H', fun l g => epsL g ^ (C : ℤ) * χ0 l g, fun l g => epsL g ^ (C : ℤ) * ψ0 l g, G₀, hH,
    ?_, ?_, ?_, ?_, ?_, ?_, fun G hG hE => ?_⟩
  · rw [← eχ]; exact (hL.twist n H' _ _ _ fun g _ => tateTwist_val _ _ g).1 k1
  · rw [← eχ]; exact k2.tw _
  · rw [← eψ]; exact (hL.twist n' H' _ _ _ fun g _ => tateTwist_val _ _ g).1 k3
  · rw [← eψ]; exact k4.tw _
  · intro γ M
    rw [← eχ]
    have := ht_iff hL (C : ℤ) k5 γ M
    rwa [cyclotomicTwist_neg_cancel] at this
  · intro γ M
    rw [← eψ]
    have := ht_iff hL (C : ℤ) k6 γ M
    rwa [cyclotomicTwist_neg_cancel] at this
  · obtain ⟨H'', c, l1, l2, l3, l4, l5⟩ := k7 G hG hE
    refine ⟨H'', c, l1, l2, l3, l4, fun rc xc τ τ' m1 m2 m3 m4 => ?_⟩
    have q := l5 (twL (-(C : ℤ)) rc) (twL (-(C : ℤ)) xc) (twL (-(C : ℤ)) (twL (-(C : ℤ)) τ))
      (twL (-(C : ℤ)) (twL (-(C : ℤ)) τ')) (isTensorOn_cyclotomicTwist_left _ m1) ?_ ?_ (isTen_twist_right _ (isTensorOn_cyclotomicTwist_left _ m4))
    · have := hR2.tw _ _ _ _ (C : ℤ) (hR2.tw _ _ _ _ (C : ℤ) q)
      simp only [cyclotomicTwist_neg_cancel] at this
      exact this
    · have := isTen_twist_right (-(C : ℤ)) (isTensorOn_cyclotomicTwist_left (-(C : ℤ)) m2)
      rwa [← eψ, cyclotomicTwist_add, neg_add_cancel, cyclotomicTwist_zero₂] at this
    · have := isTensorOn_cyclotomicTwist_left (-(C : ℤ)) m3
      rwa [← eχ, cyclotomicTwist_add, neg_add_cancel, cyclotomicTwist_zero₂] at this
end
end SemistableCompatibility
end
section

open scoped Matrix Kronecker
open Matrix PadicHodge BreuilKisin

namespace SemistableCompatibility
namespace TensorFactorSwap
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open KroneckerProductRank CopiesMonodromyType

section core
variable {T : Type} [CommRing T] {N : ℕ}

theorem core (φ : T →+* T) (X Y M M' M'' : Matrix (Fin N) (Fin N) T) (C S : GL (Fin N) T)
    (hS : S.val.map φ = S.val) (h1 : C.val * Y = X * C.val.map φ) (h2 : S.val * Y = Y * S.val)
    (h3 : C.val * M' = M' * C.val) (h4 : S.val * M' = M'' * S.val) (h5 : C.val * M'' = M * C.val) :
    (C * S * C⁻¹).val * X = X * (C * S * C⁻¹).val.map φ ∧ (C * S * C⁻¹).val * M' = M * (C * S * C⁻¹).val := by
  have hC : C.val.map φ * C⁻¹.val.map φ = 1 := by rw [← Matrix.map_mul, Units.mul_inv]; simp
  have hX : X = C.val * Y * C⁻¹.val.map φ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ Y, h1, Matrix.mul_assoc, hC, Matrix.mul_one]
  have h3' : C⁻¹.val * M' = M' * C⁻¹.val := by
    calc C⁻¹.val * M' = C⁻¹.val * (M' * C.val) * C⁻¹.val := by
          simp only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
      _ = M' * C⁻¹.val := by rw [← h3, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  rw [Units.val_mul, Units.val_mul]
  constructor
  · rw [Matrix.map_mul, Matrix.map_mul, hS]
    conv_lhs => rw [hX]
    conv_rhs => rw [hX]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc C⁻¹.val C.val, Units.inv_mul, Matrix.one_mul, ← Matrix.mul_assoc S.val Y, h2,
      ← Matrix.mul_assoc (C⁻¹.val.map φ) (C.val.map φ), ← Matrix.map_mul, Units.inv_mul, Matrix.map_one,
      Matrix.one_mul]
    all_goals simp [Matrix.mul_assoc]
  · simp only [Matrix.mul_assoc]
    rw [h3', ← Matrix.mul_assoc S.val M', h4, Matrix.mul_assoc M'', ← Matrix.mul_assoc C.val M'', h5]
    simp only [Matrix.mul_assoc]
end core

section perm
variable {R : Type} [CommRing R] {N : ℕ}
def permutationMatrixUnit (σ : Equiv.Perm (Fin N)) : GL (Fin N) R :=
  ⟨σ.toPEquiv.toMatrix, σ.symm.toPEquiv.toMatrix, by
    rw [← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans, Equiv.self_trans_symm, Equiv.toPEquiv_refl,
      PEquiv.toMatrix_refl], by
    rw [← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans, Equiv.symm_trans_self, Equiv.toPEquiv_refl,
      PEquiv.toMatrix_refl]⟩

theorem permutationMatrixUnit_map {S : Type} [CommRing S] (f : R →+* S) (σ : Equiv.Perm (Fin N)) :
    (permutationMatrixUnit (R := R) σ).val.map f = (permutationMatrixUnit (R := S) σ).val := by
  ext i j; simp [permutationMatrixUnit, PEquiv.toMatrix_apply]

theorem permutationMatrixUnit_mul (σ : Equiv.Perm (Fin N)) (M : Matrix (Fin N) (Fin N) R) :
    (permutationMatrixUnit σ).val * M = M.submatrix σ id := PEquiv.toMatrix_toPEquiv_mul σ M

theorem mul_permutationMatrixUnit (σ : Equiv.Perm (Fin N)) (M : Matrix (Fin N) (Fin N) R) :
    M * (permutationMatrixUnit σ).val = M.submatrix id σ.symm := PEquiv.mul_toMatrix_toPEquiv M σ

theorem permutationMatrixUnit_mul_comm_of_entries (σ : Equiv.Perm (Fin N)) (M M' : Matrix (Fin N) (Fin N) R)
    (h : ∀ i j, M (σ i) (σ j) = M' i j) : (permutationMatrixUnit σ).val * M = M' * (permutationMatrixUnit σ).val := by
  rw [permutationMatrixUnit_mul, mul_permutationMatrixUnit]; ext i j
  simp only [submatrix_apply, id]
  rw [← h, Equiv.apply_symm_apply]
end perm

section smooth
variable {A : Type} [CommRing A] [Algebra ℤ_[p] A]
def IsFixedByOpenSubgroup {n n' : ℕ} (M : Matrix (Fin n) (Fin n') (BmaxPlusWithCoefficients p A)) : Prop :=
  ∃ H : Subgroup (Γ p), IsOpen (H : Set (Γ p)) ∧ ∀ g ∈ H, M.map (gB A g) = M

theorem fixedByOpenSubgroup_of_smooth {n n' : ℕ} {M : Matrix (Fin n) (Fin n') (BmaxPlusWithCoefficients p A)} (h : IsSmoothMatrix M) : IsFixedByOpenSubgroup M := by
  choose H hH using h
  refine ⟨⨅ x : Fin n × Fin n', H x.1 x.2, ?_, fun g hg => ?_⟩
  · rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite fun x => (hH x.1 x.2).1
  · ext i j; exact (hH i j).2 g (Subgroup.mem_iInf.1 hg (i, j))

theorem isSmoothMatrix_of_isFixedByOpenSubgroup {n n' : ℕ} {M : Matrix (Fin n) (Fin n') (BmaxPlusWithCoefficients p A)} (h : IsFixedByOpenSubgroup M) : IsSmoothMatrix M := by
  obtain ⟨H, hH, hg⟩ := h
  exact fun i j => ⟨H, hH, fun g hg' => by simpa using congrFun (congrFun (hg g hg') i) j⟩

theorem isFixedByOpenSubgroup_mul {n : ℕ} {M M' : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)} (h : IsFixedByOpenSubgroup M) (h' : IsFixedByOpenSubgroup M') : IsFixedByOpenSubgroup (M * M') := by
  obtain ⟨H, hH, hg⟩ := h; obtain ⟨H', hH', hg'⟩ := h'
  refine ⟨H ⊓ H', by rw [Subgroup.coe_inf]; exact hH.inter hH', fun g hg'' => ?_⟩
  rw [Matrix.map_mul, hg g hg''.1, hg' g hg''.2]

theorem fixedByOpenSubgroup_one {n : ℕ} : IsFixedByOpenSubgroup (1 : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)) := ⟨⊤, isOpen_univ, fun g _ => by simp⟩

theorem fixedByOpenSubgroup_kronecker {n n' : ℕ} {M : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)} {M' : Matrix (Fin n') (Fin n') (BmaxPlusWithCoefficients p A)}
    (h : IsFixedByOpenSubgroup M) (h' : IsFixedByOpenSubgroup M') : IsFixedByOpenSubgroup (reindexedKronecker₂ M M') := by
  obtain ⟨H, hH, hg⟩ := h; obtain ⟨H', hH', hg'⟩ := h'
  refine ⟨H ⊓ H', by rw [Subgroup.coe_inf]; exact hH.inter hH', fun g hg'' => ?_⟩
  rw [kronecker_map, hg g hg''.1, hg' g hg''.2]

theorem isFixedByOpenSubgroup_permU {N : ℕ} (σ : Equiv.Perm (Fin N)) : IsFixedByOpenSubgroup (permutationMatrixUnit (R := BmaxPlusWithCoefficients p A) σ).val :=
  ⟨⊤, isOpen_univ, fun g _ => permutationMatrixUnit_map _ σ⟩

theorem isFixedByOpenSubgroup_inv {n : ℕ} (c : GL (Fin n) (BmaxPlusWithCoefficients p A)) (h : IsFixedByOpenSubgroup c.val) : IsFixedByOpenSubgroup c⁻¹.val := by
  obtain ⟨H, hH, hg⟩ := h
  refine ⟨H, hH, fun g hgH => ?_⟩
  calc c⁻¹.val.map (gB A g) = c⁻¹.val.map (gB A g) * (c.val * c⁻¹.val) := by rw [Units.mul_inv, Matrix.mul_one]
    _ = (c⁻¹.val * c.val).map (gB A g) * c⁻¹.val := by
        rw [Matrix.map_mul, hg g hgH, Matrix.mul_assoc]
    _ = c⁻¹.val := by rw [Units.inv_mul]; simp
end smooth

section swap
variable {A : Type} [CommRing A] [Algebra ℤ_[p] A]

def leftFactorSwapProd {n a m : ℕ} (e : Fin n × Fin a ≃ Fin m) : Equiv.Perm (Fin n × Fin m) where
  toFun x := ((e.symm x.2).1, e (x.1, (e.symm x.2).2))
  invFun x := ((e.symm x.2).1, e (x.1, (e.symm x.2).2))
  left_inv x := by simp
  right_inv x := by simp

def swapFirstWithMiddle {n a m n' : ℕ} (e : Fin n × Fin a ≃ Fin m) : Equiv.Perm (Fin (n * m * n')) :=
  finProdFinEquiv.symm.trans ((Equiv.prodCongr (finProdFinEquiv.symm.trans ((leftFactorSwapProd e).trans finProdFinEquiv))
    (Equiv.refl _)).trans finProdFinEquiv)

def rightFactorSwapProd {n' b m : ℕ} (e : Fin n' × Fin b ≃ Fin m) : Equiv.Perm (Fin m × Fin n') where
  toFun x := (e (x.2, (e.symm x.1).2), (e.symm x.1).1)
  invFun x := (e (x.2, (e.symm x.1).2), (e.symm x.1).1)
  left_inv x := by simp
  right_inv x := by simp

def swapLastWithMiddle {n b m n' : ℕ} (e : Fin n' × Fin b ≃ Fin m) : Equiv.Perm (Fin (n * m * n')) :=
  finProdFinEquiv.symm.trans ((Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl _)).trans
    ((Equiv.prodAssoc _ _ _).trans ((Equiv.prodCongr (Equiv.refl _) (rightFactorSwapProd e)).trans
      ((Equiv.prodAssoc _ _ _).symm.trans ((Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans
        finProdFinEquiv)))))

variable {n a m n' : ℕ} (e : Fin n × Fin a ≃ Fin m)
theorem kronecker_swapFirstWithMiddle_invariant (A₁ : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)) (A₃ : Matrix (Fin n') (Fin n') (BmaxPlusWithCoefficients p A)) (k : BmaxPlusWithCoefficients p A)
    (i j : Fin (n * m * n')) :
    reindexedKronecker₂ (reindexedKronecker₂ A₁ (k • reindexKroneckerOne e A₁)) A₃ (swapFirstWithMiddle e i) (swapFirstWithMiddle e j) = reindexedKronecker₂ (reindexedKronecker₂ A₁ (k • reindexKroneckerOne e A₁)) A₃ i j := by
  simp [swapFirstWithMiddle, leftFactorSwapProd, kro_apply_finProdFinEquiv, reindexKroneckerOne]
  ring

theorem kronecker_monodromy_swapFirstWithMiddle (N₁ : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)) (i j : Fin (n * m * n')) :
    reindexedKronecker₂ (reindexedKronecker₂ N₁ (1 : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p A))) (1 : Matrix (Fin n') (Fin n') (BmaxPlusWithCoefficients p A)) (swapFirstWithMiddle e i) (swapFirstWithMiddle e j) =
      reindexedKronecker₂ (reindexedKronecker₂ 1 (reindexKroneckerOne e N₁)) 1 i j := by
  simp [swapFirstWithMiddle, leftFactorSwapProd, kro_apply_finProdFinEquiv, reindexKroneckerOne, one_apply]
  split_ifs <;> simp_all

variable {b : ℕ} (e₂ : Fin n' × Fin b ≃ Fin m)
theorem kronecker_swapLastWithMiddle_invariant (A₁ : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)) (A₃ : Matrix (Fin n') (Fin n') (BmaxPlusWithCoefficients p A)) (k : BmaxPlusWithCoefficients p A)
    (i j : Fin (n * m * n')) :
    reindexedKronecker₂ (reindexedKronecker₂ A₁ (k • reindexKroneckerOne e₂ A₃)) A₃ (swapLastWithMiddle e₂ i) (swapLastWithMiddle e₂ j) = reindexedKronecker₂ (reindexedKronecker₂ A₁ (k • reindexKroneckerOne e₂ A₃)) A₃ i j := by
  simp [swapLastWithMiddle, rightFactorSwapProd, kro_apply_finProdFinEquiv, reindexKroneckerOne]
  ring

theorem kronecker_monodromy_swapLastWithMiddle (N₃ : Matrix (Fin n') (Fin n') (BmaxPlusWithCoefficients p A)) (i j : Fin (n * m * n')) :
    reindexedKronecker₂ (1 : Matrix (Fin (n * m)) (Fin (n * m)) (BmaxPlusWithCoefficients p A)) N₃ (swapLastWithMiddle e₂ i) (swapLastWithMiddle e₂ j) =
      reindexedKronecker₂ (reindexedKronecker₂ 1 (reindexKroneckerOne e₂ N₃)) 1 i j := by
  simp [swapLastWithMiddle, rightFactorSwapProd, kro_apply_finProdFinEquiv, reindexKroneckerOne, one_apply]
  split_ifs <;> simp_all

theorem isoN_kronecker_swap_monodromy₂ (A₁ N₁ : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)) (AC NC : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p A))
    (A₃ : Matrix (Fin n') (Fin n') (BmaxPlusWithCoefficients p A)) (k : BmaxPlusWithCoefficients p A) (h : IsSmoothlyIsomorphicPhiN AC NC (k • reindexKroneckerOne e A₁) (reindexKroneckerOne e N₁)) :
    IsSmoothlyIsomorphicPhiN (reindexedKronecker₂ (reindexedKronecker₂ A₁ AC) A₃) (reindexedKronecker₂ (reindexedKronecker₂ 1 NC) 1) (reindexedKronecker₂ (reindexedKronecker₂ A₁ AC) A₃) (reindexedKronecker₂ (reindexedKronecker₂ N₁ 1) 1) := by
  obtain ⟨c, hs, h1, h2⟩ := h
  set C : GL (Fin (n * m * n')) (BmaxPlusWithCoefficients p A) := kroneckerUnit (kroneckerUnit 1 c) 1 with hC
  have hCv : C.val = reindexedKronecker₂ (reindexedKronecker₂ 1 c.val) 1 := rfl
  have hsC : IsFixedByOpenSubgroup C.val := by rw [hCv]; exact fixedByOpenSubgroup_kronecker (fixedByOpenSubgroup_kronecker fixedByOpenSubgroup_one (fixedByOpenSubgroup_of_smooth hs)) fixedByOpenSubgroup_one
  obtain ⟨hw1, hw2⟩ := core (fB A) (reindexedKronecker₂ (reindexedKronecker₂ A₁ AC) A₃) (reindexedKronecker₂ (reindexedKronecker₂ A₁ (k • reindexKroneckerOne e A₁)) A₃)
    (reindexedKronecker₂ (reindexedKronecker₂ 1 NC) 1) (reindexedKronecker₂ (reindexedKronecker₂ N₁ 1) 1) (reindexedKronecker₂ (reindexedKronecker₂ 1 (reindexKroneckerOne e N₁)) 1) C (permutationMatrixUnit (swapFirstWithMiddle e)) (permutationMatrixUnit_map _ _)
    (by simp [hCv, kronecker_mul_kronecker₃, kronecker_map, h1]) (permutationMatrixUnit_mul_comm_of_entries _ _ _ (kronecker_swapFirstWithMiddle_invariant e A₁ A₃ k))
    (by simp [hCv, kronecker_mul_kronecker₃]) (permutationMatrixUnit_mul_comm_of_entries _ _ _ (kronecker_monodromy_swapFirstWithMiddle e N₁)) (by simp [hCv, kronecker_mul_kronecker₃, h2])
  refine ⟨C * permutationMatrixUnit (swapFirstWithMiddle e) * C⁻¹, isSmoothMatrix_of_isFixedByOpenSubgroup ?_, hw1, hw2⟩
  rw [Units.val_mul, Units.val_mul]
  exact isFixedByOpenSubgroup_mul (isFixedByOpenSubgroup_mul hsC (isFixedByOpenSubgroup_permU _)) (isFixedByOpenSubgroup_inv C hsC)

theorem isoN_kronecker_middle_last_monodromy (A₁ : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)) (AC NC : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p A))
    (A₃ N₃ : Matrix (Fin n') (Fin n') (BmaxPlusWithCoefficients p A)) (k : BmaxPlusWithCoefficients p A) (h : IsSmoothlyIsomorphicPhiN AC NC (k • reindexKroneckerOne e₂ A₃) (reindexKroneckerOne e₂ N₃)) :
    IsSmoothlyIsomorphicPhiN (reindexedKronecker₂ (reindexedKronecker₂ A₁ AC) A₃) (reindexedKronecker₂ (reindexedKronecker₂ 1 NC) 1) (reindexedKronecker₂ (reindexedKronecker₂ A₁ AC) A₃) (reindexedKronecker₂ 1 N₃) := by
  obtain ⟨c, hs, h1, h2⟩ := h
  set C : GL (Fin (n * m * n')) (BmaxPlusWithCoefficients p A) := kroneckerUnit (kroneckerUnit 1 c) 1 with hC
  have hCv : C.val = reindexedKronecker₂ (reindexedKronecker₂ 1 c.val) 1 := rfl
  have hsC : IsFixedByOpenSubgroup C.val := by rw [hCv]; exact fixedByOpenSubgroup_kronecker (fixedByOpenSubgroup_kronecker fixedByOpenSubgroup_one (fixedByOpenSubgroup_of_smooth hs)) fixedByOpenSubgroup_one
  have e1 : (1 : Matrix (Fin (n * m)) (Fin (n * m)) (BmaxPlusWithCoefficients p A)) = reindexedKronecker₂ 1 1 := kronecker_one_one.symm
  obtain ⟨hw1, hw2⟩ := core (fB A) (reindexedKronecker₂ (reindexedKronecker₂ A₁ AC) A₃) (reindexedKronecker₂ (reindexedKronecker₂ A₁ (k • reindexKroneckerOne e₂ A₃)) A₃)
    (reindexedKronecker₂ (reindexedKronecker₂ 1 NC) 1) (reindexedKronecker₂ 1 N₃) (reindexedKronecker₂ (reindexedKronecker₂ 1 (reindexKroneckerOne e₂ N₃)) 1) C (permutationMatrixUnit (swapLastWithMiddle e₂)) (permutationMatrixUnit_map _ _)
    (by simp [hCv, kronecker_mul_kronecker₃, kronecker_map, h1]) (permutationMatrixUnit_mul_comm_of_entries _ _ _ (kronecker_swapLastWithMiddle_invariant e₂ A₁ A₃ k))
    (by rw [hCv, e1, kronecker_mul_kronecker₃, kronecker_mul_kronecker₃, kronecker_mul_kronecker₃, kronecker_mul_kronecker₃]; simp) (permutationMatrixUnit_mul_comm_of_entries _ _ _ (kronecker_monodromy_swapLastWithMiddle e₂ N₃))
    (by simp [hCv, kronecker_mul_kronecker₃, h2])
  refine ⟨C * permutationMatrixUnit (swapLastWithMiddle e₂) * C⁻¹, isSmoothMatrix_of_isFixedByOpenSubgroup ?_, hw1, hw2⟩
  rw [Units.val_mul, Units.val_mul]
  exact isFixedByOpenSubgroup_mul (isFixedByOpenSubgroup_mul hsC (isFixedByOpenSubgroup_permU _)) (isFixedByOpenSubgroup_inv C hsC)
end swap

theorem tensor_swap_all : T.KroneckerSwaps p := by
  refine ⟨fun A _ _ n a m n' e A₁ N₁ AC NC A₃ k h => isoN_kronecker_swap_monodromy₂ e A₁ N₁ AC NC A₃ k h,
    fun A _ _ n b m n' e A₁ AC NC A₃ N₃ k h => isoN_kronecker_middle_last_monodromy e A₁ AC NC A₃ N₃ k h⟩
end
end TensorFactorSwap
end SemistableCompatibility
end
section

open scoped Matrix Kronecker
open Matrix PadicHodge BreuilKisin

namespace SemistableCompatibility
namespace KroneckerMonodromySwap
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open KroneckerProductRank TensorFactorSwap

section swap
variable {A : Type} [CommRing A] [Algebra ℤ_[p] A] {n : ℕ}

def swapSquareFactors (n : ℕ) : Equiv.Perm (Fin (n * n)) :=
  finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans finProdFinEquiv)

theorem kronecker_smul_swapSquareFactors (A₁ : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)) (k : BmaxPlusWithCoefficients p A) (i j : Fin (n * n)) :
    reindexedKronecker₂ A₁ (k • A₁) (swapSquareFactors n i) (swapSquareFactors n j) = reindexedKronecker₂ A₁ (k • A₁) i j := by
  simp [swapSquareFactors, kro_apply_finProdFinEquiv]
  ring

theorem symN (N₁ : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)) (i j : Fin (n * n)) :
    reindexedKronecker₂ N₁ (1 : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)) (swapSquareFactors n i) (swapSquareFactors n j) = reindexedKronecker₂ 1 N₁ i j := by
  simp [swapSquareFactors, kro_apply_finProdFinEquiv, one_apply]

theorem isoN_kronecker_swap_monodromy (A₁ N₁ AC NC : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)) (k : BmaxPlusWithCoefficients p A) (h : IsSmoothlyIsomorphicPhiN AC NC (k • A₁) N₁) :
    IsSmoothlyIsomorphicPhiN (reindexedKronecker₂ A₁ AC) (reindexedKronecker₂ 1 NC) (reindexedKronecker₂ A₁ AC) (reindexedKronecker₂ N₁ 1) := by
  obtain ⟨c, hs, h1, h2⟩ := h
  set C : GL (Fin (n * n)) (BmaxPlusWithCoefficients p A) := kroneckerUnit 1 c with hC
  have hCv : C.val = reindexedKronecker₂ 1 c.val := rfl
  have hsC : IsFixedByOpenSubgroup C.val := by rw [hCv]; exact fixedByOpenSubgroup_kronecker fixedByOpenSubgroup_one (fixedByOpenSubgroup_of_smooth hs)
  obtain ⟨hw1, hw2⟩ := TensorFactorSwap.core (fB A) (reindexedKronecker₂ A₁ AC) (reindexedKronecker₂ A₁ (k • A₁)) (reindexedKronecker₂ 1 NC) (reindexedKronecker₂ N₁ 1) (reindexedKronecker₂ 1 N₁) C
    (permutationMatrixUnit (swapSquareFactors n)) (permutationMatrixUnit_map _ _)
    (by simp [hCv, kronecker_mul_kronecker₃, kronecker_map, h1]) (permutationMatrixUnit_mul_comm_of_entries _ _ _ (kronecker_smul_swapSquareFactors A₁ k))
    (by simp [hCv, kronecker_mul_kronecker₃]) (permutationMatrixUnit_mul_comm_of_entries _ _ _ (symN N₁)) (by simp [hCv, kronecker_mul_kronecker₃, h2])
  refine ⟨C * permutationMatrixUnit (swapSquareFactors n) * C⁻¹, isSmoothMatrix_of_isFixedByOpenSubgroup ?_, hw1, hw2⟩
  rw [Units.val_mul, Units.val_mul]
  exact isFixedByOpenSubgroup_mul (isFixedByOpenSubgroup_mul hsC (isFixedByOpenSubgroup_permU _)) (isFixedByOpenSubgroup_inv C hsC)
end swap
end
end KroneckerMonodromySwap

theorem twoFactorSwap_holds {p : ℕ} [Fact p.Prime] : T.TwoFactorSwap p :=
  fun _ _ _ _ A₁ N₁ AC NC k h => KroneckerMonodromySwap.isoN_kronecker_swap_monodromy A₁ N₁ AC NC k h
end SemistableCompatibility
end
section

open scoped Matrix Kronecker
open Matrix PadicHodge BreuilKisin

namespace SemistableCompatibility
namespace TensorProductOfData
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open KroneckerProductRank TensorFactorSwap

section alg
variable {R : Type} [CommRing R] {n n' : ℕ}
theorem kro_smul_left₂ (a : R) (M : Matrix (Fin n) (Fin n) R) (M' : Matrix (Fin n') (Fin n') R) :
    reindexedKronecker₂ (a • M) M' = a • reindexedKronecker₂ M M' := by
  ext i j; simp [kro_apply_finProdFinEquiv]; ring

theorem kro_smul_right₂ (a : R) (M : Matrix (Fin n) (Fin n) R) (M' : Matrix (Fin n') (Fin n') R) :
    reindexedKronecker₂ M (a • M') = a • reindexedKronecker₂ M M' := by
  ext i j; simp [kro_apply_finProdFinEquiv]; ring

theorem kro_zero_left₂ (M' : Matrix (Fin n') (Fin n') R) : reindexedKronecker₂ (0 : Matrix (Fin n) (Fin n) R) M' = 0 := by
  ext i j; simp [kro_apply_finProdFinEquiv]

theorem kro_zero_right₂ (M : Matrix (Fin n) (Fin n) R) : reindexedKronecker₂ M (0 : Matrix (Fin n') (Fin n') R) = 0 := by
  ext i j; simp [kro_apply_finProdFinEquiv]

theorem kro_add_left (M M₂ : Matrix (Fin n) (Fin n) R) (M' : Matrix (Fin n') (Fin n') R) :
    reindexedKronecker₂ (M + M₂) M' = reindexedKronecker₂ M M' + reindexedKronecker₂ M₂ M' := by
  ext i j; simp [kro_apply_finProdFinEquiv]; ring

theorem kro_add_right (M : Matrix (Fin n) (Fin n) R) (M' M₂ : Matrix (Fin n') (Fin n') R) :
    reindexedKronecker₂ M (M' + M₂) = reindexedKronecker₂ M M' + reindexedKronecker₂ M M₂ := by
  ext i j; simp [kro_apply_finProdFinEquiv]; ring

theorem nil_l {M : Matrix (Fin n) (Fin n) R} (h : IsNilpotent M) :
    IsNilpotent (reindexedKronecker₂ M (1 : Matrix (Fin n') (Fin n') R)) := by
  obtain ⟨k, hk⟩ := h; exact ⟨k, by rw [kronecker_one_right_pow, hk, kro_zero_left₂]⟩

theorem nil_r {M : Matrix (Fin n') (Fin n') R} (h : IsNilpotent M) :
    IsNilpotent (reindexedKronecker₂ (1 : Matrix (Fin n) (Fin n) R) M) := by
  obtain ⟨k, hk⟩ := h; exact ⟨k, by rw [kronecker_one_left_pow, hk, kro_zero_right₂]⟩

theorem comm_lr (M : Matrix (Fin n) (Fin n) R) (M' : Matrix (Fin n') (Fin n') R) :
    Commute (reindexedKronecker₂ M 1) (reindexedKronecker₂ 1 M') := by
  rw [Commute, SemiconjBy, kronecker_mul_kronecker₃, kronecker_mul_kronecker₃, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]

theorem nil_sum {M : Matrix (Fin n) (Fin n) R} {M' : Matrix (Fin n') (Fin n') R} (h : IsNilpotent M)
    (h' : IsNilpotent M') : IsNilpotent (reindexedKronecker₂ M 1 + reindexedKronecker₂ 1 M') :=
  (comm_lr M M').isNilpotent_add (nil_l h) (nil_r h')
end alg

section sm
variable {A : Type} [CommRing A] [Algebra ℤ_[p] A]
theorem isFixedByOpenSubgroup_add {n : ℕ} {M M' : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)} (h : IsFixedByOpenSubgroup M) (h' : IsFixedByOpenSubgroup M') : IsFixedByOpenSubgroup (M + M') := by
  obtain ⟨H, hH, hg⟩ := h; obtain ⟨H', hH', hg'⟩ := h'
  refine ⟨H ⊓ H', by rw [Subgroup.coe_inf]; exact hH.inter hH', fun g hg'' => ?_⟩
  rw [Matrix.map_add _ (map_add _), hg g hg''.1, hg' g hg''.2]

theorem iota_hom (hA : Coef p A) : ∃ ι : BmaxPlusWithCoefficients p A →+* BdRPlusWithCoefficients p A, ⇑ι = iota p A :=
  ⟨(ex_iota hA).choose, by rw [iota, dif_pos (ex_iota hA)]⟩
end sm

section dat
variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {n n' : ℕ} {A : Type} [CommRing A] [Algebra ℤ_[p] A]

theorem kro_del_del (lam : Sg E → Fin n → ℕ) (lam' : Sg E → Fin n' → ℕ) (o : OE E →ₐ[ℤ_[p]] A) :
    reindexedKronecker₂ (Del lam o) (Del lam' o) = Del (tensorProductWeights₂ lam lam') o := by
  rw [show reindexedKronecker₂ (Del lam o) (Del lam' o) = PadicHodge.W.kr (Del lam o) (Del lam' o) from rfl, Del, Del, PadicHodge.W.finKronecker_diagonal, Del]
  congr 1; funext k
  have he := (PadicHodge.G.isIdem_embeddingIdempotent (E := E)).1.map (xD o)
  refine (PadicHodge.idem_mul he _ _).trans (Finset.sum_congr rfl fun σ _ => ?_)
  simp [tensorProductWeights₂, pow_add]

def tensorDatum (hA : Coef p A) {lam : Sg E → Fin n → ℕ} {lam' : Sg E → Fin n' → ℕ} {o : OE E →ₐ[ℤ_[p]] A}
    (δ : Dat lam o) (δ' : Dat lam' o) : Dat (tensorProductWeights₂ lam lam') o where
  P := reindexedKronecker₂ δ.P δ'.P
  Q := reindexedKronecker₂ δ.Q δ'.Q
  c := δ.c + δ'.c
  PQ := by rw [kronecker_mul_kronecker₃, δ.PQ, δ'.PQ, kro_smul_left₂, kro_smul_right₂, kronecker_one_one, smul_smul, pow_add]
  A0 := kroneckerUnit δ.A0 δ'.A0
  phi := by rw [kronecker_map, δ.phi, δ'.phi, kroU_val_eq_kro, kronecker_mul_kronecker₃]
  sm := isSmoothMatrix_of_isFixedByOpenSubgroup (fixedByOpenSubgroup_kronecker (fixedByOpenSubgroup_of_smooth δ.sm) (fixedByOpenSubgroup_of_smooth δ'.sm))
  γ := kroneckerUnit δ.γ δ'.γ
  M := kroneckerUnit δ.M δ'.M
  lat := by
    obtain ⟨ι, hι⟩ := iota_hom hA
    have l1 := δ.lat; have l2 := δ'.lat
    rw [← hι] at l1 l2 ⊢
    rw [kronecker_map, kroU_val_eq_kro, kroU_val_eq_kro, kronecker_mul_kronecker₃, l1, l2, ← kronecker_mul_kronecker₃, kro_del_del]

theorem isMon_kronecker_sum {lam : Sg E → Fin n → ℕ} {lam' : Sg E → Fin n' → ℕ} {o : OE E →ₐ[ℤ_[p]] A}
    (δ : Dat lam o) (δ' : Dat lam' o) (d : Dat (tensorProductWeights₂ lam lam') o) (N : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A))
    (N' : Matrix (Fin n') (Fin n') (BmaxPlusWithCoefficients p A)) (hd : d.A0.val = reindexedKronecker₂ δ.A0.val δ'.A0.val) (h : IsMon δ N)
    (h' : IsMon δ' N') : IsMon d (reindexedKronecker₂ N 1 + reindexedKronecker₂ 1 N') := by
  refine ⟨nil_sum h.nil h'.nil, isSmoothMatrix_of_isFixedByOpenSubgroup (isFixedByOpenSubgroup_add (fixedByOpenSubgroup_kronecker (fixedByOpenSubgroup_of_smooth h.sm) fixedByOpenSubgroup_one) (fixedByOpenSubgroup_kronecker fixedByOpenSubgroup_one (fixedByOpenSubgroup_of_smooth h'.sm))), ?_⟩
  rw [hd, Matrix.add_mul, kronecker_mul_kronecker₃, kronecker_mul_kronecker₃]
  simp only [Matrix.one_mul, Matrix.mul_one]
  rw [h.rel, h'.rel, Matrix.map_add _ (map_add _), kronecker_map, kronecker_map, Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_add, kronecker_mul_kronecker₃, kronecker_mul_kronecker₃]
  simp only [Matrix.mul_one, kro_smul_left₂, kro_smul_right₂, smul_add]
end dat
end
end TensorProductOfData
end SemistableCompatibility
end
section

open scoped Matrix Kronecker Nat
open Matrix PadicHodge BreuilKisin

namespace SemistableCompatibility
namespace MatrixEntryDenominatorBounds
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open KroneckerProductRank TensorFactorSwap TensorProductOfData

section alg
variable {R : Type} [CommRing R] {n n' : ℕ}
theorem kro_sum_left {ι : Type} (s : Finset ι) (f : ι → Matrix (Fin n) (Fin n) R) (M' : Matrix (Fin n') (Fin n') R) :
    reindexedKronecker₂ (∑ i ∈ s, f i) M' = ∑ i ∈ s, reindexedKronecker₂ (f i) M' := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [kro_zero_left₂]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, kro_add_left, ih]

theorem kro_sum_right {ι : Type} (s : Finset ι) (M : Matrix (Fin n) (Fin n) R) (f : ι → Matrix (Fin n') (Fin n') R) :
    reindexedKronecker₂ M (∑ i ∈ s, f i) = ∑ i ∈ s, reindexedKronecker₂ M (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [kro_zero_right₂]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, kro_add_right, ih]

theorem kronecker_sub_one (a : Matrix (Fin n) (Fin n) R) (b : Matrix (Fin n') (Fin n') R) :
    reindexedKronecker₂ a b - 1 = reindexedKronecker₂ (a - 1) b + reindexedKronecker₂ 1 (b - 1) := by
  rw [← kronecker_one_one]; ext i j; simp only [kro_apply_finProdFinEquiv, Matrix.sub_apply, Matrix.add_apply]; ring

theorem nexp_kro_one_right (hE : T.NilpotentExpLaws p) {X : Matrix (Fin n) (Fin n) R} (hX : IsNilpotent X) :
    nilpotentExp (reindexedKronecker₂ X (1 : Matrix (Fin n') (Fin n') R)) = reindexedKronecker₂ (nilpotentExp X) 1 := by
  obtain ⟨k, hk⟩ := hX
  rw [hE.sum _ _ k X hk, hE.sum _ _ k (reindexedKronecker₂ X 1) (by rw [kronecker_one_right_pow, hk, kro_zero_left₂]), kro_sum_left]
  exact Finset.sum_congr rfl fun i _ => by rw [kronecker_one_right_pow, kro_smul_left₂]

theorem nexp_kro_one_left (hE : T.NilpotentExpLaws p) {X : Matrix (Fin n') (Fin n') R} (hX : IsNilpotent X) :
    nilpotentExp (reindexedKronecker₂ (1 : Matrix (Fin n) (Fin n) R) X) = reindexedKronecker₂ 1 (nilpotentExp X) := by
  obtain ⟨k, hk⟩ := hX
  rw [hE.sum _ _ k X hk, hE.sum _ _ k (reindexedKronecker₂ 1 X) (by rw [kronecker_one_left_pow, hk, kro_zero_right₂]), kro_sum_right]
  exact Finset.sum_congr rfl fun i _ => by rw [kronecker_one_left_pow, kro_smul_right₂]
end alg

section rexp
variable {A : Type} [CommRing A] [Algebra ℤ_[p] A] {n n' : ℕ}
theorem rexp_kro_one_add_one_kro (hE : T.NilpotentExpLaws p) {N : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)} {N' : Matrix (Fin n') (Fin n') (BmaxPlusWithCoefficients p A)}
    (hN : IsNilpotent N) (hN' : IsNilpotent N') (g : Γ p) :
    rexp (reindexedKronecker₂ N 1 + reindexedKronecker₂ 1 N') g = reindexedKronecker₂ (rexp N g) (rexp N' g) := by
  have h1 : IsNilpotent (logKummerCocycle A g • N) := hN.smul _
  have h2 : IsNilpotent (logKummerCocycle A g • N') := hN'.smul _
  rw [rexp, rexp, rexp, smul_add, ← kro_smul_left₂, ← kro_smul_right₂,
    hE.add _ _ _ _ (fun i => (hE.facB A i).1) (nil_l h1) (nil_r h2) (comm_lr _ _), nexp_kro_one_right hE h1, nexp_kro_one_left hE h2,
    kronecker_mul_kronecker₃, Matrix.mul_one, Matrix.one_mul]
end rexp

section smd
variable {A : Type} [CommRing A] [Algebra ℤ_[p] A]
theorem smallDeRham_add {κ m : ℕ} {y z : BdRPlusWithCoefficients p A} (hy : IsSmallInDeRham p A κ m y) (hz : IsSmallInDeRham p A κ m z) : IsSmallInDeRham p A κ m (y + z) := by
  obtain ⟨r, d, rfl⟩ := hy; obtain ⟨r', d', rfl⟩ := hz
  exact ⟨r + r', d + d', by rw [map_add]; ring⟩

theorem smallDeRham_mul {κ m : ℕ} {y z : BdRPlusWithCoefficients p A} (hy : IsSmallInDeRham p A κ m y) (hz : IsSmallInDeRham p A κ m z) : IsSmallInDeRham p A κ m (y * z) := by
  obtain ⟨r, d, rfl⟩ := hy; obtain ⟨r', d', rfl⟩ := hz
  refine ⟨r * (p : AinfWithCoefficients p A) ^ m * r', d * (p : BdRPlusWithCoefficients p A) ^ m * coeffAinfToBdRPlus p A r' + (p : BdRPlusWithCoefficients p A) ^ m * coeffAinfToBdRPlus p A r * d' +
    xiD p A ^ κ * d * d', ?_⟩
  rw [map_mul, map_mul, map_pow, map_natCast]; ring

theorem smD_mul_of_pow_mul {κ m c : ℕ} {y z : BdRPlusWithCoefficients p A} (hy : IsSmallInDeRham p A κ (m + c) y) (hz : IsSmallInDeRham p A κ 0 ((p : BdRPlusWithCoefficients p A) ^ c * z)) :
    IsSmallInDeRham p A κ m (y * z) := by
  obtain ⟨r, d, rfl⟩ := hy; obtain ⟨r', d', e⟩ := hz
  refine ⟨r * r', (p : BdRPlusWithCoefficients p A) ^ m * coeffAinfToBdRPlus p A r * d' + d * z, ?_⟩
  have : (p : BdRPlusWithCoefficients p A) ^ (m + c) * coeffAinfToBdRPlus p A r * z = (p : BdRPlusWithCoefficients p A) ^ m * coeffAinfToBdRPlus p A r * ((p : BdRPlusWithCoefficients p A) ^ c * z) := by ring
  rw [add_mul, this, e, map_mul]; ring

theorem smD_pow_mul_of_le {κ c c' : ℕ} {z : BdRPlusWithCoefficients p A} (h : c ≤ c') (hz : IsSmallInDeRham p A κ 0 ((p : BdRPlusWithCoefficients p A) ^ c * z)) :
    IsSmallInDeRham p A κ 0 ((p : BdRPlusWithCoefficients p A) ^ c' * z) := by
  obtain ⟨r, d, e⟩ := hz
  refine ⟨(p : AinfWithCoefficients p A) ^ (c' - c) * r, (p : BdRPlusWithCoefficients p A) ^ (c' - c) * d, ?_⟩
  have : (p : BdRPlusWithCoefficients p A) ^ c' * z = (p : BdRPlusWithCoefficients p A) ^ (c' - c) * ((p : BdRPlusWithCoefficients p A) ^ c * z) := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel h]
  rw [this, e, map_mul, map_pow, map_natCast]; ring

theorem bdd_mat (hA : Coef p A) {n : ℕ} (κ : ℕ) (M : Matrix (Fin n) (Fin n) (BdRPlusWithCoefficients p A)) :
    ∃ c, ∀ i j, IsSmallInDeRham p A κ 0 ((p : BdRPlusWithCoefficients p A) ^ c * M i j) := by
  choose c hc using fun i j => (PadicHodge.drs A hA).bdd κ (M i j)
  refine ⟨∑ i, ∑ j, c i j, fun i j => smD_pow_mul_of_le ?_ (hc i j)⟩
  exact (Finset.single_le_sum (f := fun j => c i j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, c i j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
end smd
end
end MatrixEntryDenominatorBounds
end SemistableCompatibility
end
section

open scoped Matrix Kronecker
open Matrix PadicHodge BreuilKisin

namespace SemistableCompatibility
namespace TensorProductAttached
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open KroneckerProductRank TensorFactorSwap TensorProductOfData MatrixEntryDenominatorBounds

def kroneckerRep₂ {A : Type} [CommRing A] {n n' : ℕ} (ρ₁ : Γ p → GL (Fin n) A) (ρ₂ : Γ p → GL (Fin n') A) :
    Γ p → GL (Fin (n * n')) A := fun g => kroneckerUnit (ρ₁ g) (ρ₂ g)

section gal
variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {n n' : ℕ} {A : Type} [CommRing A] [Algebra ℤ_[p] A]
  {lam : Sg E → Fin n → ℕ} {lam' : Sg E → Fin n' → ℕ} {o : OE E →ₐ[ℤ_[p]] A}

theorem galN_tensor (hE : T.NilpotentExpLaws p) (hA : Coef p A) {δ₁ : Dat lam o} {δ₂ : Dat lam' o}
    {N : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)} {N' : Matrix (Fin n') (Fin n') (BmaxPlusWithCoefficients p A)} {H₁ H₂ : Subgroup (Γ p)}
    {ρ₁ : Γ p → GL (Fin n) A} {ρ₂ : Γ p → GL (Fin n') A} (g1 : GalN δ₁ N H₁ ρ₁) (g2 : GalN δ₂ N' H₂ ρ₂) :
    GalN (tensorDatum hA δ₁ δ₂) (reindexedKronecker₂ N 1 + reindexedKronecker₂ 1 N') (H₁ ⊓ H₂) (kroneckerRep₂ ρ₁ ρ₂) where
  mon := isMon_kronecker_sum δ₁ δ₂ _ N N' rfl g1.mon g2.mon
  op := by rw [Subgroup.coe_inf]; exact g1.op.inter g2.op
  hom a ha b hb := Units.ext (by
    show reindexedKronecker₂ (ρ₁ (a * b)).val (ρ₂ (a * b)).val = reindexedKronecker₂ (ρ₁ a).val (ρ₂ a).val * reindexedKronecker₂ (ρ₁ b).val (ρ₂ b).val
    rw [g1.hom a ha.1 b hb.1, g2.hom a ha.2 b hb.2, Units.val_mul, Units.val_mul, kronecker_mul_kronecker₃])
  one g hg i j := by
    show (p : A) ∣ (reindexedKronecker₂ (ρ₁ g).val (ρ₂ g).val - 1) i j
    rw [kronecker_sub_one, Matrix.add_apply, kro_apply_finProdFinEquiv, kro_apply_finProdFinEquiv]
    exact dvd_add (dvd_mul_of_dvd_left (g1.one g hg.1 _ _) _) (dvd_mul_of_dvd_right (g2.one g hg.2 _ _) _)
  cont k := by
    obtain ⟨U₁, o₁, h₁⟩ := g1.cont k
    obtain ⟨U₂, o₂, h₂⟩ := g2.cont k
    refine ⟨U₁ ⊓ U₂, by rw [Subgroup.coe_inf]; exact o₁.inter o₂, fun g hg hgH i j => ?_⟩
    show (p : A) ^ k ∣ (reindexedKronecker₂ (ρ₁ g).val (ρ₂ g).val - 1) i j
    rw [kronecker_sub_one, Matrix.add_apply, kro_apply_finProdFinEquiv, kro_apply_finProdFinEquiv]
    exact dvd_add (dvd_mul_of_dvd_left (h₁ g hg.1 hgH.1 _ _) _) (dvd_mul_of_dvd_right (h₂ g hg.2 hgH.2 _ _) _)
  inv g hg := by
    show (reindexedKronecker₂ (ρ₁ g).val (ρ₂ g).val).map (aB A) * (reindexedKronecker₂ δ₁.P δ₂.P).map (gB A g) =
      reindexedKronecker₂ δ₁.P δ₂.P * rexp (reindexedKronecker₂ N 1 + reindexedKronecker₂ 1 N') g
    rw [kronecker_map, kronecker_map, kronecker_mul_kronecker₃, g1.inv g hg.1, g2.inv g hg.2, rexp_kro_one_add_one_kro hE g1.mon.nil g2.mon.nil, kronecker_mul_kronecker₃]
  fixN g hg := by
    rw [Matrix.map_add _ (map_add _), kronecker_map, kronecker_map, g1.fixN g hg.1, g2.fixN g hg.2,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_one _ (map_zero _) (map_one _)]
  fixγ g hg := by
    obtain ⟨ι, hι⟩ := iota_hom hA
    have t1 := g1.fixγ g hg.1
    have t2 := g2.fixγ g hg.2
    rw [← hι] at t1 t2 ⊢
    show (rexp (reindexedKronecker₂ N 1 + reindexedKronecker₂ 1 N') g).map ι * (reindexedKronecker₂ δ₁.γ.val δ₂.γ.val).map (gD A g) = reindexedKronecker₂ δ₁.γ.val δ₂.γ.val
    rw [rexp_kro_one_add_one_kro hE g1.mon.nil g2.mon.nil, kronecker_map, kronecker_map, kronecker_mul_kronecker₃, t1, t2]
  fixE g hg := g1.fixE g hg.1
end gal

section att
variable {A : Type} [CommRing A] [Algebra ℤ_[p] A]
theorem smD_of_add {κ m c : ℕ} {y : BdRPlusWithCoefficients p A} (hy : IsSmallInDeRham p A κ (m + c) y) : IsSmallInDeRham p A κ m y := by
  obtain ⟨r, d, rfl⟩ := hy
  exact ⟨(p : AinfWithCoefficients p A) ^ c * r, d, by rw [map_mul, map_pow, map_natCast]; ring⟩

theorem kro_sub_kro {n n' : ℕ} (a a₀ : Matrix (Fin n) (Fin n) (BdRPlusWithCoefficients p A)) (b b₀ : Matrix (Fin n') (Fin n') (BdRPlusWithCoefficients p A)) :
    reindexedKronecker₂ a b - reindexedKronecker₂ a₀ b₀ = reindexedKronecker₂ (a - a₀) (b - b₀) + reindexedKronecker₂ (a - a₀) b₀ + reindexedKronecker₂ a₀ (b - b₀) := by
  ext i j; simp only [kro_apply_finProdFinEquiv, Matrix.sub_apply, Matrix.add_apply]; ring

def kroneckerLocalRep {n n' : ℕ} (σ : LRep p n) (ρ : LRep p n') : LRep p (n * n') := fun g => kroneckerUnit (σ g) (ρ g)

theorem toL_kroneckerRep_val {E : PadicCoeffField p} {n n' : ℕ} (ρ₁ : Γ p → GL (Fin n) (OE E)) (ρ₂ : Γ p → GL (Fin n') (OE E)) (g : Γ p) :
    (toL (kroneckerRep₂ ρ₁ ρ₂) g).val = reindexedKronecker₂ (toL ρ₁ g).val (toL ρ₂ g).val := by
  ext i j; simp [toL, kroneckerRep₂, kroU_val_eq_kro, kro_apply_finProdFinEquiv]

theorem attached_tensor_product (hAN : T.AttachedDatumLaws p) (hR : T.OrbitConnectedBasicLaws p) (hR2 : T.OrbitConnectedTensorTwistLaws p) (hE : T.NilpotentExpLaws p) (E E' : PadicCoeffField p)
    [FiniteDimensional ℚ_[p] E] (h : E ≤ E') (n n' : ℕ) (lam : Sg E → Fin n → ℕ) (lam' : Sg E → Fin n' → ℕ)
    (δ : Dat lam (inc h)) (δ' : Dat lam' (inc h)) (d : Dat (tensorProductWeights₂ lam lam') (inc h))
    (N : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E'))) (N' : Matrix (Fin n') (Fin n') (BmaxPlusWithCoefficients p (OE E')))
    (J : Matrix (Fin n) (Fin n) ℤ) (J' : Matrix (Fin n') (Fin n') ℤ) (ρ : LRep p n) (ρ' : LRep p n')
    (τ : LRep p (n * n')) (hE' : FiniteDimensional ℚ_[p] E') (hA0 : d.A0.val = reindexedKronecker₂ δ.A0.val δ'.A0.val)
    (hγ : d.γ.val = reindexedKronecker₂ δ.γ.val δ'.γ.val) (tN : TyN J N) (tN' : TyN J' N') (a1 : IsAttachedWithMonodromy J δ N ρ)
    (a2 : IsAttachedWithMonodromy J' δ' N' ρ') (hτ : IsTensorOn Set.univ ρ ρ' τ) :
    IsAttachedWithMonodromy (reindexedKronecker₂ J 1 + reindexedKronecker₂ 1 J') d (reindexedKronecker₂ N 1 + reindexedKronecker₂ 1 N') τ := by
  have := hE'
  have hA : Coef p (OE E') := integers_isCoefficientRing E'
  intro κ m
  obtain ⟨c, hc⟩ := bdd_mat hA κ δ.γ.val
  obtain ⟨c', hc'⟩ := bdd_mat hA κ δ'.γ.val
  obtain ⟨δ₁, H₁, ρ₁, e1, s1, g1, r1⟩ := a1 κ (m + c')
  obtain ⟨δ₂, H₂, ρ₂, e2, s2, g2, r2⟩ := a2 κ (m + c)
  refine ⟨tensorDatum hA δ₁ δ₂, H₁ ⊓ H₂, kroneckerRep₂ ρ₁ ρ₂, Units.ext ?_, fun i j => ?_, galN_tensor hE hA g1 g2, ?_⟩
  · show reindexedKronecker₂ δ₁.A0.val δ₂.A0.val = d.A0.val
    rw [hA0, e1, e2]
  · show IsSmallInDeRham p _ κ m ((reindexedKronecker₂ δ₁.γ.val δ₂.γ.val - d.γ.val) i j)
    rw [hγ, kro_sub_kro, Matrix.add_apply, Matrix.add_apply, kro_apply_finProdFinEquiv, kro_apply_finProdFinEquiv, kro_apply_finProdFinEquiv]
    refine smallDeRham_add (smallDeRham_add (smallDeRham_mul (smD_of_add (s1 _ _)) (smD_of_add (s2 _ _))) (smD_mul_of_pow_mul (s1 _ _) (hc' _ _))) ?_
    rw [mul_comm]; exact smD_mul_of_pow_mul (s2 _ _) (hc _ _)
  · obtain ⟨H', sH', tH', iH', -⟩ := hAN.real E E' h n' lam' δ' N' J' ρ' hE' tN' a2
    have ga1 : IsAttachedWithMonodromy J δ₁ N (toL ρ₁) := hAN.gal E E' h n lam δ₁ N J H₁ ρ₁ g1
    obtain ⟨H'', sH'', tH'', iH'', -⟩ := hAN.real E E' h n lam δ₁ N J (toL ρ₁) hE' tN ga1
    have s1' := hR.tens n n' J J' H' ρ (toL ρ₁) ρ' τ (kroneckerLocalRep (toL ρ₁) ρ') sH' iH' tH' hτ (fun g _ => rfl) r1
    have s2' := hR2.tens n n' J J' H'' (toL ρ₁) ρ' (toL ρ₂) (kroneckerLocalRep (toL ρ₁) ρ') (toL (kroneckerRep₂ ρ₁ ρ₂)) sH'' iH'' tH''
      (fun g _ => rfl) (fun g _ => toL_kroneckerRep_val ρ₁ ρ₂ g) r2
    exact s1'.trans s2'
end att

theorem tensorLaw_of_attachedDatumLaws (hAN : T.AttachedDatumLaws p) (hR : T.OrbitConnectedBasicLaws p) (hR2 : T.OrbitConnectedTensorTwistLaws p) (hE : T.NilpotentExpLaws p) : T.DatumTensorProducts p :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ δ δ' hA => ⟨tensorDatum hA δ δ', rfl, rfl⟩,
    fun _ _ _ _ _ _ _ _ _ _ δ δ' d N N' hd h h' => isMon_kronecker_sum δ δ' d N N' hd h h',
    fun E E' _ h n n' lam lam' δ δ' d N N' J J' ρ ρ' τ hE' hA0 hγ tN tN' a1 a2 hτ =>
      attached_tensor_product hAN hR hR2 hE E E' h n n' lam lam' δ δ' d N N' J J' ρ ρ' τ hE' hA0 hγ tN tN' a1 a2 hτ⟩
end
end TensorProductAttached
end SemistableCompatibility
end
section

open scoped Matrix
open Matrix PadicHodge BreuilKisin

namespace SemistableCompatibility
namespace DatumConjugationType
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open TensorFactorSwap CopiesMonodromyType

section fix
variable {A : Type} [CommRing A] [Algebra ℤ_[p] A]
theorem phi_aB (a : A) : fB A (aB (p := p) A a) = aB A a := by
  simp [aB, Mor.morphism_map_toBmax, Mor.morphism_map_coeff, mφ]

theorem sig_aB (g : Γ p) (a : A) : gB A g (aB (p := p) A a) = aB A a := by
  simp [aB, Mor.morphism_map_toBmax, Mor.morphism_map_coeff, mσ]

theorem map_comp {A' A'' : Type} [CommRing A'] [Algebra ℤ_[p] A'] [CommRing A''] [Algebra ℤ_[p] A'']
    {n m : ℕ} (x : A →ₐ[ℤ_[p]] A') (y : A' →ₐ[ℤ_[p]] A'') (M : Matrix (Fin n) (Fin m) (BmaxPlusWithCoefficients p A)) :
    (M.map (mx x).B).map (mx y).B = M.map (mx (y.comp x)).B := by
  rw [Matrix.map_map]; congr 1; funext z; exact mx_B_mx_B_eq_comp x y z

theorem map_comp_D {A' A'' : Type} [CommRing A'] [Algebra ℤ_[p] A'] [CommRing A''] [Algebra ℤ_[p] A'']
    {n : ℕ} (x : A →ₐ[ℤ_[p]] A') (y : A' →ₐ[ℤ_[p]] A'') (M : Matrix (Fin n) (Fin n) (BdRPlusWithCoefficients p A)) :
    (M.map (xD x)).map (xD y) = M.map (xD (y.comp x)) := by
  rw [Matrix.map_map]; congr 1; funext z; exact xD_xD_eq_comp x y z

theorem map_phi {A' : Type} [CommRing A'] [Algebra ℤ_[p] A'] {n : ℕ} (x : A →ₐ[ℤ_[p]] A')
    (M : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)) : (M.map (fB A)).map (mx x).B = (M.map (mx x).B).map (fB A') := by
  rw [Matrix.map_map, Matrix.map_map]; congr 1; funext z; exact coeffMap_frobenius_comm x z

theorem isFixedByOpenSubgroup_map {A' : Type} [CommRing A'] [Algebra ℤ_[p] A'] {n : ℕ} (x : A →ₐ[ℤ_[p]] A')
    {M : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)} (h : IsFixedByOpenSubgroup M) : IsFixedByOpenSubgroup (M.map (mx x).B) := by
  obtain ⟨H, hH, hg⟩ := h
  refine ⟨H, hH, fun g hgH => ?_⟩
  rw [Matrix.map_map]
  conv_rhs => rw [← hg g hgH]
  rw [Matrix.map_map]; congr 1; funext z; exact sig_x x g z

theorem isFixedByOpenSubgroup_linearPath {n : ℕ} (s : A) {M : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)} (h : IsFixedByOpenSubgroup M) :
    IsFixedByOpenSubgroup (1 + aB (p := p) A s • (M - 1)) := by
  obtain ⟨H, hH, hg⟩ := h
  refine ⟨H, hH, fun g hgH => ?_⟩
  conv_rhs => rw [← hg g hgH]
  ext i j
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, map_add,
    map_mul, map_sub, sig_aB, Matrix.one_apply]
  split_ifs <;> simp

theorem path_phi {n : ℕ} (s : A) (M A0 : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)) (h : M * A0 = A0 * M.map (fB A)) :
    (1 + aB (p := p) A s • (M - 1)) * A0 = A0 * (1 + aB (p := p) A s • (M - 1)).map (fB A) := by
  have e : (1 + aB (p := p) A s • (M - 1)).map (fB A) = 1 + aB (p := p) A s • (M.map (fB A) - 1) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, map_add,
      map_mul, map_sub, phi_aB, Matrix.one_apply]
    split_ifs <;> simp
  rw [e, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.sub_mul, Matrix.mul_sub, h, Matrix.one_mul, Matrix.mul_one]
end fix

section conj
variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {n : ℕ} {lam : Sg E → Fin n → ℕ}
  {A : Type} [CommRing A] [Algebra ℤ_[p] A] {o : OE E →ₐ[ℤ_[p]] A}

theorem conj_pow (u : GL (Fin n) (BmaxPlusWithCoefficients p A)) (X : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)) (k : ℕ) :
    (u.val * X * u⁻¹.val) ^ k = u.val * X ^ k * u⁻¹.val := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc u⁻¹.val u.val, Units.inv_mul, Matrix.one_mul]

theorem mon_conj {δ : Dat lam o} {N' : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)} (u : GL (Fin n) (BmaxPlusWithCoefficients p A))
    (hu : u.val * δ.A0.val = δ.A0.val * u.val.map (fB A)) (hs : IsFixedByOpenSubgroup u.val) (hm : IsMon δ N') :
    IsMon δ (u.val * N' * u⁻¹.val) := by
  obtain ⟨k, hk⟩ := hm.nil
  refine ⟨⟨k, by rw [conj_pow, hk]; simp⟩, isSmoothMatrix_of_isFixedByOpenSubgroup (isFixedByOpenSubgroup_mul (isFixedByOpenSubgroup_mul hs (fixedByOpenSubgroup_of_smooth hm.sm)) (isFixedByOpenSubgroup_inv u hs)), ?_⟩
  have hφ : u.val.map (fB A) * u⁻¹.val.map (fB A) = 1 := by rw [← Matrix.map_mul, Units.mul_inv]; simp
  have hi : u⁻¹.val * δ.A0.val = δ.A0.val * u⁻¹.val.map (fB A) := by
    calc u⁻¹.val * δ.A0.val = u⁻¹.val * δ.A0.val * (u.val.map (fB A) * u⁻¹.val.map (fB A)) := by
          rw [hφ, Matrix.mul_one]
      _ = u⁻¹.val * (u.val * δ.A0.val) * u⁻¹.val.map (fB A) := by
          rw [hu]; simp only [Matrix.mul_assoc]
      _ = δ.A0.val * u⁻¹.val.map (fB A) := by rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  rw [Matrix.mul_assoc, hi, ← Matrix.mul_assoc, Matrix.mul_assoc u.val, hm.rel, Matrix.mul_smul,
    Matrix.smul_mul, ← Matrix.mul_assoc, hu, Matrix.map_mul, Matrix.map_mul]
  simp only [Matrix.mul_assoc]

theorem monodromyType_conj_unit {J : Matrix (Fin n) (Fin n) ℤ} {N' : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)} (u : GL (Fin n) (BmaxPlusWithCoefficients p A))
    (ht : TyN J N') : TyN J (u.val * N' * u⁻¹.val) := by
  obtain ⟨v, hv⟩ := ht
  refine ⟨u * v, ?_⟩
  rw [Units.val_mul, Matrix.mul_assoc, ← Matrix.mul_assoc u⁻¹.val, Units.inv_mul, Matrix.one_mul,
    Matrix.mul_assoc, hv, ← Matrix.mul_assoc]

def reDat {o' : OE E →ₐ[ℤ_[p]] A} (e : o = o') (δ : Dat lam o) : Dat lam o' where
  P := δ.P
  Q := δ.Q
  c := δ.c
  PQ := δ.PQ
  A0 := δ.A0
  phi := δ.phi
  sm := δ.sm
  γ := δ.γ
  M := δ.M
  lat := by subst e; exact δ.lat
end conj
end
end DatumConjugationType
end SemistableCompatibility
end
section

open scoped Matrix
open Matrix PadicHodge BreuilKisin

namespace SemistableCompatibility
namespace PathFamilyStep
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open TensorFactorSwap PathDeterminantUnits DatumConjugationType CopiesMonodromyType RootsScalingFieldAdjunction

section maps
variable {A A' : Type} [CommRing A] [Algebra ℤ_[p] A] [CommRing A'] [Algebra ℤ_[p] A'] {n : ℕ}
theorem path_map (y : A →ₐ[ℤ_[p]] A') (s : A) (M : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)) :
    (1 + aB (p := p) A s • (M - 1)).map (mx y).B = 1 + aB (p := p) A' (y s) • (M.map (mx y).B - 1) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, map_add,
    map_mul, map_sub, BreuilKisin.DeformedFamilies.baseChange_coefficient, Matrix.one_apply]
  split_ifs <;> simp

theorem inv_map_of {T R R' : Type} [CommRing T] [CommRing R] [CommRing R'] (u : GL (Fin n) R) (w : GL (Fin n) R')
    (f : R →+* T) (f' : R' →+* T) (h : u.val.map f = w.val.map f') : u⁻¹.val.map f = w⁻¹.val.map f' := by
  have hw : w.val.map f' * w⁻¹.val.map f' = 1 := by rw [← Matrix.map_mul, Units.mul_inv]; simp
  calc u⁻¹.val.map f = u⁻¹.val.map f * (w.val.map f' * w⁻¹.val.map f') := by rw [hw, Matrix.mul_one]
    _ = (u⁻¹.val * u.val).map f * w⁻¹.val.map f' := by rw [← h, Matrix.map_mul, Matrix.mul_assoc]
    _ = w⁻¹.val.map f' := by rw [Units.inv_mul]; simp
theorem inv_map_one {T R : Type} [CommRing T] [CommRing R] (u : GL (Fin n) R) (f : R →+* T)
    (h : u.val.map f = 1) : u⁻¹.val.map f = 1 := by
  calc u⁻¹.val.map f = u⁻¹.val.map f * u.val.map f := by rw [h, Matrix.mul_one]
    _ = 1 := by rw [← Matrix.map_mul, Units.inv_mul]; simp
end maps

section datAt
variable {E F₂ : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {n : ℕ} {lam : Sg E → Fin n → ℕ} {A : Type} [CommRing A]
  [Algebra ℤ_[p] A]
def datAt (hE : E ≤ F₂) (S : Dom F₂ A) (hA₂ : Coef p (OE F₂)) (δ₂ : Dat lam (inc hE)) (x : S.X) :
    Dat lam (inc (hE.trans (S.le x))) :=
  haveI := S.fin x
  reDat (AlgHom.ext fun _ => rfl) (δ₂.map PadicHodge.nat hA₂ (integers_isCoefficientRing (S.fld x)) (inc (S.le x)))

theorem over_inclusion_datAt (hE : E ≤ F₂) (S : Dom F₂ A) (hA₂ : Coef p (OE F₂)) (δ₂ : Dat lam (inc hE)) (x : S.X) :
    Over (inc (S.le x)) δ₂ (datAt hE S hA₂ δ₂ x) := ⟨rfl, rfl, rfl⟩

theorem over_point_datAt (hE : E ≤ F₂) (S : Dom F₂ A) (hA₂ : Coef p (OE F₂)) (δ₂ : Dat lam (inc hE)) (x : S.X) :
    Over (S.pt x) (δ₂.map PadicHodge.nat hA₂ S.coef S.o) (datAt hE S hA₂ δ₂ x) := by
  refine ⟨?_, ?_, ?_⟩
  · show δ₂.P.map _ = (δ₂.P.map _).map _
    rw [map_comp, S.pt_o]
  · show δ₂.A0.val.map _ = (δ₂.A0.val.map _).map _
    rw [map_comp, S.pt_o]
  · show δ₂.γ.val.map _ = (δ₂.γ.val.map _).map _
    rw [map_comp_D, S.pt_o]
end datAt


section pts
variable {F₂ L : PadicCoeffField p} {A : Type} [CommRing A] [Algebra ℤ_[p] A] {n : ℕ}
theorem linearPath_at_point_zero (o : OE F₂ →ₐ[ℤ_[p]] A) (π : A →ₐ[ℤ_[p]] OE L) (le : F₂ ≤ L) (hπ : π.comp o = inc le) (s : A)
    (hs : π s = 0) (c₂ : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE F₂))) (N₂' : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE F₂)))
    (cs : GL (Fin n) (BmaxPlusWithCoefficients p A)) (hcsv : cs.val = 1 + aB (p := p) A s • (c₂.map (mx o).B - 1)) :
    (cs.val * N₂'.map (mx o).B * cs⁻¹.val).map (mx π).B = N₂'.map (mx (inc le)).B := by
  have c0 : cs.val.map (mx π).B = 1 := by
    rw [hcsv, path_map, hs, map_zero, zero_smul, add_zero]
  rw [Matrix.map_mul, Matrix.map_mul, c0, inv_map_one _ _ c0, Matrix.one_mul, Matrix.mul_one, map_comp, hπ]

theorem linearPath_at_point_one (o : OE F₂ →ₐ[ℤ_[p]] A) (π : A →ₐ[ℤ_[p]] OE L) (le : F₂ ≤ L) (hπ : π.comp o = inc le) (s : A)
    (hs : π s = 1) (c₂ : GL (Fin n) (BmaxPlusWithCoefficients p (OE F₂))) (N₂ N₂' : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE F₂)))
    (hN : N₂ = c₂.val * N₂' * c₂⁻¹.val)
    (cs : GL (Fin n) (BmaxPlusWithCoefficients p A)) (hcsv : cs.val = 1 + aB (p := p) A s • (c₂.val.map (mx o).B - 1)) :
    (cs.val * N₂'.map (mx o).B * cs⁻¹.val).map (mx π).B = N₂.map (mx (inc le)).B := by
  have c1 : cs.val.map (mx π).B = c₂.val.map (mx (inc le)).B := by
    rw [hcsv, path_map, hs, map_one, one_smul, add_sub_cancel, map_comp, hπ]
  have c1' := inv_map_of _ _ _ _ c1
  rw [Matrix.map_mul, Matrix.map_mul, c1, c1', map_comp, hπ, hN, Matrix.map_mul, Matrix.map_mul]
end pts

section move
theorem famStep (hAN : T.AttachedDatumLaws p) (hMo : T.MonodromyTypeBasicLaws p) (E F₂ : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (hE : E ≤ F₂)
    (fd₂ : FiniteDimensional ℚ_[p] F₂) (n : ℕ) (lam : Sg E → Fin n → ℕ) (δ₂ : Dat lam (inc hE))
    (N₂ N₂' : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE F₂))) (J : Matrix (Fin n) (Fin n) ℤ) (ρ : LRep p n)
    (A : Type) [CommRing A] [Algebra ℤ_[p] A] (S : Dom F₂ A) (c₂ : GL (Fin n) (BmaxPlusWithCoefficients p (OE F₂)))
    (hc₂A : c₂.val * δ₂.A0.val = δ₂.A0.val * c₂.val.map (fB _)) (hs₂ : IsFixedByOpenSubgroup c₂.val)
    (hN₂ : N₂ = c₂.val * N₂' * c₂⁻¹.val)
    (hu' : IsUnit (1 + aB (p := p) A S.s • (c₂.val.map (mx S.o).B - 1)).det)
    (hm₂' : IsMon δ₂ N₂') (ht₂' : TyN J N₂') (hm₂ : IsMon δ₂ N₂) (ht₂ : TyN J N₂) (a2 : IsAttachedWithMonodromy J δ₂ N₂' ρ) :
    IsAttachedWithMonodromy J δ₂ N₂ ρ := by
  have hA₂ : Coef p (OE F₂) := integers_isCoefficientRing F₂
  obtain ⟨cs, hcsv⟩ : ∃ cs : GL (Fin n) (BmaxPlusWithCoefficients p A), cs.val = 1 + aB (p := p) A S.s • (c₂.val.map (mx S.o).B - 1) :=
    ⟨((Matrix.isUnit_iff_isUnit_det _).2 hu').unit, rfl⟩
  have hcA : c₂.val.map (mx S.o).B * (δ₂.A0.val.map (mx S.o).B) =
      (δ₂.A0.val.map (mx S.o).B) * (c₂.val.map (mx S.o).B).map (fB A) := by
    rw [← Matrix.map_mul, hc₂A, Matrix.map_mul, map_phi]
  have hu1 := path_phi S.s _ _ hcA
  rw [← hcsv] at hu1
  have hsA : IsFixedByOpenSubgroup cs.val := by rw [hcsv]; exact isFixedByOpenSubgroup_linearPath S.s (isFixedByOpenSubgroup_map _ hs₂)
  have hmA' : IsMon (δ₂.map PadicHodge.nat hA₂ S.coef S.o) (N₂'.map (mx S.o).B) :=
    hMo.map E n lam _ _ (inc hE) (S.o.comp (inc hE)) S.o δ₂ _ _ rfl hm₂'
  have htA' := hMo.tymap n _ _ S.o J _ ht₂'
  have hmA := mon_conj (δ := δ₂.map PadicHodge.nat hA₂ S.coef S.o) cs hu1 hsA hmA'
  have htA := monodromyType_conj_unit cs htA'
  have hfam := hAN.fam E n lam A (resDom hE S) (δ₂.map PadicHodge.nat hA₂ S.coef S.o) _ J S.x0 S.x1
    (datAt hE S hA₂ δ₂ S.x0) (datAt hE S hA₂ δ₂ S.x1) hmA htA (over_point_datAt hE S hA₂ δ₂ S.x0) (over_point_datAt hE S hA₂ δ₂ S.x1) ρ
  have a0 := (hAN.ext E F₂ (S.fld S.x0) hE (S.le S.x0) n lam δ₂ (datAt hE S hA₂ δ₂ S.x0) _ J
    (S.fin S.x0) hm₂' ht₂' (over_inclusion_datAt hE S hA₂ δ₂ S.x0) ρ).1 a2
  refine (hAN.ext E F₂ (S.fld S.x1) hE (S.le S.x1) n lam δ₂ (datAt hE S hA₂ δ₂ S.x1) _ J
    (S.fin S.x1) hm₂ ht₂ (over_inclusion_datAt hE S hA₂ δ₂ S.x1) ρ).2 ?_
  have e0 := linearPath_at_point_zero S.o (S.pt S.x0) (S.le S.x0) (S.pt_o S.x0) S.s S.s0 c₂.val N₂' cs hcsv
  have e1 := linearPath_at_point_one S.o (S.pt S.x1) (S.le S.x1) (S.pt_o S.x1) S.s S.s1 c₂ _ _ hN₂ cs hcsv
  rw [← e1]
  exact hfam (by rw [e0]; exact a0)
end move
end
end PathFamilyStep
end SemistableCompatibility
end
section

open scoped Matrix
open Matrix PadicHodge BreuilKisin

namespace SemistableCompatibility
namespace MonodromyIsomorphismTransport
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open TensorFactorSwap PathDeterminantUnits DatumConjugationType PathFamilyStep CopiesMonodromyType

theorem c2_ex {A A' : Type} [CommRing A] [Algebra ℤ_[p] A] [CommRing A'] [Algebra ℤ_[p] A'] {n : ℕ}
    (x : A →ₐ[ℤ_[p]] A') (c : GL (Fin n) (BmaxPlusWithCoefficients p A)) :
    ∃ c₂ : GL (Fin n) (BmaxPlusWithCoefficients p A'), c₂.val = c.val.map (mx x).B ∧ c₂⁻¹.val = c⁻¹.val.map (mx x).B :=
  ⟨Matrix.GeneralLinearGroup.map (mx x).B c, rfl, by rw [← map_inv]; rfl⟩

theorem phi_map {A A' : Type} [CommRing A] [Algebra ℤ_[p] A] [CommRing A'] [Algebra ℤ_[p] A'] {n : ℕ}
    (x : A →ₐ[ℤ_[p]] A') (c A0 : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)) (h : c * A0 = A0 * c.map (fB A)) :
    c.map (mx x).B * A0.map (mx x).B = A0.map (mx x).B * (c.map (mx x).B).map (fB A') := by
  rw [← Matrix.map_mul, h, Matrix.map_mul, map_phi]

theorem ex_over {E E' F₂ : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] E']
    [FiniteDimensional ℚ_[p] F₂] (h : E ≤ E') (h₂ : E' ≤ F₂) {n : ℕ} {lam : Sg E → Fin n → ℕ}
    (δ : Dat lam (inc h)) : ∃ δ₂ : Dat lam (inc (h.trans h₂)), Over (inc h₂) δ δ₂ :=
  ⟨reDat (AlgHom.ext fun _ => rfl) (δ.map PadicHodge.nat (integers_isCoefficientRing E') (integers_isCoefficientRing F₂) (inc h₂)), rfl, rfl, rfl⟩

theorem conv_u {E' F₂ : PadicCoeffField p} (h₂ : E' ≤ F₂) {A : Type} [CommRing A] [Algebra ℤ_[p] A] (S : Dom F₂ A) {n : ℕ}
    (c : GL (Fin n) (BmaxPlusWithCoefficients p (OE E')))
    (hu : IsUnit (1 + aB (p := p) A S.s • (c.val.map (mx (S.o.comp (inc h₂))).B - 1)).det) :
    IsUnit (1 + aB (p := p) A S.s • ((c.val.map (mx (inc h₂)).B).map (mx S.o).B - 1)).det := by
  rwa [map_comp (inc h₂) S.o c.val]

theorem moveOne (hAN : T.AttachedDatumLaws p) (hMo : T.MonodromyTypeBasicLaws p) (E E' : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (h : E ≤ E') (n : ℕ)
    (lam : Sg E → Fin n → ℕ) (δ : Dat lam (inc h)) (N N' : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E')))
    (J : Matrix (Fin n) (Fin n) ℤ) (ρ : LRep p n) (hE' : FiniteDimensional ℚ_[p] E') (hm' : IsMon δ N')
    (ht' : TyN J N') (hiso : IsSmoothlyIsomorphicPhiN δ.A0.val N δ.A0.val N') (hat : IsAttachedWithMonodromy J δ N' ρ) : IsAttachedWithMonodromy J δ N ρ := by
  have := hE'
  obtain ⟨c, hcs, hc1, hc2⟩ := hiso
  have hN : N = c.val * N' * c⁻¹.val := by rw [hc2, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  have hm : IsMon δ N := hN ▸ mon_conj c hc1 (fixedByOpenSubgroup_of_smooth hcs) hm'
  have ht : TyN J N := hN ▸ monodromyType_conj_unit c ht'
  obtain ⟨F₂, h₂, fd₂, A, _, _, S, hu⟩ := ex_dom E' c δ.A0 hc1
  obtain ⟨δ₂, ov2⟩ := ex_over h h₂ δ
  have hm₂' := hMo.map E n lam _ _ (inc h) (inc (h.trans h₂)) (inc h₂) δ δ₂ N' ov2.2.1 hm'
  have hm₂ := hMo.map E n lam _ _ (inc h) (inc (h.trans h₂)) (inc h₂) δ δ₂ N ov2.2.1 hm
  have ht₂' := hMo.tymap n _ _ (inc h₂) J N' ht'
  have ht₂ := hMo.tymap n _ _ (inc h₂) J N ht
  obtain ⟨c₂, hc₂v, hc₂i⟩ := c2_ex (inc h₂) c
  have hc₂A : c₂.val * δ₂.A0.val = δ₂.A0.val * c₂.val.map (fB _) := by
    rw [ov2.2.1, hc₂v]; exact phi_map (inc h₂) c.val δ.A0.val hc1
  have hs₂ : IsFixedByOpenSubgroup c₂.val := by rw [hc₂v]; exact isFixedByOpenSubgroup_map _ (fixedByOpenSubgroup_of_smooth hcs)
  have hN₂ : N.map (mx (inc h₂)).B = c₂.val * N'.map (mx (inc h₂)).B * c₂⁻¹.val := by
    rw [hN, Matrix.map_mul, Matrix.map_mul, hc₂v, hc₂i]
  have hu' : IsUnit (1 + aB (p := p) A S.s • (c₂.val.map (mx S.o).B - 1)).det := by
    rw [hc₂v]; exact conv_u h₂ S c hu
  exact (hAN.ext E E' F₂ h h₂ n lam δ δ₂ N J fd₂ hm ht ov2 ρ).2
    (famStep hAN hMo E F₂ (h.trans h₂) fd₂ n lam δ₂ _ _ J ρ A S c₂ hc₂A hs₂ hN₂ hu' hm₂' ht₂' hm₂ ht₂
      ((hAN.ext E E' F₂ h h₂ n lam δ δ₂ N' J fd₂ hm' ht' ov2 ρ).1 hat))

theorem iso_symm {A : Type} [CommRing A] [Algebra ℤ_[p] A] {n : ℕ} {A0 N N' : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)}
    (h : IsSmoothlyIsomorphicPhiN A0 N A0 N') : IsSmoothlyIsomorphicPhiN A0 N' A0 N := by
  obtain ⟨c, hcs, hc1, hc2⟩ := h
  have hφ : c.val.map (fB A) * c⁻¹.val.map (fB A) = 1 := by rw [← Matrix.map_mul, Units.mul_inv]; simp
  refine ⟨c⁻¹, isSmoothMatrix_of_isFixedByOpenSubgroup (isFixedByOpenSubgroup_inv c (fixedByOpenSubgroup_of_smooth hcs)), ?_, ?_⟩
  · calc c⁻¹.val * A0 = c⁻¹.val * A0 * (c.val.map (fB A) * c⁻¹.val.map (fB A)) := by rw [hφ, Matrix.mul_one]
      _ = c⁻¹.val * (c.val * A0) * c⁻¹.val.map (fB A) := by rw [hc1]; simp only [Matrix.mul_assoc]
      _ = A0 * c⁻¹.val.map (fB A) := by rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  · calc c⁻¹.val * N = c⁻¹.val * (N * c.val) * c⁻¹.val := by
          simp only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
      _ = N' * c⁻¹.val := by rw [← hc2, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
end
end MonodromyIsomorphismTransport

open MonodromyIsomorphismTransport DatumConjugationType TensorFactorSwap

theorem tensorLaw_of_datum_laws {p : ℕ} [Fact p.Prime] (hAN : T.AttachedDatumLaws p) (hR : T.OrbitConnectedBasicLaws p) (hR2 : T.OrbitConnectedTensorTwistLaws p) (hE : T.NilpotentExpLaws p) :
    T.DatumTensorProducts p :=
  TensorProductAttached.tensorLaw_of_attachedDatumLaws hAN hR hR2 hE

theorem move {p : ℕ} [Fact p.Prime] (hAN : T.AttachedDatumLaws p) (hMo : T.MonodromyTypeBasicLaws p) : T.Move p := by
  intro E E' _ h n lam δ N N' J ρ hE' hm' ht' hiso
  obtain ⟨c, hcs, hc1, hc2⟩ := hiso
  have hN : N = c.val * N' * c⁻¹.val := by rw [hc2, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  have hm : IsMon δ N := hN ▸ mon_conj c hc1 (fixedByOpenSubgroup_of_smooth hcs) hm'
  have ht : TyN J N := hN ▸ monodromyType_conj_unit c ht'
  have hiso : IsSmoothlyIsomorphicPhiN δ.A0.val N δ.A0.val N' := ⟨c, hcs, hc1, hc2⟩
  exact ⟨moveOne hAN hMo E E' h n lam δ N' N J ρ hE' hm ht (iso_symm hiso),
    moveOne hAN hMo E E' h n lam δ N N' J ρ hE' hm' ht' hiso⟩

theorem swp {p : ℕ} [Fact p.Prime] : T.KroneckerSwaps p := TensorFactorSwap.tensor_swap_all
end SemistableCompatibility
end
