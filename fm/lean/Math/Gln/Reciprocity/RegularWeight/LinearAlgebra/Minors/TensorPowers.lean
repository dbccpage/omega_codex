import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.Defs
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Minors.RankFromMinors
section

open scoped Matrix

namespace SemistableCompatibility
namespace TensorMatrixDerivation

variable {F : Type} [CommRing F] {n : ℕ}

def tensorProdMatrix (i : ℕ) (A : Fin i → Matrix (Fin n) (Fin n) F) : Matrix (Fin i → Fin n) (Fin i → Fin n) F :=
  fun I J => ∏ k, A k (I k) (J k)

theorem tensorProdMatrix_mul (i : ℕ) (A B : Fin i → Matrix (Fin n) (Fin n) F) :
    tensorProdMatrix i A * tensorProdMatrix i B = tensorProdMatrix i (fun k => A k * B k) := by
  ext I L
  simp only [tensorProdMatrix, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [Finset.prod_mul_distrib]

theorem tpw_eq_tensorProdMatrix (i : ℕ) (P : Matrix (Fin n) (Fin n) F) : tpw i P = tensorProdMatrix i (fun _ => P) := rfl

theorem tensorPower_mul₅ (i : ℕ) (A B : Matrix (Fin n) (Fin n) F) : tpw i (A * B) = tpw i A * tpw i B := by
  rw [tpw_eq_tensorProdMatrix, tpw_eq_tensorProdMatrix, tpw_eq_tensorProdMatrix, tensorProdMatrix_mul]

theorem tensorPower_one_matrix (i : ℕ) : tpw i (1 : Matrix (Fin n) (Fin n) F) = 1 := by
  ext I J
  simp only [tpw, Matrix.one_apply]
  rw [Finset.prod_boole]
  congr 1
  simp only [Finset.mem_univ, true_implies]
  exact propext funext_iff.symm

theorem tensorDerivation_eq_sum (i : ℕ) (N : Matrix (Fin n) (Fin n) F) :
    tensorDerivation i N = ∑ k, tensorProdMatrix i (Function.update (fun _ => (1 : Matrix (Fin n) (Fin n) F)) k N) := by
  ext I J
  rw [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [tensorProdMatrix]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun k' hk' => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hk'), Matrix.one_apply]

theorem tpw_mul_tensorDerivation_of_intertwine (i : ℕ) (P N M : Matrix (Fin n) (Fin n) F) (h : P * N = M * P) :
    tpw i P * tensorDerivation i N = tensorDerivation i M * tpw i P := by
  rw [tensorDerivation_eq_sum, tensorDerivation_eq_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [tpw_eq_tensorProdMatrix, tensorProdMatrix_mul, tensorProdMatrix_mul]
  congr 1
  funext m
  by_cases hm : m = k
  · subst hm; simp [h]
  · simp [Function.update_of_ne hm]

end TensorMatrixDerivation
end SemistableCompatibility
end
section

open scoped Matrix

namespace SemistableCompatibility
namespace WedgeEquivariance

variable {F : Type} [CommRing F] {n : ℕ}

theorem wed_mulVec_apply (i : ℕ) (x : (Fin i → Fin n) → F) (v : Fin n → F) (I : Fin (i + 1) → Fin n) :
    (wedgeMatrix i x *ᵥ v) I = ∑ k : Fin (i + 1), (-1) ^ (k : ℕ) * v (I k) * x (I ∘ k.succAbove) := by
  simp only [Matrix.mulVec, dotProduct, wedgeMatrix, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [mul_ite, mul_zero, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, if_true]
  ring

theorem wed_tpw_mulVec_equivariant (i : ℕ) (P : Matrix (Fin n) (Fin n) F) (x : (Fin i → Fin n) → F) (v : Fin n → F) :
    wedgeMatrix i (tpw i P *ᵥ x) *ᵥ (P *ᵥ v) = tpw (i + 1) P *ᵥ (wedgeMatrix i x *ᵥ v) := by
  funext I
  rw [wed_mulVec_apply]
  rw [show (tpw (i + 1) P *ᵥ (wedgeMatrix i x *ᵥ v)) I = ∑ I', tpw (i + 1) P I I' * (wedgeMatrix i x *ᵥ v) I' from rfl]
  simp_rw [wed_mulVec_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← (Fin.insertNthEquiv (fun _ => Fin n) k).sum_comp, Fintype.sum_prod_type]
  have e1 : ∀ (a : Fin n) (J : Fin i → Fin n),
      tpw (i + 1) P I (Fin.insertNth k a J) = P (I k) a * tpw i P (I ∘ k.succAbove) J := by
    intro a J
    simp only [tpw]
    rw [Fin.prod_univ_succAbove _ k]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Function.comp]
  have e2 : ∀ (a : Fin n) (J : Fin i → Fin n),
      (Fin.insertNth k a J : Fin (i + 1) → Fin n) ∘ k.succAbove = J := by
    intro a J
    exact Fin.insertNth_comp_succAbove k a J
  have e3 : ∀ (a : Fin n) (J : Fin i → Fin n),
      (Fin.insertNthEquiv (fun _ => Fin n) k) (a, J) = Fin.insertNth k a J := fun a J => rfl
  simp only [e3, e1, e2, Fin.insertNth_apply_same]
  simp only [Matrix.mulVec, dotProduct]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun (a : Fin n) _ => Finset.sum_congr rfl fun (J : Fin i → Fin n) _ => ?_
  ring

end WedgeEquivariance
end SemistableCompatibility
end
section

open scoped Matrix

namespace SemistableCompatibility
namespace AlternatingTensorSupport

open WedgeEquivariance

variable {F : Type} [Field F] {n : ℕ}

theorem tpw_mulVec_comp_perm (i : ℕ) (P : Matrix (Fin n) (Fin n) F) (x : (Fin i → Fin n) → F)
    (hx : ∀ I (σ : Equiv.Perm (Fin i)), x (I ∘ σ) = (Equiv.Perm.sign σ : ℤ) • x I)
    (I : Fin i → Fin n) (σ : Equiv.Perm (Fin i)) :
    (tpw i P *ᵥ x) (I ∘ σ) = (Equiv.Perm.sign σ : ℤ) • (tpw i P *ᵥ x) I := by
  simp only [Matrix.mulVec, dotProduct, tpw, Function.comp]
  rw [← (Equiv.arrowCongr σ.symm (Equiv.refl (Fin n))).sum_comp, Finset.smul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  have e : (Equiv.arrowCongr σ.symm (Equiv.refl (Fin n))) J = J ∘ σ := by
    funext k; simp [Equiv.arrowCongr_apply]
  rw [e, hx, mul_smul_comm]
  congr 2
  exact Equiv.prod_comp σ (fun k => P (I k) (J k))

theorem alt_of_perm [CharZero F] (i : ℕ) (x : (Fin i → Fin n) → F)
    (hx : ∀ I (σ : Equiv.Perm (Fin i)), x (I ∘ σ) = (Equiv.Perm.sign σ : ℤ) • x I)
    (I : Fin i → Fin n) (k k' : Fin i) (hk : k ≠ k') (hI : I k = I k') : x I = 0 := by
  have h := hx I (Equiv.swap k k')
  have e : I ∘ Equiv.swap k k' = I := by
    funext m
    simp only [Function.comp, Equiv.swap_apply_def]
    split_ifs with h1 h2
    · subst h1; exact hI.symm
    · subst h2; exact hI
    · rfl
  rw [e, Equiv.Perm.sign_swap hk] at h
  have h2 : (2 : F) * x I = 0 := by
    simp only [Units.val_neg, Units.val_one, neg_smul, one_smul] at h
    linear_combination h
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

theorem altT_tpw_mulVec [CharZero F] (i : ℕ) (P : Matrix (Fin n) (Fin n) F) (x : (Fin i → Fin n) → F)
    (hx : IsAlternatingTensor i x) : IsAlternatingTensor i (tpw i P *ᵥ x) :=
  ⟨fun I k k' hk hI => alt_of_perm i _ (tpw_mulVec_comp_perm i P x hx.2) I k k' hk hI, tpw_mulVec_comp_perm i P x hx.2⟩

def SupportCoversInitialIndices (j : ℕ) (x : (Fin j → Fin n) → F) : Prop :=
  ∀ J, x J ≠ 0 → ∀ l : Fin n, (l : ℕ) < j → l ∈ Set.range J

theorem supp_of_ker (j : ℕ) (x : (Fin j → Fin n) → F) (l : Fin n)
    (hl : wedgeMatrix j x *ᵥ Pi.single l 1 = 0) (J : Fin j → Fin n) (hJ : l ∉ Set.range J) : x J = 0 := by
  have h := congrFun hl (Fin.cons l J)
  have h0 : (Fin.cons l J : Fin (j + 1) → Fin n) ∘ (0 : Fin (j + 1)).succAbove = J := by
    funext m; simp
  have hs : ∀ m : Fin j, (Pi.single l (1 : F) : Fin n → F) ((Fin.cons l J : Fin (j + 1) → Fin n) m.succ) = 0 := by
    intro m
    rw [Fin.cons_succ, Pi.single_apply, if_neg]
    exact fun h' => hJ ⟨m, h'⟩
  rw [wed_mulVec_apply, Fin.sum_univ_succ] at h
  simp only [hs, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, h0, Fin.cons_zero,
    Pi.single_eq_same, Fin.val_zero, pow_zero, one_mul, Pi.zero_apply] at h
  exact h

end AlternatingTensorSupport
end SemistableCompatibility
end
section

open scoped Matrix

namespace SemistableCompatibility
namespace WedgeKernelSupport

open WedgeEquivariance AlternatingTensorSupport

variable {F : Type} [Field F] {n j : ℕ}

theorem lt_of_supp (h : j ≤ n) {x : (Fin j → Fin n) → F} (hS : SupportCoversInitialIndices j x) (J : Fin j → Fin n)
    (hJ : x J ≠ 0) (k : Fin j) : (J k : ℕ) < j := by
  by_contra hk
  rw [not_lt] at hk
  have hsub : Finset.univ.image (Fin.castLE h) ⊆ (Finset.univ.erase k).image J := by
    intro l hl
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨m', hm'⟩ := hS J hJ (Fin.castLE h m) (by simp)
    refine Finset.mem_image.mpr ⟨m', Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, hm'⟩
    rintro rfl
    have h1 : (J m' : ℕ) = m := by rw [hm']; simp
    omega
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (Fin.castLE_injective h), Finset.card_univ,
    Fintype.card_fin] at h1
  have h2 := Finset.card_image_le (s := Finset.univ.erase k) (f := J)
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h2
  have h3 := k.pos
  omega

theorem eq_castLE_of_agree_off_index (h : j ≤ n) {x : (Fin j → Fin n) → F} (hS : SupportCoversInitialIndices j x) (J : Fin j → Fin n)
    (hJ : x J ≠ 0) (b : Fin j) (hb : ∀ k, k ≠ b → J k = Fin.castLE h k) : J = Fin.castLE h := by
  funext k
  by_cases hk : k = b
  · subst hk
    obtain ⟨m, hm⟩ := hS J hJ (Fin.castLE h k) (by simp)
    by_cases hmk : m = k
    · subst hmk; exact hm
    · exfalso
      rw [hb m hmk] at hm
      exact hmk (Fin.castLE_injective h hm)
  · exact hb k hk

theorem eq_of_ge (h : j ≤ n) {x : (Fin j → Fin n) → F} (hS : SupportCoversInitialIndices j x) (J : Fin j → Fin n)
    (hJ : x J ≠ 0) (hge : ∀ k : Fin j, (k : ℕ) ≤ J k) : J = Fin.castLE h := by
  suffices H : ∀ l : ℕ, ∀ k : Fin j, (k : ℕ) = l → (J k : ℕ) = k by
    funext k; exact Fin.ext (by simpa using H k.val k rfl)
  intro l
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    intro k hk
    obtain ⟨m, hm⟩ := hS J hJ (Fin.castLE h k) (by simp)
    have hm' : (J m : ℕ) = k := by rw [hm]; simp
    have hmk : (m : ℕ) ≤ k := hm' ▸ hge m
    rcases lt_or_eq_of_le hmk with hlt | heq
    · have := ih m (hk ▸ hlt) m rfl
      omega
    · have : m = k := Fin.ext heq
      subst this
      exact hm'

theorem x0_ne [CharZero F] (h : j ≤ n) {x : (Fin j → Fin n) → F} (hx : IsAlternatingTensor j x) (hne : x ≠ 0)
    (hS : SupportCoversInitialIndices j x) : x (Fin.castLE h) ≠ 0 := by
  obtain ⟨J, hJ⟩ := Function.ne_iff.mp hne
  simp only [Pi.zero_apply] at hJ
  have hlt := lt_of_supp h hS J hJ
  have hinj : Function.Injective J := by
    intro k k' e
    by_contra hk
    exact hJ (hx.1 J k k' hk e)
  let σf : Fin j → Fin j := fun k => ⟨J k, hlt k⟩
  have hσ : Function.Injective σf := by
    intro k k' e
    apply hinj
    apply Fin.ext
    have := congrArg Fin.val e
    simpa [σf] using this
  let σ := Equiv.ofBijective σf hσ.bijective_of_finite
  have hJσ : J = Fin.castLE h ∘ σ := by
    funext k; ext; simp [σ, σf]
  intro h0
  apply hJ
  rw [hJσ, hx.2, h0, smul_zero]

theorem ker_zero (hj : j ≤ n) {x : (Fin j → Fin n) → F} (hS : SupportCoversInitialIndices j x)
    (h0 : x (Fin.castLE hj) ≠ 0) (v : Fin n → F) (hv : wedgeMatrix j x *ᵥ v = 0) (l : Fin n)
    (hl : j ≤ (l : ℕ)) : v l = 0 := by
  have e := congrFun hv (Fin.cons l (Fin.castLE hj))
  rw [wed_mulVec_apply, Fin.sum_univ_succ] at e
  have hs : ∀ m : Fin j,
      x ((Fin.cons l (Fin.castLE hj) : Fin (j + 1) → Fin n) ∘ m.succ.succAbove) = 0 := by
    intro m
    by_contra hne
    have hp : Fin.castSucc (⟨0, m.pos⟩ : Fin j) = (0 : Fin (j + 1)) := Fin.ext rfl
    have hq : ((Fin.cons l (Fin.castLE hj) : Fin (j + 1) → Fin n) ∘ m.succ.succAbove) ⟨0, m.pos⟩ = l := by
      simp only [Function.comp]
      rw [Fin.succAbove_of_castSucc_lt _ _ (by rw [hp]; exact Fin.succ_pos m), hp, Fin.cons_zero]
    have := lt_of_supp hj hS _ hne ⟨0, m.pos⟩
    rw [hq] at this
    omega
  have h1 : (Fin.cons l (Fin.castLE hj) : Fin (j + 1) → Fin n) ∘ (0 : Fin (j + 1)).succAbove =
      Fin.castLE hj := by
    funext m; simp
  simp only [hs, mul_zero, Finset.sum_const_zero, add_zero, Fin.cons_zero, h1, Fin.val_zero,
    pow_zero, one_mul, Pi.zero_apply] at e
  exact (mul_eq_zero.mp e).resolve_right h0

end WedgeKernelSupport
end SemistableCompatibility
end
section

open scoped Matrix

namespace SemistableCompatibility
namespace TriangularTensorTrace

open WedgeEquivariance AlternatingTensorSupport WedgeKernelSupport

variable {F : Type} [Field F] {n j : ℕ}

theorem prod_ite_zero {s : Finset (Fin j)} {I J : Fin j → Fin n} (h : ∃ k ∈ s, I k ≠ J k) :
    ∏ k ∈ s, (if I k = J k then (1 : F) else 0) = 0 := by
  obtain ⟨k, hk, hne⟩ := h
  exact Finset.prod_eq_zero hk (if_neg hne)

theorem diag_T (hj : j ≤ n) {x : (Fin j → Fin n) → F} (hS : SupportCoversInitialIndices j x) (h0 : x (Fin.castLE hj) ≠ 0)
    (T : Matrix (Fin n) (Fin n) F) (hT : T.BlockTriangular id) (c : F) (hc : tpw j T *ᵥ x = c • x) :
    c = ∏ k : Fin j, T (Fin.castLE hj k) (Fin.castLE hj k) := by
  have e := congrFun hc (Fin.castLE hj)
  simp only [Matrix.mulVec, dotProduct, tpw, Pi.smul_apply, smul_eq_mul] at e
  rw [Finset.sum_eq_single (Fin.castLE hj)] at e
  · exact (mul_right_cancel₀ h0 e).symm
  · intro J _ hJ
    by_cases hx : x J = 0
    · rw [hx, mul_zero]
    · have hp : ∏ k, T (Fin.castLE hj k) (J k) = 0 := by
        by_contra hne
        apply hJ
        refine eq_of_ge hj hS J hx fun k => ?_
        by_contra hlt
        rw [not_le] at hlt
        exact (Finset.prod_ne_zero_iff.mp hne) k (Finset.mem_univ _)
          (hT (show id (J k) < id (Fin.castLE hj k) from Fin.lt_def.mpr (by simpa using hlt)))
      rw [hp, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem tensorDerivation_mulVec_apply (N : Matrix (Fin n) (Fin n) F) (x : (Fin j → Fin n) → F) (I : Fin j → Fin n) :
    (tensorDerivation j N *ᵥ x) I = ∑ J, (∑ k, N (I k) (J k) *
      ∏ k' ∈ Finset.univ.erase k, if I k' = J k' then (1 : F) else 0) * x J := rfl

theorem tri_N (hj : j ≤ n) {x : (Fin j → Fin n) → F} (hS : SupportCoversInitialIndices j x) (h0 : x (Fin.castLE hj) ≠ 0)
    (N : Matrix (Fin n) (Fin n) F) (hN : tensorDerivation j N *ᵥ x = 0) (b : Fin j) (a : Fin n)
    (ha : j ≤ (a : ℕ)) : N a (Fin.castLE hj b) = 0 := by
  set J0 : Fin j → Fin n := Fin.castLE hj with hJ0
  set I := Function.update J0 b a with hI
  have hIb : I b = a := by simp [hI]
  have hIk : ∀ k, k ≠ b → I k = J0 k := fun k hk => by simp [hI, Function.update_of_ne hk]
  have hab : a ≠ J0 b := by
    intro h; have := congrArg Fin.val h; simp [hJ0] at this; omega
  have e := congrFun hN I
  rw [tensorDerivation_mulVec_apply, Finset.sum_eq_single J0] at e
  · rw [Finset.sum_eq_single b] at e
    · rw [hIb, Finset.prod_eq_one, mul_one] at e
      · simpa [h0] using e
      · intro k hk
        rw [if_pos (hIk k (Finset.ne_of_mem_erase hk))]
    · intro k _ hk
      rw [prod_ite_zero ⟨b, Finset.mem_erase.mpr ⟨fun h => hk h.symm, Finset.mem_univ _⟩,
        by rw [hIb]; exact hab⟩, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro J _ hJ
    by_cases hx : x J = 0
    · rw [hx, mul_zero]
    · refine (mul_eq_zero.mpr (Or.inl (Finset.sum_eq_zero fun k _ => ?_)))
      by_cases hkb : k = b
      · subst hkb
        rw [prod_ite_zero, mul_zero]
        by_contra hall
        push Not at hall
        apply hJ
        refine eq_castLE_of_agree_off_index hj hS J hx k fun k' hk' => ?_
        rw [← hall k' (Finset.mem_erase.mpr ⟨hk', Finset.mem_univ _⟩), hIk k' hk']
      · rw [prod_ite_zero, mul_zero]
        refine ⟨b, Finset.mem_erase.mpr ⟨fun h => hkb h.symm, Finset.mem_univ _⟩, ?_⟩
        rw [hIb]
        intro h
        have := lt_of_supp hj hS J hx b
        rw [← h] at this
        omega
  · intro h; exact absurd (Finset.mem_univ _) h

theorem trace_N (hj : j ≤ n) {x : (Fin j → Fin n) → F} (hS : SupportCoversInitialIndices j x) (h0 : x (Fin.castLE hj) ≠ 0)
    (N : Matrix (Fin n) (Fin n) F) (hN : tensorDerivation j N *ᵥ x = 0) :
    ∑ k : Fin j, N (Fin.castLE hj k) (Fin.castLE hj k) = 0 := by
  have e := congrFun hN (Fin.castLE hj)
  rw [tensorDerivation_mulVec_apply, Finset.sum_eq_single (Fin.castLE hj)] at e
  · have e3 := (mul_eq_zero.mp e).resolve_right h0
    simpa using e3
  · intro J _ hJ
    by_cases hx : x J = 0
    · rw [hx, mul_zero]
    · refine (mul_eq_zero.mpr (Or.inl (Finset.sum_eq_zero fun k _ => ?_)))
      rw [prod_ite_zero, mul_zero]
      by_contra hall
      push Not at hall
      apply hJ
      exact eq_castLE_of_agree_off_index hj hS J hx k fun k' hk' =>
        (hall k' (Finset.mem_erase.mpr ⟨hk', Finset.mem_univ _⟩)).symm
  · intro h; exact absurd (Finset.mem_univ _) h

end TriangularTensorTrace
end SemistableCompatibility
end
section

open scoped Matrix
open Module

namespace SemistableCompatibility
namespace WedgeKernelUpperBound

open WedgeEquivariance

variable {F : Type} [Field F] {n : ℕ}

abbrev wedgeKernel (j : ℕ) (y : (Fin j → Fin n) → F) : Submodule F (Fin n → F) :=
  LinearMap.ker (wedgeMatrix j y).mulVecLin

theorem finrank_wedgeKernel_le (j : ℕ) (y : (Fin j → Fin n) → F) (hy : y ≠ 0) :
    finrank F (wedgeKernel j y) ≤ j := by
  obtain ⟨J, hJ⟩ := Function.ne_iff.mp hy
  simp only [Pi.zero_apply] at hJ
  let g : wedgeKernel j y →ₗ[F] (Fin j → F) := (LinearMap.funLeft F F J).comp (wedgeKernel j y).subtype
  have hg : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨v, hv⟩ h0
    have hvJ : ∀ m, v (J m) = 0 := fun m => congrFun h0 m
    have hv' : wedgeMatrix j y *ᵥ v = 0 := hv
    ext l
    simp only [Submodule.coe_zero, Pi.zero_apply]
    by_cases hl : l ∈ Set.range J
    · obtain ⟨m, rfl⟩ := hl
      exact hvJ m
    · have e := congrFun hv' (Fin.cons l J)
      rw [wed_mulVec_apply, Fin.sum_univ_succ] at e
      have h1 : (Fin.cons l J : Fin (j + 1) → Fin n) ∘ (0 : Fin (j + 1)).succAbove = J := by
        funext m; simp
      simp only [Fin.cons_succ, hvJ, mul_zero, zero_mul, Finset.sum_const_zero, add_zero,
        Fin.cons_zero, h1, Fin.val_zero, pow_zero, one_mul, Pi.zero_apply] at e
      exact (mul_eq_zero.mp e).resolve_right hJ
  have := LinearMap.finrank_le_finrank_of_injective hg
  simpa using this

end WedgeKernelUpperBound
end SemistableCompatibility
end
section

open scoped Matrix
open Module

namespace SemistableCompatibility
namespace WedgeKernelLowerBound

open WedgeEquivariance WedgeKernelUpperBound

variable {F : Type} [Field F] {n : ℕ}

theorem le_add_finrank_wedgeKernel (j : ℕ) (y : (Fin j → Fin n) → F) (s : ℕ) (h : MinZ s (wedgeMatrix j y)) :
    n + 1 ≤ s + finrank F (wedgeKernel j y) := by
  have := VanishingMinorsRank.ker_ge s (wedgeMatrix j y) h
  simpa using this

theorem le_add_finrank_wedgeKernel_inf (j : ℕ) (y : (Fin j → Fin n) → F) (z : (Fin (j + 1) → Fin n) → F) (s : ℕ)
    (h : MinZ s (Matrix.fromRows (wedgeMatrix j y) (wedgeMatrix (j + 1) z))) :
    n + 1 ≤ s + finrank F (wedgeKernel j y ⊓ wedgeKernel (j + 1) z : Submodule F (Fin n → F)) := by
  have := VanishingMinorsRank.ker_ge s _ h
  have e : LinearMap.ker (Matrix.fromRows (wedgeMatrix j y) (wedgeMatrix (j + 1) z)).mulVecLin =
      wedgeKernel j y ⊓ wedgeKernel (j + 1) z := by
    ext v
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_inf, Matrix.fromRows_mulVec]
    constructor
    · intro h
      exact ⟨funext fun I => congrFun h (Sum.inl I), funext fun I => congrFun h (Sum.inr I)⟩
    · rintro ⟨h1, h2⟩
      funext s
      cases s with
      | inl I => simp [h1]
      | inr I => simp [h2]
  rw [e] at this
  simpa using this

end WedgeKernelLowerBound
end SemistableCompatibility
end
section

open scoped Matrix
open Module

namespace SemistableCompatibility
namespace WedgeKernelFlag

open WedgeEquivariance WedgeKernelUpperBound WedgeKernelLowerBound

variable {F : Type} [Field F] {n : ℕ}

theorem flag_nest (x : ∀ i : Fin (n + 1), (Fin i → Fin n) → F) (hx : ∀ i, x i ≠ 0) (hF : WedgeFlagRelations x)
    (j : Fin n) : wedgeKernel j (x j.castSucc) ≤ wedgeKernel (j + 1) (x j.succ) := by
  have h1 := le_add_finrank_wedgeKernel_inf j (x j.castSucc) (x j.succ) _ (hF.2.2 j)
  have h3 := finrank_wedgeKernel_le (j : ℕ) (x j.castSucc) (hx _)
  have h4 : (j : ℕ) < n := j.isLt
  have h2 : wedgeKernel j (x j.castSucc) ⊓ wedgeKernel (j + 1) (x j.succ) = wedgeKernel j (x j.castSucc) :=
    Submodule.eq_of_le_of_finrank_le inf_le_left (by omega)
  rw [← h2]
  exact inf_le_right

def wedgeFlag (x : ∀ i : Fin (n + 1), (Fin i → Fin n) → F) (m : ℕ) : Submodule F (Fin n → F) :=
  if h : m < n then wedgeKernel m (x ⟨m, by omega⟩) else ⊤

theorem wedgeFlag_monotone (x : ∀ i : Fin (n + 1), (Fin i → Fin n) → F) (hx : ∀ i, x i ≠ 0) (hF : WedgeFlagRelations x) :
    Monotone (wedgeFlag x) := by
  refine monotone_nat_of_le_succ fun m => ?_
  by_cases h : m + 1 < n
  · simp only [wedgeFlag, dif_pos h, dif_pos (show m < n by omega)]
    exact flag_nest x hx hF ⟨m, by omega⟩
  · simp only [wedgeFlag, dif_neg h]
    exact le_top

theorem wedgeFlag_of_lt (x : ∀ i : Fin (n + 1), (Fin i → Fin n) → F) (m : ℕ) (h : m < n) :
    wedgeFlag x m = wedgeKernel m (x ⟨m, by omega⟩) := dif_pos h

theorem wedgeFlag_eq_top_of_not_lt (x : ∀ i : Fin (n + 1), (Fin i → Fin n) → F) (m : ℕ) (h : ¬ m < n) :
    wedgeFlag x m = ⊤ := dif_neg h

theorem finrank_wedgeFlag_le (x : ∀ i : Fin (n + 1), (Fin i → Fin n) → F) (hx : ∀ i, x i ≠ 0) (m : ℕ)
    (hm : m < n) : finrank F (wedgeFlag x m) ≤ m := by
  rw [wedgeFlag_of_lt x m hm]
  exact finrank_wedgeKernel_le m _ (hx _)

theorem le_finrank_wedgeFlag (x : ∀ i : Fin (n + 1), (Fin i → Fin n) → F) (hF : WedgeFlagRelations x) (m : ℕ)
    (hm : m ≤ n) : m ≤ finrank F (wedgeFlag x m) := by
  by_cases h : m < n
  · rw [wedgeFlag_of_lt x m h]
    have := le_add_finrank_wedgeKernel m (x ⟨m, by omega⟩) _ (hF.2.1 ⟨m, by omega⟩ h)
    simp only at this
    omega
  · rw [wedgeFlag_eq_top_of_not_lt x m h, finrank_top, Module.finrank_fin_fun]
    omega

end WedgeKernelFlag
end SemistableCompatibility
end
section

open scoped Matrix
open Module

namespace SemistableCompatibility
namespace FlagAdaptedBasis

open WedgeEquivariance WedgeKernelUpperBound WedgeKernelFlag

variable {F : Type} [Field F] {n : ℕ}

theorem flag_vec (x : ∀ i : Fin (n + 1), (Fin i → Fin n) → F) (hx : ∀ i, x i ≠ 0) (hF : WedgeFlagRelations x)
    (m : Fin n) : ∃ v ∈ wedgeFlag x (m + 1), v ∉ wedgeFlag x m := by
  by_contra h
  push Not at h
  have h1 := Submodule.finrank_mono (show wedgeFlag x (m + 1) ≤ wedgeFlag x m from h)
  have h2 := finrank_wedgeFlag_le x hx m m.isLt
  have h3 := le_finrank_wedgeFlag x hF (m + 1) m.isLt
  omega

theorem flag_basis (x : ∀ i : Fin (n + 1), (Fin i → Fin n) → F) (hx : ∀ i, x i ≠ 0) (hF : WedgeFlagRelations x) :
    ∃ Y : GL (Fin n) F, ∀ (j : Fin (n + 1)), (j : ℕ) < n → ∀ k : Fin n, (k : ℕ) < j →
      wedgeMatrix j (x j) *ᵥ (Y.val *ᵥ Pi.single k 1) = 0 := by
  choose y hy1 hy2 using flag_vec x hx hF
  have hmono := wedgeFlag_monotone x hx hF
  have hli : ∀ m (hm : m ≤ n), LinearIndependent F (fun k : Fin m => y (Fin.castLE hm k)) ∧
      Submodule.span F (Set.range (fun k : Fin m => y (Fin.castLE hm k))) ≤ wedgeFlag x m := by
    intro m
    induction m with
    | zero =>
      intro hm
      refine ⟨linearIndependent_empty_type, ?_⟩
      rw [Set.range_eq_empty, Submodule.span_empty]
      exact bot_le
    | succ m ih =>
      intro hm
      obtain ⟨hl, hs⟩ := ih (by omega)
      have hfun : (fun k : Fin (m + 1) => y (Fin.castLE hm k)) =
          Fin.snoc (fun k : Fin m => y (Fin.castLE (by omega) k)) (y ⟨m, hm⟩) := by
        funext k
        refine Fin.lastCases ?_ (fun i => ?_) k
        · rw [Fin.snoc_last]; rfl
        · rw [Fin.snoc_castSucc]; rfl
      refine ⟨?_, ?_⟩
      · rw [hfun, linearIndependent_finSnoc]
        exact ⟨hl, fun h => hy2 ⟨m, hm⟩ (hs h)⟩
      · rw [Submodule.span_le]
        rintro _ ⟨k, rfl⟩
        exact hmono (show (k : ℕ) + 1 ≤ m + 1 by omega) (hy1 (Fin.castLE hm k))
  have li : LinearIndependent F y := by
    have := (hli n le_rfl).1
    convert this
    exact Fin.ext rfl
  have hu : IsUnit (Matrix.of fun a k => y k a) :=
    Matrix.linearIndependent_cols_iff_isUnit.mp li
  refine ⟨hu.unit, fun j hj k hk => ?_⟩
  rw [IsUnit.unit_spec, Matrix.mulVec_single_one]
  have h1 : y k ∈ wedgeFlag x j := hmono (show (k : ℕ) + 1 ≤ j by omega) (hy1 k)
  rw [wedgeFlag_of_lt x j hj] at h1
  exact h1

end FlagAdaptedBasis
end SemistableCompatibility
end
section

open scoped Matrix

namespace SemistableCompatibility
namespace WedgeCoordinateChange

open TensorMatrixDerivation WedgeEquivariance AlternatingTensorSupport WedgeKernelSupport TriangularTensorTrace

variable {F : Type} [Field F] {n : ℕ}

theorem wedge_smul_mulVec (j : ℕ) (c : F) (y : (Fin j → Fin n) → F) (v : Fin n → F) :
    wedgeMatrix j (c • y) *ᵥ v = c • (wedgeMatrix j y *ᵥ v) := by
  funext I
  rw [wed_mulVec_apply, Pi.smul_apply, wed_mulVec_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

def wedgeInCoords (Y : GL (Fin n) F) (x : ∀ i : Fin (n + 1), (Fin i → Fin n) → F) (j : Fin (n + 1)) :
    (Fin j → Fin n) → F :=
  tpw j (Y⁻¹).val *ᵥ x j

section
variable (x : ∀ i : Fin (n + 1), (Fin i → Fin n) → F) (hx : ∀ i, x i ≠ 0) (hF : WedgeFlagRelations x)
  (Y : GL (Fin n) F)
  (hY : ∀ (j : Fin (n + 1)), (j : ℕ) < n → ∀ k : Fin n, (k : ℕ) < j →
      wedgeMatrix j (x j) *ᵥ (Y.val *ᵥ Pi.single k 1) = 0)
include hx in
theorem wedgeInCoords_ne (j : Fin (n + 1)) : wedgeInCoords Y x j ≠ 0 := by
  intro h
  apply hx j
  have e : tpw j Y.val *ᵥ wedgeInCoords Y x j = x j := by
    rw [wedgeInCoords, Matrix.mulVec_mulVec, ← tensorPower_mul₅, Units.mul_inv, tensorPower_one_matrix, Matrix.one_mulVec]
  rw [← e, h, Matrix.mulVec_zero]

include hF in
theorem wedgeInCoords_alt [CharZero F] (j : Fin (n + 1)) : IsAlternatingTensor j (wedgeInCoords Y x j) := altT_tpw_mulVec j _ (x j) (hF.1 j)

include hY in
theorem wedgeInCoords_ker (j : Fin (n + 1)) (hj : (j : ℕ) < n) (k : Fin n) (hk : (k : ℕ) < j) :
    wedgeMatrix j (wedgeInCoords Y x j) *ᵥ Pi.single k 1 = 0 := by
  have e := wed_tpw_mulVec_equivariant j (Y⁻¹).val (x j) (Y.val *ᵥ Pi.single k 1)
  rw [show (Y⁻¹).val *ᵥ (Y.val *ᵥ Pi.single k 1) = Pi.single k 1 by
    rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec], hY j hj k hk, Matrix.mulVec_zero] at e
  exact e

include hF hY in
theorem wedgeInCoords_supp [CharZero F] (j : Fin (n + 1)) : AlternatingTensorSupport.SupportCoversInitialIndices j (wedgeInCoords Y x j) := by
  intro J hJ l hl
  by_cases hj : (j : ℕ) < n
  · by_contra hr
    exact hJ (supp_of_ker j _ l (wedgeInCoords_ker x Y hY j hj l hl) J hr)
  · have hinj : Function.Injective J := by
      intro k k' e
      by_contra hk
      exact hJ ((wedgeInCoords_alt x hF Y j).1 J k k' hk e)
    have hsurj : Function.Surjective J :=
      ((Fintype.bijective_iff_injective_and_card J).mpr ⟨hinj, by simp; omega⟩).2
    exact hsurj l

include hx hF hY in
theorem wedgeInCoords_x0 [CharZero F] (j : Fin (n + 1)) : wedgeInCoords Y x j (Fin.castLE (Fin.is_le j)) ≠ 0 :=
  x0_ne (Fin.is_le j) (wedgeInCoords_alt x hF Y j) (wedgeInCoords_ne x hx Y j) (wedgeInCoords_supp x hF Y hY j)

end

end WedgeCoordinateChange
end SemistableCompatibility
end
section

open scoped Matrix

namespace SemistableCompatibility
namespace FlagFrobeniusTriangular

open TensorMatrixDerivation WedgeEquivariance AlternatingTensorSupport WedgeKernelSupport TriangularTensorTrace WedgeCoordinateChange

variable {F : Type} [Field F] {n : ℕ}

section
variable (x : ∀ i : Fin (n + 1), (Fin i → Fin n) → F) (hx : ∀ i, x i ≠ 0) (hF : WedgeFlagRelations x)
  (Y : GL (Fin n) F)
  (hY : ∀ (j : Fin (n + 1)), (j : ℕ) < n → ∀ k : Fin n, (k : ℕ) < j →
      wedgeMatrix j (x j) *ᵥ (Y.val *ᵥ Pi.single k 1) = 0)
  (T : Matrix (Fin n) (Fin n) F) (hdet : IsUnit T.det) (c : Fin (n + 1) → F)
  (hc : ∀ i : Fin (n + 1), tpw i T *ᵥ x i = c i • x i)

include hc in
theorem tensorPower_conj_mulVec_wedgeInCoords (j : Fin (n + 1)) :
    tpw j ((Y⁻¹).val * T * Y.val) *ᵥ wedgeInCoords Y x j = c j • wedgeInCoords Y x j := by
  have e : (Y⁻¹).val * T * Y.val * (Y⁻¹).val = (Y⁻¹).val * T := by
    rw [mul_assoc, Units.mul_inv, mul_one]
  rw [wedgeInCoords, Matrix.mulVec_mulVec, ← tensorPower_mul₅, e, tensorPower_mul₅, ← Matrix.mulVec_mulVec, hc,
    Matrix.mulVec_smul]

include hx hdet hc in
theorem c_ne (j : Fin (n + 1)) : c j ≠ 0 := by
  intro h0
  apply hx j
  have e : tpw j T⁻¹ *ᵥ (tpw j T *ᵥ x j) = x j := by
    rw [Matrix.mulVec_mulVec, ← tensorPower_mul₅, Matrix.nonsing_inv_mul T hdet, tensorPower_one_matrix, Matrix.one_mulVec]
  rw [← e, hc, h0, zero_smul, Matrix.mulVec_zero]

include hx hF hY hdet hc in
theorem blockTriangular_conj_of_wedge_eigen [CharZero F] : ((Y⁻¹).val * T * Y.val).BlockTriangular id := by
  intro a b hab
  have hab' : (b : ℕ) < a := Fin.lt_def.mp hab
  let j : Fin (n + 1) := ⟨b + 1, by omega⟩
  have hjn : (j : ℕ) < n := by simp only [j]; omega
  have hk := wedgeInCoords_ker x Y hY j hjn b (by simp only [j]; omega)
  have e := wed_tpw_mulVec_equivariant j ((Y⁻¹).val * T * Y.val) (wedgeInCoords Y x j) (Pi.single b 1)
  rw [tensorPower_conj_mulVec_wedgeInCoords x Y T c hc, wedge_smul_mulVec, hk, Matrix.mulVec_zero, smul_eq_zero] at e
  have hv := e.resolve_left (c_ne x hx T hdet c hc j)
  have := ker_zero (Fin.is_le j) (wedgeInCoords_supp x hF Y hY j) (wedgeInCoords_x0 x hx hF Y hY j) _ hv a
    (by simp only [j]; omega)
  rwa [Matrix.mulVec_single_one] at this

include hx hF hY hdet hc in
theorem mul_conj_diag_eq_eigenvalue_succ [CharZero F] (j : Fin n) :
    c j.castSucc * ((Y⁻¹).val * T * Y.val) j j = c j.succ := by
  set Tp := (Y⁻¹).val * T * Y.val with hTp
  let D : ℕ → F := fun m => if h : m < n then Tp ⟨m, h⟩ ⟨m, h⟩ else 0
  have hcD : ∀ i : Fin (n + 1), c i = ∏ m ∈ Finset.range i, D m := by
    intro i
    rw [diag_T (Fin.is_le i) (wedgeInCoords_supp x hF Y hY i) (wedgeInCoords_x0 x hx hF Y hY i) Tp
      (blockTriangular_conj_of_wedge_eigen x hx hF Y hY T hdet c hc) (c i) (tensorPower_conj_mulVec_wedgeInCoords x Y T c hc i), ← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun k _ => ?_
    have hk : (k : ℕ) < n := by have := k.isLt; have := Fin.is_le i; omega
    simp only [D, dif_pos hk]
    rfl
  rw [hcD, hcD, Fin.val_succ, Finset.prod_range_succ]
  congr 1
  simp only [D, dif_pos j.isLt]

end

end FlagFrobeniusTriangular
end SemistableCompatibility
end
section

open scoped Matrix

namespace SemistableCompatibility
namespace FlagMonodromyTriangular

open TensorMatrixDerivation WedgeEquivariance AlternatingTensorSupport WedgeKernelSupport TriangularTensorTrace FlagAdaptedBasis WedgeCoordinateChange FlagFrobeniusTriangular

variable {F : Type} [Field F] {n : ℕ}

section
variable (x : ∀ i : Fin (n + 1), (Fin i → Fin n) → F) (hx : ∀ i, x i ≠ 0) (hF : WedgeFlagRelations x)
  (Y : GL (Fin n) F)
  (hY : ∀ (j : Fin (n + 1)), (j : ℕ) < n → ∀ k : Fin n, (k : ℕ) < j →
      wedgeMatrix j (x j) *ᵥ (Y.val *ᵥ Pi.single k 1) = 0)
  (N : Matrix (Fin n) (Fin n) F) (hN : ∀ i : Fin (n + 1), tensorDerivation i N *ᵥ x i = 0)

include hN in
theorem tensorDerivation_conj_mulVec_wedgeInCoords (j : Fin (n + 1)) : tensorDerivation j ((Y⁻¹).val * N * Y.val) *ᵥ wedgeInCoords Y x j = 0 := by
  have h : (Y⁻¹).val * N = (Y⁻¹).val * N * Y.val * (Y⁻¹).val := by
    rw [mul_assoc _ Y.val, Units.mul_inv, mul_one]
  rw [wedgeInCoords, Matrix.mulVec_mulVec, ← tpw_mul_tensorDerivation_of_intertwine j _ N _ h, ← Matrix.mulVec_mulVec, hN,
    Matrix.mulVec_zero]

include hx hF hY hN in
theorem blockTriangular_conj_of_wedge_annihilated [CharZero F] : ((Y⁻¹).val * N * Y.val).BlockTriangular id := by
  intro a b hab
  have hab' : (b : ℕ) < a := Fin.lt_def.mp hab
  let j : Fin (n + 1) := ⟨b + 1, by omega⟩
  have := tri_N (Fin.is_le j) (wedgeInCoords_supp x hF Y hY j) (wedgeInCoords_x0 x hx hF Y hY j) _
    (tensorDerivation_conj_mulVec_wedgeInCoords x Y N hN j) (Fin.last b) a (by simp only [j]; omega)
  exact this

include hx hF hY hN in
theorem conj_diag_eq_zero [CharZero F] (j : Fin n) : ((Y⁻¹).val * N * Y.val) j j = 0 := by
  set Np := (Y⁻¹).val * N * Y.val with hNp
  let E : ℕ → F := fun m => if h : m < n then Np ⟨m, h⟩ ⟨m, h⟩ else 0
  have hE : ∀ i : Fin (n + 1), ∑ m ∈ Finset.range i, E m = 0 := by
    intro i
    rw [← Fin.sum_univ_eq_sum_range, ← trace_N (Fin.is_le i) (wedgeInCoords_supp x hF Y hY i)
      (wedgeInCoords_x0 x hx hF Y hY i) Np (tensorDerivation_conj_mulVec_wedgeInCoords x Y N hN i)]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : (k : ℕ) < n := by have := k.isLt; have := Fin.is_le i; omega
    simp only [E, dif_pos hk]
    rfl
  have h1 := hE j.succ
  have h2 := hE j.castSucc
  rw [Fin.val_castSucc] at h2
  rw [Fin.val_succ, Finset.sum_range_succ, h2, zero_add] at h1
  simpa [E, dif_pos j.isLt] using h1

end

end FlagMonodromyTriangular

theorem wedgeFlagLinearAlgebra_holds : SemistableCompatibility.T.WedgeFlagLinearAlgebra := by
  intro F _ _ n x 𝒯 c N hx hF hdet hc hN
  obtain ⟨Y, hY⟩ := FlagAdaptedBasis.flag_basis x hx hF
  refine ⟨Y, fun T hT => ⟨FlagFrobeniusTriangular.blockTriangular_conj_of_wedge_eigen x hx hF Y hY T (hdet T hT) (c T) (hc T hT),
    fun j => FlagFrobeniusTriangular.mul_conj_diag_eq_eigenvalue_succ x hx hF Y hY T (hdet T hT) (c T) (hc T hT) j⟩,
    FlagMonodromyTriangular.blockTriangular_conj_of_wedge_annihilated x hx hF Y hY N hN, fun j => FlagMonodromyTriangular.conj_diag_eq_zero x hx hF Y hY N hN j⟩

end SemistableCompatibility
end
