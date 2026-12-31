import Mathlib
import Gln.ForMathlib.Compatibility.ShortNames
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PhiModules.AbstractAnnuli
section

open scoped BigOperators

namespace PhiModuleTheory.C
namespace RootAdjunctionHom
open Polynomial

variable {R R' S : Type} [CommRing R] [CommRing R'] [CommRing S]

theorem red (c : R) {m : ℕ} (hm : 0 < m) (f : R[X]) :
    ∃ (q : R[X]) (b : Fin m → R), f = (X ^ m - C c) * q + ∑ j : Fin m, C (b j) * X ^ (j : ℕ) := by
  rcases subsingleton_or_nontrivial R with hs | hn
  · exact ⟨0, 0, Subsingleton.elim _ _⟩
  have hQ : (X ^ m - C c).Monic := monic_X_pow_sub_C c hm.ne'
  have hd : (X ^ m - C c : R[X]).natDegree = m := natDegree_X_pow_sub_C
  have hl : (f %ₘ (X ^ m - C c)).natDegree < m := by
    have := natDegree_modByMonic_lt f hQ (by intro h; rw [h, natDegree_one] at hd; omega)
    rwa [hd] at this
  refine ⟨f /ₘ (X ^ m - C c), fun j => (f %ₘ (X ^ m - C c)).coeff j, ?_⟩
  have e := modByMonic_add_div f (X ^ m - C c)
  have e2 := as_sum_range' _ m hl
  rw [Fin.sum_univ_eq_sum_range (fun j => C ((f %ₘ (X ^ m - C c)).coeff j) * X ^ j) m]
  simp only [C_mul_X_pow_eq_monomial]
  rw [← e2, add_comm, e]

theorem ev_sum {m : ℕ} (β : R →+* R') (t : R') (b : Fin m → R) :
    (∑ j : Fin m, C (b j) * X ^ (j : ℕ)).eval₂ β t = ∑ j : Fin m, β (b j) * t ^ (j : ℕ) := by
  simp [eval₂_finsetSum, eval₂_mul, eval₂_pow]

theorem ext_hom (β : R →+* R') (t : R') (c : R) {m : ℕ} (hm : 0 < m) (ht : t ^ m = β c)
    (hs : Function.Surjective (eval₂RingHom β t))
    (hi : ∀ b : Fin m → R, ∑ j : Fin m, β (b j) * t ^ (j : ℕ) = 0 → b = 0)
    (h : R →+* S) (s : S) (hc : s ^ m = h c) :
    ∃ h' : R' →+* S, ∀ f : R[X], h' (f.eval₂ β t) = f.eval₂ h s := by
  refine ⟨RingHom.liftOfSurjective (eval₂RingHom β t) hs ⟨eval₂RingHom h s, ?_⟩, fun f => ?_⟩
  · intro f hf
    rw [RingHom.mem_ker] at hf ⊢
    obtain ⟨q, b, rfl⟩ := red c hm f
    have hf' : ∑ j : Fin m, β (b j) * t ^ (j : ℕ) = 0 := by
      rw [← ev_sum, ← hf]
      simp [eval₂_add, eval₂_mul, eval₂_sub, eval₂_pow, ht]
    have hb := hi b hf'
    subst hb
    simp [eval₂_mul, eval₂_sub, eval₂_pow, hc]
  · exact RingHom.liftOfRightInverse_comp_apply _ _ _ _ f

end RootAdjunctionHom
end PhiModuleTheory.C
end
section

open scoped BigOperators

namespace PhiModuleTheory.C
noncomputable section
namespace IotaRootExtension
open PadicHodge RootAdjunctionHom

variable {p : ℕ} [Fact p.Prime] {F : Type} [NontriviallyNormedField F] {A A' : AnnulusRings p F} {m : ℕ}

theorem rp (A' : AnnulusRings p F) (m : ℕ) : 0 < (A'.ρ ^ p) ^ m := pow_pos (pow_pos A'.ρ0 p) m

theorem le_one' (A' : AnnulusRings p F) {i m : ℕ} (h : i ≤ m) :
    (A'.ρ ^ p) ^ m ≤ (A'.ρ ^ p) ^ i :=
  pow_le_pow_of_le_one (pow_pos A'.ρ0 p).le (pow_le_one₀ A'.ρ0.le A'.ρ1.le) h

theorem le_two' (A' : AnnulusRings p F) {i m : ℕ} (h : i ≤ m) :
    (A'.ρ ^ p) ^ m ≤ A'.ρ ^ i := by
  rw [← pow_mul]
  refine pow_le_pow_of_le_one A'.ρ0.le A'.ρ1.le (h.trans ?_)
  exact Nat.le_mul_of_pos_left m (Fact.out : p.Prime).pos

theorem co_one (E : RootExtensionData A A' m) (b : Fin m → A.B1) (i : Fin m) :
    ‖b i‖ * (A'.ρ ^ p) ^ m ≤ ‖∑ j, E.β1 (b j) * A'.a1 A'.π ^ (j : ℕ)‖ :=
  (mul_le_mul_of_nonneg_left (le_one' A' i.2.le) (norm_nonneg _)).trans (E.co1 b i)

theorem co_b (E : RootExtensionData A A' m) (b : Fin m → A.B) (i : Fin m) :
    ‖b i‖ * (A'.ρ ^ p) ^ m ≤ ‖∑ j, E.β (b j) * (A'.π : A'.B) ^ (j : ℕ)‖ := by
  have h1 : A'.a1 (∑ j, E.β (b j) * (A'.π : A'.B) ^ (j : ℕ)) =
      ∑ j, E.β1 (A.a1 (b j)) * A'.a1 A'.π ^ (j : ℕ) := by
    simp [map_sum, E.a1]
  have h2 : A'.a2 (∑ j, E.β (b j) * (A'.π : A'.B) ^ (j : ℕ)) =
      ∑ j, E.β2 (A.a2 (b j)) * A'.a2 A'.π ^ (j : ℕ) := by
    simp [map_sum, E.a2]
  have c1 := co_one E (fun j => A.a1 (b j)) i
  have c2 := E.co2 (fun j => A.a2 (b j)) i
  rw [← h1] at c1
  rw [← h2] at c2
  rw [A.nm (b i), max_mul_of_nonneg _ _ (rp A' m).le, A'.nm]
  refine max_le (c1.trans (le_max_left _ _)) ?_
  exact ((mul_le_mul_of_nonneg_left (le_two' A' i.2.le) (norm_nonneg _)).trans c2).trans
    (le_max_right _ _)

variable {D : Type} [CommRing D] [Algebra ℤ_[p] D]

theorem sd_add {κ n : ℕ} {x y : BdRPlusWithCoefficients p D} (h : IsSmallInDeRham p D κ n x) (h' : IsSmallInDeRham p D κ n y) :
    IsSmallInDeRham p D κ n (x + y) := by
  obtain ⟨r, d, rfl⟩ := h
  obtain ⟨r', d', rfl⟩ := h'
  exact ⟨r + r', d + d', by rw [map_add]; ring⟩

theorem sd_mul {κ n : ℕ} {x : BdRPlusWithCoefficients p D} (c : AinfWithCoefficients p D) (h : IsSmallInDeRham p D κ n x) :
    IsSmallInDeRham p D κ n (x * coeffAinfToBdRPlus p D c) := by
  obtain ⟨r, d, rfl⟩ := h
  exact ⟨r * c, d * coeffAinfToBdRPlus p D c, by rw [map_mul]; ring⟩

theorem sd_sum {κ n : ℕ} {I : Type} (s : Finset I) (f : I → BdRPlusWithCoefficients p D)
    (h : ∀ i ∈ s, IsSmallInDeRham p D κ n (f i)) : IsSmallInDeRham p D κ n (∑ i ∈ s, f i) :=
  Finset.sum_induction _ (IsSmallInDeRham p D κ n) (fun _ _ => sd_add) ⟨0, 0, by simp⟩ h

theorem exists_isDeRhamEmbedding_extension {al : Fl p →+* F} (E : RootExtensionData A A' m) {w w' : D} (hw : w' ^ m = w)
    (ι : A.B →+* BdRPlusWithCoefficients p D) (hι : IsDeRhamMap al A D w ι) :
    ∃ ι' : A'.B →+* BdRPlusWithCoefficients p D, IsDeRhamMap al A' D w' ι' ∧ ι'.comp E.β = ι := by
  have hsurj : Function.Surjective (Polynomial.eval₂RingHom E.β (A'.π : A'.B)) := fun y => by
    obtain ⟨b, hb⟩ := E.bij.2 y
    refine ⟨∑ j : Fin m, Polynomial.C (b j) * Polynomial.X ^ (j : ℕ), ?_⟩
    rw [Polynomial.coe_eval₂RingHom, ev_sum]
    exact hb
  have hinj : ∀ b : Fin m → A.B, ∑ j : Fin m, E.β (b j) * (A'.π : A'.B) ^ (j : ℕ) = 0 → b = 0 :=
    fun b h => E.bij.1 (h.trans (by simp))
  obtain ⟨ι', hι'⟩ := ext_hom E.β (A'.π : A'.B) (A.π : A.B) E.hm E.π.symm hsurj hinj ι
    (coeffAinfToBdRPlus p D (aR p D w')) (by rw [← map_pow, ← map_pow, hw, hι.π])
  have hβ : ∀ x, ι' (E.β x) = ι x := fun x => by simpa using hι' (Polynomial.C x)
  have hπ : ι' (A'.π : A'.B) = coeffAinfToBdRPlus p D (aR p D w') := by simpa using hι' Polynomial.X
  have hs : ∀ b : Fin m → A.B, ι' (∑ j, E.β (b j) * (A'.π : A'.B) ^ (j : ℕ)) =
      ∑ j, ι (b j) * coeffAinfToBdRPlus p D (aR p D w') ^ (j : ℕ) := fun b => by
    have := hι' (∑ j : Fin m, Polynomial.C (b j) * Polynomial.X ^ (j : ℕ))
    rwa [ev_sum, ev_sum] at this
  refine ⟨ι', ⟨hπ, fun x => ?_, ?_⟩, RingHom.ext hβ⟩
  · rw [← E.tm, hβ, hι.tm]
  · intro κ n
    obtain ⟨ε, e0, he⟩ := hι.cont κ n
    refine ⟨ε * (A'.ρ ^ p) ^ m, mul_pos e0 (rp A' m), fun f hf => ?_⟩
    obtain ⟨b, hb⟩ := E.bij.2 f
    have hb' : ∑ j, E.β (b j) * (A'.π : A'.B) ^ (j : ℕ) = f := hb
    subst hb'
    rw [hs]
    refine sd_sum _ _ fun j _ => ?_
    rw [← map_pow]
    exact sd_mul _ (he _ (lt_of_mul_lt_mul_right ((co_b E b j).trans_lt hf) (rp A' m).le))

end IotaRootExtension
end
end PhiModuleTheory.C
end
section

open scoped BigOperators

namespace PhiModuleTheory.C
namespace MergeDigitBound
noncomputable section

def strongRecursionSeq {X : Type} (x0 : X) (Φ : (ℕ → X) → ℕ → X) (t : ℕ) : X :=
  Φ (fun u => if _h : u < t then strongRecursionSeq x0 Φ u else x0) t
termination_by t
decreasing_by assumption

theorem strongRecursionSeq_eq {X : Type} (x0 : X) (Φ : (ℕ → X) → ℕ → X)
    (hΦ : ∀ D D' t, (∀ u, u < t → D u = D' u) → Φ D t = Φ D' t) (t : ℕ) :
    strongRecursionSeq x0 Φ t = Φ (strongRecursionSeq x0 Φ) t := by
  rw [strongRecursionSeq]; apply hΦ; intro u hu; simp [hu]

variable {p : ℕ} {F : Type} [NormedField F] (A : AnnulusRings p F)

theorem carryF {ι : Type} [Fintype ι] (c : ι → F) (s : ι → ℤ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ j, ‖c j‖ ≤ C) :
    ∃ d : ℕ → F, (∀ k, ‖d k‖ ≤ C) ∧
      HasSum (fun k => A.tm (d k) * (A.π : A.B) ^ (A.e * (k + 1)))
      (∑ j, (s j : A.B) * A.tm (c j) - A.tm (∑ j, (s j : F) * c j)) := by
  let E := Fintype.equivFin ι
  obtain ⟨d, h1, h2⟩ := A.carry (Fintype.card ι) (c ∘ E.symm) (s ∘ E.symm) C hC (fun j => h _)
  refine ⟨d, h1, ?_⟩
  have e1 : ∑ j, (((s ∘ E.symm) j : ℤ) : A.B) * A.tm ((c ∘ E.symm) j)
      = ∑ j, (s j : A.B) * A.tm (c j) :=
    Equiv.sum_comp E.symm (fun j => (s j : A.B) * A.tm (c j))
  have e2 : ∑ j, (((s ∘ E.symm) j : ℤ) : F) * (c ∘ E.symm) j = ∑ j, (s j : F) * c j :=
    Equiv.sum_comp E.symm (fun j => (s j : F) * c j)
  rwa [e1, e2] at h2

theorem carryB {ι : Type} [Fintype ι] (c : ι → F) (s : ι → ℤ) :
    ∃ d : ℕ → F, (∀ C : ℝ, 0 ≤ C → (∀ j, ‖c j‖ ≤ C) → ∀ k, ‖d k‖ ≤ C) ∧
      HasSum (fun k => A.tm (d k) * (A.π : A.B) ^ (A.e * (k + 1)))
      (∑ j, (s j : A.B) * A.tm (c j) - A.tm (∑ j, (s j : F) * c j)) := by
  classical
  let C0 : NNReal := Finset.univ.sup (fun j => ‖c j‖₊)
  have hle : ∀ j, ‖c j‖ ≤ (C0 : ℝ) := fun j => by
    have : ‖c j‖₊ ≤ C0 := Finset.le_sup (f := fun j => ‖c j‖₊) (Finset.mem_univ j)
    exact_mod_cast this
  obtain ⟨d, h1, h2⟩ := carryF A c s C0 C0.2 hle
  refine ⟨d, fun C hC h k => (h1 k).trans ?_, h2⟩
  have : C0 ≤ C.toNNReal := Finset.sup_le fun j _ => by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hC]; exact h j
  have h3 : (C0 : ℝ) ≤ (C.toNNReal : ℝ) := by exact_mod_cast this
  rwa [Real.coe_toNNReal _ hC] at h3

def chosenCarry {ι : Type} [Fintype ι] (c : ι → F) (s : ι → ℤ) : ℕ → F :=
  Classical.choose (carryB A c s)

theorem chs_bound_and_hasSum {ι : Type} [Fintype ι] (c : ι → F) (s : ι → ℤ) :
    (∀ C : ℝ, 0 ≤ C → (∀ j, ‖c j‖ ≤ C) → ∀ k, ‖chosenCarry A c s k‖ ≤ C) ∧
      HasSum (fun k => A.tm (chosenCarry A c s k) * (A.π : A.B) ^ (A.e * (k + 1)))
      (∑ j, (s j : A.B) * A.tm (c j) - A.tm (∑ j, (s j : F) * c j)) :=
  Classical.choose_spec (carryB A c s)

def wt (e : ℕ) (D : ℕ → ℕ → F) (t u : ℕ) : F :=
  if u + e ≤ t ∧ e ∣ t - u then D u ((t - u) / e - 1) else 0

variable {n : ℕ} (c : Fin n → F) (s k : Fin n → ℤ) (m : ℤ)

def inp (D : ℕ → ℕ → F) (t : ℕ) : Fin n ⊕ Fin t → F :=
  Sum.elim (fun j => if k j = m + t then c j else 0) (fun u => wt A.e D t u)

def sgn (t : ℕ) : Fin n ⊕ Fin t → ℤ := Sum.elim s (fun _ => 1)

def stp (D : ℕ → ℕ → F) (t : ℕ) : ℕ → F :=
  chosenCarry A (inp A c k m D t) (sgn s t)

theorem recursionStep_congr (D D' : ℕ → ℕ → F) (t : ℕ) (h : ∀ u, u < t → D u = D' u) :
    stp A c s k m D t = stp A c s k m D' t := by
  have : inp A c k m D t = inp A c k m D' t := by
    funext x
    rcases x with j | u
    · rfl
    · simp [inp, wt, h u u.2]
  unfold stp
  rw [this]

def dig : ℕ → ℕ → F := strongRecursionSeq (fun _ => 0) (stp A c s k m)

def zd (t : ℕ) : F :=
  ∑ x, ((sgn s t x : ℤ) : F) * inp A c k m (dig A c s k m) t x

theorem digit_bound_and_hasSum (t : ℕ) :
    (∀ C : ℝ, 0 ≤ C → (∀ x, ‖inp A c k m (dig A c s k m) t x‖ ≤ C) →
      ∀ l, ‖dig A c s k m t l‖ ≤ C) ∧
    HasSum (fun l => A.tm (dig A c s k m t l) * (A.π : A.B) ^ (A.e * (l + 1)))
      (∑ x, ((sgn s t x : ℤ) : A.B) * A.tm (inp A c k m (dig A c s k m) t x)
        - A.tm (zd A c s k m t)) := by
  have h := chs_bound_and_hasSum A (inp A c k m (dig A c s k m) t) (sgn s t)
  have e : dig A c s k m t = stp A c s k m (dig A c s k m) t :=
    strongRecursionSeq_eq _ _ (recursionStep_congr A c s k m) t
  rw [e]
  exact h

theorem norm_digit_le_of_norm_le (t : ℕ) : ∀ C : ℝ, 0 ≤ C → (∀ j, k j ≤ m + t → ‖c j‖ ≤ C) →
    ∀ l, ‖dig A c s k m t l‖ ≤ C := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro C hC h
    refine (digit_bound_and_hasSum A c s k m t).1 C hC ?_
    rintro (j | u)
    · simp only [inp, Sum.elim_inl]
      split_ifs with hk
      · exact h j hk.le
      · simpa using hC
    · simp only [inp, Sum.elim_inr, wt]
      split_ifs with hk
      · refine ih u u.2 C hC (fun j hj => h j (hj.trans ?_)) _
        have := u.2
        omega
      · simpa using hC

theorem wt_bound (t u : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ j, k j + A.e ≤ m + t → ‖c j‖ ≤ C) : ‖wt A.e (dig A c s k m) t u‖ ≤ C := by
  unfold wt
  split_ifs with hk
  · refine norm_digit_le_of_norm_le A c s k m u C hC (fun j hj => h j ?_) _
    have := hk.1
    have h2 : ((u : ℤ) + A.e) ≤ t := by exact_mod_cast this
    omega
  · simpa using hC

end
end MergeDigitBound
end PhiModuleTheory.C
end
section

open scoped BigOperators

namespace PhiModuleTheory.C
namespace DigitSumMerge
noncomputable section
open MergeDigitBound

variable {p : ℕ} {F : Type} [NormedField F] (A : AnnulusRings p F)

def pz (i : ℤ) : A.B := ((A.π ^ i : A.Bˣ) : A.B)

theorem uniformizerZpow_add_natCast (i : ℤ) (N : ℕ) : pz A (i + (N : ℤ)) = (A.π : A.B) ^ N * pz A i := by
  unfold pz
  rw [zpow_add, zpow_natCast, mul_comm, Units.val_mul, Units.val_pow_eq_pow_val]

theorem teichmullerTerm_eq_mul (c : F) (i : ℤ) : A.trm c i = A.tm c * pz A i := rfl

theorem teichmullerTerm_zero_left (i : ℤ) : A.trm 0 i = 0 := by
  simp [AnnulusRings.trm]

theorem norm_term_add_le (hp : 0 < p) (m : ℤ) (c : F) (t : ℕ) :
    ‖A.trm c (m + t)‖ ≤ ‖c‖ * max ((A.ρ ^ p) ^ m) (A.ρ ^ m) * A.ρ ^ t := by
  have r0 := A.ρ0
  have r1 := A.ρ1
  have rp : 0 < A.ρ ^ p := pow_pos r0 p
  have hle : A.ρ ^ p ≤ A.ρ := pow_le_of_le_one r0.le r1.le hp.ne'
  have hK1 : 0 < (A.ρ ^ p) ^ m := zpow_pos rp m
  have hK2 : 0 < A.ρ ^ m := zpow_pos r0 m
  unfold AnnulusRings.trm
  rw [A.nm, A.term1, A.term2, zpow_add₀ rp.ne', zpow_add₀ r0.ne', zpow_natCast, zpow_natCast]
  have hc := norm_nonneg c
  have ht : 0 ≤ A.ρ ^ t := (pow_pos r0 t).le
  refine max_le ?_ ?_
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hc
    exact mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ rp.le hle t) (pow_pos rp t).le
      (hK1.le.trans (le_max_left _ _))
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hc
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) ht

variable {n : ℕ} (c : Fin n → F) (s k : Fin n → ℤ) (m : ℤ)

def gg (x : ℕ × ℕ) : A.B :=
  A.trm (dig A c s k m x.1 x.2) (m + ((x.1 + A.e * (x.2 + 1) : ℕ) : ℤ))

def cb : ℝ := ∑ j, ‖c j‖

theorem zero_le_cb : 0 ≤ cb c := Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem norm_le_coeffBound (j : Fin n) : ‖c j‖ ≤ cb c :=
  Finset.single_le_sum (f := fun j => ‖c j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)

theorem summable_gg (hp : 0 < p) : Summable (gg A c s k m) := by
  have r0 := A.ρ0
  have r1 := A.ρ1
  set K := max ((A.ρ ^ p) ^ m) (A.ρ ^ m) with hK
  have hK0 : 0 ≤ K := (zpow_pos r0 m).le.trans (le_max_right _ _)
  have hg : Summable (fun n : ℕ => A.ρ ^ n) := summable_geometric_of_lt_one r0.le r1
  have hs : Summable (fun x : ℕ × ℕ => A.ρ ^ x.1 * A.ρ ^ x.2) :=
    Summable.mul_of_nonneg hg hg (fun n => (pow_pos r0 n).le) (fun n => (pow_pos r0 n).le)
  refine Summable.of_norm_bounded (g := fun x : ℕ × ℕ => (cb c * K) * (A.ρ ^ x.1 * A.ρ ^ x.2))
    (hs.mul_left _) ?_
  rintro ⟨u, l⟩
  have h1 := norm_term_add_le A hp m (dig A c s k m u l) (u + A.e * (l + 1))
  have h2 : ‖dig A c s k m u l‖ ≤ cb c :=
    norm_digit_le_of_norm_le A c s k m u _ (zero_le_cb c) (fun j _ => norm_le_coeffBound c j) l
  have h3 : A.ρ ^ (u + A.e * (l + 1)) ≤ A.ρ ^ u * A.ρ ^ l := by
    rw [pow_add]
    refine mul_le_mul_of_nonneg_left ?_ (pow_pos r0 u).le
    refine pow_le_pow_of_le_one r0.le r1.le ?_
    have he := A.he
    nlinarith
  calc ‖gg A c s k m (u, l)‖ ≤ _ := h1
    _ ≤ cb c * K * (A.ρ ^ u * A.ρ ^ l) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_right h2 hK0) h3 (pow_pos r0 _).le
        (mul_nonneg (zero_le_cb c) hK0)

def rr (u : ℕ) : A.B :=
  (∑ x, ((sgn s u x : ℤ) : A.B) * A.tm (inp A c k m (dig A c s k m) u x)
    - A.tm (zd A c s k m u)) * pz A (m + u)

theorem hasSum_gg_row_rr (u : ℕ) :
    HasSum (fun l => gg A c s k m (u, l)) (rr A c s k m u) := by
  have h := ((digit_bound_and_hasSum A c s k m u).2).mul_right (pz A (m + u))
  have e : (fun l => gg A c s k m (u, l)) = fun l =>
      A.tm (dig A c s k m u l) * (A.π : A.B) ^ (A.e * (l + 1)) * pz A (m + u) := by
    funext l
    have : m + ((u + A.e * (l + 1) : ℕ) : ℤ) = (m + u) + ((A.e * (l + 1) : ℕ) : ℤ) := by
      push_cast; ring
    simp only [gg]
    rw [this, teichmullerTerm_eq_mul, uniformizerZpow_add_natCast, mul_assoc]
  rw [e]
  exact h

theorem wt_at (D : ℕ → ℕ → F) (he : 0 < A.e) (u l : ℕ) :
    wt A.e D (u + A.e * (l + 1)) u = D u l := by
  have h1 : u + A.e * (l + 1) - u = A.e * (l + 1) := by omega
  have h2 : u + A.e ≤ u + A.e * (l + 1) := by nlinarith
  have h3 : A.e * (l + 1) / A.e - 1 = l := by
    rw [Nat.mul_div_cancel_left _ he]; omega
  unfold wt
  rw [if_pos ⟨h2, by rw [h1]; exact Dvd.intro _ rfl⟩, h1, h3]

def hh (x : ℕ × ℕ) : A.B :=
  if x.2 < x.1 then A.trm (wt A.e (dig A c s k m) x.1 x.2) (m + x.1) else 0

def pp (t : ℕ) : A.B :=
  ∑ u ∈ Finset.range t, A.trm (wt A.e (dig A c s k m) t u) (m + t)

theorem hasSum_hh_of_hasSum_gg (he : 0 < A.e) {Q : A.B} (hQ : HasSum (gg A c s k m) Q) :
    HasSum (hh A c s k m) Q := by
  let ψ : ℕ × ℕ → ℕ × ℕ := fun x => (x.1 + A.e * (x.2 + 1), x.1)
  have inj : Function.Injective ψ := by
    rintro ⟨u, l⟩ ⟨u', l'⟩ h
    simp only [ψ, Prod.mk.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    have : A.e * (l + 1) = A.e * (l' + 1) := by omega
    have := Nat.eq_of_mul_eq_mul_left he this
    simp only [Prod.mk.injEq, true_and]
    omega
  have h0 : ∀ x, x ∉ Set.range ψ → hh A c s k m x = 0 := by
    rintro ⟨t, u⟩ hx
    simp only [hh]
    split_ifs with hlt
    · have : wt A.e (dig A c s k m) t u = 0 := by
        unfold wt
        rw [if_neg]
        rintro ⟨h1, h2⟩
        apply hx
        obtain ⟨w, hw⟩ := h2
        have hw1 : 1 ≤ w := by
          rcases Nat.eq_zero_or_pos w with rfl | h
          · simp at hw; omega
          · exact h
        refine ⟨(u, w - 1), ?_⟩
        simp only [ψ, Prod.mk.injEq, and_true]
        rw [Nat.sub_add_cancel hw1]
        omega
      rw [this, teichmullerTerm_zero_left]
    · rfl
  have hc : hh A c s k m ∘ ψ = gg A c s k m := by
    funext ⟨u, l⟩
    have hpos : u < u + A.e * (l + 1) := by nlinarith
    simp only [Function.comp, hh, ψ, gg]
    rw [if_pos hpos, wt_at A _ he]
  rw [← inj.hasSum_iff h0, hc]
  exact hQ

theorem hasSum_regrouped_of_hasSum (he : 0 < A.e) {Q : A.B} (hQ : HasSum (gg A c s k m) Q) :
    HasSum (pp A c s k m) Q := by
  refine (hasSum_hh_of_hasSum_gg A c s k m he hQ).prod_fiberwise fun t => ?_
  have h : HasSum (fun u => hh A c s k m (t, u))
      (∑ u ∈ Finset.range t, hh A c s k m (t, u)) :=
    hasSum_sum_of_ne_finset_zero (fun u hu => by
      simp only [hh]
      rw [if_neg (by simpa using hu)])
  have e : ∑ u ∈ Finset.range t, hh A c s k m (t, u) = pp A c s k m t :=
    Finset.sum_congr rfl fun u hu => by
      simp only [hh]
      rw [if_pos (by simpa using hu)]
  rwa [e] at h

def tt (t : ℕ) : A.B :=
  ∑ j, if k j = m + t then (s j : A.B) * A.trm (c j) (k j) else 0

theorem tt_hasSum (hm : ∀ j, m ≤ k j) :
    HasSum (tt A c s k m) (∑ j, (s j : A.B) * A.trm (c j) (k j)) := by
  refine hasSum_sum fun j _ => ?_
  have h := hasSum_ite_eq (k j - m).toNat ((s j : A.B) * A.trm (c j) (k j))
  have e : (fun t : ℕ => if k j = m + t then (s j : A.B) * A.trm (c j) (k j) else 0)
      = fun t => if t = (k j - m).toNat then (s j : A.B) * A.trm (c j) (k j) else 0 := by
    funext t
    have := hm j
    refine if_congr ?_ rfl rfl
    omega
  rw [e]
  exact h

theorem remainder_eq_add_sub_term (t : ℕ) : rr A c s k m t = tt A c s k m t + pp A c s k m t
    - A.trm (zd A c s k m t) (m + t) := by
  unfold rr
  rw [Fintype.sum_sum_type, sub_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
  congr 1
  · congr 1
    · unfold tt
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [sgn, inp, Sum.elim_inl]
      split_ifs with h
      · rw [teichmullerTerm_eq_mul, mul_assoc, h]
      · simp
    · unfold pp
      rw [← Fin.sum_univ_eq_sum_range (fun u => A.trm (wt A.e (dig A c s k m) t u) (m + t)) t]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp [sgn, inp, teichmullerTerm_eq_mul]

theorem zd_hasSum (hp : 0 < p) (hm : ∀ j, m ≤ k j) :
    HasSum (fun t : ℕ => A.trm (zd A c s k m t) (m + t))
      (∑ j, (s j : A.B) * A.trm (c j) (k j)) := by
  have hQ := (summable_gg A c s k m hp).hasSum
  have h1 := hasSum_regrouped_of_hasSum A c s k m A.he hQ
  have h2 : HasSum (rr A c s k m) _ := hQ.prod_fiberwise (hasSum_gg_row_rr A c s k m)
  have h3 := ((tt_hasSum A c s k m hm).add h1).sub h2
  rw [add_sub_cancel_right] at h3
  have e : (fun t : ℕ => A.trm (zd A c s k m t) (m + t))
      = fun t => tt A c s k m t + pp A c s k m t - rr A c s k m t := by
    funext t
    rw [remainder_eq_add_sub_term]
    ring
  rw [e]
  exact h3

theorem zd_eq (t : ℕ) : zd A c s k m t =
    (∑ j with k j = m + t, (s j : F) * c j) + ∑ u : Fin t, wt A.e (dig A c s k m) t u := by
  unfold zd
  rw [Fintype.sum_sum_type, Finset.sum_filter]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp [sgn, inp]
  · refine Finset.sum_congr rfl fun u _ => ?_
    simp [sgn, inp]

end

open MergeDigitBound in
theorem merge_all {p : ℕ} {F : Type} [NormedField F] [IsUltrametricDist F] (hp : 0 < p)
    (A : AnnulusRings p F) : A.Merge := by
  intro n c s k
  obtain ⟨m, hm⟩ := (Set.finite_range k).bddBelow
  have hm' : ∀ j, m ≤ k j := fun j => hm ⟨j, rfl⟩
  have inj : Function.Injective (fun t : ℕ => m + (t : ℤ)) := by
    intro a b h
    simpa using h
  refine ⟨fun i => if m ≤ i then zd A c s k m (i - m).toNat else 0, ?_, ?_⟩
  · have h0 : ∀ i, i ∉ Set.range (fun t : ℕ => m + (t : ℤ)) →
        A.trm (if m ≤ i then zd A c s k m (i - m).toNat else 0) i = 0 := by
      intro i hi
      rw [if_neg, teichmullerTerm_zero_left]
      intro h
      exact hi ⟨(i - m).toNat, by simp; omega⟩
    rw [← inj.hasSum_iff h0]
    have e : ((fun i => A.trm (if m ≤ i then zd A c s k m (i - m).toNat else 0) i) ∘
        fun t : ℕ => m + (t : ℤ)) = fun t : ℕ => A.trm (zd A c s k m t) (m + t) := by
      funext t
      simp
    rw [e]
    exact zd_hasSum A c s k m hp hm'
  · intro i C hC h
    by_cases hi : m ≤ i
    · obtain ⟨t, rfl⟩ : ∃ t : ℕ, i = m + t := ⟨(i - m).toNat, by omega⟩
      have e : (m + (t : ℤ) - m).toNat = t := by simp
      simp only [if_pos hi, e]
      rw [zd_eq, add_sub_cancel_left]
      exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC
        fun u _ => wt_bound A c s k m t u C hC h
    · have e : (∑ j with k j = i, (s j : F) * c j) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have := hm' j
        have h2 := (Finset.mem_filter.mp hj).2
        omega
      simp only [if_neg hi, e, sub_zero, norm_zero]
      exact hC

end DigitSumMerge
end PhiModuleTheory.C
end
section

open scoped BigOperators

namespace PhiModuleTheory.C
namespace DigitSumBound
noncomputable section
open Classical

variable {p : ℕ} {F : Type} [NormedField F] (A : AnnulusRings p F)

theorem teichmullerTerm_zero_eq_zero (i : ℤ) : A.trm 0 i = 0 := by
  simp [AnnulusRings.trm]

theorem digitSum_eq_sum_of_subset (x : ℤ →₀ F) (T : Finset ℤ) (h : x.support ⊆ T) :
    A.ds x = ∑ i ∈ T, A.trm (x i) i :=
  Finsupp.sum_of_support_subset x h (fun i c => A.trm c i) (fun i _ => teichmullerTerm_zero_eq_zero A i)

def bd (y : ℤ →₀ F) : ℤ →₀ F := y.filter (fun i => 1 < ‖y i‖)
def gd (y : ℤ →₀ F) : ℤ →₀ F := y.filter (fun i => ¬ 1 < ‖y i‖)

theorem bd_apply (y : ℤ →₀ F) (i : ℤ) : bd y i = if 1 < ‖y i‖ then y i else 0 :=
  Finsupp.filter_apply _ _ _

theorem gd_apply_eq_ite (y : ℤ →₀ F) (i : ℤ) : gd y i = if ¬ 1 < ‖y i‖ then y i else 0 :=
  Finsupp.filter_apply _ _ _

theorem norm_integralPart_le_one (y : ℤ →₀ F) (i : ℤ) : ‖gd y i‖ ≤ 1 := by
  rw [gd_apply_eq_ite]
  by_cases h : 1 < ‖y i‖
  · simp [h]
  · simpa [h] using not_lt.mp h

theorem digitSum_eq_nonintegralPart_add_integralPart (y : ℤ →₀ F) : A.ds y = A.ds (bd y) + A.ds (gd y) := by
  have hb : (bd y).support ⊆ y.support := by
    rw [bd, Finsupp.support_filter]; exact Finset.filter_subset _ _
  have hg : (gd y).support ⊆ y.support := by
    rw [gd, Finsupp.support_filter]; exact Finset.filter_subset _ _
  rw [digitSum_eq_sum_of_subset A y _ subset_rfl, digitSum_eq_sum_of_subset A (bd y) _ hb, digitSum_eq_sum_of_subset A (gd y) _ hg,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [bd_apply, gd_apply_eq_ite]
  by_cases h : 1 < ‖y i‖
  · simp [h, teichmullerTerm_zero_eq_zero]
  · simp [h, teichmullerTerm_zero_eq_zero]

theorem digit_diff (hM : A.Merge) (y x : ℤ →₀ F) : ∃ z : ℤ → F,
    HasSum (fun i => A.trm (z i) i) (A.ds y - A.ds x) ∧
    ∀ (i : ℤ) (C : ℝ), 0 ≤ C → (∀ j : ℤ, j + A.e ≤ i → ‖y j‖ ≤ C ∧ ‖x j‖ ≤ C) →
      ‖z i - (y i - x i)‖ ≤ C := by
  set T : Finset ℤ := y.support ∪ x.support with hT
  let E := Fintype.equivFin (T ⊕ T)
  let c0 : T ⊕ T → F := Sum.elim (fun u => y u) (fun u => x u)
  let s0 : T ⊕ T → ℤ := Sum.elim (fun _ => 1) (fun _ => -1)
  let k0 : T ⊕ T → ℤ := Sum.elim (fun u => u) (fun u => u)
  obtain ⟨z, h1, h2⟩ := hM _ (c0 ∘ E.symm) (s0 ∘ E.symm) (k0 ∘ E.symm)
  refine ⟨z, ?_, ?_⟩
  · have e : ∑ j, (((s0 ∘ E.symm) j : ℤ) : A.B) * A.trm ((c0 ∘ E.symm) j) ((k0 ∘ E.symm) j)
        = A.ds y - A.ds x := by
      have e1 := Equiv.sum_comp E.symm (fun w => ((s0 w : ℤ) : A.B) * A.trm (c0 w) (k0 w))
      simp only [Function.comp]
      rw [e1, Fintype.sum_sum_type, digitSum_eq_sum_of_subset A y T Finset.subset_union_left,
        digitSum_eq_sum_of_subset A x T Finset.subset_union_right, ← Finset.sum_coe_sort T,
        ← Finset.sum_coe_sort T (fun i => A.trm (x i) i)]
      simp [s0, c0, k0, sub_eq_add_neg]
    rwa [e] at h1
  · intro i C hC h
    have e : (∑ j with (k0 ∘ E.symm) j = i, (((s0 ∘ E.symm) j : ℤ) : F) * (c0 ∘ E.symm) j)
        = y i - x i := by
      rw [Finset.sum_filter]
      have e1 := Equiv.sum_comp E.symm
        (fun w => if k0 w = i then ((s0 w : ℤ) : F) * c0 w else 0)
      simp only [Function.comp]
      rw [e1, Fintype.sum_sum_type]
      have ey : ∑ u : T, (if (u : ℤ) = i then y u else 0) = y i := by
        rw [Finset.sum_coe_sort T (fun u => if u = i then y u else 0), Finset.sum_ite_eq']
        split_ifs with hi
        · rfl
        · have : i ∉ y.support := fun h => hi (Finset.mem_union_left _ h)
          exact (Finsupp.notMem_support_iff.mp this).symm
      have ex : ∑ u : T, (if (u : ℤ) = i then x u else 0) = x i := by
        rw [Finset.sum_coe_sort T (fun u => if u = i then x u else 0), Finset.sum_ite_eq']
        split_ifs with hi
        · rfl
        · have : i ∉ x.support := fun h => hi (Finset.mem_union_right _ h)
          exact (Finsupp.notMem_support_iff.mp this).symm
      rw [← ey, ← ex, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun u _ => ?_
        simp [s0, c0, k0]
      · refine Finset.sum_congr rfl fun u _ => ?_
        simp only [s0, c0, k0, Sum.elim_inr]
        by_cases hu : (u : ℤ) = i <;> simp [hu]
    have := h2 i C hC (fun j hj => by
      simp only [Function.comp] at hj ⊢
      rcases hw : E.symm j with u | u
      · rw [hw] at hj
        exact (h _ hj).1
      · rw [hw] at hj
        exact (h _ hj).2)
    rwa [e] at this

structure Rad {R : Type} [NormedCommRing R] (a : A.B →+* R) (r : ℝ) : Prop where
  r0 : 0 < r
  r1 : r < 1
  term : ∀ (c : F) (i : ℤ), ‖a (A.trm c i)‖ = ‖c‖ * r ^ i
  orthF : ∀ (x : ℤ →₀ F) (i : ℤ), ‖x i‖ * r ^ i ≤ ‖a (A.ds x)‖
  orthI : ∀ (z : ℤ → F) (f : R), HasSum (fun i => a (A.trm (z i) i)) f →
    ∀ i, ‖z i‖ * r ^ i ≤ ‖f‖
  cont : ∀ f, ‖a f‖ ≤ ‖f‖

variable {A}
variable {R : Type} [NormedCommRing R] {a : A.B →+* R} {r : ℝ}

theorem exists_gap (y : ℤ →₀ F) (i : ℤ) (hi : 1 < ‖y i‖)
    (h : ∀ j, j < i → 1 < ‖y j‖ → ‖y j‖ < ‖y i‖) :
    ∃ C : ℝ, 1 ≤ C ∧ C < ‖y i‖ ∧ ∀ j, j < i → ‖y j‖ ≤ C := by
  let T : Finset ℝ := insert 1 (Finset.image (fun j : ℤ => ‖y j‖) (y.support.filter (· < i)))
  have hne : T.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  refine ⟨T.max' hne, Finset.le_max' _ _ (Finset.mem_insert_self _ _), ?_, ?_⟩
  · have := Finset.max'_mem T hne
    rcases Finset.mem_insert.mp this with h1 | h1
    · rw [h1]; exact hi
    · obtain ⟨j, hj, e⟩ := Finset.mem_image.mp h1
      rw [← e]
      by_cases h2 : 1 < ‖y j‖
      · exact h j (Finset.mem_filter.mp hj).2 h2
      · exact (not_lt.mp h2).trans_lt hi
  · intro j hj
    by_cases h0 : y j = 0
    · rw [h0, norm_zero]
      exact zero_le_one.trans (Finset.le_max' _ _ (Finset.mem_insert_self _ _))
    · refine Finset.le_max' T _ (Finset.mem_insert_of_mem ?_)
      exact Finset.mem_image.mpr
        ⟨j, Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr h0, hj⟩, rfl⟩

theorem lower [IsUltrametricDist F] (hM : A.Merge) (hR : Rad A a r) (y x : ℤ →₀ F)
    (hx : ∀ i, ‖x i‖ ≤ 1) (i : ℤ) (hi : 1 < ‖y i‖)
    (hmax : ∀ j, 1 < ‖y j‖ → ‖y j‖ * r ^ j ≤ ‖y i‖ * r ^ i) :
    ‖y i‖ * r ^ i ≤ ‖a (A.ds y) - a (A.ds x)‖ := by
  have r0 := hR.r0
  have r1 := hR.r1
  have hlt : ∀ j, j < i → 1 < ‖y j‖ → ‖y j‖ < ‖y i‖ := by
    intro j hj h1
    have h2 := hmax j h1
    have h3 : r ^ i < r ^ j := zpow_lt_zpow_right_of_lt_one₀ r0 r1 hj
    have h4 : ‖y i‖ * r ^ i < ‖y i‖ * r ^ j :=
      mul_lt_mul_of_pos_left h3 (zero_lt_one.trans hi)
    exact lt_of_mul_lt_mul_right (h2.trans_lt h4) (zpow_pos r0 j).le
  obtain ⟨C, hC1, hC2, hC3⟩ := exists_gap y i hi hlt
  obtain ⟨z, hz1, hz2⟩ := digit_diff A hM y x
  have he := A.he
  have hw := hz2 i C (zero_le_one.trans hC1) (fun j hj => by
    have hji : j < i := by omega
    exact ⟨hC3 j hji, (hx j).trans hC1⟩)
  have hzi : ‖y i‖ ≤ ‖z i‖ := by
    by_contra hcon
    have hcon := not_le.mp hcon
    have e : y i = z i - (z i - (y i - x i)) + x i := by ring
    have h1 := IsUltrametricDist.norm_add_le_max (z i - (z i - (y i - x i))) (x i)
    have h2 := IsUltrametricDist.norm_add_le_max (z i) (-(z i - (y i - x i)))
    rw [norm_neg, ← sub_eq_add_neg] at h2
    rw [← e] at h1
    have h3 : ‖x i‖ < ‖y i‖ := (hx i).trans_lt hi
    have h4 : ‖z i - (z i - (y i - x i))‖ < ‖y i‖ :=
      h2.trans_lt (max_lt hcon (hw.trans_lt hC2))
    exact absurd (h1.trans_lt (max_lt h4 h3)) (lt_irrefl _)
  have hcont : Continuous a :=
    AddMonoidHomClass.continuous_of_bound a 1 (fun f => by simpa using hR.cont f)
  have hs := hz1.map a.toAddMonoidHom hcont
  have hs' : HasSum (fun i => a (A.trm (z i) i)) (a (A.ds y) - a (A.ds x)) := by
    have e : a.toAddMonoidHom (A.ds y - A.ds x) = a (A.ds y) - a (A.ds x) := map_sub a _ _
    rw [e] at hs
    exact hs
  refine le_trans ?_ (hR.orthI z _ hs' i)
  exact mul_le_mul_of_nonneg_right hzi (zpow_pos r0 i).le

theorem bd_top [IsUltrametricDist R] (hR : Rad A a r) (y : ℤ →₀ F) : (∀ i, ¬ 1 < ‖y i‖) ∨ ∃ i, 1 < ‖y i‖ ∧
    (∀ j, 1 < ‖y j‖ → ‖y j‖ * r ^ j ≤ ‖y i‖ * r ^ i) ∧ ‖a (A.ds (bd y))‖ ≤ ‖y i‖ * r ^ i := by
  by_cases h : ∀ i, ¬ 1 < ‖y i‖
  · exact Or.inl h
  right
  simp only [not_forall, not_not] at h
  obtain ⟨i0, hi0⟩ := h
  have hmem : ∀ i, 1 < ‖y i‖ → i ∈ (bd y).support := fun i hi => by
    rw [Finsupp.mem_support_iff, bd_apply, if_pos hi]
    intro h0
    rw [h0, norm_zero] at hi
    exact absurd hi (not_lt.mpr zero_le_one)
  have hbad : ∀ i, i ∈ (bd y).support → 1 < ‖y i‖ := fun i hi => by
    rw [Finsupp.mem_support_iff, bd_apply] at hi
    by_contra h
    exact hi (if_neg h)
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (bd y).support (fun j => ‖y j‖ * r ^ j)
    ⟨i0, hmem i0 hi0⟩
  refine ⟨i, hbad i hi, fun j hj => hmax j (hmem j hj), ?_⟩
  rw [digitSum_eq_sum_of_subset A (bd y) _ subset_rfl, map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg (norm_nonneg _) (zpow_pos hR.r0 i).le) fun j hj => ?_
  rw [hR.term, bd_apply, if_pos (hbad j hj)]
  exact hmax j hj

theorem bd_le [IsUltrametricDist F] [IsUltrametricDist R] (hM : A.Merge) (hR : Rad A a r) (y x : ℤ →₀ F)
    (hx : ∀ i, ‖x i‖ ≤ 1) : ‖a (A.ds (bd y))‖ ≤ ‖a (A.ds y) - a (A.ds x)‖ := by
  rcases bd_top hR y with h | ⟨i, hi, hmax, hb⟩
  · have : bd y = 0 := by
      ext i
      rw [bd_apply, if_neg (h i)]
      rfl
    rw [this]
    have : A.ds (0 : ℤ →₀ F) = 0 := by simp [AnnulusRings.ds, teichmullerDigitSum]
    rw [this, map_zero, norm_zero]
    exact norm_nonneg _
  · exact hb.trans (lower hM hR y x hx i hi hmax)

theorem le_bd (hR : Rad A a r) (y : ℤ →₀ F) (i : ℤ) (hi : 1 < ‖y i‖) :
    ‖y i‖ * r ^ i ≤ ‖a (A.ds (bd y))‖ := by
  have := hR.orthF (bd y) i
  rwa [bd_apply, if_pos hi] at this

end
end DigitSumBound
end PhiModuleTheory.C
end
section

open scoped BigOperators

namespace PhiModuleTheory.C
namespace IntegralDigitDistance
noncomputable section
open DigitSumBound

variable {p : ℕ} {F : Type} [NormedField F] {A : AnnulusRings p F}
variable {R : Type} [NormedCommRing R]

def intg (a : A.B →+* R) : Set R := {w | ∃ x : ℤ →₀ F, (∀ i, ‖x i‖ ≤ 1) ∧ w = a (A.ds x)}

def dd (a : A.B →+* R) (g : R) : ℝ := Metric.infDist g (intg a)

theorem distIntegralDigitSums_nonneg (a : A.B →+* R) (g : R) : 0 ≤ dd a g := Metric.infDist_nonneg

theorem distIntegralDigitSums_le_norm_sub (a : A.B →+* R) (g : R) (x : ℤ →₀ F) (hx : ∀ i, ‖x i‖ ≤ 1) :
    dd a g ≤ ‖g - a (A.ds x)‖ := by
  rw [← dist_eq_norm]
  exact Metric.infDist_le_dist_of_mem ⟨x, hx, rfl⟩

theorem le_distIntegralDigitSums (a : A.B →+* R) (g : R) (t : ℝ)
    (h : ∀ x : ℤ →₀ F, (∀ i, ‖x i‖ ≤ 1) → t ≤ ‖g - a (A.ds x)‖) : t ≤ dd a g := by
  have hne : (intg a).Nonempty := ⟨_, 0, by simp, rfl⟩
  refine (Metric.le_infDist hne).mpr ?_
  rintro w ⟨x, hx, rfl⟩
  rw [dist_eq_norm]
  exact h x hx

theorem lipschitz_dd_le_add_norm_sub (a : A.B →+* R) (g g' : R) : dd a g ≤ dd a g' + ‖g - g'‖ := by
  rw [← dist_eq_norm]
  exact Metric.infDist_le_infDist_add_dist

theorem norm_nonintegralPart_le_distIntegralDigitSums [IsUltrametricDist F] [IsUltrametricDist R] {a : A.B →+* R} {r : ℝ}
    (hM : A.Merge) (hR : Rad A a r) (y : ℤ →₀ F) : ‖a (A.ds (bd y))‖ ≤ dd a (a (A.ds y)) :=
  le_distIntegralDigitSums _ _ _ fun x hx => bd_le hM hR y x hx

theorem digitSum_zero : A.ds (0 : ℤ →₀ F) = 0 := by simp [AnnulusRings.ds, teichmullerDigitSum]

theorem dd_digitSum_le_norm_digitSum_bd (a : A.B →+* R) (y : ℤ →₀ F) : dd a (a (A.ds y)) ≤ ‖a (A.ds (bd y))‖ := by
  have h := distIntegralDigitSums_le_norm_sub a (a (A.ds y)) (gd y) (norm_integralPart_le_one y)
  have e : a (A.ds y) - a (A.ds (gd y)) = a (A.ds (bd y)) := by
    rw [digitSum_eq_nonintegralPart_add_integralPart A y, map_add]
    ring
  rwa [e] at h

theorem radius_inner_eq_pow (hI : A.HasIndexTheory) (hp : 0 < p) : Rad A A.a1 (A.ρ ^ p) where
  r0 := pow_pos A.ρ0 p
  r1 := pow_lt_one₀ A.ρ0.le A.ρ1 hp.ne'
  term := A.term1
  orthF := A.orth1
  orthI := hI.s1.orth
  cont := fun f => by rw [A.nm f]; exact le_max_left _ _

theorem radius_outer (hI : A.HasIndexTheory) : Rad A A.a2 A.ρ where
  r0 := A.ρ0
  r1 := A.ρ1
  term := A.term2
  orthF := A.orth2
  orthI := hI.s2.orth
  cont := fun f => by rw [A.nm f]; exact le_max_right _ _

theorem dd_digitSum_le_pow [IsUltrametricDist F] (hM : A.Merge) (hI : A.HasIndexTheory) (hp : 0 < p) (y : ℤ →₀ F) :
    dd A.a1 (A.a1 (A.ds y)) ≤ dd A.a2 (A.a2 (A.ds y)) ^ p := by
  have hR1 := radius_inner_eq_pow hI hp
  have hR2 := radius_outer hI
  have h2 := norm_nonintegralPart_le_distIntegralDigitSums hM hR2 y
  refine (dd_digitSum_le_norm_digitSum_bd A.a1 y).trans (le_trans ?_ (pow_le_pow_left₀ (norm_nonneg _) h2 p))
  rcases bd_top hR1 y with h | ⟨i, hi, _, hb⟩
  · have : bd y = 0 := by
      ext i
      rw [bd_apply, if_neg (h i)]
      rfl
    rw [this, digitSum_zero, map_zero, norm_zero]
    exact pow_nonneg (norm_nonneg _) p
  · refine hb.trans (le_trans ?_ (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _)
      (zpow_pos A.ρ0 i).le) (le_bd hR2 y i hi) p))
    have e : (A.ρ ^ p) ^ i = (A.ρ ^ i) ^ p := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
    rw [mul_pow, e]
    refine mul_le_mul_of_nonneg_right (le_self_pow₀ hi.le hp.ne') ?_
    exact pow_nonneg (zpow_pos A.ρ0 i).le p

theorem dd_a1_le_dd_a2_pow [IsUltrametricDist F] (hM : A.Merge) (hI : A.HasIndexTheory) (hp : 0 < p) (g : A.B) :
    dd A.a1 (A.a1 g) ≤ dd A.a2 (A.a2 g) ^ p := by
  have hR1 := radius_inner_eq_pow hI hp
  have hR2 := radius_outer hI
  set D := dd A.a2 (A.a2 g) with hD
  have hc : Continuous (fun t : ℝ => t + (D + t) ^ p) := by fun_prop
  have ht : Filter.Tendsto (fun t : ℝ => t + (D + t) ^ p) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (D ^ p)) := by
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using this
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with t (h0 : 0 < t)
  obtain ⟨y, hy⟩ := A.dense g t h0
  have h1 : dd A.a1 (A.a1 g) ≤ dd A.a1 (A.a1 (A.ds y)) + t := by
    refine (lipschitz_dd_le_add_norm_sub _ _ (A.a1 (A.ds y))).trans ?_
    gcongr
    rw [← map_sub]
    exact (hR1.cont _).trans hy.le
  have h2 : dd A.a2 (A.a2 (A.ds y)) ≤ D + t := by
    refine (lipschitz_dd_le_add_norm_sub _ _ (A.a2 g)).trans ?_
    gcongr
    rw [← map_sub]
    refine (hR2.cont _).trans ?_
    rw [norm_sub_rev]
    exact hy.le
  have h3 := dd_digitSum_le_pow hM hI hp y
  have h4 := pow_le_pow_left₀ (distIntegralDigitSums_nonneg _ _) h2 p
  linarith

end
end IntegralDigitDistance
end PhiModuleTheory.C
end
section

open scoped BigOperators

namespace PhiModuleTheory.C
namespace IntegralAnnulusElements
noncomputable section
open DigitSumBound IntegralDigitDistance

variable {p : ℕ} {F : Type} [NormedField F] {A : AnnulusRings p F}

theorem hom_zpow {R : Type} [CommRing R] (f g : A.B →+* R) (h : f A.π = g A.π) (i : ℤ) :
    f ((A.π ^ i : A.Bˣ) : A.B) = g ((A.π ^ i : A.Bˣ) : A.B) := by
  have e : Units.map (f : A.B →* R) A.π = Units.map (g : A.B →* R) A.π := Units.ext h
  have e' : Units.map (f : A.B →* R) (A.π ^ i) = Units.map (g : A.B →* R) (A.π ^ i) := by
    rw [map_zpow, map_zpow, e]
  exact congrArg Units.val e'

theorem frobenius_term₂ (c : F) (i : ℤ) : A.fa (A.trm c i) = A.a1 (A.trm (c ^ p) i) := by
  unfold AnnulusRings.trm
  rw [map_mul, map_mul, hom_zpow A.fa A.a1 A.φπ i]
  congr 1
  exact A.φtm c

theorem frobenius_digitSum (hp : 0 < p) (x y : ℤ →₀ F) (h : ∀ i, x i = y i ^ p) :
    A.fa (A.ds y) = A.a1 (A.ds x) := by
  have hs : x.support ⊆ y.support := fun i hi => by
    rw [Finsupp.mem_support_iff] at hi ⊢
    intro h0
    exact hi (by rw [h, h0, zero_pow hp.ne'])
  rw [digitSum_eq_sum_of_subset A y _ subset_rfl, digitSum_eq_sum_of_subset A x _ hs, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [frobenius_term₂, h]

theorem exists_root [IsAlgClosed F] (hp : 0 < p) (x : ℤ →₀ F) (hx : ∀ i, ‖x i‖ ≤ 1) :
    ∃ y : ℤ →₀ F, (∀ i, ‖y i‖ ≤ 1) ∧ ∀ i, x i = y i ^ p := by
  choose rt hrt using fun c : F => IsAlgClosed.exists_pow_nat_eq c hp
  have r0 : rt 0 = 0 := by
    have := hrt 0
    exact (pow_eq_zero_iff hp.ne').mp this
  refine ⟨x.mapRange rt r0, fun i => ?_, fun i => ?_⟩
  · rw [Finsupp.mapRange_apply]
    have h1 : ‖rt (x i)‖ ^ p ≤ 1 := by
      rw [← norm_pow, hrt]
      exact hx i
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) hp.ne').mp h1
  · rw [Finsupp.mapRange_apply, hrt]

theorem distIntegralDigitSums_pow_le_frobenius [IsAlgClosed F] (hp : 0 < p) (g : A.B2) :
    dd A.a2 g ^ p ≤ dd A.a1 (A.φ g) := by
  refine le_distIntegralDigitSums _ _ _ fun x hx => ?_
  obtain ⟨y, hy, hxy⟩ := exists_root hp x hx
  have e : A.φ g - A.a1 (A.ds x) = A.φ (g - A.a2 (A.ds y)) := by
    rw [map_sub, ← frobenius_digitSum hp x y hxy]
    rfl
  rw [e, A.nφ]
  exact pow_le_pow_left₀ (distIntegralDigitSums_nonneg _ _) (distIntegralDigitSums_le_norm_sub _ _ y hy) p

def sh (d : ℤ) (x : ℤ →₀ F) : ℤ →₀ F := Finsupp.mapDomain (fun i => i + d) x

theorem sh_inj (d : ℤ) : Function.Injective (fun i : ℤ => i + d) := add_left_injective d

theorem sh_apply (d : ℤ) (x : ℤ →₀ F) (j : ℤ) : sh d x j = x (j - d) := by
  have := Finsupp.mapDomain_apply_of_injective (sh_inj d) x (j - d)
  simpa [sh] using this

theorem digitSum_shift (d : ℤ) (x : ℤ →₀ F) :
    A.ds (sh d x) = ((A.π ^ d : A.Bˣ) : A.B) * A.ds x := by
  unfold AnnulusRings.ds teichmullerDigitSum sh
  rw [Finsupp.sum_mapDomain_index_inj (sh_inj d)]
  simp only [Finsupp.sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [zpow_add, Units.val_mul]
  ring

theorem norm_uniformizerPow (d : ℤ) : ‖A.pw d‖ = (A.ρ ^ p) ^ d := by
  have := A.term1 1 d
  simpa [AnnulusRings.pw] using this

theorem dd_pw_mul_le (hI : A.HasIndexTheory) (d : ℤ) (h : A.B1) :
    dd A.a1 (A.pw d * h) ≤ (A.ρ ^ p) ^ d * dd A.a1 h := by
  have q0 : 0 < (A.ρ ^ p) ^ d := zpow_pos (pow_pos A.ρ0 p) d
  have : dd A.a1 (A.pw d * h) / (A.ρ ^ p) ^ d ≤ dd A.a1 h := by
    refine le_distIntegralDigitSums _ _ _ fun x hx => ?_
    rw [div_le_iff₀' q0]
    have h1 := distIntegralDigitSums_le_norm_sub A.a1 (A.pw d * h) (sh d x) (fun i => by rw [sh_apply]; exact hx _)
    have e : A.pw d * h - A.a1 (A.ds (sh d x)) = A.pw d * (h - A.a1 (A.ds x)) := by
      rw [digitSum_shift, map_mul, mul_sub]
      rfl
    rwa [e, hI.s1.mul, norm_uniformizerPow] at h1
  rwa [div_le_iff₀' q0] at this

theorem distIntegralDigitSums_eq_zero_of_frobenius_eigen [IsUltrametricDist F] [IsAlgClosed F] (hp : 0 < p) (hM : A.Merge) (hI : A.HasIndexTheory)
    (d : ℤ) (f : A.B) (hd : 0 < d) (hf : A.fa f = A.pw d * A.a1 f) :
    dd A.a2 (A.a2 f) = 0 ∧ dd A.a1 (A.a1 f) = 0 := by
  have rp : 0 < A.ρ ^ p := pow_pos A.ρ0 p
  have r1 : A.ρ ^ p < 1 := pow_lt_one₀ A.ρ0.le A.ρ1 hp.ne'
  have q0 : 0 < (A.ρ ^ p) ^ d := zpow_pos rp d
  have q1 : (A.ρ ^ p) ^ d < 1 := by
    have := zpow_lt_zpow_right_of_lt_one₀ rp r1 hd
    simpa using this
  have h1 := distIntegralDigitSums_pow_le_frobenius hp (A.a2 f)
  have e : A.φ (A.a2 f) = A.pw d * A.a1 f := hf
  rw [e] at h1
  have h2 := dd_pw_mul_le hI d (A.a1 f)
  have h3 := IntegralDigitDistance.dd_a1_le_dd_a2_pow hM hI hp f
  have h4 : dd A.a2 (A.a2 f) ^ p ≤ (A.ρ ^ p) ^ d * dd A.a2 (A.a2 f) ^ p :=
    h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 q0.le))
  have h0 : 0 ≤ dd A.a2 (A.a2 f) ^ p := pow_nonneg (distIntegralDigitSums_nonneg _ _) p
  have h5 : dd A.a2 (A.a2 f) ^ p = 0 := by nlinarith
  refine ⟨(pow_eq_zero_iff hp.ne').mp h5, le_antisymm ?_ (distIntegralDigitSums_nonneg _ _)⟩
  rw [h5] at h3
  exact h3

theorem plus_all [IsUltrametricDist F] [IsAlgClosed F] (hp : 0 < p) (hM : A.Merge) (hI : A.HasIndexTheory)
    (d : ℤ) (f : A.B) (hd : 0 < d) (hf : A.fa f = A.pw d * A.a1 f) (ε : ℝ) (hε : 0 < ε) :
    ∃ x : ℤ →₀ F, (∀ i, ‖x i‖ ≤ 1) ∧ ‖f - A.ds x‖ < ε := by
  obtain ⟨h2, h1⟩ := distIntegralDigitSums_eq_zero_of_frobenius_eigen hp hM hI d f hd hf
  have hR1 := radius_inner_eq_pow hI hp
  have hR2 := radius_outer hI
  obtain ⟨y, hy⟩ := A.dense f ε hε
  change ‖f - A.ds y‖ < ε at hy
  have hy' : ‖A.ds y - f‖ < ε := by rwa [norm_sub_rev]
  have hb1 : ‖A.a1 (A.ds (bd y))‖ < ε := by
    refine ((norm_nonintegralPart_le_distIntegralDigitSums hM hR1 y).trans (lipschitz_dd_le_add_norm_sub _ _ (A.a1 f))).trans_lt ?_
    rw [h1, zero_add, ← map_sub]
    exact (hR1.cont _).trans_lt hy'
  have hb2 : ‖A.a2 (A.ds (bd y))‖ < ε := by
    refine ((norm_nonintegralPart_le_distIntegralDigitSums hM hR2 y).trans (lipschitz_dd_le_add_norm_sub _ _ (A.a2 f))).trans_lt ?_
    rw [h2, zero_add, ← map_sub]
    exact (hR2.cont _).trans_lt hy'
  refine ⟨gd y, norm_integralPart_le_one y, ?_⟩
  have e : f - A.ds (gd y) = (f - A.ds y) + A.ds (bd y) := by
    rw [digitSum_eq_nonintegralPart_add_integralPart A y]
    ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hy ?_)
  rw [A.nm]
  exact max_lt hb1 hb2

end
end IntegralAnnulusElements

variable (p : ℕ) [Fact p.Prime] (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F]
  [IsAlgClosed F] [CharP F p]

theorem tMerge : T.TMerge p F := fun A =>
  DigitSumMerge.merge_all (Fact.out : p.Prime).pos A

theorem tPlus (h1 : T.AnnulusIndexTheory p F) (h2 : T.TMerge p F) : T.PositiveSlopeIntegralDigitSums p F := fun A d f hd hf ε hε =>
  IntegralAnnulusElements.plus_all (Fact.out : p.Prime).pos (h2 A) (h1 A) d f hd hf ε hε

end PhiModuleTheory.C
end
