import Mathlib
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Tactic.LinearCombination
section
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryVanishing.DeterminantValuationKernel
open IsLocalRing Matrix
variable {R : Type} [CommRing R] [IsDomain R] {v : R → ℝ} {l : ℕ}

structure VAx (v : R → ℝ) (l : ℕ) : Prop where
  mul : ∀ a b, a ≠ 0 → b ≠ 0 → v (a * b) = v a + v b
  dvd : ∀ a b, a ≠ 0 → b ≠ 0 → (a ∣ b ↔ v a ≤ v b)
  one : v l = 1

theorem v_one (h : VAx v l) : v 1 = 0 := by
  have := h.mul 1 1 one_ne_zero one_ne_zero
  rw [mul_one] at this; linarith

theorem v_nonneg (h : VAx v l) {a : R} (ha : a ≠ 0) : 0 ≤ v a := by
  have := (h.dvd 1 a one_ne_zero ha).1 (one_dvd a)
  rwa [v_one h] at this

theorem v_unit (h : VAx v l) {a : R} (ha : IsUnit a) : v a = 0 := by
  have h0 : a ≠ 0 := ha.ne_zero
  have := (h.dvd a 1 h0 one_ne_zero).1 ha.dvd
  rw [v_one h] at this
  linarith [v_nonneg h h0]

theorem v_assoc (h : VAx v l) {a b : R} (hab : Associated a b) (ha : a ≠ 0) : v a = v b := by
  have hb : b ≠ 0 := fun hb => ha (by rw [hb] at hab; exact hab.eq_zero_iff.2 rfl)
  have h1 := (h.dvd a b ha hb).1 hab.dvd
  have h2 := (h.dvd b a hb ha).1 hab.symm.dvd
  linarith

theorem v_pow (h : VAx v l) {a : R} (ha : a ≠ 0) (n : ℕ) : v (a ^ n) = n * v a := by
  induction n with
  | zero => simp [v_one h]
  | succ n ih =>
    rw [pow_succ, h.mul _ _ (pow_ne_zero _ ha) ha, ih]; push_cast; ring

theorem v_prod (h : VAx v l) {ι : Type} (s : Finset ι) (f : ι → R) (hf : ∀ i ∈ s, f i ≠ 0) :
    v (∏ i ∈ s, f i) = ∑ i ∈ s, v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [v_one h]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, h.mul _ _ (hf a (Finset.mem_insert_self _ _))
      (Finset.prod_ne_zero_iff.2 fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

end UnitaryVanishing.DeterminantValuationKernel


namespace UnitaryVanishing.DeterminantValuationKernel
open IsLocalRing Matrix

theorem basis_in {K : Type} [Field K] {n : ℕ} (S : Submodule K (Fin n → K)) :
    ∃ (b : Module.Basis (Fin n) K (Fin n → K)) (P : Fin n → Prop),
      Module.finrank K S ≤ Nat.card {c // P c} ∧ ∀ c, P c → b c ∈ S := by
  classical
  obtain ⟨B⟩ : Nonempty (Module.Basis (Fin (Module.finrank K S)) K S) := ⟨Module.finBasis K S⟩
  have hli0 : LinearIndependent K (S.subtype ∘ B) := B.linearIndependent.map' S.subtype (Submodule.ker_subtype S)
  have hli : LinearIndependent K (fun i => (B i : Fin n → K)) := hli0
  have hs := hli.linearIndepOn_id
  obtain ⟨bb, hbb⟩ : ∃ bb : Module.Basis (hs.extend (Set.subset_univ _)) K (Fin n → K), ∀ y, bb y = y :=
    ⟨Module.Basis.extend hs, fun y => Module.Basis.extend_apply_self hs y⟩
  let _ : Fintype (hs.extend (Set.subset_univ _)) := Fintype.ofFinite _
  have hcard : Fintype.card (Fin n) = Fintype.card (hs.extend (Set.subset_univ _)) := by
    rw [Fintype.card_fin, ← Module.finrank_eq_card_basis bb, Module.finrank_fin_fun]
  obtain e := Fintype.equivOfCardEq hcard
  refine ⟨bb.reindex e.symm, fun c => ((e c : Fin n → K)) ∈ S, ?_, fun c hc => ?_⟩
  · have hsub := hs.subset_extend (Set.subset_univ _)
    have hinj : Function.Injective (fun i : Fin (Module.finrank K S) =>
        (⟨e.symm ⟨(B i : Fin n → K), hsub ⟨i, rfl⟩⟩, by simp only [Equiv.apply_symm_apply]; exact (B i).2⟩ :
          {c // ((e c : Fin n → K)) ∈ S})) := by
      intro i j hij
      have h1 := congrArg (fun z : {c // ((e c : Fin n → K)) ∈ S} => ((e z.1 : Fin n → K))) hij
      simp only [Equiv.apply_symm_apply] at h1
      exact hli.injective h1
    have h2 := Nat.card_le_card_of_injective _ hinj
    rwa [Nat.card_eq_fintype_card (α := Fin _), Fintype.card_fin] at h2
  · rw [Module.Basis.reindex_apply, Equiv.symm_symm, hbb]; exact hc
end UnitaryVanishing.DeterminantValuationKernel

namespace UnitaryVanishing.DeterminantValuationKernel
open IsLocalRing Matrix
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] {v : R → ℝ} {l : ℕ}

theorem exists_cols {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    ∃ (Q : Matrix (Fin n) (Fin n) R) (P : Fin n → Prop) (x : Fin n → Fin n → R), IsUnit Q.det ∧
      Module.finrank (ResidueField R) (LinearMap.range (M.map (residue R)).mulVecLin) ≤ Nat.card {c // P c} ∧
      ∀ c, P c → ∀ a, Q a c = (M *ᵥ x c) a := by
  classical
  obtain ⟨b, P, hP, hb⟩ := basis_in (LinearMap.range (M.map (residue R)).mulVecLin)
  have hlift : ∀ y : ResidueField R, ∃ z : R, residue R z = y := fun y => residue_surjective y
  choose lf hlf using hlift
  have hx : ∀ c, ∃ x : Fin n → R, P c → residue R ∘ (M *ᵥ x) = b c := by
    intro c
    by_cases hc : P c
    · obtain ⟨xb, hxb⟩ := LinearMap.mem_range.1 (hb c hc)
      refine ⟨fun a => lf (xb a), fun _ => ?_⟩
      funext a
      rw [Function.comp_apply, RingHom.map_mulVec, ← hxb]
      simp [Function.comp_def, hlf]
    · exact ⟨0, fun h => (hc h).elim⟩
  choose x hx using hx
  let Q : Matrix (Fin n) (Fin n) R := Matrix.of fun a c => if P c then (M *ᵥ x c) a else lf (b c a)
  refine ⟨Q, P, x, ?_, hP, fun c hc a => by simp [Q, if_pos hc]⟩
  have h1 : Q.map (residue R) = (Pi.basisFun (ResidueField R) (Fin n)).toMatrix b := by
    ext a c
    rw [Module.Basis.toMatrix_apply, Pi.basisFun_repr]
    by_cases hc : P c
    · simp only [Q, Matrix.map_apply, Matrix.of_apply, if_pos hc]
      exact congrFun (hx c hc) a
    · simp only [Q, Matrix.map_apply, Matrix.of_apply, if_neg hc, hlf]
  have h2 : IsUnit (Q.map (residue R)).det := by
    rw [h1]
    have := Module.Basis.invertibleToMatrix (Pi.basisFun (ResidueField R) (Fin n)) b
    exact isUnit_det_of_invertible _
  rw [← residue_ne_zero_iff_isUnit, RingHom.map_det, RingHom.mapMatrix_apply]
  exact h2.ne_zero

theorem det_le_ker (h : VAx v l) (hl : (l : R) ≠ 0) {n : ℕ} (M M' : Matrix (Fin n) (Fin n) R) (u : R) (hu : IsUnit u)
    (hM : M' * M = (u * l) • (1 : Matrix (Fin n) (Fin n) R)) :
    v M.det ≤ Module.finrank (ResidueField R) (LinearMap.ker (M.map (residue R)).mulVecLin) := by
  classical
  have hrk := LinearMap.finrank_range_add_finrank_ker (M.map (residue R)).mulVecLin
  rw [Module.finrank_fin_fun] at hrk
  have hc : u * (l : R) ≠ 0 := mul_ne_zero hu.ne_zero hl
  have hdet : M'.det * M.det = (u * l) ^ n := by
    rw [← det_mul, hM, det_smul, det_one, mul_one, Fintype.card_fin]
  have hM0 : M.det ≠ 0 := fun h0 => pow_ne_zero n hc (by rw [← hdet, h0, mul_zero])
  have hM'0 : M'.det ≠ 0 := fun h0 => pow_ne_zero n hc (by rw [← hdet, h0, zero_mul])
  have hsum : v M'.det + v M.det = n := by
    rw [← h.mul _ _ hM'0 hM0, hdet, v_pow h hc, h.mul _ _ hu.ne_zero hl, v_unit h hu, h.one]; ring
  obtain ⟨Q, P, x, hQ, hP, hQx⟩ := exists_cols M
  let d : Fin n → R := fun c => if P c then (l : R) else 1
  let N : Matrix (Fin n) (Fin n) R := Matrix.of fun a c => if P c then u * x c a else (M' * Q) a c
  have hMQ : M' * Q = Matrix.of fun a c => d c * N a c := by
    ext a c
    simp only [Matrix.of_apply, d, N]
    by_cases hc : P c
    · rw [if_pos hc, if_pos hc, Matrix.mul_apply]
      have h3 : (M' *ᵥ (M *ᵥ x c)) a = u * l * x c a := by
        rw [Matrix.mulVec_mulVec, hM, Matrix.smul_mulVec, Matrix.one_mulVec]; simp [mul_assoc]
      have h4 : ∑ k, M' a k * Q k c = (M' *ᵥ (M *ᵥ x c)) a := by
        simp only [hQx c hc]; rfl
      rw [h4, h3]; ring
    · rw [if_neg hc, if_neg hc, one_mul]
  have hdetQ : M'.det * Q.det = (l : R) ^ Nat.card {c // P c} * N.det := by
    rw [← det_mul, hMQ, det_mul_row]
    congr 1
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
  have hN0 : N.det ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hdetQ; exact mul_ne_zero hM'0 hQ.ne_zero hdetQ
  have hv := congrArg v hdetQ
  rw [h.mul _ _ hM'0 hQ.ne_zero, v_unit h hQ, h.mul _ _ (pow_ne_zero _ hl) hN0, v_pow h hl, h.one] at hv
  have hN := v_nonneg h hN0
  have hP' : (Module.finrank (ResidueField R) (LinearMap.range (M.map (residue R)).mulVecLin) : ℝ) ≤
      Nat.card {c // P c} := by exact_mod_cast hP
  have hrk' : (Module.finrank (ResidueField R) (LinearMap.range (M.map (residue R)).mulVecLin) : ℝ) +
      Module.finrank (ResidueField R) (LinearMap.ker (M.map (residue R)).mulVecLin) = n := by exact_mod_cast hrk
  linarith

theorem prod_cmp (h : VAx v l) {S S' : Type} [Fintype S] [Fintype S'] (τ : S → R) (τ' : S' → R)
    (φ : S → S') (hφ : Function.Injective φ) (hc : Fintype.card S = Fintype.card S')
    (h0 : ∀ s, τ s ≠ 0) (h0' : ∀ s, τ' s ≠ 0) (hd : ∀ s, τ s ∣ τ' (φ s)) :
    v (∏ s, τ s) ≤ v (∏ s, τ' s) ∧ (v (∏ s, τ s) = v (∏ s, τ' s) → ∀ s, v (τ s) = v (τ' (φ s))) := by
  classical
  have hb : Function.Bijective φ := (Fintype.bijective_iff_injective_and_card φ).2 ⟨hφ, hc⟩
  have he : ∏ s, τ' s = ∏ s, τ' (φ s) := (Equiv.prod_comp (Equiv.ofBijective φ hb) τ').symm
  rw [he, v_prod h _ _ fun s _ => h0 s, v_prod h _ _ fun s _ => h0' _]
  have hle : ∀ s ∈ Finset.univ, v (τ s) ≤ v (τ' (φ s)) := fun s _ => (h.dvd _ _ (h0 s) (h0' _)).1 (hd s)
  refine ⟨Finset.sum_le_sum hle, fun heq s => ?_⟩
  exact (Finset.sum_eq_sum_iff_of_le hle).1 heq s (Finset.mem_univ s)
end UnitaryVanishing.DeterminantValuationKernel
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryVanishing
namespace PrimePowerTorsionCount
variable {G H : Type} [AddCommGroup G] [AddCommGroup H]
def powTorsionWithin (P : AddSubgroup G) (p n : ℕ) : AddSubgroup G where
  carrier := {x | x ∈ P ∧ p ^ n • x = 0}
  zero_mem' := ⟨P.zero_mem, smul_zero _⟩
  add_mem' := fun ha hb => ⟨P.add_mem ha.1 hb.1, by rw [smul_add, ha.2, hb.2, add_zero]⟩
  neg_mem' := fun ha => ⟨P.neg_mem ha.1, by rw [smul_neg, ha.2, neg_zero]⟩
theorem mem_powTorsionWithin {P : AddSubgroup G} {p n : ℕ} {x : G} : x ∈ powTorsionWithin P p n ↔ x ∈ P ∧ p ^ n • x = 0 := Iff.rfl
def mulStep (P : AddSubgroup G) (p n : ℕ) : powTorsionWithin P p (n + 1) →+ powTorsionWithin P p n where
  toFun x := ⟨p • x.1, P.nsmul_mem x.2.1 p, by rw [smul_smul, ← pow_succ]; exact x.2.2⟩
  map_zero' := Subtype.ext (smul_zero _)
  map_add' x y := Subtype.ext (smul_add _ _ _)
theorem mp_surj {P : AddSubgroup G} {p : ℕ} (hd : ∀ x ∈ P, ∃ y ∈ P, p • y = x) (n : ℕ) :
    Function.Surjective (mulStep P p n) := by
  rintro ⟨x, hx, hx'⟩
  obtain ⟨y, hy, rfl⟩ := hd x hx
  exact ⟨⟨y, hy, by rw [pow_succ, mul_smul]; exact hx'⟩, rfl⟩
theorem card_ker {P : AddSubgroup G} {p n : ℕ} : Nat.card (mulStep P p n).ker = Nat.card (powTorsionWithin P p 1) := by
  refine Nat.card_congr ⟨fun x => ⟨x.1.1, x.1.2.1, by
      have := congrArg Subtype.val x.2; simpa [mulStep] using this⟩,
    fun x => ⟨⟨x.1, x.2.1, by
      rw [pow_succ, mul_smul, show p • x.1 = 0 by simpa using x.2.2, smul_zero]⟩,
      Subtype.ext (by simpa [mulStep] using x.2.2)⟩, fun x => rfl, fun x => rfl⟩
theorem card_succ {P : AddSubgroup G} {p : ℕ} (hd : ∀ x ∈ P, ∃ y ∈ P, p • y = x) (n : ℕ) :
    Nat.card (powTorsionWithin P p (n + 1)) = Nat.card (powTorsionWithin P p n) * Nat.card (powTorsionWithin P p 1) := by
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (mulStep P p n).ker, card_ker,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective _ (mp_surj hd n)).toEquiv]
theorem card_zero (P : AddSubgroup G) (p : ℕ) : Nat.card (powTorsionWithin P p 0) = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun x y => Subtype.ext ?_⟩, ⟨0⟩⟩
  rw [show x.1 = 0 by simpa using x.2.2, show y.1 = 0 by simpa using y.2.2]
theorem card_pow {P : AddSubgroup G} {p : ℕ} (hd : ∀ x ∈ P, ∃ y ∈ P, p • y = x) (n : ℕ) :
    Nat.card (powTorsionWithin P p n) = Nat.card (powTorsionWithin P p 1) ^ n := by
  induction n with
  | zero => rw [card_zero, pow_zero]
  | succ n ih => rw [card_succ hd, ih, pow_succ]
theorem root_le {a b : ℕ} (hb : 0 < b) (h : ∀ k, a ^ k ≤ b ^ (k + 2)) : a ≤ b := by
  by_contra hlt
  rw [not_le] at hlt
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hr : (1 : ℝ) < a / b := by rw [one_lt_div hb']; exact_mod_cast hlt
  obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hr).eventually_gt_atTop ((b : ℝ) ^ 2)).exists
  rw [div_pow, lt_div_iff₀ (pow_pos hb' k)] at hk
  have h2 : ((a ^ k : ℕ) : ℝ) ≤ ((b ^ (k + 2) : ℕ) : ℝ) := by exact_mod_cast h k
  push_cast at h2
  rw [pow_add] at h2
  nlinarith
theorem cnt_le {P : AddSubgroup G} {Q : AddSubgroup H} {p : ℕ} (hdP : ∀ x ∈ P, ∃ y ∈ P, p • y = x)
    (hdQ : ∀ x ∈ Q, ∃ y ∈ Q, p • y = x) (f : G →+ H) (hf : ∀ x ∈ P, f x ∈ Q) (ψ : H →+ G)
    (hψ : ∀ x, ψ (f x) = p ^ 2 • x) (hQ : Finite (powTorsionWithin Q p 1)) :
    Nat.card (powTorsionWithin P p 1) ≤ Nat.card (powTorsionWithin Q p 1) := by
  have hQ0 : 0 < Nat.card (powTorsionWithin Q p 1) := Nat.card_pos
  refine root_le hQ0 fun k => ?_
  rw [← card_pow hdP, ← card_pow hdQ]
  have hfin : Finite (powTorsionWithin Q p (k + 2)) := by
    apply Nat.finite_of_card_ne_zero
    rw [card_pow hdQ]; exact (pow_pos hQ0 _).ne'
  have pre : ∀ x : powTorsionWithin P p k, ∃ y : powTorsionWithin Q p (k + 2), ψ y.1 = x.1 := by
    rintro ⟨x, hx, hx'⟩
    obtain ⟨y₁, hy₁, rfl⟩ := hdP x hx
    obtain ⟨y₂, hy₂, rfl⟩ := hdP y₁ hy₁
    refine ⟨⟨f y₂, hf _ hy₂, ?_⟩, ?_⟩
    · rw [← map_nsmul, show p ^ (k + 2) • y₂ = p ^ k • p • p • y₂ by
        rw [smul_smul, smul_smul, pow_add]; ring_nf, hx', map_zero]
    · rw [hψ, pow_two, mul_smul]
  choose φ hφ using pre
  exact Nat.card_le_card_of_injective φ fun x y h => Subtype.ext (by rw [← hφ x, ← hφ y, h])
end PrimePowerTorsionCount
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryVanishing.SquareZeroUniversalAlgebra
open TrivSqZeroExt
variable {κ : Type} [Field κ] {M : Type} [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M] [IsCentralScalar κ M] {m : ℕ}
theorem isLocalRing_trivSqZeroExt₂ : IsLocalRing (TrivSqZeroExt κ M) := IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => by
  by_cases h : a.fst = 0
  · right; rw [isUnit_iff_isUnit_fst]; simp [h]
  · left; rw [isUnit_iff_isUnit_fst]; exact isUnit_iff_ne_zero.mpr h
abbrev SquareZeroFreeExtension (_Φ : M →ₗ[κ] (Fin m → κ)) (A : Type) [CommRing A] : Type := TrivSqZeroExt A (Fin m → A)
variable (Φ : M →ₗ[κ] (Fin m → κ)) (A : Type) [CommRing A] [Algebra κ A]
def gM : M →ₗ[κ] SquareZeroFreeExtension Φ A where
  toFun x := (inr (fun j => algebraMap κ A (Φ x j)) : TrivSqZeroExt A (Fin m → A))
  map_add' x y := by
    show inr _ = inr _ + inr _
    rw [← inr_add]; congr 1; funext j; simp
  map_smul' c x := by
    show inr _ = c • (inr _ : TrivSqZeroExt A (Fin m → A))
    rw [← inr_smul]; congr 1; funext j; simp [Algebra.smul_def]
def sig : TrivSqZeroExt κ M →ₐ[κ] SquareZeroFreeExtension Φ A :=
  lift (Algebra.ofId κ _) (gM Φ A) (fun x y => inr_mul_inr _ _ _)
    (fun r x => by rw [map_smul]; exact (Algebra.smul_def (A := SquareZeroFreeExtension Φ A) r _))
    (fun r x => by
      rw [show (MulOpposite.op r • x : M) = r • x from op_smul_eq_smul r x, map_smul, mul_comm]; exact (Algebra.smul_def (A := SquareZeroFreeExtension Φ A) r _))
instance algebra_trivSqZeroExt_UU : Algebra (TrivSqZeroExt κ M) (SquareZeroFreeExtension Φ A) := (sig Φ A).toRingHom.toAlgebra
instance instTow : IsScalarTower κ (TrivSqZeroExt κ M) (SquareZeroFreeExtension Φ A) :=
  IsScalarTower.of_algebraMap_eq fun c => ((sig Φ A).commutes c).symm
theorem sig_inr (x : M) : sig Φ A (inr x) = gM Φ A x := lift_apply_inr _ _ _ _ _ _
theorem gM_apply (x : M) : gM Φ A x = (inr (fun j => algebraMap κ A (Φ x j)) : TrivSqZeroExt A (Fin m → A)) := rfl
theorem algebraMap_eq : algebraMap (TrivSqZeroExt κ M) (SquareZeroFreeExtension Φ A) = (sig Φ A).toRingHom := rfl
def squareZeroFreeInl : A →ₐ[κ] SquareZeroFreeExtension Φ A := inlAlgHom κ A (Fin m → A)
def SquareZeroFreeIdeal : Ideal (SquareZeroFreeExtension Φ A) := RingHom.ker (fstHom κ A (Fin m → A)).toRingHom
theorem squareZeroFreeIdeal_mul_self : SquareZeroFreeIdeal Φ A * SquareZeroFreeIdeal Φ A = ⊥ := by
  refine le_bot_iff.mp (Ideal.mul_le.mpr fun a ha b hb => ?_)
  rw [SquareZeroFreeIdeal, RingHom.mem_ker] at ha hb
  change a.fst = 0 at ha; change b.fst = 0 at hb
  rw [Submodule.mem_bot]
  ext
  · change a.fst * b.fst = 0; rw [ha, zero_mul]
  · simp [TrivSqZeroExt.snd_mul, ha, hb]
theorem mem_squareZeroFreeIdeal (a : SquareZeroFreeExtension Φ A) : a ∈ SquareZeroFreeIdeal Φ A ↔ TrivSqZeroExt.fst (a : TrivSqZeroExt A (Fin m → A)) = 0 := RingHom.mem_ker

section maps
variable {κ : Type} [Field κ] {M : Type} [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M] [IsCentralScalar κ M] {m : ℕ}
  (Φ : M →ₗ[κ] (Fin m → κ))
def toS {A B : Type} [CommRing A] [Algebra κ A] [CommRing B] [Algebra κ B] [Algebra (TrivSqZeroExt κ M) B]
    [IsScalarTower κ (TrivSqZeroExt κ M) B] (f : SquareZeroFreeExtension Φ A →ₐ[κ] B)
    (hf : f.comp (sig Φ A) = IsScalarTower.toAlgHom κ (TrivSqZeroExt κ M) B) : SquareZeroFreeExtension Φ A →ₐ[TrivSqZeroExt κ M] B :=
  { f with commutes' := fun s => congrArg (fun u : TrivSqZeroExt κ M →ₐ[κ] B => u s) hf }
theorem toS_apply {A B : Type} [CommRing A] [Algebra κ A] [CommRing B] [Algebra κ B] [Algebra (TrivSqZeroExt κ M) B]
    [IsScalarTower κ (TrivSqZeroExt κ M) B] (f : SquareZeroFreeExtension Φ A →ₐ[κ] B)
    (hf : f.comp (sig Φ A) = IsScalarTower.toAlgHom κ (TrivSqZeroExt κ M) B) (u : SquareZeroFreeExtension Φ A) : toS Φ f hf u = f u := rfl
variable {A B : Type} [CommRing A] [Algebra κ A] [CommRing B] [Algebra κ B]
def gH (h : A →ₐ[κ] B) : (Fin m → A) →ₗ[κ] SquareZeroFreeExtension Φ B where
  toFun v := (inr (fun j => h (v j)) : TrivSqZeroExt B (Fin m → B))
  map_add' x y := by
    show inr _ = inr _ + inr _
    rw [← inr_add]; congr 1; funext j; simp
  map_smul' c x := by
    show inr _ = c • (inr _ : TrivSqZeroExt B (Fin m → B))
    rw [← inr_smul]; congr 1; funext j; simp
def universalMapOverField (h : A →ₐ[κ] B) : SquareZeroFreeExtension Φ A →ₐ[κ] SquareZeroFreeExtension Φ B :=
  lift ((squareZeroFreeInl Φ B).comp h) (gH Φ h) (fun x y => inr_mul_inr _ _ _)
    (fun r x => by
      show (inr _ : TrivSqZeroExt B (Fin m → B)) = inl (h r) * inr _
      rw [inl_mul_inr]; congr 1; funext j; simp)
    (fun r x => by
      show (inr _ : TrivSqZeroExt B (Fin m → B)) = inr _ * inl (h r)
      rw [inr_mul_inl]; congr 1; funext j; simp [mul_comm])
theorem universalMapOverField_inl (h : A →ₐ[κ] B) (a : A) : universalMapOverField Φ h (inl a : TrivSqZeroExt A (Fin m → A)) = squareZeroFreeInl Φ B (h a) :=
  lift_apply_inl _ _ _ _ _ _
theorem universalMapOverField_inr (h : A →ₐ[κ] B) (v : Fin m → A) :
    universalMapOverField Φ h (inr v : TrivSqZeroExt A (Fin m → A)) = (inr (fun j => h (v j)) : TrivSqZeroExt B (Fin m → B)) :=
  lift_apply_inr _ _ _ _ _ _
theorem universalMapOverField_sig (h : A →ₐ[κ] B) : (universalMapOverField Φ h).comp (sig Φ A) = sig Φ B := by
  refine algHom_ext fun x => ?_
  rw [AlgHom.comp_apply, sig_inr, sig_inr, gM_apply, gM_apply, universalMapOverField_inr]
  congr 1; funext j; simp
def umap (h : A →ₐ[κ] B) : SquareZeroFreeExtension Φ A →ₐ[TrivSqZeroExt κ M] SquareZeroFreeExtension Φ B := toS Φ (universalMapOverField Φ h) (by
  rw [universalMapOverField_sig]; exact AlgHom.ext fun s => rfl)
theorem umap_inlA (h : A →ₐ[κ] B) (a : A) : umap Φ h (squareZeroFreeInl Φ A a) = squareZeroFreeInl Φ B (h a) := by
  exact universalMapOverField_inl Φ h a
theorem umap_inr_eq_inr_map (h : A →ₐ[κ] B) (v : Fin m → A) :
    umap Φ h (inr v : TrivSqZeroExt A (Fin m → A)) = (inr (fun j => h (v j)) : TrivSqZeroExt B (Fin m → B)) := by
  exact universalMapOverField_inr Φ h v
def gP (μ : Fin m → B) : (Fin m → B) →ₗ[κ] B where
  toFun v := ∑ j, v j * μ j
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum]
def squareZeroFreeLift (μ : Fin m → B) (hμ : ∀ j k, μ j * μ k = 0) : SquareZeroFreeExtension Φ B →ₐ[κ] B :=
  lift (AlgHom.id κ B) (gP μ)
    (fun x y => by
      show (∑ j, x j * μ j) * (∑ k, y k * μ k) = 0
      rw [Finset.sum_mul_sum]
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
      rw [show x j * μ j * (y k * μ k) = x j * y k * (μ j * μ k) by ring, hμ, mul_zero])
    (fun r x => by
      show ∑ j, (r * x j) * μ j = r * ∑ j, x j * μ j
      rw [Finset.mul_sum]; simp [mul_assoc])
    (fun r x => by
      show ∑ j, (x j * r) * μ j = (∑ j, x j * μ j) * r
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring)
theorem squareZeroFreeLift_inl (μ : Fin m → B) (hμ : ∀ j k, μ j * μ k = 0) (b : B) : squareZeroFreeLift Φ μ hμ (squareZeroFreeInl Φ B b) = b := by
  exact lift_apply_inl _ _ _ _ _ _
theorem squareZeroFreeLift_inr (μ : Fin m → B) (hμ : ∀ j k, μ j * μ k = 0) (v : Fin m → B) :
    squareZeroFreeLift Φ μ hμ (inr v : TrivSqZeroExt B (Fin m → B)) = ∑ j, v j * μ j := by
  exact lift_apply_inr _ _ _ _ _ _
end maps
section lin
variable {κ : Type} [Field κ] {M : Type} [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M] [IsCentralScalar κ M]
  [Module.Finite κ M]
theorem coord_ex (I : Ideal (TrivSqZeroExt κ M)) (hI : I ≠ ⊤) : ∃ (m : ℕ) (Φ : M →ₗ[κ] (Fin m → κ)) (e : Fin m → M),
    (∀ a ∈ I, a.fst = 0 ∧ Φ a.snd = 0) ∧ ∀ x, (inr (x - ∑ j, Φ x j • e j) : TrivSqZeroExt κ M) ∈ I := by
  classical
  let N : Submodule κ M :=
    { carrier := {x | (inr x : TrivSqZeroExt κ M) ∈ I}
      add_mem' := fun {x y} hx hy => by
        show (inr (x + y) : TrivSqZeroExt κ M) ∈ I
        rw [inr_add]; exact I.add_mem hx hy
      zero_mem' := by show (inr 0 : TrivSqZeroExt κ M) ∈ I; rw [inr_zero]; exact I.zero_mem
      smul_mem' := fun c x hx => by
        show (inr (c • x) : TrivSqZeroExt κ M) ∈ I
        rw [inr_smul]; exact I.smul_of_tower_mem c hx }
  let b := Module.finBasis κ (M ⧸ N)
  let e : Fin (Module.finrank κ (M ⧸ N)) → M := fun j => Classical.choose (N.mkQ_surjective (b j))
  have he : ∀ j, N.mkQ (e j) = b j := fun j => Classical.choose_spec (N.mkQ_surjective (b j))
  refine ⟨Module.finrank κ (M ⧸ N), b.equivFun.toLinearMap ∘ₗ N.mkQ, e, fun a ha => ?_, fun x => ?_⟩
  · have h0 : a.fst = 0 := by
      by_contra h
      exact hI (Ideal.eq_top_of_isUnit_mem I ha (isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr h)))
    refine ⟨h0, ?_⟩
    have ha' : a.snd ∈ N := by
      show (inr a.snd : TrivSqZeroExt κ M) ∈ I
      have : (inr a.snd : TrivSqZeroExt κ M) = a := TrivSqZeroExt.ext h0.symm rfl
      rw [this]; exact ha
    simp [(Submodule.Quotient.mk_eq_zero N).mpr ha']
  · have : x - ∑ j, (b.equivFun.toLinearMap ∘ₗ N.mkQ) x j • e j ∈ N := by
      rw [← Submodule.Quotient.mk_eq_zero]
      show N.mkQ _ = 0
      rw [map_sub, map_sum]
      simp only [map_smul, he, LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [b.sum_equivFun, sub_self]
    exact this
end lin
section psi
variable {κ : Type} [Field κ] {M : Type} [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M] [IsCentralScalar κ M] {m : ℕ}
  (Φ : M →ₗ[κ] (Fin m → κ)) {B : Type} [CommRing B] [Algebra κ B] [Algebra (TrivSqZeroExt κ M) B]
  [IsScalarTower κ (TrivSqZeroExt κ M) B]
def liftImages (_Φ : M →ₗ[κ] (Fin m → κ)) (e : Fin m → M) : Fin m → B := fun j => algebraMap (TrivSqZeroExt κ M) B (inr (e j))
theorem muB_sq (e : Fin m → M) (j k : Fin m) : liftImages (B := B) Φ e j * liftImages Φ e k = 0 := by
  rw [liftImages, liftImages, ← map_mul, inr_mul_inr, map_zero]
theorem psi_comp (I : Ideal (TrivSqZeroExt κ M)) (hB : I ≤ RingHom.ker (algebraMap _ B)) (e : Fin m → M)
    (hE : ∀ x, (inr (x - ∑ j, Φ x j • e j) : TrivSqZeroExt κ M) ∈ I) :
    (squareZeroFreeLift Φ (liftImages Φ e) (muB_sq Φ e)).comp (sig Φ B) = IsScalarTower.toAlgHom κ (TrivSqZeroExt κ M) B := by
  refine algHom_ext fun x => ?_
  rw [AlgHom.comp_apply, sig_inr, gM_apply, squareZeroFreeLift_inr, IsScalarTower.coe_toAlgHom']
  have h := hB (hE x)
  have hs : (inr (∑ j, Φ x j • e j) : TrivSqZeroExt κ M) = ∑ j, inr (Φ x j • e j) := map_sum (inrHom κ M) _ _
  rw [RingHom.mem_ker, inr_sub, map_sub, sub_eq_zero, hs, map_sum] at h
  rw [h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inr_smul, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
  rfl
def psi (I : Ideal (TrivSqZeroExt κ M)) (hB : I ≤ RingHom.ker (algebraMap _ B)) (e : Fin m → M)
    (hE : ∀ x, (inr (x - ∑ j, Φ x j • e j) : TrivSqZeroExt κ M) ∈ I) : SquareZeroFreeExtension Φ B →ₐ[TrivSqZeroExt κ M] B :=
  toS Φ (squareZeroFreeLift Φ (liftImages Φ e) (muB_sq Φ e)) (psi_comp Φ I hB e hE)
theorem psi_inl (I : Ideal (TrivSqZeroExt κ M)) (hB : I ≤ RingHom.ker (algebraMap _ B)) (e : Fin m → M)
    (hE : ∀ x, (inr (x - ∑ j, Φ x j • e j) : TrivSqZeroExt κ M) ∈ I) (b : B) : psi Φ I hB e hE (squareZeroFreeInl Φ B b) = b :=
  squareZeroFreeLift_inl Φ (liftImages Φ e) (muB_sq Φ e) b
theorem sig_kill (I : Ideal (TrivSqZeroExt κ M)) (hI : ∀ a ∈ I, a.fst = 0 ∧ Φ a.snd = 0) (A : Type) [CommRing A]
    [Algebra κ A] : I ≤ RingHom.ker (algebraMap (TrivSqZeroExt κ M) (SquareZeroFreeExtension Φ A)) := fun a ha => by
  rw [RingHom.mem_ker, algebraMap_eq]
  have e : a = inr a.snd := TrivSqZeroExt.ext (hI a ha).1 rfl
  show sig Φ A a = 0
  rw [e, sig_inr, gM_apply, (hI a ha).2]
  simp only [Pi.zero_apply, map_zero]
  exact inr_zero A
end psi
end UnitaryVanishing.SquareZeroUniversalAlgebra
end
end
section
noncomputable section
namespace UnitaryVanishing.DerivationVanishingRank
open IsLocalRing
theorem der_zero {κ B : Type} [Field κ] [CommRing B] [Algebra κ B] [IsLocalRing B] (l : ℕ) [CharP κ l]
    (t : B) (ht : maximalIdeal B = Ideal.span {t}) (htl : t ^ l = 0) (D : Derivation κ B B) (hD : IsUnit (D t))
    (f : B) (hf : f ∈ maximalIdeal B) (hDf : D f = 0) : f = 0 := by
  classical
  by_contra hf0
  have hmem : ∀ y, y ∈ maximalIdeal B ↔ t ∣ y := fun y => by rw [ht, Ideal.mem_span_singleton]
  have hex : ∃ m, ¬ t ^ m ∣ f := ⟨l, fun h => hf0 (by rw [htl] at h; exact zero_dvd_iff.mp h)⟩
  set m := Nat.find hex with hm
  have hm1 : ¬ t ^ m ∣ f := Nat.find_spec hex
  have hm0 : m ≠ 0 := by intro h; rw [h, pow_zero] at hm1; exact hm1 (one_dvd _)
  have hm2 : m ≠ 1 := by intro h; rw [h, pow_one] at hm1; exact hm1 ((hmem f).1 hf)
  have hml : m ≤ l := Nat.find_min' hex (fun h => hf0 (by rw [htl] at h; exact zero_dvd_iff.mp h))
  have hmin : ∀ j < m, t ^ j ∣ f := fun j hj => by by_contra h; exact Nat.find_min hex hj h
  clear_value m
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hdv : t ^ n ∣ f := hmin n (by omega)
  obtain ⟨u, rfl⟩ := hdv
  have hu : IsUnit u := by
    by_contra hu
    have : u ∈ maximalIdeal B := hu
    obtain ⟨v, rfl⟩ := (hmem u).1 this
    exact hm1 ⟨v, by ring⟩
  have hn0 : n ≠ 0 := by omega
  have hnl : n < l := by omega
  have hnk : ((n : κ)) ≠ 0 := by
    intro h; rw [CharP.cast_eq_zero_iff κ l] at h; exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) h) (by omega)
  have hnB : IsUnit ((n : B)) := by
    have : ((n : B)) = algebraMap κ B (n : κ) := by simp
    rw [this]; exact (IsUnit.mk0 _ hnk).map _
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hD2 : D (t ^ (k + 1) * u) = t ^ (k + 1) * D u + (((k + 1 : ℕ) : B) * t ^ k * D t) * u := by
    rw [Derivation.leibniz, Derivation.leibniz_pow]; simp [smul_eq_mul]; ring
  rw [hDf] at hD2
  set c := (((k + 1 : ℕ) : B) * u * D t) with hc
  have hcu : IsUnit c := (hnB.mul hu).mul hD
  have heq : t ^ k * c = t ^ k * (- (t * D u)) := by
    have : t ^ k * c + t ^ k * (t * D u) = 0 := by rw [hD2]; rw [hc]; ring
    linear_combination this
  have hk : t ^ k = t ^ k * (t * (- D u * hcu.unit⁻¹)) := by
    calc t ^ k = t ^ k * c * hcu.unit⁻¹ := by rw [mul_assoc, IsUnit.mul_val_inv, mul_one]
      _ = _ := by rw [heq]; ring
  have hunit : IsUnit (1 - t * (- D u * hcu.unit⁻¹)) := by
    apply IsLocalRing.isUnit_one_sub_self_of_mem_nonunits
    exact (hmem _).2 ⟨_, rfl⟩
  have h0 : t ^ k = 0 := by
    have : t ^ k * (1 - t * (- D u * hcu.unit⁻¹)) = 0 := by rw [mul_sub, mul_one, ← hk, sub_self]
    exact (hunit.mul_left_eq_zero).1 this
  exact hf0 (by rw [pow_succ, h0]; ring)
open LinearMap Module.End in
theorem pow_rank {κ B : Type} [Field κ] [CommRing B] [Algebra κ B] [IsLocalRing B] [FiniteDimensional κ B]
    (t : B) (ht : t ∈ maximalIdeal B) : t ^ Module.finrank κ B = 0 := by
  have : IsArtinianRing B := IsArtinianRing.of_finite κ B
  obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := B)
  have hj : (⊥ : Ideal B).jacobson = maximalIdeal B := IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top
  rw [hj] at hn
  have htn : t ^ n = 0 := by
    have : t ^ n ∈ maximalIdeal B ^ n := Ideal.pow_mem_pow ht n
    rw [hn] at this; exact (Submodule.mem_bot B).1 this
  have h1 : (1 : B) ∈ LinearMap.ker ((LinearMap.mulLeft κ t) ^ n) := by
    rw [LinearMap.mem_ker, LinearMap.pow_mulLeft, LinearMap.mulLeft_apply, mul_one]; exact htn
  have h2 := ker_pow_le_ker_pow_finrank (LinearMap.mulLeft κ t) n h1
  rw [LinearMap.mem_ker, LinearMap.pow_mulLeft, LinearMap.mulLeft_apply, mul_one] at h2
  exact h2
theorem der_zero_rank {κ B : Type} [Field κ] [CommRing B] [Algebra κ B] [IsLocalRing B] [FiniteDimensional κ B]
    (l : ℕ) [CharP κ l] (hB : Module.finrank κ B = l) (t : B) (ht : maximalIdeal B = Ideal.span {t})
    (D : Derivation κ B B) (hD : IsUnit (D t)) (f : B) (hf : f ∈ maximalIdeal B) (hDf : D f = 0) : f = 0 :=
  der_zero l t ht (by rw [← hB]; exact pow_rank t (by rw [ht]; exact Ideal.mem_span_singleton_self t)) D hD f hf hDf
end UnitaryVanishing.DerivationVanishingRank
end
end
section
open Polynomial Finset
noncomputable section
namespace UnitaryVanishing
namespace SubsetMonomialSymmetricIdentity

def mA (n : ℕ) (I : Finset (Fin n)) : MvPolynomial (Fin n) ℤ := ∏ i ∈ I, MvPolynomial.X i
def fB (n b : ℕ) : (MvPolynomial (Fin n) ℤ)[X] := ∏ I ∈ powersetCard b univ, (X - C (mA n I))

theorem fB_map_rename_perm (n b : ℕ) (σ : Equiv.Perm (Fin n)) :
    (fB n b).map (MvPolynomial.rename σ).toRingHom = fB n b := by
  rw [fB, Polynomial.map_prod]
  refine prod_nbij' (fun I => I.map σ.toEmbedding) (fun I => I.map σ.symm.toEmbedding) ?_ ?_ ?_ ?_ ?_
  · intro I hI
    simp only [mem_powersetCard] at hI ⊢
    exact ⟨subset_univ _, by rw [card_map]; exact hI.2⟩
  · intro I hI
    simp only [mem_powersetCard] at hI ⊢
    exact ⟨subset_univ _, by rw [card_map]; exact hI.2⟩
  · intro I _
    ext i; simp [mem_map_equiv]
  · intro I _
    ext i; simp [mem_map_equiv]
  · intro I _
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, mA, mA, prod_map]
    simp [map_prod]

theorem exists_aeval_esymm_eq_fB_coeff (n b k : ℕ) : ∃ q : MvPolynomial (Fin n) ℤ,
    MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm (Fin n) ℤ (i + 1)) q = (fB n b).coeff k := by
  have hs : ((fB n b).coeff k).IsSymmetric := fun σ => by
    have := congrArg (fun p => p.coeff k) (fB_map_rename_perm n b σ)
    simpa [Polynomial.coeff_map] using this
  obtain ⟨q, hq⟩ := MvPolynomial.esymmAlgHom_surjective ℤ (σ := Fin n) (n := n) (by simp) ⟨_, hs⟩
  exact ⟨q, by rw [← MvPolynomial.esymmAlgHom_apply, hq]⟩

theorem cnt_eq (n b : ℕ) (i j : Fin n) :
    #((powersetCard b univ).filter (i ∈ ·)) = #((powersetCard b univ).filter (j ∈ ·)) := by
  refine card_nbij' (fun I => I.map (Equiv.swap i j).toEmbedding) (fun I => I.map (Equiv.swap i j).toEmbedding)
    ?_ ?_ ?_ ?_
  · intro I hI
    simp only [coe_filter, Set.mem_ofPred_eq, mem_powersetCard] at hI ⊢
    refine ⟨⟨subset_univ _, by rw [card_map]; exact hI.1.2⟩, ?_⟩
    rw [mem_map_equiv]; simpa using hI.2
  · intro I hI
    simp only [coe_filter, Set.mem_ofPred_eq, mem_powersetCard] at hI ⊢
    refine ⟨⟨subset_univ _, by rw [card_map]; exact hI.1.2⟩, ?_⟩
    rw [mem_map_equiv]; simpa using hI.2
  · intro I _
    ext x; simp [mem_map_equiv]
  · intro I _
    ext x; simp [mem_map_equiv]

theorem prod_powersetCard_mA_eq_pow (n b : ℕ) (i0 : Fin n) :
    ∏ I ∈ powersetCard b univ, mA n I = mA n univ ^ #((powersetCard b univ).filter (i0 ∈ ·)) := by
  unfold mA
  rw [prod_comm' (t' := univ) (s' := fun i => (powersetCard b univ).filter (i ∈ ·))
    (fun I i => by simp [mem_filter])]
  rw [← prod_pow]
  refine prod_congr rfl fun i _ => ?_
  rw [prod_const, cnt_eq n b i i0]

theorem invSym (n b : ℕ) (hn : 0 < n) (hbn : b ≤ n) : ∃ (c D : ℕ) (q : ℕ → MvPolynomial (Fin n) ℤ),
    mA n {i | i.val < b} * ∑ k ∈ range D,
      MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm (Fin n) ℤ (i + 1)) (q k) * mA n {i | i.val < b} ^ k =
      mA n univ ^ c := by
  have hS : ({i | i.val < b} : Finset (Fin n)) ∈ powersetCard b univ := by
    rw [mem_powersetCard]
    exact ⟨subset_univ _, by rw [Fin.card_filter_val_lt]; omega⟩
  choose q hq using fun k => exists_aeval_esymm_eq_fB_coeff n b k
  set z := mA n {i | i.val < b}
  set s : MvPolynomial (Fin n) ℤ := (-1) ^ #(powersetCard b (univ : Finset (Fin n)))
  set c := #((powersetCard b univ).filter ((⟨0, hn⟩ : Fin n) ∈ ·))
  have h0 : (fB n b).eval z = 0 := by
    rw [fB, eval_prod]; exact prod_eq_zero hS (by simp [z])
  have hc0 : (fB n b).coeff 0 = s * mA n univ ^ c := by
    rw [coeff_zero_eq_eval_zero, fB, eval_prod, ← prod_powersetCard_mA_eq_pow n b ⟨0, hn⟩]
    simp only [eval_sub, eval_X, eval_C, zero_sub]
    rw [prod_neg]
  rw [(fB n b).as_sum_range_C_mul_X_pow, eval_finsetSum, sum_range_succ'] at h0
  simp only [eval_mul, eval_C, eval_pow, eval_X, pow_zero, mul_one] at h0
  have hs : s * s = 1 := by rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  refine ⟨c, (fB n b).natDegree, fun k => -s * q (k + 1), ?_⟩
  simp only [map_mul, map_neg, map_pow, map_one, hq, s]
  rw [hc0] at h0
  have e1 : z * ∑ k ∈ range (fB n b).natDegree, -s * (fB n b).coeff (k + 1) * z ^ k =
      -s * ∑ k ∈ range (fB n b).natDegree, (fB n b).coeff (k + 1) * z ^ (k + 1) := by
    rw [mul_sum, mul_sum]; refine sum_congr rfl fun k _ => ?_; ring
  simp only [s] at e1 h0 hs
  rw [e1]
  linear_combination (-(-1 : MvPolynomial (Fin n) ℤ) ^ #(powersetCard b (univ : Finset (Fin n)))) * h0 +
    mA n univ ^ c * hs

end SubsetMonomialSymmetricIdentity
end UnitaryVanishing
end
end
