import Mathlib
import Gln.ZilberPink.ModularEffective.Geometric.WeakZilberPink

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularEffective.C

open ZilberPinkModularCurves ZilberPinkModular ModularCurvesEffective MvPolynomial
open ZilberPinkTori (td)

noncomputable section

abbrev Ixw (n : ℕ) : Type := (Fin n × Fin 9) ⊕ Option (Fin n)

def weakZilberPinkPoint {n : ℕ} (t P Q R : Fin n → ℂ) (w : Option (Fin n) → ℂ) (g : Fin n → Fin 4 → ℂ) : Ixw n → ℂ :=
  Sum.elim (fun p => ![t p.1, P p.1, Q p.1, R p.1, jInvariantOfEisenstein Q R p.1, g p.1 0, g p.1 1, g p.1 2, g p.1 3] p.2) w

def restrictDerivation {K k : IntermediateField ℚ ℂ} (h : K ≤ k) (D : Derivation k ℂ ℂ) : Derivation K ℂ ℂ where
  toFun := D
  map_add' := D.map_add
  map_smul' := fun c z => show D ((c : ℂ) * z) = (c : ℂ) * D z by
    have h0 : D (c : ℂ) = 0 := D.map_algebraMap (⟨c, h c.2⟩ : k)
    rw [Derivation.leibniz, h0]
    simp
  map_one_eq_zero' := D.map_one_eq_zero
  leibniz' := D.leibniz

theorem derivationRestrict_apply {K k : IntermediateField ℚ ℂ} (h : K ≤ k) (D : Derivation k ℂ ℂ) (z : ℂ) :
    restrictDerivation h D z = D z := rfl

section Deg
variable {σ R : Type} [CommRing R]
theorem totalDegree_sub_le_of_le₂ {p q : MvPolynomial σ R} {a : ℕ} (hp : p.totalDegree ≤ a) (hq : q.totalDegree ≤ a) :
    (p - q).totalDegree ≤ a := (totalDegree_sub p q).trans (max_le hp hq)
theorem totalDegree_add_le_of_le₂ {p q : MvPolynomial σ R} {a : ℕ} (hp : p.totalDegree ≤ a) (hq : q.totalDegree ≤ a) :
    (p + q).totalDegree ≤ a := (totalDegree_add p q).trans (max_le hp hq)
theorem totalDegree_mul_le_of_add_le {p q : MvPolynomial σ R} (a b : ℕ) {c : ℕ} (hp : p.totalDegree ≤ a) (hq : q.totalDegree ≤ b)
    (h : a + b ≤ c) : (p * q).totalDegree ≤ c := (totalDegree_mul p q).trans ((add_le_add hp hq).trans h)
theorem totalDegree_pow_le_of_mul_le {p : MvPolynomial σ R} (a m : ℕ) {c : ℕ} (hp : p.totalDegree ≤ a) (h : m * a ≤ c) :
    (p ^ m).totalDegree ≤ c := (totalDegree_pow p m).trans ((Nat.mul_le_mul_left m hp).trans h)
theorem totalDegree_X_le_of_one_le [Nontrivial R] (j : σ) {c : ℕ} (h : 1 ≤ c) : (X j : MvPolynomial σ R).totalDegree ≤ c := by
  rw [totalDegree_X]
  exact h
theorem totalDegree_C_le (r : R) {c : ℕ} : (C r : MvPolynomial σ R).totalDegree ≤ c := by
  rw [totalDegree_C]
  exact Nat.zero_le _
end Deg

theorem bound_ex (n δ : ℕ) (hδ : 2 ≤ δ) :
    (δ + 2 * (10 * n + 1) + 4) ^ (4 * (2 * (10 * n + 1)) + 8) ^ 2 ^ (2 * (10 * n + 1)) ≤ δ ^ ex n := by
  have h2 : ∀ m : ℕ, m + 1 ≤ 2 ^ m := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ]; omega
  set a := 2 * (10 * n + 1) with ha
  have hδ0 : 0 < δ := by omega
  have hB : δ + a + 4 ≤ δ ^ (a + 5) := by
    have h3 : a + 4 + 1 ≤ 2 ^ (a + 4) := h2 _
    calc δ + a + 4 ≤ δ * (a + 5) := by nlinarith
      _ ≤ δ * 2 ^ (a + 4) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ δ * δ ^ (a + 4) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hδ _)
      _ = δ ^ (a + 5) := by ring
  have hn := h2 n
  have hc : 4 * a + 8 ≤ 2 ^ (n + 7) := by
    rw [pow_add]
    norm_num
    omega
  have hE : (4 * a + 8) ^ 2 ^ a ≤ 2 ^ ((n + 7) * 2 ^ a) := by
    rw [pow_mul 2 (n + 7) (2 ^ a)]
    exact Nat.pow_le_pow_left hc _
  have hd : (n + 7) * (2 ^ a + 1) ≤ 2 ^ 2 ^ (n + 8) := by
    have h4 : n + 7 ≤ 2 ^ (n + 3) := by rw [pow_add]; norm_num; omega
    have h5 : 2 ^ a + 1 ≤ 2 ^ (a + 1) := by
      rw [pow_succ]
      have := Nat.one_le_two_pow (n := a)
      omega
    have h6 : n + 3 + (a + 1) ≤ 2 ^ (n + 8) := by rw [pow_add]; norm_num; omega
    calc (n + 7) * (2 ^ a + 1) ≤ 2 ^ (n + 3) * 2 ^ (a + 1) := Nat.mul_le_mul h4 h5
      _ = 2 ^ (n + 3 + (a + 1)) := (pow_add 2 (n + 3) (a + 1)).symm
      _ ≤ 2 ^ 2 ^ (n + 8) := Nat.pow_le_pow_right (by norm_num) h6
  have hex : ModularEffective.ex n = 2 ^ 2 ^ 2 ^ (n + 8) := rfl
  calc (δ + a + 4) ^ (4 * a + 8) ^ 2 ^ a ≤ (δ ^ (a + 5)) ^ (4 * a + 8) ^ 2 ^ a := Nat.pow_le_pow_left hB _
    _ = δ ^ ((a + 5) * (4 * a + 8) ^ 2 ^ a) := by rw [← pow_mul]
    _ ≤ δ ^ ModularEffective.ex n := Nat.pow_le_pow_right hδ0 (by
        rw [hex]
        calc (a + 5) * (4 * a + 8) ^ 2 ^ a ≤ 2 ^ (n + 7) * 2 ^ ((n + 7) * 2 ^ a) := Nat.mul_le_mul (by omega) hE
          _ = 2 ^ ((n + 7) * (2 ^ a + 1)) := by rw [← pow_add]; congr 1; ring
          _ ≤ 2 ^ 2 ^ 2 ^ (n + 8) := Nat.pow_le_pow_right (by norm_num) hd)

theorem weakZilberPinkData_of (hdefd : DifferentialDeformationProperty) (hlog : ModularLogarithms) : WeakZilberPinkData := by
  intro n δ K k x J T1 I hKk pos hδ
  classical
  have hkc := pos.cnt
  have hKc : Countable K :=
    Function.Injective.countable (f := fun c : K => (⟨c, hKk c.2⟩ : k))
      (fun a b h => Subtype.ext (congrArg (fun z : k => (z : ℂ)) h))
  obtain ⟨D, t, P, Q, R, w, a, g, hxr, hper⟩ := hlog n k x J T1 I pos
  have hcard : 2 * Fintype.card (Ixw n) ≤ 2 * (10 * n + 1) := by
    simp only [Ixw, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
    omega
  obtain ⟨δ1, η, D', hδ01, hδ1, hdfm⟩ := hdefd K (Ixw n) (2 * (10 * n + 1)) (δ + 2 * (10 * n + 1) + 4)
    (weakZilberPinkPoint t P Q R w g) (restrictDerivation hKk D) hKc hcard (by omega) (by omega)
  obtain ⟨Ck, D'', hC, hD'', hCalg, hCac⟩ := ModularEffective.R.exists_constants_field_of_derivation D'
  set y := weakZilberPinkPoint t P Q R w g with hydef
  set YY : Ixw n ⊕ Ixw n → ℂ := Sum.elim η fun j => D' (η j) with hYY
  set ZZ : Ixw n ⊕ Ixw n → ℂ := Sum.elim y fun j => restrictDerivation hKk D (y j) with hZZ
  have fwd : ∀ G : MvPolynomial (Ixw n ⊕ Ixw n) K, G.totalDegree ≤ 4 → aeval ZZ G = 0 → aeval YY G = 0 :=
    fun G hG hz => hdfm.2.1 G (hG.trans (by omega)) hz
  have bwd : ∀ G : MvPolynomial (Ixw n ⊕ Ixw n) K, aeval YY G = 0 → aeval ZZ G = 0 := fun G hz => hdfm.1 G hz
  let vX : Ixw n → MvPolynomial (Ixw n ⊕ Ixw n) K := fun j => X (Sum.inl j)
  let dX : Ixw n → MvPolynomial (Ixw n ⊕ Ixw n) K := fun j => X (Sum.inr j)
  have hvY : ∀ j, aeval YY (vX j) = η j := fun j => by simp [vX, YY]
  have hdY : ∀ j, aeval YY (dX j) = D' (η j) := fun j => by simp [dX, YY]
  have hvZ : ∀ j, aeval ZZ (vX j) = y j := fun j => by simp [vX, ZZ]
  have hdZ : ∀ j, aeval ZZ (dX j) = D (y j) := fun j => by simp [dX, ZZ, derivationRestrict_apply]
  let c9 : Fin n → Fin 9 → Ixw n := fun i e => Sum.inl (i, e)
  have yv : ∀ i, y (c9 i 0) = t i ∧ y (c9 i 1) = P i ∧ y (c9 i 2) = Q i ∧ y (c9 i 3) = R i ∧
      y (c9 i 4) = jInvariantOfEisenstein Q R i ∧ y (c9 i 5) = g i 0 ∧ y (c9 i 6) = g i 1 ∧ y (c9 i 7) = g i 2 ∧
      y (c9 i 8) = g i 3 := fun i => by simp [hydef, weakZilberPinkPoint, c9]
  have yw : ∀ o, y (Sum.inr o) = w o := fun o => rfl
  have hQR' : ∀ i, η (c9 i 2) ^ 3 ≠ η (c9 i 3) ^ 2 := by
    intro i h0
    have h1 := bwd (vX (c9 i 2) ^ 3 - vX (c9 i 3) ^ 2) (by
      simp only [map_sub, map_pow, hvY]
      rw [h0, sub_self])
    simp only [map_sub, map_pow, hvZ, (yv i).2.2.1, (yv i).2.2.2.1] at h1
    exact (hper i).1.1 (sub_eq_zero.mp h1)
  have hDt' : ∀ i, i ∉ J → D' (η (c9 i 0)) ≠ 0 := by
    intro i hi h0
    have h1 := bwd (dX (c9 i 0)) (by rw [hdY]; exact h0)
    rw [hdZ, (yv i).1] at h1
    exact hi (((hper i).2.1).mp h1)
  have hden' : ∀ i, i ∉ J → η (c9 i 7) * η (Sum.inr (a i)) + η (c9 i 8) ≠ 0 := by
    intro i hi h0
    have h1 := bwd (vX (c9 i 7) * vX (Sum.inr (a i)) + vX (c9 i 8)) (by
      simp only [map_add, map_mul, hvY]
      exact h0)
    simp only [map_add, map_mul, hvZ, (yv i).2.2.2.2.2.2.2.1, (yv i).2.2.2.2.2.2.2.2, yw] at h1
    exact ((hper i).2.2.2 hi).2.1 h1
  have hx' : ∀ i, η (c9 i 4) * (η (c9 i 2) ^ 3 - η (c9 i 3) ^ 2) - 1728 * η (c9 i 2) ^ 3 = 0 := by
    intro i
    have hdeg : (vX (c9 i 4) * (vX (c9 i 2) ^ 3 - vX (c9 i 3) ^ 2) -
        MvPolynomial.C 1728 * vX (c9 i 2) ^ 3).totalDegree ≤ 4 := by
      apply totalDegree_sub_le_of_le₂
      · refine totalDegree_mul_le_of_add_le 1 3 (totalDegree_X_le_of_one_le _ le_rfl) ?_ le_rfl
        exact totalDegree_sub_le_of_le₂ (totalDegree_pow_le_of_mul_le 1 3 (totalDegree_X_le_of_one_le _ le_rfl) le_rfl) (totalDegree_pow_le_of_mul_le 1 2 (totalDegree_X_le_of_one_le _ le_rfl) (by norm_num))
      · exact totalDegree_mul_le_of_add_le 0 3 (totalDegree_C_le _) (totalDegree_pow_le_of_mul_le 1 3 (totalDegree_X_le_of_one_le _ le_rfl) le_rfl) (by norm_num)
    have hz : aeval ZZ (vX (c9 i 4) * (vX (c9 i 2) ^ 3 - vX (c9 i 3) ^ 2) -
        MvPolynomial.C 1728 * vX (c9 i 2) ^ 3) = 0 := by
      simp only [map_sub, map_mul, map_pow, hvZ, aeval_C, (yv i).2.2.1, (yv i).2.2.2.1, (yv i).2.2.2.2.1]
      have hne : Q i ^ 3 - R i ^ 2 ≠ 0 := sub_ne_zero.mpr (hper i).1.1
      rw [jInvariantOfEisenstein, div_mul_cancel₀ _ hne]
      have e : ((1728 : K) : ℂ) = 1728 := map_ofNat (algebraMap K ℂ) 1728
      simp only [IntermediateField.algebraMap_apply, e]
      ring
    have h1 := fwd _ hdeg hz
    simp only [map_sub, map_mul, map_pow, hvY, aeval_C, IntermediateField.algebraMap_apply] at h1
    have e : ((1728 : K) : ℂ) = 1728 := map_ofNat (algebraMap K ℂ) 1728
    rw [e] at h1
    exact h1
  have e4 : ((4 : K) : ℂ) = 4 := map_ofNat (algebraMap K ℂ) 4
  have e6 : ((6 : K) : ℂ) = 6 := map_ofNat (algebraMap K ℂ) 6
  have r1 : ∀ i, D' (η (c9 i 1)) = D' (η (c9 i 0)) * (η (c9 i 1) ^ 2 - η (c9 i 2)) := by
    intro i
    have h1 := fwd (dX (c9 i 1) - dX (c9 i 0) * (vX (c9 i 1) ^ 2 - vX (c9 i 2)))
      (totalDegree_sub_le_of_le₂ (totalDegree_X_le_of_one_le _ (by norm_num)) (totalDegree_mul_le_of_add_le 1 2 (totalDegree_X_le_of_one_le _ le_rfl)
        (totalDegree_sub_le_of_le₂ (totalDegree_pow_le_of_mul_le 1 2 (totalDegree_X_le_of_one_le _ le_rfl) le_rfl) (totalDegree_X_le_of_one_le _ (by norm_num))) (by norm_num)))
      (by
        simp only [map_sub, map_mul, map_pow, hvZ, hdZ, (yv i).1, (yv i).2.1, (yv i).2.2.1]
        rw [(hper i).1.2.1]
        ring)
    simp only [map_sub, map_mul, map_pow, hvY, hdY] at h1
    exact sub_eq_zero.mp h1
  have r2 : ∀ i, D' (η (c9 i 2)) = D' (η (c9 i 0)) * (4 * (η (c9 i 1) * η (c9 i 2) - η (c9 i 3))) := by
    intro i
    have h1 := fwd (dX (c9 i 2) - dX (c9 i 0) * (MvPolynomial.C 4 * (vX (c9 i 1) * vX (c9 i 2) - vX (c9 i 3))))
      (totalDegree_sub_le_of_le₂ (totalDegree_X_le_of_one_le _ (by norm_num)) (totalDegree_mul_le_of_add_le 1 2 (totalDegree_X_le_of_one_le _ le_rfl)
        (totalDegree_mul_le_of_add_le 0 2 (totalDegree_C_le _) (totalDegree_sub_le_of_le₂ (totalDegree_mul_le_of_add_le 1 1 (totalDegree_X_le_of_one_le _ le_rfl) (totalDegree_X_le_of_one_le _ le_rfl) le_rfl) (totalDegree_X_le_of_one_le _ (by norm_num)))
          le_rfl) (by norm_num)))
      (by
        simp only [map_sub, map_mul, map_pow, hvZ, hdZ, aeval_C, IntermediateField.algebraMap_apply, e4,
          (yv i).1, (yv i).2.1, (yv i).2.2.1, (yv i).2.2.2.1]
        rw [(hper i).1.2.2.1]
        ring)
    simp only [map_sub, map_mul, map_pow, hvY, hdY, aeval_C, IntermediateField.algebraMap_apply, e4] at h1
    exact sub_eq_zero.mp h1
  have r3 : ∀ i, D' (η (c9 i 3)) = D' (η (c9 i 0)) * (6 * (η (c9 i 1) * η (c9 i 3) - η (c9 i 2) ^ 2)) := by
    intro i
    have h1 := fwd (dX (c9 i 3) - dX (c9 i 0) * (MvPolynomial.C 6 * (vX (c9 i 1) * vX (c9 i 3) - vX (c9 i 2) ^ 2)))
      (totalDegree_sub_le_of_le₂ (totalDegree_X_le_of_one_le _ (by norm_num)) (totalDegree_mul_le_of_add_le 1 2 (totalDegree_X_le_of_one_le _ le_rfl)
        (totalDegree_mul_le_of_add_le 0 2 (totalDegree_C_le _) (totalDegree_sub_le_of_le₂ (totalDegree_mul_le_of_add_le 1 1 (totalDegree_X_le_of_one_le _ le_rfl) (totalDegree_X_le_of_one_le _ le_rfl) le_rfl)
          (totalDegree_pow_le_of_mul_le 1 2 (totalDegree_X_le_of_one_le _ le_rfl) le_rfl)) le_rfl) (by norm_num)))
      (by
        simp only [map_sub, map_mul, map_pow, hvZ, hdZ, aeval_C, IntermediateField.algebraMap_apply, e6,
          (yv i).1, (yv i).2.1, (yv i).2.2.1, (yv i).2.2.2.1]
        rw [(hper i).1.2.2.2]
        ring)
    simp only [map_sub, map_mul, map_pow, hvY, hdY, aeval_C, IntermediateField.algebraMap_apply, e6] at h1
    exact sub_eq_zero.mp h1
  have hg' : ∀ i (e : Fin 4), D' (η (c9 i (e.natAdd 5))) = 0 := by
    intro i e
    have h1 := fwd (dX (c9 i (e.natAdd 5))) (totalDegree_X_le_of_one_le _ (by norm_num)) (by
      rw [hdZ]
      fin_cases e
      · show D (y (c9 i 5)) = 0
        rw [(yv i).2.2.2.2.2.1]; exact (hper i).2.2.1 0
      · show D (y (c9 i 6)) = 0
        rw [(yv i).2.2.2.2.2.2.1]; exact (hper i).2.2.1 1
      · show D (y (c9 i 7)) = 0
        rw [(yv i).2.2.2.2.2.2.2.1]; exact (hper i).2.2.1 2
      · show D (y (c9 i 8)) = 0
        rw [(yv i).2.2.2.2.2.2.2.2]; exact (hper i).2.2.1 3)
    rwa [hdY] at h1
  have hmob : ∀ i, i ∉ J → η (c9 i 0) * (η (c9 i 7) * η (Sum.inr (a i)) + η (c9 i 8)) =
      η (c9 i 5) * η (Sum.inr (a i)) + η (c9 i 6) := by
    intro i hi
    have h1 := fwd (vX (c9 i 0) * (vX (c9 i 7) * vX (Sum.inr (a i)) + vX (c9 i 8)) -
        (vX (c9 i 5) * vX (Sum.inr (a i)) + vX (c9 i 6)))
      (totalDegree_sub_le_of_le₂ (totalDegree_mul_le_of_add_le 1 2 (totalDegree_X_le_of_one_le _ le_rfl) (totalDegree_add_le_of_le₂ (totalDegree_mul_le_of_add_le 1 1 (totalDegree_X_le_of_one_le _ le_rfl) (totalDegree_X_le_of_one_le _ le_rfl) le_rfl)
        (totalDegree_X_le_of_one_le _ (by norm_num))) (by norm_num))
        (totalDegree_add_le_of_le₂ (totalDegree_mul_le_of_add_le 1 1 (totalDegree_X_le_of_one_le _ le_rfl) (totalDegree_X_le_of_one_le _ le_rfl) (by norm_num)) (totalDegree_X_le_of_one_le _ (by norm_num))))
      (by
        simp only [map_sub, map_mul, map_add, hvZ, yw, (yv i).1, (yv i).2.2.2.2.2.1, (yv i).2.2.2.2.2.2.1,
          (yv i).2.2.2.2.2.2.2.1, (yv i).2.2.2.2.2.2.2.2]
        rw [((hper i).2.2.2 hi).2.2]
        ring)
    simp only [map_sub, map_mul, map_add, hvY] at h1
    exact sub_eq_zero.mp h1
  have hx0 : ∀ i, i ∈ J → D' (η (c9 i 4)) = 0 := by
    intro i hi
    obtain ⟨C0, -, hC0, -⟩ := ModularEffective.R.exists_constants_field_of_derivation D
    have hDt0 : D (t i) = 0 := ((hper i).2.1).mpr hi
    have hQ0 : Q i ∈ C0 := (hC0 _).mpr (by rw [(hper i).1.2.2.1, hDt0, zero_mul])
    have hR0 : R i ∈ C0 := (hC0 _).mpr (by rw [(hper i).1.2.2.2, hDt0, zero_mul])
    have hxm : jInvariantOfEisenstein Q R i ∈ C0 := by
      rw [jInvariantOfEisenstein]
      exact div_mem (mul_mem (ofNat_mem C0 1728) (pow_mem hQ0 3)) (sub_mem (pow_mem hQ0 3) (pow_mem hR0 2))
    have h1 := fwd (dX (c9 i 4)) (totalDegree_X_le_of_one_le _ (by norm_num)) (by
      rw [hdZ, (yv i).2.2.2.2.1]
      exact (hC0 _).mp hxm)
    rwa [hdY] at h1
  have hc := ModularEffective.R.isBoundedDeformation_comp (f := fun i : Fin n => (Sum.inl (c9 i 4) : Ixw n ⊕ Ixw n))
    (fun i j h => by simpa [c9] using h) hdfm
  have e1 : (YY ∘ fun i : Fin n => (Sum.inl (c9 i 4) : Ixw n ⊕ Ixw n)) = fun i => η (c9 i 4) := rfl
  have e2 : (ZZ ∘ fun i : Fin n => (Sum.inl (c9 i 4) : Ixw n ⊕ Ixw n)) = jInvariantOfEisenstein Q R :=
    funext fun i => (yv i).2.2.2.2.1
  rw [e1, e2] at hc
  refine ⟨δ1, Ck, D'', fun i => η (c9 i 0), fun i => η (c9 i 1), fun i => η (c9 i 2), fun i => η (c9 i 3),
    fun o => η (Sum.inr o), a, fun i => η (c9 i 4), hδ1.trans (bound_ex n δ hδ), ?_, hCac, ?_, ?_, ?_, ?_,
    hQR', ?_, ?_, ?_⟩
  · intro z
    rw [hC z, hD'']
  · intro c
    exact (hC _).mpr (D'.map_algebraMap c)
  · refine ⟨fun G hG => ?_, fun G hd hG => ?_, hc.2.2⟩
    · have h1 := hc.1 G hG
      have h2 := (hxr (MvPolynomial.map (IntermediateField.inclusion hKk : K →+* k) G)).mp
        (by rw [ZilberPinkModular.Z.ArcsAndGenericRelations.aeval_map_incl]; exact h1)
      rwa [ZilberPinkModular.Z.ArcsAndGenericRelations.aeval_map_incl] at h2
    · have h1 := (hxr (MvPolynomial.map (IntermediateField.inclusion hKk : K →+* k) G)).mpr
        (by rw [ZilberPinkModular.Z.ArcsAndGenericRelations.aeval_map_incl]; exact hG)
      rw [ZilberPinkModular.Z.ArcsAndGenericRelations.aeval_map_incl] at h1
      exact hc.2.1 G (hd.trans (by omega)) h1
  · funext i
    show η (c9 i 4) = 1728 * η (c9 i 2) ^ 3 / (η (c9 i 2) ^ 3 - η (c9 i 3) ^ 2)
    rw [eq_div_iff (sub_ne_zero.mpr (hQR' i))]
    linear_combination hx' i
  · intro i hi
    rw [hD'']
    exact hDt' i hi
  · intro i
    rw [hD'']
    exact ⟨r1 i, r2 i, r3 i⟩
  · intro i hi
    exact (hC _).mpr (hx0 i hi)
  · intro i hi
    refine ⟨((hper i).2.2.2 hi).1, ?_⟩
    have b1 : ∀ e : Fin 4, η (c9 i (e.natAdd 5)) ∈ IntermediateField.adjoin Ck {η (Sum.inr (a i))} := fun e =>
      IntermediateField.algebraMap_mem _ (⟨_, (hC _).mpr (hg' i e)⟩ : Ck)
    have b2 := IntermediateField.mem_adjoin_simple_self Ck (η (Sum.inr (a i)))
    have ht : η (c9 i 0) = (η (c9 i 5) * η (Sum.inr (a i)) + η (c9 i 6)) /
        (η (c9 i 7) * η (Sum.inr (a i)) + η (c9 i 8)) := eq_div_of_mul_eq (hden' i hi) (hmob i hi)
    show η (c9 i 0) ∈ _
    rw [ht]
    exact div_mem (add_mem (mul_mem (b1 0) b2) (b1 1)) (add_mem (mul_mem (b1 2) b2) (b1 3))

theorem weakZilberPink_of_modularLogarithms : DifferentialDeformationProperty → RationalStatement → ModularLogarithms → EffectiveModularPolynomials → ZilberPinkAuxStatement := weakZilberPink_of_weakZilberPinkData weakZilberPinkData_of

end

end ModularEffective.C
