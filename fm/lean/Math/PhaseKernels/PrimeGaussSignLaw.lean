import PhaseKernels.FiniteFieldGaussNorm
/-!
# Prime-Field Quadratic Gauss-Sum Sign Law (`g_p² = (-1)^((p-1)/2) p`)

Core-only Lean 4.33.0; imports only `PhaseKernels.FiniteFieldGaussNorm`
(and transitively `PhaseKernels.GaussNorm` and `PhaseKernels.QuadraticMassKeeping`).
Axioms within `propext` and `Quot.sound`; no Mathlib, no classical choice, kernel-checked only.

Provenance:
* Discharges the prime-field Gauss-sum sign law and reality characterization of `OWE-3123`,
  completing `DER-11501` (`PhaseKernels.GaussNorm`) and `DER-11515`
  (`PhaseKernels.FiniteFieldGaussNorm`).
* Reconstructs the algebraic content of Mathlib `gaussSum_sq` and GRH `GaussRoot.exists_gauss`
  (`leanprover-community/riemann-hypothesis@40e56bab026552e089d7afcfeff08d2defb9c005`,
  `src/Development/AutomorphicArithmetic/QuadraticCharacters/GaussRoot.lean`) directly on the
  terms of `DER-11501` without `Field K`, `CharZero K`, or multiplicative-character libraries.

Terms (what must hold for the result to count):
* `S : Scalars R` (commutative ring with `1`) and `NoZeroDivisors S`;
* `hord : ExactOrder S p z` (`z` has exact multiplicative order `p`);
* `euclid : ∀ u v : Int, (p : Int) ∣ u * v → (p : Int) ∣ u ∨ (p : Int) ∣ v` and
  `h2 : ¬ (p : Int) ∣ 2` (`p` is an odd prime);
* For the reality biconditional `g_p⁻ = g_p ↔ p % 4 = 1`, the extra term
  `S.add (sumTo S (fun _ => S.one) p) (sumTo S (fun _ => S.one) p) ≠ S.zero` (`2 * p ≠ 0` in `R`).
-/

namespace PhaseKernels.PrimeGaussSignLaw

open MassKeeping
open PhaseKernels.FiniteFieldGaussNorm

variable {R : Type}

/-! ## Section 1: List, integer-bound, and finite-sum bridges -/

theorem mul_eq_zero_of_dvd_strict_lt {p : Nat} {d : Int} (hp : 0 < p)
    (hd : (p : Int) ∣ d) (hlo : -(p : Int) < d) (hhi : d < (p : Int)) : d = 0 := by
  rcases hd with ⟨c, rfl⟩
  have hc0 : c = 0 := by
    by_cases hcp : 1 ≤ c
    · have hle : (p : Int) * 1 ≤ (p : Int) * c := Int.mul_le_mul_of_nonneg_left hcp (by omega)
      omega
    · by_cases hcn : c ≤ -1
      · have hle : (p : Int) * c ≤ (p : Int) * (-1) := Int.mul_le_mul_of_nonneg_left hcn (by omega)
        omega
      · omega
  subst hc0
  simp

theorem mul_eq_one_of_dvd_between {p : Nat} {d : Int} (hp : 0 < p)
    (hd : (p : Int) ∣ d) (hlo : 0 < d) (hhi : d < 2 * (p : Int)) : d = (p : Int) := by
  rcases hd with ⟨c, rfl⟩
  have hc1 : c = 1 := by
    by_cases hp2 : 2 ≤ c
    · have hle : (p : Int) * 2 ≤ (p : Int) * c := Int.mul_le_mul_of_nonneg_left hp2 (by omega)
      omega
    · by_cases hn0 : c ≤ 0
      · have hle : (p : Int) * c ≤ (p : Int) * 0 := Int.mul_le_mul_of_nonneg_left hn0 (by omega)
        omega
      · omega
  subst hc1
  simp

theorem sumList_append (S : Scalars R) (l₁ l₂ : List α) (f : α → R) :
    sumList S (l₁ ++ l₂) f = S.add (sumList S l₁ f) (sumList S l₂ f) := by
  induction l₁ with
  | nil =>
    simp only [List.nil_append, sumList]
    exact (MassKeeping.zero_add S _).symm
  | cons a t ih =>
    simp only [List.cons_append, sumList]
    rw [ih, S.add_assoc]

theorem finRange_succ_perm (n : Nat) :
    (List.finRange (n + 1)).Perm (Fin.last n :: (List.finRange n).map Fin.castSucc) := by
  apply perm_of_nodup_mem
  · exact List.nodup_finRange (n + 1)
  · refine List.nodup_cons.mpr ⟨?_, ?_⟩
    · intro hmem
      rcases List.mem_map.mp hmem with ⟨x, _, hx⟩
      have hv : x.val = n := congrArg Fin.val hx
      omega
    · exact nodup_map_of_inj (f := Fin.castSucc)
        (fun x y (h : x.castSucc = y.castSucc) => by
          have hv : x.castSucc.val = y.castSucc.val := congrArg Fin.val h
          exact Fin.ext hv)
        (List.nodup_finRange n)
  · intro x
    constructor
    · intro _
      by_cases h : x.val = n
      · exact List.mem_cons.mpr (Or.inl (Fin.ext h))
      · exact List.mem_cons.mpr (Or.inr
          (List.mem_map.mpr ⟨⟨x.val, by omega⟩, List.mem_finRange _, Fin.ext rfl⟩))
    · intro _; exact List.mem_finRange x

theorem sumTo_eq_sumFin (S : Scalars R) (f : Nat → R) (n : Nat) :
    sumTo S f n = sumFin S (fun x : Fin n => f x.val) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumTo, sumFin]
    rw [sumList_perm S (finRange_succ_perm n)]
    simp only [sumList, Fin.val_last]
    rw [sumList_map]
    have hmap : (fun x : Fin n => f (Fin.castSucc x).val) = (fun x : Fin n => f x.val) := by
      funext x; rfl
    rw [hmap, ← sumFin, ← ih, S.add_comm]

theorem nodup_length_le_of_subset {α : Type} :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → (∀ x, x ∈ l₁ → x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: t, l₂, hnd, hsub => by
    have ha : a ∈ l₂ := hsub a List.mem_cons_self
    rcases perm_extract ha with ⟨l₂', hp⟩
    have hnd' := List.nodup_cons.mp hnd
    have hsub' : ∀ x, x ∈ t → x ∈ l₂' := by
      intro x hx
      have hxin : x ∈ a :: l₂' := hp.mem_iff.mp (hsub x (List.mem_cons_of_mem a hx))
      rcases List.mem_cons.mp hxin with rfl | h'
      · exact absurd hx hnd'.1
      · exact h'
    have hle := nodup_length_le_of_subset hnd'.2 hsub'
    have hlen : l₂.length = l₂'.length + 1 := by
      have := hp.length_eq
      simp only [List.length_cons] at this
      exact this
    simp only [List.length_cons]
    omega

/-- Constructive finite pigeonhole: an injection `Fin n → Fin n` is surjective. -/
theorem surj_of_inj_fin {n : Nat} {f : Fin n → Fin n}
    (hinj : ∀ x y, f x = f y → x = y) (y : Fin n) : ∃ x : Fin n, f x = y := by
  by_cases hmem : y ∈ (List.finRange n).map f
  · rcases List.mem_map.mp hmem with ⟨x, _, hx⟩
    exact ⟨x, hx⟩
  · exfalso
    have hnd : (y :: (List.finRange n).map f).Nodup :=
      List.nodup_cons.mpr ⟨hmem, nodup_map_of_inj hinj (List.nodup_finRange n)⟩
    have hle := nodup_length_le_of_subset hnd (fun z _ => List.mem_finRange z)
    simp only [List.length_cons, List.length_map, List.length_finRange] at hle
    omega

theorem list_map_sum_add {α : Type} (l : List α) (f g : α → Nat) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

/-- Choice-free multiplicity counter using `DecidableEq` directly (avoiding `Ord`-derived `BEq`). -/
def countEq {α : Type} [DecidableEq α] (y : α) : List α → Nat
  | [] => 0
  | a :: t => (if a = y then 1 else 0) + countEq y t

theorem countEq_append {α : Type} [DecidableEq α] (y : α) (l₁ l₂ : List α) :
    countEq y (l₁ ++ l₂) = countEq y l₁ + countEq y l₂ := by
  induction l₁ with
  | nil => simp [countEq]
  | cons a t ih =>
    simp only [List.cons_append, countEq, ih]
    omega

theorem countEq_perm {α : Type} [DecidableEq α] (y : α) {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    countEq y l₁ = countEq y l₂ := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [countEq, ih]
  | swap a b l =>
    simp only [countEq]
    omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem countEq_pos_iff {α : Type} [DecidableEq α] (y : α) :
    ∀ l : List α, 0 < countEq y l ↔ y ∈ l
  | [] => by simp [countEq]
  | a :: t => by
    simp only [countEq, List.mem_cons]
    have ih := countEq_pos_iff y t
    by_cases h : a = y
    · subst h; simp only [ite_true, true_or, iff_true]; omega
    · simp only [if_neg h, Nat.zero_add, ih]
      constructor
      · intro ht; exact Or.inr ht
      · intro hor; rcases hor with rfl | ht
        · exact absurd rfl h
        · exact ht

theorem countEq_eq_zero_of_not_mem {α : Type} [DecidableEq α] {y : α} :
    ∀ {l : List α}, y ∉ l → countEq y l = 0
  | [], _ => rfl
  | a :: t, h => by
    simp only [countEq]
    have hne : a ≠ y := fun heq => h (heq ▸ List.mem_cons_self)
    have ht : y ∉ t := fun hm => h (List.mem_cons_of_mem a hm)
    simp only [if_neg hne, Nat.zero_add]
    exact countEq_eq_zero_of_not_mem ht

theorem sum_countEq_finRange {n : Nat} (L : List (Fin n)) :
    ((List.finRange n).map (fun y => countEq y L)).sum = L.length := by
  induction L with
  | nil =>
    have hzero : ∀ l : List (Fin n), (l.map (fun _ => 0)).sum = 0 := by
      intro l
      induction l with
      | nil => rfl
      | cons _ t ih => simp only [List.map_cons, List.sum_cons, ih]
    simpa [countEq] using hzero (List.finRange n)
  | cons a t ih =>
    have hstep : (fun y : Fin n => countEq y (a :: t)) =
        (fun y : Fin n => (if a = y then 1 else 0) + countEq y t) := by
      funext y; rfl
    rw [hstep, list_map_sum_add, ih]
    have hone : ∀ l : List (Fin n), l.Nodup →
        (l.map (fun y => if a = y then 1 else 0)).sum = if a ∈ l then 1 else 0 := by
      intro l hnd
      induction l with
      | nil => simp
      | cons b rest ihr =>
        have hnd' := List.nodup_cons.mp hnd
        simp only [List.map_cons, List.sum_cons, ihr hnd'.2]
        by_cases hba : a = b
        · subst hba
          have hnot : a ∉ rest := hnd'.1
          simp [hnot]
        · simp [hba]
    rw [hone (List.finRange n) (List.nodup_finRange n)]
    simp [List.mem_finRange]
    omega

theorem all_eq_two_of_le_two_and_sum {α : Type} :
    ∀ (l : List α) (f : α → Nat),
      (∀ x, x ∈ l → f x ≤ 2) → (l.map f).sum = 2 * l.length →
      ∀ x, x ∈ l → f x = 2
  | [], _, _, _, _, hx => nomatch hx
  | a :: t, f, hle, hsum, x, hx => by
    have htsum_le : ∀ (m : List α), (∀ z, z ∈ m → f z ≤ 2) → (m.map f).sum ≤ 2 * m.length := by
      intro m hm
      induction m with
      | nil => simp
      | cons b r ihr =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have hb := hm b List.mem_cons_self
        have hr := ihr (fun z hz => hm z (List.mem_cons_of_mem b hz))
        omega
    have ha_le : f a ≤ 2 := hle a List.mem_cons_self
    have ht_le : (t.map f).sum ≤ 2 * t.length :=
      htsum_le t (fun z hz => hle z (List.mem_cons_of_mem a hz))
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum
    have ha_eq : f a = 2 := by omega
    have ht_eq : (t.map f).sum = 2 * t.length := by omega
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact ha_eq
    · exact all_eq_two_of_le_two_and_sum t f
        (fun z hz => hle z (List.mem_cons_of_mem a hz)) ht_eq x hxt

theorem countEq_le_one_of_nodup {α : Type} [DecidableEq α] :
    ∀ {l : List α}, l.Nodup → ∀ y : α, countEq y l ≤ 1
  | [], _, _ => Nat.zero_le 1
  | a :: t, hnd, y => by
    have hnd' := List.nodup_cons.mp hnd
    simp only [countEq]
    by_cases h : a = y
    · subst h
      rw [if_pos rfl, countEq_eq_zero_of_not_mem hnd'.1]
      omega
    · rw [if_neg h, Nat.zero_add]
      exact countEq_le_one_of_nodup hnd'.2 y

theorem countEq_finRange_eq_one {n : Nat} (y : Fin n) : countEq y (List.finRange n) = 1 := by
  have hge : 0 < countEq y (List.finRange n) := (countEq_pos_iff y (List.finRange n)).mpr (List.mem_finRange y)
  have hle : countEq y (List.finRange n) ≤ 1 := countEq_le_one_of_nodup (List.nodup_finRange n) y
  omega

theorem perm_of_countEq {α : Type} [DecidableEq α] :
    ∀ {l₁ l₂ : List α}, (∀ y : α, countEq y l₁ = countEq y l₂) → l₁.Perm l₂
  | [], l₂, hc => by
    cases l₂ with
    | nil => exact List.Perm.nil
    | cons b t =>
      have h0 : 0 = 1 + countEq b t := by
        have h := hc b
        dsimp only [countEq] at h
        rw [if_pos rfl] at h
        exact h
      rw [Nat.add_comm] at h0
      exact absurd h0.symm (Nat.succ_ne_zero _)
  | a :: t, l₂, hc => by
    have ha : a ∈ l₂ := by
      apply (countEq_pos_iff a l₂).mp
      rw [← hc a]
      dsimp only [countEq]
      rw [if_pos rfl]
      exact Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_add_right 1 _)
    rcases perm_extract ha with ⟨l₂', hp⟩
    have hc' : ∀ y : α, countEq y t = countEq y l₂' := by
      intro y
      have h1 := hc y
      rw [countEq_perm y hp] at h1
      dsimp only [countEq] at h1
      exact Nat.add_left_cancel h1
    exact (List.Perm.cons a (perm_of_countEq hc')).trans hp.symm

theorem sumFin_bijection_of_inj {n : Nat} (S : Scalars R) (e : Fin n → Fin n)
    (hinj : ∀ x y, e x = e y → x = y) (f : Fin n → R) :
    sumFin S (fun x => f (e x)) = sumFin S f := by
  have hperm : ((List.finRange n).map e).Perm (List.finRange n) := by
    apply perm_of_nodup_mem
    · exact nodup_map_of_inj hinj (List.nodup_finRange n)
    · exact List.nodup_finRange n
    · intro y
      constructor
      · intro _; exact List.mem_finRange y
      · intro _
        rcases surj_of_inj_fin hinj y with ⟨x, hx⟩
        exact List.mem_map.mpr ⟨x, List.mem_finRange x, hx⟩
  unfold sumFin
  rw [← sumList_map S (List.finRange n) e f]
  exact sumList_perm S hperm f

/-! ## Section 2: Odd-prime modular arithmetic (inverses, Fermat, Wilson) -/

theorem odd_prime_ge_three {p : Nat} (hp : 0 < p)
    (euclid : ∀ u v : Int, (p : Int) ∣ u * v → (p : Int) ∣ u ∨ (p : Int) ∣ v)
    (h2 : ¬ (p : Int) ∣ 2) : 3 ≤ p ∧ p % 2 = 1 := by
  have hne1 : p ≠ 1 := by
    intro h1; subst h1; exact h2 ⟨2, by omega⟩
  have hne2 : p ≠ 2 := by
    intro h2'; subst h2'; exact h2 ⟨1, by omega⟩
  have hge3 : 3 ≤ p := by omega
  have hodd : p % 2 = 1 := by
    by_cases hmod : p % 2 = 0
    · exfalso
      have hdvd : (p : Int) ∣ 2 * ((p / 2 : Nat) : Int) := ⟨1, by omega⟩
      rcases euclid 2 ((p / 2 : Nat) : Int) hdvd with h | h
      · exact h2 h
      · have hle := Int.le_of_dvd (by omega) h
        omega
    · omega
  exact ⟨hge3, hodd⟩

theorem odd_prime_mod4 {p : Nat} (hp : 0 < p)
    (euclid : ∀ u v : Int, (p : Int) ∣ u * v → (p : Int) ∣ u ∨ (p : Int) ∣ v)
    (h2 : ¬ (p : Int) ∣ 2) : p % 4 = 1 ∨ p % 4 = 3 := by
  have hodd := (odd_prime_ge_three hp euclid h2).2
  omega

theorem mul_mod_inj {p : Nat} (hp : 0 < p)
    (euclid : ∀ u v : Int, (p : Int) ∣ u * v → (p : Int) ∣ u ∨ (p : Int) ∣ v)
    (a : Int) (ha : ¬ (p : Int) ∣ a) :
    ∀ x y : Fin p,
      ((a * (x.val : Int)) % (p : Int)).toNat = ((a * (y.val : Int)) % (p : Int)).toNat →
      x = y := by
  intro x y h
  have hnnx : 0 ≤ (a * (x.val : Int)) % (p : Int) := Int.emod_nonneg _ (by omega)
  have hnny : 0 ≤ (a * (y.val : Int)) % (p : Int) := Int.emod_nonneg _ (by omega)
  have hmod : (a * (x.val : Int)) % (p : Int) = (a * (y.val : Int)) % (p : Int) := by
    have hx := Int.toNat_of_nonneg hnnx
    have hy := Int.toNat_of_nonneg hnny
    omega
  have hdvd : (p : Int) ∣ a * ((x.val : Int) - (y.val : Int)) := by
    have hsub : (p : Int) ∣ (a * (x.val : Int) - a * (y.val : Int)) :=
      Int.dvd_of_emod_eq_zero ((Int.emod_eq_emod_iff_emod_sub_eq_zero).mp hmod)
    rw [← Int.mul_sub] at hsub
    exact hsub
  rcases euclid _ _ hdvd with h1 | h2'
  · exact absurd h1 ha
  · have hxlt := x.isLt
    have hylt := y.isLt
    have hzero := mul_eq_zero_of_dvd_strict_lt hp h2' (by omega) (by omega)
    exact Fin.ext (by omega)

theorem exists_mul_inv {p : Nat} (hp : 0 < p)
    (euclid : ∀ u v : Int, (p : Int) ∣ u * v → (p : Int) ∣ u ∨ (p : Int) ∣ v)
    (h2 : ¬ (p : Int) ∣ 2) (a : Int) (ha : ¬ (p : Int) ∣ a) :
    ∃ b : Fin p, (p : Int) ∣ (a * (b.val : Int) - 1) := by
  have hge3 := (odd_prime_ge_three hp euclid h2).1
  let f : Fin p → Fin p := fun x =>
    ⟨((a * (x.val : Int)) % (p : Int)).toNat, by
      have hlt := Int.emod_lt_of_pos (a * (x.val : Int)) (by omega : (0 : Int) < p)
      have hnn := Int.emod_nonneg (a * (x.val : Int)) (by omega : (p : Int) ≠ 0)
      omega⟩
  have hinj : ∀ x y, f x = f y → x = y := fun x y h =>
    mul_mod_inj hp euclid a ha x y (congrArg Fin.val h)
  rcases surj_of_inj_fin hinj ⟨1, by omega⟩ with ⟨b, hb⟩
  refine ⟨b, ?_⟩
  have hv : ((a * (b.val : Int)) % (p : Int)).toNat = 1 := congrArg Fin.val hb
  have hnn := Int.emod_nonneg (a * (b.val : Int)) (by omega : (p : Int) ≠ 0)
  have hmod1 : (a * (b.val : Int)) % (p : Int) = 1 % (p : Int) := by
    have h1 : (1 : Int) % (p : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
    have hto := Int.toNat_of_nonneg hnn
    rw [hv] at hto
    rw [h1, ← hto]
    rfl
  exact Int.dvd_of_emod_eq_zero ((Int.emod_eq_emod_iff_emod_sub_eq_zero).mp hmod1)

/-- Computable modular inverse on `Fin p` by scanning `List.finRange p`. -/
def invFin (p : Nat) (x : Fin p) : Fin p :=
  match (List.finRange p).find? (fun b => decide ((x.val * b.val) % p = 1)) with
  | some b => b
  | none => x

theorem invFin_mul_eq_one {p : Nat} (hp : 0 < p)
    (euclid : ∀ u v : Int, (p : Int) ∣ u * v → (p : Int) ∣ u ∨ (p : Int) ∣ v)
    (h2 : ¬ (p : Int) ∣ 2) (x : Fin p) (hx : x.val ≠ 0) :
    (x.val * (invFin p x).val) % p = 1 := by
  have hge3 := (odd_prime_ge_three hp euclid h2).1
  have hnd : ¬ (p : Int) ∣ (x.val : Int) := by
    intro hd
    have hle := Int.le_of_dvd (by omega) hd
    have := x.isLt
    omega
  rcases exists_mul_inv hp euclid h2 (x.val : Int) hnd with ⟨b₀, hb₀⟩
  have hb₀_mod : (x.val * b₀.val) % p = 1 := by
    have heq := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hb₀)
    have h1 : (1 : Int) % (p : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
    rw [h1] at heq
    have hcast : ((x.val * b₀.val : Nat) : Int) % (p : Int) = ((x.val * b₀.val) % p : Nat) :=
      Int.natCast_emod _ _
    rw [Int.natCast_mul] at hcast
    rw [hcast] at heq
    exact Int.ofNat.inj heq
  unfold invFin
  cases hfind : (List.finRange p).find? (fun b => decide ((x.val * b.val) % p = 1)) with
  | none =>
    exfalso
    have hfalse := List.find?_eq_none.mp hfind b₀ (List.mem_finRange b₀)
    exact hfalse (decide_eq_true hb₀_mod)
  | some b =>
    have htrue := List.find?_some hfind
    exact of_decide_eq_true htrue

theorem invFin_ne_zero {p : Nat} (hp : 0 < p)
    (euclid : ∀ u v : Int, (p : Int) ∣ u * v → (p : Int) ∣ u ∨ (p : Int) ∣ v)
    (h2 : ¬ (p : Int) ∣ 2) (x : Fin p) (hx : x.val ≠ 0) :
    (invFin p x).val ≠ 0 := by
  have h := invFin_mul_eq_one hp euclid h2 x hx
  intro h0
  rw [h0, Nat.mul_zero, Nat.zero_mod] at h
  omega

theorem invFin_unique {p : Nat} (hp : 0 < p)
    (euclid : ∀ u v : Int, (p : Int) ∣ u * v → (p : Int) ∣ u ∨ (p : Int) ∣ v)
    (h2 : ¬ (p : Int) ∣ 2) {x y : Fin p} (hx : x.val ≠ 0)
    (hxy : (x.val * y.val) % p = 1) : y = invFin p x := by
  have hnd : ¬ (p : Int) ∣ (x.val : Int) := by
    intro hd
    have hle := Int.le_of_dvd (by omega) hd
    have := x.isLt
    omega
  have hinv := invFin_mul_eq_one hp euclid h2 x hx
  apply mul_mod_inj hp euclid (x.val : Int) hnd
  have h1 : (((x.val : Int) * (y.val : Int)) % (p : Int)).toNat = (x.val * y.val) % p := by
    rw [← Int.natCast_mul, ← Int.natCast_emod, Int.toNat_natCast]
  have h2' : (((x.val : Int) * ((invFin p x).val : Int)) % (p : Int)).toNat =
      (x.val * (invFin p x).val) % p := by
    rw [← Int.natCast_mul, ← Int.natCast_emod, Int.toNat_natCast]
  rw [h1, h2', hxy, hinv]

theorem invFin_involutive {p : Nat} (hp : 0 < p)
    (euclid : ∀ u v : Int, (p : Int) ∣ u * v → (p : Int) ∣ u ∨ (p : Int) ∣ v)
    (h2 : ¬ (p : Int) ∣ 2) (x : Fin p) (hx : x.val ≠ 0) :
    invFin p (invFin p x) = x := by
  have hne := invFin_ne_zero hp euclid h2 x hx
  have hmul : ((invFin p x).val * x.val) % p = 1 := by
    rw [Nat.mul_comm]
    exact invFin_mul_eq_one hp euclid h2 x hx
  exact (invFin_unique hp euclid h2 hne hmul).symm

theorem invFin_fixed_iff {p : Nat} (hp : 0 < p)
    (euclid : ∀ u v : Int, (p : Int) ∣ u * v → (p : Int) ∣ u ∨ (p : Int) ∣ v)
    (h2 : ¬ (p : Int) ∣ 2) (x : Fin p) (hx : x.val ≠ 0) :
    invFin p x = x → x.val = 1 ∨ x.val = p - 1 := by
  intro hfix
  have hmul := invFin_mul_eq_one hp euclid h2 x hx
  rw [hfix] at hmul
  have hdvd : (p : Int) ∣ (((x.val : Int) - 1) * ((x.val : Int) + 1)) := by
    have hsq : (p : Int) ∣ ((x.val : Int) * (x.val : Int) - 1) := by
      have hge3 := (odd_prime_ge_three hp euclid h2).1
      have h1 : (1 : Int) % (p : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
      have hcast : ((x.val : Int) * (x.val : Int)) % (p : Int) = 1 := by
        rw [← Int.natCast_mul, ← Int.natCast_emod, hmul]; rfl
      exact Int.dvd_of_emod_eq_zero ((Int.emod_eq_emod_iff_emod_sub_eq_zero).mp (hcast.trans h1.symm))
    have heq : ((x.val : Int) - 1) * ((x.val : Int) + 1) = (x.val : Int) * (x.val : Int) - 1 := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_one, Int.one_mul]; omega
    rw [heq]
    exact hsq
  have hlt := x.isLt
  rcases euclid _ _ hdvd with h1 | h2'
  · left
    have hz := mul_eq_zero_of_dvd_strict_lt hp h1 (by omega) (by omega)
    omega
  · right
    have heq := mul_eq_one_of_dvd_between hp h2' (by omega) (by omega)
    omega

/-- Integer product of a list. -/
def prodInt : List Int → Int
  | [] => 1
  | a :: t => a * prodInt t

theorem prodInt_append (l₁ l₂ : List Int) : prodInt (l₁ ++ l₂) = prodInt l₁ * prodInt l₂ := by
  induction l₁ with
  | nil => simp [prodInt]
  | cons a t ih => simp [prodInt, ih, Int.mul_assoc]

theorem prodInt_perm {l₁ l₂ : List Int} (h : l₁.Perm l₂) : prodInt l₁ = prodInt l₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [prodInt, ih]
  | swap x y l =>
    simp only [prodInt]
    rw [← Int.mul_assoc, Int.mul_comm y x, Int.mul_assoc]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem dvd_prodInt_map_sub {α : Type} {p : Int} (l : List α) (f g : α → Int)
    (h : ∀ x, x ∈ l → p ∣ (f x - g x)) :
    p ∣ (prodInt (l.map f) - prodInt (l.map g)) := by
  induction l with
  | nil => exact ⟨0, by simp [prodInt]⟩
  | cons a t ih =>
    have ha := h a List.mem_cons_self
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    rcases ha with ⟨c₁, hc₁⟩
    rcases ht with ⟨c₂, hc₂⟩
    refine ⟨c₁ * prodInt (t.map f) + g a * c₂, ?_⟩
    simp only [List.map_cons, prodInt]
    have h1 : f a * prodInt (t.map f) - g a * prodInt (t.map g) =
        (f a - g a) * prodInt (t.map f) + g a * (prodInt (t.map f) - prodInt (t.map g)) := by
      rw [Int.sub_mul, Int.mul_sub]; omega
    rw [h1, hc₁, hc₂, Int.mul_add]
    have : p * (c₁ * prodInt (t.map f)) = p * c₁ * prodInt (t.map f) := (Int.mul_assoc p c₁ _).symm
    have : p * (g a * c₂) = g a * (p * c₂) := by rw [← Int.mul_assoc, Int.mul_comm p (g a), Int.mul_assoc]
    omega

theorem prodInt_map_mul (a : Int) (l : List Int) :
    prodInt (l.map (fun x => a * x)) = a ^ l.length * prodInt l := by
  induction l with
  | nil => simp [prodInt]
  | cons b t ih =>
    simp only [List.map_cons, prodInt, List.length_cons, ih]
    rw [Int.pow_succ]
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

theorem not_dvd_prodInt {p : Int}
    (euclid : ∀ u v : Int, p ∣ u * v → p ∣ u ∨ p ∣ v)
    (hp1 : ¬ p ∣ 1) (l : List Int) (hall : ∀ x, x ∈ l → ¬ p ∣ x) :
    ¬ p ∣ prodInt l := by
  induction l with
  | nil => exact hp1
  | cons a t ih =>
    intro hd
    simp only [prodInt] at hd
    rcases euclid a (prodInt t) hd with h1 | h2
    · exact hall a List.mem_cons_self h1
    · exact ih (fun x hx => hall x (List.mem_cons_of_mem a hx)) h2

/-- Units of `Z/pZ` as a list of `Fin p`. -/
def unitsFin (p : Nat) : List (Fin p) :=
  (List.finRange p).filter (fun x => x.val != 0)

theorem mem_unitsFin {p : Nat} (x : Fin p) : x ∈ unitsFin p ↔ x.val ≠ 0 := by
  simp [unitsFin, List.mem_finRange]

theorem unitsFin_nodup (p : Nat) : (unitsFin p).Nodup :=
  (List.nodup_finRange p).filter _

theorem unitsFin_length {p : Nat} (hp : 0 < p) : (unitsFin p).length = p - 1 := by
  have hperm : (List.finRange p).Perm (⟨0, hp⟩ :: unitsFin p) := by
    apply perm_of_nodup_mem
    · exact List.nodup_finRange p
    · refine List.nodup_cons.mpr ⟨?_, unitsFin_nodup p⟩
      intro hmem
      exact (mem_unitsFin ⟨0, hp⟩).mp hmem rfl
    · intro x
      constructor
      · intro _
        by_cases h0 : x.val = 0
        · exact List.mem_cons.mpr (Or.inl (Fin.ext h0))
        · exact List.mem_cons.mpr (Or.inr ((mem_unitsFin x).mpr h0))
      · intro _; exact List.mem_finRange x
  have hlen := hperm.length_eq
  simp only [List.length_finRange, List.length_cons] at hlen
  omega

/-- Fermat's Little Theorem: for an odd prime `p` and `¬ p ∣ a`, `p ∣ a^(p-1) - 1`. -/
theorem fermat_little {p : Nat} (hp : 0 < p)
    (euclid : ∀ u v : Int, (p : Int) ∣ u * v → (p : Int) ∣ u ∨ (p : Int) ∣ v)
    (h2 : ¬ (p : Int) ∣ 2) (a : Int) (ha : ¬ (p : Int) ∣ a) :
    (p : Int) ∣ (a ^ (p - 1) - 1) := by
  let f : Fin p → Fin p := fun x =>
    ⟨((a * (x.val : Int)) % (p : Int)).toNat, by
      have hlt := Int.emod_lt_of_pos (a * (x.val : Int)) (by omega : (0 : Int) < p)
      have hnn := Int.emod_nonneg (a * (x.val : Int)) (by omega : (p : Int) ≠ 0)
      omega⟩
  have hinj : ∀ x y, f x = f y → x = y := fun x y h =>
    mul_mod_inj hp euclid a ha x y (congrArg Fin.val h)
  have hf_unit : ∀ x : Fin p, x.val ≠ 0 → (f x).val ≠ 0 := by
    intro x hx hfx0
    have hnn := Int.emod_nonneg (a * (x.val : Int)) (by omega : (p : Int) ≠ 0)
    have hto := Int.toNat_of_nonneg hnn
    have hfx_val : ((a * (x.val : Int)) % (p : Int)).toNat = 0 := hfx0
    have hmod0 : (a * (x.val : Int)) % (p : Int) = 0 := by omega
    have hdvd := Int.dvd_of_emod_eq_zero hmod0
    rcases euclid _ _ hdvd with h1 | h2'
    · exact ha h1
    · have hle := Int.le_of_dvd (by omega) h2'
      have := x.isLt
      omega
  have hperm : ((unitsFin p).map f).Perm (unitsFin p) := by
    apply perm_of_nodup_mem
    · exact nodup_map_of_inj hinj (unitsFin_nodup p)
    · exact unitsFin_nodup p
    · intro y
      constructor
      · intro hy
        rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
        exact (mem_unitsFin _).mpr (hf_unit x ((mem_unitsFin x).mp hx))
      · intro hy
        rcases surj_of_inj_fin hinj y with ⟨x, hxy⟩
        have hx0 : x.val ≠ 0 := by
          intro hx0
          have hf0 : (f x).val = 0 := by simp [f, hx0]
          rw [hxy] at hf0
          exact (mem_unitsFin y).mp hy hf0
        exact List.mem_map.mpr ⟨x, (mem_unitsFin x).mpr hx0, hxy⟩
  have hprod_eq : prodInt (((unitsFin p).map f).map (fun x => (x.val : Int))) =
      prodInt ((unitsFin p).map (fun x => (x.val : Int))) :=
    prodInt_perm (hperm.map _)
  have hcong : (p : Int) ∣
      (prodInt ((unitsFin p).map (fun x => a * (x.val : Int))) -
       prodInt ((unitsFin p).map (fun x => ((f x).val : Int)))) := by
    apply dvd_prodInt_map_sub
    intro x _
    have hnn := Int.emod_nonneg (a * (x.val : Int)) (by omega : (p : Int) ≠ 0)
    have hval : ((f x).val : Int) = (a * (x.val : Int)) % (p : Int) := Int.toNat_of_nonneg hnn
    rw [hval]
    exact ⟨(a * (x.val : Int)) / (p : Int), by
      have := Int.emod_add_mul_ediv (a * (x.val : Int)) (p : Int); omega⟩
  rw [List.map_map] at hprod_eq
  have hcomp : ((fun x : Fin p => (x.val : Int)) ∘ f) = (fun x : Fin p => ((f x).val : Int)) := rfl
  rw [hcomp] at hprod_eq
  rw [hprod_eq] at hcong
  have hscale : prodInt ((unitsFin p).map (fun x => a * (x.val : Int))) =
      a ^ (p - 1) * prodInt ((unitsFin p).map (fun x => (x.val : Int))) := by
    have hmap : (unitsFin p).map (fun x => a * (x.val : Int)) =
        ((unitsFin p).map (fun x => (x.val : Int))).map (fun t => a * t) := by
      rw [List.map_map]; rfl
    rw [hmap, prodInt_map_mul, List.length_map, unitsFin_length hp]
  rw [hscale] at hcong
  have hfac : a ^ (p - 1) * prodInt ((unitsFin p).map (fun x => (x.val : Int))) -
      prodInt ((unitsFin p).map (fun x => (x.val : Int))) =
      (a ^ (p - 1) - 1) * prodInt ((unitsFin p).map (fun x => (x.val : Int))) := by
    rw [Int.sub_mul, Int.one_mul]
  rw [hfac] at hcong
  have hge3 := (odd_prime_ge_three hp euclid h2).1
  have hnd_u : ¬ (p : Int) ∣ prodInt ((unitsFin p).map (fun x => (x.val : Int))) := by
    apply not_dvd_prodInt euclid
    · intro hd; have := Int.le_of_dvd (by omega) hd; omega
    · intro t ht
      rcases List.mem_map.mp ht with ⟨x, hx, rfl⟩
      have hx0 := (mem_unitsFin x).mp hx
      intro hd
      have := Int.le_of_dvd (by omega) hd
      have := x.isLt
      omega
  rcases euclid _ _ hcong with hok | hbad
  · exact hok
  · exact absurd hbad hnd_u

/-- For `p ≡ 3 (mod 4)`, `-1` is a quadratic non-residue mod `p`. -/
theorem neg_one_not_square_of_mod4_eq_three {p : Nat} (hp : 0 < p)
    (euclid : ∀ u v : Int, (p : Int) ∣ u * v → (p : Int) ∣ u ∨ (p : Int) ∣ v)
    (h2 : ¬ (p : Int) ∣ 2) (h3 : p % 4 = 3) :
    ∀ r : Int, ¬ (p : Int) ∣ (r * r - (-1)) := by
  intro r hr
  have hge3 := (odd_prime_ge_three hp euclid h2).1
  have hr_nd : ¬ (p : Int) ∣ r := by
    intro h
    rcases h with ⟨c, rfl⟩
    rcases hr with ⟨d, hd⟩
    have : (p : Int) ∣ 1 := ⟨d - (p : Int) * c * c, by
      have : (p : Int) * c * ((p : Int) * c) = (p : Int) * ((p : Int) * c * c) := by
        simp only [Int.mul_comm, Int.mul_left_comm]
      rw [Int.mul_sub]; omega⟩
    have := Int.le_of_dvd (by omega) this
    omega
  have hflt := fermat_little hp euclid h2 r hr_nd
  have hk : p - 1 = 2 * (2 * (p / 4) + 1) := by omega
  have hpow_congr : ∀ m : Nat, (p : Int) ∣ ((r * r) ^ m - (-1 : Int) ^ m) := by
    intro m
    induction m with
    | zero => exact ⟨0, by simp⟩
    | succ m ih =>
      rw [Int.pow_succ, Int.pow_succ]
      rcases ih with ⟨c₁, hc₁⟩
      rcases hr with ⟨c₂, hc₂⟩
      refine ⟨c₁ * (r * r) + (-1 : Int) ^ m * c₂, ?_⟩
      have h1 : (r * r) ^ m * (r * r) - (-1 : Int) ^ m * (-1) =
          ((r * r) ^ m - (-1 : Int) ^ m) * (r * r) + (-1 : Int) ^ m * (r * r - (-1)) := by
        rw [Int.sub_mul, Int.mul_sub]; omega
      rw [h1, hc₁, hc₂, Int.mul_add]
      have : (p : Int) * (c₁ * (r * r)) = (p : Int) * c₁ * (r * r) := (Int.mul_assoc _ _ _).symm
      have : (p : Int) * ((-1 : Int) ^ m * c₂) = (-1 : Int) ^ m * ((p : Int) * c₂) := by
        rw [← Int.mul_assoc, Int.mul_comm (p : Int), Int.mul_assoc]
      omega
  have hpow_sq : ∀ m : Nat, r ^ (2 * m) = (r * r) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
      rw [this, Int.pow_succ, Int.pow_succ, ih, Int.pow_succ, Int.mul_assoc]
  have hneg_odd : ∀ k : Nat, (-1 : Int) ^ (2 * k + 1) = -1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by omega
      rw [this, Int.pow_succ, Int.pow_succ, ih]
      omega
  have hstep := hpow_congr (2 * (p / 4) + 1)
  rw [← hpow_sq, ← hk, hneg_odd] at hstep
  rcases hflt with ⟨c₁, hc₁⟩
  rcases hstep with ⟨c₂, hc₂⟩
  apply h2
  refine ⟨c₂ - c₁, ?_⟩
  rw [Int.mul_sub]; omega

/-- Fixed-point-free involution pairing: product of a `Nodup` list closed under `inv`
with `p ∣ x * inv x - 1` is congruent to `1` mod `p`. -/
theorem prodInt_involution {p : Nat} (inv : Fin p → Fin p) :
    ∀ (k : Nat) (l : List (Fin p)),
      l.length ≤ k → l.Nodup →
      (∀ x, x ∈ l → inv x ∈ l) →
      (∀ x, x ∈ l → inv (inv x) = x) →
      (∀ x, x ∈ l → inv x ≠ x) →
      (∀ x, x ∈ l → (p : Int) ∣ ((x.val : Int) * ((inv x).val : Int) - 1)) →
      (p : Int) ∣ (prodInt (l.map (fun x => (x.val : Int))) - 1)
  | 0, [], _, _, _, _, _, _ => ⟨0, by simp [prodInt]⟩
  | 0, _ :: _, hlen, _, _, _, _, _ => by simp at hlen
  | k + 1, [], _, _, _, _, _, _ => ⟨0, by simp [prodInt]⟩
  | k + 1, x :: rest, hlen, hnd, hclosed, hinv2, hnofix, hpair => by
    have hix_mem_all : inv x ∈ x :: rest := hclosed x List.mem_cons_self
    have hix_ne : inv x ≠ x := hnofix x List.mem_cons_self
    have hix_rest : inv x ∈ rest := by
      rcases List.mem_cons.mp hix_mem_all with h | h
      · exact absurd h hix_ne
      · exact h
    rcases perm_extract hix_rest with ⟨rest', hperm_r⟩
    have hperm : (x :: rest).Perm (x :: inv x :: rest') := hperm_r.cons x
    have hnd_p : (x :: inv x :: rest').Nodup := hperm.nodup_iff.mp hnd
    have hnd_1 := List.nodup_cons.mp hnd_p
    have hnd_2 := List.nodup_cons.mp hnd_1.2
    have hlen_r' : rest'.length ≤ k := by
      have := hperm.length_eq
      simp only [List.length_cons] at this hlen
      omega
    have hmem_orig : ∀ y, y ∈ rest' → y ∈ x :: rest := fun y hy =>
      hperm.mem_iff.mpr (List.mem_cons_of_mem x (List.mem_cons_of_mem (inv x) hy))
    have hclosed' : ∀ y, y ∈ rest' → inv y ∈ rest' := by
      intro y hy
      have hy_orig := hmem_orig y hy
      have hiy_p : inv y ∈ x :: inv x :: rest' :=
        hperm.mem_iff.mp (hclosed y hy_orig)
      rcases List.mem_cons.mp hiy_p with h1 | h2
      · exfalso
        have hEq : y = inv x := by
          have := congrArg inv h1
          rw [hinv2 y hy_orig] at this
          exact this
        subst hEq
        exact hnd_2.1 hy
      · rcases List.mem_cons.mp h2 with h3 | h4
        · exfalso
          have hEq : y = x := by
            have := congrArg inv h3
            rw [hinv2 y hy_orig, hinv2 x List.mem_cons_self] at this
            exact this
          subst hEq
          exact hnd_1.1 (List.mem_cons_of_mem (inv y) hy)
        · exact h4
    have hih := prodInt_involution inv k rest' hlen_r' hnd_2.2 hclosed'
      (fun y hy => hinv2 y (hmem_orig y hy))
      (fun y hy => hnofix y (hmem_orig y hy))
      (fun y hy => hpair y (hmem_orig y hy))
    have hprod_perm : prodInt ((x :: rest).map (fun z => (z.val : Int))) =
        (x.val : Int) * ((inv x).val : Int) * prodInt (rest'.map (fun z => (z.val : Int))) := by
      rw [prodInt_perm (hperm.map _)]
      simp only [List.map_cons, prodInt, Int.mul_assoc]
    rw [hprod_perm]
    rcases hpair x List.mem_cons_self with ⟨c₁, hc₁⟩
    rcases hih with ⟨c₂, hc₂⟩
    refine ⟨c₁ * prodInt (rest'.map (fun z => (z.val : Int))) + c₂, ?_⟩
    have h1 : (x.val : Int) * ((inv x).val : Int) * prodInt (rest'.map (fun z => (z.val : Int))) - 1 =
        ((x.val : Int) * ((inv x).val : Int) - 1) * prodInt (rest'.map (fun z => (z.val : Int))) +
        (prodInt (rest'.map (fun z => (z.val : Int))) - 1) := by
      rw [Int.sub_mul, Int.one_mul]; omega
    rw [h1, hc₁, hc₂, Int.mul_add]
    have : (p : Int) * (c₁ * prodInt (rest'.map (fun z => (z.val : Int)))) =
        (p : Int) * c₁ * prodInt (rest'.map (fun z => (z.val : Int))) := (Int.mul_assoc _ _ _).symm
    omega

theorem pm1_sq_mod {p : Nat} (hp : 3 ≤ p) : ((p - 1) * (p - 1)) % p = 1 := by
  have heq : (p - 1) * (p - 1) = (p - 2) * p + 1 := by
    have h1 : (p - 1) * (p - 1) = (p - 1) * p - (p - 1) := by
      rw [Nat.mul_sub, Nat.mul_one]
    have h2 : (p - 1) * p = (p - 2) * p + p := by
      have : p - 1 = (p - 2) + 1 := by omega
      rw [this, Nat.add_mul, Nat.one_mul]
    rw [h1, h2]
    omega
  rw [heq, Nat.mul_add_mod_of_lt (by omega)]

/-- Wilson's Theorem: for an odd prime `p`, `p ∣ (p - 1)! + 1`. -/
theorem wilson_units {p : Nat} (hp : 0 < p)
    (euclid : ∀ u v : Int, (p : Int) ∣ u * v → (p : Int) ∣ u ∨ (p : Int) ∣ v)
    (h2 : ¬ (p : Int) ∣ 2) :
    (p : Int) ∣ (prodInt ((unitsFin p).map (fun x => (x.val : Int))) + 1) := by
  have hge3 := (odd_prime_ge_three hp euclid h2).1
  let f1 : Fin p := ⟨1, by omega⟩
  let fm1 : Fin p := ⟨p - 1, by omega⟩
  let mid : List (Fin p) := (unitsFin p).filter (fun x => x.val != 1 && x.val != p - 1)
  have hmem_mid : ∀ x : Fin p, x ∈ mid ↔ x.val ≠ 0 ∧ x.val ≠ 1 ∧ x.val ≠ p - 1 := by
    intro x
    simp only [mid, List.mem_filter, mem_unitsFin, Bool.and_eq_true, bne_iff_ne]
  have hperm : (unitsFin p).Perm (f1 :: fm1 :: mid) := by
    apply perm_of_nodup_mem
    · exact unitsFin_nodup p
    · refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, (unitsFin_nodup p).filter _⟩⟩
      · intro h
        rcases List.mem_cons.mp h with h1 | h2'
        · have hv := congrArg Fin.val h1; simp [f1, fm1] at hv; omega
        · exact ((hmem_mid f1).mp h2').2.1 rfl
      · intro h
        exact ((hmem_mid fm1).mp h).2.2 rfl
    · intro x
      constructor
      · intro hx
        have hx0 := (mem_unitsFin x).mp hx
        by_cases h1 : x.val = 1
        · exact List.mem_cons.mpr (Or.inl (Fin.ext h1))
        · by_cases hpm1 : x.val = p - 1
          · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl (Fin.ext hpm1))))
          · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr
              ((hmem_mid x).mpr ⟨hx0, h1, hpm1⟩))))
      · intro hx
        rcases List.mem_cons.mp hx with rfl | h
        · exact (mem_unitsFin f1).mpr (by simp [f1])
        · rcases List.mem_cons.mp h with rfl | h'
          · exact (mem_unitsFin fm1).mpr (by simp [fm1]; omega)
          · exact (mem_unitsFin x).mpr ((hmem_mid x).mp h').1
  have hmid_one : (p : Int) ∣ (prodInt (mid.map (fun x => (x.val : Int))) - 1) := by
    apply prodInt_involution (invFin p) mid.length mid (Nat.le_refl _)
      ((unitsFin_nodup p).filter _)
    · intro x hx
      have ⟨hx0, hx1, hxm⟩ := (hmem_mid x).mp hx
      have hne0 := invFin_ne_zero hp euclid h2 x hx0
      have hmul := invFin_mul_eq_one hp euclid h2 x hx0
      refine (hmem_mid (invFin p x)).mpr ⟨hne0, ?_, ?_⟩
      · intro h1
        rw [h1, Nat.mul_one, Nat.mod_eq_of_lt x.isLt] at hmul
        exact hx1 hmul
      · intro hm
        have heq : invFin p fm1 = fm1 :=
          (invFin_unique hp euclid h2 (by simp [fm1]; omega) (pm1_sq_mod hge3)).symm
        have hix_eq : invFin p x = fm1 := Fin.ext hm
        have hx_eq : x = fm1 := by
          have := congrArg (invFin p) hix_eq
          rw [invFin_involutive hp euclid h2 x hx0, heq] at this
          exact this
        exact hxm (congrArg Fin.val hx_eq)
    · intro x hx
      exact invFin_involutive hp euclid h2 x ((hmem_mid x).mp hx).1
    · intro x hx hfix
      have ⟨hx0, hx1, hxm⟩ := (hmem_mid x).mp hx
      rcases invFin_fixed_iff hp euclid h2 x hx0 hfix with h1 | hm
      · exact hx1 h1
      · exact hxm hm
    · intro x hx
      have hx0 := ((hmem_mid x).mp hx).1
      have hmul := invFin_mul_eq_one hp euclid h2 x hx0
      have h1 : (1 : Int) % (p : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
      have hcast : ((x.val : Int) * ((invFin p x).val : Int)) % (p : Int) = 1 := by
        rw [← Int.natCast_mul, ← Int.natCast_emod, hmul]; rfl
      exact Int.dvd_of_emod_eq_zero ((Int.emod_eq_emod_iff_emod_sub_eq_zero).mp (hcast.trans h1.symm))
  rw [prodInt_perm (hperm.map _)]
  simp only [List.map_cons, prodInt, f1, fm1]
  rcases hmid_one with ⟨c, hc⟩
  refine ⟨prodInt (mid.map (fun x => (x.val : Int))) - c, ?_⟩
  have hpm : ((p - 1 : Nat) : Int) = (p : Int) - 1 := by omega
  rw [hpm, Int.natCast_one, Int.one_mul, Int.sub_mul, Int.one_mul, Int.mul_sub]
  omega

/-- For `p ≡ 1 (mod 4)`, `-1` is a quadratic residue mod `p` (explicitly `r = ((p-1)/2)!`). -/
theorem neg_one_is_square_of_mod4_eq_one {p : Nat} (hp : 0 < p)
    (euclid : ∀ u v : Int, (p : Int) ∣ u * v → (p : Int) ∣ u ∨ (p : Int) ∣ v)
    (h2 : ¬ (p : Int) ∣ 2) (h1 : p % 4 = 1) :
    ∃ r : Int, (p : Int) ∣ (r * r - (-1)) := by
  have hge3 := (odd_prime_ge_three hp euclid h2).1
  let m : Nat := (p - 1) / 2
  have hm_even : m % 2 = 0 := by dsimp only [m]; omega
  have hm2 : 2 * m = p - 1 := by dsimp only [m]; omega
  let lo : List (Fin p) := (unitsFin p).filter (fun x => decide (x.val ≤ m))
  let hi : List (Fin p) := (unitsFin p).filter (fun x => decide (m < x.val))
  let negF : Fin p → Fin p := fun x => ⟨(p - x.val) % p, Nat.mod_lt _ hp⟩
  have hnegF_val : ∀ x : Fin p, x.val ≠ 0 → (negF x).val = p - x.val := by
    intro x hx0
    have := x.isLt
    exact Nat.mod_eq_of_lt (by omega)
  have hhi_perm : hi.Perm (lo.map negF) := by
    apply perm_of_nodup_mem
    · exact (unitsFin_nodup p).filter _
    · apply nodup_map_of_inj
      · intro x y hxy
        have hv : (p - x.val) % p = (p - y.val) % p := congrArg Fin.val hxy
        have hxl := x.isLt; have hyl := y.isLt
        by_cases hx0 : x.val = 0
        · by_cases hy0 : y.val = 0
          · exact Fin.ext (by omega)
          · rw [hx0, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hv
            omega
        · by_cases hy0 : y.val = 0
          · rw [hy0, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hv
            omega
          · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
            exact Fin.ext (by omega)
      · exact (unitsFin_nodup p).filter _
    · intro y
      constructor
      · intro hy
        simp only [hi, List.mem_filter, mem_unitsFin, decide_eq_true_eq] at hy
        have hlt := y.isLt
        let x : Fin p := ⟨p - y.val, by omega⟩
        refine List.mem_map.mpr ⟨x, ?_, Fin.ext ?_⟩
        · simp only [lo, List.mem_filter, mem_unitsFin, decide_eq_true_eq, x]
          constructor <;> omega
        · rw [hnegF_val x (by simp [x]; omega)]
          simp [x]; omega
      · intro hy
        rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
        simp only [lo, List.mem_filter, mem_unitsFin, decide_eq_true_eq] at hx
        simp only [hi, List.mem_filter, mem_unitsFin, decide_eq_true_eq]
        rw [hnegF_val x hx.1]
        have := x.isLt
        constructor <;> omega
  have hunits_perm : (unitsFin p).Perm (lo ++ hi) := by
    apply perm_of_nodup_mem
    · exact unitsFin_nodup p
    · refine List.nodup_append.mpr ⟨(unitsFin_nodup p).filter _, (unitsFin_nodup p).filter _, ?_⟩
      intro a ha b hb hab
      subst hab
      simp only [lo, hi, List.mem_filter, decide_eq_true_eq] at ha hb
      omega
    · intro x
      constructor
      · intro hx
        by_cases hle : x.val ≤ m
        · exact List.mem_append_left _ (List.mem_filter.mpr ⟨hx, decide_eq_true hle⟩)
        · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hx, decide_eq_true (by omega)⟩)
      · intro hx
        rcases List.mem_append.mp hx with h | h
        · exact (List.mem_filter.mp h).1
        · exact (List.mem_filter.mp h).1
  have hlo_len : lo.length = m := by
    have hlen1 := hunits_perm.length_eq
    have hlen2 := hhi_perm.length_eq
    rw [unitsFin_length hp, List.length_append, hlen2, List.length_map] at hlen1
    omega
  let r : Int := prodInt (lo.map (fun x => (x.val : Int)))
  refine ⟨r, ?_⟩
  have hneg_prod : (p : Int) ∣
      (prodInt ((lo.map negF).map (fun x => (x.val : Int))) -
       prodInt (lo.map (fun x => -(x.val : Int)))) := by
    rw [List.map_map]
    apply dvd_prodInt_map_sub
    intro x hx
    simp only [lo, List.mem_filter, mem_unitsFin] at hx
    have hlt := x.isLt
    have hv : ((negF x).val : Int) = (p : Int) - (x.val : Int) := by
      rw [hnegF_val x hx.1]; omega
    exact ⟨1, by show ((negF x).val : Int) - -(x.val : Int) = (p : Int) * 1; rw [hv]; omega⟩
  have hsign_even : prodInt (lo.map (fun x => -(x.val : Int))) = r := by
    have hmap : lo.map (fun x => -(x.val : Int)) =
        (lo.map (fun x => (x.val : Int))).map (fun t => (-1 : Int) * t) := by
      rw [List.map_map]
      congr 1; funext x; simp
    rw [hmap, prodInt_map_mul, List.length_map, hlo_len]
    have hev : ∀ k : Nat, (-1 : Int) ^ (2 * k) = 1 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        have : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
        rw [this, Int.pow_succ, Int.pow_succ, ih]; omega
    have hm_eq : m = 2 * (m / 2) := by omega
    rw [hm_eq, hev, Int.one_mul]
  rw [hsign_even] at hneg_prod
  have hwil := wilson_units hp euclid h2
  have hunits_eq : prodInt ((unitsFin p).map (fun x => (x.val : Int))) =
      r * prodInt ((lo.map negF).map (fun x => (x.val : Int))) := by
    rw [prodInt_perm (hunits_perm.map _), List.map_append, prodInt_append,
      prodInt_perm (hhi_perm.map _)]
  rw [hunits_eq] at hwil
  rcases hwil with ⟨c₁, hc₁⟩
  rcases hneg_prod with ⟨c₂, hc₂⟩
  refine ⟨c₁ - r * c₂, ?_⟩
  have hdiff : r * r - (-1) =
      (r * prodInt ((lo.map negF).map (fun x => (x.val : Int))) + 1) -
      r * (prodInt ((lo.map negF).map (fun x => (x.val : Int))) - r) := by
    rw [Int.mul_sub]; omega
  rw [hdiff, hc₁, hc₂, Int.mul_sub]
  have : (p : Int) * (r * c₂) = r * ((p : Int) * c₂) := by
    rw [← Int.mul_assoc, Int.mul_comm (p : Int) r, Int.mul_assoc]
  omega

/-! ## Section 3: Scaled quadratic Gauss sums and multiplicative-shift law -/

/-- Scaled quadratic Gauss sum `G(a) = Σ_{x<p} z^(a x²)`. -/
def gaussSumScaled (S : Scalars R) (p : Nat) (z : R) (a : Int) : R :=
  sumTo S (fun x : Nat => zp S p z (a * (x : Int) * (x : Int))) p

/-- Classical quadratic Gauss sum `g_p = Σ_{x<p} z^(x²)`. -/
def gaussSum (S : Scalars R) (p : Nat) (z : R) : R :=
  gaussSumScaled S p z 1

/-- Inverse-phase partner `g_p⁻ = Σ_{x<p} z^(-x²)`. -/
def gaussSumPartner (S : Scalars R) (p : Nat) (z : R) : R :=
  gaussSumScaled S p z (-1)

theorem gaussSum_mul_partner (S : Scalars R) (hz : NoZeroDivisors S)
    (hord : ExactOrder S p z)
    (euclid : ∀ u v : Int, (p : Int) ∣ u * v → (p : Int) ∣ u ∨ (p : Int) ∣ v)
    (h2 : ¬ (p : Int) ∣ 2) :
    S.mul (gaussSum S p z) (gaussSumPartner S p z) = sumTo S (fun _ => S.one) p := by
  have h := gauss_norm S hz hord euclid h2 1 0 0 (by
    intro hd
    have hge3 := (odd_prime_ge_three hord.pos euclid h2).1
    have := Int.le_of_dvd (by omega) hd
    omega)
  have h1 : (fun x : Nat => zp S p z (cost 1 0 0 (x : Int))) =
      (fun x : Nat => zp S p z (1 * (x : Int) * (x : Int))) := by
    funext x; unfold cost; simp
  have h2' : (fun y : Nat => zp S p z (-(cost 1 0 0 (y : Int)))) =
      (fun y : Nat => zp S p z ((-1) * (y : Int) * (y : Int))) := by
    funext y; unfold cost
    congr 1
    simp only [Int.zero_mul, Int.add_zero, Int.one_mul, Int.neg_mul]
  unfold gaussSum gaussSumPartner gaussSumScaled
  rw [← h1, ← h2']
  exact h

/-- Multiplicative-shift law (quadratic residue case): if `a ≡ r² (mod p)` with `¬ p ∣ a`,
then `G(a) = g_p`. -/
theorem gaussSumScaled_of_isSquare (S : Scalars R) (hord : ExactOrder S p z)
    (euclid : ∀ u v : Int, (p : Int) ∣ u * v → (p : Int) ∣ u ∨ (p : Int) ∣ v)
    (a : Int) (ha : ¬ (p : Int) ∣ a) (r : Int) (hr : (p : Int) ∣ (r * r - a)) :
    gaussSumScaled S p z a = gaussSum S p z := by
  have hp := hord.pos
  have hr_nd : ¬ (p : Int) ∣ r := by
    intro hd
    apply ha
    rcases hd with ⟨c, rfl⟩
    rcases hr with ⟨d, hd'⟩
    refine ⟨(p : Int) * c * c - d, ?_⟩
    have : (p : Int) * c * ((p : Int) * c) = (p : Int) * ((p : Int) * c * c) := by
      simp only [Int.mul_comm, Int.mul_left_comm]
    rw [Int.mul_sub]; omega
  let permF : Fin p → Fin p := fun x =>
    ⟨((r * (x.val : Int)) % (p : Int)).toNat, by
      have hlt := Int.emod_lt_of_pos (r * (x.val : Int)) (by omega : (0 : Int) < p)
      have hnn := Int.emod_nonneg (r * (x.val : Int)) (by omega : (p : Int) ≠ 0)
      omega⟩
  have hinj : ∀ x y, permF x = permF y → x = y := fun x y h =>
    mul_mod_inj hp euclid r hr_nd x y (congrArg Fin.val h)
  unfold gaussSum
  unfold gaussSumScaled
  rw [sumTo_eq_sumFin, sumTo_eq_sumFin]
  rw [← sumFin_bijection_of_inj S permF hinj (fun y : Fin p => zp S p z (1 * (y.val : Int) * (y.val : Int)))]
  apply sumList_congr
  intro x _
  apply zp_congr
  have hnn := Int.emod_nonneg (r * (x.val : Int)) (by omega : (p : Int) ≠ 0)
  have hval : ((permF x).val : Int) = (r * (x.val : Int)) % (p : Int) := Int.toNat_of_nonneg hnn
  have hrem : (p : Int) ∣ (((permF x).val : Int) - r * (x.val : Int)) := by
    rw [hval]
    refine ⟨-(r * (x.val : Int) / (p : Int)), ?_⟩
    have := Int.emod_add_mul_ediv (r * (x.val : Int)) (p : Int)
    rw [Int.mul_neg]; omega
  rcases hrem with ⟨c₁, hc₁⟩
  rcases hr with ⟨c₂, hc₂⟩
  have hsq_diff : (p : Int) ∣ (((permF x).val : Int) * ((permF x).val : Int) -
      (r * (x.val : Int)) * (r * (x.val : Int))) := by
    refine ⟨c₁ * (((permF x).val : Int) + r * (x.val : Int)), ?_⟩
    have : ((permF x).val : Int) * ((permF x).val : Int) -
        (r * (x.val : Int)) * (r * (x.val : Int)) =
        (((permF x).val : Int) - r * (x.val : Int)) *
        (((permF x).val : Int) + r * (x.val : Int)) := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm ((permF x).val : Int) (r * (x.val : Int))]; omega
    rw [this, hc₁, Int.mul_assoc]
  rcases hsq_diff with ⟨c₃, hc₃⟩
  refine ⟨-(c₃ + c₂ * ((x.val : Int) * (x.val : Int))), ?_⟩
  have heq : a * (x.val : Int) * (x.val : Int) -
      1 * ((permF x).val : Int) * ((permF x).val : Int) =
      -((((permF x).val : Int) * ((permF x).val : Int) -
         (r * (x.val : Int)) * (r * (x.val : Int))) +
        (r * r - a) * ((x.val : Int) * (x.val : Int))) := by
    simp only [Int.one_mul, Int.sub_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    omega
  rw [heq, hc₃, hc₂, Int.mul_neg, Int.mul_add, Int.mul_assoc]

/-- For `¬ p ∣ c` and `y ≠ 0`, `c * x² ≡ y (mod p)` has at most 2 solutions in `Fin p`. -/
theorem quad_fiber_count_le_two {p : Nat} (hp : 0 < p)
    (euclid : ∀ u v : Int, (p : Int) ∣ u * v → (p : Int) ∣ u ∨ (p : Int) ∣ v)
    (c : Int) (hc : ¬ (p : Int) ∣ c) (y : Fin p) (hy : y.val ≠ 0) :
    countEq y ((List.finRange p).map (fun x : Fin p =>
      (⟨((c * (x.val : Int) * (x.val : Int)) % (p : Int)).toNat, by
        have hlt := Int.emod_lt_of_pos (c * (x.val : Int) * (x.val : Int)) (by omega : (0 : Int) < p)
        have hnn := Int.emod_nonneg (c * (x.val : Int) * (x.val : Int)) (by omega : (p : Int) ≠ 0)
        omega⟩ : Fin p))) ≤ 2 := by
  let g : Fin p → Fin p := fun x =>
    ⟨((c * (x.val : Int) * (x.val : Int)) % (p : Int)).toNat, by
      have hlt := Int.emod_lt_of_pos (c * (x.val : Int) * (x.val : Int)) (by omega : (0 : Int) < p)
      have hnn := Int.emod_nonneg (c * (x.val : Int) * (x.val : Int)) (by omega : (p : Int) ≠ 0)
      omega⟩
  have hcount_eq : countEq y ((List.finRange p).map g) =
      ((List.finRange p).filter (fun x => decide (g x = y))).length := by
    have hgen : ∀ l : List (Fin p),
        countEq y (l.map g) = (l.filter (fun x => decide (g x = y))).length := by
      intro l
      induction l with
      | nil => rfl
      | cons a t ih =>
        simp only [List.map_cons, countEq, List.filter_cons, ih]
        by_cases h : g a = y
        · simp [h]; omega
        · simp [h]
    exact hgen (List.finRange p)
  rw [hcount_eq]
  let sol := (List.finRange p).filter (fun x => decide (g x = y))
  change sol.length ≤ 2
  cases hsol : sol with
  | nil => simp
  | cons x₀ rest =>
    have hx₀_in : x₀ ∈ sol := by rw [hsol]; exact List.mem_cons_self
    have hgx₀ : g x₀ = y := of_decide_eq_true (List.mem_filter.mp hx₀_in).2
    have hx₀_ne0 : x₀.val ≠ 0 := by
      intro h0
      have hg0 : (g x₀).val = 0 := by simp [g, h0]
      rw [hgx₀] at hg0
      exact hy hg0
    let x₁ : Fin p := ⟨p - x₀.val, by omega⟩
    have hsub : ∀ x, x ∈ sol → x ∈ [x₀, x₁] := by
      intro x hx
      have hgx : g x = y := of_decide_eq_true (List.mem_filter.mp hx).2
      have hmod_eq : (c * (x.val : Int) * (x.val : Int)) % (p : Int) =
          (c * (x₀.val : Int) * (x₀.val : Int)) % (p : Int) := by
        have hv : (g x).val = (g x₀).val := congrArg Fin.val (hgx.trans hgx₀.symm)
        have hnn1 := Int.emod_nonneg (c * (x.val : Int) * (x.val : Int)) (by omega : (p : Int) ≠ 0)
        have hnn2 := Int.emod_nonneg (c * (x₀.val : Int) * (x₀.val : Int)) (by omega : (p : Int) ≠ 0)
        have h1 := Int.toNat_of_nonneg hnn1
        have h2 := Int.toNat_of_nonneg hnn2
        simp only [g] at hv
        rw [← h1, ← h2, hv]
      have hdvd : (p : Int) ∣
          (c * (((x.val : Int) - (x₀.val : Int)) * ((x.val : Int) + (x₀.val : Int)))) := by
        have hd := Int.dvd_of_emod_eq_zero ((Int.emod_eq_emod_iff_emod_sub_eq_zero).mp hmod_eq)
        have heq : c * (((x.val : Int) - (x₀.val : Int)) * ((x.val : Int) + (x₀.val : Int))) =
            c * (x.val : Int) * (x.val : Int) - c * (x₀.val : Int) * (x₀.val : Int) := by
          simp only [Int.mul_add, Int.mul_sub, Int.mul_comm, Int.mul_left_comm]
          omega
        rw [heq]
        exact hd
      rcases euclid _ _ hdvd with hbad | hprod
      · exact absurd hbad hc
      · have hxlt := x.isLt; have hx₀lt := x₀.isLt
        rcases euclid _ _ hprod with hminus | hplus
        · have hz := mul_eq_zero_of_dvd_strict_lt hp hminus (by omega) (by omega)
          exact List.mem_cons.mpr (Or.inl (Fin.ext (by omega)))
        · have hpos : 0 < (x.val : Int) + (x₀.val : Int) := by omega
          have heq := mul_eq_one_of_dvd_between hp hplus hpos (by omega)
          exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl (Fin.ext (by simp [x₁]; omega)))))
    have hnd : sol.Nodup := (List.nodup_finRange p).filter _
    have hle := nodup_length_le_of_subset hnd hsub
    rw [hsol] at hle
    exact hle

theorem quad_zero_fiber_count_eq_one {p : Nat} (hp : 0 < p)
    (euclid : ∀ u v : Int, (p : Int) ∣ u * v → (p : Int) ∣ u ∨ (p : Int) ∣ v)
    (c : Int) (hc : ¬ (p : Int) ∣ c) :
    countEq ⟨0, hp⟩ ((List.finRange p).map (fun x : Fin p =>
      (⟨((c * (x.val : Int) * (x.val : Int)) % (p : Int)).toNat, by
        have hlt := Int.emod_lt_of_pos (c * (x.val : Int) * (x.val : Int)) (by omega : (0 : Int) < p)
        have hnn := Int.emod_nonneg (c * (x.val : Int) * (x.val : Int)) (by omega : (p : Int) ≠ 0)
        omega⟩ : Fin p))) = 1 := by
  let g : Fin p → Fin p := fun x =>
    ⟨((c * (x.val : Int) * (x.val : Int)) % (p : Int)).toNat, by
      have hlt := Int.emod_lt_of_pos (c * (x.val : Int) * (x.val : Int)) (by omega : (0 : Int) < p)
      have hnn := Int.emod_nonneg (c * (x.val : Int) * (x.val : Int)) (by omega : (p : Int) ≠ 0)
      omega⟩
  have hcount_eq : ∀ l : List (Fin p),
      countEq ⟨0, hp⟩ (l.map g) = countEq ⟨0, hp⟩ l := by
    intro l
    induction l with
    | nil => rfl
    | cons a t ih =>
      simp only [List.map_cons, countEq, ih]
      by_cases ha0 : a = ⟨0, hp⟩
      · subst ha0; simp [g]
      · have hav : a.val ≠ 0 := fun h => ha0 (Fin.ext h)
        have hga : g a ≠ ⟨0, hp⟩ := by
          intro h
          have hv : ((c * (a.val : Int) * (a.val : Int)) % (p : Int)).toNat = 0 := congrArg Fin.val h
          have hnn := Int.emod_nonneg (c * (a.val : Int) * (a.val : Int)) (by omega : (p : Int) ≠ 0)
          have hmod0 : (c * (a.val : Int) * (a.val : Int)) % (p : Int) = 0 := by omega
          have hdvd := Int.dvd_of_emod_eq_zero hmod0
          rw [Int.mul_assoc] at hdvd
          rcases euclid _ _ hdvd with h1 | h2
          · exact hc h1
          · rcases euclid _ _ h2 with h3 | h3
            · have := Int.le_of_dvd (by omega) h3; have := a.isLt; omega
            · have := Int.le_of_dvd (by omega) h3; have := a.isLt; omega
        rw [if_neg hga, if_neg ha0]
  rw [hcount_eq]
  exact countEq_finRange_eq_one ⟨0, hp⟩

/-- Multiplicative-shift law (quadratic non-residue case): if `a` is a non-square mod `p`
with `¬ p ∣ a`, then `G(a) = -g_p`. -/
theorem gaussSumScaled_of_not_isSquare (S : Scalars R) (hz : NoZeroDivisors S)
    (hord : ExactOrder S p z)
    (euclid : ∀ u v : Int, (p : Int) ∣ u * v → (p : Int) ∣ u ∨ (p : Int) ∣ v)
    (h2 : ¬ (p : Int) ∣ 2) (a : Int) (ha : ¬ (p : Int) ∣ a)
    (hnsq : ∀ r : Int, ¬ (p : Int) ∣ (r * r - a)) :
    gaussSumScaled S p z a = S.neg (gaussSum S p z) := by
  have hp := hord.pos
  have hge3 := (odd_prime_ge_three hp euclid h2).1
  have h1_nd : ¬ (p : Int) ∣ 1 := by
    intro hd; have := Int.le_of_dvd (by omega) hd; omega
  let g1 : Fin p → Fin p := fun x =>
    ⟨((1 * (x.val : Int) * (x.val : Int)) % (p : Int)).toNat, by
      have hlt := Int.emod_lt_of_pos (1 * (x.val : Int) * (x.val : Int)) (by omega : (0 : Int) < p)
      have hnn := Int.emod_nonneg (1 * (x.val : Int) * (x.val : Int)) (by omega : (p : Int) ≠ 0)
      omega⟩
  let ga : Fin p → Fin p := fun x =>
    ⟨((a * (x.val : Int) * (x.val : Int)) % (p : Int)).toNat, by
      have hlt := Int.emod_lt_of_pos (a * (x.val : Int) * (x.val : Int)) (by omega : (0 : Int) < p)
      have hnn := Int.emod_nonneg (a * (x.val : Int) * (x.val : Int)) (by omega : (p : Int) ≠ 0)
      omega⟩
  let L₁ := (List.finRange p).map g1
  let L₂ := (List.finRange p).map ga
  let L := L₁ ++ L₂
  have hcount_le2 : ∀ y : Fin p, countEq y L ≤ 2 := by
    intro y
    rw [countEq_append]
    by_cases hy0 : y.val = 0
    · have hy_eq : y = ⟨0, hp⟩ := Fin.ext hy0
      subst hy_eq
      dsimp only [L₁, L₂, g1, ga]
      rw [quad_zero_fiber_count_eq_one hp euclid 1 h1_nd,
          quad_zero_fiber_count_eq_one hp euclid a ha]
      omega
    · by_cases hpos1 : 0 < countEq y L₁
      · have hle1 : countEq y L₁ ≤ 2 := quad_fiber_count_le_two hp euclid 1 h1_nd y hy0
        have hzero2 : countEq y L₂ = 0 := by
          by_cases hpos2 : 0 < countEq y L₂
          · exfalso
            rcases List.mem_map.mp ((countEq_pos_iff y L₁).mp hpos1) with ⟨x, _, hgx⟩
            rcases List.mem_map.mp ((countEq_pos_iff y L₂).mp hpos2) with ⟨w, _, hgw⟩
            have hw0 : w.val ≠ 0 := by
              intro h0
              have hg0 : (ga w).val = 0 := by simp [ga, h0]
              rw [hgw] at hg0; exact hy0 hg0
            let b := invFin p w
            have hwb : (p : Int) ∣ ((w.val : Int) * (b.val : Int) - 1) := by
              have hmul := invFin_mul_eq_one hp euclid h2 w hw0
              have h1m : (1 : Int) % (p : Int) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
              have hcast : ((w.val : Int) * (b.val : Int)) % (p : Int) = 1 := by
                rw [← Int.natCast_mul, ← Int.natCast_emod, hmul]; rfl
              exact Int.dvd_of_emod_eq_zero ((Int.emod_eq_emod_iff_emod_sub_eq_zero).mp (hcast.trans h1m.symm))
            have hmod_eq : (1 * (x.val : Int) * (x.val : Int)) % (p : Int) =
                (a * (w.val : Int) * (w.val : Int)) % (p : Int) := by
              have hv : (g1 x).val = (ga w).val := congrArg Fin.val (hgx.trans hgw.symm)
              have hnn1 := Int.emod_nonneg (1 * (x.val : Int) * (x.val : Int)) (by omega : (p : Int) ≠ 0)
              have hnn2 := Int.emod_nonneg (a * (w.val : Int) * (w.val : Int)) (by omega : (p : Int) ≠ 0)
              have h1' := Int.toNat_of_nonneg hnn1
              have h2' := Int.toNat_of_nonneg hnn2
              simp only [g1, ga] at hv
              rw [← h1', ← h2', hv]
            have hd_xw : (p : Int) ∣ ((x.val : Int) * (x.val : Int) - a * (w.val : Int) * (w.val : Int)) := by
              have hd := Int.dvd_of_emod_eq_zero ((Int.emod_eq_emod_iff_emod_sub_eq_zero).mp hmod_eq)
              simpa [Int.one_mul] using hd
            let r : Int := (x.val : Int) * (b.val : Int)
            apply hnsq r
            rcases hwb with ⟨c₁, hc₁⟩
            rcases hd_xw with ⟨c₂, hc₂⟩
            refine ⟨c₂ * ((b.val : Int) * (b.val : Int)) +
                    a * (c₁ * ((w.val : Int) * (b.val : Int) + 1)), ?_⟩
            have hwb_sq : ((w.val : Int) * (b.val : Int)) * ((w.val : Int) * (b.val : Int)) - 1 =
                ((w.val : Int) * (b.val : Int) - 1) * ((w.val : Int) * (b.val : Int) + 1) := by
              rw [Int.sub_mul, Int.mul_add, Int.mul_one, Int.one_mul]; omega
            have hident : r * r - a =
                ((x.val : Int) * (x.val : Int) - a * (w.val : Int) * (w.val : Int)) *
                  ((b.val : Int) * (b.val : Int)) +
                a * (((w.val : Int) * (b.val : Int)) * ((w.val : Int) * (b.val : Int)) - 1) := by
              simp only [r, Int.sub_mul, Int.mul_sub, Int.mul_one, Int.mul_assoc, Int.mul_comm,
                Int.mul_left_comm]
              omega
            rw [hident, hwb_sq, hc₁, hc₂]
            rw [Int.mul_add (p : Int)]
            have hre1 : (p : Int) * (c₂ * ((b.val : Int) * (b.val : Int))) =
                (p : Int) * c₂ * ((b.val : Int) * (b.val : Int)) := (Int.mul_assoc _ _ _).symm
            have hre2 : (p : Int) * (a * (c₁ * ((w.val : Int) * (b.val : Int) + 1))) =
                a * ((p : Int) * c₁ * ((w.val : Int) * (b.val : Int) + 1)) := by
              simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
            rw [hre1, hre2]
          · omega
        omega
      · have hzero1 : countEq y L₁ = 0 := by omega
        have hle2 : countEq y L₂ ≤ 2 := quad_fiber_count_le_two hp euclid a ha y hy0
        omega
  have hsum_L : ((List.finRange p).map (fun y => countEq y L)).sum = 2 * (List.finRange p).length := by
    rw [sum_countEq_finRange]
    simp only [L, L₁, L₂, List.length_append, List.length_map, List.length_finRange]
    omega
  have hcount_eq2 : ∀ y : Fin p, countEq y L = 2 := fun y =>
    all_eq_two_of_le_two_and_sum (List.finRange p) (fun z => countEq z L)
      (fun z _ => hcount_le2 z) hsum_L y (List.mem_finRange y)
  have hperm : L.Perm (List.finRange p ++ List.finRange p) := by
    apply perm_of_countEq
    intro y
    rw [hcount_eq2 y, countEq_append, countEq_finRange_eq_one y]
  have hgeom : sumFin S (fun y : Fin p => zp S p z (y.val : Int)) = S.zero := by
    rw [← sumTo_eq_sumFin S (fun y : Nat => zp S p z (y : Int)) p]
    have hfun : (fun x : Nat => zp S p z (x : Int)) = pow S z := by
      funext x; exact zp_nat S hord.period x
    rw [hfun]
    have hz1 : z ≠ S.one := by
      have h1 := hord.exact 1 (by omega) (by omega)
      simpa [pow, S.mul_comm, S.mul_one] using h1
    exact geom_zero S hz z hz1 hord.period
  have hsum_add : S.add (gaussSum S p z) (gaussSumScaled S p z a) = S.zero := by
    have hL : sumList S L (fun y : Fin p => zp S p z (y.val : Int)) =
        S.add (gaussSum S p z) (gaussSumScaled S p z a) := by
      simp only [L, L₁, L₂]
      rw [sumList_append, sumList_map, sumList_map]
      unfold gaussSum
      unfold gaussSumScaled
      rw [sumTo_eq_sumFin, sumTo_eq_sumFin, sumFin, sumFin]
      congr 1
      · apply sumList_congr; intro x _
        apply zp_congr
        have hnn := Int.emod_nonneg (1 * (x.val : Int) * (x.val : Int)) (by omega : (p : Int) ≠ 0)
        have hval : ((g1 x).val : Int) = (1 * (x.val : Int) * (x.val : Int)) % (p : Int) :=
          Int.toNat_of_nonneg hnn
        rw [hval]
        refine ⟨-((1 * (x.val : Int) * (x.val : Int)) / (p : Int)), ?_⟩
        have := Int.emod_add_mul_ediv (1 * (x.val : Int) * (x.val : Int)) (p : Int)
        rw [Int.mul_neg]; omega
      · apply sumList_congr; intro x _
        apply zp_congr
        have hnn := Int.emod_nonneg (a * (x.val : Int) * (x.val : Int)) (by omega : (p : Int) ≠ 0)
        have hval : ((ga x).val : Int) = (a * (x.val : Int) * (x.val : Int)) % (p : Int) :=
          Int.toNat_of_nonneg hnn
        rw [hval]
        refine ⟨-((a * (x.val : Int) * (x.val : Int)) / (p : Int)), ?_⟩
        have := Int.emod_add_mul_ediv (a * (x.val : Int) * (x.val : Int)) (p : Int)
        rw [Int.mul_neg]; omega
    rw [← hL, sumList_perm S hperm, sumList_append]
    show S.add (sumFin S (fun y : Fin p => zp S p z (y.val : Int)))
               (sumFin S (fun y : Fin p => zp S p z (y.val : Int))) = S.zero
    rw [hgeom, S.add_zero]
  rw [S.add_comm] at hsum_add
  exact MassKeeping.neg_unique S hsum_add

/-! ## Section 4: Prime-field Gauss-sum sign law and reality characterization -/

theorem prime_gauss_sum_partner_mod4_eq_one (S : Scalars R) (hord : ExactOrder S p z)
    (euclid : ∀ u v : Int, (p : Int) ∣ u * v → (p : Int) ∣ u ∨ (p : Int) ∣ v)
    (h2 : ¬ (p : Int) ∣ 2) (h1 : p % 4 = 1) :
    gaussSumPartner S p z = gaussSum S p z := by
  have hge3 := (odd_prime_ge_three hord.pos euclid h2).1
  have hm1_nd : ¬ (p : Int) ∣ (-1) := by
    intro hd
    have hd1 : (p : Int) ∣ 1 := Int.dvd_neg.mp hd
    have := Int.le_of_dvd (by omega) hd1; omega
  rcases neg_one_is_square_of_mod4_eq_one hord.pos euclid h2 h1 with ⟨r, hr⟩
  exact gaussSumScaled_of_isSquare S hord euclid (-1) hm1_nd r hr

theorem prime_gauss_sum_partner_mod4_eq_three (S : Scalars R) (hz : NoZeroDivisors S)
    (hord : ExactOrder S p z)
    (euclid : ∀ u v : Int, (p : Int) ∣ u * v → (p : Int) ∣ u ∨ (p : Int) ∣ v)
    (h2 : ¬ (p : Int) ∣ 2) (h3 : p % 4 = 3) :
    gaussSumPartner S p z = S.neg (gaussSum S p z) := by
  have hge3 := (odd_prime_ge_three hord.pos euclid h2).1
  have hm1_nd : ¬ (p : Int) ∣ (-1) := by
    intro hd
    have hd1 : (p : Int) ∣ 1 := Int.dvd_neg.mp hd
    have := Int.le_of_dvd (by omega) hd1; omega
  have hnsq := neg_one_not_square_of_mod4_eq_three hord.pos euclid h2 h3
  exact gaussSumScaled_of_not_isSquare S hz hord euclid h2 (-1) hm1_nd hnsq

/-- Sign law for `p ≡ 1 (mod 4)`: `g_p² = +p · 1_S`. -/
theorem prime_gauss_sum_sq_mod4_eq_one (S : Scalars R) (hz : NoZeroDivisors S)
    (hord : ExactOrder S p z)
    (euclid : ∀ u v : Int, (p : Int) ∣ u * v → (p : Int) ∣ u ∨ (p : Int) ∣ v)
    (h2 : ¬ (p : Int) ∣ 2) (h1 : p % 4 = 1) :
    S.mul (gaussSum S p z) (gaussSum S p z) = sumTo S (fun _ => S.one) p := by
  have h := gaussSum_mul_partner S hz hord euclid h2
  rw [prime_gauss_sum_partner_mod4_eq_one S hord euclid h2 h1] at h
  exact h

/-- Sign law for `p ≡ 3 (mod 4)`: `g_p² = -p · 1_S`. -/
theorem prime_gauss_sum_sq_mod4_eq_three (S : Scalars R) (hz : NoZeroDivisors S)
    (hord : ExactOrder S p z)
    (euclid : ∀ u v : Int, (p : Int) ∣ u * v → (p : Int) ∣ u ∨ (p : Int) ∣ v)
    (h2 : ¬ (p : Int) ∣ 2) (h3 : p % 4 = 3) :
    S.mul (gaussSum S p z) (gaussSum S p z) = S.neg (sumTo S (fun _ => S.one) p) := by
  have hnorm := gaussSum_mul_partner S hz hord euclid h2
  rw [prime_gauss_sum_partner_mod4_eq_three S hz hord euclid h2 h3] at hnorm
  rw [PhaseKernels.FiniteFieldGaussNorm.mul_neg] at hnorm
  apply MassKeeping.neg_unique S
  rw [← hnorm, S.add_neg]

/-- Unified prime-field Gauss-sum sign law (`OWE-3123`):
`g_p² = (-1)^((p-1)/2) · p` for every odd prime `p`. -/
theorem prime_gauss_sum_sq (S : Scalars R) (hz : NoZeroDivisors S)
    (hord : ExactOrder S p z)
    (euclid : ∀ u v : Int, (p : Int) ∣ u * v → (p : Int) ∣ u ∨ (p : Int) ∣ v)
    (h2 : ¬ (p : Int) ∣ 2) :
    S.mul (gaussSum S p z) (gaussSum S p z) =
      if p % 4 = 1 then sumTo S (fun _ => S.one) p
      else S.neg (sumTo S (fun _ => S.one) p) := by
  rcases odd_prime_mod4 hord.pos euclid h2 with h1 | h3
  · rw [if_pos h1]
    exact prime_gauss_sum_sq_mod4_eq_one S hz hord euclid h2 h1
  · have hne : p % 4 ≠ 1 := by omega
    rw [if_neg hne]
    exact prime_gauss_sum_sq_mod4_eq_three S hz hord euclid h2 h3

/-- Reality biconditional (`OWE-3123`): under `2 * p ≠ 0` in `R`,
`g_p⁻ = g_p ↔ p ≡ 1 (mod 4)`. -/
theorem prime_gauss_sum_real_iff (S : Scalars R) (hz : NoZeroDivisors S)
    (hord : ExactOrder S p z)
    (euclid : ∀ u v : Int, (p : Int) ∣ u * v → (p : Int) ∣ u ∨ (p : Int) ∣ v)
    (h2 : ¬ (p : Int) ∣ 2)
    (h2p : S.add (sumTo S (fun _ => S.one) p) (sumTo S (fun _ => S.one) p) ≠ S.zero) :
    gaussSumPartner S p z = gaussSum S p z ↔ p % 4 = 1 := by
  constructor
  · intro hreal
    rcases odd_prime_mod4 hord.pos euclid h2 with h1 | h3
    · exact h1
    · exfalso
      have hneg := prime_gauss_sum_partner_mod4_eq_three S hz hord euclid h2 h3
      have hg_neg : gaussSum S p z = S.neg (gaussSum S p z) := hreal.symm.trans hneg
      have h2g : S.add (gaussSum S p z) (gaussSum S p z) = S.zero := by
        have hstep := congrArg (fun t => S.add (gaussSum S p z) t) hg_neg
        rw [S.add_neg] at hstep
        exact hstep
      have hprod := congrArg (fun t => S.mul (gaussSumPartner S p z) t) h2g
      rw [S.mul_add, MassKeeping.mul_zero, S.mul_comm (gaussSumPartner S p z),
          gaussSum_mul_partner S hz hord euclid h2] at hprod
      exact h2p hprod
  · exact prime_gauss_sum_partner_mod4_eq_one S hord euclid h2

/-- Galois / endomorphism transformation law (core-Lean counterpart of GRH `GaussRoot.exists_gauss`):
if a ring endomorphism `σ` sends `z ↦ z^a` with `¬ p ∣ a`, then `σ(g_p) = ±g_p` according to
whether `a` is a quadratic residue mod `p`. -/
theorem map_sumTo_hom (S : Scalars R) (σ : R → R)
    (h0 : σ S.zero = S.zero) (hadd : ∀ u v, σ (S.add u v) = S.add (σ u) (σ v))
    (f : Nat → R) (n : Nat) :
    σ (sumTo S f n) = sumTo S (fun x => σ (f x)) n := by
  induction n with
  | zero => exact h0
  | succ n ih => simp only [sumTo]; rw [hadd, ih]

theorem map_pow_hom (S : Scalars R) (σ : R → R)
    (h1 : σ S.one = S.one) (hmul : ∀ u v, σ (S.mul u v) = S.mul (σ u) (σ v))
    (x : R) (k : Nat) :
    σ (pow S x k) = pow S (σ x) k := by
  induction k with
  | zero => exact h1
  | succ k ih => simp only [pow]; rw [hmul, ih]

theorem hom_gaussSum_eq_scaled (S : Scalars R) (hord : ExactOrder S p z)
    (σ : R → R) (h0 : σ S.zero = S.zero) (h1 : σ S.one = S.one)
    (hadd : ∀ u v, σ (S.add u v) = S.add (σ u) (σ v))
    (hmul : ∀ u v, σ (S.mul u v) = S.mul (σ u) (σ v))
    (a : Int) (hσz : σ z = zp S p z a) :
    σ (gaussSum S p z) = gaussSumScaled S p z a := by
  have hp := hord.pos
  have hper := hord.period
  unfold gaussSum gaussSumScaled
  rw [map_sumTo_hom S σ h0 hadd]
  congr 1; funext x
  unfold zp
  rw [map_pow_hom S σ h1 hmul, hσz, ← zp_mul_nat S hp hper]
  apply zp_congr
  have hnn := Int.emod_nonneg (1 * (x : Int) * (x : Int)) (by omega : (p : Int) ≠ 0)
  have hval := Int.toNat_of_nonneg hnn
  rw [hval]
  refine ⟨-(a * ((1 * (x : Int) * (x : Int)) / (p : Int))), ?_⟩
  have he := Int.emod_add_mul_ediv (1 * (x : Int) * (x : Int)) (p : Int)
  have hmul_e : a * ((1 * (x : Int) * (x : Int)) % (p : Int)) +
      a * ((p : Int) * ((1 * (x : Int) * (x : Int)) / (p : Int))) =
      a * (1 * (x : Int) * (x : Int)) := by
    rw [← Int.mul_add, he]
  have hre1 : a * (1 * (x : Int) * (x : Int)) = a * (x : Int) * (x : Int) := by
    rw [Int.one_mul, Int.mul_assoc]
  have hre2 : a * ((p : Int) * ((1 * (x : Int) * (x : Int)) / (p : Int))) =
      (p : Int) * (a * ((1 * (x : Int) * (x : Int)) / (p : Int))) := by
    rw [← Int.mul_assoc, Int.mul_comm a (p : Int), Int.mul_assoc]
  rw [hre1, hre2] at hmul_e
  rw [Int.mul_neg]
  omega

theorem prime_gauss_sum_hom_isSquare (S : Scalars R) (hord : ExactOrder S p z)
    (euclid : ∀ u v : Int, (p : Int) ∣ u * v → (p : Int) ∣ u ∨ (p : Int) ∣ v)
    (σ : R → R) (h0 : σ S.zero = S.zero) (h1 : σ S.one = S.one)
    (hadd : ∀ u v, σ (S.add u v) = S.add (σ u) (σ v))
    (hmul : ∀ u v, σ (S.mul u v) = S.mul (σ u) (σ v))
    (a : Int) (ha : ¬ (p : Int) ∣ a) (hσz : σ z = zp S p z a)
    (r : Int) (hr : (p : Int) ∣ (r * r - a)) :
    σ (gaussSum S p z) = gaussSum S p z := by
  rw [hom_gaussSum_eq_scaled S hord σ h0 h1 hadd hmul a hσz]
  exact gaussSumScaled_of_isSquare S hord euclid a ha r hr

theorem prime_gauss_sum_hom_not_isSquare (S : Scalars R) (hz : NoZeroDivisors S)
    (hord : ExactOrder S p z)
    (euclid : ∀ u v : Int, (p : Int) ∣ u * v → (p : Int) ∣ u ∨ (p : Int) ∣ v)
    (h2 : ¬ (p : Int) ∣ 2)
    (σ : R → R) (h0 : σ S.zero = S.zero) (h1 : σ S.one = S.one)
    (hadd : ∀ u v, σ (S.add u v) = S.add (σ u) (σ v))
    (hmul : ∀ u v, σ (S.mul u v) = S.mul (σ u) (σ v))
    (a : Int) (ha : ¬ (p : Int) ∣ a) (hσz : σ z = zp S p z a)
    (hnsq : ∀ r : Int, ¬ (p : Int) ∣ (r * r - a)) :
    σ (gaussSum S p z) = S.neg (gaussSum S p z) := by
  rw [hom_gaussSum_eq_scaled S hord σ h0 h1 hadd hmul a hσz]
  exact gaussSumScaled_of_not_isSquare S hz hord euclid h2 a ha hnsq

/-! ## Section 5: Concrete fixtures and characteristic-2 countermodel -/

/-- `p = 3` (`3 % 4 = 3`) in characteristic-zero Eisenstein integers `ℤ[ω]`:
`g_3² = -3`. -/
theorem g3_eisenstein_sq_eq_neg_three :
    FiniteFieldGaussNormFixture.eisensteinStar.mul
      (gaussSum FiniteFieldGaussNormFixture.eisensteinStar.toScalars 3
        (FiniteFieldGaussNormFixture.omegaPow 1))
      (gaussSum FiniteFieldGaussNormFixture.eisensteinStar.toScalars 3
        (FiniteFieldGaussNormFixture.omegaPow 1)) =
      FiniteFieldGaussNormFixture.eisensteinStar.neg
        (sumTo FiniteFieldGaussNormFixture.eisensteinStar.toScalars
          (fun _ => FiniteFieldGaussNormFixture.eisensteinStar.one) 3) := by
  have hord : ExactOrder FiniteFieldGaussNormFixture.eisensteinStar.toScalars 3
      (FiniteFieldGaussNormFixture.omegaPow 1) := {
    pos := by omega
    period := by decide
    exact := fun j hj1 hj2 => by
      have : j = 1 ∨ j = 2 := by omega
      rcases this with rfl | rfl <;> decide
  }
  exact prime_gauss_sum_sq_mod4_eq_three FiniteFieldGaussNormFixture.eisensteinStar.toScalars
    FiniteFieldGaussNormFixture.eisenstein_nzd hord
    MassKeepingFixture.euclid3 MassKeepingFixture.not2 rfl

/-- `p = 5` (`5 % 4 = 1`) in `Z/11` with `z = 3` (exact order 5): `g_5² = +5`. -/
def S11 : Scalars (Fin 11) where
  zero := 0
  one := 1
  add := (· + ·)
  mul := (· * ·)
  neg := fun a => -a
  add_assoc := by decide
  add_comm := by decide
  add_zero := by decide
  add_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  mul_one := by decide
  mul_add := by decide

theorem euclid5 : ∀ u v : Int, (5 : Int) ∣ u * v → (5 : Int) ∣ u ∨ (5 : Int) ∣ v := by
  intro u v h
  have hmod : (u * v) % 5 = 0 := Int.emod_eq_zero_of_dvd h
  rw [Int.mul_emod] at hmod
  have hu0 := Int.emod_nonneg u (by omega : (5 : Int) ≠ 0)
  have hu1 := Int.emod_lt_of_pos u (by omega : (0 : Int) < 5)
  have hv0 := Int.emod_nonneg v (by omega : (5 : Int) ≠ 0)
  have hv1 := Int.emod_lt_of_pos v (by omega : (0 : Int) < 5)
  by_cases hu : u % 5 = 0
  · left; exact Int.dvd_of_emod_eq_zero hu
  · by_cases hv : v % 5 = 0
    · right; exact Int.dvd_of_emod_eq_zero hv
    · exfalso
      have hu_cases : u % 5 = 1 ∨ u % 5 = 2 ∨ u % 5 = 3 ∨ u % 5 = 4 := by omega
      have hv_cases : v % 5 = 1 ∨ v % 5 = 2 ∨ v % 5 = 3 ∨ v % 5 = 4 := by omega
      rcases hu_cases with huc | huc | huc | huc <;>
        rcases hv_cases with hvc | hvc | hvc | hvc <;>
        simp [huc, hvc] at hmod

theorem g5_mod11_sq_eq_five :
    S11.mul (gaussSum S11 5 (3 : Fin 11)) (gaussSum S11 5 (3 : Fin 11)) =
      sumTo S11 (fun _ => S11.one) 5 := by
  have hnzd : NoZeroDivisors S11 := fun a b h => by revert a b h; decide
  have hord : ExactOrder S11 5 (3 : Fin 11) := {
    pos := by omega
    period := by decide
    exact := fun j hj1 hj2 => by
      have : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> decide
  }
  exact prime_gauss_sum_sq_mod4_eq_one S11 hnzd hord euclid5 (by decide) rfl

/-- Countermodel to dropping `2 * p ≠ 0` in `prime_gauss_sum_real_iff`:
in the characteristic-2 field `GF(4) = 𝔽₂[ω]` (`ω² + ω + 1 = 0`), `ω` has exact order `p = 3`
(`3 % 4 = 3`), yet `g_3⁻ = g_3` (`1 = 1`) because `2 = 0` in `GF(4)`. -/
def gf4Add (a b : Fin 4) : Fin 4 :=
  match a.val, b.val with
  | 0, _ => b
  | _, 0 => a
  | 1, 1 => 0
  | 1, 2 => 3
  | 1, 3 => 2
  | 2, 1 => 3
  | 2, 2 => 0
  | 2, 3 => 1
  | 3, 1 => 2
  | 3, 2 => 1
  | 3, 3 => 0
  | _, _ => 0

def gf4Mul (a b : Fin 4) : Fin 4 :=
  match a.val, b.val with
  | 0, _ => 0
  | _, 0 => 0
  | 1, _ => b
  | _, 1 => a
  | 2, 2 => 3
  | 2, 3 => 1
  | 3, 2 => 1
  | 3, 3 => 2
  | _, _ => 0

def SGF4 : Scalars (Fin 4) where
  zero := 0
  one := 1
  add := gf4Add
  mul := gf4Mul
  neg := id
  add_assoc := by decide
  add_comm := by decide
  add_zero := by decide
  add_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  mul_one := by decide
  mul_add := by decide

theorem char2_gf4_real_iff_countermodel :
    gaussSumPartner SGF4 3 (2 : Fin 4) = gaussSum SGF4 3 (2 : Fin 4) ∧
    (3 : Nat) % 4 ≠ 1 := by
  constructor
  · decide
  · omega

end PhaseKernels.PrimeGaussSignLaw

#print axioms PhaseKernels.PrimeGaussSignLaw.fermat_little
#print axioms PhaseKernels.PrimeGaussSignLaw.wilson_units
#print axioms PhaseKernels.PrimeGaussSignLaw.neg_one_is_square_of_mod4_eq_one
#print axioms PhaseKernels.PrimeGaussSignLaw.neg_one_not_square_of_mod4_eq_three
#print axioms PhaseKernels.PrimeGaussSignLaw.gaussSumScaled_of_isSquare
#print axioms PhaseKernels.PrimeGaussSignLaw.gaussSumScaled_of_not_isSquare
#print axioms PhaseKernels.PrimeGaussSignLaw.prime_gauss_sum_sq
#print axioms PhaseKernels.PrimeGaussSignLaw.prime_gauss_sum_real_iff
#print axioms PhaseKernels.PrimeGaussSignLaw.prime_gauss_sum_hom_isSquare
#print axioms PhaseKernels.PrimeGaussSignLaw.prime_gauss_sum_hom_not_isSquare
#print axioms PhaseKernels.PrimeGaussSignLaw.g3_eisenstein_sq_eq_neg_three
#print axioms PhaseKernels.PrimeGaussSignLaw.g5_mod11_sq_eq_five
#print axioms PhaseKernels.PrimeGaussSignLaw.char2_gf4_real_iff_countermodel
