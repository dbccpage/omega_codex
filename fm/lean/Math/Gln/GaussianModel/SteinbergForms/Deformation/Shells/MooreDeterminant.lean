import Gln.GaussianModel.SteinbergForms.Deformation.Shells.PeriodicValuations

noncomputable section

namespace SteinbergForms.Deform.Shell

open SteinbergRankThree.Half Filter Polynomial
open SteinbergRankThree.Datum (ℓ)
open scoped NNReal

theorem moore_ne_zero {K : Type*} [Field K] (p : ℕ) [h : Fact p.Prime] [CharP K p] {r : ℕ} {Z : Fin r → K}
    (i : ∀ c : Fin r → ℤ, ∑ j, c j * Z j = 0 → ∀ j, ↑p ∣ c j) : (Matrix.of fun j (t : Fin r) => Z j ^ p ^ t.1).det ≠ 0 := fun e => by
  obtain ⟨c, n, e⟩ := Matrix.exists_mulVec_eq_zero_iff.2 e
  have : ∑ t : Fin r, monomial (p ^ t.1) (c t) = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f := fun a : Fin r → Fin p => ∑ j, (a j).1 • Z j) (fun a b e => ?_) (fun a => ?_) ?_
    · ext j
      exact (Nat.modEq_iff_dvd.2 (i (fun j => (b j).1 - (a j).1) (by simpa [sub_mul, sub_eq_zero] using e.symm) j)).eq_of_lt_of_lt (a j).2 (b j).2
    · simp only [eval_finsetSum, eval_monomial, ← iterateFrobenius_def, map_sum, map_nsmul, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun j _ => ?_
      simp only [mul_smul_comm, ← Finset.smul_sum]
      exact smul_eq_zero_of_right _ (by simpa [Matrix.mulVec, dotProduct, mul_comm, iterateFrobenius_def] using congrFun e j)
    · refine (natDegree_sum_le_of_forall_le _ _ (n := p ^ r - 1) fun t _ => (natDegree_monomial_le _).trans ?_).trans_lt (by simp [h.out.pos])
      exact Nat.le_sub_one_of_lt (Nat.pow_lt_pow_right h.out.one_lt t.2)
  refine n (funext fun t => ?_)
  simpa [coeff_monomial, (Nat.pow_right_injective h.out.two_le).eq_iff, Fin.val_inj] using congr(coeff $this (p ^ t.1))

variable [SteinbergRankThree.Datum] {r : ℕ} {Z c : Fin r → Cl}

def valuationIntegers₃ : ValuationSubring Cl := (NormedField.valuation (K := Cl)).valuationSubring

open IsLocalRing

theorem residue_eq_zero {x : valuationIntegers₃} : residue _ x = 0 ↔ ‖x.1‖₊ < 1 := (residue_eq_zero_iff x).trans (Valuation.mem_maximalIdeal_iff _ _)

instance : CharP (ResidueField valuationIntegers₃) ℓ := (CharP.charP_iff_prime_eq_zero Fact.out).2 <| by
  rw [← map_natCast (residue valuationIntegers₃), residue_eq_zero]; simpa using inv_lt_one_of_one_lt₀ one_lt_ell

theorem exists_valuationIntegers_lift {α : Type} {f : α → Cl} (h : ∀ i, ‖f i‖₊ ≤ 1) : ∃ g : α → valuationIntegers₃, f = fun i => (g i).1 := ⟨fun i => ⟨f i, h i⟩, rfl⟩

structure Independent (Z : Fin r → Cl) : Prop where
  le (j) : ‖Z j‖₊ ≤ 1
  dvd (c : Fin r → ℤ) : ‖∑ j, c j * Z j‖₊ < 1 → ∀ j, ↑ℓ ∣ c j

namespace Independent

theorem det {Z : Fin r → valuationIntegers₃} (h : Independent fun j => (Z j).1) : (Matrix.of fun j (t : Fin r) => residue _ (Z j) ^ ℓ ^ t.1).det ≠ 0 :=
  moore_ne_zero ℓ fun c e => h.dvd c (by simpa using (residue_eq_zero (x := ∑ j, (c j : valuationIntegers₃) * Z j)).1 (by simpa using e))

theorem left (h : Independent Z) (l : ∀ t, ‖c t‖₊ ≤ 1) (e : ∀ j, ‖∑ t, (Z j * c t) ^ ℓ ^ t.1‖₊ < 1) (t) : ‖c t‖₊ < 1 := by
  obtain ⟨Z, rfl⟩ := exists_valuationIntegers_lift h.le
  obtain ⟨c, rfl⟩ := exists_valuationIntegers_lift l
  refine residue_eq_zero.1 (eq_zero_of_pow_eq_zero (congrFun (Matrix.eq_zero_of_mulVec_eq_zero h.det (v := fun t => residue _ (c t) ^ ℓ ^ t.1) ?_) t))
  ext j
  simpa [Matrix.mulVec, dotProduct, mul_pow] using (residue_eq_zero (x := ∑ t, (Z j * c t) ^ ℓ ^ t.1)).2 (by simpa using e j)

theorem right (h : Independent Z) (l : ∀ j, ‖c j‖₊ ≤ 1) (e : ∀ t < r, ‖∑ j, Z j * c j ^ ℓ ^ t‖₊ < 1) (j) : ‖c j‖₊ < 1 := by
  obtain ⟨Z, rfl⟩ := exists_valuationIntegers_lift h.le
  obtain ⟨c, rfl⟩ := exists_valuationIntegers_lift l
  refine residue_eq_zero.1 (eq_zero_of_pow_eq_zero (congrFun (Matrix.eq_zero_of_vecMul_eq_zero h.det (v := fun j => residue _ (c j) ^ ℓ ^ (r - 1)) ?_) j))
  ext t
  have := congrArg (iterateFrobenius _ ℓ t.1) ((residue_eq_zero (x := ∑ j, Z j * c j ^ ℓ ^ (r - 1 - t))).2 (by simpa using e _ (by omega)))
  simp only [map_sum, map_mul, map_pow, map_zero] at this
  simpa [Matrix.vecMul, dotProduct, iterateFrobenius_def, ← pow_mul, ← pow_add, show t + (r - 1 - t) = r - 1 by omega, mul_comm] using this

end Independent

theorem telescope {A c : ℤ → Cl} {a : ℤ} (l : ∀ k, ‖A k‖₊ ≤ 1) (e : ∀ k, ‖c k - (A k - A (k - 1) ^ ℓ)‖₊ < 1) (bot : ∀ᶠ k in atBot, ‖A k‖₊ < 1)
    (top : ∀ᶠ k in atTop, ‖A k‖₊ < 1) (out : ∀ k, k ≤ a - r ∨ a < k → ‖c k‖₊ < 1) : ‖∑ t : Fin r, c (a - t) ^ ℓ ^ t.1‖₊ < 1 := by
  obtain ⟨c, rfl⟩ := exists_valuationIntegers_lift fun k => (le_congr (e k).le).2 (sub_le (l k) (by simpa using pow_le_one' (l _) _))
  obtain ⟨A, rfl⟩ := exists_valuationIntegers_lift l
  simp only [← residue_eq_zero] at bot top out
  replace e (k) : residue _ (c k) = residue _ (A k) - residue _ (A (k - 1)) ^ ℓ := by
    simpa [sub_eq_zero] using (residue_eq_zero (x := c k - (A k - A (k - 1) ^ ℓ))).2 (e k)
  have s (k) (h : k + 1 ≤ a - r ∨ a < k + 1) : residue _ (A (k + 1)) = 0 ↔ residue _ (A k) = 0 := by
    rw [sub_eq_zero.1 ((e _).symm.trans (out (k + 1) h)), add_sub_cancel_right, pow_eq_zero_iff (NeZero.ne _)]
  have z {i j} (l : i ≤ j) (h : j ≤ a - r ∨ a ≤ i) : residue _ (A j) = 0 ↔ residue _ (A i) = 0 := by
    induction j, l using Int.leInduction with
    | base => rfl
    | succ j l k => rw [s j (by omega), k (by omega)]
  obtain ⟨i, x, u⟩ := (bot.and (eventually_le_atBot (a - r))).exists
  obtain ⟨j, y, v⟩ := (top.and (eventually_ge_atTop a)).exists
  have := Finset.sum_range_sub' (fun t : ℕ => residue _ (A (a - t)) ^ ℓ ^ t) r
  rw [Finset.sum_range, (z u (.inl le_rfl)).2 x, Nat.cast_zero, sub_zero, (z v (.inr le_rfl)).1 y] at this
  simpa using (residue_eq_zero (x := ∑ t : Fin r, c (a - t) ^ ℓ ^ t.1)).1
    (by simpa [e, sub_pow_char_pow, ← pow_mul, pow_succ', sub_sub, NeZero.ne ℓ] using this)

end SteinbergForms.Deform.Shell
