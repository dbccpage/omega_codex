import Gln.PCurvature.GrothendieckKatz.Line.Defs

noncomputable section

open Polynomial
open scoped PowerSeries
open scoped Matrix

namespace GrothendieckKatz

namespace NewtonPolygon

variable {k ι : Type} [Field k] {ν : ℕ}

theorem exists_prime_not_isUnit (A : Type) [CommRing A] [IsDomain A] [CharZero A]
    (hA : Algebra.FiniteType ℤ A) (p₀ : ℕ) : ∃ p ≥ p₀, p.Prime ∧ ¬ IsUnit (p : A) := by
  have : Algebra.FinitePresentation ℤ A := Algebra.FinitePresentation.of_finiteType.1 hA
  have hopen := PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation
    (R := ℤ) (S := A)
  obtain ⟨_, ⟨n, rfl⟩, hn, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (Set.mem_range_self (⊥ : PrimeSpectrum A)) hopen.isOpen_range
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hn
  obtain ⟨p, hle, hp⟩ := Nat.exists_infinite_primes (p₀ + n.natAbs + 1)
  have hprime := Nat.prime_iff_prime_int.1 hp
  have hpn : n ∉ Ideal.span {(p : ℤ)} := fun h => by
    have := Nat.le_of_dvd (by omega) (Int.natCast_dvd.1 (Ideal.mem_span_singleton.1 h))
    omega
  obtain ⟨P, hP⟩ := @hsub ⟨_, (Ideal.span_singleton_prime hprime.ne_zero).2 hprime⟩ hpn
  have hmem : (p : ℤ) ∈ (PrimeSpectrum.comap (algebraMap ℤ A) P).asIdeal := by
    rw [hP]
    exact Ideal.mem_span_singleton_self _
  exact ⟨p, by omega, hp, fun hu =>
    P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ (by simpa using hmem) hu)⟩

theorem not_zeroModP_pow [CharZero k] {ρ : k} (hρ : ρ ≠ 0) : ¬ ZeroModP fun p => ρ ^ p := by
  intro h
  obtain ⟨R, p₀, hR, h⟩ := zeroModP_pow_mul h ρ⁻¹ id
  obtain ⟨p, hle, hp, hu⟩ := exists_prime_not_isUnit R (R.fg_iff_finiteType.1 hR) p₀
  obtain ⟨r, hr, e⟩ := h p hle hp
  exact hu (isUnit_iff_exists_inv.2 ⟨⟨r, hr⟩, Subtype.ext (by simpa [hρ] using e.symm)⟩)

theorem exists_root_ne_zero [IsAlgClosed k] {γ : Fin (ν + 1) → k} {j : Fin (ν + 1)}
    (hj : γ j ≠ 0) : ∃ ρ : k, ρ ≠ 0 ∧ ∑ i : Fin (ν + 1), ρ ^ (i : ℕ) * γ i = ρ ^ (ν + 1) := by
  have hpos (i : Fin (ν + 1)) : ν + 1 - i ≠ 0 := by omega
  have hinj (i : Fin (ν + 1)) : ν + 1 - i = ν + 1 - j ↔ i = j := by omega
  let Q : k[X] := ∑ i : Fin (ν + 1), monomial (ν + 1 - i) (γ i) - 1
  have hQ : Q.coeff (ν + 1 - j) = γ j := by
    simp only [Q, coeff_sub, finsetSum_coeff, coeff_monomial, coeff_one, hinj, hpos]
    simp
  obtain ⟨σ, hσ⟩ := IsAlgClosed.exists_root Q fun h => hj <| by
    rw [← hQ, eq_C_of_degree_eq_zero h, coeff_C]
    simp [hpos]
  have hsum : ∑ i : Fin (ν + 1), γ i * σ ^ (ν + 1 - i) = 1 := by
    simpa [Q, eval_finsetSum, sub_eq_zero] using hσ
  have hσ0 : σ ≠ 0 := by
    rintro rfl
    simp [hpos] at hsum
  refine ⟨σ⁻¹, inv_ne_zero hσ0, ?_⟩
  rw [← mul_one (σ⁻¹ ^ (ν + 1)), ← hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_sub₀ σ hσ0 i.is_lt.le, inv_pow, inv_pow]
  field_simp

theorem vecMul_companion {γ : Fin (ν + 1) → k} {ρ : k}
    (hρ : ∑ i : Fin (ν + 1), ρ ^ (i : ℕ) * γ i = ρ ^ (ν + 1)) :
    (fun i : Fin (ν + 1) => ρ ^ (i : ℕ)) ᵥ* companion γ =
      ρ • fun i : Fin (ν + 1) => ρ ^ (i : ℕ) := by
  ext j
  induction j using Fin.lastCases with
  | last => simpa [Matrix.vecMul, dotProduct, companion, pow_succ'] using hρ
  | cast j =>
    have e (i : Fin (ν + 1)) : (i : ℕ) = j + 1 ↔ i = j.succ := Fin.val_inj (b := j.succ)
    simp [Matrix.vecMul, dotProduct, companion, e, pow_succ']

theorem vecMul_pow [Fintype ι] [DecidableEq ι] {M : Matrix ι ι k} {v : ι → k} {ρ : k}
    (h : v ᵥ* M = ρ • v) (n : ℕ) : v ᵥ* (M ^ n) = ρ ^ n • v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← Matrix.vecMul_vecMul, ih, Matrix.smul_vecMul, h, smul_smul, pow_succ]

theorem eq_zero_of_zeroModP_companion_pow [CharZero k] [IsAlgClosed k] {γ : Fin (ν + 1) → k}
    (h : ∀ i, ZeroModP fun p => (companion γ ^ p) i 0) (j : Fin (ν + 1)) : γ j = 0 := by
  by_contra hj
  obtain ⟨ρ, hρ0, hρ⟩ := exists_root_ne_zero hj
  refine not_zeroModP_pow hρ0 (zeroModP_congr
    (zeroModP_sum fun i => zeroModP_mul (h i) (ρ ^ (i : ℕ))) fun p => ?_)
  simpa [Matrix.vecMul, dotProduct] using congrFun (vecMul_pow (vecMul_companion hρ) p) 0

def toHahn : LaurentSeries k →+* HahnSeries ℚ k :=
  HahnSeries.embDomainRingHom (Int.castAddHom ℚ) Int.cast_injective fun _ _ => Int.cast_le

theorem coeff_toHahn_intCast (f : LaurentSeries k) (m : ℤ) : (toHahn f).coeff m = f.coeff m :=
  HahnSeries.embDomain_mk_coeff (f := (Int.cast : ℤ → ℚ)) Int.cast_injective fun _ _ => Int.cast_le

theorem coeff_toHahn_cases (P : k → Prop) {f : LaurentSeries k} {q : ℚ} (h0 : P 0)
    (h : ∀ m : ℤ, (m : ℚ) = q → P (f.coeff m)) : P ((toHahn f).coeff q) := by
  by_cases hq : ∃ m : ℤ, (m : ℚ) = q
  · obtain ⟨m, rfl⟩ := hq
    rw [coeff_toHahn_intCast]
    exact h m rfl
  · have e : (toHahn f).coeff q = 0 := HahnSeries.embDomain_of_notMem_range hq
    rwa [e]

structure HasInitialTerm (f : LaurentSeries k) (q : ℚ) (a : k) : Prop where
  coeff_of_lt : ∀ r < q, (toHahn f).coeff r = 0
  coeff_eq : (toHahn f).coeff q = a

namespace HasInitialTerm

variable {f g : LaurentSeries k} {q q' : ℚ} {a b : k}

theorem of_exponent_eq (h : HasInitialTerm f q a) (e : q = q') : HasInitialTerm f q' a := e ▸ h

theorem le_of_coeff_ne_zero (h : HasInitialTerm f q a) (h' : (toHahn f).coeff q' ≠ 0) : q ≤ q' :=
  not_lt.1 fun hlt => h' (h.coeff_of_lt _ hlt)

protected theorem zero : HasInitialTerm (0 : LaurentSeries k) q 0 := ⟨by simp, by simp⟩

protected theorem one : HasInitialTerm (1 : LaurentSeries k) 0 1 :=
  ⟨fun r hr => by simp [hr.ne], by simp⟩

protected theorem add (hf : HasInitialTerm f q a) (hg : HasInitialTerm g q b) :
    HasInitialTerm (f + g) q (a + b) :=
  ⟨fun r hr => by simp [hf.coeff_of_lt r hr, hg.coeff_of_lt r hr],
    by simp [hf.coeff_eq, hg.coeff_eq]⟩

protected theorem sum [Fintype ι] {f : ι → LaurentSeries k} {a : ι → k}
    (h : ∀ i, HasInitialTerm (f i) q (a i)) : HasInitialTerm (∑ i, f i) q (∑ i, a i) := by
  refine ⟨fun r hr => ?_, ?_⟩ <;> rw [map_sum, HahnSeries.coeff_sum]
  · exact Finset.sum_eq_zero fun i _ => (h i).coeff_of_lt r hr
  · exact Finset.sum_congr rfl fun i _ => (h i).coeff_eq

protected theorem mul (hf : HasInitialTerm f q a) (hg : HasInitialTerm g q' b) :
    HasInitialTerm (f * g) (q + q') (a * b) := by
  refine ⟨fun r hr => ?_, ?_⟩ <;> rw [map_mul, HahnSeries.coeff_mul]
  · refine Finset.sum_eq_zero fun x hx => False.elim ?_
    obtain ⟨h₁, h₂, e⟩ := Finset.mem_antidiagonal.1 hx
    linarith [hf.le_of_coeff_ne_zero h₁, hg.le_of_coeff_ne_zero h₂]
  · rw [← hf.coeff_eq, ← hg.coeff_eq]
    refine Finset.sum_eq_single (q, q') (fun x hx hne => (hne ?_).elim) fun hx => ?_
    · obtain ⟨h₁, h₂, e⟩ := Finset.mem_antidiagonal.1 hx
      apply Prod.ext <;> dsimp only <;>
        linarith [hf.le_of_coeff_ne_zero h₁, hg.le_of_coeff_ne_zero h₂]
    · by_contra h
      exact hx (Finset.mem_antidiagonal.2 ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h, rfl⟩)

theorem of_shift {s : ℤ} (hf : HasInitialTerm f q a)
    (hg : ∀ m, f.coeff m = 0 → g.coeff (m + s) = 0) (hq : q' < q + s) : HasInitialTerm g q' 0 := by
  have key (r : ℚ) (hr : r ≤ q') : (toHahn g).coeff r = 0 := by
    refine coeff_toHahn_cases (· = 0) rfl fun m hm => ?_
    have h := hf.coeff_of_lt (m - s : ℤ) (by push_cast; linarith)
    rw [coeff_toHahn_intCast] at h
    simpa using hg _ h
  exact ⟨fun r hr => key r hr.le, key q' le_rfl⟩

end HasInitialTerm

theorem hasInitialTerm_iterMatrix [Fintype ι] [DecidableEq ι]
    {D : LaurentSeries k → LaurentSeries k} {s : ℤ}
    (hD : ∀ f m, f.coeff m = 0 → (D f).coeff (m + s) = 0) {μ : ℚ} (hμ : μ < s) (w : ι → ℚ)
    {A : Matrix ι ι (LaurentSeries k)} {M : Matrix ι ι k}
    (hA : ∀ i j, HasInitialTerm (A i j) (μ + w j - w i) (M i j)) (n : ℕ) (i j : ι) :
    HasInitialTerm (iterMatrix D A n i j) (n * μ + w j - w i) ((M ^ n) i j) := by
  induction n generalizing i with
  | zero =>
    rw [iterMatrix, pow_zero, Matrix.one_apply, Matrix.one_apply]
    split_ifs with h
    · exact HasInitialTerm.one.of_exponent_eq (by simp [h])
    · exact .zero
  | succ n ih =>
    rw [← zero_add ((M ^ (n + 1)) i j), iterMatrix, pow_succ', Matrix.add_apply, Matrix.map_apply,
      Matrix.mul_apply, Matrix.mul_apply]
    exact .add ((ih i).of_shift (hD _) (by push_cast; linarith))
      (.sum fun l => ((hA i l).mul (ih l)).of_exponent_eq (by push_cast; ring))

theorem hasInitialTerm_companion {c : Fin (ν + 1) → LaurentSeries k} {γ : Fin (ν + 1) → k} {μ : ℚ}
    (h : ∀ i, HasInitialTerm (c i) (μ * (ν + 1 - (i : ℕ))) (γ i)) (i j : Fin (ν + 1)) :
    HasInitialTerm (companion c i j) (μ + μ * (j : ℕ) - μ * (i : ℕ)) (companion γ i j) := by
  simp only [companion, Matrix.of_apply]
  split_ifs with hj hi
  · exact (h i).of_exponent_eq (by rw [hj, Fin.val_last]; ring)
  · exact HasInitialTerm.one.of_exponent_eq (by rw [hi]; push_cast; ring)
  · exact .zero

theorem exists_slope [Finite ι] (c : ι → LaurentSeries k) (d : ι → ℚ) (hd : ∀ i, 0 < d i) {j : ι}
    (hj : c j ≠ 0) : ∃ (μ : ℚ) (γ : ι → k), γ ≠ 0 ∧ ∀ i, HasInitialTerm (c i) (μ * d i) (γ i) := by
  obtain ⟨l, hl, hmin⟩ := Set.exists_min_image {i | c i ≠ 0} (fun i => ((c i).order : ℚ) / d i)
    (Set.toFinite _) ⟨j, hj⟩
  refine ⟨(c l).order / d l, fun i => (toHahn (c i)).coeff ((c l).order / d l * d i),
    Function.ne_iff.2 ⟨l, ?_⟩, fun i => ⟨fun r hr => ?_, rfl⟩⟩
  · rw [div_mul_cancel₀ _ (hd l).ne', coeff_toHahn_intCast]
    exact mt HahnSeries.coeff_order_eq_zero.1 hl
  · by_cases hi : c i = 0
    · simp [hi]
    refine coeff_toHahn_cases (· = 0) rfl fun m hm => HahnSeries.coeff_eq_zero_of_lt_order ?_
    exact Int.cast_lt.1 ((hm.trans_lt hr).trans_le ((le_div_iff₀ (hd i)).1 (hmin i hi)))

end NewtonPolygon

open NewtonPolygon in
theorem coeff_eq_zero_of_zero_curvature {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {ν : ℕ}
    (D : LaurentSeries k → LaurentSeries k) (s : ℤ)
    (hD : ∀ f m, f.coeff m = 0 → (D f).coeff (m + s) = 0) (c : Fin (ν + 1) → LaurentSeries k)
    (h : ∃ (R : Subalgebra ℤ k) (p₀ : ℕ), R.FG ∧ ∀ p ≥ p₀, p.Prime →
      ∀ j m, ∃ r ∈ R, (iterMatrix D (companion c) p j 0).coeff m = p * r)
    (j : Fin (ν + 1)) {m : ℤ} (hm : m < s * ((ν : ℤ) + 1 - (j : ℕ))) : (c j).coeff m = 0 := by
  by_contra hne
  have hd (i : Fin (ν + 1)) : (0 : ℚ) < ν + 1 - (i : ℕ) := sub_pos.2 (by exact_mod_cast i.is_lt)
  obtain ⟨μ, γ, hγ, hc⟩ := exists_slope c _ hd (HahnSeries.ne_zero_of_coeff_ne_zero hne)
  rw [← coeff_toHahn_intCast] at hne
  have hμ : μ < s := lt_of_mul_lt_mul_right
    (((hc j).le_of_coeff_ne_zero hne).trans_lt (by exact_mod_cast hm)) (hd j).le
  obtain ⟨R, p₀, hR, h⟩ := h
  refine hγ (funext (eq_zero_of_zeroModP_companion_pow fun i => ⟨R, p₀, hR, fun p hle hp => ?_⟩))
  have hi := hasInitialTerm_iterMatrix hD hμ (fun i : Fin (ν + 1) => μ * (i : ℕ))
    (hasInitialTerm_companion hc) p i 0
  simp only [← hi.coeff_eq]
  exact coeff_toHahn_cases (fun a : k => ∃ r ∈ R, a = p * r) ⟨0, zero_mem R, by simp⟩
    fun m _ => h p hle hp i m

end GrothendieckKatz
