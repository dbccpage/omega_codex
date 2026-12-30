import Mathlib

open WittVector Finset Module
open Polynomial hiding constantCoeff constantCoeff_apply constantCoeff_surjective
noncomputable section
namespace PeriodRingTheory

def frPow {A : Type} [CommRing A] {d : ℕ} (σ : A → A) (Φ : Matrix (Fin d) (Fin d) A) :
    ℕ → Matrix (Fin d) (Fin d) A
  | 0 => 1
  | n + 1 => Φ * (frPow σ Φ n).map σ

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [IsAlgClosed k] [CharP k p]

local notation "W" => WittVector p k
local notation "K" => FractionRing (WittVector p k)

theorem surjective_of_mod_p {A : Type} [CommRing A] [Algebra W A] [Module.Free W A]
    [Module.Finite W A] (P : A →+ A) (h : ∀ z, ∃ y w, z = P y + p * w) : Function.Surjective P := by
  have hI : (Ideal.span {(p : ℤ)}).map (algebraMap ℤ W) = Ideal.span {(p : W)} := by
    simp [Ideal.map_span]
  have : IsHausdorff (Ideal.span {(p : ℤ)}) A := by
    rw [← IsHausdorff.map_algebraMap_iff (S := W), hI]
    exact .of_isLocalRing _ _ (Ideal.span_singleton_ne_top (irreducible p).not_isUnit)
  have : IsPrecomplete (Ideal.span {(p : ℤ)}) A := by
    rw [← IsPrecomplete.map_algebraMap_iff (S := W), hI]
    let b := Module.Free.chooseBasis W A
    refine ⟨fun f hf => ?_⟩
    choose L hL using fun j => IsPrecomplete.prec' (I := Ideal.span {(p : W)})
      (fun n => b.coord j (f n)) fun {m n} hmn => ((hf hmn).map (b.coord j)).mono (by
        rw [Submodule.map_smul'']
        exact Submodule.smul_mono le_rfl le_top)
    refine ⟨∑ j, L j • b j, fun n => ?_⟩
    rw [SModEq.sub_mem, ← b.sum_repr (f n), ← sum_sub_distrib]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [← sub_smul]
    exact Submodule.smul_mem_smul (by simpa [SModEq.sub_mem] using hL j n) trivial
  refine surjective_of_mkQ_comp_surjective (I := Ideal.span {(p : ℤ)}) (f := P.toIntLinearMap)
    fun z => ?_
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ z
  obtain ⟨y, w, rfl⟩ := h z
  refine ⟨y, ((Submodule.Quotient.eq _).2 ?_).symm⟩
  simpa using Submodule.smul_mem_smul (Ideal.mem_span_singleton_self (p : ℤ)) (Submodule.mem_top (x := w))

theorem exists_additive {A : Type} [CommRing A] [Algebra W A] [Module.Free W A]
    [Module.Finite W A] {π : A} {e : ℕ} (he : π ^ e = p) {σ : A →+* A} (hπ : σ π = π)
    {ρ : A →+* k} (hs : Function.Surjective ρ) (hker : ∀ x, ρ x = 0 ↔ π ∣ x) {q : ℕ} (hq : 1 < q)
    (hρ : ∀ x, ρ (σ x) = ρ x ^ q) {n i : ℕ} (d : ℕ → A) (hi : i < n) (hd : ρ (d i) ≠ 0) :
    (∀ z, ∃ y, ∑ j ∈ range n, d j * (σ ^ j) y = z) ∧ ∀ i' < n, i' ≠ i → ρ (d i') ≠ 0 →
      ∃ y, ρ y ≠ 0 ∧ ∑ j ∈ range n, d j * (σ ^ j) y = 0 := by
  let P : A →+ A := ∑ j ∈ range n, (AddMonoidHom.mulLeft (d j)).comp (σ ^ j).toAddMonoidHom
  have hP : ∀ y, P y = ∑ j ∈ range n, d j * (σ ^ j) y := fun y => by
    simp [P, AddMonoidHom.finsetSum_apply]
  have hPπ : ∀ y, P (π * y) = π * P y := fun y => by
    simp [hP, mul_sum, Function.iterate_fixed hπ, mul_left_comm]
  let Q : k[X] := ∑ j ∈ range n, monomial (q ^ j) (ρ (d j))
  have hpow : ∀ j y, ρ ((σ ^ j) y) = ρ y ^ q ^ j := fun j y => by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', RingHom.mul_def, RingHom.comp_apply, hρ, ih, ← pow_mul, pow_succ]
  have hQ : ∀ y, Q.eval (ρ y) = ρ (P y) := fun y => by
    simp only [Q, hP, eval_finsetSum, eval_monomial, map_sum, map_mul, hpow]
  have hc : ∀ j < n, Q.coeff (q ^ j) = ρ (d j) := fun j hj => by
    simp [Q, coeff_monomial, (Nat.pow_right_injective hq).eq_iff, hj]
  have step : ∀ z, ∃ y w, z = P y + π * w := fun z => by
    have hq0 : 0 < q ^ i := by positivity
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (Q - C (ρ z)) (natDegree_pos_iff_degree_pos.1
      (hq0.trans_le (le_natDegree_of_ne_zero (by
        rwa [coeff_sub, coeff_C_of_ne_zero hq0.ne', sub_zero, hc i hi])))).ne'
    obtain ⟨y, rfl⟩ := hs x
    obtain ⟨w, hw⟩ := (hker (z - P y)).1 (by
      rw [map_sub, ← hQ, sub_eq_zero]
      exact (sub_eq_zero.1 (by simpa using hx)).symm)
    exact ⟨y, w, by rw [← hw, add_sub_cancel]⟩
  have steps : ∀ j z, ∃ y w, z = P y + π ^ j * w := fun j z => by
    have hj : ∀ j y, P (π ^ j * y) = π ^ j * P y := fun j y => by
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ', mul_assoc, hPπ, ih, mul_assoc]
    induction j with
    | zero => exact ⟨0, z, by simp⟩
    | succ j ih =>
      obtain ⟨y, w, rfl⟩ := ih
      obtain ⟨y', w', rfl⟩ := step w
      exact ⟨y + π ^ j * y', w', by rw [map_add, hj]; ring⟩
  have surj := surjective_of_mod_p (p := p) (k := k) P (he ▸ steps e)
  refine ⟨fun z => by simpa only [hP] using surj z, fun i' hi' hne hd' => ?_⟩
  obtain ⟨Q', hQ', hX⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd Q
    (fun h => hd (by rw [← hc i hi, h, coeff_zero])) 0
  have hdeg : Q'.degree ≠ 0 := fun h => by
    rw [eq_C_of_degree_eq_zero h, C_0, sub_zero, mul_comm] at hQ'
    have key : ∀ j < n, ρ (d j) ≠ 0 → q ^ j = rootMultiplicity 0 Q := fun j hj h => by
      by_contra h'
      rw [← hc j hj, hQ', coeff_C_mul_X_pow, if_neg h'] at h
      exact h rfl
    exact hne (Nat.pow_right_injective hq ((key i' hi' hd').trans (key i hi hd).symm))
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root Q' hdeg
  obtain ⟨y, rfl⟩ := hs x
  obtain ⟨w, hw⟩ := (hker (P y)).1 (by rw [← hQ, hQ', eval_mul, hx.eq_zero, mul_zero])
  obtain ⟨z, rfl⟩ := surj w
  refine ⟨y - π * z, ?_, by rw [← hP, map_sub, hPπ, hw, sub_self]⟩
  rw [map_sub, (hker _).2 (dvd_mul_right _ _), sub_zero]
  exact fun h => hX (dvd_iff_isRoot.2 (h ▸ hx))

theorem constantCoeff_eq_zero_iff (x : W) : constantCoeff x = 0 ↔ (p : W) ∣ x := by
  rw [← Ideal.mem_span_singleton, mem_span_p_iff_coeff_zero_eq_zero, constantCoeff_apply]

theorem constantCoeff_frobenius_pow (m : ℕ) (x : W) :
    constantCoeff ((WittVector.frobenius ^ m : W →+* W) x) = constantCoeff x ^ p ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', RingHom.mul_def, RingHom.comp_apply, pow_succ, pow_mul, ← ih]
    simp

theorem exists_recurrence {τ : W →+* W} {q : ℕ} (hq : 1 < q)
    (hτ : ∀ x, constantCoeff (τ x) = constantCoeff x ^ q) {n : ℕ} (c : ℕ → W)
    (hc : ∃ i < n, c i ≠ 0) : ∃ (h a : ℕ) (t : ℕ → W), 0 < h ∧ t 0 ≠ 0 ∧
      (∀ r, t (n + r) = ∑ i ∈ range n, (τ ^ r) (c i) * t (i + r)) ∧
      ∀ i, t (i + h) = p ^ a * (τ ^ h) (t i) := by
  classical
  choose! v u hu using fun i => exists_eq_pow_p_mul' (c i)
  obtain ⟨i, hi, hmin⟩ := exists_min_image {i ∈ range n | c i ≠ 0}
    (fun i => (v i : ℚ) / (n - i : ℕ)) (by simpa [Finset.Nonempty] using hc)
  simp only [mem_filter, mem_range, and_imp] at hi hmin
  obtain ⟨h, hh⟩ : ∃ h, h = n - i := ⟨_, rfl⟩
  have h0 : 0 < h := by omega
  have hle : ∀ j < n, c j ≠ 0 → v i * (n - j) ≤ h * v j := fun j hj hcj => by
    have := hmin j hj hcj
    rw [div_le_div_iff₀ (by norm_cast; omega) (by norm_cast; omega), ← hh, mul_comm _ (h : ℚ)] at this
    exact_mod_cast this
  let g : W[X] := X ^ h - C (p : W)
  have hg : g.Monic := monic_X_pow_sub_C _ h0.ne'
  let b := (AdjoinRoot.powerBasis' hg).basis
  have := Module.Free.of_basis b
  have := Module.Finite.of_basis b
  let π := AdjoinRoot.root g
  have he : π ^ h = p := by simpa [g, sub_eq_zero] using AdjoinRoot.eval₂_root g
  let σ : AdjoinRoot g →+* AdjoinRoot g :=
    AdjoinRoot.lift ((AdjoinRoot.of g).comp τ) π (by simp [g, he])
  let ρ : AdjoinRoot g →+* k := AdjoinRoot.lift constantCoeff 0 (by simp [g, h0.ne'])
  have hπ : σ π = π := AdjoinRoot.lift_root _
  have hρπ : ρ π = 0 := AdjoinRoot.lift_root _
  have hσ : ∀ x, σ (AdjoinRoot.of g x) = AdjoinRoot.of g (τ x) := fun x => AdjoinRoot.lift_of _
  have hρ : ∀ x, ρ (AdjoinRoot.of g x) = constantCoeff x := fun x => AdjoinRoot.lift_of _
  have hdec : ∀ x : AdjoinRoot g, ∃ a w, x = AdjoinRoot.of g a + π * w := fun x => by
    obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective x
    refine ⟨f.coeff 0, AdjoinRoot.mk g f.divX, ?_⟩
    rw [← AdjoinRoot.mk_C, show π = AdjoinRoot.mk g X from rfl, ← map_mul, ← map_add, add_comm, X_mul_divX_add]
  obtain ⟨y, hy0, hy⟩ := (exists_additive (p := p) he hπ (ρ := ρ)
    (fun x => (constantCoeff_surjective p x).elim fun a ha => ⟨_, (hρ a).trans ha⟩)
    (fun x => ⟨fun hx => by
      obtain ⟨a, w, rfl⟩ := hdec x
      obtain ⟨a, rfl⟩ := (constantCoeff_eq_zero_iff a).1 (by simpa only [map_add, map_mul, hρπ, hρ, zero_mul, add_zero] using hx)
      rw [map_mul, map_natCast, ← he]
      exact ((dvd_pow_self π h0.ne').mul_right _).add (dvd_mul_right _ _),
      by rintro ⟨w, rfl⟩; rw [map_mul, hρπ, zero_mul]⟩) hq
    (fun x => by
      obtain ⟨a, w, rfl⟩ := hdec x
      simp only [map_add, map_mul, hπ, hρπ, hσ, hρ, hτ, zero_mul, add_zero])
    (fun j => if j = n then -1 else if c j = 0 then 0 else
      π ^ (h * v j - v i * (n - j)) * AdjoinRoot.of g (u j)) n.lt_succ_self (by simp)).2 i
    (by omega) hi.1.ne (by
      simp only [hi.1.ne, hi.2, if_false, ← hh, mul_comm h, Nat.sub_self, pow_zero, one_mul, hρ]
      exact ((u i).isUnit.map _).ne_zero)
  have hπr : ∀ r, (σ ^ r) π = π := fun r => Function.iterate_fixed hπ r
  have hσr : ∀ r x, (σ ^ r) (AdjoinRoot.of g x) = AdjoinRoot.of g ((τ ^ r) x) := fun r x => by
    induction r with
    | zero => rfl
    | succ r ih => simp only [pow_succ', RingHom.mul_def, RingHom.comp_apply, ih, hσ]
  let s : ℕ → AdjoinRoot g := fun j => π ^ (v i * j) * (σ ^ j) y
  have hs : ∀ j r, s (j + r) = π ^ (v i * r) * (σ ^ r) (s j) := fun j r => by
    simp only [s, map_mul, map_pow, hπr, add_comm j, pow_add, RingHom.mul_def, RingHom.comp_apply,
      mul_add, mul_assoc]
  have hn : s n = ∑ j ∈ range n, AdjoinRoot.of g (c j) * s j := by
    rw [sum_range_succ, if_pos rfl, neg_one_mul, add_neg_eq_zero] at hy
    simp only [s, ← hy, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [if_neg hj.ne]
    split_ifs with hcj
    · simp [hcj]
    · have : v i * n + (h * v j - v i * (n - j)) = h * v j + v i * j := by
        have h1 := hle j hj hcj
        have h2 : v i * n = v i * (n - j) + v i * j := by rw [← mul_add, Nat.sub_add_cancel hj.le]
        omega
      rw [hu j hcj, map_mul, map_pow, map_natCast, ← he, ← pow_mul, ← mul_assoc, ← mul_assoc,
        ← pow_add, this]
      ring
  obtain ⟨l, hl⟩ : ∃ l, b.repr y l ≠ 0 := by
    by_contra! h'
    exact hy0 (by rw [show y = 0 from b.ext_elem (by simpa using h'), map_zero])
  have hsm : ∀ a x, AdjoinRoot.of g a * x = a • x := fun a x => (Algebra.smul_def a x).symm
  refine ⟨h, v i, fun j => b.repr (s j) l, h0, by simpa [s] using hl, fun r => ?_, fun j => ?_⟩
  · have : s (n + r) = ∑ j ∈ range n, (τ ^ r) (c j) • s (j + r) := by
      rw [hs, hn, map_sum, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [map_mul, hσr, hs, ← hsm, mul_left_comm]
    simp [this]
  · have hb : ∀ l, (σ ^ h) (b l) = b l := fun l => by
      simp only [b, PowerBasis.coe_basis, map_pow]
      exact congrArg (· ^ _) (hπr h)
    have : s (j + h) = ∑ l, ((p : W) ^ v i * (τ ^ h) (b.repr (s j) l)) • b l := by
      rw [hs, mul_comm (v i), pow_mul, he]
      conv_lhs => rw [← b.sum_repr (s j)]
      simp only [← hsm, map_sum, map_mul, hσr, hb, mul_sum, map_pow, map_natCast, mul_assoc]
    simp only [this, b.repr_sum_self]

local notation "φ" => (FractionRing.frobenius p k : K →+* K)

theorem frobenius_pow_algebraMap_witt (m : ℕ) (x : W) :
    (φ ^ m) (algebraMap W K x) = algebraMap W K ((WittVector.frobenius ^ m : W →+* W) x) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [pow_succ', RingHom.mul_def, RingHom.comp_apply, ih]
    exact IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _

theorem p_ne_zero_K : (p : K) ≠ 0 := by
  simpa using (map_ne_zero_iff _ (IsFractionRing.injective W K)).2 (p_nonzero p k)

theorem exists_pow_mul_integral {ι : Type} [Finite ι] (c : ι → K) :
    ∃ (N : ℕ) (x : ι → W), ∀ i, (p : K) ^ N * c i = algebraMap W K (x i) := by
  obtain ⟨⟨s, hs⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors W) c
  obtain ⟨N, u, rfl⟩ := exists_eq_pow_p_mul' s (nonZeroDivisors.ne_zero hs)
  choose x hx using h
  refine ⟨N, fun i => ↑u⁻¹ * x i, fun i => ?_⟩
  rw [map_mul, hx, Algebra.smul_def, ← mul_assoc, ← map_mul, mul_left_comm, u.inv_mul]
  simp

theorem one_lt_p_pow {m : ℕ} (hm : 0 < m) : 1 < p ^ m :=
  Nat.one_lt_pow hm.ne' (Fact.out : p.Prime).one_lt

theorem exists_recurrence_K {m : ℕ} (hm : 0 < m) {n : ℕ} (c : ℕ → K) (hc : ∃ i < n, c i ≠ 0) :
    ∃ (h : ℕ) (a : ℤ) (t : ℕ → K), 0 < h ∧ t 0 ≠ 0 ∧
      (∀ r, t (n + r) = ∑ i ∈ range n, (φ ^ (m * r)) (c i) * t (i + r)) ∧
      ∀ i, t (i + h) = (p : K) ^ a * (φ ^ (m * h)) (t i) := by
  have hp := p_ne_zero_K (p := p) (k := k)
  obtain ⟨N, x, hx⟩ := exists_pow_mul_integral fun i : Fin n => c i
  let c' : ℕ → W := fun i => if h : i < n then p ^ (N * (n - 1 - i)) * x ⟨i, h⟩ else 0
  have hc' : ∀ i < n, algebraMap W K (c' i) * p ^ (N * i) = p ^ (N * n) * c i := fun i hi => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hi
    simp only [c', dif_pos hi, map_mul, map_pow, map_natCast, ← hx,
      show i + j + 1 - 1 - i = j by omega]
    ring
  obtain ⟨h, a, t, h0, ht0, h1, h2⟩ := exists_recurrence (one_lt_p_pow hm)
    (constantCoeff_frobenius_pow m) c' (hc.imp fun i hi => ⟨hi.1, fun h => hi.2 (by
      simpa [h, hp] using hc' i hi.1)⟩)
  refine ⟨h, a - N * h, fun i => algebraMap W K (t i) / p ^ (N * i), h0, by simpa using ht0,
    fun r => ?_, fun i => ?_⟩
  · simp only [h1, map_sum, map_mul, sum_div, ← pow_mul, ← frobenius_pow_algebraMap_witt]
    refine sum_congr rfl fun i hi => ?_
    have := congrArg (φ ^ (m * r)) (hc' i (mem_range.1 hi))
    simp only [map_mul, map_pow, map_natCast] at this
    rw [eq_div_of_mul_eq (pow_ne_zero _ hp) this]
    field_simp
    ring
  · simp only [h2, map_mul, map_div₀, map_pow, map_natCast, ← pow_mul, ← frobenius_pow_algebraMap_witt]
    rw [zpow_sub₀ hp, ← Nat.cast_mul, zpow_natCast, zpow_natCast]
    field_simp
    ring

theorem exists_solve_K {m : ℕ} (hm : 0 < m) (a b : ℤ) (c : K) :
    ∃ s : K, (p : K) ^ a * (φ ^ m) s - (p : K) ^ b * s = c := by
  have hp := p_ne_zero_K (p := p) (k := k)
  obtain ⟨μ, α, β, rfl, rfl, h⟩ : ∃ (μ : ℤ) (α β : ℕ), a = μ + α ∧ b = μ + β ∧ (β = 0 ∨ α = 0) :=
    ⟨min a b, (a - min a b).toNat, (b - min a b).toNat, by omega, by omega, by omega⟩
  obtain ⟨N, x, hx⟩ := exists_pow_mul_integral fun _ : Unit => c / (p : K) ^ μ
  obtain ⟨i, hi, hd⟩ : ∃ i < 2, constantCoeff (if i = 0 then -(p : W) ^ β else p ^ α) ≠ 0 := by
    rcases h with rfl | rfl
    · exact ⟨0, by simp [-constantCoeff_apply]⟩
    · exact ⟨1, by simp⟩
  obtain ⟨y, hy⟩ := (exists_additive (p := p) (pow_one (p : W)) (map_natCast _ p)
    (constantCoeff_surjective p) constantCoeff_eq_zero_iff (one_lt_p_pow hm)
    (constantCoeff_frobenius_pow m) (fun i => if i = 0 then -(p : W) ^ β else p ^ α) hi hd).1 (x ())
  have := congrArg (algebraMap W K) hy
  rw [← hx] at this
  simp only [sum_range_succ, sum_range_zero, if_true, one_ne_zero, if_false, pow_zero, pow_one,
    RingHom.one_def, RingHom.id_apply, map_add, map_mul, map_neg, map_pow, map_natCast, zero_add,
    ← frobenius_pow_algebraMap_witt] at this
  refine ⟨algebraMap W K y / p ^ N, ?_⟩
  simp only [map_div₀, map_pow, map_natCast, zpow_add₀ hp, zpow_natCast]
  have := zpow_ne_zero μ hp
  field_simp at *
  linear_combination this

variable {V : Type} [AddCommGroup V] [Module (FractionRing (WittVector p k)) V]
  {f : AddMonoid.End V}

theorem end_mul_apply {V : Type} [AddCommGroup V] (f g : AddMonoid.End V) (v : V) :
    (f * g) v = f (g v) := rfl

theorem pow_semilinear (hf : ∀ (c : K) v, f (c • v) = φ c • f v) (j : ℕ) (c : K) (v : V) :
    (f ^ j) (c • v) = (φ ^ j) c • (f ^ j) v := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [pow_succ', end_mul_apply, ih, hf, RingHom.mul_def,
      RingHom.comp_apply]

theorem exists_eigenvector [FiniteDimensional K V] (hf : ∀ (c : K) v, f (c • v) = φ c • f v)
    (inj : Function.Injective f) (N : Submodule K V) (hN : N ≠ ⊥) {m : ℕ} (hm : 0 < m)
    (hfN : ∀ x ∈ N, (f ^ m) x ∈ N) :
    ∃ (h : ℕ) (a : ℤ) (v : V), 0 < h ∧ v ≠ 0 ∧ (f ^ h) v = (p : K) ^ a • v := by
  classical
  induction N using WellFoundedLT.induction generalizing m with
  | _ N ih =>
  obtain ⟨v, hv, hv0⟩ := N.ne_bot_iff.1 hN
  let e : ℕ → V := fun i => (f ^ (m * i)) v
  have he : ∀ i r, (f ^ (m * r)) (e i) = e (i + r) := fun i r => by
    simp only [e, mul_add, add_comm i, pow_add, end_mul_apply]
  have li : ∀ n, (∀ j < n, e j ∉ Submodule.span K (Set.range fun i : Fin j => e i)) →
      LinearIndependent K fun i : Fin n => e i := fun n h => by
    induction n with
    | zero => exact linearIndependent_empty_type
    | succ n ih => exact linearIndependent_finSucc'.2 ⟨ih fun j hj => h j (by omega), h n (by omega)⟩
  have hex : ∃ n, e n ∈ Submodule.span K (Set.range fun i : Fin n => e i) := by
    by_contra! h
    simpa using (li (finrank K V + 1) fun j _ => h j).fintype_card_le_finrank
  obtain ⟨n, hn, hli⟩ : ∃ n, e n ∈ Submodule.span K (Set.range fun i : Fin n => e i) ∧
      LinearIndependent K fun i : Fin n => e i :=
    ⟨_, Nat.find_spec hex, li _ fun j => Nat.find_min hex⟩
  obtain ⟨c₀, hc₀⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hn
  let c : ℕ → K := fun i => if h : i < n then c₀ ⟨i, h⟩ else 0
  have hc : e n = ∑ i ∈ range n, c i • e i := by simp [← hc₀, sum_range, c]
  obtain ⟨h, a, t, h0, ht0, h1, h2⟩ := exists_recurrence_K hm (n := n) c (by
    by_contra! h
    rw [sum_eq_zero fun i hi => by rw [h i (mem_range.1 hi), zero_smul]] at hc
    exact hv0 ((map_eq_zero_iff _ (by simpa using inj.iterate (m * n))).1 hc))
  obtain ⟨l, hl⟩ := ((Basis.span hli).constr K fun i => t i).exists_extend
  have hle : ∀ j, l (e j) = t j := fun j => by
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    rcases lt_or_ge j n with hj | hj
    · simpa only [LinearMap.comp_apply, Basis.constr_basis, Submodule.subtype_apply,
        Basis.coe_span_apply] using congr($hl (Basis.span hli ⟨j, hj⟩))
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hj
      rw [← he, hc, h1, map_sum, map_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [pow_semilinear hf, he, map_smul, ih _ (by simpa using hi), smul_eq_mul]
  let N' := Submodule.span K (Set.range e)
  have hN' : ∀ x ∈ N', (f ^ (m * h)) x ∈ N' ∧
      l ((f ^ (m * h)) x) = (p : K) ^ a * (φ ^ (m * h)) (l x) := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      rw [he, hle, hle]
      exact ⟨Submodule.subset_span ⟨_, rfl⟩, h2 j⟩
    | zero => simp
    | add x y _ _ hx hy => simp only [map_add, hx.2, hy.2, mul_add, add_mem hx.1 hy.1, and_self]
    | smul c x _ hx =>
      simp only [pow_semilinear hf, map_smul, hx.2, smul_eq_mul, map_mul, N'.smul_mem _ hx.1]
      exact ⟨trivial, mul_left_comm _ _ _⟩
  have hvN' : v ∈ N' := Submodule.subset_span ⟨0, rfl⟩
  have hlv : l v = t 0 := hle 0
  by_cases hk : N' ⊓ LinearMap.ker l = ⊥
  · refine ⟨m * h, a, (t 0)⁻¹ • v, by positivity, by simp [ht0, hv0], sub_eq_zero.1 ?_⟩
    have hw := hN' _ (N'.smul_mem (t 0)⁻¹ hvN')
    refine (Submodule.eq_bot_iff _).1 hk _ ⟨sub_mem hw.1 (N'.smul_mem _ (N'.smul_mem _ hvN')), ?_⟩
    simp [hw.2, hlv, ht0, -AddMonoid.End.coe_pow]
  · have hle : N' ≤ N := Submodule.span_le.2 (Set.range_subset_iff.2 fun j => by
      induction j with
      | zero => exact hv
      | succ j ih => simpa only [mul_one, ← he j 1, SetLike.mem_coe] using hfN _ ih)
    refine ih _ (lt_of_le_of_ne (inf_le_left.trans hle) fun h => ht0 ?_) hk (Nat.mul_pos hm h0)
      fun x hx => ⟨(hN' x hx.1).1, ?_⟩
    · exact hlv.symm.trans (h.ge hv).2
    · simp [(hN' x hx.1).2, LinearMap.mem_ker.1 hx.2, -AddMonoid.End.coe_pow]

variable (f) in
def eigSpan (h : ℕ) : Submodule K V :=
  Submodule.span K {v | ∃ a : ℤ, (f ^ h) v = (p : K) ^ a • v}

theorem pow_mul_eigen (hf : ∀ (c : K) v, f (c • v) = φ c • f v) {h : ℕ} {a : ℤ} {v : V}
    (hv : (f ^ h) v = (p : K) ^ a • v) (j : ℕ) : (f ^ (h * j)) v = (p : K) ^ (a * j) • v := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [mul_add, mul_one, pow_add, end_mul_apply, hv, pow_semilinear hf, ih, smul_smul]
    simp [mul_add, zpow_add₀ (p_ne_zero_K (p := p) (k := k)), mul_comm]

theorem exists_eigSpan_sub (hf : ∀ (c : K) v, f (c • v) = φ c • f v) {h : ℕ} (u : K)
    (hu : ∀ (a : ℤ) c, ∃ s : K, (p : K) ^ a * (φ ^ h) s - u * s = c) {x : V}
    (hx : x ∈ eigSpan (p := p) (k := k) f h) (c : K) :
    ∃ y ∈ eigSpan (p := p) (k := k) f h, (f ^ h) y - u • y = c • x := by
  induction hx using Submodule.span_induction generalizing c with
  | mem v hv =>
    obtain ⟨a, ha⟩ := hv
    obtain ⟨s, rfl⟩ := hu a c
    refine ⟨s • v, Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ha⟩), ?_⟩
    rw [pow_semilinear hf, ha, smul_smul, smul_smul, ← sub_smul, mul_comm]
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨x', h1, h2⟩ := hx c
    obtain ⟨y', h3, h4⟩ := hy c
    exact ⟨x' + y', add_mem h1 h3, by rw [smul_add c, ← h2, ← h4, map_add, smul_add]; abel⟩
  | smul c' x _ hx => simpa only [smul_smul] using hx (c * c')

theorem exists_eigSpan_eq_top [FiniteDimensional K V] (hf : ∀ (c : K) v, f (c • v) = φ c • f v)
    (inj : Function.Injective f) : ∃ h, 0 < h ∧ eigSpan (p := p) (k := k) f h = ⊤ := by
  obtain ⟨_, ⟨h, h0, rfl⟩, hmax⟩ := wellFounded_gt.has_min
    (eigSpan (p := p) (k := k) f '' Set.Ioi 0) ⟨_, 1, Nat.one_pos, rfl⟩
  refine ⟨h, h0, by_contra fun hne => ?_⟩
  set E := eigSpan (p := p) (k := k) f h with hE
  have heq : ∀ j, 0 < j → E = eigSpan f (h * j) := fun j hj =>
    eq_of_le_of_not_lt (Submodule.span_mono fun v ⟨a, ha⟩ => ⟨_, pow_mul_eigen hf ha j⟩)
      (hmax _ ⟨_, Nat.mul_pos h0 hj, rfl⟩)
  let F : V →ₛₗ[φ] V := { f with map_smul' := hf }
  have hF : E ≤ E.comap F := Submodule.span_le.2 fun v ⟨a, ha⟩ => Submodule.subset_span ⟨a, by
    change (f ^ h * f) v = _ • f v
    rw [← pow_succ, pow_succ', end_mul_apply, ha, hf]
    simp⟩
  let g : AddMonoid.End (V ⧸ E) := (E.mapQ E F hF).toAddMonoidHom
  have hg : ∀ j x, (g ^ j) (E.mkQ x) = E.mkQ ((f ^ j) x) := fun j x => by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ', pow_succ', end_mul_apply, ih]
      rfl
  have ginj : Function.Injective g := (injective_iff_map_eq_zero g).2 fun x hx => by
    obtain ⟨x, rfl⟩ := E.mkQ_surjective x
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt h0
    have h1 : E.mkQ ((f ^ (0 + j + 1)) x) = 0 := by
      rw [← hg, pow_succ, end_mul_apply, hx, map_zero]
    obtain ⟨y, hy, e⟩ := exists_eigSpan_sub hf 0 (fun a c => by
      obtain ⟨s, hs⟩ := (FractionRing.frobenius p k).surjective.iterate (0 + j + 1)
        (c / (p : K) ^ a)
      rw [zero_add] at hs
      exact ⟨s, by simp [hs, mul_div_cancel₀ _ (zpow_ne_zero a (p_ne_zero_K (p := p) (k := k))),
        -Function.iterate_succ]⟩)
      ((Submodule.Quotient.mk_eq_zero _).1 h1) 1
    rw [zero_smul, sub_zero, one_smul] at e
    rw [← (by simpa using inj.iterate (0 + j + 1) : Function.Injective (f ^ (0 + j + 1))) e]
    exact (Submodule.Quotient.mk_eq_zero _).2 hy
  have : Nontrivial (V ⧸ E) := Submodule.Quotient.nontrivial_iff.2 hne
  obtain ⟨j, b, w, hj, hw0, hw⟩ := exists_eigenvector (f := g) (E.mapQ E F hF).map_smulₛₗ ginj ⊤
    top_ne_bot one_pos fun _ _ => trivial
  obtain ⟨w, rfl⟩ := E.mkQ_surjective w
  have h1 := pow_mul_eigen (f := g) (E.mapQ E F hF).map_smulₛₗ hw h
  rw [mul_comm j, hg, ← map_smul, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero, heq j hj] at h1
  obtain ⟨y, hy, e⟩ := exists_eigSpan_sub hf _
    (fun a => exists_solve_K (Nat.mul_pos h0 hj) a (b * h)) h1 1
  have h2 : w - y ∈ eigSpan (p := p) (k := k) f (h * j) := Submodule.subset_span ⟨b * h, by
    rw [map_sub, smul_sub, sub_eq_sub_iff_sub_eq_sub, e, one_smul]⟩
  rw [← heq j hj] at h2 hy
  exact hw0 ((Submodule.Quotient.mk_eq_zero _).2 (by simpa using add_mem h2 hy))

open Matrix in
theorem dieudonne_manin (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [IsAlgClosed k] [CharP k p]
    {d : ℕ} (Φ : Matrix (Fin d) (Fin d) (WittVector p k)) (hΦ : Φ.det ≠ 0) :
    ∃ (h : ℕ) (a : Fin d → ℕ) (P : Matrix (Fin d) (Fin d) (WittVector p k)), 0 < h ∧ P.det ≠ 0 ∧
      frPow frobenius Φ h * P.map frobenius^[h] =
        P * Matrix.diagonal fun j => (p : WittVector p k) ^ a j := by
  let K' := FractionRing (WittVector p k)
  let ι := algebraMap (WittVector p k) K'
  have hι : Function.Injective ι := IsFractionRing.injective _ _
  have hp : (p : K') ≠ 0 := p_ne_zero_K
  let σ : K' →+* K' := FractionRing.frobenius p k
  let f : AddMonoid.End (Fin d → K') :=
    (Φ.map ι).mulVecLin.toAddMonoidHom.comp (σ.toAddMonoidHom.compLeft _)
  have hf : ∀ x, f x = Φ.map ι *ᵥ (σ ∘ x) := fun _ => rfl
  have hs : ∀ (c : K') v, f (c • v) = σ c • f v := fun c v => by
    rw [hf, hf, ← mulVec_smul]
    congr 1
    ext i
    exact map_mul σ _ _
  obtain ⟨h, h0, hE⟩ := exists_eigSpan_eq_top (p := p) (k := k) hs
    ((mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact ((map_ne_zero_iff _ hι).2 hΦ).isUnit))).comp σ.injective.comp_left)
  have hpow : ∀ n (x : Fin d → WittVector p k), (f ^ n) (ι ∘ x) =
      ι ∘ (frPow WittVector.frobenius Φ n *ᵥ (WittVector.frobenius^[n] ∘ x)) := fun n x => by
    induction n with
    | zero => simp [frPow]
    | succ n ih =>
      rw [pow_succ', end_mul_apply, ih, hf, frPow]
      have hσ : ∀ y, σ (ι y) = ι (WittVector.frobenius y) := frobenius_pow_algebraMap_witt 1
      ext i
      simp [mulVec, dotProduct, hσ, -Function.iterate_succ, Function.iterate_succ', mul_apply,
        mul_sum, sum_mul, mul_assoc]
      exact sum_comm
  obtain ⟨v, hv, hli⟩ : ∃ v : Fin d → Fin d → K', (∀ j, ∃ a : ℤ, (f ^ h) (v j) = (p : K') ^ a • v j) ∧
      LinearIndependent K' v := by
    obtain ⟨v, hv, -, hli⟩ :=
      Submodule.exists_fun_fin_finrank_span_eq K' {v | ∃ a : ℤ, (f ^ h) v = (p : K') ^ a • v}
    have hd : d = finrank K' (eigSpan (p := p) (k := k) f h) := by
      rw [hE, finrank_top, finrank_fin_fun]
    exact ⟨v ∘ Fin.cast hd, fun j => hv _, hli.comp _ (Fin.cast_injective hd)⟩
  choose a ha using hv
  obtain ⟨N, x, hx⟩ := exists_pow_mul_integral fun ij : Fin d × Fin d => v ij.1 ij.2
  have hxv : ∀ j, ι ∘ (fun i => x (j, i)) = (p : K') ^ N • v j := fun j =>
    funext fun i => (hx (j, i)).symm
  have eig : ∀ j, ι ∘ (frPow WittVector.frobenius Φ h *ᵥ
      (WittVector.frobenius^[h] ∘ fun i => x (j, i))) =
        (p : K') ^ a j • (ι ∘ fun i => x (j, i)) := fun j => by
    rw [← hpow, hxv, pow_semilinear hs, ha, smul_comm, map_pow, map_natCast]
  have ha0 : ∀ j, 0 ≤ a j := fun j => by
    by_contra! hneg
    obtain ⟨β, hβ⟩ : ∃ β : ℕ, a j = -(β + 1 : ℕ) := ⟨(-a j - 1).toNat, by omega⟩
    have hd : ∀ n i, (p : WittVector p k) ^ n ∣ x (j, i) := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        intro i
        have h1 := congrFun (eig j) i
        rw [hβ, _root_.zpow_neg, _root_.zpow_natCast, Pi.smul_apply, smul_eq_mul,
          eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ hp), ← map_natCast ι, ← map_pow] at h1
        rw [← show _ = x (j, i) from hι ((map_mul ι _ _).trans h1), pow_succ', pow_succ', mul_assoc]
        refine mul_dvd_mul_left _ (Dvd.dvd.mul_left ?_ _)
        rw [mulVec, dotProduct]
        refine dvd_sum fun l _ => Dvd.dvd.mul_left ?_ _
        have := map_dvd (WittVector.frobenius ^ h : _ →+* _) (ih l)
        rwa [map_pow, map_natCast, RingHom.coe_pow] at this
    refine hli.ne_zero j ((smul_eq_zero.1 ?_).resolve_left (pow_ne_zero N hp))
    rw [← hxv]
    ext i
    have : x (j, i) = 0 := WittVector.ext fun n => by
      simpa using (mem_span_p_pow_iff_le_coeff_eq_zero _ (n + 1)).1
        (Ideal.mem_span_singleton.2 (hd _ i)) n n.lt_succ_self
    simp [this]
  refine ⟨h, fun j => (a j).toNat, of fun i j => x (j, i), h0, fun hdet => ?_, ?_⟩
  · have : (of fun i j => x (j, i)).map ι = (p : K') ^ N • (of v)ᵀ := by
      ext i j
      exact (hx (j, i)).symm
    have h1 := congrArg ι hdet
    rw [RingHom.map_det, RingHom.mapMatrix_apply, this, det_smul, det_transpose, map_zero] at h1
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hp))
      ((isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1 hli)).ne_zero h1
  · ext1 i j
    refine hι ((congrFun (eig j) i).trans ?_)
    rw [mul_diagonal, map_mul, map_pow, map_natCast, ← _root_.zpow_natCast, Int.toNat_of_nonneg (ha0 j)]
    exact mul_comm _ _

end PeriodRingTheory
