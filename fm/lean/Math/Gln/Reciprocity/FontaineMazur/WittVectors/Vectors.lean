import Mathlib

noncomputable section

open WittVector

namespace FontaineMazurTheory.Witt

variable {p : ℕ} [Fact p.Prime] {O O' : Type*} [CommRing O] [CommRing O'] {k : ℕ} {J J' : Ideal O} {x y : WittVector p O}

def entries (k : ℕ) : WittVector p O →+* (Fin k → O) := RingHom.pi fun j => ghostComponent (k - 1 - j)

theorem entries_apply (x : WittVector p O) (j : Fin k) : entries k x j = ghostComponent (k - 1 - j) x := rfl

theorem entries_map (σ : O →+* O') (x : WittVector p O) : entries k (WittVector.map σ x) = σ ∘ entries k x := by
  funext j
  simp [entries_apply, ghostComponent_apply, aeval_wittPolynomial]

theorem entries_congr (h : ∀ i < k, x.coeff i = y.coeff i) : entries k x = entries k y := by
  funext j
  simp only [entries_apply, ghostComponent_apply, aeval_wittPolynomial]
  exact Finset.sum_congr rfl fun i hi => by rw [h i (by grind)]

theorem entries_succ (x : WittVector p O) (j : Fin k) : entries (k + 1) x j.succ = entries k x j := by
  rw [entries_apply, entries_apply]
  congr 2
  simp; omega

theorem entries_castSucc (x : WittVector p O) (j : Fin k) : entries (k + 1) x j.castSucc = entries k x.frobenius j := by
  rw [entries_apply, entries_apply, ghostComponent_frobenius]
  congr 2
  simp; omega

theorem entries_teichmuller (s : O) (j : Fin k) : entries k (WittVector.teichmuller p s) j = s ^ p ^ (k - 1 - j) :=
  ghostComponent_teichmuller ..

def Vanishes (k : ℕ) (J : Ideal O) (x : WittVector p O) : Prop := ∀ i < k, x.coeff i ^ p ^ (k - 1 - i) ∈ J

variable (p) in
def inside (k : ℕ) (J : Ideal O) : Ideal (WittVector p O) :=
  (RingHom.ker (WittVector.truncate k)).comap (WittVector.map (Ideal.Quotient.mk J))

theorem mem_inside : x ∈ inside p k J ↔ ∀ i < k, x.coeff i ∈ J := by
  rw [inside, Ideal.mem_comap, mem_ker_truncate]
  simp [Ideal.Quotient.eq_zero_iff_mem]

theorem sub_mem_inside : x - y ∈ inside p k J ↔ ∀ i < k, x.coeff i - y.coeff i ∈ J := by
  simp [inside, sub_eq_zero, TruncatedWittVector.ext_iff, Ideal.Quotient.eq, Fin.forall_iff]

theorem inside_mono (le : J ≤ J') : inside p k J ≤ inside p k J' := fun _ h =>
  mem_inside.2 fun i hi => le (mem_inside.1 h i hi)

theorem vanishes_of_mem (h : x ∈ inside p k J) : Vanishes k J x := fun i hi =>
  J.pow_mem_of_mem (mem_inside.1 h i hi) _ (NeZero.pos _)

omit [Fact p.Prime] in
theorem Vanishes.mono (h : Vanishes k J x) (le : J ≤ J') : Vanishes k J' x := fun i hi => le (h i hi)

theorem Vanishes.mem [hJ : J.IsPrime] (h : Vanishes k J x) : x ∈ inside p k J :=
  mem_inside.2 fun i hi => hJ.mem_of_pow_mem _ (h i hi)

omit [Fact p.Prime] in
theorem Vanishes.congr (h : Vanishes k J x) (same : ∀ i < k, y.coeff i - x.coeff i ∈ J) : Vanishes k J y := fun i hi =>
  (J.sub_mem_iff_left (h i hi)).1 (J.mem_of_dvd (sub_dvd_pow_sub_pow ..) (same i hi))

theorem pow_mem_inside (hp : (p : O) ∈ J) : (p ^ k : WittVector p O) ∈ inside p k J := by
  rw [inside, Ideal.mem_comap, mem_ker_truncate, map_pow, map_natCast]
  intro i hi
  nontriviality O ⧸ J
  have : CharP (O ⧸ J) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (Ideal.Quotient.eq_zero_iff_mem.2 hp)
  exact coeff_p_pow_eq_zero _ _ hi.ne

theorem coeff_frobenius_sub_mem (hp : (p : O) ∈ J) (x : WittVector p O) (i : ℕ) :
    x.frobenius.coeff i - x.coeff i ^ p ∈ J := by
  simpa [coeff_frobenius, frobeniusPoly] using J.mul_mem_right _ hp

theorem frobenius_mem_inside (hp : (p : O) ∈ J) (h : x ∈ inside p k J) : x.frobenius ∈ inside p k J :=
  mem_inside.2 fun i hi => (J.sub_mem_iff_left (J.pow_mem_of_mem (mem_inside.1 h i hi) p (NeZero.pos _))).1
    (coeff_frobenius_sub_mem hp x i)

variable (p) in
def admissible (k : ℕ) (J : Ideal O) : Subring (WittVector p O) := (⊥ : Subring _).comap (Ideal.Quotient.mk (inside p k J))

theorem mem_admissible : x ∈ admissible p k J ↔ ∃ c : ℤ, x - c ∈ inside p k J := by
  simp only [admissible, Subring.mem_comap, Subring.mem_bot, ← Ideal.Quotient.eq, map_intCast, eq_comm]

theorem admissible_of_mem (h : x ∈ inside p k J) : x ∈ admissible p k J := mem_admissible.2 ⟨0, by simpa using h⟩

theorem frobenius_mem_admissible (hp : (p : O) ∈ J) (h : x ∈ admissible p k J) : x.frobenius ∈ admissible p k J :=
  mem_admissible.2 <| (mem_admissible.1 h).imp fun c h => by simpa using frobenius_mem_inside hp h

variable (p) in
structure HasRoots (k : ℕ) (σ : O →+* O') : Prop where
  unity : ∃ ζ : O', IsPrimitiveRoot ζ (p ^ k)
  mem : ∀ x : WittVector p O, entries k x ∈ Submodule.span ℤ (entries k ''
    {y : WittVector p O | ∀ i < k, (p : O) ∣ y.coeff i - x.coeff i ∧ ∃ s, s ^ p ^ i = σ (y.coeff i)})

variable (p O k) in
theorem exists_finite_hasRoots [Module.Finite ℤ O] [Finite (O ⧸ Ideal.span {(p : O)})] : ∃ S : Set O, S.Finite ∧
    ∀ (O' : Type) [CommRing O'] (σ : O →+* O'), (∃ ζ : O', IsPrimitiveRoot ζ (p ^ k)) →
      (∀ a ∈ S, ∃ s, s ^ p ^ k = σ a) → HasRoots p k σ := by
  let r (x : WittVector p O) (i : Fin k) := Ideal.Quotient.mk (.span {(p : O)}) (x.coeff i)
  have gen (c) : ∃ T ⊆ r ⁻¹' {c}, T.Finite ∧ Submodule.span ℤ (entries k '' (r ⁻¹' {c})) = Submodule.span ℤ (entries k '' T) := by
    obtain ⟨s, sub, eq⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := ℤ) (entries k '' (r ⁻¹' {c}))).1
      (IsNoetherian.noetherian _)
    exact Set.exists_subset_image_finite_and (p := fun s => _ = Submodule.span ℤ s) |>.1 ⟨s, sub, s.finite_toSet, eq⟩
  choose T sub finite eq using gen
  refine ⟨⋃ (c) (i : Fin k), (·.coeff i) '' T c, Set.finite_iUnion fun c => Set.finite_iUnion fun _ => (finite c).image _,
    fun O' _ σ unity roots => ⟨unity, fun x => ?_⟩⟩
  refine Submodule.span_mono (Set.image_mono fun y hy i hi => ?_) ((eq (r x)).le (Submodule.subset_span ⟨x, rfl, rfl⟩))
  obtain ⟨s, hs⟩ := roots _ (Set.mem_iUnion₂.2 ⟨_, ⟨i, hi⟩, y, hy, rfl⟩)
  exact ⟨Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (congrFun (sub _ hy) ⟨i, hi⟩)),
    s ^ p ^ (k - i), by rw [← pow_mul, pow_sub_mul_pow _ hi.le, hs]⟩

end FontaineMazurTheory.Witt
