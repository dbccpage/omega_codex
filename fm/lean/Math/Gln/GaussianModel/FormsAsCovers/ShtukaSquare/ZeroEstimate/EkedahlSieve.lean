import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.PSeries
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic

noncomputable section
namespace FormsAsCovers.Blur.Zero
open Finset Function Matrix NumberField Filter Topology IsDedekindDomain
open scoped BigOperators Classical

section
variable {R K ι : Type} [CommRing R] [Field K] [Fintype ι] [DecidableEq ι]

def rows (t : ι → ι ⊕ Unit → R) (w : ι ⊕ Unit → R) : Matrix (ι ⊕ Unit) (ι ⊕ Unit) R := .of (Sum.elim t fun _ => w)

def wedge (t : ι → ι ⊕ Unit → R) : (ι ⊕ Unit → R) →ₗ[R] R := detRowAlternating.toMultilinearMap.toLinearMap (Sum.elim t 0) (.inr ())

theorem wedge_apply (t : ι → ι ⊕ Unit → R) (w) : wedge t w = (rows t w).det :=
  congrArg detRowAlternating (funext <| by rintro (i | ⟨⟨⟩⟩) <;> simp <;> rfl)

theorem map_wedge {R' : Type} [CommRing R'] (φ : R →+* R') (t : ι → ι ⊕ Unit → R) (w) : φ (wedge t w) = wedge (φ ∘ t ·) (φ ∘ w) := by
  rw [wedge_apply, wedge_apply, φ.map_det]
  congr 1; ext (i | i) a <;> rfl

@[simp] theorem wedge_self (t : ι → ι ⊕ Unit → R) (j) : wedge t (t j) = 0 := by
  rw [wedge_apply]; exact det_zero_of_row_eq (i := .inl j) (j := .inr ()) (by simp) rfl

theorem wedge_last (t : ι → ι ⊕ Unit → R) : wedge t (Pi.single (.inr ()) 1) = (Matrix.of fun i j => t i (.inl j)).det := by
  rw [wedge_apply, show rows t _ = fromBlocks (.of fun i j => t i (.inl j)) (.of fun i j => t i (.inr j)) 0 1 by
    ext (i | i) (j | j) <;> simp [rows], det_fromBlocks_zero₂₁, det_one, mul_one]

theorem exists_single_notMem {S : Set (ι ⊕ Unit → K)} (f : S.Finite) (h : S.ncard ≤ Fintype.card ι) : ∃ a, Pi.single a 1 ∉ Submodule.span K S := by
  by_contra! all
  lift S to Finset (ι ⊕ Unit → K) using f
  have := finrank_span_finset_le_card (R := K) S
  have top : Submodule.span K (S : Set (ι ⊕ Unit → K)) = ⊤ :=
    eq_top_iff.2 fun x _ => pi_eq_sum_univ' x ▸ sum_mem fun a _ => Submodule.smul_mem _ _ (all a)
  rw [Set.finrank, top] at this
  simp at this h
  omega

theorem wedge_eq_zero {t : ι → ι ⊕ Unit → K} : (∀ w, wedge t w = 0) ↔ ∃ j, t j ∈ Submodule.span K (t '' {j}ᶜ) := by
  have : (∃ j, t j ∈ Submodule.span K (t '' {j}ᶜ)) ↔ ¬LinearIndependent K t := by simp [linearIndependent_iff_notMem_span, Set.compl_eq_univ_sdiff]
  simp only [this, wedge_apply]
  refine ⟨fun h i => ?_, fun h w => det_eq_zero_of_not_linearIndependent_rows fun i => h (i.comp Sum.inl Sum.inl_injective)⟩
  obtain ⟨a, n⟩ := exists_single_notMem (Set.finite_range t) (by simpa using Set.ncard_image_le (f := t) (s := .univ))
  refine ((isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1 ?_)).ne_zero (h (Pi.single a 1))
  exact i.sum_type (v' := fun _ : Unit => Pi.single a 1) (by simp) (by simpa using Submodule.disjoint_span_singleton_of_notMem n)

def others (t : ι → ι ⊕ Unit → K) (j : ι) (A : Set (ι ⊕ Unit)) : Submodule K (ι ⊕ Unit → K) := .span K (t '' {j}ᶜ ∪ (Pi.single · 1) '' A)

def Forced (t : ι → ι ⊕ Unit → K) (j : ι) (A : Set (ι ⊕ Unit)) (a : ι ⊕ Unit) : Prop := t j ∈ others t j A ∧ Pi.single a 1 ∉ others t j A

theorem wedge_single_eq_zero {t : ι → ι ⊕ Unit → K} {j a} {c : K} (m : t j + c • Pi.single a 1 ∈ others t j ∅) : wedge t (Pi.single a 1) = 0 := by
  rw [wedge_apply]
  refine det_eq_zero_of_not_linearIndependent_rows fun i => i.notMem_span (.inl j) ?_
  refine (Submodule.add_mem_iff_left (x := t j) _ (Submodule.smul_mem _ c (Submodule.subset_span ?_))).1 (Submodule.span_mono ?_ m)
  · exact ⟨.inr (), by simp, rfl⟩
  · rintro _ (⟨i, n, rfl⟩ | ⟨_, ⟨⟩, _⟩)
    exact ⟨.inl i, by simpa using n, rfl⟩

theorem exists_forced {t : ι → ι ⊕ Unit → K} (h : ∀ w, wedge t w = 0) : ∃ j a a', Forced t j ∅ a ∧ Forced t j {a} a' := by
  obtain ⟨j, m⟩ := wedge_eq_zero.1 h
  have ex (a) : ∃ a', Pi.single a' 1 ∉ others t j {a} := exists_single_notMem (Set.toFinite _) <| (Set.ncard_union_le ..).trans <| by
    have := Set.ncard_image_le (f := t) (s := {j}ᶜ)
    have := Set.ncard_add_ncard_compl {j}
    simp only [Set.image_singleton, Set.ncard_singleton, Nat.card_eq_fintype_card] at *
    omega
  obtain ⟨a, n⟩ := ex (.inr ())
  obtain ⟨a', n'⟩ := ex a
  exact ⟨j, a, a', ⟨Submodule.span_mono Set.subset_union_left m, fun h => n (Submodule.span_mono (by simp) h)⟩, Submodule.span_mono Set.subset_union_left m, n'⟩

end

section
variable {Ω I α : Type} [Fintype Ω] [Fintype I] [DecidableEq I] {U : ℕ}

def chance (S : Ω → Prop) : ℝ := 𝔼 ω, if S ω then 1 else 0

theorem chance_le_sum {S : Ω → Prop} {T : α → Ω → Prop} {s : Finset α} {c : α → ℝ} (h : ∀ ω, S ω → ∃ i ∈ s, T i ω) (l : ∀ i ∈ s, chance (T i) ≤ c i) :
    chance S ≤ ∑ i ∈ s, c i := by
  refine le_trans ?_ (sum_le_sum l)
  simp only [chance, ← expect_sum_comm]
  refine expect_le_expect fun ω _ => ?_
  split_ifs with m
  · simpa [Finset.Nonempty] using h ω m
  · simp

theorem chance_le_mul [NeZero U] {S S' : (I → Fin U) → Prop} {c : ℝ} (k : I) (sub : ∀ ω x, S (update ω k x) → S' ω)
    (h : ∀ ω, {x | S (update ω k x)}.ncard ≤ c * U) : chance S ≤ c * chance S' := by
  have inv : Involutive fun p : (I → Fin U) × Fin U => (update p.1 k p.2, p.1 k) := fun p => by simp
  have : chance S = 𝔼 ω, 𝔼 x, if S (update ω k x) then 1 else 0 := by
    rw [← expect_product', univ_product_univ, Fintype.expect_bijective _ inv.bijective _ (fun p => if S p.1 then (1 : ℝ) else 0) fun _ => rfl,
      ← univ_product_univ, expect_product]
    exact expect_congr rfl fun ω _ => (Fintype.expect_const (ι := Fin U) (if S ω then (1 : ℝ) else 0)).symm
  rw [this, chance, mul_expect]
  refine expect_le_expect fun ω _ => ?_
  split_ifs with m
  · rw [Fintype.expect_eq_sum_div_card, div_le_iff₀ (by simp [NeZero.pos])]
    simpa [← Set.ncard_coe_finset] using h ω
  · simp [mt (sub ω _) m]

theorem chance_le [NeZero U] {S : (I → Fin U) → Prop} {c : ℝ} (k : I) (h : ∀ ω, {x | S (update ω k x)}.ncard ≤ c * U) : chance S ≤ c :=
  (chance_le_mul (S' := fun _ => True) k (by simp) h).trans (by simp [chance])

end

variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι] {U N : ℕ}

variable (F) in
abbrev Digit := Module.Free.ChooseBasisIndex ℤ (𝓞 F)

def digits (u : Digit F → Fin U) : 𝓞 F := ∑ b, ((u b : ℕ) : ℤ) • RingOfIntegers.basis F b

def tuple (t : ι → ι ⊕ Unit → 𝓞 F) (N : ℕ) (ω : ι × (ι ⊕ Unit) × Digit F → Fin U) (j : ι) (a : ι ⊕ Unit) : 𝓞 F := t j a + N * digits fun b => ω (j, a, b)

theorem forced_update {K : Type} [Field K] (φ : 𝓞 F →+* K) (t : ι → ι ⊕ Unit → 𝓞 F) (ω : _ → Fin U) (j a b x A a') :
    Forced (φ ∘ tuple t N (update ω (j, a, b) x) ·) j A a' ↔ letI V := others (φ ∘ tuple t N ω ·) j A
      φ ∘ tuple t N ω j + (N * φ (RingOfIntegers.basis F b) * ((x : ℕ) - (ω (j, a, b) : ℕ))) • Pi.single a 1 ∈ V ∧ Pi.single a' 1 ∉ V := by
  have p : others (φ ∘ tuple t N (update ω (j, a, b) x) ·) j A = others (φ ∘ tuple t N ω ·) j A := by
    unfold others; congr 2
    exact Set.image_congr fun i n => by ext; simp [tuple, show i ≠ j from n]
  have d : (digits fun c => update ω (j, a, b) x (j, a, c)) = (digits fun c => ω (j, a, c)) + ((x : ℕ) - (ω (j, a, b) : ℕ)) * RingOfIntegers.basis F b := by
    rw [← sub_eq_iff_eq_add', digits, digits, ← sum_sub_distrib, Fintype.sum_eq_single b] <;> simp +contextual [sub_mul]
  rw [Forced, p]
  refine and_congr_left' (iff_of_eq (congrArg (· ∈ _) (funext fun c => ?_)))
  obtain rfl | n := eq_or_ne c a
  · simp [tuple, d]; ring
  · simp [tuple, n]

theorem ncard_forced {K : Type} [Field K] {φ : 𝓞 F →+* K} {b} (unit : (N : K) ≠ 0) (ne : φ (RingOfIntegers.basis F b) ≠ 0) (t : ι → ι ⊕ Unit → 𝓞 F)
    (ω : _ → Fin U) (j A a) : {x | Forced (φ ∘ tuple t N (update ω (j, a, b) x) ·) j A a}.ncard ≤ U / ringChar K + 1 := by
  refine (Set.ncard_le_ncard_of_injOn (t := range (U / ringChar K + 1)) (fun x : Fin U => (x : ℕ) / ringChar K)
    (fun x _ => mem_range_succ_iff.2 (Nat.div_le_div_right x.2.le)) fun x p y q e => Fin.ext (Nat.ext_div_modEq e ?_)).trans
    (by rw [Set.ncard_coe_finset, card_range])
  simp only [Set.mem_ofPred_eq, forced_update] at p q
  have := sub_mem p.1 q.1
  rw [add_sub_add_left_eq_sub, ← sub_smul, ← mul_sub, sub_sub_sub_cancel_right] at this
  refine (CharP.natCast_eq_natCast K _).1 (by_contra fun n => p.2 ((Submodule.smul_mem_iff _ ?_).1 this))
  simp [unit, ne, sub_eq_zero, n]

attribute [local instance] Ideal.Quotient.field

theorem exists_factors {x : 𝓞 F} (ne : x ≠ 0) {y d : ℕ} (one : 1 < y) (h : (Algebra.norm ℤ x).natAbs ≤ y ^ d) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 F)), #S ≤ d ∧ ∀ p : HeightOneSpectrum (𝓞 F), x ∈ p.1 → y ≤ ringChar (𝓞 F ⧸ p.1) → p ∈ S := by
  have n : Ideal.span {x} ≠ 0 := by simpa
  let S := {p ∈ (Ideal.finite_factors n).toFinset | y ≤ ringChar (𝓞 F ⧸ p.1)}
  refine ⟨S, (Nat.pow_le_pow_iff_right one).1 (le_trans ?_ h), by simp +contextual [S]⟩
  have : ∏ p ∈ S, p.1 ∣ Ideal.span {x} := Finset.prod_dvd_of_coprime
    (fun p _ q _ n => Ideal.isCoprime_of_isMaximal fun e => n (HeightOneSpectrum.ext e)) (by simp +contextual [S])
  rw [← Ideal.absNorm_span_singleton]
  refine le_trans ?_ (Nat.le_of_dvd (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 n)) (map_dvd Ideal.absNorm this))
  rw [map_prod]
  exact pow_card_le_prod _ _ _ fun p m => (mem_filter.1 m).2.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 p.ne_bot))
    (ringChar.dvd (Ideal.Quotient.eq_zero_iff_mem.2 p.1.absNorm_mem)))

structure Bad (t : ι → ι ⊕ Unit → 𝓞 F) (N : ℕ) (p : HeightOneSpectrum (𝓞 F)) (k : ι × (ι ⊕ Unit) × Digit F) (A : Set (ι ⊕ Unit))
    (ω : ι × (ι ⊕ Unit) × Digit F → Fin U) : Prop where
  unit : (N : 𝓞 F ⧸ p.1) ≠ 0
  ne : Ideal.Quotient.mk p.1 (RingOfIntegers.basis F k.2.2) ≠ 0
  forced : Forced (Ideal.Quotient.mk p.1 ∘ tuple t N ω ·) k.1 A k.2.1

variable {t : ι → ι ⊕ Unit → 𝓞 F} {d q : ℕ}

theorem ncard_bad {p k A} {ω : _ → Fin U} {S : Set (Fin U)} (h : ∀ x ∈ S, Bad t N p k A (update ω k x)) : S.ncard ≤ U / ringChar (𝓞 F ⧸ p.1) + 1 := by
  obtain rfl | ⟨x, m⟩ := S.eq_empty_or_nonempty
  · simp
  obtain ⟨j, a, b⟩ := k
  refine le_trans (Set.ncard_le_ncard ?_) (ncard_forced (h x m).unit (h x m).ne t ω j A a)
  exact fun x m => (h x m).forced

theorem chance_large [NeZero U] (U1 : 1 < U) (j a b)
    (h : ∀ ω : _ → Fin U, wedge (tuple t N ω) (Pi.single a 1) ≠ 0 ∧ (Algebra.norm ℤ (wedge (tuple t N ω) (Pi.single a 1))).natAbs ≤ U ^ d) :
    (chance fun ω : _ → Fin U => ∃ p : HeightOneSpectrum (𝓞 F), U < ringChar (𝓞 F ⧸ p.1) ∧ Bad t N p (j, a, b) ∅ ω) ≤ d / U := by
  refine chance_le (j, a, b) fun ω => ?_
  obtain ⟨S, l, all⟩ := exists_factors (h ω).1 U1 (h ω).2
  rw [div_mul_cancel₀ _ (by positivity), Nat.cast_le]
  let S' := S.filter fun p => U < ringChar (𝓞 F ⧸ p.1)
  let T (p : HeightOneSpectrum (𝓞 F)) := {x : Fin U | Bad t N p (j, a, b) ∅ (update ω (j, a, b) x)}
  calc _ ≤ (⋃ p ∈ S', T p).ncard := Set.ncard_le_ncard ?_
    _ ≤ ∑ p ∈ S', (T p).ncard := set_ncard_biUnion_le S' T
    _ ≤ #S' • 1 := sum_le_card_nsmul _ _ _ fun p m => ?_
    _ ≤ d := by simpa using (card_filter_le ..).trans l
  · rintro x ⟨p, big, bad⟩
    refine Set.mem_iUnion₂.2 ⟨p, mem_filter.2 ⟨all p ?_ big.le, big⟩, bad⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_wedge, show Ideal.Quotient.mk p.1 ∘ (Pi.single a 1 : _ → 𝓞 F) = Pi.single a 1 by ext; simp [Pi.single_apply]]
    exact wedge_single_eq_zero ((forced_update (Ideal.Quotient.mk p.1) t ω j a b x ∅ a).1 bad.forced).1
  · have := ncard_bad (t := t) (N := N) (p := p) (k := (j, a, b)) (A := ∅) (ω := ω) (S := T p) fun _ m => m
    rwa [Nat.div_eq_of_lt (mem_filter.1 m).2] at this

theorem chance_twice [NeZero U] (p : HeightOneSpectrum (𝓞 F)) (c : ringChar (𝓞 F ⧸ p.1) = q) (q0 : 0 < q) (le : q ≤ U) (j a b a') :
    (chance fun ω : _ → Fin U => Bad t N p (j, a, b) ∅ ω ∧ Bad t N p (j, a', b) {a} ω) ≤ 2 / q * (2 / q) := by
  have fib (k A ω) {S : Set (Fin U)} (h : ∀ x ∈ S, Bad t N p k A (update ω k x)) : S.ncard ≤ (2 / q * U : ℝ) := by
    have := ncard_bad h
    rw [c] at this
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact_mod_cast show S.ncard * q ≤ 2 * U by nlinarith [Nat.div_mul_le_self U q]
  refine (chance_le_mul (S' := Bad t N p (j, a', b) {a}) (c := 2 / q) (j, a, b) ?_ fun ω => ?_).trans
    (mul_le_mul_of_nonneg_left (chance_le (j, a', b) fun ω => ?_) (by positivity))
  · rintro ω x ⟨-, n, o, f⟩
    have := (forced_update (Ideal.Quotient.mk p.1) t ω j a b x {a} a').1 f
    exact ⟨n, o, (Submodule.add_mem_iff_left _ (Submodule.smul_mem _ _ (Submodule.subset_span (.inr ⟨a, rfl, rfl⟩)))).1 this.1, this.2⟩
  · exact fib (j, a, b) ∅ ω fun _ m => m.1
  · exact fib (j, a', b) {a} ω fun _ m => m

theorem chance_medium [NeZero U] (q0 : 0 < q) (le : q ≤ U) (j a b a') :
    (chance fun ω : _ → Fin U => ∃ p : HeightOneSpectrum (𝓞 F), ringChar (𝓞 F ⧸ p.1) = q ∧ Bad t N p (j, a, b) ∅ ω ∧ Bad t N p (j, a', b) {a} ω) ≤
      Module.finrank ℤ (𝓞 F) * 4 * ((q : ℝ) ^ 2)⁻¹ := by
  obtain rfl | q1 : q = 1 ∨ 1 < q := by omega
  · simp only [chance, CharP.ringChar_ne_one, false_and, exists_false, ite_false, expect_const_zero]; positivity
  obtain ⟨S, l, all⟩ := exists_factors (x := (q : 𝓞 F)) (d := Module.finrank ℤ (𝓞 F)) (by simpa using q0.ne') q1 (by simp [Algebra.norm_natCast])
  refine (chance_le_sum (s := S.filter fun p => ringChar (𝓞 F ⧸ p.1) = q) ?_ fun p m => chance_twice (t := t) (N := N) p (mem_filter.1 m).2 q0 le j a b a').trans ?_
  · rintro ω ⟨p, rfl, h⟩
    exact ⟨p, mem_filter.2 ⟨all p (Ideal.Quotient.eq_zero_iff_mem.1 (by rw [map_natCast, ringChar.Nat.cast_ringChar])) le_rfl, rfl⟩, h⟩
  · rw [sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((card_filter_le ..).trans l)) (by positivity)).trans_eq (by ring)

theorem exists_bad {ω : _ → Fin U} {w} (no : ¬∃ w, wedge (tuple t N ω) w = 1) (one : ∃ w, (N : 𝓞 F) ∣ wedge (tuple t N ω) w - 1) (ne : wedge (tuple t N ω) w ≠ 0) :
    ∃ p j a b a', Bad t N p (j, a, b) ∅ ω ∧ Bad t N p (j, a', b) {a} ω := by
  obtain ⟨p, le⟩ : ∃ p : HeightOneSpectrum (𝓞 F), ∀ w, Ideal.Quotient.mk p.1 (wedge (tuple t N ω) w) = 0 := by
    obtain ⟨P, max, le⟩ := Ideal.exists_le_maximal (LinearMap.range (wedge (tuple t N ω))) fun e => no (LinearMap.mem_range.1 ((Ideal.eq_top_iff_one _).1 e))
    exact ⟨⟨P, inferInstance, (Submodule.ne_bot_iff _).2 ⟨_, le (LinearMap.mem_range_self _ w), ne⟩⟩,
      fun w => Ideal.Quotient.eq_zero_iff_mem.2 (le (LinearMap.mem_range_self _ w))⟩
  obtain ⟨j, a, a', f, f'⟩ := exists_forced (t := (Ideal.Quotient.mk p.1 ∘ tuple t N ω ·)) fun w => by
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective.comp_left w
    exact (map_wedge (Ideal.Quotient.mk p.1) (tuple t N ω) w).symm.trans (le w)
  have n : (N : 𝓞 F ⧸ p.1) ≠ 0 := fun z => by
    obtain ⟨w, c, e⟩ := one
    simpa [z, le] using congrArg (Ideal.Quotient.mk p.1) e
  obtain ⟨b, o⟩ : ∃ b, Ideal.Quotient.mk p.1 (RingOfIntegers.basis F b) ≠ 0 := by
    by_contra! z
    have := congrArg (Ideal.Quotient.mk p.1) ((RingOfIntegers.basis F).sum_repr 1)
    simp only [map_sum, map_zsmul, z, smul_zero, sum_const_zero, map_one, zero_ne_one] at this
  exact ⟨p, j, a, b, a', ⟨n, o, f⟩, n, o, f'⟩

variable (F ι) in
theorem exists_sieve : ∃ C : ℝ, ∀ {N K U d : ℕ} {t : ι → ι ⊕ Unit → 𝓞 F}, 1 < U → K.factorial ∣ N →
    (∀ ω : _ → Fin U, (∃ w, (N : 𝓞 F) ∣ wedge (tuple t N ω) w - 1) ∧
      ∀ a, wedge (tuple t N ω) (Pi.single a 1) ≠ 0 ∧ (Algebra.norm ℤ (wedge (tuple t N ω) (Pi.single a 1))).natAbs ≤ U ^ d) →
    (chance fun ω : _ → Fin U => ¬∃ w, wedge (tuple t N ω) w = 1) ≤ C * (d / U + 1 / (K + 1)) := by
  let I := ι × (ι ⊕ Unit) × Digit F × (ι ⊕ Unit)
  refine ⟨Fintype.card I * (1 + Module.finrank ℤ (𝓞 F) * 8), fun {N K U d t} U1 dvd h => ?_⟩
  have _nz : NeZero U := ⟨by omega⟩
  refine (chance_le_sum (s := (univ : Finset I)) (T := fun k ω => ∃ p, Bad t N p (k.1, k.2.1, k.2.2.1) ∅ ω ∧ Bad t N p (k.1, k.2.2.2, k.2.2.1) {k.2.1} ω)
    (c := fun _ => (1 + Module.finrank ℤ (𝓞 F) * 8) * (d / U + 1 / (K + 1))) (fun ω no => ?_) fun ⟨j, a, b, a'⟩ _ => ?_).trans_eq
    (by rw [sum_const, nsmul_eq_mul, card_univ, mul_assoc])
  · obtain ⟨p, j, a, b, a', bad⟩ := exists_bad no (h ω).1 ((h ω).2 (.inr ())).1
    exact ⟨(j, a, b, a'), mem_univ _, p, bad⟩
  have medium := chance_le_sum (s := Ioo K (U + 1)) (fun _ => id) fun q m =>
    chance_medium (t := t) (N := N) (U := U) (q := q) (by grind) (by grind) j a b a'
  rw [← mul_sum] at medium
  have two {Ω : Type} [Fintype Ω] {S T T' : Ω → Prop} {x y} (p : chance T ≤ x) (q : chance T' ≤ y) (h : ∀ ω, S ω → T ω ∨ T' ω) : chance S ≤ x + y :=
    le_trans (by simpa using chance_le_sum (S := S) (T := ![T, T']) (s := univ) (by simpa using h) fun _ _ => le_rfl) (add_le_add p q)
  refine (two (chance_large U1 j a b fun ω => (h ω).2 a) (medium.trans (mul_le_mul_of_nonneg_left (sum_Ioo_inv_sq_le _ _) (by positivity))) ?_).trans ?_
  · refine fun ω ⟨p, bad⟩ => (lt_or_ge U (ringChar (𝓞 F ⧸ p.1))).imp (fun l => ⟨p, l, bad.1⟩) fun l =>
      ⟨ringChar (𝓞 F ⧸ p.1), mem_Ioo.2 ⟨not_le.1 fun s => bad.1.unit ?_, by omega⟩, p, rfl, bad⟩
    exact (ringChar.spec _ _).2 ((Nat.dvd_factorial (Nat.pos_of_dvd_of_pos (ringChar.dvd (Ideal.Quotient.eq_zero_iff_mem.2 p.1.absNorm_mem))
      (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 p.ne_bot))) s).trans dvd)
  · have : 0 ≤ (1 / (K + 1) + Module.finrank ℤ (𝓞 F) * 8 * (d / U) : ℝ) := by positivity
    linear_combination this

end FormsAsCovers.Blur.Zero
