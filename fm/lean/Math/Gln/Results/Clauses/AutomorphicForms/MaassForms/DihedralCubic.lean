import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Equiv Matrix NumberField
open scoped ComplexConjugate

namespace MainClauses.ArithmeticGeometry.MaassFormsAdelic.Cubic

def mat (g : Perm (Fin 3)) : Matrix (Fin 2) (Fin 2) ℤ :=
  of fun i j => (if g j.castSucc = i.castSucc then 1 else 0) - if g 2 = i.castSucc then 1 else 0

theorem mat_mul : ∀ g h, mat (g * h) = mat g * mat h := by decide

noncomputable def standardRepS3 : Perm (Fin 3) →* GL (Fin 2) ℂ :=
  ((Int.castRingHom ℂ).mapMatrix.toMonoidHom.comp ⟨⟨mat, by decide⟩, mat_mul⟩).toHomUnits

theorem std_val (g) : (standardRepS3 g).val = (mat g).map (↑) := rfl

def fix (g : Perm (Fin 3)) : ℤ := Fintype.card {i // g i = i} - 1

theorem mat_fix : ∀ g, mat g 0 0 + mat g 1 1 = fix g ∧ mat g 0 0 * mat g 1 1 - mat g 0 1 * mat g 1 0 = Perm.sign g := by decide

theorem std_trace (g) : (standardRepS3 g).val.trace = fix g := by
  simp [std_val, trace_fin_two, ← (mat_fix g).1]

theorem std_det (g) : (standardRepS3 g).val.det = ((Perm.sign g : ℤ) : ℂ) := by
  simp [std_val, det_fin_two, ← (mat_fix g).2]

theorem generate : ∀ t c g : Perm (Fin 3), fix t = 0 → fix c = -1 → g = 1 ∨ g = t ∨ g = c ∨ g = c * c ∨ g = t * c ∨ g = c * t := by decide

set_option synthInstance.maxSize 1024 in
theorem colour : ∀ (c : Fin 3 → Bool) (t g : Perm (Fin 3)), (∃ i, c i = true) → (∃ i, c i = false) → (∀ i, c (t i) = c i) → (∀ i, c (g i) = c i) → t ≠ 1 →
    (g = 1 ∨ g = t) ∧ fix t = 0 ∧ Perm.sign t = -1 := by decide

theorem six : ∀ g : Perm (Fin 3), (Perm.sign g : ℤ) = 1 ∧ (g 0 = 0 ∧ g 1 = 1 ∧ g 2 = 2 ∨ g 0 = 1 ∧ g 1 = 2 ∧ g 2 = 0 ∨ g 0 = 2 ∧ g 1 = 0 ∧ g 2 = 1) ∨
    (Perm.sign g : ℤ) = -1 ∧ (g 0 = 1 ∧ g 1 = 0 ∧ g 2 = 2 ∨ g 0 = 0 ∧ g 1 = 2 ∧ g 2 = 1 ∨ g 0 = 2 ∧ g 1 = 1 ∧ g 2 = 0) := by decide

theorem std_simple (V : Submodule ℂ (Fin 2 → ℂ)) (h : ∀ g, ∀ v ∈ V, (standardRepS3 g).val *ᵥ v ∈ V) : V = ⊥ ∨ V = ⊤ := by
  have a : mat (swap 0 1) = !![0, 1; 1, 0] := by decide
  have b : mat (swap 0 2) = !![-1, -1; 0, 1] := by decide
  have s (v) (m : v ∈ V) : ![v 1, v 0] ∈ V := by
    convert h (swap 0 1) v m using 1
    ext i
    fin_cases i <;> simp [std_val, a, mulVec, dotProduct]
  have k (v) (m : v ∈ V) (n : 2 * v 0 + v 1 ≠ 0) : ![1, 0] ∈ V := by
    rw [← V.smul_mem_iff n]
    convert V.sub_mem m (h (swap 0 2) v m) using 1
    ext i
    fin_cases i <;> simp [std_val, b]
    ring
  refine or_iff_not_imp_left.2 fun ne => ?_
  obtain ⟨v, m, n⟩ := (Submodule.ne_bot_iff _).1 ne
  have e : ![1, 0] ∈ V := by
    by_contra z
    have p : 2 * v 0 + v 1 = 0 := by_contra fun n => z (k _ m n)
    have q : 2 * v 1 + v 0 = 0 := by_contra fun n => z (k _ (s v m) n)
    have p' : v 0 = 0 := by linear_combination (2 * p - q) / 3
    have q' : v 1 = 0 := by linear_combination (2 * q - p) / 3
    exact n (funext (Fin.forall_fin_two.2 ⟨p', q'⟩))
  refine eq_top_iff.2 fun w _ => ?_
  convert V.add_mem (V.smul_mem (w 0) e) (V.smul_mem (w 1) (s _ e)) using 1
  ext i
  fin_cases i <;> simp

theorem finrank_swap {t} (f : fix t = 0) (s : Perm.sign t = -1) : Module.finrank ℂ (LinearMap.ker ((standardRepS3 t).val - 1).toLin') = 1 := by
  have tr := std_trace t
  have de := std_det t
  rw [f, trace_fin_two] at tr
  rw [s] at de
  have lt : LinearMap.ker ((standardRepS3 t).val - 1).toLin' ≠ ⊤ := fun z => by
    rw [LinearMap.ker_eq_top, map_eq_zero_iff _ toLin'.injective, sub_eq_zero] at z
    rw [z] at de
    norm_num at de
  have gt : LinearMap.ker ((standardRepS3 t).val - 1).toLin' ≠ ⊥ := by
    obtain ⟨v, n, e⟩ := exists_mulVec_eq_zero_iff.2 (show ((standardRepS3 t).val - 1).det = 0 by
      rw [det_fin_two] at de ⊢
      simp at de tr ⊢
      linear_combination de - tr)
    exact (Submodule.ne_bot_iff _).2 ⟨v, e, n⟩
  have := Submodule.finrank_lt lt
  have := mt Submodule.finrank_eq_zero.1 gt
  simp only [Module.finrank_fin_fun] at *
  omega

variable {R S : Type} [CommRing R] [CommRing S]

structure Roots (x : Fin 3 → R) : Prop where
  sum : x 0 + x 1 + x 2 = 0
  pairs : x 0 * x 1 + x 0 * x 2 + x 1 * x 2 = -4
  prod : x 0 * x 1 * x 2 = 1

def diff (x : Fin 3 → R) : R := (x 0 - x 1) * (x 0 - x 2) * (x 1 - x 2)

theorem diff_perm (x : Fin 3 → R) (g : Perm (Fin 3)) : diff (fun i => x (g i)) = (Perm.sign g : ℤ) * diff x := by
  rcases six g with ⟨s, h | h | h⟩ | ⟨s, h | h | h⟩ <;> simp only [diff, s, h] <;> push_cast <;> ring

theorem deep (σ : R →+* R) (P : Ideal R) (h : ∀ z, σ z - z ∈ P ^ 2) (n : ℕ) : ∀ z ∈ P ^ n, σ z - z ∈ P ^ (n + 1) := by
  induction n with
  | zero => exact fun z _ => Ideal.pow_le_pow_right (by omega) (h z)
  | succ n ih =>
    intro z m
    rw [pow_succ] at m
    refine Submodule.mul_induction_on m (fun a ha b hb => ?_) fun a b ha hb => ?_
    · have u : (σ a - a) * σ b ∈ P ^ (n + 1 + 1) := by
        rw [pow_succ]
        exact Ideal.mul_mem_mul (ih a ha) (by simpa using add_mem (Ideal.pow_le_self two_ne_zero (h b)) hb)
      have w : a * (σ b - b) ∈ P ^ (n + 2) := by
        rw [pow_add]
        exact Ideal.mul_mem_mul ha (h b)
      convert add_mem u w using 1
      rw [map_mul]
      ring
    · convert add_mem ha hb using 1
      rw [map_add]
      ring

theorem tame [IsDomain R] [IsNoetherianRing R] (σ : R →+* R) (P : Ideal R) (ne : P ≠ ⊤) (mem : (229 : R) ∈ P) (h : ∀ z, σ z - z ∈ P ^ 2) {z} (e : σ z = -z) : z = 0 := by
  rw [← Ideal.mem_bot, ← P.iInf_pow_eq_bot_of_isDomain ne, Ideal.mem_iInf]
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have u : z * 229 ∈ P ^ (n + 1) := by
      rw [pow_succ]
      exact Ideal.mul_mem_mul ih mem
    convert add_mem u (Ideal.mul_mem_left _ 114 (deep σ P h n z ih)) using 1
    rw [e]
    ring

namespace Roots
variable {x : Fin 3 → R} (h : Roots x)
include h

theorem map (φ : R →+* S) : Roots fun i => φ (x i) :=
  ⟨by simpa using congrArg φ h.sum, by simpa [map_ofNat] using congrArg φ h.pairs, by simpa using congrArg φ h.prod⟩

theorem factor (t : R) : t ^ 3 - 4 * t - 1 = ∏ i, (t - x i) := by
  rw [Fin.prod_univ_three]
  linear_combination t ^ 2 * h.sum - t * h.pairs + h.prod

theorem root (i) : x i ^ 3 - 4 * x i - 1 = 0 := (h.factor _).trans (Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _))

theorem disc : diff x ^ 2 = 229 := by
  have e : x 2 = -x 0 - x 1 := by linear_combination h.sum
  calc _ = -4 * (x 0 * x 1 + x 0 * x 2 + x 1 * x 2) ^ 3 - 27 * (x 0 * x 1 * x 2) ^ 2 := by
        rw [diff, e]
        ring
    _ = _ := by
        rw [h.pairs, h.prod]
        norm_num

theorem diff_ne (n : (229 : R) ≠ 0) : diff x ≠ 0 := fun z => n (by rw [← h.disc, z, zero_pow two_ne_zero])

theorem inj (n : (229 : R) ≠ 0) : Function.Injective x := fun i j e => by
  by_contra ne
  refine h.diff_ne n ?_
  fin_cases i <;> fin_cases j <;> simp at ne e <;> simp [diff, e]

theorem exists_eq [IsDomain R] {t : R} (e : t ^ 3 - 4 * t - 1 = 0) : ∃ i, t = x i := by
  rw [h.factor, Finset.prod_eq_zero_iff] at e
  exact e.imp fun i m => sub_eq_zero.1 m.2

theorem exists_perm [IsDomain R] (n : (229 : R) ≠ 0) (G : Type) [Group G] [MulSemiringAction G R] : ∃ π : G →* Perm (Fin 3), ∀ σ i, σ • x i = x (π σ i) := by
  choose f e using fun (σ : G) i => h.exists_eq (t := σ • x i) ((h.map (MulSemiringAction.toRingHom G R σ)).root i)
  let F : G →* Function.End (Fin 3) := ⟨⟨f, funext fun i => h.inj n ((e 1 i).symm.trans (one_smul ..))⟩, fun a b => funext fun i => h.inj n (by
    change x (f (a * b) i) = x (f a (f b i))
    rw [← e, ← e, ← e, mul_smul])⟩
  exact ⟨F.toHomPerm, e⟩

end Roots

section
variable {k : Type} [Field k] {y : Fin 3 → k} (h : Roots y)
include h

theorem ne_zero {p : ℕ} [hp : Fact p.Prime] [CharP k p] (n : p ≠ 229) : (229 : k) ≠ 0 := fun z =>
  n ((Nat.prime_dvd_prime_iff_eq hp.1 (by norm_num)).1 ((CharP.cast_eq_zero_iff k p 229).1 (by exact_mod_cast z)))

theorem count {p : ℕ} [Fact p.Prime] [CharP k p] (n : p ≠ 229) {g : Perm (Fin 3)} (e : ∀ i, y (g i) = y i ^ p) :
    fix g = Nat.card {a : ZMod p // a ^ 3 - 4 * a - 1 = 0} - 1 := by
  let c := ZMod.castHom (m := p) dvd_rfl k
  have hc (a : ZMod p) : c (a ^ 3 - 4 * a - 1) = c a ^ 3 - 4 * c a - 1 := by simp only [map_sub, map_mul, map_pow, map_one, map_ofNat]
  have inj := h.inj (ne_zero h n)
  choose f hf using fun a : {a : ZMod p // a ^ 3 - 4 * a - 1 = 0} => h.exists_eq (t := c a) (by rw [← hc, a.2, map_zero])
  rw [fix, ← Nat.card_eq_fintype_card, Nat.card_eq_of_bijective (fun a => (⟨f a, inj (by rw [e, ← hf, ← map_pow, ZMod.pow_card])⟩ : {i // g i = i}))
    ⟨fun a b u => Subtype.ext (c.injective (by rw [hf, hf, Subtype.mk.inj u])), fun ⟨i, u⟩ => ?_⟩]
  obtain ⟨a, ha⟩ : y i ∈ c.fieldRange := by
    rw [ZMod.fieldRange_castHom_eq_bot, Subfield.mem_bot_iff_pow_eq_self k p, ← e, u]
  exact ⟨⟨a, c.injective (by rw [hc, map_zero, ha, h.root])⟩, Subtype.ext (inj ((hf _).symm.trans ha))⟩

theorem sign_eq {p : ℕ} [hp : Fact p.Prime] [CharP k p] (n : p ≠ 229) (o : p ≠ 2) {g : Perm (Fin 3)} (e : ∀ i, y (g i) = y i ^ p) :
    (Perm.sign g : ℤ) = jacobiSym p 229 := by
  have od := hp.1.odd_of_ne_two o
  let c := ZMod.castHom (m := p) dvd_rfl k
  have l := congrArg c (legendreSym.eq_pow p 229)
  rw [map_intCast, map_pow, map_intCast] at l
  have d := diff_perm y g
  have d' : diff (fun i => y (g i)) = diff y ^ p := by simp only [diff, e, mul_pow, sub_pow_char]
  have s : ((Perm.sign g : ℤ) : k) = legendreSym p 229 := mul_right_cancel₀ (h.diff_ne (ne_zero h n)) (by
    rw [← d, d', l, Int.cast_ofNat, ← h.disc, ← pow_mul, ← pow_succ, Nat.two_mul_div_two_add_one_of_odd od])
  have two : (2 : k) ≠ 0 := fun z => o ((Nat.prime_dvd_prime_iff_eq hp.1 Nat.prime_two).1 ((CharP.cast_eq_zero_iff k p 2).1 (by exact_mod_cast z)))
  rw [jacobiSym.quadratic_reciprocity_one_mod_four' od rfl, ← jacobiSym.legendreSym.to_jacobiSym, Nat.cast_ofNat]
  rcases legendreSym.eq_one_or_neg_one p (a := 229) (fun z => ne_zero h n (by simpa [map_ofNat] using congrArg c z)) with u | u <;>
    rcases six g with ⟨w, -⟩ | ⟨w, -⟩ <;> rw [u, w] at s ⊢ <;> refine absurd ?_ two <;> push_cast at s
  · linear_combination -s
  · linear_combination s

theorem ramified [CharP k 229] : (∀ i, y i ^ 229 = y i) ∧ ∀ t g : Perm (Fin 3), (∀ i, y (t i) = y i) → (∀ i, y (g i) = y i) → t ≠ 1 →
    (g = 1 ∨ g = t) ∧ fix t = 0 ∧ Perm.sign t = -1 := by
  classical
  have : Fact (Nat.Prime 229) := ⟨by norm_num⟩
  have z : (229 : k) = 0 := by exact_mod_cast CharP.cast_eq_zero k 229
  have v (i) : y i = 58 ∨ y i = -29 := by
    have : (y i - 58) * (y i + 29) ^ 2 = 0 := by linear_combination h.root i - (11 * y i + 213) * z
    simpa [sub_eq_zero, add_eq_zero_iff_eq_neg] using this
  refine ⟨fun i => ?_, fun t g a b => colour (fun i => decide (y i = 58)) t g ?_ ?_ (fun i => by rw [a]) fun i => by rw [b]⟩
  · rw [← frobenius_def]
    rcases v i with u | u <;> simp only [u, map_neg, map_ofNat]
  · by_contra! n
    have w (i) : y i = -29 := (v i).resolve_left (by simpa using n i)
    have s := h.sum
    rw [w, w, w] at s
    exact one_ne_zero (by linear_combination 50 * s + 19 * z : (1 : k) = 0)
  · by_contra! n
    have w (i) : y i = 58 := by simpa using n i
    have s := h.sum
    rw [w, w, w] at s
    exact one_ne_zero (by linear_combination 19 * z - 25 * s : (1 : k) = 0)

end

theorem counts : Nat.card {a : ZMod 2 // a ^ 3 - 4 * a - 1 = 0} = 1 ∧ Nat.card {a : ZMod 3 // a ^ 3 - 4 * a - 1 = 0} = 0 ∧
    Nat.card {a : ZMod 229 // a ^ 3 - 4 * a - 1 = 0} = 2 := by
  refine ⟨by rw [Nat.card_eq_fintype_card]; decide, by rw [Nat.card_eq_fintype_card]; decide, ?_⟩
  have : Fact (Nat.Prime 229) := ⟨by norm_num⟩
  have z : (229 : ZMod 229) = 0 := by exact_mod_cast ZMod.natCast_self 229
  refine Eq.trans (congrArg Set.ncard (Set.ext fun a => ?_) : Set.ncard {a : ZMod 229 | a ^ 3 - 4 * a - 1 = 0} = _)
    (Set.ncard_pair (a := (58 : ZMod 229)) (b := -29) fun e => one_ne_zero (by linear_combination 19 * z - 50 * e : (1 : ZMod 229) = 0))
  have : a ^ 3 - 4 * a - 1 = (a - 58) * (a + 29) ^ 2 := by linear_combination (11 * a + 213) * z
  rw [Set.mem_setOf_eq, this]
  simp [sub_eq_zero, add_eq_zero_iff_eq_neg]

theorem real {z : ℂ} (e : z ^ 3 - 4 * z - 1 = 0) : conj z = z := by
  rw [Complex.conj_eq_iff_im]
  by_contra n
  have a := congrArg Complex.re e
  have b := congrArg Complex.im e
  simp [pow_succ] at a b
  have c : z.im ^ 2 = 3 * z.re ^ 2 - 4 := mul_left_cancel₀ n (by linear_combination -b)
  have d : 8 * z.re * (1 - z.re ^ 2) = 1 := by linear_combination a + 3 * z.re * c
  have q : 4 / 3 ≤ z.re ^ 2 := by nlinarith [sq_nonneg z.im]
  have s : 64 * z.re ^ 2 * (z.re ^ 2 - 1) ^ 2 = 1 := by linear_combination (8 * z.re * (1 - z.re ^ 2) + 1) * d
  generalize z.re ^ 2 = u at q s
  have : 1 / 9 ≤ (u - 1) ^ 2 := by nlinarith
  nlinarith

theorem residue (P : Ideal R) [P.IsPrime] {p : ℕ} (hp : p.Prime) (mem : (p : R) ∈ P) :
    ∃ (k : Type) (_ : Field k) (_ : CharP k p) (φ : R →+* k), ∀ a b, a - b ∈ P → φ a = φ b :=
  ⟨P.ResidueField, inferInstance, (CharP.charP_iff_prime_eq_zero hp).2 (by simpa using Ideal.algebraMap_residueField_eq_zero.2 mem), algebraMap _ _,
    fun a b m => sub_eq_zero.1 (by simpa using Ideal.algebraMap_residueField_eq_zero.2 m)⟩

theorem exists_prime (E : Type) [Field E] [NumberField E] {p : ℕ} (hp : p.Prime) : ∃ P : Ideal (𝓞 E), P.IsPrime ∧ (p : 𝓞 E) ∈ P := by
  have := Fact.mk hp
  obtain ⟨P, m, l⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 E) (Ideal.span {(p : ℤ)})
  exact ⟨P, m.isPrime, by simpa [Ideal.mem_comap] using l.over.le (Ideal.mem_span_singleton_self _)⟩

theorem exists_splitting (K : Type) [Field K] [CharZero K] :
    ∃ (E : Type) (_ : Field E) (_ : Algebra K E) (_ : FiniteDimensional K E) (_ : IsGalois K E) (x : Fin 3 → E), Roots x := by
  let P : _root_.Cubic K := ⟨1, 0, -4, -1⟩
  have n : P.a ≠ 0 := one_ne_zero
  obtain ⟨a, b, c, e⟩ := (Cubic.splits_iff_roots_eq_three n).1 (Polynomial.SplittingField.splits P.toPoly)
  have u := Cubic.b_eq_three_roots n e
  have v := Cubic.c_eq_three_roots n e
  have w := Cubic.d_eq_three_roots n e
  simp only [P, map_one, map_zero, map_neg, map_ofNat] at u v w
  have := Normal.of_isSplittingField (E := P.toPoly.SplittingField) P.toPoly
  exact ⟨P.toPoly.SplittingField, inferInstance, inferInstance, inferInstance, {}, ![a, b, c],
    (by linear_combination u : a + b + c = 0), (by linear_combination -v : a * b + a * c + b * c = -4), (by linear_combination w : a * b * c = 1)⟩

theorem exists_field : ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : IsGalois ℚ E) (x : Fin 3 → 𝓞 E), Roots x := by
  obtain ⟨E, _, alg, fd, gal, x, h⟩ := exists_splitting ℚ
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ E).injective
  obtain rfl : alg = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  have int (i) : IsIntegral ℤ (x i) := ⟨Polynomial.X ^ 3 - 4 * Polynomial.X - 1, by monicity!, by simpa using h.root i⟩
  exact ⟨E, inferInstance, {}, gal, fun i => ⟨x i, int i⟩, Subtype.ext h.sum, Subtype.ext h.pairs, Subtype.ext h.prod⟩

end MainClauses.ArithmeticGeometry.MaassFormsAdelic.Cubic
