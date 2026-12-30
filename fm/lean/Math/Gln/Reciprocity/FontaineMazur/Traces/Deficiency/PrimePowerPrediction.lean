import Gln.Reciprocity.FontaineMazur.Traces.Deficiency.ShortVectorPresented
import Gln.Reciprocity.FontaineMazur.Traces.Deficiency.Spectrum
import Gln.Reciprocity.FontaineMazur.Traces.RandomRounding

noncomputable section

open Finset Real
open scoped BigOperators

namespace FontaineMazurTheory.Traces.Deficiency

theorem exists_exceptions_of_vector (F : FrobGroup) : ∃ C : ℕ, ∀ {H : Subgroup F.Γ} [H.Normal]
    [H.FiniteIndex] {γ Λ : ℝ}, Nonempty (F.Level H γ) → γ ≤ Λ → ∀ {I : Type} [Fintype I]
    (x : I → F.Γ → ℤ) (N : ℕ) [NeZero N], (∀ i g, ∀ h ∈ H, x i (g * h) = x i g) →
    Fintype.card I * log N ≤ Λ → ∃ exceptions : Finset ℕ, #exceptions ≤ Λ ^ C ∧
    ∀ {q j : ℕ} (ignored : Finset ℕ), q.Prime → 1 ≤ j → weight ignored ≤ (Λ ^ C)⁻¹ →
      (∀ h, ∃ y : I → ZMod N,
        (∀ g, IsConj (F.frob q) g →
          ‖∑ i, x i (h * g ^ j) • (y i).toAddCircle - ((2⁻¹ : ℝ) : UnitAddCircle)‖ ≤ (Λ ^ C)⁻¹) ∧
        ∀ p, F.Good p → p ∉ ignored → (q : ℝ) ^ j / exp 1 ≤ p → p < q ^ j → ∀ g, IsConj (F.frob p) g →
          ‖∑ i, x i (h * g) • (y i).toAddCircle‖ ≤ (Λ ^ C)⁻¹) → q ∈ exceptions := by
  obtain ⟨C, unseen⟩ := F.exists_exceptions
  refine ⟨C, fun {H} _ _ {γ Λ} level le I _ x N _ invariant card => ?_⟩
  have two : 2 ≤ Λ := level.some.two_le.trans le
  have : Fintype (F.Γ ⧸ H) := .ofFinite _
  let _ : DistribMulAction F.Γ (F.Γ ⧸ H → I → ZMod N) :=
    { smul g v a := v (a * g)
      one_smul v := funext fun a => congrArg v (mul_one a)
      mul_smul g g' v := funext fun a => congrArg v (mul_assoc a g g').symm
      smul_zero _ := rfl
      smul_add _ _ _ := rfl }
  let χ : (F.Γ ⧸ H → I → ZMod N) →+ F.Γ ⧸ H → UnitAddCircle :=
    .mk' (fun v a => ∑ i, x i a.out • (v a i).toAddCircle) fun _ _ => by ext; simp [sum_add_distrib]
  obtain ⟨exceptions, few, mem⟩ := unseen (ι := F.Γ ⧸ H) (V := F.Γ ⧸ H → I → ZMod N) level le
    (fun g hg v => funext fun a => congrArg v (by rw [(QuotientGroup.eq_one_iff g).2 hg, mul_one]))
    (by rw [Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Nat.cast_pow, Nat.cast_pow, log_pow, log_pow]; gcongr) χ
  refine ⟨exceptions, few, fun {q j} ignored prime hj light h =>
    mem prime hj le_rfl (mod_cast two) ⟨ignored, light, fun g hg s => ?_⟩⟩
  choose y seen hidden using h
  let u (a : F.Γ ⧸ H) : I → ZMod N := (s (a * (g ^ j : F.Γ)) : ℕ) • y a.out
  have value (k : F.Γ) (a) : χ (k⁻¹ • u) a = (s (a * (k⁻¹ : F.Γ) * (g ^ j : F.Γ)) : ℕ) •
      ∑ i, x i ((a * (k⁻¹ : F.Γ)).out * k) • (y (a * (k⁻¹ : F.Γ)).out i).toAddCircle := by
    rw [smul_sum]
    refine sum_congr rfl fun i _ => ?_
    have same := invariant i a.out (a.out⁻¹ * ((a * (k⁻¹ : F.Γ)).out * k))
      (QuotientGroup.eq.1 (by simp))
    rw [mul_inv_cancel_left] at same
    rw [same, smul_comm, ← map_nsmul]; rfl
  have bit (b : Fin 2) (t : UnitAddCircle) : ‖(b : ℕ) • t‖ ≤ ‖t‖ := by fin_cases b <;> simp
  refine ⟨u, expect_le univ_nonempty fun a _ => ?_, fun p good hp ge lt g' hg' =>
    expect_le univ_nonempty fun a _ => ?_⟩
  · refine le_trans (le_of_eq ?_) ((bit (s a) _).trans (seen (a * ((g ^ j)⁻¹ : F.Γ)).out g hg))
    rw [value, QuotientGroup.mk_inv, inv_mul_cancel_right, smul_sub, ← AddCircle.coe_nsmul,
      nsmul_eq_mul, div_eq_mul_inv, Nat.cast_two]
  · rw [value]
    exact (bit _ _).trans (hidden _ p good hp ge lt g' hg')

theorem norm_coe_le (t : ℝ) : ‖(t : UnitAddCircle)‖ ≤ |t| := QuotientAddGroup.norm_mk_le_norm

theorem exists_toAddCircle_near (N : ℕ) [NeZero N] (y : UnitAddCircle) :
    ∃ k : ZMod N, ‖k.toAddCircle - y‖ ≤ (N : ℝ)⁻¹ := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y
  have pos : (0 : ℝ) < N := mod_cast NeZero.pos N
  refine ⟨(round (N * t) : ℤ), ?_⟩
  rw [ZMod.toAddCircle_intCast, ← AddCircle.coe_sub]
  grw [norm_coe_le, div_sub' pos.ne', abs_div, abs_sub_comm, abs_sub_round, abs_of_pos pos,
    ← one_div]
  gcongr; norm_num

theorem Presents.exists_near {I J T T' : Type} [Fintype I] [Fintype J] {x : I → T' → ℤ} {w : J → T → ℤ}
    {t : T' → T} {ε H : ℝ} (h : Presents x (fun a ν => w a (t ν)) ε) (N : ℕ) [NeZero N]
    (short : ∀ ν, ∑ i, |(x i ν : ℝ)| ≤ H) {f : T → ℂ}
    (mem : f ∈ Submodule.span ℂ (.range fun a t => (w a t : ℂ))) : ∃ y : I → ZMod N, ∀ ν,
      ‖∑ i, x i ν • (y i).toAddCircle - ((f (t ν)).re : UnitAddCircle)‖ ≤ H * (N : ℝ)⁻¹ + ε := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 mem
  obtain ⟨y, hy⟩ := h fun a => ((c a).re : UnitAddCircle)
  choose k hk using fun i => exists_toAddCircle_near N (y i)
  refine ⟨k, fun ν => le_trans (le_of_eq ?_)
    (norm_add_le_of_le (norm_sum_zsmul_le (by positivity) (short ν) hk) (hy ν))⟩
  simp only [smul_sub, sum_sub_distrib, sub_add_sub_cancel, ← AddCircle.coe_zsmul,
    ← QuotientAddGroup.mk_sum]
  congr 3
  simp [mul_comm]

theorem exists_eval_le_pow (P : Polynomial ℕ) :
    ∃ C : ℕ, ∀ Λ : ℝ, 2 ≤ Λ → (P.eval ⌈Λ⌉₊ : ℕ) ≤ Λ ^ C := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    obtain ⟨a, ha⟩ := hP
    obtain ⟨b, hb⟩ := hQ
    refine ⟨a + b + 1, fun Λ two => ?_⟩
    have one : 1 ≤ Λ := by linarith
    grw [Polynomial.eval_add, Nat.cast_add, ha Λ two, hb Λ two, pow_le_pow_right₀ one (a.le_add_right b),
      pow_le_pow_right₀ one (b.le_add_left a), ← mul_two, pow_succ]
    gcongr
  | monomial n a =>
    refine ⟨a + 2 * n, fun Λ two => ?_⟩
    rw [Polynomial.eval_monomial, Nat.cast_mul, Nat.cast_pow, pow_add, pow_mul]
    gcongr
    · grw [← two]; exact_mod_cast a.lt_two_pow_self.le
    · nlinarith [Nat.ceil_lt_add_one (show 0 ≤ Λ by linarith)]

variable {R : Rep}

variable (R) in
theorem exists_exceptions_of_presented : ∃ P : Polynomial ℕ, ∀ {d Λ : ℕ} {V : Submodule ℂ (ℕ × ℕ → ℂ)},
    Presented R d V Λ → ∀ B : ℝ, (P.eval Λ : ℕ) ≤ B → ∃ exceptions : Finset ℕ, #exceptions ≤ B ∧
      ∀ {q j : ℕ} (ignored : Finset ℕ), R.Good q → 1 ≤ j → (q : ℝ) ^ j ≤ exp d →
        weight ignored ≤ B⁻¹ → ∀ f ∈ V, f (q, j) = 2⁻¹ →
        (∀ p, R.Good p → p ∉ ignored → (q : ℝ) ^ j ≤ 3 * p → p ≤ (q : ℝ) ^ j → ‖f (p, 1)‖ ≤ B⁻¹) →
        q ∈ exceptions := by
  obtain ⟨C, unseen⟩ := exists_exceptions_of_vector R.toFrobGroup
  obtain ⟨C', levels⟩ := R.exists_level
  refine ⟨3 * (((2 * .X + C') * (.X + 1) * (2 * C + 1) + 3) ^ 2) ^ C, ?_⟩
  rintro d Λ V ⟨J, _, w, span, -, presented⟩ B hB
  obtain ⟨t, ht⟩ : ∃ t, t = (2 * Λ + C') * (Λ + 1) * (2 * C + 1) + 3 := ⟨_, rfl⟩
  replace hB : 3 * ((t : ℝ) ^ 2) ^ C ≤ B := by simpa [ht] using hB
  have three : 3 ≤ t := by omega
  obtain ⟨s, hs⟩ : ∃ s, s = (2 * C + 1) * t := ⟨_, rfl⟩
  have spos : 0 < s := by rw [hs]; positivity
  have room : Λ * ((Λ * s + s) * 2) + C' * (Λ * s + s) ≤ t ^ 2 :=
    calc _ = (2 * Λ + C') * (Λ + 1) * (2 * C + 1) * t := by rw [hs]; ring
      _ ≤ _ := by rw [sq]; gcongr; omega
  obtain ⟨I, _, x, card, short, invariant, presents⟩ := presented s spos
  obtain ⟨exceptions, few, mem⟩ := unseen (H := jointLevel R (Λ * s)) (Λ := (t : ℝ) ^ 2) (levels (Λ * s))
    (by norm_cast; exact le_trans (le_add_left (by gcongr; exact spos)) room) x (3 ^ (Λ * s + s))
    invariant (by
      have : log (3 : ℕ) ≤ 2 := (log_le_sub_one_of_pos (by simp)).trans (by norm_num)
      grw [Nat.cast_pow, log_pow, this, card]
      norm_cast; omega)
  have fine : exp (-s) ≤ (3 * ((t : ℝ) ^ 2) ^ C)⁻¹ := by
    have : (t : ℝ) ≤ exp t := by linarith [add_one_le_exp t]
    rw [exp_neg, hs, Nat.cast_mul, exp_nat_mul, pow_succ', pow_mul]
    gcongr
    exact le_trans (mod_cast three) this
  have rounding : exp (Λ * s : ℕ) * ((3 ^ (Λ * s + s) : ℕ) : ℝ)⁻¹ ≤ exp (-s) := by
    grw [Nat.cast_pow, Nat.cast_ofNat, ← exp_one_lt_three, exp_one_pow, ← exp_neg, ← exp_add]
    simp
  have Mpos : 0 < ((t : ℝ) ^ 2) ^ C := by positivity
  generalize ((t : ℝ) ^ 2) ^ C = M at *
  have inverse : B⁻¹ ≤ (3 * M)⁻¹ := by gcongr
  have := inv_pos.2 Mpos
  rw [mul_inv] at fine inverse
  refine ⟨exceptions, by linarith, fun {q j} ignored good hj le light f hf half small =>
    mem ignored good.1 hj (by linarith) fun h => ?_⟩
  obtain ⟨y, hy⟩ := (presents h).exists_near (3 ^ (Λ * s + s)) (fun _ => short _) (span hf)
  refine ⟨y, fun g hg => ?_, fun p good' hp ge lt g hg => ?_⟩
  · have := hy ⟨q, j, g, good, le, hg⟩
    simp only [half, show (2⁻¹ : ℂ).re = 2⁻¹ by norm_num] at this
    linarith
  · have le' : p ≤ (q : ℝ) ^ j := mod_cast lt.le
    have near := hy ⟨p, 1, g, good', by simpa using le'.trans le, hg⟩
    simp only [pow_one] at near
    have := ((norm_coe_le _).trans (Complex.abs_re_le_norm _)).trans <| small p good' hp
      (by grw [← exp_one_lt_three]; exact (div_le_iff₀' (exp_pos _)).1 ge) le'
    linarith [(norm_sub_norm_le _ _).trans near]

theorem Tame.predictable {W : Submodule ℂ (ℕ × ℕ → ℂ)} (tame : Tame R W) (one : 1 ∈ W) :
    Predictable R.Good W := by
  obtain ⟨P, unseen⟩ := exists_exceptions_of_presented R
  obtain ⟨Q, presented⟩ := tame
  obtain ⟨C, bound⟩ := exists_eval_le_pow (P.comp Q)
  refine ⟨C + 3, fun Λ two => ?_⟩
  obtain ⟨exceptions, few, mem⟩ := unseen (presented ⌈Λ⌉₊) (Λ ^ C) (by simpa using bound Λ two)
  have more : Λ ^ C ≤ Λ ^ (C + 3) := pow_le_pow_right₀ (by linarith) (by omega)
  refine ⟨exceptions, few.trans more, fun {q j d f A} ignored good hq hj le hf hd hA card small => ?_⟩
  by_contra! large
  have pos : 0 < ‖f (q, j)‖ := lt_of_le_of_lt (by positivity) large
  have Xpos : (0 : ℝ) < (q : ℝ) ^ j := by have := good.1.pos; positivity
  refine hq (mem (ignored.filter fun p : ℕ => (q : ℝ) ^ j ≤ 3 * p ∧ p ≤ (q : ℝ) ^ j) good hj
    (by grw [le, ← Nat.le_ceil]) ?_ ((2 * f (q, j))⁻¹ • f)
    (Submodule.smul_mem _ _ (mem_pow_of_le one hf (mod_cast hd.trans (Nat.le_ceil Λ)))) ?_
    fun p good' hp ge le' => ?_)
  · refine (sum_le_card_nsmul _ _ (Λ ^ 3 / q ^ j) fun p hp => ?_).trans ?_
    · obtain ⟨-, ge, le'⟩ := mem_filter.1 hp
      have ppos : (0 : ℝ) < p := by linarith
      grw [div_le_div_iff₀ ppos Xpos, (log_le_iff_le_exp ppos).2 (le'.trans le), ge,
        show 3 ≤ Λ ^ 2 by nlinarith]
      exact le_of_eq (by ring)
    · grw [nsmul_eq_mul, card_filter_le]
      rw [← mul_div_assoc, ← one_div, div_le_div_iff₀ Xpos (by positivity)]
      linear_combination card
  · have := norm_pos_iff.1 pos
    simp only [Pi.smul_apply, smul_eq_mul]; field_simp
  · have := small p good' (fun h => hp (mem_filter.2 ⟨h, ge, le'⟩)) ge le'
    grw [Pi.smul_apply, norm_smul, norm_inv, norm_mul, Complex.norm_two, this]
    rw [inv_mul_le_iff₀ (by positivity), le_mul_inv_iff₀ (by positivity)]
    nlinarith

end FontaineMazurTheory.Traces.Deficiency
