import Gln.Reciprocity.FontaineMazur.Character.Constituents.Count
import Gln.Reciprocity.FontaineMazur.Boxes.Basic
import Gln.Reciprocity.FontaineMazur.Boxes.Tight.Main
import Gln.Reciprocity.FontaineMazur.Boxes.Reading.Basic

noncomputable section

open Real Filter NumberField CatZeroCone EuclideanCone FontaineMazurTheory.Traces FontaineMazurTheory.Traces.Poles FontaineMazurTheory.Boxes
open scoped RealInnerProductSpace BigOperators

namespace FontaineMazurTheory.Character

variable {Γ : Type} [Group Γ] {B : Base} {W : FrobeniusSetting Γ} {L : AdicRep Γ B} {R : L.Reader}

theorem le_inner_box {e : L.M} (he : R.IsIntegralVector W e) : ∃ C : ℕ, ∀ (S : W.Stage) {t m N : ℕ} [NeZero N] {X : ℝ},
    C < X → N * (exp 1 * X) ^ C ≤ 2 ^ m → ∀ {ι : Type} [DecidableEq ι] [Finite ι] (i : ι) (γ : Γ), -(C : ℝ) ≤
      ⟪S.noise (kept i fun s : Fin N => .addRight (s.1 • Submodule.Quotient.mk (L.ρ γ⁻¹ e) : L.Reg (t + m))),
        S.sum (R.box S t (t + m) 1 X γ) 0⟫ := by
  obtain ⟨D, hD⟩ := he
  obtain ⟨K, hK⟩ := R.exists_weight_le
  obtain ⟨C, large, bad, error⟩ := ((eventually_ge_atTop D).and ((eventually_ge_atTop (W.bad.sup id)).and
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop (4 * (K * (B.modulus 1 ^ 2 / 2)))))).exists
  refine ⟨C, fun S t m N _ X hX short ι _ _ i γ => ?_⟩
  have pos : 0 < X := C.cast_nonneg.trans_lt hX
  have four : weight (window 1 X) ≤ 4 := Primes.sum_weight_le_four pos fun p hp =>
    Primes.mem_between.2 ((mem_window.1 hp).imp_right (.imp_right le_of_lt))
  refine le_trans ?_ ((R.isBarycentre_box S t (t + m) one_pos pos γ).sum_zero.test (S.noise_heightLE_infoSubWhole _))
  refine le_trans ?_ (S.le_integral (c := -(K * (B.modulus 1 ^ 2 / 2))) fun p hp v => ?_)
  · rw [mul_neg, neg_le_neg_iff]
    grw [four, error]
  obtain ⟨prime, ge, lt⟩ := mem_window.1 hp
  obtain ⟨a, value, small⟩ := hD (S.isFrob prime (fun mem => (hX.trans_le ge).not_ge
    (mod_cast (Finset.le_sup (f := id) mem).trans bad)) v) γ⁻¹
  generalize γ⁻¹ * S.frob v = g at value
  have fills := R.fills (Nat.le_add_right t m) g
  let ψ (s : Fin N) : L.Reg (t + m) := s.1 • Submodule.Quotient.mk (L.ρ γ⁻¹ e)
  have key := S.le_inner_noise_reading (ε := 1) fills.comp_fst
    (fills.add_snd fun s : ι → Fin N => B.read (t + m) (R.form g) (ψ (s i))) (isFrame_kept i fun s => .addRight (ψ s)).left
    (fun x y eq => by simp only [← map_add]; exact congrArg (fun z => B.read (t + m) (R.form g) z.1) eq) fun x => by
      simp only [ψ]
      rw [sub_add_cancel_left, B.len_neg, map_nsmul, B.read_mk, ← value, ← map_nsmul, ← map_nsmul, B.frac_algebraMap]
      refine (B.len_toTorus_le ..).trans ?_
      rw [mul_comm, div_mul_eq_mul_div]
      refine (B.norm_mul_div_le _ (Nat.le_add_right t m)).trans (div_le_one_of_le₀ ?_ (by positivity))
      rw [map_nsmul, Nat.add_sub_cancel_left]
      grw [norm_nsmul_le, small, pow_le_pow_right₀ (mod_cast prime.pos) large, lt, (x.2 i).2, short]
  rw [S.reading_comp_fst fills] at key
  rw [AdicRep.Reader.mark, ← EuclideanCone.smul_zero (R.weight g), ← S.smul_sum, EuclideanCone.inner_smul_right]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left key (R.weight g).2)
  rw [mul_neg, neg_le_neg_iff]
  gcongr
  exact_mod_cast hK g

theorem eventually_mul_rpow_le (C : ℝ) (T : ℕ) {θ ε : ℝ} (hθ : θ < 1) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, C * ((T * k : ℕ) : ℝ) ^ θ ≤ ε * k := by
  filter_upwards [(((tendsto_rpow_neg_atTop (sub_pos.2 hθ)).comp tendsto_natCast_atTop_atTop).const_mul
    (C * T ^ θ)).eventually_le_const (u := ε) (by simpa), eventually_gt_atTop 0] with k hk pos
  rwa [Function.comp, neg_sub, rpow_sub_one (by positivity), ← mul_div_assoc, div_le_iff₀ (by positivity), mul_assoc,
    ← mul_rpow T.cast_nonneg k.cast_nonneg, ← Nat.cast_mul] at hk

theorem eventually_box (integral : R.IsIntegral W) (balanced : R.IsBalanced) {c T : ℕ} (pos : 0 < T) (le : c ≤ T) :
    ∃ A > 0, ∀ {a ε : ℝ}, 0 < a → 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ S : W.Stage, S.level ≤ L.kernel (T * k + c * k) →
      let Y := R.box S (T * k) (T * k + c * k) 1
      dist (S.whole _) (Y (k ^ A) 1) ^ 2 ≤ (L.rank * B.unit * c + 1) * k ∧ S.HeightLE (Y (k ^ A) 1) (ε * (k * a) * k ^ A) ∧
        ∀ {q : ℕ}, q.Prime → q ∉ W.bad → ∀ j : ℕ,
          𝔼 v : S.Place q, (S.atDepth v (k ^ A)).dis (Y (k ^ A) 1) (Y (q ^ j * k ^ A) (S.frob v ^ j)) ≤ ε * √(k * a) := by
  obtain ⟨C, tight⟩ := balanced.box_tight integral
  obtain ⟨C', congruent⟩ := balanced.box_congruent integral 1
  refine ⟨2 * (C + C' + 1), by omega, fun {a ε} ha hε => ?_⟩
  filter_upwards [eventually_ge_atTop (4 * T), tendsto_natCast_atTop_atTop.eventually_ge_atTop (4 * C : ℝ),
    eventually_mul_rpow_le C T (θ := 3 / 4) (by norm_num) one_half_pos,
    eventually_mul_rpow_le C T (θ := 7 / 8) (by norm_num) (mul_pos hε ha),
    eventually_mul_rpow_le C' T (θ := 19 / 20) (by norm_num) (mul_pos (pow_pos hε 2) ha)] with k large hC h₁ h₂ h₃ S level
  have hk : 0 < k := by omega
  have one : 1 ≤ T * k := Nat.mul_pos pos hk
  have big {n D : ℕ} (hn : n ≤ T * k + c * k) (hD : D ≤ C + C' + 1) : (2 * n : ℝ) ^ D ≤ k ^ (2 * (C + C' + 1)) := by
    rw [pow_mul]
    exact_mod_cast (Nat.pow_le_pow_left (by nlinarith) D).trans (Nat.pow_le_pow_right (pow_pos hk 2) hD)
  obtain ⟨-, norm, mass, height⟩ := tight S level one le_self_add one_pos (big le_rfl (by omega)) 1
  refine ⟨?_, S.height_mono height (by grw [h₂]; linarith), fun {q} prime good j => ?_⟩
  · rw [EuclideanCone.dist_sq_eq, S.norm_whole_sq, L.log_card_reg, S.whole_inner]
    push_cast at *
    linarith [(abs_le.1 norm).2, (abs_le.1 mass).1]
  have h := congruent S level one le_self_add (by rw [pow_one]; nlinarith) one_pos (big le_self_add (by omega))
    (δ := k ^ (2 * (C + C' + 1))) (by positivity)
    (by rw [one_mul, pow_one]; exact le_mul_of_one_le_left (by positivity) (mod_cast by omega)) prime good j fun _ => 1
  simp only [mul_one] at h
  refine le_of_sq_le_sq ?_ (by positivity)
  have jensen (f : S.Place q → ℝ) : (𝔼 v, f v) ^ 2 ≤ 𝔼 v, f v ^ 2 := by
    simpa using Finset.expect_mul_sq_le_sq_mul_sq Finset.univ f fun _ => 1
  refine ((jensen _).trans ((Finset.expect_le_expect fun v _ => le_add_of_nonneg_right (sq_nonneg _)).trans h)).trans ?_
  rw [mul_pow, sq_sqrt (by positivity)]
  linarith

end FontaineMazurTheory.Character
