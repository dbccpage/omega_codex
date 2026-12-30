import Gln.GaussianModel.RankTwo.Automorphic.Shimura.ThetaSquare
import Gln.GaussianModel.RankTwo.Automorphic.Shimura.Local.GaussWigner

noncomputable section
namespace Automorphic.Shimura
open NumberField GaussianFoundations.Ideles RankTwoForms.Statement Tate ComplexConjugate
open scoped Classical Matrix
variable {F : Type} [Field F] [NumberField F] {v : Place F} {X : Tensor F}
open Matrix.GeneralLinearGroup (map)
open Local
attribute [-simp] Valued.toNormedField.norm_le_iff Valued.toNormedField.norm_le_one_iff Valued.toNormedField.norm_lt_iff
  Valued.toNormedField.one_lt_norm_iff IdeleGroup.val_ofAdicCompletion_apply

def Tensor.piece (X : Tensor F) (v : Place F) (n : ℕ) (x : v.adicCompletion F) : Tensor F := X.act (adeleAt v x) (primeIdele v ^ n)

def Tensor.kernel (X : Tensor F) (v : Place F) (n m : ℕ) (g : GA F) : ℂ :=
  ∑ x ∈ digits v n, ∑ y ∈ digits v m, (X.piece v n x).density (X.piece v m y) g

def Tensor.gram (X : Tensor F) (v : Place F) (n m : ℕ) : ℂ :=
  (√(pnorm v : ℝ) : ℂ)⁻¹ ^ (3 * (n + m)) * ∑ x ∈ digits v n, ∑ y ∈ digits v m, (X.piece v n x).pair (X.piece v m y)

def Tensor.vertex (X : Tensor F) (x : v.adicCompletion F) (t : (v.adicCompletion F)ˣ) : Tensor F := X.act (adeleAt v x) (atFin v t)

variable {x x' z z' : v.adicCompletion F} {t t' s s' : (v.adicCompletion F)ˣ}

theorem Tensor.piece_eq (n) : X.piece v n x = X.vertex x (unif v ^ n) := by rw [vertex, map_pow, atFin_unif, piece]

theorem Tensor.vertex_vertex : (X.vertex z s).vertex x t = X.vertex (x + t.1 ^ 2 * z) (t * s) := by
  simp [vertex, act_act, mul_adeleAt, adeleAt_add]

theorem Tensor.pair_vertex : (X.vertex (x + t.1 ^ 2 * z) (t * s)).pair (X.vertex (x + t.1 ^ 2 * z') (t * s')) =
    (inorm (atFin v t) : ℂ)⁻¹ * (X.vertex z s).pair (X.vertex z' s') := by
  simp only [← vertex_vertex]; exact pair_act ..

variable (h : Fit v X)
include h

theorem Fit.exists_moves : ∃ 𝔫 : Ideal (𝓞 F), 𝔫 ≠ ⊥ ∧ ∀ k, Away v 𝔫 k → (map (ev v) k).det = 1 → ∀ {x t z s}, Moves (map (ev v) k) x t z s →
    ∀ g, (X.vertex x t).φ (g * k) = (X.vertex z s).φ g := by
  obtain ⟨𝔫, n, i⟩ := h.level
  refine ⟨𝔫, by rintro rfl; simp at n, fun k a d x t z s m g => ?_⟩
  have A (x t) : map arch (borelGL (adeleAt v x) (atFin v t)) = 1 := by ext1; ext1 i j; fin_cases i <;> fin_cases j <;> simp [← map_inv]
  have B (x t) : map (ev v) (borelGL (adeleAt v x) (atFin v t)) = borelGL x t := by ext1; ext1 i j; fin_cases i <;> fin_cases j <;> simp [← map_inv]
  have C {w} (e : w ≠ v) (x t) : map (ev w) (borelGL (adeleAt v x) (atFin v t)) = 1 := by ext1; ext1 i j; fin_cases i <;> fin_cases j <;> simp [e, ← map_inv]
  suffices (borelGL (adeleAt v z) (atFin v s))⁻¹ * (k * borelGL (adeleAt v x) (atFin v t)) ∈ congruence 𝔫 by
    simpa [Tensor.vertex, mul_assoc] using congr($(i _ this) (g * borelGL (adeleAt v z) (atFin v s)))
  refine mem_congruence.2 ⟨by simp [A, a.1], fun w => ?_⟩
  obtain rfl | e := eq_or_ne w v
  · obtain ⟨κ, b, c⟩ := m.exists d
    simpa [B, c, localLevel_eq_top (absAt_eq_one n)]
  · simpa [C e] using a.2 w e

theorem Fit.exists_density : ∃ 𝔫 : Ideal (𝓞 F), 𝔫 ≠ ⊥ ∧ v.asIdeal ∣ 𝔫 ∧ ∀ k, Away v 𝔫 k → (map (ev v) k).det = 1 → ∀ {x t z s x' t' z' s'},
    Moves (map (ev v) k) x t z s → Moves (map (ev v) k) x' t' z' s' → ‖z' - z - (x' - x)‖ ≤ (pnorm v : ℝ)⁻¹ * ‖x' - x‖ →
    ‖t.1 - s‖ ^ 2 ≤ ‖x' - x‖ → ‖t'.1 - s'‖ ^ 2 ≤ ‖x' - x‖ →
      ∀ g, (X.vertex x t).density (X.vertex x' t') (g * k) = (X.vertex z s).density (X.vertex z' s') g := by
  obtain ⟨𝔪, m, A⟩ := h.exists_moves
  obtain ⟨𝔫, n, B⟩ := exists_away v X
  have ne : 𝔪 * 𝔫 * v.asIdeal ≠ ⊥ := mul_ne_zero (mul_ne_zero m n) v.ne_bot
  refine ⟨_, ne, dvd_mul_left .., fun k a d x t z s x' t' z' s' p p' l b b' g => ?_⟩
  have mono {𝔞} (e : 𝔞 ∣ 𝔪 * 𝔫) : Away v 𝔞 k :=
    ⟨a.1, fun w c => localLevel_mono ((absAt_le_pow ne).2 ((pow_multiplicity_dvd ..).trans (e.mul_right _))) (a.2 w c)⟩
  rw [Tensor.density, A k (mono (dvd_mul_right ..)) d p, A k (mono (dvd_mul_right ..)) d p']
  refine congrArg _ (tsum_congr fun y => ?_)
  rw [vec_mul]
  exact Slides.unique h.unramified (by rw [show (4 : v.adicCompletion F) - -4 = 2 ^ 3 by norm_num, norm_pow, h.odd, one_pow])
    (((fixes_chirp h x t).left _).comp p d) (((fixes_chirp h x' t').right _).comp p' d) ((fixes_chirp h z s).left _) ((fixes_chirp h z' s').right _)
    (fun y o => (B _ _ _ _ y k o (mono (dvd_mul_left ..))).trans (wigner_congr h o l b b')) _

theorem Fit.piece_congr {n} (l : ‖x - z‖ ≤ (pnorm v : ℝ)⁻¹ ^ (2 * n)) : X.piece v n x = X.piece v n z := by
  have {u : v.adicCompletion F} (l : ‖u‖ ≤ 1) : X.vertex u 1 = X := by
    obtain ⟨𝔫, n, i⟩ := h.level
    ext1
    · simpa [Tensor.vertex, borelGL, ↓localGL_upper] using i _ (localGL_mem (upper_mem_localLevel (l.trans (absAt_eq_one n).ge)))
    ext1 ξ
    obtain b | b := lt_or_ge 1 ‖ev v ξ‖
    · simp [Tensor.vertex, chirp, h.support _ b]
    have : psi (adeleAt v u * ξ ^ 2) = 1 := by
      rw [mul_comm, mul_adeleAt, psi_adeleAt]; grw [norm_mul, map_pow, norm_pow, l, b]; simp
    simp [Tensor.vertex, chirp, AddChar.map_neg_eq_inv, this]
  have p := pnorm_pos v
  conv_rhs => rw [← this (u := (x - z) / (unif v ^ n).1 ^ 2) (by grw [norm_div, l]; simp [pow_mul', p.ne'])]
  simp [Tensor.piece_eq, Tensor.vertex_vertex, mul_div_cancel₀]

theorem Fit.kernel_right : ∃ 𝔫 : Ideal (𝓞 F), 𝔫 ≠ ⊥ ∧ ∀ n m g, ∀ k ∈ congruence 𝔫, k.det = 1 → X.kernel v n m (g * k) = X.kernel v n m g := by
  obtain ⟨𝔫, ne, dvd, H⟩ := h.exists_density
  refine ⟨𝔫, ne, fun n m g k c d => ?_⟩
  rw [mem_congruence] at c
  replace d : (map (ev v) k).det = 1 := by rw [Matrix.GeneralLinearGroup.map_det, d, map_one]
  replace H := @H k ⟨c.1, fun w _ => c.2 w⟩ d
  replace c (i j) := ((mem_localLevel.1 (c.2 v)).1 i j).trans ((absAt_le_pow ne (n := 1)).2 (by simpa))
  generalize map (ev v) k = κ at *
  have q := inv_lt_one_of_one_lt₀ (one_lt_pnorm' v)
  rw [pow_one] at c
  have le (i j) := norm_entry_sub_one.1 ((c i j).trans q.le)
  let j (x) := κ.1 1 0 * x + κ.1 1 1
  let σ (x) := (κ.1 0 0 * x + κ.1 0 1) / j x
  have near {x n} (a : x ∈ digits v n) : ‖j x - 1‖ ≤ (pnorm v : ℝ)⁻¹ := by
    rw [add_sub_assoc]; exact add_le (by grw [norm_mul, digit_le a]; simpa using c 1 0) (by simpa using c 1 1)
  have unit {x n} (a : x ∈ digits v n) : ‖j x‖ = 1 := (norm_eq_of_near ((near a).trans_lt (by simpa))).trans norm_one
  have sub {x y n m} (a : x ∈ digits v n) (b : y ∈ digits v m) : σ x - σ y = (x - y) / (j x * j y) := by
    have := coe_det_two κ
    rw [d, Units.val_one] at this
    rw [div_sub_div _ _ (norm_pos_iff.1 (unit a ▸ one_pos)) (norm_pos_iff.1 (unit b ▸ one_pos))]
    congr 1; linear_combination (y - x) * this
  have sum (n) (f : Tensor F → ℂ) : ∑ x ∈ digits v n, f (X.piece v n (σ x)) = ∑ x ∈ digits v n, f (X.piece v n x) :=
    sum_eq_digits (f := fun x => f (X.piece v n x)) rfl
      (fun x a => by rw [norm_div, unit a, div_one]; exact add_le (by grw [norm_mul, le, digit_le a, one_mul]) (le ..))
      (fun x a y b l => digit_sep a b (by simpa [sub a b, unit a, unit b] using l)) fun x y l => by rw [h.piece_congr l]
  have moves {x n} (a : x ∈ digits v n) : Moves κ x (unif v ^ n) (σ x) (unif v ^ n) :=
    ⟨div_mul_cancel₀ _ (norm_pos_iff.1 (unit a ▸ one_pos)), by rw [norm_mul, unit a, mul_one], by
      simp only [norm_mul, Units.val_pow_eq_pow_val, norm_pow, norm_unif]; grw [le, q, q]; simp⟩
  refine (Finset.sum_congr rfl fun x a => (Finset.sum_congr rfl fun y b => ?_).trans (sum m fun Y => (X.piece v n (σ x)).density Y g)).trans
    (sum n fun Y => ∑ y ∈ digits v m, Y.density (X.piece v m y) g)
  simp only [Tensor.piece_eq]
  refine H (moves a) (moves b) ?_ (by simp) (by simp) g
  rw [sub b a, div_sub' (norm_pos_iff.1 (by simp [unit a, unit b])), ← one_sub_mul]
  simp only [norm_div, norm_mul, unit a, unit b, mul_one, div_one]
  gcongr
  rw [norm_sub_rev, ← sub_add_sub_cancel _ (j y), ← mul_sub_one]
  exact add_le (by grw [norm_mul, unit b, near a, one_mul]) (near b)

theorem Fit.pair_slide (e : t * t' = s * s') (l : ‖z - z' - (x - x')‖ ≤ (pnorm v : ℝ)⁻¹ * ‖x - x'‖)
    (b : ∀ r ∈ [t, s, t', s'], ‖r.1‖ ^ 2 ≤ ‖x - x'‖) : (X.vertex x t).pair (X.vertex x' t') = (X.vertex z s).pair (X.vertex z' s') := by
  have (x x' : v.adicCompletion F) (t t') : (X.vertex x t).pair (X.vertex x' t') = (X.vertex (x - x') t).pair (X.vertex 0 t') := by
    simpa using X.pair_vertex (x := x') (t := 1) (z := x - x') (z' := 0) (s := t) (s' := t')
  rw [this x, this z]
  generalize x - x' = c, z - z' = d at *
  simp only [List.forall_mem_cons] at b
  obtain ⟨b₁, b₂, b₃, b₄, -⟩ := b
  have pos : 0 < ‖c‖ := (pow_pos t.norm_pos 2).trans_le b₁
  have n := norm_eq_of_near (l.trans_lt (mul_lt_of_lt_one_left pos (inv_lt_one_of_one_lt₀ (one_lt_pnorm' v))))
  have c₀ := norm_pos_iff.1 pos
  have d₀ := norm_pos_iff.1 (n ▸ pos)
  have A {a b : v.adicCompletion F} (p : ‖a‖ ^ 2 ≤ ‖c‖) (q : ‖b‖ ^ 2 ≤ ‖c‖) : ‖a ^ 2 / d - b ^ 2 / c‖ ≤ 1 :=
    sub_le (by simpa [n, div_le_one pos]) (by simpa [div_le_one pos])
  have B {a b : v.adicCompletion F} (p : ‖a‖ ^ 2 ≤ ‖c‖) (q : ‖b‖ ^ 2 ≤ ‖c‖) : ‖a - b‖ ^ 2 ≤ ‖0 - c‖ := by
    rw [zero_sub, norm_neg]; obtain l | l := le_max_iff.1 (norm_sub_le_max a b) <;> grw [l] <;> assumption
  obtain ⟨𝔫, -, -, H⟩ := h.exists_density
  let κ := diagonalGL (t / s) (s / t) * lowerGL ((t.1 / s) ^ 2 / d - 1 / c)
  have det : κ.det = 1 := by simp [κ]
  rw [← Tensor.integral_density_mul (h := localGL v κ) _ _ (GA.det_eq_one (by simp) fun w => by obtain rfl | e := eq_or_ne w v; simpa; simp [e])]
  replace e : s'.1 = t * t' / s := by rw [← Units.val_mul, e]; simp
  refine MeasureTheory.integral_congr_ae (.of_forall (H _ ⟨by simp, fun w e => by simp [e]⟩ (by simpa) ⟨?_, ?_, ?_⟩ ⟨by simp [κ], ?_, ?_⟩
    (by simpa [neg_add_eq_sub, norm_sub_rev] using l) (B b₁ b₂) (B b₃ b₄)))
  · simp [κ]; field_simp; ring
  · trans ‖t * c / d‖
    · congr 1; simp [κ]; field_simp; ring
    · simp [n, c₀]
  · convert A b₁ b₂ using 2; simp [κ]; field_simp
  · congr 1; simp [κ, e]; field_simp
  · convert A b₄ b₃ using 2; simp [κ, e]; field_simp

theorem Fit.sum_succ (n) (f : Tensor F → ℂ) : ∑ x ∈ digits v (n + 1), f (X.piece v (n + 1) x) =
    ∑ r ∈ digits v 1, ∑ x ∈ digits v n, f (X.piece v (n + 1) (r + (unif v).1 ^ 2 * x)) := by
  have q := (inv_lt_one_of_one_lt₀ (one_lt_pnorm' v)).le
  have small {x} (m : x ∈ digits v n) : ‖(unif v).1 ^ 2 * x‖ ≤ (pnorm v : ℝ)⁻¹ ^ 2 := by grw [norm_mul, digit_le m]; simp
  rw [← Finset.sum_product']
  refine (sum_eq_digits (f := fun x => f (X.piece v (n + 1) x)) (by simp [card_digits]; ring) (fun x m => ?_) (fun x a y b l => ?_)
    fun x y l => by rw [h.piece_congr l]).symm <;> rw [Finset.mem_product] at *
  · exact add_le (digit_le m.1) (by grw [small m.2, q, one_pow])
  have : x.1 = y.1 := digit_sep a.1 b.1 <| by
    convert sub_le (l.trans ((strictAnti_inv_pnorm v).antitone (by omega))) (sub_le (small a.2) (small b.2)) using 2; ring
  refine Prod.ext this (digit_sep a.2 b.2 (le_of_mul_le_mul_left ?_ (pow_pos (inv_pos.2 (pnorm_pos v)) 2)))
  rwa [this, add_sub_add_left_eq_sub, ← mul_sub, norm_mul, norm_pow, norm_unif, mul_add_one, add_comm, pow_add] at l

theorem Fit.gram_succ (n m) : X.gram v (n + 1) (m + 1) = X.gram v n m + (√(pnorm v : ℝ) : ℂ)⁻¹ ^ (3 * (n + m + 2)) *
    ∑ r ∈ digits v 1, ∑ r' ∈ (digits v 1).erase r, (pnorm v : ℂ) ^ (2 * (n + m)) * (X.piece v (n + m + 1) r).pair (X.piece v 1 r') := by
  have p := pnorm_pos v
  have (r) (a : r ∈ digits v 1) : ∑ x ∈ digits v n, ∑ y ∈ digits v (m + 1), (X.piece v (n + 1) (r + (unif v).1 ^ 2 * x)).pair (X.piece v (m + 1) y) =
      pnorm v * ∑ x ∈ digits v n, ∑ y ∈ digits v m, (X.piece v n x).pair (X.piece v m y) +
        ∑ r' ∈ (digits v 1).erase r, (pnorm v : ℂ) ^ (2 * (n + m)) * (X.piece v (n + m + 1) r).pair (X.piece v 1 r') := by
    simp only [h.sum_succ m (Tensor.pair _)]
    rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ a]
    congr 1
    · simp [Tensor.piece_eq, pow_succ' (unif v), Tensor.pair_vertex, atFin_unif, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r' b => ?_
    rw [Finset.mem_erase] at b
    have far : (pnorm v : ℝ)⁻¹ ≤ ‖r - r'‖ := not_lt.1 fun l => b.1.symm <| digit_sep a b.2 <| by
      have := norm_lt_one_iff (y := (r - r') / (unif v).1)
      rw [norm_div, norm_unif, div_lt_one (by positivity), div_le_iff₀ (by positivity), ← sq] at this
      exact this.1 l
    trans ∑ _ ∈ digits v n, ∑ _ ∈ digits v m, (X.piece v (n + m + 1) r).pair (X.piece v 1 r')
    swap; simp [card_digits]; ring
    refine Finset.sum_congr rfl fun x i => Finset.sum_congr rfl fun y j => ?_
    simp only [Tensor.piece_eq]
    have (k : ℕ) : ‖(unif v ^ (k + 1)).1‖ ^ 2 ≤ ‖r - r'‖ := by
      rw [Units.val_pow_eq_pow_val, norm_pow, norm_unif, ← pow_mul]
      exact ((strictAnti_inv_pnorm v).antitone (show 1 ≤ _ by omega)).trans (by simpa)
    refine (h.pair_slide (by group) ?_ (by simp only [List.forall_mem_cons]; exact ⟨this _, this _, this 0, this _, by simp⟩)).symm
    grw [add_sub_add_comm, add_sub_cancel_left, ← mul_sub, norm_mul, sub_le (digit_le i) (digit_le j), ← far]
    simp [sq]
  rw [Tensor.gram, h.sum_succ n fun Y => ∑ y ∈ digits v (m + 1), Y.pair (X.piece v (m + 1) y), Finset.sum_congr rfl this, Finset.sum_add_distrib,
    mul_add (_ ^ _), Tensor.gram, add_add_add_comm n]
  congr 1
  simp only [Finset.sum_const, card_digits, nsmul_eq_mul, ← mul_assoc, Nat.cast_pow]
  congr 1
  have : (√(pnorm v : ℝ) : ℂ) ≠ 0 := mod_cast (Real.sqrt_pos.2 p).ne'
  rw [show (pnorm v : ℂ) = (√(pnorm v : ℝ) : ℂ) ^ 2 from mod_cast (Real.sq_sqrt p.le).symm, inv_pow, inv_pow]
  field_simp; ring

theorem Fit.gram_wave_equation (n m) : X.gram v (n + 2) (m + 1) + X.gram v n (m + 1) = X.gram v (n + 1) (m + 2) + X.gram v (n + 1) m := by
  rw [h.gram_succ (n + 1) m, h.gram_succ n (m + 1), add_right_comm n 1 m, ← add_assoc n m]; ring

end Automorphic.Shimura
