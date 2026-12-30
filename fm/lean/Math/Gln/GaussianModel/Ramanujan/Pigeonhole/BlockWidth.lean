import Gln.GaussianModel.Ramanujan.Pigeonhole.Width

noncomputable section
namespace RamanujanBound.Pigeon
open GaussianFoundations Finset Function
open scoped BigOperators

section
variable {I μ : Type} [Fintype I] [DecidableEq I] [Fintype μ] [DecidableEq μ]

def signSum (B : Finset I) (e : I → Bool) : ℝ := ∑ l ∈ B, if e l then 1 else -1

def flipOn (B : Finset I) (e : I → Bool) (l : I) : Bool := if l ∈ B then !e l else e l

theorem expect_flipOn (B : Finset I) (f : (I → Bool) → ℝ) : 𝔼 e, f (flipOn B e) = 𝔼 e, f e :=
  Fintype.expect_bijective _ (Involutive.bijective fun e => by ext l; by_cases h : l ∈ B <;> simp [flipOn, h]) _ _ fun _ => rfl

theorem expect_neg_signSum {B C : Finset I} (d : Disjoint B C) (f : ℝ → ℝ → ℝ) :
    𝔼 e, f (-signSum B e) (signSum C e) = 𝔼 e, f (signSum B e) (signSum C e) := by
  rw [← expect_flipOn B]; simp only [signSum, ← sum_neg_distrib]
  congr! 3 with e _ l m l m
  · grind [flipOn]
  · simp [flipOn, disjoint_right.1 d m]

theorem signSum_moments (B : Finset I) : 𝔼 e, signSum B e ^ 2 = #B ∧ 𝔼 e, signSum B e ^ 4 ≤ 3 * #B ^ 2 := by
  induction B using Finset.induction with
  | empty => simp [signSum]
  | insert a B n ih =>
    have s (e) : signSum (insert a B) e = signSum {a} e + signSum B e := by simp only [signSum, sum_insert n, sum_singleton]
    have q (e) : signSum {a} e = 1 ∨ signSum {a} e = -1 := by simp only [signSum, sum_singleton]; split <;> simp
    have h (k : ℕ) : 2 * 𝔼 e, signSum (insert a B) e ^ k = 𝔼 e, ((1 + signSum B e) ^ k + (-1 + signSum B e) ^ k) := by
      simp only [two_mul, s]
      nth_rw 2 [← expect_neg_signSum (by simpa) fun x y => (x + y) ^ k]
      rw [← expect_add_distrib]
      exact expect_congr rfl fun e _ => by obtain h | h := q e <;> simp [h, add_comm]
    have h2 := h 2; have h4 := h 4
    simp only [show ∀ x : ℝ, (1 + x) ^ 2 + (-1 + x) ^ 2 = 2 * x ^ 2 + 2 by intro; ring,
      show ∀ x : ℝ, (1 + x) ^ 4 + (-1 + x) ^ 4 = 2 * x ^ 4 + 12 * x ^ 2 + 2 by intro; ring, expect_add_distrib, ← mul_expect,
      Fintype.expect_const] at h2 h4
    rw [card_insert_of_notMem n]; push_cast; constructor <;> linarith

theorem expect_blocks_sq (p : I → μ) {φ : ℝ → ℝ} (odd : ∀ x, φ (-x) = -φ x) {c : ℝ}
    (h : ∀ k, 𝔼 e, φ (signSum {l | p l = k} e) ^ 2 ≤ c * #{l | p l = k}) : 𝔼 e, (∑ k, φ (signSum {l | p l = k} e)) ^ 2 ≤ c * Fintype.card I := by
  rw [← card_univ, card_eq_sum_card_fiberwise (f := p) (t := univ) (by simp), Nat.cast_sum, mul_sum]
  simp only [sq, sum_mul_sum, expect_sum_comm] at h ⊢
  refine sum_le_sum fun k _ => (Fintype.sum_eq_single k fun k' n => ?_).trans_le (h k)
  have := expect_neg_signSum (B := {l | p l = k}) (C := {l | p l = k'}) (disjoint_filter.2 (by grind)) fun x y => φ x * φ y
  simp only [odd, neg_mul, expect_neg_distrib] at this; linarith

end

def clip (τ x : ℝ) : ℝ := max (-τ) (min τ x)

theorem sub_clip_sq_le {τ : ℝ} (h : 0 < τ) (x : ℝ) : (x - clip τ x) ^ 2 ≤ x ^ 4 / (16 * τ ^ 2) := by
  have a : |x| - τ ≤ x ^ 2 / (4 * τ) := by rw [le_div_iff₀ (by positivity)]; linarith [sq_nonneg (|x| - 2 * τ), sq_abs x]
  have b : |x - clip τ x| ≤ max (|x| - τ) 0 := by grind [clip]
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) (b.trans (max_le a (by positivity))) 2).trans_eq (by ring)

theorem expect_sqrt_le {Ω : Type} [Fintype Ω] [Nonempty Ω] {f : Ω → ℝ} {c : ℝ} (p : ∀ ω, 0 ≤ f ω) (c0 : 0 ≤ c) (h : 𝔼 ω, f ω ≤ c ^ 2) :
    𝔼 ω, √(f ω) ≤ c := le_of_sq_le_sq (le_trans (by simpa [p] using expect_mul_sq_le_sq_mul_sq univ (fun ω => √(f ω)) 1) h) c0

variable {L : Lin} [Ranked L] {K : ℝ} {n b : ℕ} {κ A : Type} [Fintype κ] [Nonempty κ] [Fintype A]

theorem _root_.RamanujanBound.HardFlag.exists_block (H : HardFlag L K n) (k0 : 0 < K) {y : GaussianFoundations.Flag (L.Sub (κ × H.α))}
    (near : normalisedDist (rep κ H.ν) y ≤ 1 / (8 * K)) (b0 : 0 < b) (bn : 4 * b ≤ n) (big : 2 ^ b ≤ Fintype.card A) :
    ∃ (pt : H.σ → A) (f : H.σ → A → ℝ), (∀ i a, |f i a| ≤ 8 * K * √b / √(Fintype.card H.σ)) ∧
      b / (2 * K * √n) ≤ wid y fun p => ∑ i, f i (pt (H.π p.2 i)) := by
  classical
  have n0 : 0 < n := by omega
  set τ := 8 * K * √b
  have τ0 : 0 < τ := by positivity
  set r := Fintype.card H.σ
  let blk (l : Fin n) : Fin (n / b + 1) := ⟨l / b, Nat.lt_succ_of_le (Nat.div_le_div_right l.2.le)⟩
  have small (k) : #{l | blk l = k} ≤ b := by
    refine (card_le_card_of_injOn (t := range b) (·.1 % b) (fun _ _ => by simpa using Nat.mod_lt _ b0) fun l p l' q e => ?_).trans (by simp)
    exact Fin.ext (Nat.ext_div_mod (n := b) (by simp_all [blk, Fin.ext_iff]) e)
  let t (k) (d e : Fin n → Bool) : ℝ := ∑ l with blk l = k, if d l = e l then 1 else -1
  let F (φ : ℝ → ℝ) (ξ : H.σ → Fin n → Bool) (p : κ × H.α) := ∑ k, ∑ i, φ (t k (ξ i) (H.word (H.π p.2 i))) / √r
  have bound (φ : ℝ → ℝ) (odd : ∀ x, φ (-x) = -φ x) (c : ℝ) (c0 : 0 ≤ c)
      (h : ∀ B : Finset (H.σ × Fin n), #B ≤ b → 𝔼 e, φ (signSum B e) ^ 2 ≤ c ^ 2 * #B) : 𝔼 ξ, √(𝔼 p, F φ ξ p ^ 2) ≤ c * √n := by
    refine expect_sqrt_le (fun _ => by positivity) (by positivity) ?_
    rw [expect_comm]; refine expect_le univ_nonempty fun p _ => ?_
    have fib (k : H.σ × _) : ({l | Prod.map id blk l = k} : Finset (H.σ × Fin n)) = {k.1} ×ˢ ({l | blk l = k.2} : Finset _) := by grind
    have := expect_blocks_sq (Prod.map (@id H.σ) blk) odd fun k => h _ (by simpa only [fib, card_product, card_singleton, one_mul] using small _)
    rw [Fintype.expect_equiv (κ := H.σ × Fin n → Bool) ⟨fun ξ l => ξ l.1 l.2 == H.word (H.π p.2 l.1) l.2, fun e i l => e (i, l) == H.word (H.π p.2 i) l,
      fun _ => by simp, fun _ => by simp⟩ _ (fun e => (∑ k, φ (signSum {l | Prod.map id blk l = k} e)) ^ 2 / r) fun ξ => ?_, ← expect_div]
    · exact div_le_of_le_mul₀ (by simp) (by positivity) (this.trans_eq (by simp [mul_pow, r]; ring))
    · simp only [F, t, fib, signSum, sum_product, sum_singleton, ← sum_div, Fintype.sum_prod_type_right, div_pow]; simp
  have h1 := bound (clip τ) (by grind [clip]) 1 zero_le_one fun B _ => by
    rw [one_pow, one_mul, ← (signSum_moments B).1]; exact expect_le_expect fun e _ => sq_le_sq.2 (by generalize signSum B e = x; clear * - τ0; grind [clip])
  have h2 := bound (fun x => x - clip τ x) (by grind [clip]) (1 / (16 * K)) (by positivity) fun B l => calc
    _ ≤ (𝔼 e, signSum B e ^ 4) / (16 * τ ^ 2) := by rw [expect_div]; exact expect_le_expect fun _ _ => sub_clip_sq_le τ0 _
    _ ≤ 4 * (#B * b) / (16 * τ ^ 2) := by gcongr; exact (signSum_moments B).2.trans (by rw [sq]; gcongr; norm_num)
    _ = _ := by simp only [τ, mul_pow, Real.sq_sqrt b.cast_nonneg]; field_simp; ring
  have each (ξ) : (wid H.ν fun a => matchSum ξ H.word (H.π a)) ≤
      wid y (F (clip τ) ξ) + 1 / (4 * K) * √(𝔼 p, F (clip τ) ξ p ^ 2) + 2 * √(𝔼 p, F (fun x => x - clip τ x) ξ p ^ 2) := by
    have e : (fun p : κ × H.α => matchSum ξ H.word (H.π p.2)) = F (clip τ) ξ + F (fun x => x - clip τ x) ξ := by
      ext p; simp only [F, Pi.add_apply, ← sum_add_distrib, ← add_div, add_sub_cancel, ← sum_div]
      rw [sum_comm]; simp only [t, sum_fiberwise]; rfl
    rw [← width_rep_snd (κ := κ), e]
    refine (width_add_le ..).trans (add_le_add ?_ ((width_le_mul_ndist ..).trans (mul_le_of_le_one_right (by positivity) ?_)))
    · have := (le_of_abs_le (abs_width_sub_le (rep κ H.ν) y (F (clip τ) ξ))).trans (mul_le_mul_of_nonneg_left near (by positivity))
      linear_combination this
    · rw [← rep_zero, normalisedDist_rep]; exact H.norm_le
  have mean := H.wide.trans (expect_le_expect fun ξ _ => each ξ)
  simp only [expect_add_distrib, ← mul_expect] at mean
  obtain ⟨ξ, -, w⟩ := exists_le_of_le_expect univ_nonempty (show 5 * √n / (8 * K) ≤ 𝔼 ξ, wid y (F (clip τ) ξ) by
    linear_combination mean + 1 / (4 * K) * h1 + 2 * h2)
  obtain ⟨k, -, w⟩ := exists_le_of_sum_le (f := fun _ => b / (2 * K * √n)) univ_nonempty (le_trans (by
    have : 4 * (((n / b + 1 : ℕ) : ℝ) * b) ≤ 5 * √n ^ 2 := by rw [Real.sq_sqrt (by simp)]; norm_cast; linarith [n.div_mul_le_self b]
    rw [sum_const, card_fin, nsmul_eq_mul]; field_simp; linarith) (w.trans (width_sum_le ..)))
  obtain ⟨e⟩ : Nonempty (({l // blk l = k} → Bool) ↪ A) := Embedding.nonempty_of_card_le <|
    le_trans (by simpa [Fintype.card_subtype] using Nat.pow_le_pow_right two_pos (small k)) big
  let pt (j) := e fun l => H.word j l
  have fac (i) : FactorsThrough (fun j => t k (ξ i) (H.word j)) pt := fun j j' h =>
    sum_congr rfl fun l m => by rw [congrFun (e.injective h) ⟨l, (mem_filter.1 m).2⟩]
  refine ⟨pt, fun i a => clip τ (Function.extend pt (fun j => t k (ξ i) (H.word j)) 0 a) / √r, fun i a => ?_, by simpa only [(fac _).extend_apply] using w⟩
  rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]; gcongr
  exact abs_le.2 ⟨le_max_left .., max_le (by linarith) (min_le_left ..)⟩

end RamanujanBound.Pigeon
