import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FibreFiltration.ErrorDistribution

noncomputable section

namespace FormsAsCovers.Summit.Products

open Grand.Limit Filter Topology Products.Lat Products.Lat.Stage Finset

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {W : Stage F} {g o : Point} {τ m e : ℝ}
  {𝒟 : Family W} {p : Presented W} {L : Leg ι} {R Q n : ℕ} {I J : W.Part} {z : W.Scalar (Dir.fast.by L.f)} {S : Stairs 𝒟 (g + p.e none) L.f R}

namespace Lat.Family

theorem Reg.excess_le_of_reg {x u C D t} (R : 𝒟.Reg x u C D) (fine : 𝒟.IsFine) (h : 𝒟.Def g I) (k : 𝒟.Def g J) (l : I ≤ J) (m : t ≤ u) :
    letI f t := exc (g + x.i.by t) (𝒟.span (x.i.by t) J) (𝒟.span (x.i.by t) I); f t ≤ |C| * (f 0 + f u + R.irr g t I J) := by
  have top : 𝒟.Def g ⊤ := .top h.has
  have z := R.irr_le top top le_rfl m
  have main := R.compare rfl (fine.scalar (.one W)) h k ((add_zero g).symm ▸ top) ((add_zero g).symm ▸ top) l le_rfl le_top le_top m
  have le t : 𝒟.span t J ≤ 𝒟.span t ⊤ := 𝒟.span_mono _ le_top
  simp only [defect_one, skew, fun t => inf_of_le_left (le t), fun t => sup_of_le_right (le t), excess_self₂, add_zero, kernel_top, mul_zero] at main z
  simp only [show x.i.by 0 = 0 from Pi.single_zero _, add_zero]
  exact main.trans (mul_le_mul (le_abs_self C) (by linarith)
    (add_nonneg (add_nonneg (add_nonneg (excess_nonneg₃ ..) (excess_nonneg₃ ..)) (R.nonneg ..)) (R.nonneg ..)) (abs_nonneg C))

end Lat.Family

namespace Steps

def swell (C : ℚ≥0 → ℝ) : ℝ := 2 * |C 1| + 1

theorem one_le_swell (C) : 1 ≤ swell C := by simp [swell]

def twoFactorBound (C : ℚ≥0 → ℝ) : ℝ := swell C * swell C

theorem one_le_twoFactorBound (C) : 1 ≤ twoFactorBound C := one_le_mul_of_one_le_of_one_le (one_le_swell C) (one_le_swell C)

theorem Sound.row_le {Ker : W.Sub} {n r a b} (h : Sound L Ker g Q n r) (la : a ≤ Q) (lb : b ≤ Q) (j) :
    exc (g + grid Q a b 0) ↓⊤ ↓(L.small Ker j) ≤ n (a / Q) * exc (g + grid Q Q b 0) ↓⊤ ↓(L.small Ker j) + r j := by
  obtain ⟨S, card, le⟩ := h.embeds a la b lb
  refine (excess_le_card_mul_add_torsion S _ _ _).trans (add_le_add (mul_le_mul (mod_cast card) (le_of_eq ?_) (excess_nonneg₃ ..) (by simp)) (le j))
  rw [add_assoc, show grid Q a b 0 + Dir.one.by (1 - a / Q) = grid Q Q b 0 by ext1 i; cases i <;> simp [grid, add_tsub_cancel_of_le (tick_le la), h.large.pos.ne']]

theorem Level.height_le (h : Level z S o τ) (l : n ≤ R) : height S o (n + 1) - height S o n ≤ exc (g + L.up (n + 1) + o) ↓⊤ ↓(p.ker ⊔ z.endo.push ⊤) + 8 * τ := by
  have a := (abs_le.1 (h.fibre z (up_succ L n o)).size).1
  have b := (le_add_of_nonneg_right (excess_nonneg₃ ..)).trans (excess_fibre_step_bound S h.fine z (up_succ L n o)).ge
  rw [add_right_comm] at a; rw [add_assoc g]; linarith

theorem exists_middle {C D} (reg : 𝒟.IsReg F.second C D) (pos : 0 < Q) {k} (lk : k ≤ Q) (level : ∀ b ≤ 2 * Q, Level z S (grid Q k b 0) τ) (h : S.IsRegular z Q m e τ) (τ0 : 0 ≤ τ)
    (tiny : (R + 1) * (2 * ((R + 20) * τ)) ≤ e) (small : (((2 * Q : ℕ) + 1) * |C 1| ^ 2 + 2 * swell C) * e ≤ m) :
    ∃ v : ℕ → ℝ, ∑ n ∈ range R, v n ≤ swell C * m ∧ ∀ n < R, ∀ b ≤ 2 * Q, height S (grid Q k b 0) (n + 1) - height S (grid Q k b 0) n + 9 * τ ≤ v n := by
  obtain ⟨reg⟩ := reg.reg one_pos le_rfl
  have fine := (level _ le_rfl).fine; have c0 := abs_nonneg (C 1)
  obtain ⟨mono, isDef⟩ := chain_spec z S fine (o := grid Q k 0 0) (by simp [grid])
  let Y := S.chain z (grid Q k 0 0); let G := g + p.e none + (L.up R + grid Q k 0 0)
  let f n (t : ℚ≥0) := exc (G + Dir.two.by t) (𝒟.span (Dir.two.by t) (Y (n + 1))) (𝒟.span (Dir.two.by t) (Y n))
  let y b n := height S (grid Q k b 0) (n + 1) - height S (grid Q k b 0) n
  let i n (b : ℕ) := reg.irr G (b / (2 * Q)) (Y n) (Y (n + 1))
  have last : ((2 * Q : ℕ) / (2 * Q) : ℚ≥0) = 1 := by push_cast; field_simp
  have le {b} (l : b ≤ 2 * Q) : (b / (2 * Q) : ℚ≥0) ≤ 1 := by rw [← last]; gcongr
  have near n (l : n < R) b (lb : b ≤ 2 * Q) : y b n + 9 * τ ≤ f n (b / (2 * Q)) + (2 * R + 57) * τ ∧ f n (b / (2 * Q)) ≤ y b n + (2 * R + 57) * τ := by
    have row : grid Q k 0 0 + Dir.two.by (b / (2 * Q)) = grid Q k b 0 := by simp [grid]
    have := abs_le.1 (Level.spans (row.symm ▸ level b lb : Level z S (grid Q k 0 0 + Dir.two.by (b / (2 * Q))) τ) l).size
    rw [add_right_comm _ (Dir.two.by _), mover_row L l, add_assoc (g + L.up (n + 1)), row] at this
    constructor <;> linarith [this.1, this.2, (level b lb).size l.le, (level b lb).height_le l.le]
  refine ⟨fun n => |C 1| * (y 0 n + y (2 * Q) n + ∑ b ∈ Iic (2 * Q), i n b) + swell C * ((2 * R + 57) * τ), ?_, fun n l b lb => ?_⟩
  · have top b (l : b ≤ 2 * Q) : ∑ n ∈ range R, y b n ≤ m := (sum_range_sub ..).trans_le ((sub_le_self _ (excess_nonneg₃ ..)).trans (h.size k lk b l))
    have irr b (l : b ∈ Iic (2 * Q)) : ∑ n ∈ range R, i n b ≤ |C 1| * e := by
      refine (reg.chain R (le (mem_Iic.1 l)) mono isDef).trans (mul_le_mul (le_abs_self _) ?_ (add_nonneg (sum_nonneg fun _ _ => 𝒟.kernel_nonneg ..) (𝒟.kernel_nonneg ..)) c0)
      grw [← h.second k lk, ← show S.chain z (grid Q k 0 0) (R + 1) = ⊤ from ite_eq_right (by simp), ← sum_range_succ]; rfl
    have b0 := zero_le_one.trans (one_le_swell C)
    have few := mul_le_mul_of_nonneg_left (show R * ((2 * R + 57) * τ) ≤ 2 * e by
      have : 0 ≤ R * τ ∧ 0 ≤ R * (R * τ) := ⟨by positivity, by positivity⟩
      linarith only [tiny, this.1, this.2, τ0]) b0
    rw [sum_add_distrib, ← mul_sum, sum_add_distrib, sum_add_distrib, sum_comm, sum_const]
    grw [top 0 (Nat.zero_le _), top _ le_rfl, sum_le_card_nsmul _ _ _ irr]
    simp only [Nat.card_Iic, card_range, nsmul_eq_mul, Nat.cast_succ, swell] at few small ⊢; linarith only [few, small]
  have a := (near n l 0 (Nat.zero_le _)).2; have c := (near n l _ le_rfl).2
  rw [Nat.cast_zero, zero_div] at a; rw [last] at c
  have main : f n (b / (2 * Q)) ≤ |C 1| * (f n 0 + f n 1 + i n b) := reg.excess_le_of_reg fine (isDef n) (isDef _) (mono n.le_succ) (le lb)
  grw [a, c, single_le_sum (f := i n) (fun _ _ => reg.nonneg ..) (mem_Iic.2 lb)] at main
  refine (near n l b lb).1.trans ?_
  simp only [swell]; linarith only [main]

def slack (d Q : ℕ) (C : ℚ≥0 → ℝ) : ℝ := ((2 * Q : ℕ) + 1) * |C 1| ^ 2 + #(Iic (Q, Q)) * (3 * (d + 1)) * |C 1| ^ 2 + 2 * swell C

theorem exists_longest {C D D'} (first : 𝒟.IsReg F.first C D') (reg : 𝒟.IsReg F.second C D) (pos : 0 < Q) (level : ∀ a ≤ Q, ∀ b ≤ 2 * Q, Level z S (grid Q a b 0) τ)
    (h : S.IsRegular z Q m e τ) (τ0 : 0 ≤ τ) (tiny : (R + 1) * (2 * ((R + 20) * τ)) ≤ e) (small : slack d Q C * e ≤ m) :
    ∃ v : ℕ → ℝ, ∑ n ∈ range R, v n ≤ twoFactorBound C * m ∧ ∀ n < R, ∀ a ≤ Q, ∀ b ≤ Q, height S (grid Q a b 0) (n + 1) - height S (grid Q a b 0) n + 9 * τ ≤ v n := by
  have e0 : 0 ≤ e := le_trans (by positivity) tiny
  have c0 := abs_nonneg (C 1); have b0 := zero_le_one.trans (one_le_swell C)
  have z₁ : 0 ≤ ((2 * Q : ℕ) + 1) * |C 1| ^ 2 * e := by positivity
  have z₂ : 0 ≤ #(Iic (Q, Q)) * (3 * (d + 1)) * |C 1| ^ 2 * e := by positivity
  rw [slack] at small
  choose! v sum most using fun a (l : a ≤ Q) => exists_middle reg pos l (level a l) h τ0 tiny (by linarith only [small, z₂])
  obtain ⟨reg⟩ := first.reg one_pos le_rfl
  have fine := (level _ le_rfl _ le_rfl).fine
  have spec b := chain_spec z S fine (o := grid Q 0 b 0) (by simp [grid])
  let Y (b : ℕ) := S.chain z (grid Q 0 b 0); let G (b : ℕ) := g + p.e none + (L.up R + grid Q 0 b 0)
  let f b n (t : ℚ≥0) := exc (G b + Dir.one.by t) (𝒟.span (Dir.one.by t) (Y b (n + 1))) (𝒟.span (Dir.one.by t) (Y b n))
  let y a b n := height S (grid Q a b 0) (n + 1) - height S (grid Q a b 0) n
  let i n (x : ℕ × ℕ) := reg.irr (G x.2) (x.1 / Q) (Y x.2 n) (Y x.2 (n + 1))
  have last : (Q / Q : ℚ≥0) = 1 := by field_simp
  have le {a} (l : a ≤ Q) : (a / Q : ℚ≥0) ≤ 1 := by rw [← last]; gcongr
  have near n (l : n < R) a (la : a ≤ Q) b (lb : b ≤ 2 * Q) : y a b n + 9 * τ ≤ f b n (a / Q) + (2 * R + 57) * τ ∧ f b n (a / Q) ≤ v a n + (2 * R + 57) * τ := by
    have row : grid Q 0 b 0 + Dir.one.by (a / Q) = grid Q a b 0 := by simp [grid, add_comm]
    have := abs_le.1 (Level.spans (row.symm ▸ level a la b lb : Level z S (grid Q 0 b 0 + Dir.one.by (a / Q)) τ) l).size
    rw [add_right_comm _ (Dir.one.by _), mover_row L l, add_assoc (g + L.up (n + 1)), row] at this
    constructor <;> linarith only [this.1, this.2, (level a la b lb).size l.le, (level a la b lb).height_le l.le, most a la n l b lb, τ0]
  refine ⟨fun n => |C 1| * (v 0 n + v Q n + ∑ x ∈ Iic (Q, Q), i n x) + swell C * ((2 * R + 57) * τ), ?_, fun n l a la b lb => ?_⟩
  · have irr x (l : x ∈ Iic (Q, Q)) : ∑ n ∈ range R, i n x ≤ |C 1| * (3 * (d + 1) * e) := by
      obtain ⟨⟨la, lb⟩, mono, isDef⟩ := And.intro (Prod.le_def.1 (mem_Iic.1 l)) (spec x.2)
      obtain ⟨u, total, lasts⟩ := h.lasts x.2 lb
      refine (reg.chain R (le la) mono isDef).trans (mul_le_mul (le_abs_self _) ?_ (add_nonneg (sum_nonneg fun _ _ => 𝒟.kernel_nonneg ..) (𝒟.kernel_nonneg ..)) c0)
      grw [← total, ← show S.chain z (grid Q 0 x.2 0) (R + 1) = ⊤ from ite_eq_right (by simp), ← sum_range_succ, mul_sum]
      exact sum_le_sum fun n k => (inv_mul_le_iff₀ (by positivity)).1
        ((lasts n (mem_range_succ_iff.1 k)).kernel_le fine nofun (isDef n) (isDef _) (mono n.le_succ) (by positivity))
    have few := mul_le_mul_of_nonneg_left (show R * ((2 * R + 57) * τ) ≤ 2 * e by
      have : 0 ≤ R * τ ∧ 0 ≤ R * (R * τ) := ⟨by positivity, by positivity⟩
      linarith only [tiny, this.1, this.2, τ0]) b0
    have more := le_mul_of_one_le_left (show 0 ≤ m by linarith only [small, z₁, z₂, mul_nonneg b0 e0]) (one_le_swell C)
    rw [sum_add_distrib, ← mul_sum, sum_add_distrib, sum_add_distrib, sum_comm, sum_const]
    grw [sum 0 (Nat.zero_le _), sum _ le_rfl, sum_le_card_nsmul _ _ _ irr]
    simp only [card_range, nsmul_eq_mul, twoFactorBound, swell] at few small more ⊢; linarith only [few, small, more, z₁]
  have lb' : b ≤ 2 * Q := by omega
  have x := (near n l 0 (Nat.zero_le _) b lb').2; have c := (near n l _ le_rfl b lb').2
  rw [Nat.cast_zero, zero_div] at x; rw [last] at c
  have main : f b n (a / Q) ≤ |C 1| * (f b n 0 + f b n 1 + i n (a, b)) := reg.excess_le_of_reg fine ((spec b).2 n) ((spec b).2 _) ((spec b).1 n.le_succ) (le la)
  grw [x, c, single_le_sum (f := i n) (fun _ _ => reg.nonneg ..) (mem_Iic.2 (Prod.mk_le_mk.2 ⟨la, lb⟩))] at main
  refine (near n l a la b lb').1.trans ?_
  simp only [swell]; linarith only [main]

end Steps

end FormsAsCovers.Summit.Products
