import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.FixedSystems.NefClasses
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Volume.Powers.LawOfLargeNumbers

noncomputable section

namespace SteinbergRankThree.Hodge.Variety
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Fixed Finset Hulls

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω} {X : Sys Ω} {N A C : Ω.Sub Unit} {ι : Type} [Fintype ι] {c p : ι → ℝ} {Y : ι → Sys Ω}

theorem sum_cls_le (f : ∀ a, V.Finite (Y a)) (z : ∑ a, c a = 0) (h : ∀ M : Sys Ω, M.Over V.const ⊤ → ∀ Λ, 0 ≤ Λ → 0 ≤ ∑ a, c a * (Y a * M).hull V.const Λ)
    {t : ℝ} {e e' : ι → ℕ} (t0 : 0 ≤ t) (lt : ∀ a, e' a + t * c a < e a) : ∑ a, (e' a : ℝ) • V.cls (Y a) ≤ ∑ a, (e a : ℝ) • V.cls (Y a) := by
  classical
  obtain ⟨W, d⟩ : ∃ W : (ι → ℕ) → Sys Ω, ∀ e, W e = ∏ a, Y a ^ e a := ⟨_, fun _ => rfl⟩
  have w (e) : V.Finite (W e) := d e ▸ .prod fun a _ => (f a).pow _
  have add (e e') : W (e + e') = W e * W e' := by simp only [d, Pi.add_apply, pow_add, prod_mul_distrib]
  have pow (e : ι → ℕ) (j) : W e ^ j = W (e · * j) := by simp only [d, pow_mul, prod_pow]
  have one (a) : W (Pi.single a 1) = Y a := by simp [d, Pi.single_apply]
  have cl (e : ι → ℕ) : ∑ a, (e a : ℝ) • V.cls (Y a) = V.cls (W e) := by rw [d, cls_prod fun a _ => (f a).pow _]; simp only [cls_pow (f _)]
  rw [cl, cl]
  refine cls_le_of_eventually (w _) fun ε e => (Power.walk z t0 (fun a => .inr (lt a)) e).mono ?_
  intro j ⟨η, p, k⟩ M m Λ l
  have o (e) := (w e).over.top.mul m
  rw [pow, pow]
  refine k Λ (fun e => (W e * M).hull V.const Λ) (fun e e' i => ?_) (fun e => ⟨Sys.hull_nonneg l, (o e).hull_le l⟩) fun e => ?_
  · obtain ⟨d, rfl⟩ := exists_add_of_le i
    simpa only [add, zero_mul, add_zero] using Sys.covers_mul V.polarised_const_rich (w e).over (w d).over M m Λ l
  · simpa only [add_comm e, add, one, mul_assoc] using (neg_nonpos.2 (mul_nonneg p.le l)).trans (h _ (o e) Λ l)

theorem sum_cls_nonneg (y : ∀ a, c a ≠ 0 → V.Finite (Y a)) (z : ∑ a, c a = 0)
    (h : ∀ M : Sys Ω, M.Over V.const ⊤ → ∀ Λ, 0 ≤ Λ → 0 ≤ ∑ a, c a * (Y a * M).hull V.const Λ) : 0 ≤ ∑ a, c a • V.cls (Y a) := by
  classical
  wlog f : ∀ a, V.Finite (Y a) generalizing Y
  · have f (a) : V.Finite (if c a = 0 then 1 else Y a) := by split; exacts [.one, y a ‹_›]
    refine (this (fun a _ => f a) (fun M m Λ l => (h M m Λ l).trans_eq ?_) f).trans_eq ?_ <;> refine sum_congr rfl fun a _ => ?_ <;>
      split <;> simp [*]
  have t (a) := (((tendsto_floor (posPart_nonneg (c a))).add tendsto_one_div_atTop_nhds_zero_nat).sub (tendsto_floor (negPart_nonneg (c a)))).smul_const (V.cls (Y a))
  simp only [add_zero, posPart_sub_negPart] at t
  refine ge_of_tendsto' (tendsto_finsetSum _ fun a _ => t a) fun n => ?_
  have := sum_cls_le (e' := fun a => ⌊(c a)⁻ * n⌋₊) (e := fun a => ⌊(c a)⁺ * n⌋₊ + 1) f z h n.cast_nonneg fun a => by
    rw [Nat.cast_succ]
    linear_combination Nat.floor_le (mul_nonneg (negPart_nonneg (c a)) n.cast_nonneg) + Nat.lt_floor_add_one ((c a)⁺ * n) - n * posPart_sub_negPart (c a)
  refine (smul_nonneg (inv_nonneg.2 (n.cast_nonneg (α := ℝ))) (sub_nonneg.2 this)).trans_eq ?_
  rw [← sum_sub_distrib, smul_sum]
  exact sum_congr rfl fun a _ => by rw [← sub_smul, smul_smul, Nat.cast_succ, inv_mul_eq_div, sub_div, add_div]

theorem cls_mix (h : X.IsMix V.const p Y) (y : ∀ a, V.Finite (Y a)) : V.cls X = ∑ a, p a • V.cls (Y a) := by
  have x := Polarised.Finite.mix h y
  have k (t : ℝ) := sum_cls_nonneg (V := V) (c := fun a : Option ι => t * a.elim (-1) p) (Y := (·.elim X Y)) (by rintro (_ | a) -; exacts [x, y a])
    (by simp [← mul_sum, h.sum_eq x.over.pos]) fun M m Λ l => by simp [mul_assoc, ← mul_sum, h.hull_mul V.polarised_const_rich (fun a => (y a).over) m l]
  exact le_antisymm (by simpa using k 1) (by simpa using k (-1))

theorem chern_add_le (x : V.Finite (sys N A)) (c : V.const C) (l : C ≤ N) : V.chern (sys C A) + V.chern (sys N (A ⊔ C)) ≤ V.chern (sys N A) := by
  refine sub_nonneg.1 <| (sum_cls_nonneg (c := ![exc N A, -exc C A, -exc N (A ⊔ C)]) (Y := ![sys N A, sys C A, sys N (A ⊔ C)]) ?_ ?_
    fun M m Λ p => ?_).trans_eq (by simp [Fin.sum_univ_three, chern]; abel)
  · intro a z; fin_cases a
    exacts [x, x.sub c l ((exc_nonneg ..).lt_of_ne' (neg_ne_zero.1 z)), x.quot c l ((exc_nonneg ..).lt_of_ne' (neg_ne_zero.1 z))]
  · simp [Fin.sum_univ_three, exc_sup_eq_sub_of_le l]; ring
  · simp [Fin.sum_univ_three]
    linarith [Sys.hull_mul_add_quot c (Sys.over_sys.1 x.over).1 m p l A]

end SteinbergRankThree.Hodge.Variety
