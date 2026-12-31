import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Balls.Roof.Ideal
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Balls.SectionCounting.CommonSections

namespace RankTwoForms.Hybrid.BallRoof
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology NS SubsystemClass Finset
open Cyc (Moving)
variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] [Nonempty ι] {𝓕 : Varieties Ω ι}
  {K X : ∀ n, SubsystemClass (Ω n)} {P : ∀ n, Sys (Ω n)}

theorem exists_add_pow {a b : Cyc 𝓕} (x : Moving a) (y : Moving b) (m : ℕ) : ∃ c, Moving c ∧ (a + b) ^ m = a ^ m + c := by
  induction m with
  | zero => exact ⟨_, .smul le_rfl .one, by simp⟩
  | succ m ih => obtain ⟨c, h, e⟩ := ih; exact ⟨_, ((x.pow m).mul y).add (h.mul (x.add y)), by rw [pow_succ, e]; ring⟩

theorem deg_eq_zero {x r v j ρ : NS 𝓕} (nx : x.Nef) (nv : v.Nef) (nj : j.Nef) (n : ρ.Nef) (l : 0 ≤ v - j) (z : (v - j).cyc * r = 0)
    (h : (j + (r + (ρ + H 𝓕))).vol + (v + (x + (ρ + H 𝓕))).vol ≤ (v + (r + (ρ + H 𝓕))).vol + (j + (x + (ρ + H 𝓕))).vol) (m : ℕ) :
    Cyc.deg 𝓕 ((v - j).cyc * x * ρ ^ m) = 0 := by
  obtain d | d := ne_or_eq (m + 2) (Fintype.card ι)
  · simpa [Fin.prod_univ_succ, mul_assoc] using Cyc.deg_prod_eq_zero (s := univ) (Matrix.vecCons (v - j) (Matrix.vecCons x fun _ : Fin m => ρ)) (by simpa)
  let f (y : Cyc 𝓕) (i) := Cyc.deg 𝓕 ((v - j).cyc * ((ρ + (H 𝓕 + v : NS 𝓕).cyc + y) ^ i * (ρ + (H 𝓕 + j : NS 𝓕).cyc + y) ^ (m + 1 - i)))
  have key (y : NS 𝓕) : ((v + (y + (ρ + H 𝓕))).vol - (j + (y + (ρ + H 𝓕))).vol) * (m + 2).factorial = ∑ i ∈ range (m + 2), f y i := by
    rw [NS.vol, NS.vol, ← d, ← sub_div, div_mul_cancel₀ _ (by positivity), ← map_sum, ← mul_sum, ← map_sub]
    have := geom_sum₂_mul (ρ + (H 𝓕 + v).cyc + y) (ρ + (H 𝓕 + j).cyc + y) (m + 2)
    rw [mul_comm] at this
    convert congrArg (Cyc.deg 𝓕) this.symm using 3 <;> push_cast <;> ring
  have same (i) : f r i = f 0 i := by
    have (a : Cyc 𝓕) (i : ℕ) : (v - j).cyc * (a + r) ^ i = (v - j).cyc * a ^ i := by
      obtain ⟨c, e⟩ := sub_dvd_pow_sub_pow (a + r) a i
      linear_combination (v - j).cyc * e + c * z
    simp only [f, add_zero]
    rw [← mul_assoc, this, mul_right_comm, this, mul_right_comm, mul_assoc]
  have a := Moving.of (nef_H.add nv)
  have mono (i) : 0 ≤ f x i - f 0 i := by
    have b := (Moving.of n).add (.of (nef_H.add nj))
    obtain ⟨c, p, e⟩ := exists_add_pow ((Moving.of n).add a) (.of nx) i
    obtain ⟨c', p', e'⟩ := exists_add_pow b (.of nx) (m + 1 - i)
    refine (Cyc.deg_mul_nonneg l (((((Moving.of n).add a).pow i).mul p').add (p.mul ((b.pow (m + 1 - i)).add p')))).trans_eq ?_
    simp only [f, e, e', add_zero]; rw [← map_sub]; congr 1; ring
  have last := single_le_sum (fun i _ => mono i) (self_mem_range_succ (m + 1))
  rw [sum_sub_distrib, ← key, ← sum_congr rfl fun i _ => same i, ← key, ← _root_.sub_mul] at last
  obtain ⟨c, p, e⟩ := exists_add_pow ((Moving.of n).add a) (.of nx) m
  obtain ⟨c', p', e'⟩ := exists_add_pow (.of n) a m
  have := Cyc.deg_mul_nonneg l ((p'.mul (.of nx)).add (p.mul (((Moving.of n).add a).add (.of nx))))
  refine le_antisymm (le_trans ((le_add_of_nonneg_right this).trans_eq ?_) (last.trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))))
    (mul_assoc (v - j).cyc .. ▸ Cyc.deg_mul_nonneg l ((Moving.of nx).mul ((Moving.of n).pow m)))
  simp only [f, add_zero, pow_succ, e, e', Nat.sub_self]; rw [← map_sub, ← map_add]; congr 1; ring

theorem vol_add_vol_le (h : IsIdeal 𝓕 K) (x : IsIdeal 𝓕 X) (c : divisor 𝓕 (K + X) ≤ 0)
    (l : ∀ a b : Bool, Level 𝓕 fun n => cond a (K n).sub (K n).whole * cond b (X n).sub (X n).whole) :
    letI f (a b : Bool) := (cls 𝓕 fun n => cond a (K n).sub (K n).whole * cond b (X n).sub (X n).whole).vol
    f true false + f false true ≤ f false false + f true true := by
  choose C N A C' N' A' S _ p q r p' q' r' e e' using fun n => SubsystemClass.exists_pair (K n) (X n)
  have le : ∀ᶠ n in 𝓕.𝒰, C n ≤ N n ∧ C' n ≤ N' n := by
    filter_upwards [h.isOver, x.isOver] with n a b using ⟨(over_subsystemClassMk.1 (e n ▸ a)).2.1, (over_subsystemClassMk.1 (e' n ▸ b)).2.1⟩
  let Z (a b : Bool) (n) := cond a (C n ⊓ N n) (N n) ⊓ cond b (C' n ⊓ N' n) (N' n)
  have i (a b : Bool) : IsIdeal 𝓕 fun n => subsystemClassMk (Z a b n) (N n ⊓ N' n) (A n ⊔ A' n) := by
    have {X} (x : IsIdeal 𝓕 X) (a : Bool) : IsIdeal 𝓕 fun n => cond a (X n) (full (X n).whole) := by cases a; exacts [isIdeal_full x.whole, x]
    refine ((this h a).mul (this x b)).congr (le.mono fun n l => ?_)
    cases a <;> cases b <;> simp [Z, l, ← e, ← e', subsystemClassMk_mul (S := S n), p, q, r, p', q', r']
  have s (a b : Bool) : ∀ᶠ n in 𝓕.𝒰, sys (Z a b n) (A n ⊔ A' n) = cond a (K n).sub (K n).whole * cond b (X n).sub (X n).whole := le.mono fun n l => by
    cases a <;> cases b <;> simp [Z, l, ← e, ← e', sys_mul (S := S n), p, q, r, p', q', r']
  have k (a b) : cls 𝓕 _ = cls 𝓕 _ := congrArg NS.mk (Varieties.cls_congr (s a b))
  have v (a b) : LevelIn 𝓕 (Z false false) (fun n => A n ⊔ A' n) (Z a b) := by
    refine ⟨i a b, k a b ▸ (l a b).pos, ?_⟩
    rw [k]
    exact (l a b).le.trans_eq (iInf_congr fun _ => 𝓕.lim_congr ((s a b).mono fun n e => by simp only [e]))
  simp only [← k]
  refine (v false false).vol_add_le (v true false) (v false true) (v true true) (fun _ => inf_le_inf_left _ inf_le_right)
    (fun _ => inf_le_inf_right _ inf_le_right) ?_ ?_
  · rw [(h.add x.toIsPart).divisor_eq, sub_nonpos] at c
    convert c using 1 <;> refine congrArg NS.mk (Varieties.cls_congr (le.mono fun n l => ?_)) <;>
      simp only [Pi.add_apply, ← e, ← e', subsystemClassMk_add (p n) (q n) (r n) (p' n) (q' n) (r' n)] <;> simp [Z, l]
  · simp only [k, cond, NS.cls_fun_mul, h.sub, h.whole, x.sub, x.whole]; exact le_of_eq (by abel)

theorem divisor_mul_cls (h : IsIdeal 𝓕 K) (x : IsIdeal 𝓕 X) (z : (divisor 𝓕 K).cyc * (cls 𝓕 fun n => (X n).whole).cyc = 0)
    (c : ∀ᶠ k in 𝓕.slow, divisor (𝓕.scale k) ((fun n => K n ^ k n) + fun n => X n ^ k n) ≤ 0) : (divisor 𝓕 K).cyc * (cls 𝓕 fun n => (X n).sub).cyc = 0 := by
  refine Cyc.ext fun ρ => ?_
  obtain ⟨ρ, rfl⟩ := Cyc.mk_surjective ρ
  rw [zero_mul, map_zero]
  induction ρ using Cycles.pow_induction with
  | pow ρ n m =>
    obtain ⟨P, p, e⟩ := (n.add 𝓕.nef_rulings).exists_cls
    replace e : cls 𝓕 P = NS.mk ρ + H 𝓕 := (congrArg NS.mk e).trans (map_add ..)
    have r {X} (x : IsIdeal 𝓕 X) (a : Bool) : 𝓕.Rational fun n => cond a (X n).sub (X n).whole := by cases a; exacts [x.whole, x.sub]
    have w (a b) := (r h a).mul ((r x b).mul p)
    obtain ⟨k, c, ⟨h', -⟩, ⟨x', -⟩, ⟨p', -⟩, l⟩ := (c.and <| (rescale_ideal h).and <| (rescale_ideal x).and <| (rescale_cls p).and <| eventually_all.2 fun a =>
      eventually_all.2 fun b => (Varieties.Growth.isLine (w a b)).and (((rescale_cls (w a b)).and (vol_rescale _)).mono fun k e => (congrArg NS.vol e.1.2).trans e.2)).exists
    have f := isIdeal_full p'
    have eq (a b : Bool) : (fun n => cond a (K n ^ k n).sub (K n ^ k n).whole * cond b (X n ^ k n * full (P n ^ k n)).sub (X n ^ k n * full (P n ^ k n)).whole) =
        fun n => ((fun n => cond a (K n).sub (K n).whole) * ((fun n => cond b (X n).sub (X n).whole) * P)) n ^ k n := by
      cases a <;> cases b <;> simp [mul_pow]
    have := vol_add_vol_le h' (x'.mul f) (by
      rw [divisor_add_comm] at c ⊢
      exact (divisor_mul_add_le x' f h'.toIsPart).trans (add_nonpos c ((divisor_add_le f h'.toIsPart).trans_eq (divisor_full p')))) fun a b => by
      refine (congrArg _ (eq a b)).mpr ⟨?_, by rw [(l a b).1.hull (nef_cls _).vol_nonneg]; simp⟩
      rw [(l a b).2, cls_mul (r h a) ((r x b).mul p), cls_mul (r x b) p, e, ← add_assoc, ← add_assoc]
      exact vol_add_H_pos (((nef_cls _).add (nef_cls _)).add (nef_mk n))
    have v (a b) := (congrArg (fun Z => (cls (𝓕.scale k) Z).vol) (eq a b)).trans (l a b).2
    simp only [Pi.mul_apply, v, cls_mul (r h _) ((r x _).mul p), cls_mul (r x _) p, e] at this
    have o := divisor_nonneg h.toIsPart
    rw [h.divisor_eq] at z o ⊢
    exact deg_eq_zero (nef_cls _) (nef_cls _) (nef_cls _) (nef_mk n) o z this m
  | _ => simp [mul_add, *]

end RankTwoForms.Hybrid.BallRoof
