import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.SingleScale.StableHulls
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.BrunnMinkowski.Main

namespace SteinbergRankThree.Hodge.Growth
open GaussianFoundations GaussianFoundations.Galois Maass Family Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω} {𝓕 : Family V} {X Y : ℕ → Sys Ω} {a b c g u w A B L U Λ θ : ℝ}

theorem exists_split (x : 𝓕.Over X) (u0 : 0 ≤ u) : ∃ K Q, ∃ σ ∈ Set.Icc (0 : ℝ) 1, (0 < σ → 𝓕.Over K ∧ u ≤ 𝓕.hull K u) ∧ (0 < 1 - σ → 𝓕.Over Q) ∧
    𝓕.hull X u ≤ σ * u + (1 - σ) * 𝓕.hull Q u ∧ (∀ U ≥ 0, 𝓕.hull X U ≤ 𝓕.hull X u + σ * (U - u)) ∧
      ∀ Y, 𝓕.Over Y → ∀ L ≥ 0, σ * 𝓕.hull (K * Y) L + (1 - σ) * 𝓕.hull (Q * Y) L ≤ 𝓕.hull (X * Y) L := by
  obtain ⟨p, b, late⟩ := exists_base fun _ : Unit => x
  have o : 𝓕.Over fun n => (p n).1 * X n := b.over.mul x
  obtain ⟨K, σ, m⟩ := exists_minimises o b.pos u0
  have s := m.toHasShare
  obtain ⟨C, c, e, share⟩ := s.exists_source
  have o' := o.congr (.of_forall fun n => (Sys.sys_source _).symm)
  refine ⟨K, _, σ, ⟨s.nonneg, s.le_one⟩, fun z => ⟨s.over o z, (m.hull_eq b (late ()) x u0 z).ge⟩,
    fun z => over_pieces o' c share 2 (by simp; linarith), ?_, fun U l => ?_, fun Y y L l => ?_⟩
  · have k := hull_quotient (A' := fun n => ((p n).1 * X n).kernel ⊔ C n) o' (.of_forall fun _ => le_sup_left) ((share.const_sub 1).congr' <| by
      filter_upwards [c, o'] with n c o
      rw [Hulls.exc_sup_eq_sub_of_le c.2, sub_div, div_self (Sys.over_sys.1 o).2.2.ne']) u0
    simp only [Sys.sys_source] at k
    have null : 𝓕.hull (fun n => (p n).1 * X n) u = _ := b.null.mul_hull x u0
    simp only [Matrix.cons_val]; linarith
  · linear_combination m.hull_le o b.pos u0 (late ()).hull_le_sub l + (late ()).hull_eq u0 + mul_le_mul_of_nonneg_left ((isHull_hull s.sourced).le l) s.nonneg
  · have k := ((positivePartCovers_pieces o' c share).mul_right y).hull_nonneg (fun a _ => .mul (by
      fin_cases a; exacts [o'.sourced, sourced_sys.2 (c.mono fun _ => And.left), sourced_sys.2 o.sourced]) y.sourced) l
    simp only [Fin.sum_univ_three, Matrix.cons_val, Sys.sys_source] at k ⊢
    have null : 𝓕.hull ((fun n => (p n).1 * X n) * Y) L = _ := (congrArg (𝓕.hull · L) (mul_assoc _ X Y)).trans (b.null.mul_hull (x.mul y) l)
    rw [← hull_congr (X := (fun n => sys (C n) ((p n).1 * X n).kernel) * Y) (Y := K * Y) (e.mono fun n h => congrArg (· * Y n) h)]; linarith

theorem mul_le_of_pos (z : 0 ≤ a) (h : 0 < a → b ≤ c) : a * b ≤ a * c := by
  obtain rfl | z := z.eq_or_lt
  exacts [by simp, mul_le_mul_of_nonneg_left (h z) z.le]

variable (sharp : V.IsSharp) (tame : V.IsTame)
include sharp tame

theorem exists_gain (x : 𝓕.Over X) (y : 𝓕.Over Y) (a0 : 0 ≤ a) (b0 : 0 ≤ b) (le : a ≤ A) (lt : b < B)
    (full : B ^ 2 - θ * (B ^ 2 - b ^ 2) ≤ 𝓕.hull Y (B ^ 2)) : ∃ σ ∈ Set.Icc (0 : ℝ) 1, 𝓕.hull X (A ^ 2) ≤ a ^ 2 + σ * (A ^ 2 - a ^ 2) ∧
      𝓕.hull X (A ^ 2) + σ * (2 * a * b * (1 - θ)) ≤ 𝓕.hull (X * Y) ((A + B) ^ 2) + (A ^ 2 - a ^ 2) := by
  have B0 := b0.trans lt.le
  have keep {X Y} (x : 𝓕.Over X) (y : 𝓕.Over Y) : 𝓕.hull X (a ^ 2) ≤ 𝓕.hull (X * Y) ((A + B) ^ 2) :=
    (hull_mono x (sq_nonneg a) (by gcongr; linarith)).trans (hull_le_mul x y (sq_nonneg _))
  have gain {X} (x : 𝓕.Over X) (l : a ^ 2 ≤ 𝓕.hull X (a ^ 2)) : a ^ 2 + 2 * a * b * (1 - θ) ≤ 𝓕.hull (X * Y) ((A + B) ^ 2) := by
    obtain ⟨K, Q, τ, ⟨t0, t1⟩, k, q, -, tangent, sum⟩ := exists_split y (sq_nonneg b)
    have large : 1 - θ ≤ τ := le_of_mul_le_mul_right (a := B ^ 2 - b ^ 2) (by linarith [tangent _ (sq_nonneg B), price_hull_le_parameter₄ y (sq_nonneg b)])
      (sub_pos.2 (by gcongr))
    replace sum := sum X x _ (sq_nonneg (A + B))
    simp only [mul_comm _ X] at sum
    have h₁ := mul_le_of_pos t0 fun z => (le_hull_mul sharp tame x (k z).1 a0 b0 l (k z).2).trans
      (hull_mono (Λ' := (A + B) ^ 2) (x.mul (k z).1) (sq_nonneg _) (by gcongr))
    linear_combination sum + h₁ + (mul_le_of_pos (sub_nonneg.2 t1) fun z => l.trans (keep x (q z))) + 2 * a * b * large + b ^ 2 * t0
  obtain ⟨K, Q, σ, s, k, q, rest, tangent, sum⟩ := exists_split x (sq_nonneg a)
  replace tangent := tangent _ (sq_nonneg A)
  refine ⟨σ, s, by linarith [price_hull_le_parameter₄ x (sq_nonneg a)], ?_⟩
  linarith [sum Y y _ (sq_nonneg (A + B)), mul_le_of_pos s.1 fun z => gain (k z).1 (k z).2, mul_le_of_pos (sub_nonneg.2 s.2) fun z => keep (q z) y,
    mul_le_mul_of_nonneg_right s.2 (sub_nonneg.2 (pow_le_pow_left₀ a0 le 2))]

theorem frequently_le_hull (x : 𝓕.Over X) (w0 : 0 < w) (l : 0 ≤ Λ) (h : c < 𝓕.hullAt X w Λ) :
    ∃ᶠ p in 𝓕.pads (w * 𝓕.unit ·), c ≤ 𝓕.hull ((fun n => (p n).1) * X) Λ := by
  have u := 𝓕.unit_pos
  have s := 𝓕.sq_unit_pos
  obtain ⟨b, lt, h⟩ := exists_between h
  have often : ∀ᶠ n in 𝓕.𝒰, ∃ᶠ p in V.pads (w * 𝓕.unit n), ¬𝓕.term X Λ (n, p) ≤ b := by
    simp only [← not_eventually, Ultrafilter.eventually_not]
    exact fun k => h.not_ge (hullAt_le_of_eventually x.sourced w0 l k)
  have own (i : ℕ) := eventually_imp_distrib_left.2 fun z : 0 < (i : ℝ)⁻¹ => pads_of_eventually (𝓕 := 𝓕) (w := (w * 𝓕.unit ·)) (Eventually.mono x fun n x =>
    sharp.eventually_hull_le tame x (mul_pos w0 (u n)) (mul_pos z (u n)) (mul_nonneg (s n).le l) (mul_pos (sub_pos.2 lt) (s n)))
  refine (pads_of_frequently often).mp ?_
  filter_upwards [eventually_countable_forall.2 own, 𝓕.pads_over fun n => mul_pos w0 (u n)] with p own o often
  replace o := (o.1.mul x).sourced
  refine ge_of_tendsto ((tendsto_hullAt o l).comp tendsto_inv_nat) ((tendsto_inv_nat.eventually eventually_mem_nhdsWithin).mono fun i z =>
    le_hullAt_of_eventually o z l ?_)
  filter_upwards [own i z, often] with n own often
  filter_upwards [own] with q own
  replace own := div_le_div_of_nonneg_right own (s n).le
  simp only [add_div, mul_div_cancel_right₀ _ (s n).ne', div_div, ← mul_assoc _ _ Λ] at own
  simp only [term, Pi.mul_apply, not_le] at often ⊢; linarith

end SteinbergRankThree.Hodge.Growth
