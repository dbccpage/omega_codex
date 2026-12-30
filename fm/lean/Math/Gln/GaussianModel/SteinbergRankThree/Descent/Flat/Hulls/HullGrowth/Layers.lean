import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Volume.Powers.Concavity

namespace SteinbergRankThree.Descent.Pads.Thin
open GaussianFoundations GaussianFoundations.Galois Maass Hodge Hodge.Family Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Hodge.Variety Ω} {𝓢} {𝓕 : Family V 𝓢} {X Y K : ℕ → Sys Ω} {σ u c L W ρ : ℝ}

theorem sub_add_le (h : 𝓕.HasShare K X σ) (x : 𝓕.Over X) (y : 𝓕.Over Y) (u0 : 0 ≤ u) (l : 0 ≤ L) (full : u ≤ 𝓕.hull X u)
    (low : ∀ X, 𝓕.Over X → u ≤ 𝓕.hull X u → c ≤ 𝓕.hull (X * Y) L) : σ * 𝓕.hull (K * Y) L + (1 - σ) * c ≤ 𝓕.hull (X * Y) L := by
  obtain ⟨C, k, e, t⟩ := h.exists_source
  have x' : 𝓕.Over fun n => sys (X n).source (X n).kernel := by simpa
  have add := ((positivePartCovers_pieces x' k t).mul_right y).hull_nonneg (fun a _ => .mul (by
    fin_cases a
    exacts [x'.sourced, sourced_sys.2 (k.mono fun _ => And.left), sourced_sys.2 x.sourced]) y.sourced) l
  have eq : 𝓕.hull ((fun n => sys (C n) (X n).kernel) * Y) = 𝓕.hull (K * Y) := hull_congr (e.mono fun n e => by simp [e])
  simp [Fin.sum_univ_three, eq] at add
  obtain rfl | p := h.le_one.eq_or_lt
  · linarith
  replace p := sub_pos.2 p
  have share : Tendsto (fun n => exc (X n).source ((X n).kernel ⊔ C n) / exc (X n).source (X n).kernel) 𝓕.𝒰 (𝓝 (1 - σ)) := (t.const_sub 1).congr' (by
    filter_upwards [x', k] with n x c; rw [Hulls.exc_sup_eq_sub_of_le c.2, one_sub_div (Sys.over_sys.1 x).2.2.ne'])
  have q := hull_quotient x' (.of_forall fun _ => le_sup_left) share u0
  simp only [Sys.sys_source] at q
  have := low (fun n => sys (X n).source ((X n).kernel ⊔ C n)) (by
    filter_upwards [x', k, share.eventually_const_lt p] with n x k z
    obtain ⟨a, b, r⟩ := Sys.over_sys.1 x
    exact Sys.over_sys.2 ⟨a, V.field.sup b (V.le k.1), (div_pos_iff_of_pos_right r).1 z⟩) (by nlinarith)
  nlinarith

theorem mul_hull_le (x : 𝓕.Over X) (y : 𝓕.Over Y) (r : 0 ≤ ρ) (w : 0 ≤ W) (l : 0 ≤ L)
    (low : ∀ u ∈ Set.Icc 0 W, ∀ X, 𝓕.Over X → u ≤ 𝓕.hull X u → ρ * u ≤ 𝓕.hull (X * Y) L) : ρ * 𝓕.hull X W ≤ 𝓕.hull (X * Y) L := by
  refine le_of_forall_pos_le_add fun ε e => ?_
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt e ρ
  obtain ⟨j, big⟩ := exists_nat_ge (W / δ)
  suffices ∀ u ∈ Set.Icc 0 W, W ≤ u + j * δ → ∀ X, 𝓕.Over X → u ≤ 𝓕.hull X u → ρ * 𝓕.hull X W ≤ 𝓕.hull (X * Y) L + ε from
    this 0 ⟨le_rfl, w⟩ (by simpa using (div_le_iff₀ d).1 big) X x (hull_nonneg x le_rfl)
  clear big x
  induction j with intro u m le X x full
  | zero => grw [price_hull_le_parameter₄ x w, le, ← low u m X x full]; simpa using e.le
  | succ j ih =>
    have m' : min (u + δ) W ∈ Set.Icc 0 W := ⟨le_min (by linarith [m.1]) w, min_le_right ..⟩
    replace ih := ih _ m' (by rw [← min_add_add_right]; exact le_min (by push_cast at le; linarith) (le_add_of_nonneg_right (by positivity)))
    have near := min_le_left (u + δ) W
    generalize min (u + δ) W = v at *
    obtain ⟨p, b, late⟩ := exists_base (X := fun _ : Unit => X) fun _ => x
    have o := b.over.mul x
    obtain ⟨K, σ, k⟩ := exists_minimises o b.pos m'.1
    have h₁ := k.hull_le o b.pos m'.1 (late ()).hull_le_sub w
    grw [(late ()).hull_eq m'.1, price_hull_le_parameter₄ x m'.1] at h₁
    have h₂ := sub_add_le (X := (fun n => (p n).1) * X) k.toHasShare o y m.1 l (by rwa [b.null.mul_hull x m.1]) (low u m)
    rw [mul_assoc _ X, b.null.mul_hull (x.mul y) l] at h₂
    have h₃ : σ * (ρ * 𝓕.hull K W) ≤ σ * (𝓕.hull (K * Y) L + ε) := by
      obtain rfl | s := k.nonneg.eq_or_lt
      · simp
      grw [ih K (k.over o s) (k.hull_eq b (late ()) x m'.1 s).ge]
    have s := sub_nonneg.2 k.le_one
    linear_combination ρ * h₁ + h₂ + h₃ + (1 - σ) * (ρ * near + small.le)

end SteinbergRankThree.Descent.Pads.Thin
