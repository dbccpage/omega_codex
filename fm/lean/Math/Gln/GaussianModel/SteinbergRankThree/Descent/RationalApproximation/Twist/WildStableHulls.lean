import Gln.GaussianModel.SteinbergRankThree.Descent.RationalApproximation.Pieces.RationalHull

namespace SteinbergRankThree.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties Filter Topology RankTwoForms

variable {α : Type} [Fintype α] {Λ : α → ℝ} {b : ℝ}

theorem _root_.RankTwoForms.Change.sum_hull_le {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] [Complete Ω] [Complete Ω'] {V : Variety Ω (Fin 2)} {V' : Variety Ω' (Fin 2)}
    (e : Change V V') {X : α → Sys Ω'} {a} (c : α → ℝ) (x : ∀ j, (X j).Over V'.const V'.field) (p : ∀ i, 0 < a i) (l : ∀ j, 0 ≤ Λ j)
    (h : ∀ T : Sys Ω, T.Over V.const V.field → ∀ κ > 0, ∑ j, c j * (e.sys T * X j).hull V'.const (Λ j * κ) ≤ b * κ) :
    ∑ j, c j * V'.hull (X j) a (Λ j) ≤ b := by
  obtain ⟨B, one⟩ := V.family.exists_box (a := 1) (by simp)
  obtain ⟨T, κ, t, s, f⟩ := e.exists_fits x one p
  have t' := e.family.isPad t s
  have lim j := tendsto_hullIn (t'.box.even.over.mul (Variety.modest (x j)).over) t.unit_pos (l j)
  simp only [fun j => t'.hullIn_eq_hullAt (e.family.box one) (f j) (Variety.modest (x j)) (l j), V'.hullAt_family] at lim
  refine le_of_tendsto (tendsto_finsetSum _ fun j _ => (lim j).const_mul (c j)) (t.box.even.over.mono fun n o => ?_)
  simp only [← mul_div_assoc, ← Finset.sum_div]
  exact (div_le_iff₀ (t.unit_pos n)).2 (h _ o _ (t.unit_pos n))

variable {I : Type} {Ω Ω' : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Tensor (Ω' n)] [∀ n, Complete (Ω n)] [∀ n, Complete (Ω' n)]
  {𝓚 : Varieties Ω (Fin 2)} {𝓕 : Varieties Ω' (Fin 2)}

theorem _root_.RankTwoForms.Changes.sum_hull_le (e : Changes 𝓚 𝓕) (X : α → ∀ n, Sys (Ω' n)) (Λ c : α → ℝ) (x : ∀ j, 𝓕.Over (X j)) (l : ∀ j, 0 ≤ Λ j)
    (h : ∀ᶠ n in 𝓕.𝒰, ∀ T : Sys (Ω n), T.Over (𝓚.const n) (𝓚.field n) → ∀ κ > 0,
      ∑ j, c j * ((e.term n).sys T * X j n).hull (𝓕.const n) (Λ j * κ) ≤ b * κ) : ∑ j, c j * 𝓕.hull (X j) (Λ j) ≤ b := by
  have : (𝓝[{a : Fin 2 → ℝ | ∀ i, 0 < a i}] 0).NeBot := by
    simpa [Set.pi] using (nhdsWithin_pi_neBot (I := .univ) (s := fun _ : Fin 2 => Set.Ioi (0 : ℝ)) (x := 0)).2 fun _ _ => nhdsGT_neBot _
  refine le_of_tendsto (tendsto_finsetSum _ fun j _ => (tendsto_hullAt (x j) (l j)).const_mul (c j)) (eventually_nhdsWithin_of_forall fun a p => ?_)
  have w n i := mul_pos (p i) (𝓕.unit_pos n)
  have u n := pow_pos (𝓕.unit_pos n) (Fintype.card (Fin 2))
  have lim j : Tendsto (fun n => Stable.termHull 𝓕 n (X j n) a (Λ j)) 𝓕.𝒰 (𝓝 (𝓕.hullAt (X j) a (Λ j))) := by
    refine tendsto_nhds_limUnder ((isCompact_Icc (a := 0) (b := Λ j)).ultrafilter_le_nhds' (𝓕.𝒰.map _) ((x j).mono fun n o => ?_) |>.imp fun _ => And.right)
    have m := Pieces.hull_mem o (w n) (mul_nonneg (l j) (u n).le)
    exact ⟨div_nonneg m.1 (u n).le, (div_le_iff₀ (u n)).2 m.2⟩
  refine le_of_tendsto (tendsto_finsetSum _ fun j _ => (lim j).const_mul (c j)) ?_
  filter_upwards [h, eventually_all.2 x] with n h x
  simp only [Stable.termHull, ← mul_div_assoc, ← Finset.sum_div]
  refine (div_le_iff₀ (u n)).2 ((e.term n).sum_hull_le c x (w n) (fun j => mul_nonneg (l j) (u n).le) fun T t κ z => ?_)
  simpa only [mul_assoc] using h T t _ (mul_pos (u n) z)

end SteinbergRankThree.Descent
