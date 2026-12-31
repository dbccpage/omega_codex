import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Windows.UniformRank

noncomputable section
namespace SteinbergRankThree.Separation
open GaussianFoundations Lin.Sub Filter Topology
open scoped Pointwise

theorem exists_test_dist (L : Lin) [Ranked L] : ∃ Y, ∀ X : Fin 2 → L.Sub Unit, dist (X 0) (X 1) = 2 * exc (pi X) Y - rk (X 0) - rk (X 1) := by
  let f : Mat (Fin 2 × Unit) Unit := .pull (0, ·) + .pull (1, ·)
  refine ⟨ker f, fun X => ?_⟩
  have e : (pi X).map f = X 0 ⊔ X 1 := by
    ext x
    simp only [Lin.Sub.mem_map, Lin.Sub.mem_sup, Lin.Sub.mem_pi, Fin.forall_fin_two, f, Mat.add_app, Mat.pull_app]
    exact ⟨fun ⟨z, m, e⟩ => ⟨_, m.1, _, m.2, e⟩, fun ⟨a, m, b, m', e⟩ => ⟨fun p => ![a, b] p.1 p.2, ⟨m, m'⟩, e⟩⟩
  linarith [excess_eq_rank_sub_rank_inf₂ (pi X) (ker f), e ▸ rk_exact f (pi X), dist_eq_rk (X 0) (X 1), rk_sup_add_inf (X 0) (X 1)]

namespace Coords
variable [Datum] {K : Lin} [Tensor K] {𝒞 : Coords K} {ι : Type} {δ : ℝ}

def Gauge.spread (P : Val K) (Γ : 𝒞.Gauge ι (Fin 2)) (y : ι → CMPoint) (u : ι → Addr) : ℝ :=
  mean Γ.outer fun t => mean Γ.inner fun v => dist (P.red ((Γ.letter 0).val y (u · + t) v)) (P.red ((Γ.letter 1).val y (u · + t) v))

variable [Fintype ι] (al : 𝒞.IsAlgebraic) {ch : 𝒞.Charts ι}

theorem Gauge.Even.apart {P y c κ} {Γ : 𝒞.Gauge ι (Fin 2)} (e : Γ.Even y (δ / 8))
    (h : ch.Sep P y c κ fun u s => ∃ Y, Continuous Y ∧ ∀ u' ∈ s, Γ.result P y Y u' + δ / 4 ≤ Γ.result P y Y u) :
    ch.Apart P y c κ fun u u' => Γ.spread P y u' + δ ≤ Γ.spread P y u := by
  obtain ⟨Y, hY⟩ := exists_test_dist P.L.Res
  choose α e using e
  have k u : |Γ.spread P y u - 2 * Γ.result P y (fun _ => Y) u + α 0 + α 1| ≤ δ / 4 := by
    have k t v := hY fun j => P.red ((Γ.letter j).val y (u · + t) v)
    simp only [P.rk_red] at k
    have s R {f g : Addr → ℝ} (a : Continuous f) (b : Continuous g) : mean R (fun t => f t - g t) = mean R f - mean R g := mean_sub
    simp (disch := fun_prop) only [spread, result, k, s, mean_const_mul]
    have a := abs_le.1 (e 0 u)
    have b := abs_le.1 (e 1 u)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  exact .of_sep h fun u => ⟨fun _ => Y, continuous_const, fun u' m => by linarith [m.out, abs_le.1 (k u), abs_le.1 (k u')]⟩

include al in
variable (ch) in
theorem Charts.apart_spread (e : 0 < δ) : ∃ C, ∃ V ∈ 𝓝 (0 : Addr), ∀ᶠ R in atTop, ∀ (P y c κ ρ) (l : Fin 2 → 𝒞.Letter ι), 0 ≤ κ →
    (∀ j, (l j).coord = 𝒞.ruler ∧ ∀ v ∈ c, v * (l j).isogeny.1.1 ∈ V + 𝒞.periods 𝒞.ruler) → (∀ i j, (l i).degree ≤ κ * Real.exp (l j).scale) →
    ch.Apart P y c (C * κ) fun u u' => Gauge.spread P ⟨l, R, ρ⟩ y u' + δ ≤ Gauge.spread P ⟨l, R, ρ⟩ y u := by
  obtain ⟨η, η0, C, -, V, hV, h⟩ := ch.test (fun _ : Fin 2 => 𝒞.ruler) (show 0 < δ / 4 by positivity)
  refine ⟨C, V, hV, ?_⟩
  filter_upwards [al.eventually_even ι (fun _ : Fin 2 => 𝒞.ruler) η0, al.eventually_even ι (fun _ : Fin 2 => 𝒞.ruler) (show 0 < δ / 8 by positivity)]
    with R a b P y c κ ρ l k0 m d
  exact (b l ρ y (m · |>.1)).apart (h P y c κ _ (a l ρ y (m · |>.1)) k0 m d)

end Coords
end SteinbergRankThree.Separation
