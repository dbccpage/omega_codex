import Gln.GaussianModel.RankTwo.MainComponent.RaisingExponents.CastelnuovoBound
import Gln.GaussianModel.Foundations.Slopes.ConvexAnalysis

noncomputable section
namespace RankTwoForms.Component
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Filter Topology MeasureTheory Surface

variable {K : Lin} [Tensor K] [ValuedField K] {P I : Type} {𝓢 : Surface K P} {𝒰 : Ultrafilter I} {κ : I → ℝ} {N : Fam K P I} {m m' : Level} {a b k t : ℝ}
  [Unbounded (𝒰 : Filter I)] [Rows 𝓢 𝒰] [Maximum 𝓢 𝒰]

private theorem density_mono : Monotone (density a b k) := fun _ _ h =>
  mul_le_mul (posPart_mono (by linarith)) (posPart_mono (by linarith)) (posPart_nonneg _) (posPart_nonneg _)

theorem Surface.IsFrame.raise_le (h : 𝓢.IsFrame 𝒰 N.familySample κ a b) (hk : 0 ≤ k) (hm : 0 ≤ m) (hm' : 0 ≤ m') (u : m' ≤ t) :
    𝓢.dim 𝒰 κ N N.lat (m ⊔ m') k ≤ 𝓢.dim 𝒰 κ N N.lat m k + density a b k t * ∫ Λ, max (m' Λ - m Λ) 0 := by
  have e := h.sized
  have j := e.isLargest m k
  have d := e.dim_max j le_rfl m' k
  have : 0 ≤ density a b k t := mul_nonneg (posPart_nonneg _) (posPart_nonneg _)
  rw [max_self, inf_of_le_right j.le] at d
  grw [d, h.dim_le_density j.snd hk hm' u, e.share_le_add j.le m' m, j.points, zero_add]

theorem Surface.IsFrame.raise (h : 𝓢.IsFrame 𝒰 N.familySample κ a b) (hk : 0 ≤ k) (hm : 0 ≤ m) (l : m ≤ m') :
    𝓢.dim 𝒰 κ N N.lat m' k ≤ 𝓢.dim 𝒰 κ N N.lat m k + ∫ Λ, ∫ τ in m Λ..m' Λ, density a b k τ := by
  obtain ⟨T, p, u, -⟩ := exists_bound m' 0
  let n (t : ℝ) : Level := m ⊔ m' ⊓ t
  have := HarderNarasimhanLattice.le_of_increments (f := fun t => 𝓢.dim 𝒰 κ N N.lat (n t) k - ∫ Λ, ∫ τ in m Λ..n t Λ, density a b k τ) (m := density a b k) p.le fun s t p o _ => by
    have x := h.raise_le (m := n s) (m' := m' ⊓ t) hk (le_sup_of_le_left hm) (le_inf (hm.trans l) fun _ => p.trans o) inf_le_right
    rw [show n s ⊔ m' ⊓ t = n t by rw [sup_assoc, sup_of_le_right (inf_le_inf_left m' (show (s : Level) ≤ t from fun _ => o))]] at x
    have i (t) := Level.integrable_comp₂ m (n t) fun x y => ∫ τ in x..y, density a b k τ
    have y := integral_mono ((i s).add ((Level.integrable_comp₂ (m' ⊓ t) (n s) fun x y => max (x - y) 0).const_mul (density a b k t)))
      ((i t).add (integrable_const ((t - s) * (density a b k t - density a b k s)))) fun Λ => by
        have d := density_mono (a := a) (b := b) (k := k)
        have z := mul_nonneg (sub_nonneg.2 o) (sub_nonneg.2 (d o))
        have v (t) : n t Λ = max (m Λ) (min (m' Λ) t) := rfl
        simp only [Pi.add_apply]
        rw [show max ((m' ⊓ (t : Level)) Λ - n s Λ) 0 = n t Λ - n s Λ by change max (min _ t - _) _ = _; grind,
          ← intervalIntegral.integral_add_adjacent_intervals (b := n s Λ) (c := n t Λ) d.intervalIntegrable d.intervalIntegrable]
        obtain e | ⟨e₁, e₂, e₃⟩ : n s Λ = n t Λ ∨ s ≤ n s Λ ∧ n s Λ ≤ n t Λ ∧ n t Λ ≤ t := by grind
        · simpa [e]
        have := intervalIntegral.integral_mono_on (μ := volume) e₂ intervalIntegrable_const d.intervalIntegrable fun _ h => d (e₁.trans h.1)
        simp only [intervalIntegral.integral_const, smul_eq_mul] at this
        nlinarith [d o]
    rw [integral_add' (i s) ((Level.integrable_comp₂ _ _ fun x y => max (x - y) 0).const_mul _), integral_add' (i t) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul] at y
    linarith
  rw [show n T = m' by simp only [n, inf_of_le_left u, sup_of_le_right l], show n 0 = m from sup_of_le_left (inf_le_of_right_le hm)] at this
  simpa using this

instance : OppositeSectionBounds 𝓢 𝒰 where
  dim_le_row := IsFrame.dim_le_row
  raise := IsFrame.raise
  dim_le {N κ a b Y k m c} h g hk hm hc u := by
    obtain ⟨_, ⟨Λ, rfl⟩, t⟩ := Set.exists_max_image _ id m.finite_range (Set.range_nonempty m)
    have t : m ≤ (m Λ : ℝ) := fun x => t _ ⟨x, rfl⟩
    refine (h.dim_le_density g hk hm t).trans ?_
    obtain n | n := le_or_gt (m Λ) 0
    · simp [share_of_nonpos g.le fun x => (t x).trans n]
    · exact mul_le_mul_of_nonneg_right (u Λ n) (h.flat.share_nonneg g.le m)

end RankTwoForms.Component
