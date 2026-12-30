import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Windows.Defs

namespace SteinbergRankThree.Separation
open GaussianFoundations Filter Topology
open scoped Pointwise

variable [Datum] {K : Lin} [Tensor K] {𝒞 : Coords K} {η : ℝ}

theorem eventually_levelCell_mul {V : Set Addr} (h : V ∈ 𝓝 0) (μ : Addr) :
    ∀ᶠ r in 𝓝[>] 0, ∀ (N) (S : Set Addr), (∀ v ∈ Addr.lattice N, v * μ ∈ S) → ∀ v ∈ levelCell N r, v * μ ∈ V + S := by
  obtain ⟨s, p, k⟩ := exists_re_mem ((continuous_mul_const μ).tendsto' 0 0 (zero_mul _) h)
  filter_upwards [Ioo_mem_nhdsGT p] with r l N S a v m
  exact ⟨_, k (realPart₂ v) (m.2.trans l.2).le, _, a _ (addrFinitePart_mem_lattice.2 m.1), by simp [← add_mul]⟩

namespace Coords.IsAlgebraic
variable (al : 𝒞.IsAlgebraic)
include al

theorem eventually_rk (a) (e : 0 < η) : ∀ᶠ R in atTop, ∀ y s u u',
    mean R (fun v => rk (𝒞.val a y s (u + v))) ≤ mean R (fun v => rk (𝒞.val a y s (u' + v))) + η :=
  (al.even a e).mono fun _ h y s _ u' => mean_le fun _ _ => h y s u' _

theorem eventually_even (ι : Type) {J : Type} [Finite J] (a : J → 𝒞.A) (e : 0 < η) :
    ∀ᶠ R in atTop, ∀ (l : J → 𝒞.Letter ι) ρ y, (∀ j, (l j).coord = a j) → Gauge.Even ⟨l, R, ρ⟩ y η := by
  filter_upwards [eventually_all.2 fun j => al.eventually_rk (a j) e] with R h l ρ y k j
  refine ⟨mean R fun v => rk ((l j).val y 0 v), fun u => abs_mean_sub_const_le fun t _ => ?_⟩
  simp only [Letter.val, k, abs_sub_le_iff, sub_le_iff_le_add']
  exact ⟨h .., h ..⟩

end Coords.IsAlgebraic
end SteinbergRankThree.Separation
