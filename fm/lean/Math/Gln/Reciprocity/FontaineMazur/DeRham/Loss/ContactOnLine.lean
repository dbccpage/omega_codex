import Gln.Reciprocity.FontaineMazur.DeRham.Loss.Colength
import Gln.Reciprocity.FontaineMazur.DeRham.Loss.Pullback
import Gln.Reciprocity.FontaineMazur.JetTransfer.Pencil.Bezout
import Gln.Reciprocity.FontaineMazur.JetTransfer.ContactComparison

noncomputable section

open Filter Topology Polynomial NumberField IsDedekindDomain MetricLattice FontaineMazurTheory.Format
open RealFiltration (const)
open scoped BigOperators

namespace FontaineMazurTheory.DeRham.Jet

variable {α β Γ : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] [Fintype Γ] [Nonempty Γ] {Λ : DepthSpace}
  {G : Ground Λ} {F : Type} [Field F] [NumberField F] {P : PrimeDepths Λ} {V : FieldDepths P F} (Φ : Formats G V)
  {𝔭 : HeightOneSpectrum (𝓞 F)}

theorem con_line [DecidableEq Γ] {z : Γ → 𝓞 F} {𝔡 b : ℕ} {r : 𝓞 F} (hz : HasDifferent 𝔭.asIdeal z 𝔡)
    (mem : r ∈ 𝔭.asIdeal ^ b) (notMem : r ∉ 𝔭.asIdeal ^ (b + 1)) {y : Γ → RealFiltration G.Sub} {a δ : ℝ}
    (pos : 0 < a) (hy : ∀ γ, y γ ∈ Set.Icc (const (-a)) (const 0)) (hδ : 2 * 𝔡 * a < δ) : ∀ᶠ n : ℝ in atTop,
    n / Fintype.card Γ * Transfer.con (δ • V 𝔭) .univ (fun γ => Transfer.sections (Φ.lineSub n (.some (z γ))) (y γ)) =
      colen Φ 𝔭 a (disc 𝔭.asIdeal z r) y - size (V 𝔭) * (b / 2 * 𝔼 γ, ‖y γ‖ ^ 2) := by
  have δ0 : 0 < δ := hδ.trans_le' (by positivity)
  have hd : 0 < δ • V 𝔭 := depth_pos_iff.2 δ0
  have hΔ : 0 < (δ + b * a) • V 𝔭 := depth_pos_iff.2 (by positivity)
  filter_upwards [eventually_gt_atTop (Fintype.card Γ * a)] with n large
  have hn : 0 < n := large.trans' (by positivity)
  have jets : Transfer.IsJets a n⁻¹ fun γ => Φ.lineSub n (.some (z γ)) :=
    Φ.line_sub hn ▸ Transfer.Plane.isJets_line (Φ.line hn) (OnePoint.coe_injective.comp (Taylor.injective hz)) large.le
  have dim (γ) : 1 - val (Transfer.sections (Φ.lineSub n (.some (z γ))) (y γ)) = -n⁻¹ * ∫ s, s ∂(y γ).law := by
    rw [Transfer.sections, G.tensor.val_along _ fun _ _ le => jets.antitone γ (neg_le_neg le),
      Taylor.integral_quadratic (hy γ) (f := fun t => val (Φ.lineSub n (.some (z γ)) t)) 1 n⁻¹ 0 fun t h => by
        exact (jets.val_eq γ h.1 h.2).trans (by ring)]
    ring
  have key := Taylor.val_iInf_sections Φ pos δ0 hΔ hy hz (.of_mem mem notMem) hδ large hd
  rw [Bundle.Red.val_lat, G.dim_eq] at key
  rw [Transfer.con_eq hd, jets.dependence_eq pos.le _ G.tensor.left (by simp) fun γ =>
    Transfer.le_sections (RealFiltration.const_le_iff.1 (hy γ).1 _ le_rfl) _, Transfer.dependence]
  simp only [Transfer.val_red_top, Bundle.val_reduce, dim, Finset.inf_univ_eq_iInf]
  rw [sub_zero, sub_sub_eq_add_sub, add_sub_assoc, mul_add, key, show size (δ • V 𝔭) = δ * size (V 𝔭) by simp]
  simp only [Taylor.val_filled_whole Φ pos δ0 hΔ hy, ← Finset.mul_sum, Finset.sum_sub_distrib, colen, V.size_eq,
    Fintype.expect_eq_sum_div_card]
  field_simp
  ring

end FontaineMazurTheory.DeRham.Jet
