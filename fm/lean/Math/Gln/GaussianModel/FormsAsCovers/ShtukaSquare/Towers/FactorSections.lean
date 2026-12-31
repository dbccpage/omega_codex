import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.RatioField
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.DirectImage.Product

noncomputable section
namespace FormsAsCovers.Blur.True
open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology Grand Grand.Variety
open Submodule (span subset_span span_le)
open scoped Pointwise ENNReal
variable {K F₁ F : Type} [OpField K] [OpField F₁] [OpField F] [Consts K F₁] [Consts K F] [Consts F₁ F] [Serves K F₁] [Serves K F] {d : ℕ} [NeZero d]
  {y : F₁ →ₒ F} {X : Tower K F₁ late Unit d} (h : IsSquare K y) {s s' : UltraPower F₁ late}

theorem IsSquare.tens_mem {a : Fin 2 → ℝ} (m : s ∈ X.𝒜 fun _ => a 0) (m' : s' ∈ X.𝒜 fun _ => a 1) :
    ev (UltraPower.map late y s) * od (UltraPower.map late (emb F₁ F) s') ∈ (h.prod X tendsto_id tendsto_id).𝒜 a := by
  obtain ⟨s, rfl⟩ := UltraPower.mk_surjective late s
  obtain ⟨s', rfl⟩ := UltraPower.mk_surjective late s'
  rw [UltraPower.map_mk, UltraPower.map_mk, ev_mk, oddEmbedding_mk, ← map_mul]
  refine Tower.mem_of_rat _ fun t _ => Tower.mk_im_le _ fun ε e => ?_
  let v (j) := X.len ((fun _ => a j) + real fun _ => t j)
  obtain ⟨η, z, small⟩ : ∃ η > 0, (η + (v 1 + η)) * η + (v 0 + η) * η + 5 * η < ε := ((Continuous.tendsto (by fun_prop) _).eventually_lt_const (by simpa)).exists_gt
  have one {s j} (m : UltraPower.mk late s ∈ X.𝒜 fun _ => a j) : ∀ᶠ n in late, ∀ᶠ i in late, letI P := X.pad (fun _ => approx (a + real t) n j) i
      Close K η (X.κ i * η) (tens {s n} (X.pad (fun _ => approx (real t) n j) i)) (od '' P) ∧ Close K η (X.κ i * (v j + η)) (od '' P) ∅ := by
    have := (X.Rk_le_iff (s := fun _ : Unit => s) (s' := fun _ : Unit => 1) (t := fun _ => real fun _ => t j) (t' := fun _ => (fun _ => a j) + real fun _ => t j) le_rfl).1
      (by simpa using Rk.eq_zero (X.mem_𝒜.1 m _)) η z
    simp only [Tower.row, iUnion_const, Pi.one_apply, singleton_one, one_tens, zero_add] at this
    exact (this.and (eventually_pair_iff_eventually_eventually.1 (stable_close (X.stable_real ((fun _ => a j) + real fun _ => t j)) (X.len_nonneg _) z))).mono fun _ h => h.1.and h.2
  filter_upwards [one m, one m'] with n m m'
  filter_upwards [m, m'] with i m m'
  have := (m.1.hom y h.y_emb).tens₂ (m'.1.hom _ h.x_emb) (image_empty y ▸ m.2.hom y h.y_emb) (image_empty (emb F₁ F) ▸ m'.2.hom _ h.x_emb)
  have one : (1 : Set F) = tens 1 1 := by simp [one_tens, Set.singleton_one]
  change excess K (X.κ i * X.κ i : ℕ) (tens {ev (y (s n)) * od (emb F₁ F (s' n))} (X.pad₂ y _ _ i i)) (od '' X.pad₂ y _ _ i i) ≤ ε
  rw [← one_tens, one, Tower.pad₂, Tower.pad₂, ← tens_pair, excess_middle]
  simp only [← one_tens, image_tens, Set.image_one, map_one, image_singleton] at this
  exact (Close.excess (this.weaken le_rfl (by push_cast; linarith)) (by have : 0 ≤ v 0 := X.len_nonneg _; have : 0 ≤ v 1 := X.len_nonneg _; positivity)).trans small.le

theorem IsSquare.map_mem {t : ℝ} (m : s ∈ X.𝒜 fun _ => t) :
    UltraPower.map late y s ∈ (h.prod X tendsto_id tendsto_id).𝒜 ![t, 0] ∧ UltraPower.map late (emb F₁ F) s ∈ (h.prod X tendsto_id tendsto_id).𝒜 ![0, t] := by
  have one : 1 ∈ X.𝒜 0 := by simpa only [map_one] using X.const_mem 1
  have back {s a} (J) (m : move J s ∈ (h.prod X tendsto_id tendsto_id).𝒜 a) : s ∈ (h.prod X tendsto_id tendsto_id).𝒜 a :=
    let ⟨g, e⟩ := exists_move_eq J s; by simpa only [e, inv_smul_smul] using Tower.smul_mem_𝒜 g⁻¹ m
  exact ⟨back GaussianFoundations.TestsBoundedBy.even (by simpa only [map_one, mul_one] using! h.tens_mem (a := ![t, 0]) m one),
    back GaussianFoundations.TestsBoundedBy.odd (by simpa only [map_one, one_mul] using! h.tens_mem (a := ![0, t]) one m)⟩

end FormsAsCovers.Blur.True
