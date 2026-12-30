import Gln.GaussianModel.RankTwo.Square.Kernels.Profile
import Gln.GaussianModel.RankTwo.Square.Tilings

namespace RankTwoForms.Square.Interpolation
open Filter Topology MeasureTheory Set Real

theorem nonpos_of_strips {ξ : Posn} {Λ δ C : ℝ} {φ} {G : (Posn → ℝ) → ℝ} (p : Profile φ) (le : φ ≤ strip ξ Λ δ) (Λ₀ : 0 < Λ) (Λ₁ : sideOf Λ ≤ 2⁻¹) (d : 0 < δ) (c : 0 ≤ C) (zero : G 0 ≤ 0)
    (lip : ∀ φ ψ, Profile φ → Profile ψ → G φ ≤ G ψ + C * ∫ σ, |φ σ - ψ σ|)
    (add : ∀ φ ψ, Profile φ → Profile ψ → φ ⊓ ψ = 0 → G (φ + ψ) ≤ G φ + G ψ)
    (strips : ∀ ℓ N (x : Fin N → Posn), Tiling Λ ℓ x → ∀ j h, 0 < h → h ≤ δ → G (strip (ξ + x j) ℓ h) ≤ 0) : G φ ≤ 0 := by
  refine le_of_forall_pos_le_add fun ε e => ?_
  obtain ⟨η, e, small⟩ := exists_pos_mul_lt e (C * (Λ + 1))
  have : (volume : Measure Posn).Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  obtain ⟨g, k, near, cg, ig⟩ := p.integrable.exists_hasCompactSupport_integral_sub_le e
  obtain ⟨r, r0, u⟩ := Metric.uniformContinuous_iff_le.1 (k.uniformContinuous_of_continuous cg) η e
  obtain ⟨m, m₁, short⟩ := ((eventually_ge_atTop 1).and ((tendsto_const_div_atTop_nhds_zero_nat (sideOf Λ)).eventually_le_const r0)).exists
  obtain ⟨x, f⟩ := exists_tiling Λ₀ Λ₁ m₁
  rw [← sideOf_div_pow Λ₀.le Λ₁ (mod_cast m₁)] at short
  generalize Λ / _ = ℓ at short f
  let ψ j := strip (ξ + x j) ℓ (max 0 (min δ (g (ξ + x j))))
  have q j : Profile (ψ j) := profile_strip (le_max_left ..)
  have one j : G (ψ j) ≤ 0 := by
    obtain z | z := (le_max_left 0 (min δ (g (ξ + x j)))).eq_or_lt
    · simpa only [ψ, ← z, strip_zero]
    exact strips ℓ _ x f j _ z (by simp [d.le])
  have many (J : Finset _) : G (∑ j ∈ J, ψ j) ≤ 0 := by
    induction J using Finset.cons_induction with
    | empty => simpa
    | cons j J n ih =>
      rw [Finset.sum_cons, add_comm]
      exact (add _ _ (.sum fun j _ => q j) (q j) (sum_inf_eq_zero (q j).nonneg fun i m =>
        strip_inf_strip (le_max_left ..) (le_max_left ..) (f.disjoint ξ (ne_of_mem_of_not_mem m n)))).trans (add_nonpos ih (one j))
  have i := (profile_strip (ξ := ξ) (ℓ := Λ) e.le).integrable
  have close : ∫ σ, |φ σ - (∑ j, ψ j) σ| ≤ ∫ σ, ‖φ σ - g σ‖ + strip ξ Λ η σ := by
    refine integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) ((p.integrable.sub ig).norm.add i) ((f.ae_eq ξ).mono fun σ h => ?_)
    have a := p.nonneg σ; have b := le σ
    dsimp only; rw [Finset.sum_apply]
    by_cases m : σ ∈ boxAt ξ Λ
    · obtain ⟨j, h⟩ := mem_iUnion.1 (h.mpr m)
      have c := u ((dist_lt_of_mem_boxAt h).le.trans short)
      rw [Fintype.sum_eq_single j fun i n => strip_of_notMem (disjoint_right.1 (f.disjoint ξ n) h)]
      simp only [ψ, strip_of_mem h, strip_of_mem m, Real.dist_eq, norm_eq_abs] at b c ⊢; clear * - a b c; grind
    · rw [Finset.sum_eq_zero fun j _ => strip_of_notMem (mt (f.subset ξ j ·) m)]
      simp only [strip_of_notMem m] at b ⊢; simp [b.antisymm a]
  rw [integral_add (f := fun σ => ‖φ σ - g σ‖) (p.integrable.sub ig).norm i, show ∫ σ, strip ξ Λ η σ = _ from mass_strip Λ₀.le] at close
  grw [lip _ _ p (.sum (s := .univ) fun j _ => q j), close, near, many]; linarith

end RankTwoForms.Square.Interpolation
