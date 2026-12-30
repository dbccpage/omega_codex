import Gln.GaussianModel.SteinbergRankThree.Surface.Polarisation
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Padding.Main
noncomputable section
namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} (v : S.Var) {U : Level G}

theorem isAdditive (u : S.nhd ∈ 𝓝ˢ (U : Set G)) : (v.polarised U u).IsAdditive := by
  intro η p w pw w' pw' i j Λ l δ d
  have d' := half_pos d
  obtain ⟨t, pt, t₁, t₂, t₃⟩ : ∃ t > 0, t < η ∧ 14 * (η + i * w + j * w') * t < δ / 2 ∧
      (η + i * w + j * w' + 2 * t) ^ 2 < (η + i * w + j * w') ^ 2 + δ / 2 := by
    refine Eventually.exists_gt (.and ?_ (.and ?_ ?_)) <;> exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa)
  have thin (n : ℕ) : ∀ᶠ α : Profile G in U.thin, S.bound * (n * α.peak) ≤ t / 2 :=
    ((U.tendsto_peak.const_mul _).const_mul _).eventually (ge_mem_nhds (by simpa))
  refine eventually_pads.2 fun T' m' e' => ?_
  filter_upwards [S.level_fits u (v.subset m'), U.thin_fixes, U.thin_ne_zero, thin j] with α' f' x' z' a'
  refine eventually_pads.2 fun T m e => ?_
  filter_upwards [S.level_fits u (v.subset m), U.thin_fixes, U.thin_ne_zero, thin i] with α f x z a
  refine eventually_pads.2 fun L n k => ?_
  have s : v.Leaves (ι := Fin i ⊕ Fin j) U (Sum.elim (fun _ => T) fun _ => T') (Sum.elim (fun _ => α) fun _ => α') := by
    constructor <;> rintro (_ | _) <;> assumption
  obtain ⟨c, hc⟩ : ∃ c, c = S.bound * (i * α.peak + j * α'.peak) := ⟨_, rfl⟩
  have c₀ : 0 ≤ c := by have := S.bound_pos; have := α.peak_nonneg; have := α'.peak_nonneg; rw [hc]; positivity
  have c₁ : c ≤ t := by linarith
  have width := s.width.mono (w' := i * w + j * w' + 2 * c) (by simp [e, e']; linarith)
  filter_upwards [s.le_hull (w := η + i * w + j * w') (p := c) u p (by simp [e, e', add_assoc]) (by simp [hc]) (by linarith) d',
    width.hull_le u p (ε := δ / 2 / (1 + Λ)) (by positivity), U.thin_ne_zero] with β lo hi b
  replace b := Divisor.area_pos.2 b
  replace lo := min_comm Λ _ ▸ lo L n k Λ l.le
  replace hi := hi L n k Λ l.le
  have le := (le_div_iff₀' b).1 (Sys.hull_le (Sys.source_mem_mul (v.source_pad n β) width.over.source) (div_pos l b).le)
  simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Fin.prod_const, ← mul_assoc] at lo hi le
  grw [← c₁] at t₂ t₃
  rw [one_div_mul_eq_div, div_div_eq_mul_div, div_one, polarised_const, abs_sub_le_iff, sub_le_comm, le_min_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith [div_mul_cancel₀ (δ / 2) (show 1 + Λ ≠ 0 by positivity)]

end SteinbergRankThree.Surface.Var
