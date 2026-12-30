import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.RootModule.ChainRank
import Gln.GaussianModel.SteinbergRankThree.Surface.Variety.Defs

namespace SteinbergRankThree.Picard.Modules.Lower

open GaussianFoundations Maass Divisor Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {β β' ψ φ E : Profile G} {u : ℝ} {V : Set G}

theorem FitsWideFrames.mono (s : FitsWideFrames S u φ) (l : ψ ≤ φ) : FitsWideFrames S u ψ :=
  ⟨(tsupport_subset l).trans s.1, (mul_le_mul_of_nonneg_left (peak_mono l) S.bound_pos.le).trans s.2⟩

theorem FitsWideFrames.smul (s : FitsWideFrames S 1 φ) (p : 0 < u) : FitsWideFrames S u (u • φ) :=
  ⟨(tsupport_smul_subset u φ).trans s.1, by rw [peak_smul, max_eq_left p.le]; nlinarith [s.2]⟩

variable (S) in
theorem eventually_thin_fitsWideFrames : ∀ᶠ φ in thin G, FitsWideFrames S 1 φ :=
  let ⟨_, m, w⟩ := S.exists_frame one_pos; (S.thin_fits m).mono fun _ f => ⟨f.small, w ▸ f.wide⟩

theorem margin_smul (m : Margin ψ β E) (p : 0 < u) : Margin (u • ψ) (u • β) (u • E) := fun g x a b => by
  simp only [Divisor.smul_apply, max_eq_left p.le, mul_pos_iff_of_pos_left p] at a b ⊢
  nlinarith [m g x a b]

theorem Cells.smul (c : Cells S 1 β ψ β' E) (p : 0 < u) : Cells S u (u • β) (u • ψ) (u • β') (u • E) :=
  let ⟨_, s, m, m'⟩ := c.margin
  have e : (u • β').star = u • β'.star := rfl
  ⟨c.first.smul p, c.step.smul p, c.last.smul p, e ▸ c.star.smul p, c.all.smul p, _, s.smul p, margin_smul m p, e ▸ margin_smul m' p⟩

theorem tendsto_star : Tendsto Divisor.star (thin G) (thin G) := Level.thin_bot (G := G) ▸ (⊥ : Level G).tendsto_star

theorem exists_pos {p : Profile G → Prop} (h : ∀ᶠ E in thin G, p E) : ∃ E, p E ∧ 0 < E 1 := by
  obtain ⟨χ, h, -, -, -, -, o, -⟩ := (⊥ : Level G).exists_flat_mem (Level.thin_bot (G := G) ▸ h) univ_mem one_pos
  obtain ⟨η, h, e⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨_, h, by simpa [o.self_of_nhdsSet 1 (one_mem _)] using e⟩

theorem lower_pos (p : 0 < E 1) : 0 < E.lower (E 1 / 2) 1 := by rw [lower_apply]; grind

variable (S) in
theorem exists_cells (g : G) (s : FitsWideFrames S 1 E) (p : 0 < E 1) : ∃ N ∈ 𝓝 g, ∃ t > 0, ∀ᶠ β in thin G, ∀ ψ : Profile G, tsupport ψ ⊆ N → ψ.peak ≤ t →
    ∀ u > (0 : ℝ), Cells S u (u • β) (g⁻¹ • u • ψ) ((Scaling.inner g).app (u • β)) (u • E) := by
  obtain ⟨C, i, p⟩ : ∃ C : Profile G, C.Inside E ∧ 0 < C 1 := ⟨_, inside_lower E (half_pos p), lower_pos p⟩
  obtain ⟨φ, j, p⟩ : ∃ φ : Profile G, φ.Inside C ∧ 0 < φ 1 := ⟨_, inside_lower C (half_pos p), lower_pos p⟩
  have t := (Scaling.inner g).tendsto_app_thin
  have t' := tendsto_star.comp t
  refine ⟨_, ((φ.continuous.comp (continuous_const_mul g⁻¹)).tendsto' g _ (by simp)).eventually_const_lt (half_lt_self p), _, half_pos p, ?_⟩
  filter_upwards [eventually_thin_fitsWideFrames S, t.eventually (eventually_thin_fitsWideFrames S), t'.eventually (eventually_thin_fitsWideFrames S), t'.eventually i.margin_left, j.margin_right] with β a b c m m' ψ n k u p
  have l : g⁻¹ • ψ ≤ φ := fun x => by
    by_cases z : ψ (g * x) = 0
    · simp [z]
    simpa using ((ψ.le_peak (g * x)).trans k).trans (le_of_lt (n (subset_tsupport _ z)))
  have s' := s.mono i.le
  rw [Scaling.app_smul]
  exact Cells.smul (ψ := g⁻¹ • ψ) ⟨a, s'.mono (l.trans j.le), b, c, s, _, s', margin_mono m' l le_rfl le_rfl, m⟩ p

end SteinbergRankThree.Picard.Modules.Lower
