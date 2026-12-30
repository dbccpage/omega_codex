import Gln.Reciprocity.FontaineMazur.Cover.Product.Defs
import Gln.Reciprocity.FontaineMazur.Cover.Sections.Existence

noncomputable section

open MeasureTheory Real Set Filter Topology MetricLattice

namespace FontaineMazurTheory.Cover

open Bundle

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Places P law} {E E' T : Bundle Λ} {d d' ε : ℝ} {S : (Pt K → ℝ) → E.Sub} {S' : (Pt K → ℝ) → E'.Sub}
  {a c : ℝ → ℝ} {L D : Pt K → ℝ}

theorem IsWeakCurve.eventually_exists_isDiagonal (hS : IsWeakCurve V d S) (hS' : IsWeakCurve V d' S')
    (X : Scales ℕ) [X.IsFar] [law.Along X] (t : Tensor E E' T) (pos : 0 < ε) :
    ∀ᶠ Δ in thin K, ∃ U, X.IsDiagonal d S d' S' t ε Δ U := by
  have := hS'.isSpace
  have hd := hS.pos
  have hd' := hS'.pos
  obtain ⟨η, hη, small⟩ := exists_pos_mul_lt pos (d' + 1)
  obtain ⟨C, hC, sections⟩ := hS.exists_sections_of_near (X := X) t hη
  have a : ∀ᶠ κ in 𝓝 (0 : ℝ), η * ((d' + κ) * (1 + κ)) + C * κ < ε :=
    ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by linarith)
  have b : ∀ᶠ κ in 𝓝 (0 : ℝ), η + (d' + κ) * (1 + κ) + (1 + d) * C * κ < d' + ε :=
    ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by linarith [mul_pos hd' hη])
  obtain ⟨κ, hκ, a, b⟩ := (a.and b).exists_gt
  filter_upwards [Sections.thin_val X hS', hS'.eventually_exists_isFibre X hκ, hS'.eventually_nearNeutral hκ]
    with Δ ⟨hΔ, hz, eq, _⟩ ⟨Y, fibre⟩ low
  have height : Y.DegGE (-((d' + κ) * (1 + κ) * (deg Δ / d'))) := ⟨fibre.slopesLE.finDeg_left, by
    have := fibre.slopesLE.deg_le
    rw [IsNeutral.deg_top, Bundle.val_top, IsSpace.dim_eq] at this
    linarith [mul_le_mul_of_nonneg_left (abs_le.1 fibre.abs_codim_sub_le).2 (add_pos hd' hκ).le]⟩
  obtain ⟨Γ, rank, codim, near⟩ := sections (hS'.isRational X hΔ) height (mul_pos hκ hz) fibre.dist_le
  obtain ⟨U, near, low⟩ := near low
  replace a := mul_lt_mul_of_pos_right a hz
  replace b := mul_lt_mul_of_pos_right b hz
  have : 0 ≤ η * ((d' + κ) * (1 + κ)) * (deg Δ / d') := by positivity
  rw [eq] at codim
  refine ⟨U, ?_, ⟨Γ, by linarith, by linarith⟩, low.mono (by linarith)⟩
  linarith [mul_le_mul_of_nonneg_left (abs_le.1 ((abs_val_sub_val_le ..).trans near)).1 hd.le]

end FontaineMazurTheory.Cover
