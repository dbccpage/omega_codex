import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.InteriorAlongRays.ThetaPolarisationTranslates
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Polytopes.GenericPlaces

namespace FormsAsCovers.Summit.Total
open Filter Topology Grand Grand.Limit FormsAsCovers.Graph FormsAsCovers.Period FormsAsCovers.Cover.Model NumberField Robustness.Polytopes
open GaussianFoundations (Lin World)
open FormsAsCovers.Blur.Hodge (height)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] {𝓖 : Grand.Setting L n}
  {𝓗 : Grand.Setting L (Graph.base n)} {S : Surface L n} (T : Total 𝓖 𝓗 S)

local notation "𝔠" => fun p => Pair.chain (Prod.fst (place T p))

theorem exists_weak_le : ∃ C ≥ 0, ∀ᶠ p in along (point 𝔠), ∀ g : Special n, weak (g • p) ≤ C * height 1 (resGL n g.toGL • 𝔠 p) := by
  obtain ⟨φ, -, le, C, sum⟩ := T.places.order
  have cost := Blur.Hodge.cost_heightConstant_nonneg (n := n) (a := 1)
  refine ⟨max (3 * Blur.Hodge.cost n 1 * C) 0, le_max_right .., ?_⟩
  filter_upwards [T.generic, eventually_countable_forall.2 fun i => T.along_val (φ i)] with p k e g
  replace e (i) : Over.val (T.place (g • p)) (φ i) = (resGL n g.toGL • 𝔠 p).val (φ i).1.1 := by
    have := e i
    rw [T.moves.eq]
    simp only [Over.val, Pair.val, AddMonoidHom.coprod_apply, Prod.map, id, Cover.Model.shift, Pair.move, OneMemClass.coe_one, one_smul] at this ⊢; linarith
  replace k := k.smul (restrictScalarsGL_mem n g.toGL)
  generalize resGL n g.toGL • 𝔠 p = c at e k
  have pos := Blur.Hodge.height_nonneg 1 c
  replace sum := (sum.mul_left (3 * Blur.Hodge.cost n 1)).mul_right (height 1 c)
  refine le_trans ((fun l => (le _ _ (sum.summable.of_nonneg_of_le (fun _ => abs_nonneg _) l).hasSum).trans
    (hasSum_le l (sum.summable.of_nonneg_of_le (fun _ => abs_nonneg _) l).hasSum sum)) fun i => ?_) (mul_le_mul_of_nonneg_right (le_max_left ..) pos)
  rw [e, k.val_eq]
  refine (k.abs_divisor_le one_ne_zero _).trans ?_
  gcongr
  exact (max_le_max (Test.gauge_mono _ (l := n + 6) (by omega)) (Test.gauge_mono _ (l := n + 6) (by omega))).trans
    (le_mul_of_one_le_left (Build.size_nonneg ..) (one_le_pow₀ (Nat.one_le_cast.2 (Test.level_ne_zero _).bot_lt)))

theorem exists_low {A : T.P → ℝ} (a : IsDivisor A) : ∃ M > 0, ∀ᶠ m in 𝓝 1, ∀ g : Special n, resGL n g.toGL = m → ∀ c ≥ (0 : ℝ),
    Low 𝔠 (c * M) (c • A ∘ (g⁻¹ • ·)) := by
  obtain ⟨⟨M, x, le⟩, ⟨C, y, weak⟩, B, z, near⟩ := And.intro a.le_weak (And.intro T.exists_weak_le (Blur.Hodge.eventually_height_le (n := n) 1))
  refine ⟨M * (C * B) + 1, by positivity, near.mono ?_⟩
  rintro _ near g rfl c pos
  filter_upwards [weak, T.generic] with p weak k
  have := Blur.Hodge.height_nonneg 1 (𝔠 p)
  change c * A (g⁻¹ • p) ≤ _
  grw [le_of_abs_le (le _), weak, map_inv, map_inv, near (absDet_special g) _ (k.hasHeight one_ne_zero)]
  nlinarith only [this, pos]

end FormsAsCovers.Summit.Total
