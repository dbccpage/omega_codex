import Gln.GaussianModel.MaassForms.RemoteFields.Depth.Main
import Gln.GaussianModel.MaassForms.RemoteFields.Field.LiouvilleEmbedding
import Gln.GaussianModel.MaassForms.RichFields.IteratedUltraproduct
import Gln.GaussianModel.RankTwo.Arithmetic.Stepanov.ResidueFields.BoundedDensity
import Gln.GaussianModel.RankTwo.Arithmetic.Stepanov.ResidueFields.LimitFields
import Gln.GaussianModel.RankTwo.Arithmetic.Stepanov.ResidueFields.PositiveUltrafilters

noncomputable section
namespace RankTwoForms.Arithmetic.Legs
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places GaussianFoundations.Integers Maass Stepanov Filter Topology MeasureTheory Real
open Remote (rkAt meetAt)

variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} (Q : Square Θ) [Q.Crossings] {ι κ : Type} [Finite ι] [Finite κ]

instance hasLim_fst (X : ℕ → L.Sub ι) : HasLim fun y : ℕ × PrimePlace L => X y.1 := HasLim.comp (K := fun _ => L) X _

structure Random (Λ : Legs) (Θ : Integers.Theta L) (ℓ : ℝ) (t : ℕ → ℝ) (𝒱 : Ultrafilter (ℕ × PrimePlace L)) : Prop where
  heavy : Λ.HasMeasureBoundedBelow (fun n => window Θ.primes ℓ (t n)) 𝒱
  placed : ∀ᶠ y : ℕ × PrimePlace L in 𝒱, (Λ.σ y.1).1 - log y.2.1 ∈ Set.Icc 0 2

namespace Random
variable {Λ : Legs} {ℓ : ℝ} {t : ℕ → ℝ} {𝒱 : Ultrafilter (ℕ × PrimePlace L)} (H : Λ.Random Θ ℓ t 𝒱)
include H

theorem eventually_of_window_exceptional_le {R : ℕ × PrimePlace L → Prop}
    (h : ∀ c > 0, ∀ ε > 0, ∀ᶠ n in Λ.𝒰, window Θ.primes ℓ (t n) {x | HasBoundedDensityAt Q c (Λ.σ n).1 x ∧ ¬R (n, x)} ≤ .ofReal ε) : ∀ᶠ y in 𝒱, R y := by
  refine H.placed.mp (H.heavy.eventually (ENNReal.tendsto_nhds_zero.2 fun ε p => ?_))
  obtain ⟨r, -, q, l⟩ := ENNReal.lt_iff_exists_real_btwn.1 (ENNReal.half_pos p.ne')
  obtain ⟨c, pos, k⟩ := exists_window_not_hasBoundedDensityAt_le Q ℓ q
  filter_upwards [Λ.tendsto_norms.eventually k, h c pos r (ENNReal.ofReal_pos.1 q)] with n a b
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans ((add_le_add ((a _).trans l.le) (b.trans l.le)).trans_eq ε.add_halves))
  grind

theorem keeps {B : ℕ → L.Sub ι} (b : Λ.IsFar B) (f : Mat ι κ) {h η : ℝ} (p : 0 < h) (e : 0 < η) :
    ∀ᶠ y : ℕ × PrimePlace L in 𝒱, rk ((B y.1).map f) - rkAt y.2.2 (h * (Λ.D y.1 * Q.unit y.2)) f (B y.1) ≤ η := H.eventually_of_window_exceptional_le Q fun c pos ε q => by
  filter_upwards [b.low (ε * h * c * η / exp 2) (by positivity), Λ.tendsto.eventually_gt_atTop 0] with n l d
  simp only [← mul_assoc]
  grw [window_le_liouville_bound Q (Remote.cost_rk_map_sub_rkAt_height_bound f (b.bdl n)) pos (mul_pos p d) e, l, exp_sub]
  exact le_of_eq (by congr 1; field_simp)

theorem nonempty_reduction [HasCopies L] : Nonempty (Λ.Reduction Q 𝒱) := by
  obtain ⟨Ω, _, _, x, r, rich, -⟩ := Remote.Reductions.out 𝒱 (·.2.2) (a := fun y => Λ.D y.1 * Q.unit y.2)
    (H.eventually_of_window_exceptional_le Q fun c _ ε _ => (Λ.tendsto.eventually_gt_atTop 0).mono fun n d =>
      (measure_mono (t := ∅) fun x m => m.2 ⟨m.1.regular, mul_pos d m.1.pos⟩).trans (by simp)) (.inl rfl)
  have := rich HasCopies.swaps
  let red := x.comp (FieldUltraproduct.reindex (fun _ => L) H.heavy.tendsto).toPoint
  have lim {ι : Type} [Finite ι] (X : ℕ → L.Sub ι) : red (ulim Λ.𝒰 X) = x (ulim 𝒱 fun y => X y.1) := congrArg (x ·) (FieldUltraproduct.reindex_ultralimit _ _ X)
  have le {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {Z} (z : Λ.far L Z) : rk (Z.map f) ≤ rk ((red Z).map f) := by
    obtain ⟨B, b, rfl⟩ := far_iff.1 z
    refine le_of_forall_lt_imp_le_of_dense fun c l => ?_
    obtain ⟨c', l, l'⟩ := exists_between l
    refine lim B ▸ r.le_rk_map (eventually_mem_nhdsWithin.mono fun h p => ?_).frequently
    filter_upwards [H.keeps Q b f p (sub_pos.2 l),
      H.heavy.tendsto.eventually ((tendsto_rk_ultralimit Λ.𝒰 fun n => (B n).map f).eventually_const_lt (u := c') (by simpa using l'))] with y _ _
    linarith
  exact ⟨⟨Ω, red, x, r, lim, ((red.toPPoint _).toPartialFieldEmb fun ι _ X Y a b => by
    simpa [← Lin.Sub.sup_eq_map] using le (.fst + .snd) ((Λ.far L).toClass.prod a b)).toSitedFieldEmbedding, fun _ => rfl⟩⟩

end Random
end RankTwoForms.Arithmetic.Legs
