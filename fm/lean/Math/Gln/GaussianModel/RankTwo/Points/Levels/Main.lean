import Gln.GaussianModel.RankTwo.Points.Levels.ColumnBound
import Gln.GaussianModel.RankTwo.Points.Levels.FixedColumn
import Gln.GaussianModel.RankTwo.Points.RandomPoints.Rounding

noncomputable section
namespace RankTwoForms.Points.Levels
open GaussianFoundations Maass Planes Filter Finset

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L}

theorem smallExcess {Y : Rules W} (σ : SmallNumbers W) (H : Scattered Y) : SmallExcess Y := ⟨fun m ε e => by
  have := fldDeg_pos
  filter_upwards [randomBasis_cross.localEx σ H m (ε := ε / (54 * fldDeg ^ 2)) (by positivity)] with θ h
  let u (p : RayPrime) := crossLaw p fun B => localEx Y p θ (m.problem ⟨B, p.leg, 1, 0⟩)
  have mem (p) : u p ∈ Set.Icc 0 (2 * Y.C) := Weight.mem_Icc _ fun _ => ⟨localEx_nonneg Y, localEx_le Y⟩
  have err : IsError fun p (_ : L.Place) => u p := ⟨fun p _ => (mem p).1, .of_mem fun _ => mem _, fun _ => measurable_const⟩
  filter_upwards [IsError.integral_le (W := W) (f := fun _ p _ => u p) err (by simpa [dyadicMean_eq, -eventually_atTop] using h), eventually_ge_atTop firstWindow] with t h z
  rw [err.integral_primeLaw z, inv_mul_le_iff₀ (sum_pos (fun p _ => weight_pos p) (primesIn_nonempty z))] at h
  simpa [primeSum_apply] using h.trans ((mul_le_mul_of_nonneg_right (b := _) (c := 9 * (fldDeg : ℝ)) (by simpa [primeSum] using mass_primeSum t) (by positivity)).trans_eq (c := ε) (by field))⟩

variable [ValuedLimits] [HasCopies L] {Ω : Lin} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {Y : Coordinate W} (Λ : Planes.Levels W) (R : S.Realises Y)

def ColumnsFromRows (F : Far W) (X : Sys Ω) : Prop := ∀ ⦃f V a⦄, F.Embeds R f → (F.sample R f).IsGeneric F.w →
  (F.sample R f).Evaluates F.w (sysOver S f X) V →
    (∀ V, (F.sample R f).Evaluates F.w (sysOver S f (S.mirror.sysMap X)) V → Grid.RowRule F Λ V a) → Grid.ColumnRule F Λ V a

variable {Θ : Integers.Theta L} [Reciprocal Θ Y.toRules] [SmallExcess Y.toRules] (same : ∀ p, Θ.primes.div p = W.primes.div p)
include same

theorem typical_columns {X : Sys Ω} (hX : X.Over S.const ⊤) : ∀ᶠ F in typicalFar W, ColumnsFromRows Λ R F X :=
  (typical_reflects Λ R same X).mono fun _ h _ _ _ emb gen => h.columnRule hX emb gen

theorem typical_columns_prod : ∀ᶠ F in typicalFar W, ∀ s, ColumnsFromRows Λ R F (S.prod s) :=
  (typical_reflects_prod Λ R same).mono fun _ h s _ _ _ emb gen => (h s).columnRule (S.over_prod s) emb gen

end RankTwoForms.Points.Levels
