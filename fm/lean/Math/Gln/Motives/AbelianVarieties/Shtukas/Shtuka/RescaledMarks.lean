import Gln.Motives.AbelianVarieties.Shtukas.Scaling.Defs
import Gln.Motives.AbelianVarieties.Shtukas.Average.Defs
import Gln.Motives.AbelianVarieties.Shtukas.Chart.Product
import Gln.Motives.AbelianVarieties.Shtukas.Galois.AlgebraicPrimes
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory.Shtuka.Laws
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Scaling

section
variable {L : Type} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] {B : ℝ} {y : GaussianFoundations.Flag L}

def aff (B : ℝ) (y : GaussianFoundations.Flag L) : GaussianFoundations.Flag L := GaussianFoundations.Flag.shift (((2 * B)⁻¹ : ℝ) • y) (-(1 / 2))

theorem inCap_aff (hB : 0 < B) (h : y ∈ Set.Icc (GaussianFoundations.Flag.const (-B)) (GaussianFoundations.Flag.const B)) : aff B y ∈ Set.Icc (GaussianFoundations.Flag.const (-1)) (GaussianFoundations.Flag.const 0) := by
  refine FiniteCoverTheory.Flags.InCap.mono (FiniteCoverTheory.Flags.InCap.shift (FiniteCoverTheory.Flags.InCap.dil h (t := (2 * B)⁻¹) (by positivity)) (-(1 / 2))) (le_of_eq ?_) (le_of_eq ?_) <;>
    field_simp <;> norm_num

theorem dist_aff (hB : 0 < B) (y z : GaussianFoundations.Flag L) : dist (aff B y) (aff B z) = (2 * B)⁻¹ * dist y z := by
  rw [aff, aff, dist_shift, dist_dil (by positivity)]

theorem d1_aff (hB : 0 < B) (y z : GaussianFoundations.Flag L) : dist₁ (aff B y) (aff B z) = (2 * B)⁻¹ * dist₁ y z := by
  rw [aff, aff, d1_shift, d1_dil (by positivity)]

end

theorem locConst_smul {α : Type*} {f : AlgebraicPrime → α} (h : AlgebraicPrime.LocConst f) (σ : GalQ) : AlgebraicPrime.LocConst fun v => f (σ • v) := by
  obtain ⟨H, h⟩ := h
  refine ⟨H.comap (MulAut.conj σ).toMonoidHom (by change Continuous fun g => σ * g * σ⁻¹; fun_prop), fun g hg v => ?_⟩
  simpa [mul_smul] using h (σ * g * σ⁻¹) hg (σ • v)

theorem locConst_of_sees {α : Type*} {K : Level} {f : AlgebraicPrime → α} (h : K.Sees f) : AlgebraicPrime.LocConst f := ⟨K.H.toOpenSubgroup, h⟩

def turn (w : Weight) (σ : GalQ) : Weight where
  d v := w.d (σ⁻¹ • v)
  nonneg _ := w.nonneg _
  simple := ⟨locConst_smul w.simple.loc _, w.simple.supp.imp fun _ h v => h (σ⁻¹ • v)⟩
  total := (integral_smul_eq_self w.d).trans w.total

variable (W : HeightedPlaceSystem) {Ω : Type} {B s : ℝ} {w : Weight} {C C' : AlgebraicPrime → W.Flag Ω}

theorem horizontal_eq (σ : GalQ) : horizontal W w C s σ = W.avg (turn w σ) s fun v => C (σ⁻¹ • v) := rfl

theorem horizontal_mul {K : Level} (hw : K.Sees w.d) (hC : K.Sees C) (σ : GalQ) {g : GalQ} (hg : g ∈ K.H) :
    horizontal W w C s (σ * g) = horizontal W w C s σ := by
  simp only [horizontal, mul_inv_rev, mul_smul, hw _ (inv_mem hg), hC _ (inv_mem hg)]

variable [Finite Ω] [Nonempty Ω]

theorem flag_aff {S T : System} (f : S.Hom T) (y : S.Flag Ω) : f.flag (aff B y) = aff B (f.flag y) := by
  rw [aff, aff, f.flag_shift, f.flag_dil]

theorem move_aff (S : System) {Ω' : Type} (e : Ω ≃ Ω') (y : S.Flag Ω) : S.move e (aff B y) = aff B (S.move e y) := by
  rw [aff, aff, S.move_shift, S.move_dil]

theorem distOneAt_aff (hB : 0 < B) (ω : W.Place) (Δ : ℝ) (y z : W.Flag Ω) :
    distOneAt W ω Δ (aff B y) (aff B z) = (2 * B)⁻¹ * distOneAt W ω Δ y z := by
  rw [distOneAt, distOneAt, flag_aff, flag_aff, d1_aff hB]

variable [HeightAverageLaws]

theorem height_aff (hB : 0 < B) {y : W.Flag Ω} {H : ℝ} (h : W.height y ≤ .ofReal H) :
    W.height (aff B y) ≤ .ofReal ((2 * B)⁻¹ * H) := by
  rw [aff, W.height_shift, W.height_dil, ENNReal.ofReal_mul (by positivity)]
  gcongr

theorem avg_aff (hB : 0 < B) (hs : 0 < s) (h : w.Marks C) :
    W.avg w (2 * B * s) (fun v => aff B (C v)) = aff B (W.avg w s C) := by
  unfold aff
  rw [W.avg_shift (by positivity) (h.comp (@HSMul.hSMul ℝ (GaussianFoundations.Flag _) _ instHSMul (2 * B)⁻¹)) (.const _), W.avg_dil C (by positivity) (by positivity),
    inv_mul_cancel_left₀ (by positivity)]
  simp

theorem horizontal_aff (hB : 0 < B) (hs : 0 < s) (h : AlgebraicPrime.LocConst C) (σ : GalQ) :
    horizontal W w (fun v => aff B (C v)) (2 * B * s) σ = aff B (horizontal W w C s σ) :=
  avg_aff W (w := turn w σ) hB hs (locConst_smul h σ⁻¹).marks

theorem inCap_horizontal {a b : ℝ} (hs : 0 < s) (h : AlgebraicPrime.LocConst C) (cap : ∀ v, (C v ∈ Set.Icc (GaussianFoundations.Flag.const a) (GaussianFoundations.Flag.const b))) (σ : GalQ) :
    horizontal W w C s σ ∈ Set.Icc (GaussianFoundations.Flag.const a) (GaussianFoundations.Flag.const b) :=
  W.inCap_avg (w := turn w σ) hs (locConst_smul h σ⁻¹).marks fun _ _ => cap _

theorem dist_horizontal {ε : ℝ} (hs : 0 < s) (h : AlgebraicPrime.LocConst C) (h' : AlgebraicPrime.LocConst C') (le : ∀ v, dist (C v) (C' v) ≤ ε)
    (σ : GalQ) : dist (horizontal W w C s σ) (horizontal W w C' s σ) ≤ ε :=
  W.dist_avg_le (w := turn w σ) hs (locConst_smul h σ⁻¹).marks (locConst_smul h' σ⁻¹).marks fun _ _ => le _

end ShtukaTheory.Shtuka.Laws
