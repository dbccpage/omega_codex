import Gln.GaussianModel.RankTwo.Points.Levels.MultiDepthTest
import Gln.GaussianModel.RankTwo.Points.Levels.LengthsFromTests
import Gln.GaussianModel.RankTwo.Points.Blocks.TypicalPlace
import Gln.GaussianModel.RankTwo.Points.RandomPoints.Defs
import Gln.GaussianModel.RankTwo.Points.Grid.Action.IntegralMatrices

noncomputable section
namespace RankTwoForms.Points.Levels
open GaussianFoundations Maass Planes Filter Topology MeasureTheory
open Weight (IsLimit IsIntegral)
open Maass.Reduction.ValuationRanks.Valuations (Numbers)

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] [ValuedLimits] [HasCopies L] {W : AllFields τ L} {P κ ι : Type} [Finite κ] [Finite ι]

variable (W) in
theorem exists_gauge (f : Mat ι κ) (d : κ → ℝ) : ∃ T : Gauge ι, ∀ (F : Far W) (X : F.I → L.Sub ι) [HasLim X],
    Tendsto (fun i => T.θ * T.value W (F.p i) (F.v i) (X i)) F.𝒰 (𝓝 (lenTest f d (F.limit.lim X))) := by
  obtain ⟨θ, pos, h⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun k => eventually_gt_atTop (d k))).exists
  refine ⟨⟨f, fun k => θ - d k, θ, fun k => sub_pos.2 (h k), pos⟩, fun F X _ => ?_⟩
  have := F.limit.tendsto_rows (fun i => Numbers.power W (F.p i) one_pos) (Grid.Action.ord_pos F) f X (fun k => sub_nonneg.2 (h k).le) pos
  simp only [sub_sub_cancel] at this; exact this

theorem measurable_tests_lim (F : Far W) (X : F.I → P → L.Sub ι) [∀ z : F.I → P, HasLim fun i => X i (z i)] :
    (Functions.measurable _).Tests fun z : F.I → P => F.limit.lim fun i => X i (z i) := fun f d =>
  let ⟨T, h⟩ := exists_gauge W f d; Loeb.measurable_lim (fun i z => T.θ * T.value W (F.p i) (F.v i) (X i z)) fun _ => h F _

theorem measurableSet_alike (F : Far W) (X X' : F.I → P → L.Sub ι) [∀ z : F.I → P, HasLim fun i => X i (z i)] [∀ z : F.I → P, HasLim fun i => X' i (z i)] :
    MeasurableSet {z : F.I → P | Alike (F.limit.lim fun i => X i (z i)) (F.limit.lim fun i => X' i (z i))} :=
  (MeasurableSet.iInter fun a : Σ k, Mat ι (Fin k) × (Fin k → ℚ) =>
    measurableSet_eq_fun (measurable_tests_lim F X a.2.1 (a.2.2 ·)) (measurable_tests_lim F X' a.2.1 (a.2.2 ·))).congr <|
      Set.ext fun _ => Set.mem_iInter.trans ⟨fun h => alike_of_rat fun k f d => h ⟨k, f, d⟩, fun h _ => h _ _⟩

theorem typical_alike_of_rare [MeasurableSpace P] (μ : RayPrime → Weight P) [∀ p, (μ p).IsMean] [∀ p, (μ p).IsIntegral] (X X' : RayPrime → P → L.Sub ι)
    [∀ (I : Type) (p : I → _) (z : I → P), HasLim fun i => X (p i) (z i)] [∀ (I : Type) (p : I → _) (z : I → P), HasLim fun i => X' (p i) (z i)]
    (k : ∀ (T : Gauge ι) p, Measurable fun z : _ × _ => T.gap W p z.1 (X p z.2) (X' p z.2))
    (rare : ∀ T : Gauge ι, Blocks.Rare fun p => μ p fun z => T.apart W p (X p z) (X' p z)) : ∀ᶠ F in typicalFar W, ∀ w, IsLimit F.𝒰 (fun i => μ (F.p i)) w →
    ∀ᶠ z in w.ae, Alike (F.limit.lim fun i => X (F.p i) (z i)) (F.limit.lim fun i => X' (F.p i) (z i)) := by
  choose T h using fun a : Σ k, Mat ι (Fin k) × (Fin k → ℚ) => exists_gauge W a.2.1 (a.2.2 ·)
  have key (T : Gauge ι) := (Blocks.MeanLE.of_rare (W := W) (c := 0) (g := fun p v => μ p fun z => T.gap W p v (X p z) (X' p z))
    (fun p => IsIntegral.measurable _ (k T p) (by fun_prop)) ⟨_, fun _ => Weight.abs_le_const _ fun _ => T.abs_gap_le ..⟩
    (fun _ _ => Weight.nonneg _ (fun _ => abs_nonneg _) (T.bdd_gap ..))
    ((rare T).mono (.of_forall fun p => by rw [IsIntegral.integral _ _ (k T p) (by fun_prop), sub_zero]; rfl))).le_zero
  filter_upwards [eventually_countable_forall.2 fun a => key (T a)] with F key w limit
  let u (a : Σ k, Mat ι (Fin k) × (Fin k → ℚ)) (z : F.I → P) :=
    |(lenTest a.2.1 (a.2.2 ·) (F.limit.lim fun i => X (F.p i) (z i)) - lenTest a.2.1 (a.2.2 ·) (F.limit.lim fun i => X' (F.p i) (z i))) / (T a).θ|
  have meas (a) : Measurable (u a) :=
    ((Measurable.fun_sub (measurable_tests_lim F (fun i => X (F.p i)) _ _) (measurable_tests_lim F (fun i => X' (F.p i)) _ _)).div_const _).abs
  refine (limit.ae_forall (p := (u · · = 0)) (fun a => meas a (.singleton 0)) fun a => ?_).mono fun z h =>
    alike_of_rat fun k f d => by simpa [u, (T _).pos.ne', sub_eq_zero] using h ⟨k, f, d⟩
  have t (z : F.I → P) := (((h a F fun i => X (F.p i) (z i)).sub (h a F fun i => X' (F.p i) (z i))).div_const (T a).θ).abs
  simp only [← mul_sub, mul_div_cancel_left₀ _ (T a).pos.ne'] at t
  have b : Bdd (u a) := .of_mem fun z => ⟨abs_nonneg _, le_of_tendsto' (t z) fun _ => (T a).gap_le ..⟩
  have := (ultrafilterLimitMean_eq (limit.tendsto (f := fun i z => (T a).gap W (F.p i) (F.v i) (X (F.p i) z) (X' (F.p i) z)) (F := u a) t b)).ge.trans (key a)
  obtain ⟨ν, _, prob, mean⟩ := limit.exists_measure
  rw [mean _ (meas a) b] at this
  have zero := (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) (b.integrable (meas a).aestronglyMeasurable)).1 (this.antisymm (by positivity))
  exact w.ae_iff.2 ((prob _ (meas a (.singleton 0)).compl).trans (congrArg ENNReal.toReal (ae_iff.1 zero)))

end RankTwoForms.Points.Levels
