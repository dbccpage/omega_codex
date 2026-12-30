import Gln.GaussianModel.RankTwo.Points.Legs.TaylorSeries
import Gln.GaussianModel.RankTwo.Square.FarImages.ExcessLaws

noncomputable section
namespace RankTwoForms.Points
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub Filter Topology MeasureTheory ValuedField Real
open Maass.Reduction.ValuationRanks.Valuations (ord)

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {Θ : Integers.Theta L} {F : Far W} {Q : Square Θ} [Q.Crossings]
  {ι κ : Type} [Finite ι] [Finite κ] {c θ : ℝ}

variable (W) in
def mostFar : Filter (Far W) :=
  countableGenerate ((fun s => {F | ∀ᶠ i in F.𝒰, (F.p i, F.v i) ∈ s}) '' (most W.primes).sets)

instance : CountableInterFilter (mostFar W) := by unfold mostFar; infer_instance

theorem mostFar_of_most {P : PrimePlace L → Prop} (h : ∀ᶠ x in most W.primes, P x) : ∀ᶠ F in mostFar W, ∀ᶠ i in F.𝒰, P (F.p i, F.v i) :=
  CountableGenerateSets.basic ⟨_, h, rfl⟩

theorem typicalFar_le_mostFar : typicalFar W ≤ mostFar W := le_countableGenerate_iff_of_countableInterFilter.2 (Set.image_subset_iff.2 fun _ => typicalFar_of_most)

theorem Mirror.most_of_levels {D : PrimeDivisors L RayPrime} {P : ℤ → PrimePlace L → Prop}
    (h : ∀ δ > 0, ∀ᶠ k : ℤ in atTop, window D 1 k {x | ¬P k x} ≤ .ofReal δ) : ∀ᶠ x in most D, P ⌊log x.1⌋ x := most_iff.1 fun ℓ => by
  have t : Tendsto (fun k : ℤ => window D 1 k {x | ¬P k x}) atTop (𝓝 0) := ENNReal.tendsto_nhds_zero.2 fun ε e =>
    let ⟨δ, _, p, l⟩ := ENNReal.lt_iff_exists_real_btwn.1 e; (h δ (by simpa using p)).mono fun _ k => k.trans l.le
  refine tendsto_nhds_bot_mono' (Finset.sum_const_zero (M := ENNReal) ▸ tendsto_finsetSum (.Icc 0 ⌈ℓ⌉) fun n _ => t.comp (tendsto_atTop_add_const_right _ n (tendsto_floor_atTop (α := ℝ)))) fun s => ?_
  simp only [Function.comp, window_apply]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : RayPrime => ⌊log p⌋ - ⌊s⌋) (t := .Icc 0 ⌈ℓ⌉)]
  · refine Finset.sum_le_sum fun n _ => (Finset.sum_le_sum fun p m => ?_).trans (Finset.sum_le_sum_of_subset fun p m => ?_) <;>
      rw [← (Finset.mem_filter.1 m).2, add_sub_cancel]
    exacts [le_rfl, mem_primesIn.2 ⟨Int.floor_le _, Int.lt_floor_add_one _⟩]
  intro p m
  obtain ⟨a, b⟩ := mem_primesIn.1 m
  rw [Finset.mem_Icc, sub_nonneg, sub_le_iff_le_add', ← Int.floor_add_intCast]
  exact ⟨Int.floor_mono a, Int.floor_mono (by linarith [Int.le_ceil ℓ])⟩

theorem Far.HasUnit.tendsto_reductionRankModulo (u : F.HasUnit Q c) (X Y : F.I → L.Sub ι) [HasLim X] [HasLim Y] (p : 0 < θ) :
    Tendsto (fun i => Q.reductionRankModulo (F.p i, F.v i) θ (X i) (Y i)) F.𝒰 (𝓝 (excMod (c * θ) (F.limit.lim X) (F.limit.lim Y))) := by
  have o := u.pos
  let d i := c * θ / (Q.unit (F.p i, F.v i) / ord (power W (F.p i) 1) (F.v i))
  have t : Tendsto d F.𝒰 (𝓝 θ) := by simpa [o.ne'] using! (tendsto_const_nhds (x := c * θ)).div u.tendsto o.ne'
  have a := (t.sub_const θ).abs
  refine (F.limit.tendsto_excMod X Y (mul_pos o p)).congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
    (by simpa using ((a.div t p.ne').add (a.div_const θ)).mul_const (Nat.card ι : ℝ)))
  filter_upwards [u.eventually_pos] with i ⟨x, y⟩
  have q : 0 < d i := by positivity
  have e : Q.reductionRankModulo (F.p i, F.v i) (d i) (X i) (Y i) = (testAt (power W (F.p i) 1) (F.v i)).exc (c * θ) (X i) (Y i) := by
    simp only [d, Square.reductionRankModulo]
    rw [div_div_eq_mul_div, div_mul_cancel₀ _ x.ne', mul_comm (c * θ), excTo_eq_testAt _ _ (by positivity), mul_div_cancel_left₀ _ (by positivity)]
  grw [← e, Real.dist_eq, ← (excess_le_rk₂ (X i) (Y i)).trans (rk_le_card _), abs_le]
  have k := Q.reductionRankModulo_le_add_depth (x := (F.p i, F.v i)) (X i) (Y i) p.le q; have l := Q.reductionRankModulo_le_add_depth (x := (F.p i, F.v i)) (X i) (Y i) q.le p
  rw [abs_sub_comm] at l
  have n {r} (h : 0 < r) := mul_nonneg (div_nonneg (abs_nonneg (d i - θ)) h.le) (exc_nonneg (X i) (Y i))
  constructor <;> linarith [n p, n q]

theorem Far.HasUnit.tendsto_test (u : F.HasUnit Q c) (X : F.I → L.Sub ι) [HasLim X] (f : Mat ι κ) (p : 0 < θ) :
    Tendsto (fun i => Q.reductionRankModulo (F.p i, F.v i) θ (X i) (ker f)) F.𝒰 (𝓝 (test (c * θ) f (F.limit.lim X))) := by
  have o := mul_pos u.pos p
  have n {N : L.Sub ι} (n : Neutral N) := (test_eq_rk f _ o).symm.trans (F.limit.test_lim_eq (X := fun _ => N) (c := rk (N.map f)) (by simp [n]) o)
  have e : redMod (c * θ) (F.limit.lim fun _ => ker f) = ker f := by
    have a := n (Class.top _); have b := n (N := ker f) (Class.comap _ (Class.bot _))
    rw [show (Lin.Sub.ker f : L.Sub ι).map f = ⊥ from le_bot_iff.1 (map_le_iff.2 le_rfl), rk_bot, rk_eq_zero] at b
    refine eq_of_le_of_rk_le (map_le_iff.1 b.le) ?_
    have x := rk_exact f (⊤ : L.Sub ι); have y := rk_exact f (redMod (c * θ) (⊤ : F.K.Sub ι))
    simp [F.limit.rk_lim_eq (X := fun _ => ker f) tendsto_const_nhds] at a x y ⊢; linarith
  convert u.tendsto_reductionRankModulo X (fun _ => ker f) p
  rw [excMod_eq_excess _ _ o, e, test_eq_rk _ _ o, GaussianFoundations.excess_eq_rank_sub_rank_inf₂]; linarith [rk_exact f (redMod (c * θ) (F.limit.lim X))]

end RankTwoForms.Points
