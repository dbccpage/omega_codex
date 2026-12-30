import Gln.Reciprocity.FontaineMazur.JetTransfer.Line.Sections
import Gln.Reciprocity.FontaineMazur.JetTransfer.Line.MovingFiltration

open Finset Filter Topology MetricLattice CompleteMetricLattice ValuedModule RankModule ParabolicBundle
open RealFiltration (indicator lovasz)
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace FontaineMazurTheory.Transfer

namespace LineFamily
open NumberField IsDedekindDomain Discrete CatZeroCone EuclideanCone ModP FiltrationCone FontaineMazurTheory.Window Plane
open Real (exp log)

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}

open MeasureTheory EuclideanCone.Ultralimit FastGrowingBounds

local notation "𝒰" => (hyperfilter ℕ : Filter ℕ)

structure IsSlight (f : ℕ → ℝ → ℝ) : Prop where
  integrable : ∀ k, Integrable (f k)
  nonneg : ∀ k a, 0 ≤ f k a
  tendsto : Tendsto (fun k => ∫ a, f k a) 𝒰 (𝓝 0)

theorem exists_levels {ι : Type*} [Finite ι] {f : ι → ℕ → ℝ → ℝ} (h : ∀ i, IsSlight (f i)) :
    ∃ s : ℕ → ℝ, 0 ≤ s ∧ Tendsto s 𝒰 (𝓝 0) ∧ ∀ i, Tendsto (fun k => f i k (s k)) 𝒰 (𝓝 0) := by
  have := Fintype.ofFinite ι
  let σ (k : ℕ) := √(∑ i, ∫ a, f i k a) + 1 / (k + 1)
  have lim : Tendsto σ 𝒰 (𝓝 0) := by
    simpa [σ] using (tendsto_finsetSum univ fun i _ => (h i).tendsto).sqrt.add
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left Nat.hyperfilter_le_atTop)
  have key (k) : ∃ s ∈ Set.Ioc 0 (σ k), ∑ i, f i k s ≤ σ k := by
    have pos : 0 < σ k := by positivity
    have int := integrable_finsetSum univ fun i _ => (h i).integrable k
    refine (exists_le_setAverage (by simpa using pos) (by simp) int.integrableOn).imp fun s => .imp_right fun le => le.trans ?_
    rw [setAverage_eq, Real.volume_real_Ioc_of_le pos.le, sub_zero, smul_eq_mul, inv_mul_le_iff₀ pos, ← sq]
    refine (setIntegral_le_integral int (.of_forall fun a => sum_nonneg fun i _ => (h i).nonneg k a)).trans ?_
    rw [integral_finsetSum _ fun i _ => (h i).integrable k]
    exact (Real.sqrt_le_iff.1 (le_add_of_nonneg_right (by positivity))).2
  choose s mem le using key
  exact ⟨s, fun k => (mem k).1.le, squeeze_zero (fun k => (mem k).1.le) (fun k => (mem k).2) lim, fun i =>
    squeeze_zero (fun k => (h i).nonneg ..) (fun k => (single_le_sum (fun i _ => (h i).nonneg k _) (mem_univ i)).trans (le k)) lim⟩

def rep (z : X) : ℕ → X.M.Filtration := (WeightCone.exists_hasIntegerJumps z).choose

theorem represents_rep (z : X) : Represents (rep z) z := (WeightCone.exists_hasIntegerJumps z).choose_spec.choose_spec.1

theorem jumps_rep (z : X) (k) : ∃ R, (dyadicScale k • rep z k).HasIntegerJumps R :=
  ⟨_, (WeightCone.exists_hasIntegerJumps z).choose_spec.choose_spec.2 k⟩

variable {P : ResiduePoint (𝓞 F)} {Ω : LimitBundleFiltration X} {w w' m : OnePoint (𝓞 F) → X} {ζ : ℕ → BundleFiltration X.M}

abbrev pt (c : OnePoint (𝓞 F)) : OnePoint F := c.map (algebraMap _ F)

theorem IsCurve.represents (h : IsCurve P Ω w w' m) (hζ : Represents ζ Ω) (c) :
    Represents (fun k => (ζ k).map (Subbundle.fibre (pt c))) (w c) := by
  rw [← h.fibre_eq, LimitBundleFiltration.fibre_eq_of_limitFibre_eq (z := Ω.limitFibre (pt c)) rfl]
  exact MetricLatticeHom.represents_mapUltralimit _ hζ

theorem IsCurve.exists_steps (h : IsCurve P Ω w w' m) (S : Finset (OnePoint (𝓞 F))) :
    ∃ (ζ : ℕ → BundleFiltration X.M) (s : ℕ → ℝ), Represents ζ Ω ∧ 0 ≤ s ∧ Tendsto s 𝒰 (𝓝 0) ∧
      letI x (k) := (ζ k).step (s k)
      letI on (c k) := ⟪indicator (Subbundle.fibre (pt c) (x k)), rep (m (.some 0)) k⟫
      (∀ k, x k ∈ Subbundle.finiteDegree X.M) ∧
      (∀ c ∈ S, ∀ z ∈ ({w, m} : Set _), Tendsto (fun k => lag (pt c) (dyadicScale k • rep (z c) k) (x k) / dyadicScale k) 𝒰 (𝓝 0)) ∧
      Tendsto (fun k => (x k).quotientDegree / dyadicScale k - (on (.some 0) k - on .infty k)) 𝒰 (𝓝 0) := by
  classical
  obtain ⟨ζ, D, hζ, lim, steps⟩ := h.degreeLE
  have pos (k) : (0 : ℝ) < dyadicScale k := dyadicScale_pos k
  let χ (a : ℝ) (c t : OnePoint (𝓞 F)) (z : X) (k) (x : Subbundle X.M) := a * x.quotientDegree +
    (⟪indicator (Subbundle.fibre (pt t) x), dyadicScale k • rep z k⟫ - BundleFiltration.localDegree (pt c) (dyadicScale k • rep z k) (indicator x))
  have slight (a c t z) (ha : 0 ≤ a) (nonneg : ∀ k, ∀ x ∈ Subbundle.finiteDegree X.M, 0 ≤ χ a c t z k x)
      (le : a * ⟪w (.some 0), m (.some 0)⟫ + (⟪w t, z⟫ - Witt.con c z Ω) ≤ 0) :
      IsSlight fun k b => χ a c t z k ((ζ k).step b) / dyadicScale k := by
    have eq (k) : (fun b => χ a c t z k ((ζ k).step b)) = layerCakeIntegrand (χ a c t z k) (ζ k).step := funext fun b => by
      rw [layerCakeIntegrand, eq_comm, sub_eq_self]
      split_ifs <;> simp only [χ, MetricLatticeHom.map_top, MetricLatticeHom.map_bot, RealFiltration.inner_indicator_top,
        RealFiltration.inner_indicator_bot] <;> simp
    replace nonneg (k b) := div_nonneg (nonneg k _ ((steps k).1.stepsIn b)) (pos k).le
    refine ⟨fun k => Integrable.div_const (eq k ▸ (steps k).1.isFinite.integrable_layerCakeIntegrand _) _, nonneg, ?_⟩
    refine squeeze_zero (fun k => integral_nonneg (nonneg k)) (fun k => le_max_of_le_left ?_) (max_eq_right le ▸
      (((lim.const_mul a).add (((h.represents hζ t).tendsto_inner (represents_rep z)).sub
        (tendsto_localDegree_div_scale (pt c) (z := z) (represents_rep z) hζ))).max tendsto_const_nhds))
    obtain ⟨T, f, sum⟩ := (steps k).1.isFinite.exists_lovasz_eq_sum
    grw [integral_div, eq, ← (steps k).2]
    rw [← lovasz, BundleFiltration.degree, RealFiltration.inner_eq_lovasz, RealFiltration.lovasz_map,
      localDegree_eq_lovasz _ _ (steps k).1.isFinite, show WeightCone.scale X k = dyadicScale k from rfl]
    simp only [sum, sum_div, mul_sum, ← sum_sub_distrib, ← sum_add_distrib, χ, EuclideanCone.inner_smul_right]
    have := pos k
    exact (sum_congr rfl fun _ _ => by field_simp).le
  obtain ⟨s, s0, small, all⟩ := exists_levels (ι := Option (↥(insert (.some 0) S) × ({w, m} : Set _)))
    (f := fun i k b => i.elim (χ 1 (.some 0) .infty (m (.some 0))) (fun i => χ 0 i.1 i.1 (i.2.1 i.1)) k ((ζ k).step b) / dyadicScale k) <| by
      rintro (_ | ⟨⟨c, _⟩, z, hz⟩)
      · refine slight _ _ _ _ zero_le_one (fun k x hx => ?_) (by linarith [h.inner_nonpos, h.le_con (.some 0) m (by simp)])
        simp only [χ]
        linarith [localDegree_le_add (jumps_rep (m (.some 0)) k).choose_spec hx (pt (.some 0)) (pt .infty)]
      · exact slight _ _ _ _ le_rfl (fun k x hx => add_nonneg (zero_mul _).ge (sectionWeightDefect_nonneg (jumps_rep _ k).choose_spec hx))
          (by linarith [h.le_con c z hz])
  refine ⟨ζ, s, hζ, s0, small, fun k => (steps k).1.stepsIn _, fun c hc z hz => ?_, ?_⟩
  · simpa only [Option.elim_some, χ, zero_mul, zero_add, lag] using all (some (⟨c, mem_insert_of_mem hc⟩, ⟨z, hz⟩))
  refine Tendsto.congr (fun k => ?_) (sub_zero (0 : ℝ) ▸ (all none).sub (all (some (⟨_, mem_insert_self ..⟩, ⟨m, by simp⟩))))
  have := pos k
  simp only [Option.elim_some, Option.elim_none, χ, EuclideanCone.inner_smul_right]
  field_simp
  ring

theorem IsCurve.tendsto_val_inf (h : IsCurve P Ω w w' m) (hζ : Represents ζ Ω) {s : ℕ → ℝ} (hs : 0 ≤ s) (c) {a : ℝ} (pos : 0 < a) :
    Tendsto (fun k => val ((X.reductionAt P).subbundleHom ((ζ k).step (s k)) ⊓
      (X.reductionAt P).subbundleHom (Subbundle.const _ ((rep (w' c) k).step a)))) 𝒰 (𝓝 0) := by
  have sum := ((X.reductionAt P).subbundleHom.represents_mapUltralimit hζ).coneAdd
    ((X.reductionAt P).subbundleHom.represents_mapUltralimit ((Subbundle.const X.M).represents_mapUltralimit (represents_rep (w' c))))
  have zero := h.isOpposite c
  rw [← P.redBundleFiltration_const] at zero
  have lim := ((Represents.tendsto_norm ⟨sum.1, sum.2.trans zero⟩).pow 2).div_const (a ^ 2)
  rw [EuclideanCone.norm_zero, zero_pow two_ne_zero, zero_div] at lim
  have key {L : Type 1} [CompleteMetricLattice L] (x y : RealFiltration L) (k) : val (x.step (s k) ⊓ y.step a) ≤ 4 * (‖x ∔ y‖ ^ 2 / a ^ 2) := by
    have := RealFiltration.relVal_mul_sq_le (x ∔ y) 0 (a / 2) (half_pos pos).le
    rw [add_halves, RealFiltration.step_zero, if_neg (half_pos pos).not_ge, relVal_of_ge bot_le, CompleteMetricLattice.val_bot, ← norm_def] at this
    refine (val_mono ((RealFiltration.step_inf_step_le_step_coneAdd x y _ _).trans ((x ∔ y).antitone_step (le_add_of_nonneg_left (hs k))))).trans ?_
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith
  exact squeeze_zero (fun _ => val_nonneg _) (fun k => key ((ζ k).map (X.reductionAt P).subbundleHom)
    (((rep (w' c) k).map (Subbundle.const X.M)).map (X.reductionAt P).subbundleHom) k)
    (mul_zero (4 : ℝ) ▸ lim.const_mul 4)

end LineFamily

end FontaineMazurTheory.Transfer
