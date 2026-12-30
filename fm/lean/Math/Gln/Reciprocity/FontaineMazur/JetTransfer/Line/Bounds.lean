import Gln.Reciprocity.FontaineMazur.JetTransfer.Line.Sections
import Gln.Reciprocity.FontaineMazur.JetTransfer.Pencil.Basic

open Finset Filter Topology MetricLattice CompleteMetricLattice ValuedModule RankModule ParabolicBundle
open RealFiltration (indicator lovasz)
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace FontaineMazurTheory.Transfer

namespace LineFamily
open NumberField IsDedekindDomain Discrete CatZeroCone EuclideanCone ModP FiltrationCone FontaineMazurTheory.Window Plane
open Real (exp log)

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}

open MeasureTheory

variable {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} {V : FieldDepths P F} {n : ℝ}

def jetsOn (J : ℝ → G.Sub) (τ : ℝ) (Y : G.Sub) : G.Sub := G.tensor.left (J τ) ⊔ G.tensor.right Y

theorem stair_mul {L S : Type*} [SemilatticeInf L] [OrderTop L] [Bot S] (C : ℝ → S → L) (Y : ℝ → S) (t σ b h : ℝ) (N : ℕ) :
    stair C Y (t * h) (σ * h) (b * h) N = stair (fun τ => C (τ * h)) (fun a => Y (a * h)) t σ b N := by
  simp only [stair, ← mul_assoc, ← add_mul, ← sub_mul]

theorem step_smul_mul {L : Type*} [CompleteMetricLattice L] (x : RealFiltration L) {h : ℝ≥0} (pos : 0 < h) (a : ℝ) :
    (h • x).step (a * h) = x.step a := by
  rw [RealFiltration.step_smul (by positivity), mul_div_cancel_right₀ _ (by positivity)]

theorem stair_le {J Y : ℝ → G.Sub} (hY : Antitone Y) {t σ b : ℝ} (hσ : 0 ≤ σ) {N : ℕ} {U : G.Sub}
    (last : G.tensor.left (J (t + N * σ)) ≤ U)
    (each : ∀ i < N, G.tensor.left (J (t + i * σ)) ⊓ G.tensor.right (Y (b - (i + 1) * σ)) ≤ U) :
    stair (jetsOn J) Y t σ b N ≤ U := by
  induction N generalizing U with
  | zero => simpa [stair, jetsOn] using last
  | succ N ih =>
    rw [stair, range_add_one, inf_insert, inf_left_comm, inf_comm]
    refine (inf_le_inf_right _ (ih (U := U ⊓ G.tensor.right (Y (b - (N + 1) * σ)) ⊔ G.tensor.left (J (t + N * σ))) le_sup_right
      fun i hi => le_sup_of_le_left (le_inf (each i (by omega)) (inf_le_of_right_le (G.tensor.right_mono (hY (by gcongr))))))).trans ?_
    rw [jetsOn, sup_inf_assoc_of_le _ (inf_le_of_right_le le_sup_right), G.tensor.left_inf_sup]
    exact sup_le inf_le_left (sup_le ((G.tensor.left_mono inf_le_right).trans (by simpa using last)) (each N (by omega)))

theorem weight_truncate_le (x : RealFiltration G.Sub) (B : G.Sub) {r : ℝ≥0} {σ : ℝ} (hσ : 0 ≤ σ) {N : ℕ} (eq : N * σ = 2 * r) :
    weight (x.truncate r) B ≤ σ * ∑ i ∈ range N, val (B ⊓ x.step (r - i * σ)) + (σ - r) * val B := by
  set f := fun a => val (B ⊓ x.step a)
  have anti : Antitone f := fun _ _ le => val_mono (inf_le_inf_left _ (x.antitone_step le))
  have riemann (N : ℕ) : ∫ a in r - N * σ..r, f a ≤ σ * ∑ i ∈ range (N + 1), f (r - i * σ) := by
    induction N with
    | zero => simpa using mul_nonneg hσ (val_nonneg (B ⊓ x.step r))
    | succ N ih =>
      grw [← intervalIntegral.integral_add_adjacent_intervals (b := r - N * σ) anti.intervalIntegrable anti.intervalIntegrable, ih,
        intervalIntegral.integral_mono_on (by gcongr; simp) anti.intervalIntegrable intervalIntegrable_const fun a ha => anti ha.1,
        sum_range_succ _ (N + 1)]
      simp only [intervalIntegral.integral_const, smul_eq_mul, Nat.cast_succ]
      linarith
  have parts : layerCakeIntegrand (fun U => val (B ⊓ U)) (x.truncate r).step =
      fun a => (Set.Ioc (-r : ℝ) r).indicator f a - (Set.Ioc (-r : ℝ) 0).indicator (fun _ => val B) a := funext fun a => by
    have := r.coe_nonneg
    simp only [layerCakeIntegrand, RealFiltration.step_truncate, Set.indicator_apply, Set.mem_Ioc]
    split_ifs <;> first | (exfalso; grind) | simp [f]
  have := riemann N
  rw [sum_range_succ, show r - N * σ = (-r : ℝ) by linarith, intervalIntegral.integral_of_le (by simp)] at this
  rw [weight, RealFiltration.inner_indicator_eq_lovasz_val_inf, lovasz, parts, integral_sub
    (anti.intervalIntegrable.1.integrable_indicator measurableSet_Ioc) (intervalIntegrable_const.1.integrable_indicator measurableSet_Ioc),
    integral_indicator measurableSet_Ioc, integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc_of_le (by simp), smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left (show f (-r) ≤ val B from val_mono inf_le_left) hσ]

def Descends (n v : ℝ) (J : ℝ → G.Sub) (H B : G.Sub) (x : RealFiltration G.Sub) : Prop :=
  ∀ ⦃t σ : ℝ⦄, 0 ≤ t → 0 ≤ σ → ∀ (b : ℝ) (N : ℕ),
    n * relVal H (stair (jetsOn J) x.step t σ b N) ≤ t * v + σ * ∑ i ∈ range N, (v - val (B ⊓ x.step (b - i * σ)))

theorem Descends.follows {θ : ℝ} {J : ℝ → G.Sub} {H B x} (h : Descends n (1 / 2 + θ) J H B x) (pos : 0 < n) (hθ : 0 < θ)
    (hJ : Antitone J) (half : val B = 1 / 2) : Follows (n / 2) n⁻¹ (n * θ) J H B x := by
  intro r t le le'
  obtain ⟨N, hN, small⟩ := ((eventually_gt_atTop 0).and (((tendsto_const_div_atTop_nhds_zero_nat (2 * r : ℝ)).mul_const
    (1 + θ)).eventually_le_const (u := n / 2 * θ) (by rw [zero_mul]; positivity))).exists
  have eq : N * (2 * r / N : ℝ) = 2 * r := mul_div_cancel₀ _ (by positivity)
  have hσ : 0 ≤ (2 * r / N : ℝ) := by positivity
  generalize (2 * r / N : ℝ) = σ at *
  have inside : stair (jetsOn J) x.step (t - r + σ) σ r N ≤ G.tensor.along (x.truncate r) fun b => J (t - b) := by
    refine stair_le x.antitone_step hσ (le_trans ?_ (G.tensor.le_along _ _ (-r))) fun i _ => le_trans
      (inf_le_inf (G.tensor.left_mono (hJ (a := t - (r - (i + 1) * σ)) (by linarith))) (G.tensor.right_mono ?_))
      (G.tensor.le_along (x.truncate r) (fun b => J (t - b)) (r - (i + 1) * σ))
    · exact le_inf (G.tensor.left_mono (hJ (by linarith))) (by simp [RealFiltration.step_truncate])
    · rw [RealFiltration.step_truncate, if_pos (sub_le_self (r : ℝ) (by positivity))]
      split_ifs <;> simp
  refine (relVal_mono le_rfl inside).trans ((le_inv_mul_iff₀ pos).2 ((h (by linarith) hσ r N).trans ?_))
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  linear_combination weight_truncate_le x B hσ eq + (σ - r) * half + (1 / 2 + θ) * eq + small + θ * le'

variable [Registers G] (W : ReceivesPaths X G V) (ℓ : ℕ) [Fact ℓ.Prime] (𝔩 : HeightOneSpectrum (𝓞 F)) (L : Line G.toBundle V n)

theorem continuous_steps {κ : ℝ} (pos : 0 < κ) (c) :
    Continuous (w W ℓ κ c).step ∧ Continuous (w' W ℓ κ c).step ∧ Continuous (m W ℓ κ c).step := by
  have key {x : RealFiltration G.Sub} {a : ℝ} (h : x.IsGaussian) (eq : ‖x‖ = κ * √a) (ha : 0 < a) : Continuous x.step :=
    continuous_iff_continuousAt.2 fun _ => x.continuousAt_step <| by
      rw [h, eq]
      exact ProbabilityTheory.gaussianReal_absolutelyContinuous _ (Real.toNNReal_pos.2 (by positivity)).ne' Real.volume_singleton
  have lt : (1 : ℝ) < ℓ := Nat.one_lt_cast.2 (Fact.out : ℓ.Prime).one_lt
  exact ⟨key (jointlyGaussian_w_m W κ c c).left (norm_w W pos c) (Real.log_pos lt),
    key (jointlyGaussian_w'_m W κ c).left (norm_w' W pos c) (Real.log_pos lt),
    key (jointlyGaussian_w_m W κ c c).right (norm_m W pos c) (by nlinarith)⟩

def family (κ σ : ℝ) (K : ℕ) : G.Sub :=
  univ.inf fun i : Fin K => jetsOn (L.sub (.some i.1)) σ ((w W ℓ κ (.some i.1)).step (-σ))

def HasBounds : Prop := ∀ ⦃κ σ n' v : ℝ⦄ ⦃K : ℕ⦄, 0 < κ → 0 < σ → 0 < K → n < n' →
  1 / 2 + σ / κ + n' / (K * σ) + κ * degree ℓ / n' < v → ∀ c,
    Descends n v (L.sub c) (family W ℓ L κ σ K) (B W ℓ κ c) (w W ℓ κ c) ∧
    Descends n v (L.sub c) (family W ℓ L κ σ K) (B W ℓ κ c) (m W ℓ κ c) ∧
    ∀ δ : ℝ, 0 ≤ δ → size (δ • V 𝔩) * (1 - v - κ * degree ℓ / n) ≤
      lengthMod (δ • V 𝔩) (family W ℓ L κ σ K) (G.tensor.right (A W ℓ κ c))

variable {W ℓ 𝔩 L} in
theorem HasBounds.hasFamily (h : HasBounds W ℓ 𝔩 L) : HasFamily W ℓ 𝔩 L := by
  intro κ δ ε hκ hδ hε _
  have pos := L.pos
  obtain ⟨θ, hθ, rfl⟩ : ∃ θ > 0, n * θ = ε := ⟨ε / n, by positivity, mul_div_cancel₀ _ pos.ne'⟩
  have third : 0 < θ / 3 := by positivity
  obtain ⟨n', lt, h1⟩ := ((eventually_gt_atTop n).and
    ((tendsto_id.const_div_atTop (κ * degree ℓ)).eventually_lt_const third)).exists
  obtain ⟨K, hK, h2⟩ := ((eventually_gt_atTop 0).and
    (((tendsto_natCast_atTop_atTop.atTop_mul_const (mul_pos third hκ)).const_div_atTop n').eventually_lt_const third)).exists
  refine ⟨family W ℓ L κ (θ / 3 * κ) K, fun c _ => ?_⟩
  obtain ⟨hw, hm, length⟩ := h (v := 1 / 2 + θ) hκ (mul_pos third hκ) hK lt
    (by rw [mul_div_cancel_right₀ _ hκ.ne']; rw [id] at h1; linarith) c
  refine ⟨hw.follows pos hθ (L.antitone c) (val_B W hκ c), hm.follows pos hθ (L.antitone c) (val_B W hκ c), ?_⟩
  have hs : 0 < size (δ • V 𝔩) := by rw [size_smul, V.size_eq]; exact mul_pos hδ 𝔩.normalizedLogNorm_pos
  grw [cod, contact, ← length δ hδ.le, relVal_eq_val_sup_sub, G.tensor.val_right, val_A W hκ, G.dim_eq]
  exact le_of_eq (by field_simp; ring)

end LineFamily

end FontaineMazurTheory.Transfer
