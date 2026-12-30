import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Wronskians.LocalGeneration
import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Wronskians.BoxJets

noncomputable section

namespace SteinbergRankThree.Lam.Wronskian
open GaussianFoundations Maass RankTwoForms Half Filter Topology Finset
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {ι : Type} [Fintype ι] {w : ι → ℝ} {t : ℝ} {y : Hs}

abbrev bundle (w : ι → ℝ) : Cocycle σ (ι → Hs) (ι → Γ) := .pi fun a => canonical (w a)

theorem decays_bundle {τ : σ → (ι → Hs) → ℝ≥0} (k : IsWeight fun i (_ : ι → G) => τ i) {c : ℝ} (p : 0 < c) (t)
    (h : ∀ᶠ i in σ.𝒰, ∀ z, τ i z * height z ^ expo c i ≤ size t i * ∏ a, canon (z a) ^ expo (w a) i) : (bundle w).Decays fun i (_ : ι → G) => τ i := by
  refine (Cocycle.Keeps.pi fun a => keeps_metric (w a)).decays (.pi fun a => (isMetric_metric _).1) k (t := t) (half_pos p) ?_
  filter_upwards [h, eventually_mul_lt_exponent (half_lt_self p)] with i h l g z
  rw [NNReal.inv_rpow, mul_right_comm, le_mul_inv_iff₀ (NNReal.rpow_pos (one_pos.trans_le (one_le_height z)))]
  grw [NNReal.rpow_le_rpow_of_exponent_le (one_le_height z) l.le, NNReal.rpow_natCast, h]; rfl

theorem spike_mul_height (z : Hs) {m n : ℕ} (l : 3 * n ≤ m) : ‖decayingWeightFunction z‖₊ ^ m * height z ^ n ≤ canon z ^ (2 * m) := by
  obtain ⟨k, rfl⟩ := exists_add_of_le l
  have h := decayingWeightFunction_pow_mul_height z
  rw [div_pow, div_mul_eq_mul_div, div_le_one (by have := canon_pos z; positivity)] at h
  grw [pow_add, mul_right_comm, pow_mul, ← mul_pow, h, spike_le]; exact le_of_eq (by ring)

theorem height_le_prod (z : ι → Hs) : height z ≤ ∏ a, height (z a) :=
  height_pi_le.2 ⟨one_le_prod fun _ _ => one_le_height _, fun a => single_le_prod (f := fun a => height (z a)) (fun _ _ => one_le_height _) (mem_univ a)⟩

variable [DecidableEq ι] {L : Label K (ι → Hs) (ι → Γ) (ι → G)}

theorem eventually_onto (m : y ∈ region Hs 0) (p : 0 < t) (l : ∀ a, 12 * t ≤ w a) {g} (o : g ∈ L.window) : ∀ᶠ Z in (𝓝 g).smallSets, MeasurableSet Z →
    ∀ u, ∃ s ∈ L.sections (bundle w), L.only Z (box L.toCuts (fun _ => y) (fun _ => t) s) = L.only Z (box L.toCuts (fun _ => y) (fun _ => t) u) := by
  let τ (i : σ) (z : ι → Hs) := ∏ a, ‖decayingWeightFunction (z a)‖₊ ^ expo (w a / 2) i * (ℓ * (ℓ * height (z a)) ^ expo t i)
  have d : (bundle w).Decays fun i (_ : ι → G) => τ i := by
    obtain ⟨c, k⟩ := ((IsCount.expo (σ := σ) t).add (.const 1)).pow_le_size ℓ
    refine decays_bundle (.pi (ρ := fun a i _ z => ‖decayingWeightFunction z‖₊ ^ expo (w a / 2) i * (ℓ * (ℓ * height z) ^ expo t i)) fun a => by ordinary) p (∑ _ : ι, c) ?_
    filter_upwards [k, eventually_all.2 fun a => eventually_exponent_nat_mul 2 (w a / 2), eventually_all.2 fun a => scaledExponent_mono (l a), eventually_exponent_nat_mul 12 t] with i k e l f z
    grw [height_le_prod z, size_sum, ← prod_pow, ← prod_mul_distrib, ← prod_mul_distrib]
    gcongr 1 with a
    simp only [Nat.cast_ofNat, mul_div_cancel₀ _ (two_ne_zero' ℝ)] at e f
    grw [e a, ← k, ← spike_mul_height (z a) (n := 2 * expo t i) (by linarith [l a, e a])]; exact le_of_eq (by ring)
  filter_upwards [eventually_smallSets_return_of_cofinite (ι → Hs) g (d.small 0 (-1) L.bounded), eventually_smallSets_subset.2 (L.isOpen_window.mem_nhds o)] with Z k s n u
  have P : (bundle w).Patches (fun _ : Unit => Z) (fun _ => region _ 0) 1 (fun _ => τ) 1 :=
    ⟨one_pos, fun _ => n, fun _ => ⟨0, le_rfl⟩, fun _ => ⟨0, by simp⟩, fun _ => d, fun {γ} _ _ e ⟨x, a, b⟩ => (k γ e ⟨x, a, b⟩).mono fun i h z m => by
      simpa [Cocycle.translate] using h _ (subset_closure (s b)) (by simpa using subset_closure (s a)) z m⟩
  refine (P.onto (L := L) (fun _ => s) (fun _ => isOper_taylorBox (fun _ => y) fun _ => t) (fun _ => ?_) fun _ => u).imp fun _ h => ⟨h.1, h.2 ()⟩
  filter_upwards [(isOper_taylorBox (σ := σ) (fun _ : ι => y) fun _ => t).eventually, Coef.eventually_has y] with 𝕜 T Y R
  filter_upwards [T.1, taylorBox_outer (fun _ : ι => y) fun _ => t] with i T E f b
  let θ (a z) := decayingWeightFunction z ^ expo (w a / 2) i
  have A (a) : IsFn 𝕜 (θ a) := by unfold θ; is_fn
  have B (a) : IsFn 𝕜 (θ⁻¹ a) := by change IsFn 𝕜 fun z => (decayingWeightFunction z ^ _)⁻¹; is_fn
  have C {f} (h : IsFn 𝕜 f) : IsFn 𝕜 (outer θ⁻¹ * f) := (isFn_outer B).mul h
  have D {f} (h : IsFn 𝕜 f) : IsFn 𝕜 (outer θ * _) := (isFn_outer A).mul (T.isFn (C h))
  refine ⟨_, ⟨D b.1, fun z _ => ?_⟩, ?_, by simp⟩
  · have := onFactors_le (A := fun _ : ι => taylorPoly (expo t i) y) (fun _ _ l => isLinear_taylorPoly (fun v => l (Y v)) _) (Y := fun _ => region Hs 0)
      (Z := fun a => {z a}) (C := fun a => (ℓ * height (z a)) ^ expo t i) ?_ (D := 1) ⟨C b.1, fun x r => by
        simpa [outer, θ, fun a => nnnorm_spike (r a trivial)] using b.2 x (mem_region_pi.2 (r · trivial))⟩ fun _ => rfl
    · grw [Pi.mul_apply, nnnorm_mul, taylorBox, this, mul_one, outer, nnnorm_prod, ← prod_mul_distrib]; simp only [θ, nnnorm_pow]; rfl
    rintro a 𝕜 f b _ rfl
    refine (taylorPoly_le_pow b m (one_le_mul one_lt_ell.le (one_le_height (z a))) ?_ _).trans_eq (one_mul _)
    grw [zero_add, pow_one]; gcongr
    exact pi_nnnorm_le_iff.2 fun v => by
      grw [Pi.sub_apply, sub_eq_add_neg, IsUltrametricDist.nnnorm_add_le_max, nnnorm_neg, coord_le_height, coord_le_height, mem_region_iff_height.1 m]; simp
  have M (f g : ι → Hs → Cl) : outer f * outer g = outer (f * g) := by ext; simp [outer, prod_mul_distrib]
  refine outer_induction (f := f) b.1 (fun c m f h => ?_) fun f g a b p q => by rw [mul_add, T.add (C a) (C b), mul_add, T.add (D a) (D b), T.add a b, p, q]
  replace h (a) := (h a).mono (bot_le (a := 𝕜))
  have o := isFn_outer h
  have F (a) : IsFn 𝕜 ((θ⁻¹ * f) a) := (B a).mul (h a)
  rw [mul_smul_comm, T.smul m (C o), mul_smul_comm, T.smul m (D o), T.smul m o, M, E _ _ F, M, E _ _ h,
    E 𝕜 (θ * _) fun a => (A a).mul ((isLinear_taylorPoly Y _).isFn (F a))]
  congr! 3 with a
  exact (taylorPoly_mul (A a) (F a) _ _).trans (congrArg _ (by ext; simp [θ]))

theorem eventually_fills (m : y ∈ region Hs 0) (p : 0 < t) (l : ∀ a, 12 * t ≤ w a) {g} (o : g ∈ L.window) (T : L.Source (bundle w)) {θ θ'} (a : IsMult θ)
    (b : IsMult θ') (e : ∀ i, θ i * θ' i = 1) :
    ∀ᶠ Z in (𝓝 g).smallSets, MeasurableSet Z → Fills L.toCuts Z (box L.toCuts (fun _ => y) fun _ => t) (L.mul θ T.sec) := by
  filter_upwards [eventually_onto m p l o] with Z h n u
  obtain ⟨s, m, h⟩ := h n (L.mul θ' u)
  refine ⟨.op (T.code s), ?_⟩
  simp only [← map_smul, T.code_smul_sec m]
  rw [← box_mul a, only_box, L.only_mul _ a, h, ← L.only_mul _ a, ← only_box, box_mul a, ← Module.End.mul_apply (L.mul θ), ← L.mul_mul a b]
  simp [e]

end SteinbergRankThree.Lam.Wronskian
