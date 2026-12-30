import Gln.GaussianModel.SteinbergRankThree.LineBundles.IntersectionForm.Forests.SaturatedIdeal
import Gln.GaussianModel.SteinbergRankThree.LineBundles.IntersectionForm.Forests.LevelFunctionsFactors
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.TestIdeals.TropicalDegreeLattices
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.ThetaKoszul.Characters

namespace SteinbergRankThree.Bundles

open GaussianFoundations Maass RankTwoForms Half Lam MeasureTheory Function Filter Topology
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Q Δ H ι κ : Type} [Leaf P] [Leaf Q] [Group Δ] [MulAction Δ P]
  [TopologicalSpace H] [MeasureSpace H] [MulAction Δ H] {p : Polarisation P Δ} {j k : Cocycle σ P Δ} {ρ τ : σ → H → P → ℝ≥0} {e : κ → Branch P Δ H}

variable (σ P Δ H) in
def levelMetrics : Submonoid (σ → H → P → ℝ≥0) where
  carrier := {τ | IsMetric τ ∧ ∀ (b : Map P Δ H Hs Γ G) (m : b.Slide) i g, m.Level (τ i g)}
  one_mem' := ⟨.const one_pos, fun _ _ _ _ => .one⟩
  mul_mem' a b := ⟨a.1.mul b.1, fun _ m i g => (a.2 _ m i g).mul (b.2 _ m i g)⟩

theorem mem_levelMetrics_of_sq (h : τ ^ 2 ∈ levelMetrics σ P Δ H) : τ ∈ levelMetrics σ P Δ H := by
  have : (fun i g z => (τ i g z ^ 2) ^ ((2 : ℕ)⁻¹ : ℝ)) ∈ levelMetrics σ P Δ H := ⟨h.1.rpow _, fun _ m i g => (h.2 _ m i g).map (· ^ ((2 : ℕ)⁻¹ : ℝ))⟩
  simpa only [NNReal.pow_rpow_inv_natCast _ two_ne_zero]

theorem Line.weight_mem (μ : Line P Δ H) (t) : μ.weight t ∈ levelMetrics σ P Δ H := ⟨μ.isMetric t, fun _ m => μ.level m t⟩

theorem _root_.SteinbergRankThree.Half.Ample.pow_mem {ω : Q → ℝ≥0} (h : Ample ω) {φ : P → Q} (k : IsFn ⊥ φ) (t) :
    (fun i _ z => ω (φ z) ^ expo t i) ∈ levelMetrics σ P Δ H :=
  ⟨(((h.nef ⊥).comp k).isMetric fun _ => h.1 _).power (.expo t), fun _ m i _ => by
    simpa only [rpow_logb (h.1 _)] using ((h.isTrop.comp k).level m).map fun x => ((ℓ : ℝ≥0) ^ x) ^ expo t i⟩

variable (e) in
noncomputable def Branch.prod (S : Finset κ) : σ → H → P → ℝ≥0 := ∏ c ∈ S, (e c).weight

theorem Branch.keeps_prod (S) : (1 : Cocycle σ P Δ).Keeps (prod e S) :=
  Finset.prod_induction _ _ (fun _ _ => .mul_right) (.const 1) fun _ _ => keeps_logWeight _ _ _

variable (p e j ρ) in
def Roomy : Prop := ∀ δ > 0, ∃ τ ∈ levelMetrics σ P Δ H, j.Keeps τ ∧ Close δ ρ τ ∧ ∀ S, IsWide p.ω (τ * Branch.prod e S)

namespace Roomy

variable (h : Roomy p j ρ e)
include h

theorem isGood (S) : IsGood p j (ρ * Branch.prod e S) := fun δ q =>
  let ⟨_, _, k, c, w⟩ := h _ (half_pos q)
  ⟨_, w S, k.mul_right (Branch.keeps_prod S), add_halves δ ▸ c.mul (Akin.refl _ _ (half_pos q))⟩

theorem mul (f : ∀ δ > 0, ∃ θ ∈ levelMetrics σ P Δ H, k.Keeps θ ∧ Close δ τ θ ∧ IsNef θ) : Roomy p (j * k) (ρ * τ) e := fun δ q =>
  let ⟨x, a, b, c, w⟩ := h _ (half_pos q)
  let ⟨y, m, k, d, n⟩ := f _ (half_pos q)
  ⟨x * y, mul_mem a m, b.mul k, add_halves δ ▸ c.mul d, fun S => mul_right_comm x _ y ▸ (w S).mul_right n⟩

theorem twist [TatePeriod] (x : twists σ P Δ H) : Roomy p (j * x.1.1) (ρ * x.1.2) e := by
  obtain ⟨x, m⟩ := x
  dsimp only
  induction m using Submonoid.closure_induction generalizing j ρ with
  | one => simpa
  | mul _ _ _ _ a b => simpa [mul_assoc] using b (a h)
  | mem x m => ?_
  obtain ⟨t, ⟨μ, n, rfl⟩ | ⟨u, rfl⟩ | rfl⟩ := m
  · exact h.mul fun δ q => ⟨_, μ.weight_mem t, μ.keeps_weight t, Akin.refl _ δ q, n.isNef t⟩
  · obtain l | l := le_or_gt t 0
    · convert h <;> ext <;> simp [Character.cocycle_apply, Character.weight, exponent_eq_zero_of_nonpos l]
    refine h.mul fun δ p => ?_
    obtain ⟨n, k, o⟩ := ((((tendsto_const_div_atTop_nhds_zero_nat t).comp (tendsto_pow_atTop two_ne_zero)).eventually_le_const (half_pos p)).and
      (eventually_gt_atTop 0)).exists
    obtain ⟨s, q, k, rfl⟩ : ∃ s > 0, s ≤ δ / 2 ∧ t = (n ^ 2 : ℕ) * s := ⟨t / (n ^ 2 : ℕ), by positivity, k, by field_simp⟩
    refine ⟨_, Torus.ample.pow_mem (u ^ n).isFn s, .same (fun γ => ?_) (u.cocycle_pow n s).symm,
      ((u.weight_pow n s _ (half_pos p)).trans ((u ^ n).close q)).mono (by linarith), ((Torus.ample.nef ⊥).comp (u ^ n).isFn).isNef.power (.expo s)⟩
    exact (Torus.polarisation.keeps_weight (H := Unit) s).comap (H' := H) (u ^ n).isFn (u ^ n).smul (v := fun _ => ()) (fun _ _ => rfl) γ
  · exact h.mul fun δ q => ⟨_, ⟨((IsMetric.const ell_pos).power (.expo t)).mul ((IsMetric.const (inv_pos.2 ell_pos)).power (.expo (-t))),
      fun _ _ _ _ => .const _⟩, .const _, akin_bulk t δ q, by ordinary⟩

theorem divides [IsLamination P Δ H] [Fintype ι] (f : ι ↪ κ) {d} (F : IsForest (fun c => e (f c)) d) (t : ∀ c, (e c).a.TameCanon p ∧ (e c).b.TameCanon p)
    (L : Label K P Δ H) {S E : Finset ι} (o : ∀ c ∈ E, ∀ k ∈ S, k ≠ c ∧ d k ≤ d c) :
    L.Divides j ρ (Branch.prod e (S.map f)) E fun c => (e (f c)).weight := by
  lamination_instances P Δ H
  obtain ⟨ν, ⟨-, n, factor⟩, div⟩ := F.divides (K := K) fun _ => t _
  let μ := ν - n • p.line H
  have v : IsVertical Δ μ.log := Line.isVertical fun γ z => by
    rw [Line.factor_sub, factor, Line.factor_nsmul]; exact div_self (pow_ne_zero _ (p.factor_ne_zero _ _))
  obtain ⟨N, b⟩ := v.exists_le
  refine .of_close fun δ q => ?_
  obtain ⟨τ, m, k, c, w⟩ := h δ q
  refine ⟨τ, c, .of_close fun δ q => ?_⟩
  have nef (U : Finset ι) : ∀ᶠ ε in 𝓝 0, IsNef fun i g z => τ i g z * Branch.prod e (U.map f) i g z / p.ω z ^ expo ε i := by
    filter_upwards [eventually_nhdsWithin_iff.1 ((w (U.map f)).eventually p.ample)] with ε k
    obtain l | l := le_or_gt ε 0
    exacts [by simpa only [exponent_eq_zero_of_nonpos l, pow_zero, div_one] using! (w _).isNef p.ample, (k l).isNef p.ample]
  have lim (n : ℕ) : Tendsto (fun ε : ℝ => n * ε) (𝓝[>] 0) (𝓝 0) := ((continuous_const_mul _).tendsto' 0 0 (mul_zero _)).mono_left nhdsWithin_le_nhds
  obtain ⟨ε, nef, l, pos⟩ := (((lim n).eventually (eventually_all.2 nef)).and (((lim N).eventually_lt_const q).and self_mem_nhdsWithin)).exists
  have m' := mul_mem m ((-(n • p.line H)).weight_mem ε)
  have eq : τ * (-(n • p.line H)).weight ε * ν.weight ε = τ * μ.weight ε := by rw [mul_assoc, ← Line.add_weight, neg_add_eq_sub]
  refine ⟨τ * μ.weight ε, ?_, ?_⟩
  · have : Close δ (fun (i : σ) _ _ => (ℓ : ℝ≥0) ^ (0 : ℝ)) fun i g z => (ℓ : ℝ≥0) ^ (μ.log g z * expo ε i) := .of_log <| by
      filter_upwards [eventually_exponent_nat_mul N ε, eventually_exponent_lt_mul q l] with i e l g z
      grw [← l, e, zero_sub, abs_neg, abs_mul, b]; simp
    filter_upwards [this] with i c g z
    simp only [NNReal.rpow_mul_natCast, NNReal.rpow_zero, mul_one] at c
    exact ⟨(le_mul_of_one_le_right' (c g z).1).trans (mul_left_comm ..).le, (mul_le_mul_right (c g z).2 _).trans (mul_comm ..).le⟩
  rw [Branch.prod, Finset.prod_map, ← eq]
  refine div L j _ m'.1 (fun _ => m'.2 _ _) (fun U => ?_) ε pos (eq ▸ k.mul_right (.of_invariant fun γ i g z => by simp only [Line.weight, Line.ω, v.smul])) S E o
  rw [← Finset.prod_map U f fun c => (e c).weight, mul_right_comm]
  refine (nef U).congr ((w (U.map f)).1.mul (Line.isMetric ..).1) fun _ g => (eventually_exponent_nat_mul n ε).mono fun i e z _ => ?_
  have : (n • p.line H).ω g z = p.ω z ^ n := by rw [Line.ω, Line.log_nsmul, mul_comm, NNReal.rpow_mul_natCast, ← Line.ω]; simp
  simp [Line.weight, e, pow_mul, div_eq_mul_inv, Branch.prod, this]

end SteinbergRankThree.Bundles.Roomy
