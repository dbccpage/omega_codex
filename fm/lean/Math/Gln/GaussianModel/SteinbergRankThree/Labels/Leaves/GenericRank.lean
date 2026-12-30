import Gln.GaussianModel.SteinbergRankThree.Labels.Leaves.Linearisation
import Gln.GaussianModel.SteinbergRankThree.Labels.Leaves.UpperBound

namespace SteinbergRankThree
open GaussianFoundations Maass RankTwoForms Half Filter Topology

variable [Datum] {σ : Scale} {κ P : Type} [Finite κ] [Leaf P] {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K]

theorem Formula.exists_tendsto (F : Formula κ P K) : ∃ r, Tendsto (fun z => rk (F.value z)) (generic P) (𝓝 r) := by
  obtain ⟨a, b, w, ha, hb, -, e, -⟩ := F.exists_pencils
  simp only [e]; exact ⟨_, (ha.tendsto_generic.sub hb.tendsto_generic).const_mul w⟩

theorem Formula.eventually_jets (F : Formula κ P K) {r ε : ℝ} (h : Tendsto (fun z => rk (F.value z)) (generic P) (𝓝 r)) (ρ : ℕ) (p : 0 < ε) :
    ∀ᶠ t in atTop, ∀ R : Chart fun i => Jet P (t * σ.N i), ordMap K R (fun _ => 1) = 1 → F.Within (↑R.sites)ᶜ →
      ∀ z ∈ region P ρ, |rk (F.jets R z) - r| ≤ ε := by
  obtain ⟨a, b, w, ha, hb, pos, e, j⟩ := F.exists_pencils
  obtain rfl := tendsto_nhds_unique (h.congr e) ((ha.tendsto_generic.sub hb.tendsto_generic).const_mul w)
  obtain ⟨η, p, l⟩ := exists_pos_mul_lt p (2 * w)
  filter_upwards [ha.eventually_jets ρ p, hb.eventually_jets ρ p, eventually_gt_atTop 0] with t x y q R o s z m
  rw [j t q R o s, abs_le]
  constructor <;> nlinarith [abs_le.1 (x z m), abs_le.1 (y z m)]

theorem generic_of_regions {p : P → Prop} (h : ∀ᶠ ρ in atTop, ∀ᶠ z in generic P, z ∈ region P ρ → p z) : ∀ᶠ z in generic P, p z := by
  refine mem_generic.2 fun 𝕜 z k r pos => ?_
  obtain ⟨ρ₀, m⟩ := exists_region z
  obtain ⟨ρ, h, l⟩ := (h.and (eventually_ge_atTop ρ₀)).exists
  have q := inv_pos.2 (pow_pos ell_pos (ρ + 1))
  obtain ⟨y, d, k, r', pos, s⟩ := mem_generic.1 h 𝕜 z k _ (lt_min pos q)
  have m := disc_subset_of_region (region_mono l m) fun j => (d j).trans inf_le_right
  exact ⟨y, fun j => (d j).trans inf_le_left, k, _, lt_min pos q, fun x d =>
    s (fun j => (d j).trans inf_le_left) (disc_subset_of_region m fun j => (d j).trans inf_le_right)⟩

theorem IsSlow.exists_tendsto {A : P → K.Sub κ} (h : IsSlow A) : ∃ r, Tendsto (fun z => rk (A z)) (generic P) (𝓝 r) := by
  refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun δ p => ?_⟩)
  obtain ⟨ε, p, l⟩ := exists_pos_mul_lt p 12
  have near (ρ) : ∃ r, ∀ᶠ z in generic P, z ∈ region P ρ → |rk (A z) - r| ≤ 2 * ε := by
    obtain ⟨F, -, n⟩ := h ∅ (by simp) ρ ε p
    refine F.exists_tendsto.imp fun r t => (Metric.tendsto_nhds.1 t ε p).mono fun z d m => ?_
    have := (abs_rk_sub_le ..).trans (n z m)
    rw [Real.dist_eq] at d; grind
  choose r near using near
  obtain ⟨ρ₀, f⟩ := exists_frequently_mem_region P
  refine ⟨{x | |x - r ρ₀| ≤ 6 * ε}, generic_of_regions ((eventually_ge_atTop ρ₀).mono fun ρ l => ?_), fun x a y b => by rw [Real.dist_eq]; grind⟩
  obtain ⟨y, m, a, b⟩ := (f.and_eventually ((near ρ₀).and (near ρ))).exists
  filter_upwards [near ρ] with z c k
  refine abs_le.2 ⟨?_, ?_⟩ <;> linarith [abs_le.1 (a m), abs_le.1 (b (region_mono l m)), abs_le.1 (c k)]

end SteinbergRankThree
