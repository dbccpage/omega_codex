import Gln.GaussianModel.SteinbergForms.FilledFibre.AnnulusChow.BaseFunctions.HolomorphicGraph

noncomputable section
namespace SteinbergForms.Filling.Chow
open GaussianFoundations Maass RankTwoForms ValuedField SteinbergRankThree SteinbergRankThree.Half Filter Topology Set Local.Lengths
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Bop (IsProj Deep Copies)
open SteinbergForms.Leaf (Pt toC)
open scoped MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] {n k : ℕ} {θ ε r d : ℝ} {w : Cl} {U a y : Bop K}

variable [AdicField σ K] [NeZero n] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]

variable (n) in
def inward : Set (Pt n) := {z | ‖z.base‖ ≤ (ℓ : ℝ) ^ (-3⁻¹ : ℝ)}

theorem exists_inward (n k) [NeZero n] : ∃ r ∈ Ioo (0 : ℝ) 1, ∀ z ∈ inward n, ‖abscissa k z.base‖ ≤ r :=
  ⟨_, ⟨Real.rpow_pos_of_pos Leaf.ell_gt_zero _, Real.rpow_lt_one_of_one_lt_of_neg Leaf.ell_gt
    (div_neg_of_neg_of_pos (show (4⁻¹ - 3⁻¹ : ℝ) < 0 by norm_num) (pow_pos Leaf.ell_gt_zero k))⟩, fun _ h => norm_abscissa h (by norm_num) k⟩

theorem abscissa_le (k) : ∀ z ∈ inward n, ‖abscissa k z.base‖ ≤ 1 := let ⟨_, l, h⟩ := exists_inward n k; fun z i => (h z i).trans l.2.le

variable (G m) in
abbrev Lines.level (l : Lines K) (k : ℕ) : Problem K (m + 1) G := l.problem G (abscissa k ·.base)

variable (K) in
theorem uniform_lines (toG : Γ →* G) (toSL : Γ →* SL(m + 1, ℚ_[ℓ])) : Uniform toG toSL (inward _) {Q | ∃ (k : ℕ) (l : Lines K), l.level m G k = Q} :=
  Lines.uniform K toG toSL abscissa_le (fun _ _ _ => by rw [Limit.base_move]) fun k _ t _ => analytic_abscissa k t

theorem exists_pin (H : Copies 2 U 1) (pU : IsProj U) (rU : U.rank = 2⁻¹) {S T Z : Set Site} (a : Sheets.holo K k) (cS : S.Countable) (cT : T.Countable) (cZ : Z.Countable)
    (oH : H.On T) (oa : ∀ z ∈ Sheets.disc k, (a.1 z).On Z) (dZ : Disjoint Z (S ∪ T)) (dT : Disjoint T S) (pε : 0 < ε) (pθ : 0 < θ) (N : ℝ) :
    ∃ l : Lines K, T ⊆ l.sites ∧ Disjoint l.sites S ∧ l.Solves 2⁻¹ ∧ ∃ δ > 0, ∀ {C M x y}, (l.level m G k).Affords C N θ M 0 x y → x.2 ∈ inward _ → Deep 0 y →
      (Deep θ (H.v 0 * H.w 0 * y) → y.len θ ≤ M + θ * ε) ∧ ∀ u, ‖x.2.base - Leaf.Roots.up u‖ ≤ δ → (graphKernelOperator H (a.1 (Sheets.level k u)) * y).len θ ≤ M + θ * ε := by
  have nz := norm_pos_iff.1 (gauge_pos k)
  obtain ⟨Z', A, c, lifts⟩ := Sheets.Zeros.exists_lifts (σ := σ) (gauge_mem k) nz a.2
  obtain ⟨r, hr, bd⟩ := exists_inward (m + 1) k
  obtain ⟨l, sub, dj, sol, read⟩ := exists_lines H pU rU lifts c cS cT cZ oH (fun w h => oa _ (gauge_mem k w h)) dZ dT hr pε pθ
  obtain ⟨s, hs, close⟩ := l.exists_close ((N + 1) * θ)
  obtain ⟨δ, pδ, near⟩ := near_abscissa k (lt_min hr.1 hs.1)
  refine ⟨l, sub, dj, sol, δ, pδ, fun {C M x y} h i dy => ?_⟩
  have key {w : Cl} (e : ‖toC w - abscissa k x.2.base‖ ≤ min r s) : ‖w‖ ≤ 1 ∧ (graphKernelOperator H (a.1 (1 + gauge k * w)) * y).len θ ≤ M + θ * ε := by
    rw [le_min_iff] at e
    have b : ‖w‖ ≤ r := by simpa using Local.add_le e.1 (bd _ i)
    refine ⟨b.trans hr.2.le, (read w b y dy).trans (add_le_add ((h _ ⟨w, s, b.trans hr.2.le, close, e.2, rfl⟩).trans_eq' ?_) le_rfl)⟩
    simpa [pair, cost, Lines.problem, add_mul] using len_twist (N * θ) y.lattice (twist θ (l.lattice w)) (l.within (Bop.deep_iff.1 dy) w θ)
  refine ⟨fun kill => ?_, fun u e => ?_⟩
  swap
  · replace e := near _ _ e; rw [abscissa_up] at e
    have := (key e).2; rwa [mul_div_cancel₀ _ nz, add_sub_cancel] at this
  obtain ⟨w, e⟩ := (Leaf.InC.dense (K := Cl)).exists_dist_lt (abscissa k x.2.base) (lt_min hr.1 hs.1)
  obtain ⟨b, le⟩ := key ((dist_eq_norm' ..).ge.trans e.le)
  exact (len_le_len_graphOperator_mul H (Bop.deep_zero_iff.2 (lifts.norm_value b)) kill).trans le

end SteinbergForms.Filling.Chow
