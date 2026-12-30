import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.SectionDecomposition

noncomputable section
namespace SteinbergForms.Filling.Chow
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Set MeasureTheory Stokes Stokes.Make
open SteinbergRankThree (Bop AdicField)
open SteinbergForms.Leaf (Pt Setting Rim Roots)
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G] [TopologicalSpace G]
  [MeasureSpace G] {L : Setting K (m + 1) Γ G} {b : Stage.Back L} {A : Leaf.Annulus} {c : Rim} {μ ε : ℝ}

theorem Uniform.exists_fibre {𝒟 𝒬} (h : Uniform L.toG L.toSL 𝒟 𝒬) (two : 2 ≤ m) (dom : ∀ z : Pt (m + 1), z.base ∈ A.set 0 → z ∈ 𝒟) (s : Stock L b.home) (pμ : 0 < μ)
    (holds : A.Holds μ c) (e : 0 < ε) : ∃ U ∈ generic c, ∃ N ≥ 1, N = overshoot m ε ∧ ∃ w₀ > 0, ∀ Q ∈ 𝒬, ∀ {α κ w}, Q.Fills 𝒟 α κ → 0 ≤ κ → w₀ * Q.scale ≤ w → ∃ F : ℕ → ℝ, ∀ n : ℕ, ∃ β > 0,
      HoldsForStageData b A Q fun {_ Y} t => ∀ᶠ X in stocked Y s c, ∃ S, Solution t Q (level w (.single c β) (-(β * c.depth))) S ∧ α - ε ≤ mean t X.1 X.2 S 1 ∧
        ∀ j ≤ n, ∀ θ ∈ Ioc (0 : ℝ) n, JetColengthLeCost t Q (level w (.single c β) (-(β * c.depth))) S {z ∈ region A (coords m) j | z.base ∈ U} j N θ (((N + 1) * κ + ε) * θ + F j) := by
  obtain ⟨δ, d0, small, eδ⟩ : ∃ δ > 0, 10 * δ < min ε 1 ∧ δ = min ε 1 / 20 := ⟨_, by positivity, by linarith [lt_min e one_pos], rfl⟩
  obtain ⟨d1, d2⟩ := lt_min_iff.1 small
  obtain ⟨γ, g0, lγ⟩ := exists_margin (half_pos pμ)
  obtain ⟨U, u, N, N0, eN, w₀, w0, M, M0, cheap⟩ := h.exists_large_part_colength_le dom s pμ holds d0 e
  obtain ⟨g, -, M', M1, lower⟩ := exists_lower (A₀ := shrink A γ) (c := c) two s g0 (holds_shrink holds (by linarith)) d0
  replace lower := lower (A := A) g0 ⟨holds.1.trans (by simp; linarith), fun x i => (holds.2 x i).trans' (by simp; linarith)⟩ (by simp)
  refine ⟨U, u, N, N0, by rw [eN, eδ]; rfl, w₀, w0, fun Q q α κ w fills k0 lw => (fills.member q).elim fun Φ member => (cheap Φ Q.scale_pos k0 lw).imp fun F cheap n => ?_⟩
  clear eN eδ
  have pw : 0 < w := lw.trans_lt' (mul_pos w0 Q.scale_pos)
  obtain ⟨β, b₁, b₂, b₃⟩ := ((eventually_ge_atTop w).and ((eventually_ge_atTop (M * (n + 1))).and (eventually_ge_atTop M'))).exists
  have b0 := pw.trans_le b₁
  refine ⟨β, b0, ((cheap member n (n + 1) (by positivity) β b₁ b₂ A fun _ p => ⟨_, p, le_rfl⟩).and (lower Q (β := .single c β) pw one_pos (by simpa) (fun x l => (l.not_ge (Finsupp.single_nonneg.2 b0.le x)).elim)
    (by simp +contextual) (generic_single c β))).mono fun {R Y} t dZ ⟨cheap, lower⟩ => (lower _ le_rfl).mono fun X ⟨J, _, ⟨S, ripe, on, cut, count⟩, lower⟩ => ?_⟩
  have sQ := Q.subset; have := R.isSwap.disjoint; have := R.sites.trans R.subset; have oN := Q.on_new
  have sol : Solution t Q _ (MulOpposite.op Q.new • S) := ⟨ripe.smul Q.isProj.deep le_rfl fun _ => (zero_add _).ge, (on.mono (by sites)).smul (by sites), by rw [map_smul, cut],
    by rw [map_smul, on.left_eq (by sites), smul_smul, ← MulOpposite.op_mul, Q.isProj.idem]⟩
  obtain ⟨k, proj, off, rank, costs⟩ := cheap _ sol
  replace sol := sol.smul proj.deep off
  refine ⟨_, sol, ?_, fun j l θ i => costs j l θ ⟨i.1, by linarith [i.2]⟩⟩
  replace lower := lower _ sol.toRipe sol.cut
  have v0 : 0 < R.cut.rank * s.unit * (w ^ (2 * m) * β) := by have := R.pos; have := s.pos; positivity
  simp only [Finsupp.single_eq_same, mul_one] at count lower
  rw [map_smul, map_smul, op_smul_eq_mul, op_smul_eq_mul] at lower
  have a := Bop.count_le_add δ (J.read S * Q.new) (J.read S * Q.new * k)
  have o := J.on_read on .rfl
  grw [← mul_one_sub, Bop.count_le_rank δ (_ * (1 - k)), Bop.rank_mul_le_right, rank] at a
  have b := Bop.mul_count_le (J.read S * Q.new * k) (show δ ≤ 1 by linarith)
  nth_rw 1 [(o.commute oN (by sites)).eq, Q.isProj.count_mul oN o (by sites)] at a
  generalize R.cut.rank * s.unit * (w ^ (2 * m) * β) = v at *
  have r0 := Q.new.rank_nonneg; have r1 := Q.new.rank_le_one
  have key : (1 - δ) * (α - 2 * δ) ≤ (1 + δ) * (mean t X.1 X.2 (MulOpposite.op k • MulOpposite.op Q.new • S) 1 + δ) := le_of_mul_le_mul_left (by
    have : v * (α - 2 * δ) ≤ (J.read S * Q.new * k).count δ := by nlinarith [mul_pos v0 d0]
    nlinarith) v0
  have : α ≤ 1 + δ := by nlinarith [(1 - k).rank_nonneg]
  nlinarith

end SteinbergForms.Filling.Chow
