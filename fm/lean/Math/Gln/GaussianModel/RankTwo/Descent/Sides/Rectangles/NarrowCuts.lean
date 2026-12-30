import Gln.GaussianModel.RankTwo.Descent.Sides.Rectangles.FibreAxioms
import Gln.GaussianModel.RankTwo.Foundations.Cuts.WideCutVanishing
import Gln.GaussianModel.RankTwo.Foundations.Cuts.Rectangle

namespace RankTwoForms.Descent.Rectangles
open GaussianFoundations GaussianFoundations.Galois Maass Samp
variable {K : Lin} [Tensor K] {P : Type} {w v : Weight P} {X Z R V V' : Samp K P} {a b t t' x κ μ ν γ θ C ε : ℝ}

def Narrow (w v : Weight P) (X V : Samp K P) (t C ε : ℝ) : Prop :=
  ∀ η ≥ ε, X.SurvivingShareLE v V (t / w V.rank) (η * (w X.rank * w V.rank * v.mass)) (C * η * (w X.rank * v.mass))

theorem hasDoubleCut_one (k : X.RankLE v x) (x0 : 0 < x) (p : 0 < V.size) (p' : 0 < V'.size) : X.HasDoubleCut v V V' t t' x 1 := by
  have cut {X V : Samp K P} {x} (k : X.RankLE v x) (p : 0 < V.size) (t) : ∃ Y s, X.CutsTo v V t (1 * x * v V.rank) Y s := by
    have d : (X * V).DimLE v 0 (1 * x * v V.rank) :=
      ⟨_, .refl _, by simp, by rw [mul_comm X, rank_mul']; linarith [k.mean_mul_le V.rank_nonneg]⟩
    obtain ⟨Y, s, c, -⟩ := d.exists_cutsTo |t|
    exact ⟨Y, s, c.mono (le_abs_self t)⟩
  obtain ⟨Y, s, c⟩ := cut k p t
  have ky := c.isPart.rankLE k
  obtain ⟨Z, s', c'⟩ := cut ky p' t'
  have := c.pos; have := c'.pos
  exact ⟨k, Y, s, c, ky, Z, s', c', (c'.isPart.rankLE ky).generates (by simpa using Z.mean_rank_nonneg v)⟩

variable [Complete K] [IsRich K]

theorem Wide.narrow [w.IsMean] (h : Wide w R V ((1 + γ) * a) (ε * v.mass)) (k : 0 < κ) (l : v ≤ w) (r : Level w R) (x : Level w X) (u : Level w V) (z : Level w Z)
    (block : (1 - ε) * ν * v.mass ≤ dim w v κ (Z * V) ν) (low : (1 - ε) * (a * ν) * v.mass ≤ dim w v κ (X * Z) (a * ν))
    (high : dim w v κ (X * R * Z) (2 * (1 + γ) * (a * ν)) ≤ (1 + ε) * (2 + γ) * (a * ν) * v.mass) (γ1 : γ ≤ 1) (γ0 : 0 < γ := by positivity)
    (a0 : 0 < a := by positivity) (ν0 : 0 < ν := by positivity) (ε0 : 0 ≤ ε := by positivity) : Narrow w v X V ((1 + γ) * a) (24 / γ) ε := by
  intro η le
  have := r.pos; have := x.pos; have := u.pos; have := z.pos; have := v.mass_nonneg
  have e : a / w V.rank * w V.rank * (κ * ν) = κ * (a * ν) := by field_simp
  refine ((hasCut_cell h u l le_rfl).survivingShareLE_of_wide_cut (a := a / w V.rank) (ν := κ * ν) ((x.cell l).generates.mono ε0) (u.cell l) (z.cell l) (by gcongr; nlinarith)
    ?_ ?_ ?_ η).mono le_rfl le_rfl ?_
  · rw [(z.mul u).hull_eq k, u.mean_mul]; linear_combination κ * w Z.rank * w V.rank * block
  · rw [e, (x.mul z).hull_eq k, z.mean_mul]; linear_combination κ * w X.rank * w Z.rank * low
  · rw [show 2 * ((1 + γ) * a / w V.rank) * w V.rank * (κ * ν) = κ * (2 * (1 + γ) * (a * ν)) by field_simp, ((x.mul r).mul z).hull_eq k, z.mean_mul, r.mean_mul]
    grw [high]; apply le_of_eq; field_simp; ring
  · have eq : (1 + γ) * a / w V.rank / ((1 + γ) * a / w V.rank - a / w V.rank) = (1 + γ) / γ := by field_simp; simp [γ0.ne']
    have := ε0.trans le
    grw [eq, show ε ≤ η from le, show 1 + γ ≤ 2 by linarith]; apply le_of_eq; ring

theorem Narrow.hasDoubleCut (d : Narrow w v (X * V') V a C ε) (d' : Narrow w v (X * V) V' b C ε) (k : 0 < κ) (l : v ≤ w) (x : Level w X) (u : Level w V)
    (u' : Level w V') (s : V.size = 1) (s' : V'.size = 1) (mult : (X * V * V').MultLE v (κ * μ) (ε * v.mass * w (X * V * V').rank))
    (low : (1 - γ) * (a * b * μ) * v.mass ≤ dim w v κ X (a * b * μ)) (fine : w V.rank ≤ γ * a) (fine' : w V'.rank ≤ γ * b) (C1 : 1 ≤ C) (le : C ^ 4 * ε ≤ γ)
    (γ1 : γ ≤ 1) (θ1 : θ ≤ 1) (a0 : 0 < a := by positivity) (b0 : 0 < b := by positivity) (μ0 : 0 < μ := by positivity) (θ0 : 0 < θ := by positivity)
    (ε0 : 0 ≤ ε := by positivity) : X.HasDoubleCut v V V' ((1 - θ) * (a / w V.rank)) ((1 - θ) * (b / w V'.rank)) (w X.rank) (9 * γ / θ ^ 2) := by
  have := x.pos; have := u.pos; have := u'.pos
  refine hasDoubleCut_of_rectangle (μ := κ * μ) (by simpa only [Narrow, u'.mean_mul] using d) (by simpa only [Narrow, u.mean_mul] using d')
    (mult.mono le_rfl (by rw [u'.mean_mul, u.mean_mul]; linarith)) (x.cell l).le (u.cell l) (u'.cell l) ?_
    (by rwa [s, inv_one, ← mul_div_assoc, one_le_div u.pos]) (by rwa [s', inv_one, ← mul_div_assoc, one_le_div u'.pos]) C1 le γ1 θ1 (by simp [s]) (by simp [s'])
  rw [show a / w V.rank * w V.rank * (b / w V'.rank * w V'.rank * (κ * μ)) = κ * (a * b * μ) by field_simp, x.hull_eq k]
  linear_combination κ * w X.rank * low

end RankTwoForms.Descent.Rectangles
