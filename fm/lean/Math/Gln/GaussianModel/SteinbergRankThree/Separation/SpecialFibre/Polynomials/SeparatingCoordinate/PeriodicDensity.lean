import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Polynomials.SeparatingCoordinate.Defs
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Basic.RealFiniteParts
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Separation.Defs

noncomputable section
namespace SteinbergRankThree.Coordinates.Pattern
open Filter Topology GaussianFoundations GaussianFoundations.Galois Maass Half Separation
open scoped Pointwise

variable [Datum] {σ : Scale} {K M : Lin} [Tensor K] [Tensor M] {A : Addr → ℝ} {ε : ℝ}

def cosetMax (N : ℕ) (A : Addr → ℝ) (x : Addr) : ℝ := sSup ((fun v => A (x + v)) '' Addr.lattice N)

theorem isGreatest_cosetMax (h : Continuous A) (N x) : IsGreatest ((fun v => A (x + v)) '' Addr.lattice N) (cosetMax N A x) :=
  (Addr.isCompact_lattice.image (by fun_prop)).isGreatest_sSup ⟨_, 0, zero_mem _, rfl⟩

theorem isThickness_cosetMax (h : IsThickness A) (N) : IsThickness (cosetMax N A) := by
  obtain ⟨c, C, k, l⟩ := h
  refine ⟨Addr.isCompact_lattice.continuous_sSup (c.comp continuous_add), C + Addr.lattice N, k.add Addr.isCompact_lattice, fun x n => ?_⟩
  obtain ⟨v, m, e⟩ := (isGreatest_cosetMax c N x).1
  exact e ▸ l _ fun i => n ⟨_, i, -v, neg_mem m, by simp⟩

def smear (p : Pattern M) (N : ℕ) : Pattern M := { p with thick a := cosetMax N (p.thick a), isThickness a := isThickness_cosetMax (p.isThickness a) N }

theorem pull_smear (p : Pattern M) {N v} (m : v ∈ Addr.lattice N) : (p.smear N).pull 1 v = p.smear N := by
  refine ext rfl rfl rfl (fun a x => congrArg sSup (subset_antisymm ?_ ?_)) (fun _ => rfl) rfl <;> rintro _ ⟨w, i, rfl⟩
  · exact ⟨v + w, add_mem m i, congrArg (p.thick a) (by simp [add_assoc])⟩
  · exact ⟨w - v, sub_mem i m, congrArg (p.thick a) (by simp)⟩

theorem exists_smear (p : Pattern M) (e : 0 < ε) : ∃ N ≠ 0, (p.smear N).Near ε p := by
  obtain ⟨N, n, l⟩ := exists_lattice_subset (eventually_all.2 fun a =>
    ((p.isThickness a).family.pull (continuous_const (y := 1)) continuous_id).eventually_le 0 e)
  have h := p.height_pos
  refine ⟨N, n, e.le, rfl, ?_, ?_⟩ <;> rintro τ ⟨lo, -⟩ <;> refine ⟨p.degreeAt_mono (by linarith), fun a => ⟨a, le_rfl, fun x => ?_⟩⟩ <;>
    obtain ⟨⟨v, m, i⟩, g⟩ := isGreatest_cosetMax (p.isThickness a).continuous N x <;>
    simp only [thickAt, smear, max_eq_left lo, max_eq_left (add_nonneg lo e.le), le_max_iff]
  · have := g ⟨0, zero_mem _, congrArg _ (add_zero x)⟩
    left; nlinarith
  · have := (l v m a x).2
    simp only [Units.val_one, mul_one, id, add_zero, le_max_iff] at this i
    exact this.imp (fun _ => by nlinarith) fun _ => by nlinarith

variable [Complete K] [IsRich K] [AdicAction σ K]

theorem Basic.exists_near {p : Pattern K} (b : p.Basic) : ∃ ε > 0, ∀ q : Pattern K, q.Near ε p → q.Basic := by
  obtain ⟨ρ, n, s, ε, e, b⟩ := b
  refine ⟨ε / 8, by positivity, fun q h => ⟨ρ, n, s, ε / 2, half_pos e, fun z m ζ => (b z m ζ).imp fun u ⟨i, l⟩ => ⟨i, ?_⟩⟩⟩
  linarith [h.dist_value z ζ, (h.pull 1 u).dist_value z ζ, dist_triangle4 ((p.pull 1 u).value z ζ) ((q.pull 1 u).value z ζ) (q.value z ζ) (p.value z ζ),
    dist_comm ((p.pull 1 u).value z ζ) ((q.pull 1 u).value z ζ)]

theorem Basic.exists_periodic {p : Pattern M} {j : SitedFieldEmbedding M K} (b : (p.map j).Basic) :
    ∃ q : Pattern M, q.IsPeriodic ∧ (q.map j).Basic ∧ (∀ P, p.In P → q.In P) ∧ ∀ k : SitedFieldEmbedding M M, p.map k = p → q.map k = q :=
  let ⟨_, e, h⟩ := b.exists_near
  let ⟨N, n, l⟩ := p.exists_smear e
  ⟨p.smear N, ⟨N, n, fun _ => p.pull_smear⟩, h _ (l.map j), fun _ i => ⟨i.sub, i.label⟩, fun _ i => congr(smear $i N)⟩

end SteinbergRankThree.Coordinates.Pattern
