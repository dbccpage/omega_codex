import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Interior.RowComparison
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.GenericPoint.RelationsBetweenSteps

namespace FormsAsCovers.Summit.Prime.Term
open Filter Model Model.Over Products.Lat
open Products (xs)
open Products.Steps (tick)
open FormsAsCovers.Summit.Prime.Ends (generic)

variable {P ι : Type} [Grand.Limit.Divisors P] {d q k b : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Products.Lat.Frame ι X H} {W : Stage F} {S : Products.Generic.Site W}
  {M : Margins} {m : ℝ} (slow : S.g .slow = 1) (formula : ∀ δ > 0, W.plain.Formula (Function.update (S.g + grid M.q' 0 b 0) .slow δ) S.N) (inside : b < M.q')

section
include slow formula inside

theorem generic_le (mesh : k * q = M.q') {a} {x y : ℝ} (h : S.GenericLengthLe (fun n i => x * xs ⊤ ((S.N n).1 (F.deg (grid M.q' (k * a) b 0) n + F.deg (S.far i) n))) y) :
    x * generic (S.add (grid M.q' 0 b 0)) q a ≤ y := le_of_forall_pos_le_add fun ε p => by
  obtain ⟨r, r0, small⟩ := exists_pos_mul_lt p |x|
  obtain ⟨n, h, near⟩ := (Eventually.and h (Prime.Ends.le_generic (S := S.add (grid M.q' 0 b 0)) (ν := 0) (by simp [slow, grid]) formula
    (fun θ p => .of_forall fun n => by simpa using! Grand.Limit.Divisors.smul_mem p.le (F.convex_deg 1 n)) q a r0)).exists
  obtain ⟨i, h, near⟩ := (h.and near).exists
  have k0 : k ≠ 0 := left_ne_zero_of_mul (b := q) (by omega)
  beta_reduce at h near
  rw [show F.deg ((S.add (grid M.q' 0 b 0)).far i) n + a • (F.deg (tick .one q 1) n + (0 : ι → Deg H) n) = F.deg (grid M.q' (k * a) b 0) n + F.deg (S.far i) n by
    simp only [Products.Generic.Site.far, grid, F.deg_add, F.deg_by, ← mesh, Pi.zero_apply]; push_cast; rw [mul_div_mul_left _ _ (Nat.cast_ne_zero.2 k0)]; module] at near
  have u := S.unit_pos n i
  replace near := (abs_le.1 ((abs_mul ..).trans_le (mul_le_mul_of_nonneg_left near (abs_nonneg x)))).1
  change -(_ * (r * S.unit n i)) ≤ x * (_ - _ * S.unit n i) at near
  exact le_of_mul_le_mul_right (by linarith only [h, near, mul_le_mul_of_nonneg_right small.le u.le]) u

theorem Windows.total_mem (ω : Windows) (smooth : S.IsSmooth M m) (m0 : 0 < m) (η0 : 0 ≤ M.η) (mesh : k * ω.q = M.q') (le : ∀ r, ω.level d r ≤ ω.q) (r) {j : ℕ}
    (far : ω.q ≤ j * ω.level d r ∧ M.q' ≤ j * b) (room : (d + 2) * (k * ω.level d r) + F.r₁ < M.q' ∧ (d + 2) * b + F.r₂ + 1 < M.q')
    (tiny : (d + 2) * (F.r₁ + F.r₂ + 2) ^ M.q' * M.η ≤ 1 / 4) :
    ω.total (S.add (grid M.q' 0 b 0)) ∈ Set.Icc (m / (4 * (d + 1) ^ (d * j + 2))) ((2 ^ (d + 1) * (ω.count + 2) : ℕ) * m) := by
  have pos (a) : 0 ≤ generic (S.add (grid M.q' 0 b 0)) ω.q a := by
    simpa using generic_le slow formula inside mesh (a := a) (x := -1) (y := 0) (.of_forall fun _ => .of_forall fun _ => by simp [xs])
  constructor
  · refine le_trans ((div_le_iff₀' (by positivity)).2 ?_) (Finset.single_le_sum (fun i _ => pos (ω.level d i)) (Finset.mem_univ r))
    simpa only [neg_mul, neg_le_neg_iff] using generic_le slow formula inside mesh (a := ω.level d r) (x := -(4 * (d + 1) ^ (d * j + 2))) (y := -m) <|
      (Interior.large smooth m0 η0 (q := j) ⟨by rw [← mesh, mul_left_comm]; exact Nat.mul_le_mul_left k far.1, far.2⟩ room tiny).mono
        fun _ => (·.mono fun _ l => by simpa only [neg_mul, neg_le_neg_iff] using! l)
  refine (Finset.sum_le_card_nsmul _ _ m fun i _ => ?_).trans (by simp)
  simpa only [one_mul] using generic_le slow formula inside mesh (a := ω.level d i) (x := 1) (y := m) <|
    Eventually.mono (smooth.size _ ((Nat.mul_le_mul_left k (le i)).trans mesh.le) b inside) fun n => (·.mono fun t l => by
    beta_reduce
    rw [one_mul, show _ + F.deg (S.far t) n = F.deg ((S.add (grid M.q' (k * ω.level d i) b 0)).far t) n by simp only [Products.Generic.Site.far, F.deg_add]; abel]; exact l)

end

theorem formula_row {r : Presented W} {g : Point} {s t} (pos : g.Pos) (has : r.Has (g + Dir.two.by t + Dir.one.by s)) (e) :
    ∀ δ > 0, W.plain.Formula (Function.update (g + e) .slow δ) (Products.Generic.relations r s t) := fun _ => Products.Generic.formula_relations
  ⟨((pos.add _).add _).add _, fun j i => (has.2 j i).trans_le (by simp only [Pi.add_apply]; gcongr; exact le_self_add)⟩ (pos.add _)

end FormsAsCovers.Summit.Prime.Term
