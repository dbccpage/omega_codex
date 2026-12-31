import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.SurfaceCount.DivisionByLines
namespace SteinbergRankThree.Isogeny.Limit.Planes.Surface
open Finset
open scoped UpperHalfPlane
variable {R H : Type} [Ring R] [HasDim R] [AddCommGroup H] [Module R H]

theorem excess_step {A B C : Submodule R H} [FinDim A] {a b : ℝ} (h : excess A B ≤ a) (k : ∀ K, FinDim K → K ≤ A → K ≤ B → excess K C ≤ b - a) :
    excess A C ≤ b := by grw [excess_triangle A (A ⊓ B), excess_inf_left, h, k _ inferInstance inf_le_left inf_le_right, add_sub_cancel]

variable [Algebra ℂ R] [Module ℂ H] [IsScalarTower ℂ R H] {τ : Bool → ℍ} {ι : Type} [Fintype ι] {P Q : Submodule ℚ ℂ} {N : Numbers ι}
  {X : Surface τ ι P Q} {S : Stage R H τ N Q} {i : Fin N.n} {K : Submodule R (ℂ × ℂ → N.Idx → H)} [FinDim K] {E : ℝ}

theorem Covers.rough {L} (c : X.Covers i L E) (l : K ≤ X.onAll (S.U i.succ)) {D : ℝ} (p : 0 ≤ D) (h : ∀ κ, X.total L κ ≤ D) :
    excess K (X.onAll (S.U i.castSucc)) ≤ 21 * X.T * (N.r i * (2 * D) + E) := by
  have r := N.r_nonneg i
  have this (κ) := c.cost l subset_rfl (X.card_lines κ) 0 ⌊2 * D⌋₊ rfl (by simp) (by
    rw [Int.natCast_floor_eq_floor (by positivity)]
    cases κ <;> simp [deg, Int.le_floor] <;> linarith [h .row, h .col, h .diag])
  grw [onAll, excess_iInf_le, sum_kind, this, this, this, Nat.floor_le (by positivity : 0 ≤ 2 * D)]
  push_cast; linarith

theorem Covers.sharp {W : S.Piece P i} (c : X.Covers i W.slope E) (g : X.Good W.slope) (t : ∀ Φ ∈ K, X.Twisted Φ) (u : K ≤ X.onAll (S.U i.succ)) :
    excess K (X.onAll (S.U i.castSucc)) ≤ N.r i * ((vol (X.total W.slope) : ℤ) - #X.p.Y * #X.p.Z) + W.count X.q.s X.q.t X.p + 42 * X.T * E := by
  obtain ⟨m, l, k, hm, hl, hk, v, e⟩ := g.exists_eq
  have hY := X.card_Y
  have hZ := X.card_Z
  refine excess_step (c.cost u (X.new_subset (by omega)) (X.card_new .diag k) 0 (#X.p.Y + #X.p.Z + l + m + 2) rfl (by simp) (by simp [e, deg]; omega))
    fun K₁ _ l₁ a => ?_
  refine excess_step (c.cost (S := S) (by order) (X.new_subset (by omega)) (X.card_new .col l) (three 0 0 k) (#X.p.Z + m + 1) rfl
    (Kind.rec (by simp) (by simp) fun h => ⟨fun _ => v h, a⟩) (by simp [e, deg])) fun K₂ _ l₂ b => ?_
  have two {K'} (h : K' ≤ K₂) : ∀ κ, three 0 l k κ ≠ 0 → Valid X.q κ ∧ K' ≤ (X.new κ (three 0 l k κ)).inf (X.on (S.U i.castSucc) κ) :=
    Kind.rec (by simp) (fun _ => ⟨nofun, h.trans b⟩) fun n => ⟨fun _ => v n, h.trans (l₂.trans a)⟩
  refine excess_step (c.cost (S := S) (by order) (X.new_subset (by omega)) (X.card_new .row m) _ (#X.p.Y + 1) rfl (two le_rfl) (by simp [e, deg]; omega))
    fun K₃ _ l₃ d => ?_
  refine excess_step (cost_excess_grid_le W (fun Φ h => t Φ (l₁ (l₂ (l₃ h)))) (by order) (three m l k)
    (Kind.rec (fun _ => ⟨nofun, d⟩) (two l₃ .col) (two l₃ .diag)) e) fun K₄ _ l₄ z => ?_
  refine excess_step (c.cost_excess_inf_lines_le (κ := .row) (S := S) (by order) (X.p.Z_subset.trans subset_union_left) hZ X.p.Y_subset X.p.apart_Y
    (fun b m y n => le_iInf_iff.1 z (⟨y, n⟩, ⟨b, m⟩)) (three 0 l k) 1 rfl (two (by order)) (by simp [e, deg]; omega)) fun K₅ _ l₅ w => ?_
  refine excess_step (c.cost_excess_inf_lines_le (S := S) (by order) subset_rfl (X.card_lines .col) X.p.Z_subset X.p.apart_Z
    (fun b _ y n => w.trans ((inf_le n).trans (on_le_point nofun rfl))) (three m 0 k) 1 rfl
    (Kind.rec (fun _ => ⟨nofun, l₅.trans (l₄.trans d)⟩) (by simp) (two (by order) .diag)) (by simp [e, deg]; omega)) fun K₆ _ l₆ y => ?_
  have this (κ) (n : κ ≠ .col) := c.cost (K := K₆) (S := S) (by order) subset_rfl (X.card_lines κ) (three 0 (6 * X.T) 0) 0 (by cases κ <;> simp at n ⊢)
    (Kind.rec (by simp) (fun _ => ⟨nofun, y.trans (inf_mono (X.new_subset le_rfl))⟩) (by simp)) (by cases κ <;> simp [e, deg] <;> omega)
  grw [onAll, excess_iInf_le, sum_kind, excess_of_le y, this .row nofun, this .diag nofun]
  have r := N.r_nonneg i
  have : (k + l + m : ℝ) ≤ 6 * X.T := by norm_cast; omega
  simp only [e, vol, three]; push_cast
  linarith [mul_le_mul_of_nonneg_right this c.nonneg, mul_le_mul_of_nonneg_left c.rank X.T.cast_nonneg,
    show 0 ≤ N.r i * (#X.p.Y + #X.p.Z + 1) by positivity]
