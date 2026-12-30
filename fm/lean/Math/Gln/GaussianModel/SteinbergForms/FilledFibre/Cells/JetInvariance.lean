import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.Supports
import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.ConstantBounds

noncomputable section
namespace SteinbergForms.Filling.Cells
open GaussianFoundations Maass RankTwoForms ValuedField Filter Set Topology MeasureTheory MulOpposite SteinbergForms.Leaf
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop
open SteinbergRankThree.Datum (ℓ)
open scoped NNReal Pointwise MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {n : ℕ} [NeZero n] {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K n Γ G} {P : CellParameters G} {S : Shape} {D : Discs S} {Z : Set Site} {μ r r' s t : ℝ} {x x' : G × Pt n}
  {Y V : Set (Pt n)} {A B : Set G} {F : Set SL(n, ℚ_[ℓ])} {φ ψ : L.Fun} {z : Pt n} {u : Bop K}

theorem CellParameters.ball_mono (P : CellParameters G) (z : Pt n) (l : r ≤ r') : P.ball z r ⊆ P.ball z r' := fun _ m => ⟨m.1, m.2.trans l⟩

theorem Discs.weight_eq {z'} (h : ‖z'.base - z.base‖ ≤ D.outer) (w) : D.weight w z z' = 1 := by
  rw [Discs.weight, max_eq_left (div_le_one_of_le₀ (NNReal.le_toNNReal_of_coe_le h) zero_le), NNReal.one_rpow]

theorem Fits.tube_subset (h : Fits P S Y F) (m : z ∈ Y) (t) (l : r ≤ r') : S.tube z t r ⊆ P.ball z r' := fun _ i => ⟨h.small z m _ _ i.1, i.2.trans l⟩

theorem Fits.tube_anti (h : Fits P S Y F) (l : s ≤ t) : S.tube z t r ⊆ S.tube z s r :=
  fun _ m => ⟨antitone_shell _ _ (div_le_div_of_nonneg_right l h.thick_pos.le) m.1, m.2⟩

theorem CellParameters.depth_pos (P : CellParameters G) : 0 < P.depth := by linarith [P.loss_pos, P.loss_le]

theorem Discs.outer_pos (D : Discs S) : 0 < D.outer := D.inner_pos.trans_le D.inner_le
theorem Discs.wide_pos (D : Discs S) : 0 < S.wide := D.inner_pos.trans D.inner_lt

theorem Discs.radius_mem (D : Discs S) (m : t ∈ Icc 0 P.depth) : D.radius P t ∈ Icc D.inner S.wide :=
  have p := (div_pos D.inner_pos D.wide_pos).le
  have l := (div_le_one D.wide_pos).2 D.inner_lt.le
  ⟨(div_le_iff₀' D.wide_pos).1 (Real.self_le_rpow_of_le_one p l ((div_le_one P.depth_pos).2 m.2)),
    mul_le_of_le_one_right D.wide_pos.le (Real.rpow_le_one p l (div_nonneg m.1 P.depth_pos.le))⟩

namespace Cell
variable (c : Cell L P D Z μ x) (h : Fits P S Y F)

theorem low_lift : Low c.lift univ (P.ball x.2 D.outer) (-(3 * P.loss)) :=
  c.lift_le.mono (subset_univ _) (fun _ m => m.1) fun _ m => by rw [D.weight_eq m.2, mul_one]

include h

theorem deep_of_ball (m : x.2 ∈ Y) (k : Low φ (x.1 • P.leaves.supp) (P.ball x.2 D.outer) t) : Deep t (c.read φ) :=
  c.deep (k.of_le .rfl (h.tube_subset m _ le_rfl))

private theorem low_sub_of (m : x.2 ∈ Y) (p : 0 ≤ s) (l : r ≤ D.outer) (a : φ.Near (P.ball x.2 S.wide) fun _ => pw (t + s))
    (H : ∀ χ : L.Fun, χ.Analytic (P.ball x.2 S.wide) → Low (φ - χ) univ (P.ball x.2 S.wide) t →
      Low (χ - op (c.read χ) • c.lift) (x.1 • P.leaves.supp) (S.tube x.2 (s - P.loss) r) (t + s - 5 * P.loss)) :
    Low (φ - op (c.read φ) • c.lift) (x.1 • P.leaves.supp) (S.tube x.2 (s - P.loss) r) (t + s - 5 * P.loss) := by
  obtain ⟨χ, a, (e : Low ..)⟩ := a
  have := P.loss_pos
  have o := P.ball_mono x.2 D.outer_le
  have i := h.tube_subset m (s - P.loss) l
  convert ((H χ a (e.of_le .rfl .rfl)).add (e.of_le (subset_univ _) (i.trans o))).sub
    ((c.low_lift.mul_deep (c.deep_of_ball h m (e.of_le (subset_univ _) o le_rfl))).of_le (subset_univ _) i) using 1
  simp only [map_sub, op_sub, sub_smul]; abel

theorem low_sub (m : x.2 ∈ Y) (k : Tamed P D x.2 t φ) :
    Low (φ - op (c.read φ) • c.lift) (x.1 • P.leaves.supp) (S.tube x.2 (P.depth - P.loss) D.inner) (t + P.depth - 5 * P.loss) :=
  have := D.rise_nonneg
  c.low_sub_of h m P.depth_pos.le D.inner_le k.near fun _ a e =>
    c.taylor a (by simpa using k.outer.sub (e.of_le .rfl (P.ball_mono x.2 D.outer_le))) (by simpa using k.wide.sub (e.of_le .rfl .rfl))

theorem coarse_sub (m : x.2 ∈ Y) (o : D.outer = S.wide) (i : s ∈ Icc (2 * P.loss) P.depth) (a : φ.Near (P.ball x.2 S.wide) fun _ => pw (t + s))
    (k : Low φ univ (P.ball x.2 S.wide) t) :
    Low (φ - op (c.read φ) • c.lift) (x.1 • P.leaves.supp) (S.tube x.2 (s - P.loss) (D.radius P s)) (t + s - 5 * P.loss) :=
  c.low_sub_of h m (by linarith [i.1, P.loss_pos]) (o ▸ (D.radius_mem ⟨by linarith [i.1, P.loss_pos], i.2⟩).2) a
    fun _ a e => c.coarse_taylor o i a (by simpa using k.sub e)

theorem deep_near (m : x.2 ∈ Y) (d : Deep 0 u) (l : s ≤ t) {b} (o : r ≤ S.wide)
    (H : ∀ χ : L.Fun, χ.Analytic (P.ball x.2 S.wide) → Low χ A (S.tube x.2 b r) t → Deep s (u * c.read χ))
    (a : φ.Near (P.ball x.2 S.wide) fun _ => pw t) (k : Low φ A (S.tube x.2 b r) t) : Deep s (u * c.read φ) := by
  obtain ⟨χ, a, (e : Low ..)⟩ := a
  exact ((H χ a (by simpa using k.sub (e.of_le (subset_univ _) (h.tube_subset m _ o)))).add
    (d.mul (c.deep_of_ball h m (e.of_le (subset_univ _) (P.ball_mono x.2 D.outer_le) le_rfl)))).of_eq (by simp [mul_sub])

theorem deep_core_near (m : x.2 ∈ Y) (a : φ.Near (P.ball x.2 S.wide) fun _ => pw t) (k : Low φ (x.1 • P.leaves.core) (S.tube x.2 P.depth D.inner) t) :
    Deep (t - (1 - P.err) * P.depth) (c.core * c.read φ) :=
  c.deep_near h m c.proj_core.deep (sub_le_self _ (mul_pos (sub_pos.2 P.err_mem.2) P.depth_pos).le) D.inner_lt.le (fun _ => c.deep_core) a k

theorem exists_map (m : x.2 ∈ Y) (M : L.End) (a : ∀ χ : L.Fun, χ.Analytic (P.ball x.2 S.wide) → (M χ).Analytic (P.ball x.2 S.wide))
    (b : ∀ χ A t, ∀ V ⊆ P.ball x.2 S.wide, Low χ A V t → Low (M χ) A V (t + s)) : ∃ u, Deep (s - 3 * P.loss) u ∧ ∀ φ t, Tamed P D x.2 t φ →
      Small (t + s + P.err * P.depth - 5 * P.loss) (2 * n * P.err * μ) (c.read (M φ) - u * c.read φ) := by
  refine ⟨_, c.proj_core.deep.mul (c.deep_of_ball h m ((b _ _ _ _ (P.ball_mono _ D.outer_le) c.low_lift).of_le (subset_univ _) .rfl le_rfl)),
    fun φ t k => ⟨(c.jets - c.core) * c.read (M φ), ?_, (rank_mul_le_left ..).trans c.rank_margin⟩⟩
  obtain ⟨⟨χ, i, e⟩, _⟩ := And.intro k.near P.loss_pos
  refine (c.deep_core_near h m ⟨_, a _ (i.sub ((c.analytic _).smul (c.read φ))), ?_⟩ (b _ _ _ _ (h.tube_subset m _ D.inner_lt.le)
    ((c.low_sub h m k).of_le (smul_set_mono P.leaves.core_subset) (h.tube_anti (sub_le_self _ P.loss_pos.le)) le_rfl))).mono.of_eq ?_
  · rw [← map_sub, sub_sub_sub_cancel_right]; exact (b _ _ _ _ .rfl e).of_le .rfl .rfl
  simp only [map_sub, map_smul, op_smul_eq_mul, sub_mul, c.jets_read]; noncomm_ring

theorem exists_move (c' : Cell L P D Z μ x') (m : x.2 ∈ Y) (m' : x'.2 ∈ Y) {γ} (f : L.toSL γ ∈ F) (g : (L.toG γ * x.1)⁻¹ * x'.1 ∈ P.leaves.step)
    (w : x.1 • P.leaves.supp ⊆ L.window) (d : apart x'.2 (L.toSL γ • x.2) ≤ S.wide) (b : ‖x'.2.base - x.2.base‖ ≤ D.inner) :
    ∃ u : Bop K, u.On Z ∧ Deep (-(3 * P.loss)) u ∧ ∀ φ t, Tamed P D x.2 t φ → Tamed P D x'.2 t φ →
      Low (L.act γ φ - φ) (L.toG γ • L.window) (P.ball x'.2 D.inner ∩ L.toSL γ • P.ball x.2 D.inner) (t + P.depth) →
      Deep (t + P.err * P.depth - 5 * P.loss) (c'.core * c'.read φ - u * c.read φ) ∧
      Small (t + P.err * P.depth - 5 * P.loss) (2 * n * P.err * μ) (c'.read φ - u * c.read φ) := by
  obtain ⟨_, _⟩ := And.intro P.loss_pos P.loss_le
  have T {t r} (i : t ∈ Icc 0 P.depth) (l : D.inner ≤ r) : S.tube x'.2 (t + P.loss) r ⊆ L.toSL γ • S.tube x.2 t r := fun z k => by
    obtain ⟨z, j, rfl⟩ := h.move _ f _ m' _ d t i k.1
    exact ⟨z, ⟨j, by simpa using Local.add_le k.2 (b.trans l)⟩, rfl⟩
  refine ⟨c'.core * c'.read (L.act γ c.lift), c'.on_core.mul (c'.on_read .rfl (c.on_lift.act γ)), c'.proj_core.deep.mul (c'.deep (t := -(3 * P.loss)) ?_), fun φ t k k' e => ?_⟩
  · have := (zero_add P.loss ▸ T ⟨le_rfl, P.depth_pos.le⟩ D.inner_le).trans (smul_set_mono (h.tube_subset m _ le_rfl))
    exact Low.of_le (c.low_lift.act γ) (by simp) this
  suffices H : _ from ⟨H, (c'.jets - c'.core) * c'.read φ, Deep.of_eq H (by rw [sub_mul, c'.jets_read]; abel), (rank_mul_le_left ..).trans c'.rank_margin⟩
  replace T := sub_add_cancel P.depth P.loss ▸ T (t := P.depth - P.loss) ⟨by linarith, by linarith⟩ le_rfl
  obtain ⟨χ, a, (o : Low ..)⟩ := k'.near
  refine ((c'.deep_core_near h m' (t := t + P.depth - 5 * P.loss) (φ := φ - op (c.read φ) • L.act γ c.lift)
    ⟨_, a.sub ((((c.analytic univ).act γ).subset (by simp)).smul (c.read φ)), by simpa using o.of_le .rfl .rfl⟩ ?_).mono).of_eq (by simp [mul_sub, mul_assoc])
  convert (Low.of_le ((c.low_sub h m k).act γ) ((P.leaves.smul_core g).trans (mul_smul ..).le) (by simpa using T) le_rfl).sub
    (e.of_le ((P.leaves.smul_core g).trans ((mul_smul ..).trans_le (smul_set_mono w))) (subset_inter (h.tube_subset m' P.depth le_rfl)
      (T.trans (smul_set_mono (h.tube_subset m _ le_rfl))))) using 1
  simp only [map_sub, map_smul]; abel

end Cell
end SteinbergForms.Filling.Cells
