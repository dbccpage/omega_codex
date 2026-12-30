import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.FiniteTestNatural
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.Bracket
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.EvenSites

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Generic
open RamanujanBound RamanujanBound.Axes Transport Filter Finset Robustness.Ranks
open Grand.Limit (Divisors)
variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {z W h Φ : Deg H} {t : Generic.Test (Y.all.axes H)}

variable (d) in
theorem reach_pos : 0 < reach d := by
  obtain ⟨_, _, _, C, one, -, le, -⟩ := (exists_reach d).choose_spec.1
  rw [reach_def]; exact Nat.cast_pos.1 (le.trans_lt' (by positivity))

theorem IsNatural.smul {κ} {c : ℝ} (p : 0 < c) : IsNatural (Y.all.rich H) κ h t → IsNatural (Y.all.rich H) κ h fun _ _ _ _ E => c * t E := by
  refine fun ⟨s, piece, sum⟩ => ⟨fun l _ _ _ _ E => c * s l E, fun l => ⟨fun R _ _ _ _ _ _ e x y z => (congrArg _ ((piece l).add R e x y z)).trans (mul_add ..), ?_⟩, fun ε q =>
    (sum _ (div_pos q p)).imp fun n k R _ _ _ E has => by grw [← mul_sum, ← mul_sub, abs_mul, k has, abs_of_pos p, ← mul_assoc, mul_div_cancel₀ _ p.ne']⟩
  obtain ⟨z, m, chain⟩ := (piece l).chain
  refine ⟨z, m, fun δ q dom => ?_⟩
  obtain ⟨k, y, e, a, b, dvd, deg⟩ := chain δ q dom
  refine ⟨k, y, e, a, b, dvd, fun i => ?_⟩
  obtain ⟨f, eq⟩ := deg i
  refine ⟨c • f, fun R _ _ _ E has kill => (congrArg (c * ·) (eq has kill)).trans ?_⟩
  simp [Finsupp.sum, Finsupp.support_smul_eq p.ne', mul_sum, mul_assoc]

variable (z W h Φ) in
structure Scale.IsOn (D : Scale ℕ (Y.all.rich H)) (b N : ℕ) : Prop where
  filter : D.𝒰 = hyperfilter ℕ
  degree (m : ℕ) : D.h m = h + (N * (b * (m + 1))) • Φ
  kind (m : ℕ) : D.κ m = kind Y z ((b * (m + 1)) • W)

theorem small_kind (nef : h ∈ (Y.all.rich H).nef) (dom : Dom (Y.all.rich H) Φ W) (cz : z ∈ (Y.all.rich H).nef) {n N : ℕ} (pos : 0 < n) (le : n ≤ N) (b : ℕ) :
    (kind Y z (b • W)).Small (Y.all.rich H) ((n : ℝ)⁻¹ • (h + (N * b) • Φ)) := by
  have rest := (Y.all.rich H).nef.smul_mem (show (0 : ℝ) ≤ (n : ℝ)⁻¹ by positivity) (add_mem nef (nsmul_mem (nef_sub dom.nef le) b))
  have e : (n : ℝ)⁻¹ • (h + (N * b) • Φ) = (n : ℝ)⁻¹ • (h + b • (N • Φ - n • Φ)) + b • Φ := by match_scalars <;> field
  refine ⟨?_, by rintro _ rfl; exact cz⟩
  rintro _ rfl
  exact e ▸ show Dom _ _ (b • W) from ⟨by convert add_mem rest (nsmul_mem dom.1 b) using 1; module, by convert add_mem rest (nsmul_mem dom.2 b) using 1; module⟩

theorem IsBounded.exists_scale {L₀ L K : ℝ} (le : IsBounded Y z W t L₀) (natural : ∀ (b : ℕ) ⦃h⦄, IsAmple (Y.all.rich H) h → IsNatural (Y.all.rich H) (kind Y z (b • W)) h t)
    (am : IsAmple (Y.all.rich H) h) (dom : Dom (Y.all.rich H) Φ W) (cz : z ∈ (Y.all.rich H).nef) (top : Dom (Y.all.rich H) (K • h) (Y.all.axes H).h) (K0 : 0 ≤ K)
    (pos : 0 < L) (big : |L₀| * cost d K ≤ L) (b) {N} (wide : reach d ≤ N) :
    ∃ D : Scale ℕ (Y.all.rich H), D.IsOn z W h Φ b N ∧ ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] (E : (Y.all.axes H).Mod R), D.t E = L⁻¹ * t E := by
  have ample (w : ℕ) : IsAmple (Y.all.rich H) (h + w • Φ) := am.imp fun _ => .imp_right fun k => add_sub_right_comm h .. ▸ add_mem k (nsmul_mem dom.nef w)
  refine ⟨⟨hyperfilter ℕ, fun m => h + (N * (b * (m + 1))) • Φ, fun m => kind Y z ((b * (m + 1)) • W), _, Frame.moves Y H, fun _ => ample _,
    fun _ => small_kind am.nef dom cz (reach_pos d) wide _, fun _ => (natural _ (ample _)).smul (inv_pos.2 pos), fun _ p => .of_forall fun m R _ _ _ E c has _ =>
      le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left ?_ c.2) p.le⟩, ⟨rfl, fun _ => rfl, fun _ => rfl⟩, fun _ _ _ _ _ => rfl⟩
  have l := le _ (ample _) R E has
  generalize N * (b * (m + 1)) = w
  have rest := (Y.all.rich H).nef.smul_mem K0 (nsmul_mem dom.nef w)
  rw [abs_mul, abs_of_pos (inv_pos.2 pos), inv_mul_le_iff₀ pos]
  have := size_nonneg (h + w • Φ) E
  have := (size_nonneg _ E).trans_eq (size_polar E)
  grw [l, le_abs_self L₀, ← big, ← size_polar, size_le (K := K) (a := (Y.all.axes H).h) (ample w).nef
    ⟨by convert add_mem top.1 rest using 1; module, by convert add_mem top.2 rest using 1; module⟩, mul_assoc]

end FormsAsCovers.Summit.Generic
