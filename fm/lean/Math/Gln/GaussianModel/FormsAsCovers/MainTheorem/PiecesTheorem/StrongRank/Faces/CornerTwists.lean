import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Faces.ReadingRows
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Interior.GridCoordinates

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Strong
open GaussianFoundations.Laurent QuaternionForms Filter Topology Products
open Products.Lat (Dir Point)
local notation "Cvx" => Grand.Limit.IsConvex
variable {P ι τ : Type} [Grand.Limit.Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Lat.Frame ι X H} {W : Lat.Stage F}
  {S : Products.Generic.Site W} {Z : W.Sub} {rows : τ → Point} {n : ι}

omit [NeZero d] in
theorem share_mem {t : ι → ℝ} (lim : Tendsto t F.𝒰 (𝓝 0)) (pos : 0 ≤ t) {g : Point} (le : ∀ n, 0 ≤ (F.deg g n).1) : (fun n => t n • F.deg g n) ∈ smalls F := by
  obtain ⟨K, dom⟩ := (eventually_all.2 fun i => eventually_ge_atTop (g i : ℝ)).exists
  have cv (n) : Cvx (t n • F.deg g n).1 := (F.convex_deg g n).const_mul (pos n)
  refine ⟨fun θ p => ((lim.mul_const K).eventually_le_const ((zero_mul K).trans_lt p)).mono fun n l => dom_of (Y := X.self) (cv n) ?_, fun n => ⟨cv n, smul_nonneg (pos n) (le n)⟩⟩
  rw [show θ • F.deg 1 n - t n • F.deg g n = t n • (K • F.deg 1 n - F.deg g n) + (θ - t n * K) • F.deg 1 n by module]
  exact (Grand.Limit.IsConvex.const_mul (dom_deg (F := F) (Y := X.self) (g := g) (K := K) (e := 1) (by simpa using dom) n).2 (pos n)).add ((F.convex_deg 1 n).const_mul (sub_nonneg.2 l))

theorem Course.corner_of (R : Course S Z rows) {K : Type} [OpField K] {Y : X.Over} [Grand.Variety.Consts Y.C K] [Grand.Variety.Serves Y.C K] {Ξ : Prime.Yoneda.Exchange Y.C K}
    {T : Prime.Yoneda.NearSectionPair H Ξ} {c z z' : Deg H} {α β j : ℕ} (lag : R.lag.1 n = (j / (β + 1) : ℝ) • F.deg (S.L.up 1) n + (j / (α + 1) : ℝ) • F.deg (Dir.slow.by 1) n) (start : Cvx c.1)
    (legs : Fibres.Finer.FibreRefinement.IsLeg X z.1 ∧ Fibres.Finer.FibreRefinement.IsLeg X z'.1) (fast : (β + 1) • z = F.deg (S.L.up 1) n) (slow : (α + 1) • z' = F.deg (Dir.slow.by 1) n) (tie : Fibres.Finer.FibreRefinement.AreLegs z z' T)
    (eq : c + α • z' - F.deg S.g n = T.deg (0, 1) - z') : R.Corner n (j • T.deg 1 + c) z z' α β := by
  replace lag : R.lag.1 n = j • z + j • z' := by rw [lag, ← fast, ← slow]; match_scalars <;> field_simp
  have many : j • T.deg 1 = T.deg (j, j) := by rw [← map_nsmul]; congr 1; ext <;> simp
  refine ⟨legs, fast, slow, ?_, (tie j (j + 1)).imp fun _ => .imp fun _ e => e.trans (congrArg Subtype.val ?_)⟩
  · obtain ⟨m, φ, e⟩ := tie j j
    rw [lag, many, add_sub_right_comm]; exact Grand.Limit.IsConvex.add (u := (T.deg (j, j) - (j • z + j • z')).1) (e ▸ Grand.Limit.Divisors.unit_mem (X.unit m φ)) start
  rw [show T.deg (j, (j + 1 : ℕ)) = T.deg (j, j) + T.deg (0, 1) by rw [← map_add]; simp, eq_add_of_sub_eq eq.symm, lag, many]; module

open Prime.Interior in
theorem Course.twists_eq (R : Course S Z rows) {c h w : Prime.Interior.rows F} {r₀ : ℕ} (flat : twoFactorBound c = 0 ∧ twoFactorBound h = 0 ∧ tiny w = 0)
    (start : R.o = point (c + r₀ • (h + w)) ∧ R.e₀.1 = (tiny (c + r₀ • (h + w))).1) (step : R.p = point h ∧ R.q = point (h + w) ∧ R.e.1 = (tiny h).1) (n) (r : ℕ) :
    value n h = R.step n ∧ value n (c + (r₀ + r) • (h + w)) - (r₀ + r) • twoFactorBound w = R.start n + r • R.stride n ∧
      R.start n + r • R.stride n + (r₀ + r) • twoFactorBound w = r • value n (h + w) + value n (c + r₀ • (h + w)) := by
  have e₀ : R.start n = degree F n (point (c + r₀ • (h + w))) + Prime.Interior.term n (tiny (c + r₀ • (h + w))) := congrArg₂ (F.deg · n + · n) start.1 start.2
  have e₁ : R.step n = degree F n (point h) + Prime.Interior.term n (tiny h) := congrArg₂ (F.deg · n + · n) step.1 step.2.2
  have e₂ : R.stride n = degree F n (point (h + w)) + Prime.Interior.term n (tiny h) := congrArg₂ (F.deg · n + · n) step.2.1 step.2.2
  rw [e₀, e₁, e₂]; simp only [value_eq, map_add, map_nsmul, flat, map_zero]; and_intros <;> module

end FormsAsCovers.Summit.Strong
