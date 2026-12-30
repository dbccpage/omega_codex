import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.HilbertFunctional.TranslationDirectImage
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.HodgeBound.ApproximateSplitting
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.CoveredQuotients.GroundModuleConversion
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Lengths

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.ExactTestTheory
open Transport Filter Topology
open Grand.Limit (Divisors IsConvex)

variable {P I : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex}

theorem isAlong_of {R : Type} [Ring R] [RamanujanBound.BigLength R] {Y : X.Over} {E : (Y.all.axes H).Mod R} {h : Deg H} (k : Diagonal.SheafComparison.Thick h E) (am : IsAmple (Y.all.rich H) h)
    (large : Diagonal.IsLarge h.1) : IsAlong E := fun p g _ pos => by
  obtain ⟨⟨U, cU, l⟩, c, c0, big⟩ := And.intro (Summit.Model.exists_convex_ge g) large
  obtain ⟨C, m⟩ := Divisors.exists_le cU
  have le : g.1 ≤ ((|C| + 1) * c) • h.1 := fun x => (l x).trans ((le_abs_self _).trans ((m x).trans ((mul_le_mul ((le_abs_self C).trans (lt_add_one _).le) (big x)
    (Grand.Limit.majorant_pos x).le (by positivity)).trans (mul_assoc ..).ge)))
  have y0 : 0 < (|C| + 1) * c := by positivity
  generalize (|C| + 1) * c = y at le y0
  obtain ⟨K, K0, a, b⟩ := ((eventually_ge_atTop 0).and ((am.eventually p).and (am.eventually (g - y • h)))).exists
  have lim := ((Tendsto.comp k (mul_zero y ▸ TendstoNhdsWithinIoi.const_mul y0 (tendsto_id (x := 𝓝[>] 0)) :)).const_mul (1 + cost d K)).const_mul (cost d K)
  rw [mul_zero, mul_zero] at lim
  refine squeeze_zero' (.of_forall fun _ => loss_nonneg ..) (eventually_of_mem (Ioc_mem_nhdsGT one_pos) fun δ i => (loss_le am.nef a ..).trans
    (mul_le_mul_of_nonneg_left ?_ (cost_twist_constant_pos ..).le)) lim
  replace le : (δ • g).1 ≤ ((y * δ) • h).1 := by rw [mul_comm, mul_smul]; exact smul_le_smul_of_nonneg_left le i.1.le
  exact Robustness.Hodge.loss_le_of_broad (w := δ • g) (g := (y * δ) • h) am.nef (smul_nonneg i.1.le pos) (Dom.of_le (x := δ * K) am.nef ((b.smul i.1.le).congr (by module) (by module))
    (mul_le_of_le_one_left K0 i.2)) (Y.all.one ((smul_nonneg i.1.le pos).trans le)) (.mono (sub_nonneg.2 le) (.of_mem (convex P).Convex.zero_mem (Y.all.one le_rfl))) E

theorem HasFull.hasNorm {l : Filter I} {p : I → Deg H} {t b} (k : HasFull X l p t b) (w K : ℝ) : ∀ᶠ i in l, ∀ ⦃h : Deg H⦄, IsAmple (X.self.all.rich H) h → Diagonal.IsLarge h.1 →
    Dom (X.self.all.rich H) (K • h) (p i) → Diagonal.SheafComparison.HasNorm X (w • t i) h (|w| * |b| * cost d K) := Eventually.mono k fun i k h am large dom => by
  have := cost_twist_constant_pos d K
  refine ⟨by positivity, fun R _ _ _ E thick => ?_⟩
  have := size_nonneg (p i) E
  grw [LinearMap.smul_apply, smul_eq_mul, abs_mul, k (isAlong_of thick am large), mul_assoc, mul_assoc, ← size_le am.nef dom, ← le_abs_self b]

end FormsAsCovers.Summit.Robustness.ExactTestTheory
