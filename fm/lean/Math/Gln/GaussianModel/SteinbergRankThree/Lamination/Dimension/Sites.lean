import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Subspaces
import Gln.GaussianModel.SteinbergRankThree.Lamination.Functions.Main

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half Filter MeasureTheory

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Γ H : Type} [Leaf P] {S : Set Site}

theorem Jets.on_app {J : Jets K P} {A} (a : IsOper A) {s : J.Fun} (l : ↑J.chart.sites ⊆ S) (o : ∀ z, (s z).On S) (z) : (J.app A s z).On S := by
  obtain ⟨R, h⟩ := J.exists_test a z
  obtain ⟨t, b⟩ := s.exists_bdd R
  refine (Bop.isClosed_on S).closure_subset (Metric.mem_closure_iff.2 fun ε p => ?_)
  obtain ⟨F, q, -, -, h⟩ := h (t - Real.logb ℓ (ε / 2))
  have e : (1 : ℝ) < ℓ := mod_cast one_lt_ell
  refine ⟨_, ?_, (dist_eq_norm ..).trans_lt ((h s t b).trans_lt ?_)⟩
  · exact Bop.On.sum fun y _ => ((on_ordOp ..).mono l).mul (o y)
  · rw [sub_sub_cancel, Real.rpow_logb (by linarith) e.ne' (half_pos p)]; exact half_lt_self p

variable [TopologicalSpace H] [MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H]

namespace Label.Source

variable {L : Label K P Γ H} {j : Cocycle σ P Γ} (T : L.Source j) {A : σ → (P → Cl) → P → Cl}

theorem on_only_app (Z) (a : IsOper A) (z) : ((L.only Z * L.app A) T.sec z).On T.sites := by
  rw [Module.End.mul_apply, Cuts.only_apply]
  exact ((L.on_cut Z).mono T.label_subset).mul (Jets.on_app a T.chart_subset T.on_sec z)

theorem on_sub_ker_app {Z : Set H} (_ : MeasurableSet Z) {A} (a : IsOper A) : On T.sites (T.sub (LinearMap.ker (L.only Z * L.app A))) :=
  T.on_sub_ker (T.on_only_app Z a)

end Label.Source

end SteinbergRankThree.Lam
