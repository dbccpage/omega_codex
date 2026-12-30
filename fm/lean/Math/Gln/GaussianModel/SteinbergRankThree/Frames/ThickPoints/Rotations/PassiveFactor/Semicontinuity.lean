import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Subspaces
import Gln.GaussianModel.SteinbergRankThree.Lamination.Functions.Basic
import Gln.GaussianModel.SteinbergRankThree.Adic.Lattice.BlockMatrices

namespace SteinbergRankThree.Lam
open GaussianFoundations Maass RankTwoForms Half ValuedField Filter Topology
open scoped ENNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] {X : Type*} [AddCommGroup X] [Module (Bop K)ᵐᵒᵖ X]
  {M : Submodule (Bop K)ᵐᵒᵖ X} {d : ℝ≥0∞} {κ P : Type} [Fintype κ] [Leaf P]

theorem act_column_le_ball {v : κ → Bop K} {t : ℝ} (h : ∀ u, ‖v u‖ ≤ (ℓ : ℝ) ^ (-t)) : (column v).act (ball 0) ≤ ball t := by
  convert Bop.act_toMap_le (a := .of fun u (_ : Unit) => v u) fun u _ => h u
  ext; simp [Bop.toMap_apply]

theorem dim_columns_le_of_tendsto {Φ : X →ₗ[(Bop K)ᵐᵒᵖ] κ → Bop K} {Ψ : ℕ → X →ₗ[(Bop K)ᵐᵒᵖ] κ → Bop K}
    (t : ∀ s ∈ M, ∀ u, Tendsto (Ψ · s u) atTop (𝓝 (Φ s u))) (h : ∀ n, dim (M.map (Ψ n)) ≤ d) : dim (M.map Φ) ≤ d := by
  refine dim_le_of_fg ?_
  rintro _ l ⟨F, rfl⟩
  choose! s m e using fun v (m : v ∈ F) => l (Submodule.subset_span m)
  let Y (y : (κ → Bop K) → κ → Bop K) : K.Mod κ := F.sup fun v => (column (y v)).act (ball 0)
  have r (v : κ → Bop K) : span ((column v).act (ball 0)) = (column v).range := by rw [span_act, span_ball]
  have : colSpan (.span _ (F : Set (κ → Bop K))) ≤ span (Y id) :=
    gc_colSpan.l_le (Submodule.span_le.2 fun v m => (r v).ge.trans (gc_span.monotone_l (Finset.le_sup (f := fun v => (column v).act (ball 0)) m)))
  grw [dim_eq_rk_colSpan, this]
  refine le_of_tendsto' (ENNReal.tendsto_ofReal (tendsto_lead_atTop _)) fun c => ?_
  obtain ⟨n, k⟩ := (F.eventually_all.2 fun v p => eventually_all.2 fun u =>
    Metric.tendsto_nhds.1 (t _ (m v p) u) _ (Real.rpow_pos_of_pos (one_pos.trans Bop.one_lt) (-(c + 1)))).exists
  have a : Y id ≤ Y (Ψ n ∘ s) ⊔ ball (c + 1) := Finset.sup_le fun v p => by
    rw [id, ← add_sub_cancel (Ψ n (s v)) v, column_add]
    exact (act_add_le ..).trans (sup_le_sup (Finset.le_sup (f := fun v => (column (Ψ n (s v))).act (ball 0)) p)
      (act_column_le_ball fun u => by simpa [e v p, dist_eq_norm'] using (k v p u).le))
  have b : span (Y (Ψ n ∘ s)) ≤ colSpan (M.map (Ψ n)) :=
    span_le_iff.2 (Finset.sup_le fun v p => span_le_iff.1 ((r _).le.trans (le_colSpan ⟨_, m v p, rfl⟩)))
  grw [lead_le_of_le_sup_ball a (lt_add_one c), rk_lead_le, b, ← dim_eq_rk_colSpan, h]

variable [AdicField σ K] {J : Jets K P} {Φ : X →ₗ[(Bop K)ᵐᵒᵖ] J.Fun} {Ψ : ℕ → X →ₗ[(Bop K)ᵐᵒᵖ] J.Fun}

theorem dim_le_of_tendsto (t : ∀ s ∈ M, ∀ z, Tendsto (Ψ · s z) atTop (𝓝 (Φ s z))) (h : ∀ n, dim (M.map (Ψ n)) ≤ d) : dim (M.map Φ) ≤ d := by
  rw [dim_eq_iSup_map J.jetAt fun _ _ h => Jets.Fun.ext h]
  refine iSup_le fun S => ?_
  rw [← Submodule.map_comp]
  exact dim_columns_le_of_tendsto (Ψ := fun n => (LinearMap.pi fun z : S => J.jetAt z) ∘ₗ Ψ n) (fun s m z => t s m z) fun n => by
    grw [Submodule.map_comp, dim_map_le, h]

theorem dim_quot_le_of_tendsto {N : J.Sub} (f : dim N ≠ ⊤) (t : ∀ s ∈ M, ∀ z, Tendsto (Ψ · s z) atTop (𝓝 (Φ s z)))
    (h : ∀ n, dim ((M.map (Ψ n)).map N.mkQ) ≤ d) : dim ((M.map Φ).map N.mkQ) ≤ d := by
  have e (Φ : X →ₗ[(Bop K)ᵐᵒᵖ] J.Fun) : dim ((M.map Φ).map N.mkQ) ≤ d ↔ dim ((M.prod N).map (Φ.coprod .id)) ≤ d + dim N := by
    rw [LinearMap.coprod_map_prod, Submodule.map_id, ← dim_quot_add_eq_sup, ENNReal.add_le_add_iff_right f]
  exact (e Φ).2 (dim_le_of_tendsto (fun s m z => (t s.1 m.1 z).add_const (s.2 z)) fun n => (e _).1 (h n))

end SteinbergRankThree.Lam
