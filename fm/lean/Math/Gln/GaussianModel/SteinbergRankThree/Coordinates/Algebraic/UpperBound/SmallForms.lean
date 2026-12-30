import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Module.Main
import Gln.GaussianModel.SteinbergRankThree.Adic.Lattice.BlockMatrices

noncomputable section

namespace SteinbergRankThree.Coordinates.Theta.Upper
open Filter Topology GaussianFoundations Maass RankTwoForms ValuedField Lam MulOpposite Matrix

variable [Datum] {K : Lin} [Tensor K] [ValuedField K] {ι κ α : Type} {c c' : ℝ} {P Q : (ι → Bop K) → Prop}

def Mostly (c : ℝ) (P : (ι → Bop K) → Prop) : Prop :=
  ∃ N : Submodule (Bop K)ᵐᵒᵖ (ι → Bop K), Full N ∧ dim (Submodule.map N.mkQ ⊤) ≤ .ofReal c ∧ ∀ v ∈ N, (∀ j, ‖v j‖ ≤ 1) → P v

theorem Mostly.mono (h : Mostly c P) (l : c ≤ c') (k : ∀ v, (∀ j, ‖v j‖ ≤ 1) → P v → Q v) : Mostly c' Q :=
  let ⟨N, f, d, h⟩ := h; ⟨N, f, by grw [d, l], fun v m n => k v n (h v m n)⟩

theorem Mostly.of_ker (Ψ : κ → (ι → Bop K) →ₗ[(Bop K)ᵐᵒᵖ] Bop K) (d : dim (Submodule.map (LinearMap.pi Ψ) ⊤) ≤ .ofReal c)
    (h : ∀ v, (∀ k, Ψ k v = 0) → (∀ j, ‖v j‖ ≤ 1) → P v) : Mostly c P :=
  ⟨LinearMap.ker (.pi Ψ), LinearMap.ker_pi Ψ ▸ .iInf fun _ => .ker_op _, by rwa [dim_map_ker], fun v m => h v (congrFun m)⟩

theorem Mostly.of_forall (h : ∀ v, P v) : Mostly c P := ⟨⊤, .top, by simp [-Submodule.map_top], fun v _ _ => h v⟩

theorem Mostly.mulVec [Fintype κ] (h : Mostly c P) (a : Matrix ι κ (Bop K)) (n : ∀ j k, ‖a j k‖ ≤ 1) : Mostly c fun v => P (a *ᵥ v) := by
  obtain ⟨N, f, d, h⟩ := h
  let Φ : (κ → Bop K) →ₗ[(Bop K)ᵐᵒᵖ] ι → Bop K := ⟨⟨(a *ᵥ ·), mulVec_add a⟩, fun _ _ => mulVec_smul ..⟩
  refine ⟨N.comap Φ, f.comap _, ?_, fun v m l => h _ m fun j => ?_⟩
  · rw [← N.ker_mkQ, ← LinearMap.ker_comp, dim_map_ker, Submodule.map_comp]; exact (dim_mono (Submodule.map_mono le_top)).trans d
  · exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun k _ => by grw [norm_mul_le, n, l, one_mul]

theorem exists_toMap [Fintype ι] [Fintype κ] {e : K.Map ι κ} (h : e.act (ball 0) ≤ ball 0) : ∃ a, (∀ k j, ‖a k j‖ ≤ 1) ∧ Bop.toMap a = e := by
  classical
  have d (k : κ) (j : ι) : Divisible 0 ((Lin.Map.ofMat (.pull fun _ => k)).comp (e.comp (.ofMat (.push fun _ => j)))) := by
    simp only [Divisible, act_comp, act_ofMat]; exact map_le_ball _ ((act_mono _ (map_le_ball _ le_rfl)).trans h)
  refine ⟨.of fun k j => .mk _ ⟨0, d k j⟩, fun k j => Bop.norm_le_one_iff.2 (d k j), ?_⟩
  ext x k
  have : x = ∑ j, (Mat.push fun _ : Unit => j).app fun _ => x j := by ext; simp [apply_ite Finset.card]
  conv_rhs => rw [this]
  simp [Bop.toMap_apply]

theorem dim_le_of_mostly [Finite ι] [Finite κ] (Φ : (ι → Bop K) →ₗ[(Bop K)ᵐᵒᵖ] κ → Bop K) (h : ∀ ε > 0, Mostly c fun v => ∀ k, ‖Φ v k‖ ≤ ε) :
    dim (Submodule.map Φ ⊤) ≤ .ofReal c := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  obtain ⟨F, hF⟩ := exists_column_map Φ
  rw [dim_eq_rk_colSpan, colSpan_map hF, colSpan_top]
  have lim := tendsto_lead_atTop (F.act (ball 0))
  rw [span_act, span_ball] at lim
  refine le_of_tendsto' (ENNReal.tendsto_ofReal lim) fun t => ?_
  obtain ⟨N, f, d, h⟩ := h (ℓ ^ (-(t + 1))) (Real.rpow_pos_of_pos (one_pos.trans Bop.one_lt) _)
  obtain ⟨e, m, i, l⟩ := exists_proj_act (ball 0) (colSpan N)
  obtain ⟨a, n, rfl⟩ := exists_toMap (l.trans_le inf_le_left)
  have sum (x) : Bop.toMap a x = ∑ j, column (a · j) fun _ => x j := by ext; simp [Bop.toMap_apply]
  have mem (j) : (a · j) ∈ N := f.mem <| le_colSpan_iff.1 fun _ k => by
    classical
    obtain ⟨x, -, rfl⟩ := Lin.Map.mem_image.1 k
    convert m (Pi.single j (x ()))
    rw [sum, Fintype.sum_eq_single j fun k n => by simp [n, ← Pi.zero_def, -column_apply]]; simp
  have small : (F.comp (Bop.toMap a)).act (ball 0) ≤ ball (t + 1) := by
    convert Bop.act_toMap_le (a := .of fun k j => Φ (a · j) k) fun k j => h _ (mem j) (n · j) k
    ext x k
    rw [Lin.Map.comp_apply, sum, map_sum]; simp only [← Lin.Map.comp_apply, ← hF]; simp [Bop.toMap_apply]
  have le : F.act (ball 0) ≤ sub (F.image (Bop.toMap a).ker) ⊔ ball (t + 1) := by
    conv_lhs => rw [show F = F.comp (1 - Bop.toMap a) + F.comp (Bop.toMap a) by ext; simp]
    refine (act_add_le ..).trans (sup_le_sup ?_ small)
    rw [← span_le_iff, span_act, Lin.Map.image_comp]
    refine Lin.Map.image_mono _ fun _ k => ?_
    obtain ⟨x, -, rfl⟩ := Lin.Map.mem_image.1 k
    simp [i _ (m x)]
  rw [dim_map_free, colSpan_top, N.ker_mkQ] at d
  grw [lead_le_of_le_sup_ball le (lt_add_one t), rk_lead_le, span_sub, ← d]
  refine ENNReal.ofReal_le_ofReal ((Lin.Map.rk_image_le ..).trans ?_)
  have : (Bop.toMap a).ker ⊓ colSpan N = ⊥ := le_bot_iff.1 fun x k => by simp at k ⊢; rw [← i x k.2, k.1]
  grw [← le_top (a := (Bop.toMap a).ker)]
  simp [excess_eq_rank_sub_rank_inf₂, this]

theorem dim_quot_le_of_mostly [Finite ι] (f : α → (ι → Bop K) →ₗ[(Bop K)ᵐᵒᵖ] Bop K)
    (h : ∀ F : Finset α, ∀ ε > 0, Mostly c fun v => ∀ k ∈ F, ‖f k v‖ ≤ ε) : dim (Submodule.map (⨅ k, LinearMap.ker (f k)).mkQ ⊤) ≤ .ofReal c := by
  rw [← LinearMap.ker_pi, dim_map_ker, dim_eq_iSup_map LinearMap.proj fun _ _ => funext]
  refine iSup_le fun F => ?_
  rw [← Submodule.map_comp]
  exact dim_le_of_mostly _ fun ε p => (h F ε p).mono le_rfl fun _ _ h k => h k k.2

end SteinbergRankThree.Coordinates.Theta.Upper
