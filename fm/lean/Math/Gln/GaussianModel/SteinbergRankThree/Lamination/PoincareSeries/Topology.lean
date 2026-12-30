import Gln.GaussianModel.SteinbergRankThree.Lamination.Functions.Main
import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.Operators
import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.WeightsMetrics
import Gln.GaussianModel.SteinbergRankThree.Adic.SaturatedComplete
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Topology.Algebra.Nonarchimedean.Bases

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half Filter Topology MeasureTheory
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P H : Type} [Leaf P] {α : Type*}

namespace Jets

variable (J : Jets K P)

def ball (R : ℕ) (t : ℝ) : AddSubgroup J.Fun where
  carrier := {s | J.Bdd R t s}
  zero_mem' := Bdd.zero
  add_mem' := Bdd.add
  neg_mem' := Bdd.neg

@[instance_reducible] def balls : AddGroupFilterBasis J.Fun :=
  addGroupFilterBasisOfComm (Set.range fun p : ℕ × ℝ => J.ball p.1 p.2) (Set.range_nonempty _)
    (by rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
        exact ⟨_, ⟨(p.1 ⊔ q.1, p.2 ⊓ q.2), rfl⟩, fun s h => ⟨Bdd.mono h le_sup_left inf_le_left, Bdd.mono h le_sup_right inf_le_right⟩⟩)
    (by rintro _ ⟨p, rfl⟩; exact zero_mem _)
    (by rintro _ ⟨p, rfl⟩; exact ⟨_, ⟨p, rfl⟩, by simp⟩)
    (by rintro _ ⟨p, rfl⟩; exact ⟨_, ⟨p, rfl⟩, by simp⟩)

instance : UniformSpace J.Fun := J.balls.uniformSpace

instance : IsUniformAddGroup J.Fun := J.balls.isUniformAddGroup

theorem hasBasis_ball : (𝓝 (0 : J.Fun)).HasBasis (fun _ => True) fun p : ℕ × ℝ => J.ball p.1 p.2 :=
  J.balls.nhds_zero_hasBasis.to_hasBasis (by rintro _ ⟨p, rfl⟩; exact ⟨p, trivial, subset_rfl⟩) fun p _ => ⟨_, ⟨p, rfl⟩, subset_rfl⟩

theorem ball_mem_nhds (R t) : (J.ball R t : Set J.Fun) ∈ 𝓝 0 := J.hasBasis_ball.mem_of_mem (i := (R, t)) trivial

instance : NonarchimedeanAddGroup J.Fun where
  is_nonarchimedean _ h :=
    let ⟨p, _, l⟩ := J.hasBasis_ball.mem_iff.1 h
    ⟨⟨_, AddSubgroup.isOpen_of_mem_nhds _ (J.ball_mem_nhds p.1 p.2)⟩, l⟩

variable {J}

@[simp] theorem mem_ball {R t} {s : J.Fun} : s ∈ J.ball R t ↔ J.Bdd R t s := .rfl

theorem tendsto_zero {l : Filter α} {s : α → J.Fun} : Tendsto s l (𝓝 0) ↔ ∀ R t, ∀ᶠ a in l, s a ∈ J.ball R t := by
  simp [J.hasBasis_ball.tendsto_right_iff]

@[fun_prop] theorem continuous_eval (z : P) : Continuous fun s : J.Fun => s z := by
  refine continuous_of_tendsto_nhds_zero (AddMonoidHom.mk' (fun s : J.Fun => s z) fun _ _ => rfl) (NormedAddGroup.tendsto_nhds_zero.2 fun ε p => ?_)
  obtain ⟨R, m⟩ := exists_region z
  obtain ⟨t, l⟩ := ((tendsto_rpow_atBot_of_base_gt_one (ℓ : ℝ) (mod_cast one_lt_ell)).eventually_lt_const p).exists
  filter_upwards [J.ball_mem_nhds R (t - Fintype.card (Var P) * (R + 1))] with s h
  exact (Bdd.norm_le h m).trans_lt (by rwa [sub_add_cancel])

theorem continuous_coe : Continuous ((⇑) : J.Fun → P → Bop K) := continuous_pi continuous_eval

instance : T2Space J.Fun := .of_injective_continuous DFunLike.coe_injective continuous_coe

instance : CompleteSpace J.Fun where
  complete {F} c := by
    have := c.1
    obtain ⟨s, l⟩ := CompleteSpace.complete
      (c.map (uniformContinuous_addMonoidHom_of_continuous (f := AddMonoidHom.mk' ((⇑) : J.Fun → P → Bop K) coe_add) continuous_coe))
    have k (R t) : ∀ᶠ x : J.Fun in F, J.Bdd R t (x - s) := by
      filter_upwards [(tendsto_zero.1 ((IsUniformAddGroup.cauchy_iff_tendsto F).1 c).2 R t).curry] with x h
      exact Bdd.isClosed.mem_of_tendsto (tendsto_const_nhds.sub l) h
    refine ⟨.mk s fun R => ?_, tendsto_sub_nhds_zero_iff (u := id) |>.1 (tendsto_zero.2 k)⟩
    obtain ⟨x, h⟩ := (k R 0).exists
    obtain ⟨t, b⟩ := x.exists_bdd R
    exact ⟨t ⊔ 0, by simpa using (b.mono le_rfl le_sup_left).sub (h.mono le_rfl (le_sup_right (a := t)))⟩

theorem summable_iff {s : α → J.Fun} : Summable s ↔ ∀ R t, ∀ᶠ a in cofinite, s a ∈ J.ball R t :=
  (NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero s).trans tendsto_zero

theorem continuous_of_bdd {Q F : Type} [Leaf Q] {J' : Jets K Q} [FunLike F J.Fun J'.Fun] [AddMonoidHomClass F J.Fun J'.Fun] {Φ : F}
    (h : ∀ R, ∃ R' c, ∀ (s : J.Fun) t, J.Bdd R' t s → J'.Bdd R (t + c) (Φ s)) : Continuous Φ := by
  refine continuous_of_tendsto_nhds_zero Φ (tendsto_zero.2 fun R t => ?_)
  obtain ⟨R', c, h⟩ := h R
  filter_upwards [J.ball_mem_nhds R' (t - c)] with s k
  simpa using h s _ k

instance : ContinuousConstSMul (Bop K)ᵐᵒᵖ J.Fun where
  continuous_const_smul a :=
    let ⟨u, l⟩ := ((tendsto_rpow_atTop_of_base_gt_one (ℓ : ℝ) (mod_cast one_lt_ell)).eventually_ge_atTop ‖a.unop‖).exists
    continuous_of_bdd (Φ := DistribSMul.toAddMonoidHom J.Fun a) fun R => ⟨R, u, fun _ _ h => h.mul_right l⟩

theorem continuous_app {A} (h : IsOper A) : Continuous (J.app A) := continuous_of_bdd (J.exists_bdd_app h)

theorem continuous_mul {f} (h : IsMult f) : Continuous (J.mul f) := continuous_app h.isOper

theorem Off.continuous_left {a : Bop K} (o : J.Off a) : Continuous (J.left a) :=
  let ⟨u, l⟩ := ((tendsto_rpow_atTop_of_base_gt_one (ℓ : ℝ) (mod_cast one_lt_ell)).eventually_ge_atTop ‖a‖).exists
  continuous_of_bdd fun R => ⟨R, u, fun s _ h => funext (o.left_apply s) ▸ h.mul_left o l⟩

end Jets

namespace Cuts

variable [TopologicalSpace H] [MeasureSpace H] {L : Cuts K P H} {ρ : σ → H → P → ℝ≥0} {𝕜 : Coef}

@[fun_prop] theorem continuous_only (Z) : Continuous (L.only Z) := (L.off_cut Z).continuous_left

variable [OpensMeasurableSpace H]

theorem isClosed_leOver : IsClosed {s : L.Fun | L.LeOver 𝕜 s ρ} := LeOver.isClosed.preimage Jets.continuous_coe

theorem leOver_tsum {s : α → L.Fun} (h : ∀ a, L.LeOver 𝕜 (s a) ρ) : L.LeOver 𝕜 ⇑(∑' a, s a) ρ := by
  by_cases k : Summable s
  · exact isClosed_leOver.mem_of_tendsto k.hasSum (.of_forall fun _ => LeOver.sum fun a _ => h a)
  · rw [tsum_eq_zero_of_not_summable k]; exact .zero

theorem le_tsum {s : α → L.Fun} (e : ∀ a, L.only .univ (s a) = s a) (h : ∀ a, L.LeOver 𝕜 (s a) ρ) : L.Le (∑' a, s a) ρ := by
  refine ⟨?_, 𝕜, leOver_tsum h⟩
  by_cases k : Summable s
  · simp [k.map_tsum _ (continuous_only _), e]
  · simp [tsum_eq_zero_of_not_summable k]

theorem tendsto_zero_of_le {l : Filter α} {s : α → L.Fun} {t : α → ℝ} (w : IsWeight ρ) (h : ∀ a, L.Le (s a) fun i g z => size (t a) i * ρ i g z)
    (k : Tendsto t l atBot) : Tendsto s l (𝓝 0) := by
  refine Jets.tendsto_zero.2 fun R u => ?_
  obtain ⟨c, b⟩ := (w.eventually_le R L.bounded).exists
  filter_upwards [k.eventually_le_atBot (u - c)] with a l
  refine (h a).bdd (b.mono fun i b g m z n => ?_)
  grw [b g (subset_closure m) z n, l, ← size_add, sub_add_cancel]

end Cuts

end SteinbergRankThree.Lam
