import Gln.GaussianModel.SteinbergForms.Deformation.Generic.TensorProduct
import Gln.GaussianModel.SteinbergForms.FactorTheorem.Length.Main

noncomputable section
namespace SteinbergForms.Deform
open Filter Topology GaussianFoundations Maass RankTwoForms ValuedField SteinbergRankThree.Half Length
open SteinbergRankThree (AdicField generic)
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {α : Type} [Fintype α] {B : Bounds} {r : Width} {θ ε : ℝ} {z : Hs₂}

theorem Fibre.Near.abs_le {p q : Fibre σ α} (h : p.Near K q θ ε) (t : 0 ≤ θ) (e : 0 ≤ ε) (Z : α → K.Sub Unit) :
    |(p.cost (ball θ) fun a => lat (Z a)) - q.cost (ball θ) fun a => lat (Z a)| ≤ ε := by
  have k {p q : Fibre σ α} (h : p.ThetaConfigurationLe K q θ ε) := h (Y := fun a => lat (Z a)) le_rfl (by gcongr) fun _ => inf_le_right
  have := mul_le_of_le_one_right e ((gens_le_rk (ball 0 : K.Mod Unit) (ball θ)).trans (rk_le_one _))
  rw [abs_sub_le_iff]; constructor <;> linarith [k h.1, k h.2]

namespace Deformation
variable (X : Deformation α K 6 B r) (Z : α → K.Sub Unit)

instance (g h z) : IsEmpty (X.fibre g h z).Rel := X.free ..

def cost (g : G) (h : LocalGL₂) (θ : ℝ) (z : Hs₂) : ℝ := (X.fibre g h z).cost (ball θ) fun a => lat (Z a)

def least : ℝ := leastRate (X.cost Z)

theorem cost_rate_colength_eq_corank (g h z) : rate (X.cost Z g h · z) = (X.fibre g h z).corank Z := by
  have l (θ : Set.Ioi (0 : ℝ)) : (X.fibre g h z).corank Z ≤ X.cost Z g h θ z / θ := (le_div_iff₀' θ.2).2 <| by
    simpa [cost] using (X.fibre g h z).mul_corank_le (Y := fun a => lat (Z a)) (fun _ => inf_le_right) θ.2.le
  have := (X.fibre g h z).cost_tendsto_colength_div (Y := fun a => lat (Z a)) fun _ => inf_le_right
  simp only [span_lat] at this
  exact (ge_of_tendsto this ((eventually_gt_atTop 0).mono fun θ p => ciInf_le ⟨_, Set.forall_mem_range.2 l⟩ ⟨θ, p⟩)).antisymm (le_ciInf l)

variable (p : r.Pos)
include p

theorem isLaminationLengthCost_generic : IsLaminationLengthCost 4 B.C B.near r (X.cost Z) := by
  have m := @region_mono _ Hs₂ _ 4 6 (by simp)
  have eq {p q : Fibre σ α} {θ} (h : p.Near K q θ 0) (t) := sub_eq_zero.1 (abs_nonpos_iff.1 (h.abs_le t le_rfl Z))
  refine ⟨mod_cast B.one_le, p, fun _ => B.near_mem, fun g h => isSuper_of_presents B.δ_pos (fun _ => inf_le_right) (X.analytic g h),
    fun c g h => by unfold cost; rw [X.scalar], fun γ g h z a θ t => eq (X.invariant γ g h z (m a) θ t) t,
    fun j _ g h b z a c θ t => (X.frame j g h (fun j k => ?_) z (m a) (m c) θ t).abs_le t (by have := p j; positivity) Z,
    fun j _ g h b z a θ t => eq (X.vertex j g h b z (region_mono (by simp) a) (mem_region_pi.1 a j) θ t) t,
    fun g h z a y b θ t η e l => (X.slow g h z (m a) y (m b) θ t η e l).abs_le t (by positivity) Z,
    fun g h ε e v k z a θ t => (X.continuous g h ε e k z (m a) θ t).abs_le t (by positivity) Z⟩
  grw [(b j k).1, (b j k).2, and_self]; exact pow_le_pow_right₀ SteinbergRankThree.Bop.one_lt.le (by simp)

theorem least_le (g h) (m : z ∈ region Hs₂ 3) : X.least Z ≤ (X.fibre g h z).corank Z :=
  X.cost_rate_colength_eq_corank Z g h z ▸ le_ciInf fun θ => (le_div_iff₀ θ.2).2 ((X.isLaminationLengthCost_generic Z p).mul_le g h m θ.2.le)

theorem eventually_le (g h) (e : 0 < ε) : ∀ᶠ z in generic Hs₂, z ∈ region Hs₂ 3 → (X.fibre g h z).corank Z ≤ X.least Z + ε := by
  simpa only [cost_rate_colength_eq_corank, least] using (X.isLaminationLengthCost_generic Z p).eventually_le g h e

theorem size_eq (g h) (m : z ∈ region Hs₂ 3) : (X.fibre g h z).size = X.least ⊥ := by
  have e (z) : (X.fibre g h z).corank (⊥ : α → K.Sub Unit) = (X.fibre g h z).size := by
    obtain ⟨R, e, o⟩ := (X.fibre g h z).exists_chart (⊥ : α → K.Sub Unit)
    simp [Fibre.corank_eq _ e o, Fibre.spanned]
  refine le_antisymm (le_of_forall_pos_le_add fun ε q => ?_) (e z ▸ X.least_le ⊥ p g h m)
  have := B.one_le
  have L := SteinbergRankThree.Bop.one_lt
  obtain ⟨ρ, o, a, b⟩ := Eventually.exists_gt <| ((continuous_mul_const (height z)).tendsto' 0 0 (zero_mul _) |>.eventually_lt_const one_pos).and <|
    eventually_all.2 fun j => (NNReal.continuous_coe.tendsto 0).eventually_le_const (Real.rpow_pos_of_pos (one_pos.trans L) (-B.C - 1 / (ε / 2 / B.C * r j)))
  obtain ⟨y, d, l⟩ := ((SteinbergRankThree.frequently_mem_disc z o).and_eventually (X.eventually_le ⊥ p g h (half_pos q))).exists
  have v := disc_subset_region m a d
  have k := (X.slow g h z (region_mono (by simp) m) y (region_mono (by simp) v) 1 zero_le_one (ε / 2 / B.C) (by positivity) fun j => Fin.lastCases (by simp; positivity) fun k =>
    le_trans (by simpa using d ⟨j, k⟩ : ‖_‖₊ ≤ ρ) (b j)).abs_le zero_le_one (by positivity) ⊥
  simp only [Pi.bot_apply, lat_bot, Fibre.cost_colength_bot_of_isEmpty _ zero_le_one, mul_one] at k
  rw [mul_div_cancel₀ _ (by positivity), abs_le] at k
  linarith [l v, e y]

def share [DecidableEq α] (a : α) : ℝ := X.least ⊥ - X.least fun b => if b = a then ⊤ else ⊥

theorem share_le [DecidableEq α] (a g h) (m : z ∈ region Hs₂ 3) : (X.fibre g h z).share K a ≤ X.share a :=
  sub_le_sub (X.size_eq p g h m).le (X.least_le _ p g h m)

end Deformation
end SteinbergForms.Deform
