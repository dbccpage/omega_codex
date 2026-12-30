import Gln.GaussianModel.Foundations.Integers.Rigidity.IsolatedEmbeddings
import Gln.GaussianModel.Foundations.Integers.Basic

noncomputable section
namespace GaussianFoundations.Integers.Rigid.Embedding
open Filter Topology GaussianFoundations.Flow
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {b : Curve L .line} {c : Curve L Z} {ι : Type} [Finite ι]

def Respects (τ : Embedding b c) (z : Z) (s : ℝ) : Prop := ∀ t, c.tr z (τ (b.A t)) = τ (b.A (t * line.real s))

namespace Respects
variable {τ : Embedding b c} {z z' : Z} {s s' : ℝ} (h : τ.Respects z s)
include h

theorem apply {X : L.Sub ι} (a : b.Alg X) : c.tr z (τ X) = τ (b.tr (line.real s) X) := eq_tr (τ' := τ.tr z) h a

theorem mul (h' : τ.Respects z' s') : τ.Respects (z * z') (s + s') := fun t => by rw [← c.tr_tr, h, h', line.real_add, mul_assoc]

theorem pow : ∀ n : ℕ, τ.Respects (z ^ n) (n * s)
  | 0 => by simp [Respects]
  | n + 1 => by simpa [pow_succ, add_mul] using (pow n).mul h

theorem unique (h' : τ.Respects z s') : s = s' := by
  simpa using congrArg line.pos (b.injective ((τ.eq_iff (b.alg_code _) (b.alg_code _)).1 ((h 1).symm.trans (h' 1))))

end Respects

variable [MovingDivisors b] [PurePlaces b] [Fibres b] (τ : Embedding b c)

theorem eventually_respects {r : ℝ} (pos : 0 < r) : ∀ᶠ z in 𝓝 1, ∃ s, |s| < r ∧ τ.Respects z s := by
  obtain ⟨U, δ, d, h⟩ := isolated b c pos
  filter_upwards [U.eventually_all.2 fun u _ => (c.continuous_tr (τ (b.A u))).tendsto 1 (Metric.closedBall_mem_nhds _ d)] with z l
  obtain ⟨s, l, e⟩ := h τ (τ.tr z) (by simpa [dist_comm] using l)
  exact ⟨line.pos s, by simpa [line.dist_eq] using l, e⟩

theorem exists_speed : (∃ a, ∀ ξ, τ.Respects (Z.real ξ) (ξ * a)) ∧ ∀ᶠ g in 𝓝 1, Z.pos g = 0 → τ.Respects g 0 := by
  have near r := τ.eventually_respects (r := r)
  constructor
  · have small r pos := (Z.continuous_real.tendsto' 0 1 Z.real_zero).eventually (near r pos)
    have ex ξ : ∃ s, τ.Respects (Z.real ξ) s := by
      obtain ⟨n, ⟨s, -, h⟩, ne⟩ := (((tendsto_const_div_atTop_nhds_zero_nat ξ).eventually (small 1 one_pos)).and (eventually_ne_atTop 0)).exists
      exact ⟨_, by simpa only [← Z.real_nat_mul, mul_div_cancel₀ ξ (Nat.cast_ne_zero.2 ne)] using h.pow n⟩
    choose f h using ex
    let F : ℝ →+ ℝ := .mk' f fun s t => (h _).unique (Z.real_add s t ▸ (h s).mul (h t))
    have k : Continuous F := continuous_of_tendsto_nhds_zero F <| Metric.tendsto_nhds.2 fun r pos =>
      (small r pos).mono fun ξ ⟨s, l, e⟩ => by simpa [F, (h ξ).unique e]
    exact ⟨f 1, fun ξ => (show f ξ = ξ * f 1 by simpa [F] using map_real_smul F k ξ 1) ▸ h ξ⟩
  · filter_upwards [near 1 one_pos] with g ⟨s, _, h⟩ p
    obtain rfl | ne := eq_or_ne s 0
    · exact h
    obtain ⟨n, ⟨_, l, e⟩, one⟩ := (((mapClusterPt_one_atTop_pow (⟨g, p⟩ : Z.ker)).frequently
      ((continuous_subtype_val.tendsto 1).eventually (near _ (abs_pos.2 ne)))).and_eventually (eventually_ge_atTop 1)).exists
    rw [← (h.pow n).unique e, abs_mul, Nat.abs_cast] at l
    exact absurd (le_mul_of_one_le_left (abs_nonneg s) (Nat.one_le_cast.2 one)) l.not_ge

end GaussianFoundations.Integers.Rigid.Embedding
