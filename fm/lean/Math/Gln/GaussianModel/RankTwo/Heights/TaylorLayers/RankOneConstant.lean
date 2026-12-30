import Gln.GaussianModel.RankTwo.Heights.TaylorLayers.ReducedTests
import Gln.GaussianModel.RankTwo.Heights.TaylorLayers.Defs
import Gln.GaussianModel.MaassForms.RichFields.AmbientField

noncomputable section
namespace RankTwoForms.Heights.Thick
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Lin.Sub Filter Topology Square Maass
variable {L : Lin} [World L] {ι κ α β : Type} [Finite ι] [Finite κ] [Finite α] {S : Set Site} {X Z : L.Sub ι} {Y Y' N : L.Sub Unit} {θ v ε : ℝ}

theorem pow_eq_pi (Y : L.Sub Unit) : Y.pow (α × ι) = pi fun _ => Y.pow ι := by ext; simp

theorem ht_pow_le (b : Bdl Y) (h : SlopesGe 0 ⊥ Y (-v)) (x : Bdl X) (l : X ≤ Y.pow ι) : ht (Y.pow ι) ≤ ht X + v * (rk (Y.pow ι) - rk X) := by
  have := Fintype.ofFinite ι
  have s : IsSubbundlePair ⊥ Y := ⟨Bdl.bot, b, bot_le⟩
  have e (Y : L.Sub Unit) : (pi fun _ : ι => Y).reindex (.prodPUnit ι) = Y.pow ι := by ext; simp
  have : SlopesGe 0 ((⊥ : L.Sub Unit).pow ι) (Y.pow ι) (-v) := by
    rw [← step_eq_right ⟨Bdl.pow s.1, Bdl.pow b, pow_mono bot_le⟩, ← e, ← e, step_reindex ⟨Bdl.pi fun _ => s.1, Bdl.pi fun _ => b, by simp⟩,
      step_pi fun _ => s, (step_eq_right s).2 h]
  linarith [slopesGe_zero.1 this X x (by simp) l]

structure Spectator (P : SubField L) (S : Set Site) (Y' Y : L.Sub Unit) (ε v : ℝ) where
  T : Set Site
  (K N : L.Sub Unit)
  disjoint : Disjoint S T
  lt : Y' < Y
  on : On S Y' ∧ On S Y ∧ On T K
  bdl : Bdl Y' ∧ Bdl Y ∧ Bdl K
  mem : P (Y' ⊔ K)
  constants_le : constants L ≤ P
  ht_le : ht K ≤ 2 * v * (1 - rk K)
  neutral : Neutral N
  c : Cancel (S ∪ T) ⊥ N
  c_in : c.In Neutral
  le : N ≤ Y ⊔ K
  inf_eq : N ⊓ (Y' ⊔ K) = ⊥
  rank : (1 - ε) * (exc Y Y' * (1 - rk K)) ≤ rk N

namespace Spectator
variable {P : SubField L} (s : Spectator P S Y' Y ε v)

def part (X : L.Sub ι) : L.Sub ι := (X ⊔ (Y' ⊔ s.K).pow ι) ⊓ s.N.pow ι
def down (X : L.Sub ι) : L.Sub ι := s.c.down (s.part X)

theorem down_mem (x : P X) : P (s.down X) :=
  (s.c_in.mono (P' := P.toClass) s.constants_le).down P.bot (P.inf (P.sup x (P.pow s.mem)) (P.pow (s.constants_le s.neutral)))

theorem bdl_part_of_bdl (x : Bdl X) : Bdl (s.part X) := Bdl.inf (Bdl.sup x (Bdl.pow (Bdl.sup s.bdl.1 s.bdl.2.2))) (Bdl.pow (Neutral.bdl s.neutral))
theorem down_mem_class₂ (x : Bdl X) : Bdl (s.down X) := s.c.down_mem_class s.c_in Bdl.bot (s.bdl_part_of_bdl x)

theorem down_pi (X : α → L.Sub ι) : s.down (pi X) = pi fun a => s.down (X a) := by
  rw [down, part, pow_eq_pi, pow_eq_pi, ← pi_sup, ← pi_inf]
  ext; simpa only [down, part, Cancel.mem_down, Lin.Sub.pow_bot, sup_bot_eq, Lin.Sub.mem_pi] using forall_comm

theorem perm_down {g : Equiv.Perm Site} (f : ∀ a ∈ S ∪ s.T ∪ s.c.new, g a = a) (X : L.Sub ι) : perm g (s.down X) = s.down (perm g X) := by
  simp only [down, part, s.c.perm_down f, Hom.map_inf, Hom.map_sup, Lax.map_pow, On.fixed (On.inl s.c.on_top) f, On.fixed (On.inl (On.inl s.on.1)) f,
    On.fixed (On.inl (On.inr s.on.2.2)) f]

theorem on_part (x : On s.c.newᶜ X) : On s.c.newᶜ (s.part X) := by
  obtain ⟨_, _, _⟩ := s.on; have := s.c.on_top; have := s.c.disjoint
  unfold part; sites

theorem rk_layer : rk (Y ⊔ s.K) - rk (Y' ⊔ s.K) = exc Y Y' * (1 - rk s.K) := by
  rw [(On.indep s.on.1 s.on.2.2 s.disjoint).rk_sup, (On.indep s.on.2.1 s.on.2.2 s.disjoint).rk_sup, excess_of_ge₂ s.lt.le]; ring

theorem rk_sup : rk (s.N ⊔ (Y' ⊔ s.K)) = rk s.N + rk (Y' ⊔ s.K) := by rw [← rk_sup_add_inf, s.inf_eq, rk_bot, add_zero]

theorem sup_le : s.N ⊔ (Y' ⊔ s.K) ≤ Y ⊔ s.K := _root_.sup_le s.le (sup_le_sup_right s.lt.le _)

theorem rk_le : rk s.N ≤ exc Y Y' * (1 - rk s.K) := by linarith [s.rk_layer, s.rk_sup, rk_mono s.sup_le]

theorem pos : 0 < rk s.N := by simpa [rk_bot] using s.c.pos
theorem corank_pos₂ : 0 < 1 - rk s.K := pos_of_mul_pos_right (s.pos.trans_le s.rk_le) (by simp)

variable (o : On s.Tᶜ X) (o' : On s.c.newᶜ X)
include o o'

theorem ht_down (x : Bdl X) (l : X ≤ Y.pow ι) (h : SlopesGe 0 ⊥ Y (-v)) (n : 0 ≤ v) (e : ε ≤ 1 / 2) :
    exc Y Y' * ht (s.down X) ≤ 2 * (ht (X ⊔ Y'.pow ι) - ht (Y.pow ι)) + 6 * Nat.card ι * v * exc Y Y' := by
  obtain ⟨y', y, k⟩ := s.bdl; obtain ⟨_, _, _⟩ := s.on; have := s.disjoint; have bn := Neutral.bdl s.neutral; have pos := s.corank_pos₂
  have h₁ := s.c.ht_down_le s.c_in Neutral.bot (s.bdl_part_of_bdl x) (s.on_part o')
  rw [rk_bot, sub_zero, le_div_iff₀ s.pos, ← down] at h₁
  have h₂ := ht_sup_add_inf (X := X ⊔ (Y' ⊔ s.K).pow ι) (Y := s.N.pow ι) (by in_class) (by in_class)
  rw [← part, ht_pow bn, Neutral.ht_eq s.neutral] at h₂
  set W := X ⊔ (Y' ⊔ s.K).pow ι ⊔ s.N.pow ι with eq
  have w : Bdl W := by rw [eq]; in_class
  have le := pow_mono (κ := ι) s.le; have lt := pow_mono (κ := ι) s.lt.le
  rw [Lin.Sub.pow_sup] at eq le h₂
  have h₃ := ht_sup_add_inf w (Bdl.pow y)
  have h₄ := ht_pow_le y h (Bdl.inf w (Bdl.pow y)) inf_le_right
  have h₅ : rk (Y.pow ι) - rk (W ⊓ Y.pow ι) ≤ Nat.card ι * (exc Y Y' * (1 - rk s.K)) := by
    rw [inf_comm, ← excess_eq_rank_sub_rank_inf₂, ← s.rk_layer, ← excess_of_ge₂ (sup_le_sup_right s.lt.le _), ← excess_pow, Lin.Sub.pow_sup, Lin.Sub.pow_sup, eq]
    exact excess_mono₃ le_sup_left (le_sup_of_le_left le_sup_right)
  have h₆ : rk (Y'.pow ι) ≤ rk (X ⊔ Y'.pow ι) := rk_mono le_sup_right
  rw [show W ⊔ Y.pow ι = Y.pow ι ⊔ s.K.pow ι by rw [eq]; clear * - l le lt; order, ht_sup_pow (Bdl.pow y) k (by sites)] at h₃
  rw [← sup_assoc, ht_sup_pow (by in_class) k (by sites)] at h₂
  have := ht_nonneg (s.down_mem_class₂ x); have := ht_nonneg k; have m := exc_nonneg Y Y'
  have r : exc Y Y' * (1 - rk s.K) ≤ 2 * rk s.N := by linear_combination 2 * s.rank + 2 * exc Y Y' * (1 - rk s.K) * e
  refine le_of_mul_le_mul_left ?_ pos
  simp only [rk_pow] at h₃ h₄ h₅ h₆
  linear_combination ht (s.down X) * r + 2 * (h₁ + h₂ + h₃ + h₄ + v * h₅ + ht s.K * h₆ + (Nat.card ι : ℝ) * (exc Y Y' * s.ht_le - ht s.K * excess_of_ge₂ s.lt.le))

end Spectator
end RankTwoForms.Heights.Thick
