import Gln.GaussianModel.Foundations.SlidingFunctions.Defs
import Gln.GaussianModel.Foundations.Motives.Ramps.Main

noncomputable section
namespace GaussianFoundations.SlidingFunctions.BlindLevelPairingComparison
open GaussianFoundations.Flag GaussianFoundations.Motives Set
variable {L : Lin} [World L] {S : Set Site} {y y' w w' z z' : L.SubspaceFlag} {d : L.SubspaceFlag → L.SubspaceFlag → ℝ} {Φ : L.SubspaceFlag → L.SubspaceFlag → L.SubspaceFlag → ℝ} {ε : ℝ}

structure Centred (S : Set Site) (y : L.SubspaceFlag) : Prop where
  on : y.In (On S ·)
  mean : y.mean = 0

theorem Centred.zero : Centred S (0 : L.SubspaceFlag) := ⟨(isLat_class _).zero, by simp⟩

theorem Centred.mono {S'} (h : Centred S y) (l : S ⊆ S') : Centred S' y := ⟨fun t => On.mono (h.on t) l, h.mean⟩

structure Pairs (d : L.SubspaceFlag → L.SubspaceFlag → ℝ) (Φ : L.SubspaceFlag → L.SubspaceFlag → L.SubspaceFlag → ℝ) : Prop where
  le_d2 (y y' : L.SubspaceFlag) : d y y' ≤ d2 y y'
  zero (z : L.SubspaceFlag) : Φ 0 0 z = 0
  smul (y y' z : L.SubspaceFlag) {c : ℝ} : 0 ≤ c → Φ y y' (c • z) = c * Φ y y' z
  aut (τ : Aut L) (y y' z : L.SubspaceFlag) : Φ (τ • y) (τ • y') (τ • z) = Φ y y' z
  le_add (y y' : L.SubspaceFlag) {z z' : L.SubspaceFlag} : z.In (Neutral ·) → z'.In (Neutral ·) → Φ y y' z + Φ y y' z' ≤ Φ y y' (z + z')
  four (y y' w w' z z' : L.SubspaceFlag) : Φ y y' z - Φ w w' z - Φ y y' z' + Φ w w' z' ≤ (d y w + d y' w') / 2 * d2 z z'
  apart {S : Set Site} {y y' z w w' z' : L.SubspaceFlag} : Centred S y → Centred S y' → Centred S z → Centred Sᶜ w → Centred Sᶜ w' → Centred Sᶜ z' →
    z.In (Neutral ·) → z'.In (Neutral ·) → Φ (y + w) (y' + w') (z + z') = Φ y y' z + Φ w w' z'

theorem pairs_pair : Pairs (L := L) d2 fun y y' z => (pair y z + pair y' z) / 2 where
  le_d2 _ _ := le_rfl
  zero := by simp
  smul y y' z c p := by simp only [pair_smul_right _ _ p]; ring
  aut := by simp
  le_add y y' z z' _ _ := by linarith [le_pair_add_right y z z', le_pair_add_right y' z z']
  four y y' w w' z z' := by linarith [le_of_abs_le (abs_pair_cross_le y w z z'), le_of_abs_le (abs_pair_cross_le y' w' z z')]
  apart {S y y' z w w' z'} a a' b e e' f _ _ := by
    have h := factors_on (L := L) (disjoint_compl_right (a := S))
    rw [h.pair_add a.on e.on b.on f.on, h.pair_add a'.on e'.on b.on f.on, b.mean, f.mean]; ring

namespace Pairs
variable (h : Pairs d Φ)
include h

theorem zero_right (y y') : Φ y y' 0 = 0 := by simpa using h.smul y y' 0 le_rfl

theorem sub_le {ϱ ϱ' u u' : L.SubspaceFlag} {γ δ : Aut L} (a : Centred S y) (a' : Centred S y')
    (b : ∀ z ∈ [ϱ, ϱ'], Centred S z ∧ z.In (Neutral ·)) (c : ∀ z ∈ [u, u'], Centred Sᶜ z ∧ z.In (Neutral ·))
    (fix : γ • (ϱ + u') = ϱ + u') (move : δ • γ • (ϱ + u) = ϱ' + u') (e : δ • y = y) (e' : δ • y' = y') :
    Φ y y' ϱ - Φ y y' ϱ' ≤ (d (γ • y) y + d (γ • y') y') / 2 * d2 (ϱ + u) (ϱ + u') := by
  have k (z) (m : z ∈ [ϱ, ϱ']) (z') (m' : z' ∈ [u, u']) : Φ y y' (z + z') = Φ y y' z := by
    simpa [h.zero] using h.apart a a' (b z m).1 .zero .zero (c z' m').1 (b z m).2 (c z' m').2
  have := h.four (γ • y) (γ • y') y y' (γ • (ϱ + u)) (γ • (ϱ + u'))
  rw [d2_aut, h.aut, h.aut, fix, ← h.aut δ y y' (γ • _), move, e, e'] at this
  simpa (disch := simp) only [k, sub_add_cancel] using this

theorem le_wide {r r' : L.SubspaceFlag} {γ : Aut L} (a : Centred S y) (a' : Centred S y') (b : Centred Sᶜ w) (b' : Centred Sᶜ w')
    (c : Centred S z ∧ z.In (Neutral ·)) (e : Centred S r ∧ r.In (Neutral ·)) (e' : Centred Sᶜ r' ∧ r'.In (Neutral ·))
    (swap : r + γ • z = γ • (z + r')) (f : d2 (γ • (y + w)) (y + w) ≤ ε) (f' : d2 (γ • (y' + w')) (y' + w') ≤ ε) :
    Φ y y' r ≤ Φ w w' r' + ε * ‖r'‖ := by
  have k {z} (c : Centred S z ∧ z.In (Neutral ·)) : Φ (y + w) (y' + w') z = Φ y y' z := by
    simpa [h.zero_right] using h.apart a a' c.1 b b' .zero c.2 (isLat_class _).zero
  have add := h.le_add (y + w) (y' + w') e.2 ((in_neutral_aut γ).2 c.2)
  have p := (d2_nonneg ..).trans f
  have := h.four (γ • (y + w)) (γ • (y' + w')) (y + w) (y' + w') (γ • z) (γ • (z + r'))
  have n : d2 z (z + r') ≤ ‖r'‖ := by simpa [d2_comm 0] using d2_add_add_le z z 0 r'
  replace := this.trans (mul_le_mul (b := ε) (by linarith [(h.le_d2 _ _).trans f, (h.le_d2 _ _).trans f']) ((d2_aut ..).trans_le n) (by simp) p)
  rw [h.aut, h.aut, k c, h.apart a a' c.1 b b' e'.1 c.2 e'.2] at this
  rw [swap, k e] at add
  linarith

end Pairs
end GaussianFoundations.SlidingFunctions.BlindLevelPairingComparison
