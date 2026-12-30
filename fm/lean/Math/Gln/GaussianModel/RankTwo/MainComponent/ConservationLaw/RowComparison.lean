import Gln.GaussianModel.RankTwo.MainComponent.ConservationLaw.Cokernel

noncomputable section
namespace RankTwoForms.Component.JetRanks
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub ValuedField Filter Topology Finset Polynomial Points.Grid
open Integers.Orbits (Ordinary)
open GaussianFoundations.Motives (Qbar)
open Module (End)

variable {τ : Scale} {Q : Width τ} {R : (τ → Qbar) → Prop} {K : Lin} [Tensor K] [ValuedField K] {B : Primes τ} {𝒜 : Ordinary Q R K} {M n : ℕ}
  {E : Plane B 𝒜 M} {ι κ μ ρ γ : Type} [Finite ι] [Finite κ] [Finite μ] {ε : ℝ} {ε' i k w v θ Θ e : ℝ}

theorem gens_finsetInf_le (s : Finset γ) (X : K.Mod κ) (Z : γ → K.Mod κ) [Bounded X] [∀ c, Full (Z c)] : gens X (s.inf Z) ≤ ∑ c ∈ s, gens X (Z c) :=
  le_of_tendsto_of_tendsto (tendsto_gens ..) (tendsto_finsetSum _ fun _ _ => tendsto_gens ..) <| eventually_mem_nhdsWithin.mono fun t (p : 0 < t) => by
    have (Z : K.Mod κ) [Full Z] := len_sup_twist_eq_ker X Z p.le
    simp only [← sum_div, this]; gcongr
    exact (len_finsetInf_le _ _ _ fun _ _ => within_of_full).trans (sum_le_sum fun c m => len_mono_left (inf_le_inf_left _ (twist_le_twist le_rfl (inf_le m))) _ within_of_full)

namespace Mesh
variable [Fintype γ] (G : Mesh E ρ γ n ε) (N : K.Mod Unit) {s s₁ s₂ : Finset ρ}

variable (κ w Θ s s₂ e) in
def Exceeds : Prop := s₂ ⊆ s ∧ #s₂ * (n : ℝ)⁻¹ ≤ w ∧ w ≤ 1 ∧
  gens (E.mod (E.box κ 0 w) N) (G.van s (G.level κ N univ Θ)) ≤ (n : ℝ)⁻¹ * ∑ r ∈ s₂, exc ⊤ ((G.disc r).rel κ) + e

variable [g : G.Good] [PolyClosed R] [Q.Linear] [Avoids E.all N] [Bounded N] [Full N]

theorem exceeds [Finite ρ] (sub : s₂ ⊆ s) (mass : #s₂ * (n : ℝ)⁻¹ ≤ w) (wide : M / n + ε * E.unit < ε' * E.unit) (fit : ε' ≤ Nat.card κ) (p : 0 ≤ Θ)
    (l : w * M + Nat.card κ * E.unit < v * M) (l' : v ≤ 1)
    (h : ε' * ∑ c, gens (lat (E.fst.polys v) * N) (G.column N Θ G.y s c) ≤ (n : ℝ)⁻¹ * ∑ r ∈ s₂, exc ⊤ ((G.disc r).rel κ) + e) : G.Exceeds κ w Θ e N s s₂ := by
  have := E.unit_pos
  refine ⟨sub, mass, (le_of_mul_le_mul_right (le_of_add_le_of_nonneg_left l.le (by positivity)) (mod_cast E.var.pos)).trans l', le_trans ?_ h⟩
  rw [van_level, mul_sum]; refine (gens_finsetInf_le ..).trans (sum_le_sum fun c _ => ?_)
  exact (gens_mono (E.mod_mono N (.of_forall fun _ => inf_le_right)) le_rfl within_of_full).trans (G.gens_column_le N s c wide fit p (le_trans (by positivity) mass) l l')

variable {G N} (h : G.Exceeds κ w Θ e N s s₂)
include h

theorem Exceeds.len_le {Y Y' : K.Mod Unit} [Avoids E.all Y] [Bounded Y] [Full Y] [Avoids E.all Y'] [Bounded Y'] [Full Y'] (up : Y ≤ N) (down : twist k N ≤ Y) (l : Y' ≤ Y) (p : 0 ≤ θ) (z : 0 ≤ i)
    (fit : Fintype.card γ * ε ≤ Nat.card κ) (deep : θ + k + Fintype.card γ * ε * E.unit ≤ Θ) :
    len (E.mod (E.box κ 0 w) Y) (G.van s fun r => tail 𝒜 κ i Y' ⊔ ((twist θ Y).pow κ ⊔ sub ((G.disc r).rel κ))) ≤
      (n : ℝ)⁻¹ * ∑ r ∈ s₂, len (Y.pow κ) (tail 𝒜 κ i Y' ⊔ ((twist θ Y).pow κ ⊔ sub ((G.disc r).rel κ))) + θ * e := by
  obtain ⟨sub, mass, one, h⟩ := h
  let Z (r) := (twist θ Y).pow κ ⊔ ValuedField.sub ((G.disc r).rel κ)
  have a := len_add_le (Y := E.mod (E.box κ 0 w) Y) ((E.box_mono Y' z le_rfl).trans (act_mono _ (Lin.Sub.pow_mono l)))
    ((E.box_le Y').trans (G.tail_le_van Y' fun r => le_sup_left (b := Z r))) (G.van_mono (subset_refl s) fun _ => le_sup_right)
  have b := (G.sum_le_len Y' Z (i := i) mass one).trans (len_mono_right _ (G.van_mono sub fun _ => le_rfl))
  have c := len_le_mul_gens (Y := E.mod (E.box κ 0 w) Y) (Z := G.van s Z) p <|
    (twist_le_twist le_rfl (E.mod_le Y)).trans ((Lax.map_pow ..).trans_le (G.pow_le_van _ fun _ => le_sup_left))
  have d := (gens_mono (X := E.mod (E.box κ 0 w) Y) (act_mono _ (Lin.Sub.pow_mono up)) (G.van_mono (Z' := Z) (subset_refl s) fun r =>
    (Disc.level_mono _ _ subset_rfl deep).trans (((G.disc r).level_le N le_rfl fit).trans (by rw [← twist_twist]; unfold Z; gcongr))) within_of_full).trans h
  have f (r) : θ * exc ⊤ ((G.disc r).rel κ) = len (Y.pow κ) (tail 𝒜 κ i Y' ⊔ Z r) + len (tail 𝒜 κ i Y') (Z r) := by
    have k := len_twist_eq_fibreRank (Y.pow κ ⊔ ValuedField.sub ((G.disc r).rel κ)) p
    rw [Hom.map_sup, twist_sub, len_sup_of_le le_sup_right, fibreRank_sup_sub _ _, show span (Y.pow κ) = ⊤ by simpa [-Lax.map_pow] using (Full.out (Y := Y.pow κ)).span_le] at k
    rw [← k, Lax.map_pow]; exact len_eq_of_le_left (inf_le_of_left_le (Lin.Sub.pow_mono l)) _
  have := sum_congr (Eq.refl s₂) fun r _ => f r; rw [← mul_sum, sum_add_distrib] at this
  linear_combination a + b + c + θ * d + (n : ℝ)⁻¹ * this

theorem Exceeds.sum_len_le {Y Y' : K.Mod Unit} [Avoids E.all Y] [Bounded Y] [Full Y] [Avoids E.all Y'] [Bounded Y'] [Full Y'] (up : Y ≤ N) (down : twist k N ≤ Y) (l : Y' ≤ Y) (l' : twist θ Y ≤ Y') (p : 0 ≤ θ)
    (fit : Fintype.card γ * ε ≤ Nat.card κ) (deep : θ + k + Fintype.card γ * ε * E.unit ≤ Θ) (le : s₁ ⊆ s) (mass : #s₁ * (n : ℝ)⁻¹ ≤ w) :
    (n : ℝ)⁻¹ * ∑ r ∈ s₁, len (Y.pow κ) (Y'.pow κ ⊔ sub ((G.disc r).rel κ)) ≤ (n : ℝ)⁻¹ * ∑ r ∈ s₂, len (Y.pow κ) (Y'.pow κ ⊔ sub ((G.disc r).rel κ)) + θ * e := by
  simpa [tail, ← sup_assoc, sup_of_le_left (Lin.Sub.pow_mono (κ := κ) l')] using (G.sum_le_len Y _ mass h.2.2.1).trans
    ((len_mono_right _ (G.van_mono le fun _ => le_rfl) within_of_full).trans (h.len_le up down l p le_rfl fit deep))

theorem Exceeds.rank_le (up : ball 0 ≤ N) (down : twist k N ≤ ball 0) (fit : Fintype.card γ * ε < Nat.card κ) (deep : k + Fintype.card γ * ε * E.unit < Θ) (z : 0 ≤ i)
    (l : i + Nat.card μ ≤ Nat.card κ) : G.rank μ (G.window κ μ i) w s ≤ G.rank μ (G.window κ μ i) w s₂ + e := by
  refine le_of_tendsto_of_tendsto (G.tendsto_rank s fit z l) ((G.tendsto_rank s₂ fit z l).add_const e) ?_
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 deep)] with θ ⟨p, q⟩
  let Z (i r) := tail 𝒜 κ i (ball 0) ⊔ (ball θ ⊔ sub ((G.disc r).rel κ))
  have le : tail 𝒜 κ (i + Nat.card μ) (ball 0) ≤ tail 𝒜 κ i (ball 0) := by unfold tail; gcongr; simp
  have a := h.len_le (i := i + Nat.card μ) up down le_rfl p.le (by positivity) fit.le (by linarith)
  have b := len_add_le (E.box_mono (κ := κ) (ball 0) z (le_refl w)) ((E.box_le _).trans (G.tail_le_van (Z := Z i) _ fun r => le_sup_left))
    (G.van_mono (subset_refl s) fun _ => sup_le_sup_right le _)
  have c := (G.sum_le_len (ball 0) (Z i) (i := 0) h.2.1 h.2.2.1).trans (len_mono_right _ (G.van_mono h.1 fun _ => le_rfl))
  have d := G.sum_le_len (ball 0) (Z (i + Nat.card μ)) (i := i) h.2.1 h.2.2.1
  rw [sum_congr rfl fun r _ => len_eq_of_le_left (X := (ball 0).pow κ) (Y := tail 𝒜 κ i (ball 0)) inf_le_left _ within_of_full, sum_add_distrib] at a
  simp only [twist_ball, add_zero, ball_pow, ← sup_assoc (tail 𝒜 κ i _) (tail ..), sup_of_le_left le] at a
  rw [show tail 𝒜 κ 0 (ball 0) = ball 0 by simp [tail]] at c
  rw [div_add' _ _ _ p.ne']; gcongr ?_ / _; linarith

end Mesh
end RankTwoForms.Component.JetRanks
