import Gln.GaussianModel.RankTwo.MainComponent.ConservationLaw.ChangeOfBasis
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Jets.Fibre

noncomputable section
namespace RankTwoForms.Congruence.Fibre.Lines.Shares
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub ValuedField Filter Finset Polynomial Component.JetRanks
open Integers.Orbits (Ordinary)
open GaussianFoundations.Motives (Qbar)
variable {τ : Scale} {Q : Width τ} {R : (τ → Qbar) → Prop} {K : Lin} [Tensor K] [ValuedField K] {B : Primes τ} {𝒜 : Ordinary Q R K} {M k : ℕ}
  {E : Plane B 𝒜 M} {κ γ : Type} [Finite κ] {ε i θ σ : ℝ} [Fintype γ] [PolyClosed R] [Q.Linear]

theorem excess_window_add_count_mem_Icc {Γ : K.Res.Sub κ} (h : 𝒜.res.IsIdeal Γ) {Y : K.Res.Sub Unit} (o : On 𝒜.sitesᶜ Y) (z : 0 ≤ i) (m : ℕ) :
    exc (Y.pow (Fin m)) (𝒜.res.window (Fin m) Γ i m) + 𝒜.res.count (Y.pow κ ⊔ Γ) m ∈ Set.Icc (𝒜.res.count Γ (i + m) - 𝒜.res.count Γ i) (𝒜.res.count Γ m) := by
  have p : IsPoly R fun j => (X : Qbar[X]) ^ Q.len 0 j := .X_pow (Q.short_len 0)
  have e : 𝒜.res.window (Fin m) (Y.pow κ ⊔ Γ) 0 m = Y.pow (Fin m) ⊔ 𝒜.res.window (Fin m) Γ 0 m := by
    refine le_antisymm (fun x k => ?_) (sup_le (fun x k => Lin.Map.mem_preimage.2 <|
      le_sup_of_le_left (α := K.Res.Sub κ) le_sup_left (𝒜.res.oper_mem (.mul p) (𝒜.stable_res o) k)) (𝒜.res.window_mono le_sup_right))
    obtain ⟨y, a, w, b, e⟩ := Lin.Sub.mem_sup.1 (sup_assoc (Y.pow κ) .. ▸ Lin.Map.mem_preimage.1 k)
    refine Lin.Sub.mem_sup.2 ⟨𝒜.res.raise κ (Fin m) 0 y, 𝒜.res.oper_mem (.mul p) (𝒜.stable_res o) a, _, Lin.Map.mem_preimage.2 ?_, add_sub_cancel ..⟩
    have d := 𝒜.res.times_times_sub' (κ' := Fin m) (κ'' := κ) p p y
    rw [show 𝒜.res.times κ κ (fun j => X ^ Q.len 0 j * X ^ Q.len 0 j) y = y by simp [Acts.times], Nat.card_fin, ← zero_add (m : ℝ)] at d
    convert sub_mem b (le_sup_right (a := Γ) d) using 1; rw [map_sub, ← e]; simp only [Acts.raise, Acts.times]; abel
  have le := h.window_le (κ' := Fin m) (m := m) le_rfl z (by simp) (by simp)
  have r (Γ : K.Res.Sub κ) {a} (z : 0 ≤ a) := 𝒜.res.rk_window (κ' := Fin m) (m := m) Γ z (by simp) (by simp)
  have a := r (Y.pow κ ⊔ Γ) le_rfl; have b := r Γ le_rfl; have c := excess_mono₃ (le_refl (Y.pow (Fin m))) le
  simp only [e, zero_add, Acts.count_zero, exc] at a b c ⊢
  constructor <;> linarith [r Γ z, rk_mono (sup_le_sup_left le (Y.pow (Fin m)))]

theorem le_count (G : Disc E γ ε) [g : G.Good] (h : ∀ c, rk (G.A c) = 1 - σ) (Y : K.Sub Unit) (le : k ≤ Fintype.card γ) (p : 0 < θ) (z : 0 ≤ i)
    (lt : θ + k * ε * E.unit ≤ i * E.unit) (fit : k * ε ≤ Nat.card κ) : k * ε * θ * σ ≤ θ * 𝒜.res.count ((red Y).pow κ ⊔ red (G.rel κ)) i +
      len ((lat Y).pow κ) (ball θ ⊔ univ.inf fun c => ball (θ + k * ε * E.unit) ⊔ sub (G.cond κ c)) := by
  obtain ⟨C, -, rfl⟩ := exists_subset_card_eq le
  have b := len_sup_twist_mono (inf_le_left (a := (ball 0).pow κ) (b := G.level κ (ball 0) univ (#C * ε * E.unit)))
    (G.level_mono (ball 0) (subset_univ C) (le_refl (θ + #C * ε * E.unit))) p.le within_of_full
  rw [sup_of_le_left (by rw [Hom.map_inf, Disc.twist_level]; exact inf_le_of_right_le (Disc.level_mono _ _ (subset_univ _) le_rfl))] at b
  refine ((G.le_len_level (ball 0) h p.le le_rfl fit).trans b).trans ?_
  have y : (lat Y).pow κ ≤ ball 0 := by rw [← ball_pow]; gcongr; exact lat_le_ball _
  rw [ball_pow, len_eq_of_le_left y _ within_of_full]; refine add_le_add ?_ (len_mono_right _ ?_ within_of_full)
  · refine (len_sup_twist_mono (Z := (lat Y).pow κ ⊔ (tail 𝒜 κ i (ball 0) ⊔ sub (G.rel κ))) le_rfl (sup_le_sup_left (sup_le ((G.tail_le_level _ z).trans
      (G.level_mono _ (subset_univ univ) lt)) (Disc.rel_le_level ..)) _) p.le within_of_full).trans (len_sup_twist_le (ball 0) _ p.le) |>.trans' (by rw [sup_assoc]) |>.trans ?_
    rw [gens_ball, lead_zero, fib_sup y, tail_ball, fib_sup (lat_le_ball _), fib_lat, fib_sub, red_deep z, Acts.count_eq, sup_comm (𝒜.res.deep ..), sup_assoc]; simp
  rw [twist_ball, add_zero, sup_comm]; refine sup_le_sup_right (Finset.le_inf fun c m => (inf_le m).trans (sup_le ?_ ?_)) _
  · exact le_trans (by simp) ((G.pow_le_level (s := univ) (Θ := θ + #C * ε * E.unit) (ball 0)).trans (inf_le m))
  rw [Disc.cond_eq]; gcongr; exact le_sup_right

end RankTwoForms.Congruence.Fibre.Lines.Shares
