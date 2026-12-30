import Gln.GaussianModel.RankTwo.MainComponent.ConservationLaw.RowComparison
import Gln.GaussianModel.RankTwo.MainComponent.ConservationLaw.HilbertFunction
import Gln.GaussianModel.RankTwo.Foundations.Weights.Basic

noncomputable section
namespace RankTwoForms.Component.JetRanks
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub ValuedField Filter Topology Finset Polynomial Points.Grid
open Integers.Orbits (Ordinary)
open GaussianFoundations.Motives (Qbar)
open Module (End)

variable {τ : Scale} {Q : Width τ} {R : (τ → Qbar) → Prop} {K : Lin} [Tensor K] [ValuedField K] {B : Primes τ} {𝒜 : Ordinary Q R K} {M n : ℕ}
  {E : Plane B 𝒜 M} {ι κ μ ρ γ : Type} [Finite ι] [Finite κ] [Finite μ] {ε : ℝ} {a b w σ δ i : ℝ} {k r s q Θ n' : ℕ}

variable (a b w k r Θ) in
def Suffices : Prop := ∃ T > k, ∀ (ℓ : ℕ → ℝ) (h : ℝ), (∀ n, 0 ≤ ℓ n) → ℓ Θ ≤ Θ ^ 2 / 2 + a * Θ → (∀ J, r ≤ J → J + T ≤ Θ →
  ∑ t ∈ range T, (J + t) * (2 * J - (ℓ (J + t + 1) - ℓ (J + t))) ≤ k * (J ^ 2 + (12 * k + 6 * b + 2) * J) + (T - k) * (J ^ 2 + (w + 2 * b + 4) * J - (J - r) * h)) →
    h ≤ a + (w + 2 * b + 4) + 4

theorem eventually_suffices (h : 0 ≤ a) (b w k r) : ∀ᶠ Θ in atTop, Suffices a b w k r Θ :=
  let ⟨T, l, h⟩ := exists_slices h (w + 2 * b + 4) (12 * k + 6 * b + 2) k r; h.mono fun _ h => ⟨T, l, h⟩

theorem le_of_below {f g : ℝ → ℝ} (h : ∀ x < σ, f x ≤ g x) (a : Continuous f) (b : Continuous g) : f σ ≤ g σ :=
  closure_minimal (s := .Iio σ) h (isClosed_le a b) (by simp)

theorem sum_stairs_le (J : ℕ) (p : 0 < s) (c : ℝ) : ∑ x : Fin (J * (2 * s)), ((x.1 / (2 * s) + 1 : ℕ) + c) ≤ s * (J ^ 2 + (2 * c + 2) * J) := by
  have (n : ℕ) : ∑ x ∈ range n, (x : ℝ) ≤ n ^ 2 / 2 := by induction n <;> simp [sum_range_succ]; linarith
  push_cast; grw [Nat.cast_div_le]; rw [Fin.sum_univ_eq_sum_range fun x => (x / (2 * s : ℕ) + 1 + c : ℝ)]
  simp only [sum_add_distrib, ← sum_div]; grw [this]; simp; apply le_of_eq; field_simp; ring

namespace Mesh
variable [Fintype γ] [PolyClosed R] [Q.Linear] {Ω : Type}

@[fun_prop] theorem bdd_count (G : Ω → Disc E γ ε) (N i) : Bdd fun ω => (G ω).count κ N i := .of_mem fun _ => ⟨gens_nonneg .., (gens_le_rk ..).trans (rk_le_card _)⟩

@[fun_prop] theorem bdd_rank (G : Ω → Mesh E ρ γ n ε) (W : Ω → _) (w s) : Bdd fun ω => (G ω).rank μ (W ω) w s := by unfold rank; fun_prop

@[fun_prop] theorem bdd_columnLen (G : Ω → Mesh E ρ γ n ε) (N) [Avoids E.all N] [Bounded N] [Full N] (s θ c) : Bdd fun ω => (G ω).columnLen κ s N θ c := .of_mem fun ω =>
  ⟨len_nonneg .., len_mono (E.mod_le N) ((G ω).pow_le_van (twist θ N) fun _ => Disc.pow_le_level ..) within_of_full⟩

set_option maxHeartbeats 600000 in
theorem mean_rank_le [Nonempty μ] (P : Weight Ω) [P.IsMean] (G : Ω → Mesh E (Fin n') γ n ε) (N : K.Mod Unit) [Avoids E.all N] [Bounded N] [Full N] {S : Finset (Fin n')}
    (large : Suffices a b w k r Θ) (good : ∀ σ' < σ, ∀ᶠ ω in P.ae, (G ω).Good ∧ ∀ r c, rk ((G ω).A r c) ≤ 1 - σ') (hσ : 0 < σ) (hw : 0 ≤ w) (hk : 0 < k) (hΘ : 0 < Θ)
    (hδ : δ = Nat.card μ * E.unit) (up : ball 0 ≤ N) (down : twist (k * δ) N ≤ ball 0) (hs : s * (n : ℝ)⁻¹ * M = δ) (hq : q * ε = Nat.card μ)
    (rows : Θ * (2 * s) ≤ n') (fit : (2 * Θ + w) * δ ≤ M) (columns : Θ * q ≤ Fintype.card γ) (big : Fintype.card γ * ε < Nat.card κ) (first : ∀ x ∈ S, x < r * s)
    (late : (w / 2 + 1 + Θ) * Nat.card μ ≤ i) (early : i ≤ Nat.card κ)
    (count : ∀ Y ∈ ({ball 0, N} : Set _), ∀ x, ∀ i ≥ 0, i ≤ (w / 2 + 1 + 2 * k + Θ) * Nat.card μ →
      (P fun ω => ((G ω).disc x).count κ Y i) ≤ σ * (i + b * Nat.card μ))
    (column : ∀ c, (M * P fun ω => (G ω).columnLen κ univ N (Θ * δ) c) ≤ ε * σ * δ ^ 2 * (Θ ^ 2 / 2 + a * Θ)) :
    (M * P fun ω => (G ω).rank μ ((G ω).window κ μ i) (w * δ / M) S) ≤ σ * Nat.card μ * δ * (w + a + 2 * b + 8) := by
  obtain ⟨T, lt, large⟩ := large
  have hm : (0 : ℝ) < Nat.card μ := mod_cast Nat.card_pos
  have hM := E.var.pos; have hu := E.unit_pos; have pδ : 0 < δ := hδ ▸ by positivity
  have ps : 0 < s := Nat.pos_of_ne_zero (by rintro rfl; simp [← hs] at pδ)
  have pq : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; rw [← hq] at hm; simp at hm)
  have pγ := (Nat.mul_pos hΘ pq).trans_le columns
  have en : (n : ℝ)⁻¹ = δ / M / s := by rw [← hs]; field_simp
  have eε : ε = Nat.card μ / q := by rw [← hq]; field_simp
  have pT : (0 : ℝ) < T - k := by simpa
  have mass {j : ℕ} (l : j ≤ Θ) : j * q ≤ Fintype.card γ ∧ (j * Nat.card μ : ℝ) ≤ Nat.card κ :=
    have l := (Nat.mul_le_mul_right q l).trans columns
    ⟨l, le_trans (by rw [← hq, ← mul_assoc, eε]; gcongr; exact mod_cast l) big.le⟩
  let L (j : ℕ) (c) := P fun ω => (G ω).columnLen κ univ N (j * δ) c
  set h := P fun ω => (G ω).rank μ ((G ω).window κ μ i) (w * δ / M) S with eh
  rw [← div_le_iff₀' (by positivity)]
  refine (large (fun j => M * (q * ((∑ c, L j c) / Fintype.card γ)) / (σ * Nat.card μ * δ ^ 2)) _ (fun j => ?_) ?_ fun J le top => ?_).trans (by linarith)
  · have := sum_nonneg (s := univ) (f := L j) fun c _ => P.nonneg fun _ => len_nonneg ..
    positivity
  · grw [sum_le_card_nsmul univ (L Θ) _ fun c _ => (le_div_iff₀' (by positivity)).2 (column c), eε]; apply le_of_eq; simp only [card_univ, nsmul_eq_mul]; field_simp
  have lt' (t) (m : t ∈ range T) : J + t ≤ Θ := le_trans (Nat.add_le_add_left (mem_range.1 m).le J) top
  choose! C card least using fun t (m : t ∈ range T) => exists_sum_le (fun c => L (J + t + 1) c - L (J + t) c) (mass (lt' t m)).1
  let e : Fin (J * (2 * s)) ↪ Fin n' := Fin.revPerm.toEmbedding.trans (Fin.castLEEmb (le_trans (by gcongr; omega) rows))
  let j (x : Fin (J * (2 * s))) : ℝ := (x.1 / (2 * s) + 1 : ℕ)
  have two : (2 * s : ℕ) * (n : ℝ)⁻¹ * M = 2 * (Nat.card μ * E.unit) := by push_cast; linarith
  have JΘ : J ≤ Θ := by omega
  have fit : (J * (2 * s) : ℕ) * (n : ℝ)⁻¹ + w * δ / M ≤ 1 := by grw [en, JΘ]; push_cast; field_simp; linarith
  have key (σ less) : ∀ᶠ ω in P.ae, ∑ t ∈ range T, ((n : ℝ)⁻¹ * ((J * (2 * s) : ℕ) * (#(C t) * ε * δ * σ)) -
      ∑ c ∈ C t, ((G ω).columnLen κ univ N ((J + t + 1 : ℕ) * δ) c - (G ω).columnLen κ univ N ((J + t : ℕ) * δ) c)) ≤
      (n : ℝ)⁻¹ * ∑ x, k * δ * (((G ω).disc (e x)).count κ (ball 0) (2 * k * Nat.card μ + j x * Nat.card μ) +
        2 * ((G ω).disc (e x)).count κ N (2 * k * Nat.card μ + j x * Nat.card μ) - 2 * (j x * Nat.card μ * σ)) +
      (T - k) * δ * ((n : ℝ)⁻¹ * ∑ x, ((G ω).disc (e x)).count κ (ball 0) ((w / 2 + 1) * Nat.card μ + j x * Nat.card μ) -
        (J - r : ℕ) * (G ω).rank μ ((G ω).window κ μ i) (w * δ / M) S) := (good σ less).mono fun ω ⟨g, rank⟩ => by
    generalize G ω = G at g rank
    let D (t : ℕ) := G.defect (univ.map e) N (G.level κ N univ (t * δ + J * δ))
    calc _ ≤ ∑ t ∈ range T, (D (t + 1) - D t) := sum_le_sum fun t m => ?_
      _ ≤ G.coker κ (univ.map e) N (twist (T * δ) N) := by rw [sum_range_sub]; simpa [D] using G.sub_le_coker (κ := κ) (θ := J * δ) (t := T * δ) (univ.map e) N (by positivity)
      _ ≤ G.coker κ (univ.map e) N (ball 0) + G.coker κ (univ.map e) (ball 0) (twist (k * δ) N) + G.coker κ (univ.map e) (ball 0) (ball ((T - k) * δ)) := ?_
      _ ≤ _ := add_le_add ?_ (G.coker_ball_le e (fun x m => ?_) (by omega) two (by positivity) fit (by positivity) (by positivity) (by rw [hδ]; field_simp; linarith) big
        (by grw [Nat.sub_le, JΘ]; linarith) early)
    · have := G.le_defect_sub (univ.map e) N (C := C t) (subset_univ _) rank pδ.le (by rw [card t m, Nat.cast_mul, mul_assoc, hq]) (mass (lt' t m)).2
      simp only [card_map, card_fin, mul_assoc _ _ E.unit, ← hδ] at this
      simpa only [D, show ((J + t + 1 : ℕ) * δ : ℝ) = δ + (J + t : ℕ) * δ by push_cast; ring, show ((t + 1 : ℕ) * δ + J * δ : ℝ) = δ + (J + t : ℕ) * δ by push_cast; ring,
        show (t * δ + J * δ : ℝ) = (J + t : ℕ) * δ by push_cast; ring] using this
    · have l := twist_le_twist (le_refl ((T - k) * δ)) down; have l' := twist_le (ball 0 : K.Mod Unit) (mul_pos pT pδ).le
      have a := G.coker_le_add (κ := κ) (univ.map e) N _ _ up (l.trans l'); have b := G.coker_le_add (κ := κ) (univ.map e) _ _ _ l' l
      rw [coker_twist] at b; simp only [twist_twist, twist_ball, add_zero, ← add_mul, sub_add_cancel] at a b; linarith
    · have (Y Y' : K.Mod Unit) [Avoids E.all Y] [Bounded Y] [Full Y] [Avoids E.all Y'] [Bounded Y'] [Full Y'] (l : twist (k * δ) Y ≤ Y') := G.stairs_le (i := 2 * k * Nat.card μ) (θ := k * δ) (T := ∅) (J := 0) Y
        (fun r => Y'.pow κ ⊔ sub ((G.disc r).rel κ)) e (by simp) (by omega) hm two le_rfl (le_trans (by gcongr; positivity) fit) (by positivity) (by positivity)
        (by rw [hδ]; field_simp; simp; nlinarith [show 0 < k * Nat.card μ * E.unit by positivity]) fun _ => le_sup_of_le_left (Lin.Sub.pow_mono l)
      simp only [sum_range_zero, add_zero] at this
      refine (add_le_add (this _ _ down) (this _ _ (twist_le_twist le_rfl up))).trans ?_
      rw [← mul_add, ← sum_add_distrib]; gcongr with x
      have l := mass (j := x.1 / (2 * s) + 1) (le_trans ((Nat.div_lt_iff_lt_mul (by omega)).2 x.2) JΘ)
      obtain ⟨C, -, c⟩ := exists_subset_card_eq l.1
      have c : #C * ε = j x * Nat.card μ := by rw [c, Nat.cast_mul, mul_assoc, hq]
      exact (G.pieces_le _ _ (rank _) (by positivity) up down c.le l.2 (by positivity) (by rw [hδ]; unfold j; linarith)).trans_eq (by rw [c])
    have := first x m; have := Nat.mul_le_mul_right (2 * s) le
    exact ⟨.rev ⟨x, by linarith⟩, by simp [e], (Nat.le_div_iff_mul_le (by omega)).2 (by rw [Nat.sub_mul]; exact Nat.sub_le_sub_left (by simp only; linarith) _)⟩
  replace key (σ less) := P.mono_ae (key σ less)
  simp only [P.map_sum, P.map_sub, P.map_add, P.const_mul, P.const, Weight.IsMean.mass_eq, one_mul, ← eh] at key
  replace key := le_of_below key (by fun_prop) (by fun_prop)
  replace count (Y m x) {c : ℝ} (z : 0 ≤ c) (l : c ≤ w / 2 + 1 + 2 * k) := count Y m (e x) (c * Nat.card μ + j x * Nat.card μ) (by positivity) (by
    rw [← add_mul]; gcongr; exact Nat.cast_le.2 (le_trans ((Nat.div_lt_iff_lt_mul (by omega)).2 x.2) JΘ))
  refine le_of_mul_le_mul_left (a := σ * Nat.card μ * δ ^ 2 / M) (le_trans ?_ (key.trans ?_)) (by positivity)
  · rw [mul_sum]; refine sum_le_sum fun t m => le_trans (le_of_eq ?_) (sub_le_sub_left (least t m) _)
    rw [card t m, en, eε, sum_sub_distrib]; push_cast; field_simp
  calc _ ≤ (n : ℝ)⁻¹ * ∑ x, k * δ * (σ * Nat.card μ * (j x + (6 * k + 3 * b))) +
        (T - k) * δ * ((n : ℝ)⁻¹ * ∑ x, σ * Nat.card μ * (j x + (w / 2 + 1 + b)) - (J - r : ℕ) * h) := by
        gcongr _ * ∑ x, _ * ?_ + _ * (_ * ∑ x, ?_ - _) with x _ x
        · grw [count _ (by simp) _ (by positivity) (by linarith), count _ (by simp) _ (by positivity) (by linarith)]; linarith
        · grw [count _ (by simp) _ (by positivity) (by simp)]; linarith
    _ ≤ _ := by simp only [← mul_sum, j]; grw [sum_stairs_le J ps, sum_stairs_le J ps, en, Nat.cast_sub le]; apply le_of_eq; field_simp; ring

end Mesh
end RankTwoForms.Component.JetRanks
