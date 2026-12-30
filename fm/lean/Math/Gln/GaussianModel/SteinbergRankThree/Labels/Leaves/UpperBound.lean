import Gln.GaussianModel.SteinbergRankThree.Labels.Leaves.GridRank
import Gln.GaussianModel.SteinbergRankThree.Labels.Leaves.LowerBound

noncomputable section

namespace SteinbergRankThree
open GaussianFoundations Maass RankTwoForms Half Filter Topology
open Fintype (card)
open scoped NNReal

variable [Datum] {σ : Scale} {P : Type} [Leaf P] {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {a : Pencil P K} {z : P} {ρ s n : ℕ} {ε r : ℝ}

namespace Hermite

theorem tendsto_ratio (c m : ℕ) : Tendsto (fun t : ℕ => ((t + c) / t : ℝ) ^ m) atTop (𝓝 1) := by
  simpa using ((tendsto_natCast_div_add_atTop (c : ℝ)).inv₀ one_ne_zero).pow m

variable (P) in
theorem eventually_card_le (c : ℕ) (p : 0 < ε) : ∀ᶠ t in atTop, ∀ N > 0, card (Jet P ((t + c) * N)) ≤ (1 + ε) * card (Jet P (t * N)) := by
  have h (c : ℕ) := (tendsto_card_jet (P := P)).comp <| tendsto_atTop_mono (g := fun p : ℕ × ℕ+ => (p.1 + c) * p.2)
    (fun p => by nlinarith [p.2.pos]) (tendsto_comap (f := Prod.fst))
  have k := ((h c).div (h 0) (by positivity)).mul ((tendsto_ratio c (card (Var P))).comp tendsto_comap)
  rw [div_self (by positivity), one_mul] at k
  filter_upwards [eventually_comap.1 (k.eventually_le_const (lt_add_of_pos_right 1 p)), eventually_gt_atTop 0] with t l _ N q
  have := nonempty_jet (P := P) (by positivity : 0 < t * N)
  rw [← div_le_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) (l (t, ⟨N, q⟩) rfl)
  show _ = (card (Jet P ((t + c) * N)) / ((t + c) * N : ℕ) ^ _ / (card (Jet P (t * N)) / (t * N : ℕ) ^ _) * ((t + c) / t) ^ _ : ℝ)
  push_cast; rw [mul_pow, mul_pow, div_pow]; field_simp

theorem card_mul_le {G : Finset (Box P n)} {t k T : ℕ} (h : ∀ b ∈ G, b.exp.degree ≤ t) (l : (t + card (Var P)) * k < T) :
    G.card * card (Box P k) ≤ card (Jet P T) := by
  rw [← Fintype.card_coe, ← Fintype.card_prod]
  refine Fintype.card_le_of_injective (fun p => ⟨p.2.exp + k • p.1.1.exp, ?_⟩) fun x y e => ?_
  · rw [map_add, map_nsmul, smul_eq_mul]; nlinarith [h _ p.1.2, p.2.degree_le]
  have e (j) : (Box.equiv x.1.1 j, Box.equiv x.2 j) = (Box.equiv y.1.1 j, Box.equiv y.2 j) :=
    finProdFinEquiv.injective (Fin.ext (congrArg (fun d : Jet P T => d.1 j) e))
  exact Prod.ext (Subtype.ext (Box.equiv.injective (funext fun j => congr($(e j).1)))) (Box.equiv.injective (funext fun j => congr($(e j).2)))

theorem mem_disc_nudge (m : z ∈ region P ρ) (l : ρ < s) {b c δ} (h : nndist b c ≤ δ) : nudge z s b ∈ disc (nudge z s c) δ := fun j => by
  rw [coord_nudge m l, coord_nudge m l, add_sub_add_left_eq_sub, ← mul_sub, ← map_sub, ← PadicInt.coe_sub, nnnorm_ell_pow_mul, ← nndist_eq_nnnorm]
  exact mul_le_of_le_one_of_le (pow_le_one' (inv_le_one_of_one_le₀ one_lt_ell.le) _) ((nndist_le_pi_nndist b c j).trans h)

theorem isGrid_nudge (m : z ∈ region P ρ) (l : ρ < s) (c) {π : ℤ_[ℓ]} (ne : π ≠ 0) : IsGrid fun b : Box P n => nudge z s (c + fun j => π * b.exp j) := by
  refine ⟨fun j b => coord z j + ℓ ^ s * algebraMap ℚ_[ℓ] Cl (c j + π * b.1 : ℤ_[ℓ]), fun j b b' e => ?_, fun _ _ => coord_nudge m l ..⟩
  simpa [(Fact.out : ℓ.Prime).ne_zero, ne, Fin.val_inj] using e

theorem exists_grid (z : P) (n) {δ} (p : 0 < δ) : ∃ y : Box P n → P, IsGrid y ∧ (∀ b, y b ∈ disc z δ) ∧ ∀ 𝕜 : Coef, 𝕜.Has z → ∀ b, 𝕜.Has (y b) := by
  obtain ⟨ρ, m⟩ := exists_region z
  obtain ⟨s, l, d⟩ := ((eventually_gt_atTop ρ).and
    ((NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (inv_lt_one_of_one_lt₀ one_lt_ell)).eventually_le_const p)).exists
  exact ⟨_, isGrid_nudge m l 0 one_ne_zero, fun _ j => (nudge_mem_disc m l _ j).trans d, fun _ h _ => has_nudge h m l _⟩

end Hermite

namespace Pencil.IsSlow

theorem exists_disc (h : a.IsSlow) (l : r < (a.value z).rank) : ∃ δ > 0, ∀ y ∈ disc z δ, r < (a.value y).rank := by
  obtain ⟨ε, p, l⟩ := exists_pos_mul_lt (sub_pos.2 l) 4
  obtain ⟨ρ, m⟩ := exists_region z
  have t := h.eventually_thin ρ p
  obtain ⟨q, t, t', c, pos⟩ := (t.and <| ((tendsto_add_atTop_nat 1).eventually t).and <|
    ((Hermite.tendsto_ratio 1 (card (Var P))).eventually_le_const (lt_add_of_pos_right 1 p)).and (eventually_gt_atTop 0)).exists
  have := NeZero.of_pos pos
  have dv := AdicField.dvd K ⟨q * (q + 1), by positivity⟩
  have e (k) : q * (q + 1) * k / q = (q + 1) * k ∧ q * (q + 1) * k / (q + 1) = q * k ∧ q * (q + 1) * k / (q * (q + 1)) = k := by
    and_intros <;> exact Nat.div_eq_of_eq_mul_left (by positivity) (by ring)
  have : IsOrder fun i => σ.N i / (q + 1) := ⟨1, .of_forall fun _ => by simpa using Nat.div_le_self ..⟩
  let o : Box P 1 := Box.equiv.symm 0
  obtain ⟨δ, d, H⟩ := a.rank_le_grid (z := z) (Acts.boxMul (o := fun i => σ.N i / (q + 1)) z) (fun _ => Box.exp) (fun _ _ _ _ => rfl) (card (Var P)) q
    (q * (q + 1)) {o} (C := 1 + ε) p (fun i u => by grw [u.degree_le, Nat.div_le_self])
    (dv.mono fun i ⟨k, (n : _ = q * (q + 1) * k)⟩ u => ⟨o, fun b _ => Finset.mem_singleton.2 (Box.equiv.injective (Subsingleton.elim ..)), fun j => by
      grw [show u.exp j ≤ _ from (Box.equiv u j).2.le]; simp [n, e, add_mul]⟩)
    (dv.mono fun i ⟨k, (n : _ = q * (q + 1) * k)⟩ => by
      grw [← c]; simp only [Box.card_eq]; simp only [n, e]; push_cast; rw [← mul_pow]; field_simp; rfl)
  refine ⟨δ ⊓ ((ℓ : ℝ≥0) ^ (ρ + 1))⁻¹, by have := ell_pos; positivity, fun y n => ?_⟩
  have H := H (fun _ => y) ⟨fun j _ => coord y j, fun _ => Function.injective_of_subsingleton _, fun _ _ => rfl⟩ fun _ j => (n j).trans inf_le_left
  have t := abs_le.1 (t y (disc_subset_of_region m fun j => (n j).trans inf_le_right))
  rw [Finset.sum_singleton] at H
  nlinarith [abs_le.1 (t' z m), a.rank_le_one fun i => boxMul (σ.N i / q) y]

theorem eventually_grid (h : a.IsSlow) (ρ) (p : 0 < ε) : ∀ᶠ t : ℕ in atTop, ∀ z ∈ region P ρ, ∃ n, ∃ δ > 0, ∀ y : Box P n → P, IsGrid y →
    (∀ b, y b ∈ disc z δ) → ∃ b, (a.rank fun i => jetMul (t * σ.N i) z) ≤ (a.value (y b)).rank + ε := by
  obtain ⟨η, p, l⟩ := exists_pos_mul_lt p 3
  obtain ⟨q, thin, pos⟩ := ((h.eventually_thin ρ p).and (eventually_gt_atTop 0)).exists
  filter_upwards [Hermite.eventually_card_le P (2 * card (Var P) + 1) p, eventually_gt_atTop 0] with t c pos' z m
  have := NeZero.of_pos pos
  have := NeZero.of_pos pos'
  let G : Finset (Box P (t * q + 1)) := {b | b.exp.degree ≤ t * q + card (Var P)}
  have ne : G.Nonempty := ⟨Box.equiv.symm 0, by simp [G, Finsupp.degree_eq_sum]⟩
  have dv : ∀ᶠ i in σ.𝒰, ∃ k > 0, σ.N i / q = k ∧ σ.N i = q * k := (AdicField.dvd K ⟨q, pos⟩).mono fun i (d : q ∣ _) =>
    ⟨_, Nat.div_pos (Nat.le_of_dvd (σ.N_pos i) d) pos, rfl, (Nat.mul_div_cancel' d).symm⟩
  obtain ⟨δ, d, H⟩ := a.rank_le_grid (z := z) (Acts.jetMul (o := fun i => t * σ.N i) z) (fun _ => Jet.exp) (fun _ _ _ => jetMul_eq_exp) t q q G
    (C := (1 + η) / G.card) p (fun i u => u.2.le)
    (by
      filter_upwards [dv] with i ⟨k, p, e, n⟩ u
      have l : ∑ j, u.exp j / k < t * q := lt_of_mul_lt_mul_right' (a := k) <| by
        rw [Finset.sum_mul, mul_assoc, ← n]
        exact (Finset.sum_le_sum fun j _ => Nat.div_mul_le_self ..).trans_lt ((Finsupp.degree_eq_sum _).ge.trans_lt u.2)
      refine ⟨Box.equiv.symm fun j => ⟨u.exp j / k + 1, Nat.succ_lt_succ
        ((Finset.single_le_sum (f := (u.exp · / k)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans_lt l)⟩, fun b h => ?_, fun j => ?_⟩
      · refine (Finset.mem_filter_univ _).2 ((Finsupp.degree_mono h).trans ?_)
        simpa [Finsupp.degree_eq_sum, Finset.sum_add_distrib] using l.le
      · simp only [e, Box.exp_apply, Equiv.apply_symm_apply]; nlinarith [Nat.lt_mul_div_succ (u.exp j) p])
    (by
      filter_upwards [dv] with i ⟨k, p, e, n⟩
      rw [div_mul_eq_mul_div, le_div_iff₀' (Nat.cast_pos.2 ne.card_pos)]
      refine le_trans (mod_cast Hermite.card_mul_le (G := G) (fun b => (Finset.mem_filter_univ _).1) ?_) (c _ (σ.N_pos i))
      rw [e, n, ← mul_assoc]; gcongr; nlinarith)
  refine ⟨t * q + 1, δ ⊓ ((ℓ : ℝ≥0) ^ (ρ + 1))⁻¹, by have := ell_pos; positivity, fun y g n => ?_⟩
  have H := H y g fun b j => (n b j).trans inf_le_left
  obtain ⟨b, -, max⟩ := G.exists_max_image (fun b => a.rank fun i => boxMul (σ.N i / q) (y b)) ne
  grw [Finset.sum_le_card_nsmul _ _ _ max, nsmul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ (by positivity)] at H
  have t := abs_le.1 (thin _ (disc_subset_of_region m fun j => (n b j).trans inf_le_right))
  exact ⟨b, by nlinarith [a.rank_le_one fun i => boxMul (σ.N i / q) (y b)]⟩

theorem eventually_jets (h : a.IsSlow) (ρ) (p : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ z ∈ region P ρ, |(a.rank fun i => jetMul (t * σ.N i) z) - a.maxRank| ≤ ε := by
  filter_upwards [h.eventually_grid ρ p, h.eventually_le_rank ρ p] with t u l z m
  obtain ⟨n, δ, d, u⟩ := u z m
  obtain ⟨y, g, n, -⟩ := Hermite.exists_grid z n d
  obtain ⟨b, u⟩ := u y g n
  exact abs_le.2 ⟨by linarith [l z m], by linarith [a.rank_value_le (y b)]⟩

theorem exists_grid (h : a.IsSlow) (z) (l : r < a.maxRank) :
    ∃ n, ∃ δ > 0, ∀ y : Box P n → P, IsGrid y → (∀ b, y b ∈ disc z δ) → ∃ b, r < (a.value (y b)).rank := by
  obtain ⟨ε, p, l⟩ := exists_pos_mul_lt (sub_pos.2 l) 2
  obtain ⟨ρ, m⟩ := exists_region z
  obtain ⟨t, u, k⟩ := ((h.eventually_grid ρ p).and (h.eventually_le_rank ρ p)).exists
  obtain ⟨n, δ, d, u⟩ := u z m
  exact ⟨n, δ, d, fun y g n => (u y g n).imp fun b _ => by linarith [k z m]⟩

theorem tendsto_generic (h : a.IsSlow) : Tendsto (fun z => (a.value z).rank) (generic P) (𝓝 a.maxRank) := by
  refine tendsto_order.2 ⟨fun r l => mem_generic.2 fun 𝕜 z m η p => ?_, fun r l => .of_forall fun z => (a.rank_value_le z).trans_lt l⟩
  obtain ⟨n, δ, d, u⟩ := h.exists_grid z l
  obtain ⟨y, g, n, k⟩ := Hermite.exists_grid z n (lt_min d p)
  obtain ⟨b, u⟩ := u y g fun b j => (n b j).trans inf_le_left
  exact ⟨y b, fun j => (n b j).trans inf_le_right, k 𝕜 m b, h.exists_disc u⟩

end Pencil.IsSlow
end SteinbergRankThree
