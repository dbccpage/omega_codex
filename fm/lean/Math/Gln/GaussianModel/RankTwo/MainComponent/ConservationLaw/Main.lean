import Gln.GaussianModel.RankTwo.MainComponent.ConservationLaw.FarLegsConservation
import Gln.GaussianModel.RankTwo.MainComponent.ConservationLaw.CountLowerBounds
import Gln.GaussianModel.RankTwo.MainComponent.ConservationLaw.Sites

noncomputable section
namespace RankTwoForms.Component.JetRanks
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub ValuedField Filter Topology Finset Points Points.Grid

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {F : Far W} [F.Principal] [Countable F.I] (P : F.Polys) {Λ : Levels W}
  (d : Disjoint P.low.sites Λ.sites) {π : ∀ i, LocalRingAtPrime (F.p i)} {A : F.Pt → F.K.Sub Unit} [HasLim A] {φ : F.K.Map Unit Unit} {σ a b : ℝ}

set_option maxHeartbeats 800000 in
theorem conservation_posPart' (prime : ∀ᶠ i in F.𝒰, Associated (π i) (F.p i : ℕ)) (off : ∀ z, On (P.low.sites ∪ Λ.sites)ᶜ (A z)) (basis : Function.Bijective φ)
    (o : On (P.low.sites ∪ Λ.sites)ᶜ φ.graph) (up : φ.act (ball 0) ≤ ball 0) (down : ball 0 ≲ φ.act (ball 0)) (hσ : 0 < σ) (ha : 0 ≤ a)
    (rank : Tendsto (rk <| A ·) F.typicalPt (𝓝 (1 - σ))) (column : ColumnBound Λ A ⊤ σ a) (row : F.Algebraic F.typicalPt A (σ * b))
    (row' : F.Algebraic F.typicalPt (φ.preimage <| A ·) (σ * b)) (μ : Type) [Finite μ] [Nonempty μ] {w : ℝ} (hw : 0 ≤ w) (r : ℕ) :
    ∃ i₀ : ℕ, ∀ D ≥ i₀, ∀ᶠ q : ℕ in atTop, ∀ (M) [NeZero M], i₀ ≤ M → ∀ᶠ u : ℕ in atTop, ∀ (κ : Type) [Finite κ] (i : ℝ) (n),
      n ≤ r * u → 2 * D ≤ Nat.card κ → i₀ ≤ i → i ≤ Nat.card κ →
      (F.lattice fun l => F.slope.pow n fun y => F.slope.pow (D * q) fun x =>
        letI G := mesh M P d (M * u) (q : ℝ)⁻¹ π (φ.preimage <| A ·) l y x
        (M * G.rank μ (G.window κ μ i) (w / M) univ - σ * Nat.card μ * w)⁺) ≤ σ * Nat.card μ * (a + 2 * b + 17 * Nat.card μ) := by
  obtain ⟨i₀, h⟩ := conservation P d prime off basis o up down hσ ha rank column row row' μ hw (⌊w⌋₊ + r)
  have one : (1 : ℝ) ≤ Nat.card μ := mod_cast Nat.card_pos (α := μ)
  have off' (z : _) : On (P.low.sites ∪ Λ.sites)ᶜ (φ.preimage (A z)) := Class.HasMap.preimage o (off z)
  replace rank := rank.congr fun z => (rk_preimage basis (A z)).symm
  obtain ⟨J, pJ, lJ⟩ := ((eventually_gt_atTop 0).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (⌊w⌋₊ * (b + 2)))).exists
  refine ⟨i₀ + 1 + J * Nat.card μ + ⌈w⌉₊, fun D hD => ?_⟩
  filter_upwards [h D (by omega), (tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop).eventually
    (count_of_tendsto P d prime off' row' rank D (t := i₀ + 1) (by positivity) hσ), eventually_gt_atTop 0, eventually_gt_atTop 1] with q h count pq lq M _ hM
  filter_upwards [h M (by omega), eventually_gt_atTop 0] with u h pu κ _ i n few fit late early
  have pM := NeZero.pos M; have : NeZero (D * q) := .of_pos (Nat.mul_pos (by omega) pq)
  have mass (D : ℕ) : (D * q : ℕ) * (q : ℝ)⁻¹ = D := by push_cast; field_simp
  have big : Fintype.card (Fin (D * q)) * (q : ℝ)⁻¹ < Nat.card κ := by rw [Fintype.card_fin, mass]; norm_cast; omega
  replace h := h κ (i₀ + 1) _ le_rfl fit (by simp) (by norm_cast; omega)
  replace count (x) := count M (M * u) ((⌊w⌋₊ + r) * u) (D * q) κ x (mass D).le (by norm_cast; omega)
  rw [← draw_apply] at h ⊢
  let G := drawn M P d (M * u) (q : ℝ)⁻¹ π (φ.preimage <| A ·) ((⌊w⌋₊ + r) * u) (D * q)
  obtain ⟨S, -, card⟩ := exists_subset_card_eq (s := (univ : Finset (Fin ((⌊w⌋₊ + r) * u)))) (n := ⌊w⌋₊ * u) (by simp [add_mul])
  refine ((drawMean F).mono_ae (g := fun ω => M * (G ω).rank μ ((G ω).window κ μ (i₀ + 1)) (w / M) univ - σ * Nat.card μ * ⌊w⌋₊ +
    (J * u : ℝ)⁻¹ * ∑ x ∈ S, (((G ω).disc x).count κ (ball 0) (i₀ + 1) - σ * i₀)) ?_ (.max (by fun_prop) (.const _))).trans ?_; swap
  · simp only [Weight.map_add, Weight.map_sub, Weight.const_mul, Weight.map_sum, Weight.const, Weight.IsMean.mass_eq, one_mul]
    have : (J * u : ℝ)⁻¹ * ∑ x ∈ S, ((drawMean F fun ω => ((G ω).disc x).count κ (ball 0) (i₀ + 1)) - σ * i₀) ≤ σ := by
      refine (mul_le_mul_of_nonneg_left (sum_le_card_nsmul S _ _ fun x _ => sub_le_sub_right (count x) _) (by positivity)).trans ?_
      rw [card, nsmul_eq_mul]; push_cast; field_simp; linarith
    refine (add_le_add (sub_le_sub_right h _) this).trans ?_
    field_simp; nlinarith [Nat.lt_floor_add_one w]
  have less : σ * D / (D + (q : ℝ)⁻¹) < σ := by rw [div_lt_iff₀ (by positivity)]; gcongr; simpa
  filter_upwards [ae_good M P d (M * u) ((⌊w⌋₊ + r) * u) (D * q) prime off' (by positivity : 0 < (q : ℝ)⁻¹), ae_points ((⌊w⌋₊ + r) * u) (D * q)
    (rank.eventually_le_const (sub_lt_sub_left less 1))] with ω g rank
  have low (j : ℕ) (l : j < D) (x) : σ * j ≤ ((G ω).disc x).count κ (ball 0) (j + 1) := by
    have e : (j * q + 1 : ℕ) * (q : ℝ)⁻¹ = j + (q : ℝ)⁻¹ := by rw [Nat.cast_succ, add_one_mul, mass]
    have lt : j + (q : ℝ)⁻¹ < j + 1 := add_lt_add_right (inv_lt_one_of_one_lt₀ (mod_cast lq)) _
    refine le_trans ?_ (((G ω).disc x).le_count' (rank x) (k := j * q + 1) (by rw [Fintype.card_fin]; exact Nat.mul_lt_mul_of_pos_right l pq) (e ▸ lt)
      (e ▸ lt.le.trans (by norm_cast; omega)))
    rw [e, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linear_combination σ * (q : ℝ)⁻¹ * (mod_cast l.le : (j : ℝ) ≤ D)
  have mono (i s) : (G ω).rank μ ((G ω).window κ μ i) (w / M) s ≤ (G ω).rank μ ((G ω).window κ μ i) (w / M) univ := excess_mono₃ le_rfl (inf_mono (subset_univ s))
  refine max_le (le_add_of_le_of_nonneg ?_ (mul_nonneg (by positivity) (sum_nonneg fun x _ => sub_nonneg.2 (low _ (by omega) x)))) ?_
  · gcongr _ * ?_ - _ * ?_; swap; exact Nat.floor_le hw
    refine le_trans ?_ ((mono i (univ.map (Fin.castLEEmb (few.trans (by simp [add_mul]))))).trans ((G ω).rank_anti _ big (by positivity) (le_trans (by norm_cast; omega) late)))
    exact (rank_drawn ..).le
  have key := (G ω).sum_count_le (μ := μ) (s := S) (i := i₀ + 1) (w := w / M) (J := J) big (by positivity) (by rw [card]; push_cast; field_simp; exact Nat.floor_le hw)
    ((div_le_one (by positivity)).2 (Nat.ceil_le.1 (by omega))) (by norm_cast; omega)
  have := card_nsmul_le_sum S _ _ fun x _ => low (i₀ + J * Nat.card μ) (by omega) x
  simp only [sum_sub_distrib, sum_const, card, nsmul_eq_mul, Nat.cast_add, Nat.cast_mul, add_right_comm _ _ (1 : ℝ)] at this key ⊢
  grw [mono, ← this] at key
  generalize (G ω).rank μ _ _ _ = x at key ⊢; generalize S.sum (M := ℝ) _ = y at key ⊢
  field_simp at key ⊢; linarith

theorem conservation_posPart (prime : ∀ᶠ i in F.𝒰, Associated (π i) (F.p i : ℕ)) (off : ∀ z, On (P.low.sites ∪ Λ.sites)ᶜ (A z)) (basis : Function.Bijective φ)
    (o : On (P.low.sites ∪ Λ.sites)ᶜ φ.graph) (up : φ.act (ball 0) ≤ ball 0) (down : ball 0 ≲ φ.act (ball 0)) (hσ : 0 < σ) (ha : 0 ≤ a)
    (rank : ∀ᶠ z in F.typicalPt, rk (A z) = 1 - σ) (column : ColumnRule F Λ (sampledSystem₂ ⊤ A) a) (row : F.Algebraic F.typicalPt A (σ * b))
    (row' : F.Algebraic F.typicalPt (φ.preimage <| A ·) (σ * b)) (μ : Type) [Finite μ] [Nonempty μ] {w : ℝ} (hw : 0 ≤ w) (r : ℕ) :
    ∃ i₀ : ℕ, ∀ D ≥ i₀, ∀ᶠ q : ℕ in atTop, ∀ (M) [NeZero M], i₀ ≤ M → ∀ᶠ u : ℕ in atTop, ∀ (κ : Type) [Finite κ] (i : ℝ) (n),
      n ≤ r * u → 2 * D ≤ Nat.card κ → i₀ ≤ i → i ≤ Nat.card κ →
      (F.lattice fun l => F.slope.pow n fun y => F.slope.pow (D * q) fun x =>
        letI G := mesh M P d (M * u) (q : ℝ)⁻¹ π (φ.preimage <| A ·) l y x
        (M * G.rank μ (G.window κ μ i) (w / M) univ - σ * Nat.card μ * w)⁺) ≤ σ * Nat.card μ * (a + 2 * b + 17 * Nat.card μ) :=
  have mean : F.w (sampledSystem₂ ⊤ A).rank = σ := (F.w.congr_ae (g := fun _ => σ) ((rank.filter_mono le_sup_left).mono fun z h => by simp [exc, h])).trans (by simp)
  conservation_posPart' P d prime off basis o up down hσ ha (tendsto_nhds_of_eventually_eq rank) (fun Θ p η q =>
    mean ▸ column (N := ⊤) (A := A) ⟨inferInstance, by sites, by sites, fun _ => le_top, rfl⟩ Θ p 1 one_pos η q _ (nonneg_of_mem_steps one_pos)) row row' μ hw r

end RankTwoForms.Component.JetRanks
