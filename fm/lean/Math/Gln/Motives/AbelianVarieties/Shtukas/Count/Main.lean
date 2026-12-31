import Gln.Motives.AbelianVarieties.Shtukas.Count.Fixed
import Gln.Motives.AbelianVarieties.Shtukas.Basic.Size
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory.Count
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags Real Filter Topology

theorem parameters (C r : ℕ) {A V ε θ : ℝ} (hA : 1 ≤ A) (hV : 0 ≤ V) (hε : 0 < ε) (hθ : 0 < θ) :
    ∀ᶠ U : ℝ in atTop, ∃ δ η : ℝ, 0 < δ ∧ δ ≤ θ ∧ δ * (4 * (A * U)) ^ C ≤ 1 ∧ 4 * exp (V / 2 - A * U) ≤ (δ / 8) ^ 2 ∧
      0 ≤ η ∧ r ≤ η * exp (ε / 2 * U) ∧ (∀ l, 1 ≤ l → 10000 * √(2 * (η * (V * l) + 3 * √η)) ≤ √l * δ / 8) ∧
      2 + C * log δ⁻¹ ≤ θ * U := by
  have lin (a : ℝ) {b : ℝ} (h : 0 < b) : ∀ᶠ c : ℝ in 𝓝 0, a * c ≤ b :=
    ((continuous_const_mul a).tendsto 0).eventually_le_const (by simpa)
  obtain ⟨c, ⟨c1, c2, c3⟩, c0 : 0 < c⟩ := ((((lin 3 one_pos).and ((lin 18 hε).and (lin (2 * C) hθ))).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))).and self_mem_nhdsWithin).exists
  have t := tendsto_id.const_mul_atTop c0
  have small (a : ℝ) {b : ℝ} (h : 0 < b) : ∀ᶠ U in atTop, a * exp (-(c * U)) ≤ b :=
    (tendsto_exp_neg_atTop_nhds_zero.comp t).eventually (lin a h)
  filter_upwards [small 1 hθ, small 1 one_pos, small (256 * exp (V / 2)) one_pos, small r one_pos,
    small (128e8 * (V + 3)) one_pos, eventually_ge_atTop 0, (tendsto_id.const_mul_atTop hθ).eventually_ge_atTop 4,
    ((tendsto_pow_mul_exp_neg_atTop_nhds_zero C).comp t).eventually (lin ((4 * A / c) ^ C) one_pos)]
    with U a1 a2 a3 a4 a5 U0 U1 a6
  simp only [id, Function.comp, one_mul] at a1 a2 a6 U1
  have p (k : ℕ) : exp (-(c * U)) ^ k = exp (-(k * c * U)) := by rw [← exp_nat_mul]; ring_nf
  have b1 : exp (-(A * U)) ≤ exp (-(c * U)) ^ 3 := by rw [p]; gcongr; push_cast; linarith
  have b2 : 1 ≤ exp (-(c * U)) ^ 9 * exp (ε / 2 * U) := by
    rw [p, ← exp_add]; exact one_le_exp (by push_cast; nlinarith)
  have b3 : log (exp (-(c * U)))⁻¹ = c * U := by simp
  have δ0 := exp_pos (-(c * U))
  generalize exp (-(c * U)) = δ at *
  refine ⟨δ, δ ^ 8, δ0, a1, le_trans (le_of_eq ?_) a6, ?_, by positivity, le_of_mul_le_mul_right (by linarith) δ0,
    fun l hl => le_of_sq_le_sq ?_ (by positivity), by rw [b3]; nlinarith⟩
  · rw [← mul_assoc (_ ^ C), ← mul_pow, mul_comm]; congr 2; field_simp
  · rw [sub_eq_add_neg, exp_add]
    grw [b1]
    nlinarith [mul_le_mul_of_nonneg_right a3 (sq_nonneg δ)]
  · have l0 : 0 ≤ l := by linarith
    rw [mul_pow, sq_sqrt (by positivity), div_pow, mul_pow, sq_sqrt l0, show √(δ ^ 8) = δ ^ 4 by
      rw [← sqrt_sq (pow_pos δ0 4).le]; ring_nf]
    grw [pow_le_pow_of_le_one δ0.le a2 (show 3 ≤ 8 by norm_num),
      (pow_le_pow_of_le_one δ0.le a2 (show 3 ≤ 4 by norm_num)).trans (le_mul_of_one_le_right (by positivity) hl)]
    nlinarith [mul_le_mul_of_nonneg_right a5 (mul_nonneg l0 (sq_nonneg δ))]

def Counts (R : Type) [CommRing R] [Adic R] (ι : Type) [Fintype ι] (n b q : ℕ) (x y : ℝ) {m : ℕ} (s : Fin (m + 1) → ℝ) :
    Prop :=
  ∀ {N S : System} {α : Type} [Fintype α] {μ : α → ℝ} {Λ : ℝ → Rule N S α} {X : Type} [AddCommGroup X]
    (e : α → X ≃+ (ι → Res R R n)) (t : α → ι → ℕ), N.Exact → S.Exact → IsFlow μ Λ → (∀ a j, t a j ≤ n) →
    ∃ Ξ : ℕ → Finset X, (∀ k, (Ξ k).Nonempty) ∧
      (∀ k < q, ∀ f : Res R R n →+ X, f (Submodule.Quotient.mk 1) ∈ Ξ k → moved S (shear f)
        (S.oplus (((k + 1) / (q + 2) : ℝ) • S.β R n b) (blend Λ s X fun a => mark N (e a) (t a))) ≤ x) ∧
      (∑ k ∈ Finset.range q, log (Nat.card X / (Ξ k).card)) / (q + 2) ≤ log (Nat.card X) -
        (∑ a, μ a * ∑ j, (t a j : ℝ)) * log (Adic.L R) + 2 * Fintype.card ι * (b * log (Adic.L R)) + y

theorem eventually_counts (R : Type) [CommRing R] [Adic R] (ι : Type) [Fintype ι]
    (q : ℕ) {A ε θ : ℝ} (hA : 1 ≤ A) (hε : 0 < ε) (hθ : 0 < θ) :
    ∀ᶠ U : ℝ in atTop, ∀ n b : ℕ, b ≤ n → Fintype.card ι * (n * log (Adic.L R)) ≤ A * U →
      b * log (Adic.L R) ∈ Set.Icc (ε / 2 * U) (2 * ε * U) → ∃ (m : ℕ) (s : Fin (m + 1) → ℝ), (∀ j, 1 ≤ s j) ∧
        Counts R ι n b q (θ * (6 * √(2 * ε) + 1) * √U) (θ * (A + 1) * U) s := by
  classical
  have hC := fixed_index q hθ (C := 421) le_rfl
  have L0 : 0 ≤ log (Adic.L R) := log_natCast_nonneg _
  filter_upwards [parameters 421 (Fintype.card ι) (V := 2 * A / ε + 1) hA (by positivity) hε hθ, eventually_ge_atTop 1,
    (tendsto_id.const_mul_atTop (half_pos hε)).eventually_ge_atTop 1,
    (tendsto_sqrt_atTop.const_mul_atTop hθ).eventually_ge_atTop (30000 * √(2 * log (5 ^ Fintype.card ι : ℕ))),
    eventually_ge_atTop θ⁻¹, (tendsto_id.const_mul_atTop hθ).eventually_ge_atTop (2 * q)]
  rintro U ⟨δ, η, δ0, δθ, δ1, tail, η0, hη, fano, -⟩ U1 U2 U3 U4 (loss : _ ≤ θ * U) n b le hn ⟨b1, b2⟩
  have := Fintype.ofFinite (Res R R n)
  have lB : log (Adic.L R ^ b : ℕ) = b * log (Adic.L R) := by simp
  have lX : log (Fintype.card (ι → Res R R n)) = Fintype.card ι * (n * log (Adic.L R)) := by
    rw [Fintype.card_fun, ← Nat.card_eq_fintype_card, Res.card_self]; simp
  have B1 : 1 ≤ log (Adic.L R ^ b : ℕ) := lB ▸ U2.trans b1
  obtain ⟨m, s, one, hs⟩ := hC (ι → Res R R n) (Adic.L R ^ b) _ (A * U) δ η
    (by linarith) (U4.trans (by nlinarith)) (by nlinarith) (lX ▸ hn) δ0 δ1 tail η0 (by
      rw [lX, lB, add_one_mul]
      refine add_le_add_left (hn.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left b1 (by positivity)))) _
      field_simp) (fano _ B1)
  refine ⟨m, s, one, fun {N S α _ μ Λ X _} e t hN hS f ht => ?_⟩
  have Φ := f.mean one_pos
  obtain ⟨a, -⟩ := Finset.nonempty_of_sum_ne_zero (Φ.total.trans_ne one_ne_zero)
  have : Finite X := .of_equiv _ (e a).symm.toEquiv
  have hη : Fintype.card ι ≤ η * (Adic.L R ^ b : ℕ) := by
    grw [hη, b1, ← lB, exp_log (Nat.cast_pos.2 (NeZero.pos _))]
  obtain ⟨Ξ, ne, mv, sum⟩ := hs (e a).symm.toEquiv (fun a => (dither_cell (e a) (ht a) hη).some) hN hS f
  refine ⟨Ξ, ne, fun k lt g m => ?_, ?_⟩
  · obtain ⟨d, v, hd⟩ := exists_digits (R := R) S hS le (level_mem lt).1
    have : ⇑g ∘ d = fun z => (Adic.L R ^ b * z.1) • g (Submodule.Quotient.mk 1) + z.2.1 • g (Submodule.Quotient.mk 1) :=
      funext fun z => by rw [Function.comp, v, map_nsmul, add_nsmul]
    rw [hd, show shear g = slide g from rfl, moved_slide_comp, this]
    refine (mv k lt _ m (Fin (Adic.L R ^ (n - b))) fun z => (Adic.L R ^ b * z) • g (Submodule.Quotient.mk 1)).trans ?_
    grw [U3, lB, b2, δθ, sqrt_mul (by positivity)]
    exact le_of_eq (by ring)
  · rw [Nat.card_congr (e a).toEquiv, Nat.card_eq_fintype_card]
    have this (a) : μ a * ∑ j, (n - t a j + 2 * b) * log (Adic.L R) =
        μ a * (Fintype.card ι * ((n + 2 * b) * log (Adic.L R))) - (μ a * ∑ j, (t a j : ℝ)) * log (Adic.L R) := by
      simp only [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      ring
    simp only [this] at sum
    rw [Finset.sum_sub_distrib, Φ.sum_const, ← Finset.sum_mul] at sum
    rw [lX]
    have : 0 ≤ θ * A * U := by positivity
    nlinarith

theorem countTheorem_of : CountTheorem := by
  rintro I R _ _ ι _ n b ε d q ⟨A, hA⟩ le hε ⟨-, hb⟩
  simp only [log_pow] at hb
  have U0 (i) := one_pos.trans_le (I.one_le i)
  have L0 : 0 ≤ log (Adic.L R) := log_natCast_nonneg _
  let A' := max 1 (Fintype.card ι * log (Adic.L R) * A)
  obtain ⟨θ, -, θ0, h⟩ := I.diagonal_pos (P := fun θ i => ∃ (m : ℕ) (s : Fin (m + 1) → ℝ), (∀ j, 1 ≤ s j) ∧
      Counts R ι (n i) (b i) q (θ * (6 * √(2 * ε) + 1) * √(I.U i)) (θ * (A' + 1) * I.U i) s) fun θ hθ => by
    filter_upwards [I.tendsto.eventually (eventually_counts R ι q (A := A') (le_max_left _ _) hε hθ), hA,
      hb.eventually_const_le (half_lt_self hε), hb.eventually_le_const (lt_two_mul_self hε)] with i h a l r
    refine h _ _ (le i) (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (U0 i).le))
      ⟨(le_div_iff₀ (U0 i)).1 l, (div_le_iff₀ (U0 i)).1 r⟩
    grw [a]
    exact le_of_eq (by ring)
  obtain ⟨G, hG, h⟩ := h.exists_mem
  have this (i) : ∃ (m : ℕ) (s : Fin (m + 1) → ℝ), (∀ j, 1 ≤ s j) ∧ (i ∈ G →
      Counts R ι (n i) (b i) q (θ i * (6 * √(2 * ε) + 1) * √(I.U i)) (θ i * (A' + 1) * I.U i) s) := by
    by_cases k : i ∈ G
    · obtain ⟨m, s, a, b⟩ := h i k
      exact ⟨m, s, a, fun _ => b⟩
    · exact ⟨0, 1, fun _ => le_rfl, fun m => (k m).elim⟩
  choose m s one hs using this
  refine ⟨m, s, one, fun N S hN hS α _ μ Λ X _ e t f ht hd => ?_⟩
  choose Ξ ne mv sum using fun i k => hs i k (e i) (t i) (hN i) (hS i) (f i) (ht i)
  have small (c : ℝ) {η : ℝ} (h : 0 < η) : ∀ᶠ i in I.𝒰, θ i * c ≤ η := (θ0.mul_const c).eventually_le_const (by simpa)
  classical
  refine ⟨fun k i => if h : i ∈ G then Ξ i h k else {0}, fun k i => ?_, fun k lt g hg η hη => .of_forall fun _ => ?_,
    fun η hη => ?_⟩
  · dsimp only
    split_ifs
    exacts [ne .., Finset.singleton_nonempty _]
  · filter_upwards [hG, hg, small (6 * √(2 * ε) + 1) hη] with i a b c
    simp only [a, dite_true] at b
    exact (congrArg₂ dist (FiniteCoverTheory.Flags.push_id _) (FiniteCoverTheory.Flags.push_id _)).trans_le
      ((mv i a k lt _ b).trans (by gcongr))
  · filter_upwards [hG, small (A' + 1) (η := η / 3) (by positivity), hd (d - η / 3) (by linarith),
      (hb.const_mul (2 * Fintype.card ι : ℝ)).eventually_le_const (lt_add_of_pos_right _ (by positivity : 0 < η / 3))]
      with i a c d l
    simp only [a, dite_true]
    rw [← mul_div_assoc, div_le_iff₀ (U0 i)] at l
    nlinarith [sum i a, U0 i]

end ShtukaTheory.Count
