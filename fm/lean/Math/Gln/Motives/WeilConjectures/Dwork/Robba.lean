import Gln.Motives.WeilConjectures.Dwork.Series

open Asymptotics Filter Topology Real
open scoped NNReal

noncomputable section
namespace Weil

variable {𝕜 ι : Type} [NormedField 𝕜] {s : ι → ℕ × ℕ} {b : ι → 𝕜} {l : Filter (ℝ × ℝ)}

variable (s) in
abbrev weight (r : ℝ × ℝ) (i : ι) : ℝ := exp (r.1 * (s i).1 - r.2 * (s i).2)

theorem exists_le_weight {r : ℝ × ℝ} (hb : b =O[⊤] weight s r) :
    ∃ C : ℝ≥0, ∀ i, ‖b i‖ ≤ C * weight s r i := by
  simpa [NNReal.exists] using hb.exists_nonneg

variable (𝕜 l) in
def kothe : Spaces 𝕜 𝕜 := fun _ s ↦
  { carrier := {b | ∀ᶠ r in l, b =O[⊤] weight s r}
    zero_mem' := .of_forall fun _ ↦ isBigO_zero ..
    add_mem' hb hb' := hb'.mp (hb.mono fun _ ↦ .add)
    smul_mem' c _ hb := hb.mono fun _ h ↦ h.const_smul_left c }

theorem single_mem_kothe [DecidableEq ι] {i : ι} {c} : Pi.single i c ∈ kothe 𝕜 l s :=
  Eventually.of_forall fun r ↦ .of_bound (‖c‖ / weight s r i) fun j ↦ by
    by_cases h : j = i <;> simp [h]
    positivity

theorem kothe_move (order : ∀ᶠ r in l, 0 < r.2 ∧ r.2 ≤ r.1)
    (room : ∀ t > 0, ∀ u > 0, Tendsto (fun r ↦ (t * r.1, u * r.2)) l l) :
    (kothe 𝕜 l).HasMoves := by
  constructor
  intro _ _ s s' b b' hb ρ M le
  specialize room (M + 1)⁻¹ (by positivity) (M + 1) (by positivity)
  filter_upwards [room hb, room order, order] with ⟨ε, δ⟩ hb ⟨_, negligible⟩ ⟨pos, _⟩
  obtain ⟨C, hC⟩ := exists_le_weight hb
  refine isBigO_top.2 ⟨C * exp ε, fun j ↦ ?_⟩
  by_cases zero : b' j = 0
  · rw [zero, norm_zero]
    positivity
  obtain ⟨eq, pole, degree⟩ := le j zero
  have weight_le :
      weight s ((M + 1 : ℝ)⁻¹ * ε, (M + 1) * δ) (ρ j) ≤ exp ε * weight s' (ε, δ) j := by
    rify at pole degree
    rw [← exp_add, exp_le_exp]
    nlinarith [mul_inv_cancel_left₀ M.cast_add_one_ne_zero ε]
  grw [eq, hC, weight_le, mul_assoc, ← le_norm_self]

theorem kothe_absorb {f b' : ι → 𝕜} (n : ι → ℕ) (hb : b ∈ kothe 𝕜 l fun i ↦ s i + (0, n i))
    (hf : ∀ᶠ r in l, f =O[⊤] (exp r.2 ^ n ·)) (eq : ∀ i, f i * b i = b' i) :
    b' ∈ kothe 𝕜 l s := by
  filter_upwards [hf, hb] with r hf hb
  refine (hf.mul hb).congr eq fun i ↦ ?_
  simp [← exp_nat_mul, ← exp_add]
  ring

instance instNeBotProdCurry_motives {l : Filter ι} [l.NeBot] : (l.curry l).NeBot := by
  simp [← frequently_true_iff_neBot, frequently_curry_iff]

abbrev radii : Filter (ℝ × ℝ) := (𝓝[>] 0).curry (𝓝[>] 0)

theorem radii_room : ∀ t > 0, ∀ u > 0, Tendsto (fun r ↦ (t * r.1, u * r.2)) radii radii :=
  fun _ ht _ hu _ h ↦ (eventually_nhdsGT_zero_mul_left ht h).mono fun _ ↦
    eventually_nhdsGT_zero_mul_left hu

theorem radii_order : ∀ᶠ r in radii, 0 < r.2 ∧ r.2 ≤ r.1 :=
  eventually_mem_nhdsWithin.mono fun _ pos ↦ Ioc_mem_nhdsGT pos

theorem radii_le : radii ≤ 𝓝 0 := by
  grw [radii, curry_le_prod, ← nhdsWithin_prod_eq, nhdsWithin_le_nhds, Prod.mk_zero_zero]

variable (𝕜) in
abbrev robba : Spaces 𝕜 𝕜 := kothe 𝕜 radii

theorem mem_robba_of_norm_le {n : ι → ℕ} {ρ : 𝕜} (bound : ∀ i, ‖b i‖ ≤ ‖ρ‖ ^ n i) (lt : ‖ρ‖ < 1) :
    b ∈ robba 𝕜 fun i ↦ (0, n i) := by
  have near : ∀ᶠ r in radii, ‖ρ‖ < exp (-r.2) :=
    radii_le <| continuousAt_const.eventually_lt (by fun_prop) (by simpa)
  refine near.mono fun r lt_exp ↦ .of_norm_le fun i ↦ ?_
  grw [bound, lt_exp]
  simp [← exp_nat_mul, mul_comm]

variable [CompleteSpace 𝕜] {u : ℕ × ℕ} {t : 𝕜}

theorem convergesAt_kothe [l.NeBot] (inside : ∀ᶠ r in l, ‖t‖ * weight id r u < 1) :
    (kothe 𝕜 l).ConvergesAt u t where
  tsum_mem {_ s} b hb := by
    refine (eventually_and.1 ?_).imp_left eventually_const.1
    filter_upwards [inside, hb] with r lt hb
    obtain ⟨C, hb⟩ := isBigO_top.1 hb
    have le j n : ‖t ^ n • b (j, n)‖ ≤ C * (‖t‖ * weight id r u) ^ n * weight s r j := by
      grw [norm_smul, hb]
      simp [mul_pow, div_pow, ← exp_nat_mul, exp_sub, exp_add, mul_add, mul_left_comm, field]
    have geometric := (hasSum_geometric_of_lt_one (by positivity) lt).mul_left C
    constructor
    ·
      exact fun j ↦ (geometric.mul_right _).summable.of_norm_bounded (le j)
    ·
      exact .of_const_mul_right <| .of_norm_le fun j ↦
        tsum_of_norm_bounded (geometric.mul_right _) (le j)

theorem convergesAt_robba_of_le (le : ‖t‖ ≤ 1) : (robba 𝕜).ConvergesAt (0, 1) t :=
  convergesAt_kothe <| radii_order.mono fun _ order ↦ by
    grw [le]
    simp [order]

theorem convergesAt_robba_of_lt (lt : ‖t‖ < 1) : (robba 𝕜).ConvergesAt u t :=
  convergesAt_kothe <| radii_le <|
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simp [weight, lt])

end Weil
