import Gln.Reciprocity.FontaineMazur.Heights.Sizes.Residue
import Gln.Reciprocity.FontaineMazur.Heights.Sizes.Chains

open Finset Filter Topology NumberField Discrete CatZeroCone EuclideanCone ModP FiltrationCone
open scoped NNReal RealInnerProductSpace Matrix
noncomputable section
namespace FontaineMazurTheory.Heights

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F} {ι κ Γ Δ : Type} [Fintype ι]
  [Fintype κ] [Finite Γ] [Nonempty Γ] [Finite Δ] [Nonempty Δ]

section
variable {p E r : ℕ} [hp : Fact p.Prime] (unramified : ¬(p : ℤ) ∣ discr F) {t Λ : ℝ} {C : ℝ≥0} (ht : 0 < t)
  (short : C ≤ p * t) (hr : r ≤ E) (h : 0 < Λ) {a : ι → DigitProfile} {m n e len : ι → ℕ}
  (inside : ∀ i, (a i).IsSupportedIn r t C) (le : ∀ i, a i ≤ 1) (fits : ∀ i, Fits (m i) (a i))
  (room : ∀ i, p ^ e i * 2 ^ m i ≤ p * 2 ^ n i) (long : ∀ i, E ≤ e i * len i)
include unramified ht short hr h inside le fits room long

theorem cost_penalisedHeight_chains_le :
    cost Λ (boxPoint X (fun k : Σ i, Fin (len i) => a k.1) (m ·.1)) +
        Real.log p * ((E - r) * ∑ i, lebesgueWeight (a i)) ≤
      cost (2 * Λ) (boxPoint X (fun k : Σ i, Fin (len i) => a k.1) (n ·.1)) +
        Fintype.card (Σ i, Fin (len i)) * (64 * Λ * (2 + 3 * p)) +
        Fintype.card ι * (3 * (E * Real.log p) ^ 3 * C ^ 2 / Λ) := by
  classical
  obtain ⟨T, R, ψ, det, hT, hR, residue, small⟩ := exists_chains (len := len) (P := p ^ E)
    (fun i => pow_pos hp.out.pos (e i)) fun i => by rw [← pow_mul]; exact pow_dvd_pow p (long i)
  have graded (j k) (ne : T j k ≠ 0) : a j.1 ≤ a k.1 := (congrArg a (hT j k ne)).le
  have full := (full_box (X := X) fun k : Σ i, Fin (len i) => fits k.1).mulVec det graded
  have h₁ := cost_penalisedHeight_add_residue unramified ht short hr h.le (Λ' := Λ / 3) (by positivity) inside full R
    (fun i k ne => (congrArg a (hR i k ne)).le) ψ fun _ => residue _
  have h₂ := (full.add_fresh ψ).cost_penalisedHeight_le_box (Λ := Λ + Λ / 3) (n := (n ·.1)) (c := 1) (b := 3 * p) (by positivity)
    (fun k => by simpa using le k.1)
    (fun d k => (small _ _ k (2 ^ m k.1) (one_le_pow₀ one_le_two) fun j => d.1.abs_val_le _).trans
      (by norm_cast; linarith [room k.1])) one_half_pos
  rw [zeta_mulVec det graded] at h₁
  rw [show (1 + 1 / 2) * (Λ + Λ / 3) = 2 * Λ by ring] at h₂
  refine h₁.trans ((add_le_add h₂ le_rfl).trans_eq ?_)
  push_cast
  ring

theorem cost_penalisedHeight_lower_sizes_le (hE : 0 < E) (hn : ∀ i, m i ≤ n i) :
    cost Λ (boxPoint X a m) + ∑ i, Real.log p * ((E - r) / len i) * lebesgueWeight (a i) ≤
      cost (2 * Λ) (boxPoint X a n) +
        Fintype.card ι * (64 * Λ * (2 + 3 * p) + 3 * (E * Real.log p) ^ 3 * C ^ 2 / Λ) := by
  have pos (i) : 0 < len i := Nat.pos_of_mul_pos_left (hE.trans_le (long i))
  obtain ⟨M, hM, dvd⟩ : ∃ M, 0 < M ∧ ∀ i, len i ∣ M :=
    ⟨∏ i, len i, prod_pos fun i _ => pos i, fun i => dvd_prod_of_mem _ (mem_univ i)⟩
  choose c hc using dvd
  have key := cost_penalisedHeight_chains_le (X := X) (ι := Σ i, Fin (c i)) unramified ht short hr h (inside ·.1) (le ·.1)
    (fits ·.1) (room ·.1) (long ·.1)
  let f : (Σ s : Σ i, Fin (c i), Fin (len s.1)) ≃ Fin M × ι :=
    (Equiv.sigmaAssoc fun i (_ : Fin (c i)) => Fin (len i)).trans
      ((Equiv.sigmaEquivProdOfEquiv fun i => Fintype.equivFinOfCardEq (by simp [hc i, mul_comm])).trans (.prodComm ..))
  have copies {Λ : ℝ} (h : 0 ≤ Λ) {n : ι → ℕ} (fits : ∀ i, Fits (n i) (a i)) :
      cost Λ (boxPoint X (fun k : Σ s : Σ i, Fin (c i), Fin (len s.1) => a k.1.1) (n ·.1.1)) =
        Fintype.card (Fin M) * cost Λ (boxPoint X a n) :=
    Eq.trans rfl ((cost_penalisedHeight_box_equiv (X := X) h f).trans (cost_penalisedHeight_box_repeat h fits))
  rw [copies h.le fits, copies (by positivity) fun i => (fits i).enlarge (hn i), Fintype.card_congr f] at key
  have count : (Fintype.card (Σ i, Fin (c i)) : ℝ) ≤ Fintype.card ι * M := by
    norm_cast
    simpa using sum_le_sum (s := univ) fun i _ => (Nat.le_mul_of_pos_left (c i) (pos i)).trans (hc i).ge
  have gain : Real.log p * ((E - r) * ∑ s : Σ i, Fin (c i), lebesgueWeight (a s.1)) =
      M * ∑ i, Real.log p * ((E - r) / len i) * lebesgueWeight (a i) := by
    simp only [Fintype.sum_sigma, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have := pos i
    rw [hc i, Nat.cast_mul]
    field_simp
  rw [gain, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at key
  refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 hM)
  linarith [mul_le_mul_of_nonneg_right count (show 0 ≤ 3 * (E * Real.log p) ^ 3 * C ^ 2 / Λ by positivity)]

end

variable (X) in
theorem excess_lower (C : ℝ) {δ : ℝ} (pos : 0 < δ) : ∀ᶠ L : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
    ∀ Λ ∈ Set.Icc (Real.exp (δ * L)) (Real.exp L), ∀ (κ : Type) [Fintype κ] (a : κ → ℝ → ℕ) (m n : κ → ℕ),
    (∀ k, IsCount (C * N) (Real.exp (-L)) C (a k) ∧ Fits (m k) (digits (a k)) ∧ m k ≤ n k ∧ n k ≤ L ^ 2 * N) →
    excess X (Λ * N) a m ≤ excess X (2 * Λ * N) a n + Fintype.card κ * N ^ 2 / L := by
  have nat := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_ge_atTop 4, nat.eventually_ge_atTop C, eventually_ge_atTop (discr F).natAbs,
    nat.eventually ((isLittleO_pow_exp_pos_mul_atTop 36 pos).const_mul_left (3 ^ 11)).eventuallyLE]
    with L hL hC hF grow
  obtain ⟨p, prime, large, short, log⟩ := exists_prime_above_exp hL
  have := Fact.mk prime
  filter_upwards [eventually_gt_atTop 0, nat.eventually_ge_atTop (192 * L * Real.exp L * (2 + 3 * p))]
    with N hN late Λ ⟨lower, upper⟩ κ _ a m n H
  have L₁ : (1 : ℝ) ≤ L := by norm_cast; omega
  have N₁ : (1 : ℝ) ≤ N := mod_cast hN
  have hΛ : 0 < Λ := (Real.exp_pos _).trans_le lower
  have count (k) : IsCount (L * N : ℕ) (Real.exp (-L)) L (a k) :=
    ⟨(H k).1.measurable, fun μ => ((H k).1.le μ).trans (by push_cast; gcongr),
      fun μ ne => ((H k).1.support μ ne).imp_right (·.trans hC)⟩
  have hE : 0 < 27 * L ^ 9 * N := by positivity
  have hr : L * N ≤ 27 * L ^ 9 * N := Nat.mul_le_mul_right _ ((Nat.le_self_pow (n := 9) (by simp) L).trans (by omega))
  choose e len room long gain using fun k => exists_chain_length (d := n k - m k) (B := 3 * L ^ 2 * N)
    prime.two_le hE hr (by
      have h₁ : L * N ≤ L ^ 2 * N := Nat.mul_le_mul_right _ (Nat.le_self_pow two_ne_zero L)
      have h₂ : 0 < L * N := by positivity
      norm_cast
      linarith [(H k).2.2.2, Nat.sub_le (n k) (m k)])
  have key := cost_penalisedHeight_lower_sizes_le (X := X) (C := L) (Λ := Λ * N) (a := fun k => digits (a k)) (n := n)
    (not_dvd_discr_of_lt (by rw [Int.abs_eq_natAbs]; omega)) (Real.exp_pos _) short hr (by positivity)
    (fun k => (count k).isSupportedIn.mono (Nat.floor_natCast _).le le_rfl le_rfl) (fun _ => digits_le_one _)
    (fun k => (H k).2.1)
    (fun k => (Nat.mul_le_mul_right _ (room k)).trans (by rw [mul_assoc, pow_sub_mul_pow _ (H k).2.2.1])) long hE
    fun k => (H k).2.2.1
  simp only [fun k => (count k).lebesgueWeight_eq (Real.exp_pos _), ← mul_assoc 2 Λ] at key
  push_cast at key gain
  have carry : 64 * (Λ * N) * (2 + 3 * p) ≤ N ^ 2 / L / 3 := by
    calc _ = N * (192 * L * Λ * (2 + 3 * p)) / L / 3 := by field_simp; ring
      _ ≤ _ := by grw [upper, late, sq]
  have loss : 3 * (27 * L ^ 9 * N * Real.log p) ^ 3 * L ^ 2 / (Λ * N) ≤ N ^ 2 / L / 3 := by
    have : 3 ^ 11 * L ^ 36 ≤ Λ := le_trans (by simpa using grow) lower
    calc _ ≤ 3 * (27 * L ^ 9 * N * (L ^ 2 : ℝ)) ^ 3 * L ^ 2 / (3 ^ 11 * L ^ 36 * N) := by gcongr
      _ = _ := by field_simp; ring
  have each (k) : (n k * Real.log 2 - deg (a k ·)) * wt (a k ·) ≤ (m k * Real.log 2 - deg (a k ·)) * wt (a k ·) +
      Real.log p * ((27 * L ^ 9 * N - L * N) / len k) * wt (a k ·) + N ^ 2 / L / 3 := by
    obtain ⟨nonneg, le⟩ := (count k).wt_mem L.cast_nonneg
    have h₁ := mul_le_mul_of_nonneg_right (gain k) nonneg
    rw [Nat.cast_sub (H k).2.2.1] at h₁
    have h₂ : Real.log p * ((3 * L ^ 2 * N) ^ 2 / (27 * L ^ 9 * N)) * wt (a k ·) ≤ N ^ 2 / L / 3 := by
      calc _ ≤ (L ^ 2 : ℝ) * ((3 * L ^ 2 * N) ^ 2 / (27 * L ^ 9 * N)) * ((L * N : ℕ) * L) := by gcongr
        _ = _ := by push_cast; field_simp; ring
    linarith
  have sum := sum_le_sum (s := univ) fun k _ => each k
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at sum
  rw [excess, excess, mul_div_assoc]
  linarith [mul_le_mul_of_nonneg_left (add_le_add carry loss) (Nat.cast_nonneg (Fintype.card κ))]

end FontaineMazurTheory.Heights
