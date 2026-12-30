import Gln.Reciprocity.FontaineMazur.DeRham.SmallLoss.NonpositiveWeights
import Gln.Reciprocity.FontaineMazur.Fibres.Mismatch

noncomputable section

open Real Set MetricLattice RealFiltration
open scoped BigOperators NNReal

namespace FontaineMazurTheory.DeRham.NoLoss

open Cover Fibres

section

variable {Λ : DepthSpace} {W : Bundle Λ} {K : Type} {b M M' ε x₀ x : ℝ} {z : Marking K W}

def lowered (M : ℝ) (z : Marking K W) : Marking K W :=
  fun u κ => (z u κ).translate (if -log M ≤ u ∧ u ≤ 0 then -M else 0)

variable (h : HasSize b M z)
include h

theorem lowered_eq_zero (u : ℝ) (hu : u ∉ Icc (-log M) 0) : lowered M z u = 0 := funext fun κ => by
  rw [lowered, if_neg (mem_Icc.not.1 hu), h.eq_zero u hu]; exact RealFiltration.translate_zero _

theorem lowered_nonpos (u : ℝ) (κ : K) : lowered M z u κ ≤ const 0 := by
  by_cases hu : u ∈ Icc (-log M) 0
  · rw [lowered, if_pos (mem_Icc.1 hu), translate_neg_le_iff, const_zero]; exact (h.isBounded u κ).2
  · rw [lowered_eq_zero h u hu, const_zero]; rfl

theorem hasSize_lowered (hb : 0 < b) (hM : 2 ≤ M) (le : 2 * M ≤ M') : HasSize b M' (lowered M z) where
  eq_zero u hu := lowered_eq_zero h u fun m =>
    hu ⟨le_trans (neg_le_neg (log_le_log (by linarith) (by linarith))) m.1, m.2⟩
  isBounded u κ := isBounded_of_mem ⟨le_trans (by
    rw [RealFiltration.translate_translate]; exact const_le_const (by split_ifs <;> linarith))
      (translate_le_translate (h.isBounded u κ).1 le_rfl), lowered_nonpos h u κ⟩ (by linarith)
  htLE u κ := ((h.mono hb.le (by linarith) (by linarith : M ≤ M')).htLE u κ).translate _
  jumps := by
    obtain ⟨J, card, same⟩ := h.jumps
    refine ⟨insert 0 (insert (-log M) J), ?_, fun u v uv none => funext fun κ => ?_⟩
    · have : ((insert 0 (insert (-log M) J)).card : ℝ) ≤ J.card + 1 + 1 := by
        exact_mod_cast (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_insert_le _ _))
      linarith
    · simp only [Finset.forall_mem_insert] at none
      have e : (-log M ≤ u ∧ u ≤ 0) ↔ (-log M ≤ v ∧ v ≤ 0) := by
        have h1 := none.1; have h2 := none.2.1
        simp only [mem_Icc] at h1 h2
        clear none same; grind
      simp only [lowered, same u v uv none.2.2, e]

variable [Fintype K] [Group K] [IsSpace W] {P : PrimeDepths Λ} {bad : Finset ℕ} {law : ℕ → K → ℝ} (V : PlaceDepths P bad law)

theorem exists_eta_lowered (hb : 0 < b) (hM : 1 ≤ M) (spread : Spread ε x₀) (good : ∀ p ∈ bad, log p < x₀) (hx : x₀ ≤ x) :
    ∃ c, |c + M * log M| ≤ M * ε ∧ eta V b (lowered M z) x = fun κ => (eta V b z x κ).translate c := by
  have logM := log_nonneg hM
  refine ⟨(∑ p ∈ Primes.between (exp x) (exp (x + log M)), log p / p) * -M, ?_, funext fun κ => ?_⟩
  · have h1 := spread.sum_le hx (by linarith : x ≤ x + log M) fun p => Primes.mem_between_exp.1
    have h2 := spread.le_sum hx (by linarith : x ≤ x + log M) fun p hp a b => Primes.mem_between_exp.2 ⟨hp, a.le, b.le⟩
    rw [abs_le]; constructor <;> nlinarith
  · rw [eta_translate V hb (h.carries x) (carries_between (lowered_eq_zero h) (by simp) (by simp))
      (c := fun u _ => if -log M ≤ u ∧ u ≤ 0 then -M else 0) (fun _ _ => rfl),
      placeSum_eq V (h.carries x).prime fun p hp bad => by linarith [good p bad, (Primes.mem_between_exp.1 hp).2.1],
      Finset.sum_mul]
    refine congrArg _ (Finset.sum_congr rfl fun p hp => ?_)
    obtain ⟨-, a, b⟩ := Primes.mem_between_exp.1 hp
    rw [if_pos ⟨by linarith, by linarith⟩]

end

def HasCurves {Λ : DepthSpace} {W : Bundle Λ} {K : Type} [Group K] [SheetGroup K] [Fintype K] {P : PrimeDepths Λ}
    {law : FrobeniusLaw K} (V : Cover.Places P law) (γ : ℝ) (ϖ : Λ) (𝔡 : ℝ) (loss : (K → RealFiltration W.Sub) → ℝ) : Prop :=
  ∀ d > (0 : ℝ), ∃ (E B : Bundle Λ) (t : Tensor E W B) (S : (Pt K → ℝ) → E.Sub) (Q : Form K),
    IsCurve V Q d S ∧ Q.ConductorLE γ ∧ IsLoss t S d ϖ 𝔡 loss

theorem conductorLE_mono {K : Type} [Group K] [SheetGroup K] {Q : Form K} {γ γ' : ℝ} (h : Q.ConductorLE γ) (le : γ ≤ γ') :
    Q.ConductorLE γ' := fun {D x M A} hD hA hM lip => by
  have : 0 ≤ M := (hD.nonneg x).trans hM
  exact le_trans (by gcongr) (h hD hA hM lip)

theorem exists_loss_le (C : ℕ) : ∃ C' : ℕ, ∀ {Λ : DepthSpace} {W : Bundle Λ} [IsSpace W] {P : PrimeDepths Λ}
    {F : Type} [Field F] [NumberField F] [IsGalois ℚ F] {V : PlaceDepths P (Primes.ramified F) (Primes.law F)}
    {loss : (Gal(F/ℚ) → RealFiltration W.Sub) → ℝ} {b M γ γ' δ 𝔡 x : ℝ} {ℓ : ℕ} {z : Marking Gal(F/ℚ) W},
    HasFibres V W C γ → HasCurves V.toPlaces γ' (P ℓ) 𝔡 loss → ℓ.Prime → IsRegularLoss (M ^ 2) loss → 𝔡 ∈ Icc 0 (M ^ 2) →
    γ ≤ M ^ 2 → γ' ≤ M ^ 2 → (∀ p ∈ Primes.ramified F, (p : ℝ) ≤ M) → 0 < b → HasSize b M z → C' ≤ M →
    δ ∈ Icc (b * exp x / M) (b * exp x) → M ^ C' ≤ exp x →
    (∀ p : ℕ, p.Prime → p ∉ Primes.ramified F → log p ∈ Icc x (C' * x) →
      𝔼 κ, mismatch V p δ (eta V b z x κ) (fun g => eta V b z (x + log p) (g * κ)) ≤ δ * log p / M ^ C') →
    loss (δ.toNNReal • eta V b z x) ≤ δ ^ 2 / M := by
  obtain ⟨C₁, main⟩ := exists_loss_le_of_nonpos C
  obtain ⟨C₂, C₂0, spreads⟩ := exists_spread
  obtain ⟨C', hC'⟩ : ∃ C', C' = 3 * C₁ + ⌈C₂⌉₊ + 4000 := ⟨_, rfl⟩
  refine ⟨C', ?_⟩
  intro Λ W _ P F _ _ _ V loss b M γ γ' δ 𝔡 x ℓ z fibres curves hℓ regular h𝔡 hγ hγ' ramified hb sized large hδ far congruent
  have big {k : ℕ} (le : k ≤ C') : (k : ℝ) ≤ M := (Nat.cast_le.2 le).trans large
  have M40 : 40 ≤ M := by exact_mod_cast big (k := 40) (by omega)
  have M1 : 1 ≤ M := by linarith
  have M0 : 0 < M := by linarith
  have pow {i j : ℕ} (le : i ≤ j) : M ^ i ≤ M ^ j := pow_le_pow_right₀ M1 le
  have far' {k : ℕ} (le : k ≤ C') : M ^ k ≤ exp x := (pow le).trans far
  have x0 : 0 ≤ x := by simpa using far' (Nat.zero_le _)
  have δ0 : 0 < δ := lt_of_lt_of_le (by positivity) hδ.1
  have dim : W.dim = 1 := IsSpace.dim_eq
  obtain ⟨m, low, high⟩ : ∃ m : ℕ, M ^ 2 ≤ m ∧ m ≤ M ^ 3 :=
    ⟨⌈M ^ 2⌉₊, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le.trans (by nlinarith [sq_nonneg M])⟩
  have double : 2 * M ≤ m := by nlinarith
  have m0 : (0 : ℝ) < m := by linarith
  obtain ⟨E, B, t, S, Q, curve, conductor, isLoss⟩ := curves (m ^ 4) (by positivity)
  have spread : Spread (1 / M ^ 197) x := spreads (by positivity) <| le_trans (by
    rw [pow_mul, div_div_eq_mul_div, div_one, pow_succ' M 197]
    gcongr; exact (Nat.le_ceil _).trans (big (by omega))) (far' (k := 198 * 20) (by omega))
  have good (p) (hp : p ∈ Primes.ramified F) : log p < x := by
    have lt : M < exp x := lt_of_lt_of_le (by nlinarith) (far' (k := 2) (by omega))
    refine lt_of_le_of_lt ?_ ((log_lt_iff_lt_exp M0).2 lt)
    rcases p.eq_zero_or_pos with rfl | pos
    exacts [by simpa using log_nonneg M1, log_le_log (by exact_mod_cast pos) (ramified p hp)]
  obtain ⟨c, hc, ec⟩ := exists_eta_lowered sized V hb M1 spread good le_rfl
  have eδ : b * exp x / (b * exp x / δ) = δ := by field_simp
  have := main (Γ := b * exp x / δ) (x := x) (m := m) rfl fibres curve (conductorLE_mono conductor (hγ'.trans low)) hℓ isLoss
    (regular.mono low) ⟨h𝔡.1, h𝔡.2.trans low⟩ hb (hasSize_lowered sized hb (by linarith) double) (lowered_nonpos sized)
    ((big (by omega)).trans (by linarith)) (hγ.trans low)
    ⟨(one_le_div δ0).2 hδ.2, ((div_le_comm₀ M0 δ0).1 hδ.1).trans (by linarith)⟩
    (le_trans (by rw [pow_mul]; gcongr) (far' (k := 3 * C₁) (by omega))) fun p hp unramified range => by
      have logp := log_natCast_nonneg p
      obtain ⟨c', hc', ec'⟩ := exists_eta_lowered sized V hb M1 spread good (by linarith : x ≤ x + log p)
      have near : |c' - c| ≤ 2 * (M * (1 / M ^ 197)) := by
        rw [abs_le] at hc hc' ⊢; constructor <;> linarith [hc.1, hc.2, hc'.1, hc'.2]
      have one (κ) : mismatch V p δ ((eta V b z x κ).translate c) (fun g => (eta V b z (x + log p) (g * κ)).translate c') ≤
          mismatch V p δ (eta V b z x κ) (fun g => eta V b z (x + log p) (g * κ)) + δ * log p * (1 / M ^ 193) := by
        rw [← mismatch_translate V p _ _ δ0.le (-c)]
        simp only [RealFiltration.translate_translate, add_neg_cancel, RealFiltration.translate_zero, ← sub_eq_add_neg, sub_self]
        refine (mismatch_le_add V p (h' := eta V b z x κ) (y' := fun g => eta V b z (x + log p) (g * κ))
          (ε := 2 * (M * (1 / M ^ 197))) (R := 4 * M ^ 2 + 4 * M ^ 2) δ0.le (fun g => ?_) fun g => ?_).trans ?_
        · have mass : CompleteMetricLattice.mass W.Sub = 1 := dim
          rwa [dist_self, zero_add, dist_comm, dist_translate, mass, sqrt_one, mul_one]
        · exact (dist_triangle_right _ _ 0).trans
            (add_le_add (sized.norm_eta_le V dim hb M1 _ _) (sized.norm_eta_le V dim hb M1 _ _))
        · gcongr _ + _ * ?_
          have small : 1 / M ^ 197 ≤ M := (div_le_one_of_le₀ (one_le_pow₀ M1) (by positivity)).trans M1
          calc _ ≤ 2 * (M * (1 / M ^ 197)) * (2 * (4 * M ^ 2 + 4 * M ^ 2) + 2 * (M * M)) := by gcongr
            _ = 36 * (1 / M ^ 194) := by field_simp; ring
            _ ≤ M * (1 / M ^ 194) := by gcongr; linarith
            _ = _ := by field_simp
      rw [eδ, ec, ec']
      refine (Finset.expect_le_expect fun κ _ => one κ).trans ?_
      rw [Finset.expect_add_distrib, Fintype.expect_const]
      have h1 := congruent p hp unramified ⟨range.1, range.2.trans (by gcongr; omega)⟩
      have h2 : δ * log p / M ^ C' ≤ δ * log p / M ^ 193 := by gcongr _ / ?_; exact pow (by omega)
      calc _ ≤ 2 * (δ * log p / M ^ 193) := by rw [mul_one_div]; linarith
        _ ≤ M * (δ * log p / M ^ 193) := by gcongr; linarith
        _ = δ * log p / (M ^ 3) ^ 64 := by field_simp
        _ ≤ _ := by gcongr
  rw [eδ, ec, regular.smul_translate (isBounded_eta V sized hb M1 x)] at this
  exact this.trans (by gcongr; linarith)

end FontaineMazurTheory.DeRham.NoLoss
