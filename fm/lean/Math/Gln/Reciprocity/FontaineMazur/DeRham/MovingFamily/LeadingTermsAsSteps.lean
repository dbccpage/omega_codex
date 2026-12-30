import Gln.Reciprocity.FontaineMazur.DeRham.MovingFamily.BoundedFibre
import Gln.Reciprocity.FontaineMazur.DeRham.MovingFamily.LeadingTerms

noncomputable section

open Real Set Filter MetricLattice RealFiltration Discrete
open scoped NNReal

namespace FontaineMazurTheory.DeRham.Moving

open Cover Fibres Registers

variable {Λ : DepthSpace} {P : PrimeDepths Λ} {G : Ground Λ} {E B : Bundle Λ} {w r : ℝ} {n : ℕ}

theorem lengthMod_steps_le {δ : Λ} (hδ : 0 ≤ δ) {s : ℝ} (hs : 0 < s) (x y : RealFiltration G.Sub) (a : ℝ) :
    lengthMod (s • δ) (x.step (a + s)) (y.step a) ≤ size δ * s ^ 2 + defect δ x y / s ^ 2 ∧
      lengthMod (s • δ) (y.step (a + s)) (x.step a) ≤ size δ * s ^ 2 + defect δ x y / s ^ 2 := by
  have h := lengthMod_step_add_le_defect hδ x y (a + s) (a + s) hs.le
  have := size_nonneg hδ
  have := defect_nonneg hδ x y
  have le : √(G.dim * size δ * (2 * defect δ x y)) ≤ size δ * s ^ 2 + defect δ x y / s ^ 2 := by
    have e : size δ * s ^ 2 * (defect δ x y / s ^ 2) = size δ * defect δ x y := by field_simp
    rw [sqrt_le_left (by positivity), G.dim_eq]
    nlinarith [sq_nonneg (size δ * s ^ 2), sq_nonneg (defect δ x y / s ^ 2)]
  rw [add_sub_cancel_right] at h
  constructor <;> linarith [lengthMod_nonneg (s • δ) (x.step (a + s)) (y.step a), lengthMod_nonneg (s • δ) (y.step (a + s)) (x.step a)]

variable [Registers G]

section

variable {K : Type} [Fintype K] [Group K] (ρ : K →* LocalPerm)

variable (K) in
def sheetAt (k : ℕ) : K := (Fintype.equivFin K).symm ⟨k % Fintype.card K, Nat.mod_lt _ Fintype.card_pos⟩

variable (G) in
def chain (S : (Pt K → ℝ) → E.Sub) (w r : ℝ) (n : ℕ) : Chain E G.toBundle where
  length := n * Fintype.card K
  condition k := S (((((k / Fintype.card K : ℕ) : ℝ) + 1) / n) • cell (Ico w (w + r)) (sheetAt K k))
  frame k := G.perm (ρ (sheetAt K k))⁻¹

variable {S : (Pt K → ℝ) → E.Sub}

theorem condition_chain (j : ℕ) {i : ℕ} (hi : i < Fintype.card K) : (chain G ρ S w r n).condition (j * Fintype.card K + i) =
    S (((j + 1 : ℝ) / n) • cell (Ico w (w + r)) (sheetAt K (j * Fintype.card K + i))) := by
  simp only [chain]
  rw [Nat.div_eq_of_lt_le (k := j) (by omega) (by linarith)]

variable [SheetGroup K] {law : FrobeniusLaw K} {V : Cover.Places P law} (h : IsPrecurve V 4 S)

include h

theorem before_chain (j : ℕ) : (chain G ρ S w r n).before (j * Fintype.card K) = S ((j / n : ℝ) • shell K w r) := by
  apply le_antisymm
  · obtain _ | j := j
    · simp [h.map_zero]
    rw [map_smul_shell h (by positivity)]
    refine Finset.le_inf fun κ _ => ?_
    have lt := (Fintype.equivFin K κ).2
    refine (Finset.inf_le (b := j * Fintype.card K + Fintype.equivFin K κ) (Finset.mem_range.2 (by linarith))).trans ?_
    rw [condition_chain ρ j lt]
    simp [sheetAt, Nat.mod_eq_of_lt lt]
  · rw [map_smul_shell h (by positivity)]
    refine Finset.le_inf fun k hk => (Finset.inf_le (Finset.mem_univ (sheetAt K k))).trans ?_
    have c := isDivisor_cell' w (w + r) (sheetAt K k)
    refine h.anti (c.smul (by positivity)) (c.smul (by positivity)) (smul_le_smul_of_nonneg_right ?_ c.nonneg)
    gcongr
    exact_mod_cast (Nat.div_lt_iff_lt_mul Fintype.card_pos).2 (Finset.mem_range.1 hk)

theorem before_length (hn : 0 < n) : (chain G ρ S w r n).before (chain G ρ S w r n).length = S (shell K w r) :=
  (before_chain ρ h n).trans (by simp [hn.ne'])

theorem rank_chain (hn : 0 < n) (hr : 0 ≤ r) (one : r ≤ 1) : (chain G ρ S w r n).rank = r / 4 := by
  have := h.val_of_admissible (isDivisor_shell w r) ⟨(Ico w (w + r)).indicator 1,
    (MeasureTheory.integrableOn_const (by simp)).integrable_indicator measurableSet_Ico,
    fun x => by simp [shell_eq, base, Set.indicator_apply], by simp [Weil.deg, hr]; linarith⟩
  rw [deg_shell w hr] at this
  rw [Chain.rank, before_length ρ h hn, h.dim_eq]; linarith

end

variable {F : Type} [Field F] [NumberField F] [IsGalois ℚ F] {V : PlaceDepths P (Primes.ramified F) (Primes.law F)}
  {S : (Pt Gal(F/ℚ) → ℝ) → E.Sub} {L : Pt Gal(F/ℚ) → ℝ} {ρ : Gal(F/ℚ) →* LocalPerm} {b δ s c : ℝ} {x h : RealFiltration G.Sub}

theorem steps_of_agree {p : ℕ} {y : RealFiltration G.Sub} (hs : 0 < s) (a : Agree V ρ p 1 δ (s ^ 4) h y) (c : ℝ) :
    ∑ g, lengthMod ((s * δ) • V p g) (y.step (c + s)) ((ρ g • h).step c) ≤ s * δ * log p * (2 * s) ∧
      val (h.step (c + s)) - val (y.step c) ≤ 2 * s := by
  have sum : ∑ g, (size (δ • V p g) * s ^ 2 + defect (δ • V p g) y (ρ g • h) / s ^ 2) ≤ s * δ * log p * (2 * s) := by
    have := a.sum_defect_le
    simp only [pow_one] at this
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div, sum_size_smul V a.prime a.good]
    grw [this]; apply le_of_eq; field_simp; ring
  have steps g := lengthMod_steps_le (a.nonneg g) hs y (ρ g • h) c
  simp only [smul_smul] at steps
  refine ⟨(Finset.sum_le_sum fun g _ => (steps g).1).trans sum, le_of_mul_le_mul_left (le_trans ?_ sum) (by nlinarith [a.size_pos])⟩
  rw [← sum_size_smul V a.prime a.good, Finset.sum_mul]
  refine Finset.sum_le_sum fun g _ => le_trans ?_ ((le_lengthMod (smul_nonneg (mul_pos hs a.pos).le (V.nonneg p g)) ..).trans (steps g).2)
  rw [step_perm, Embedding.val_sub]

theorem IsFibre.misfit_le (fibre : IsFibre ρ V b w r δ (s ^ 4) x h) (curve : IsWeakCurve V.toPlaces 4 S)
    (t : Tensor E G.toBundle B) (hb : 0 < b) (hr : 0 < r) (rs : r ≤ s) (one : r ≤ 1) (low : w + r ≤ log b - 1) (hn : 0 < n)
    (depth : exp (w + r) / n ≤ s * δ) (hL : IsDivisor L) (below : ∀ x, w ≤ x.u → L x = 0) (level : deg L = 3 + c + s) :
    (chain G ρ S w r n).leadingTermDistance t (behind t S L (log b) (marks ρ x)) (h.step c) ≤ r / 4 * (10 * s + jump h (3 * s) c) := by
  have hs := hr.trans_le rs
  have n₀ : (0 : ℝ) < n := mod_cast hn
  have rank := le_relVal_shell curve t hb (marks_mem ρ x) hr low hL below (τ := val (h.step (c + 3 * s)) - 2 * s) <| by
    have far : Tendsto (fun p : ℕ => log p + (w - log b)) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    refine far.frequently ((Nat.frequently_atTop_iff_infinite.2 Nat.infinite_setOf_prime).mp ((far.eventually fibre).mono
      fun p a prime => ?_))
    have := (steps_of_agree hs (a p prime ⟨by linarith, by linarith⟩) (c + 2 * s)).2
    rw [step_translate, show c + 2 * s + s = c + 3 * s by ring] at this
    exact le_trans (by linarith) (val_mono (antitone_step _ (show _ ≤ c + 2 * s - 1 by linarith)))
  have blocks j (hj : j ≤ n) : ∑ k ∈ Finset.range (j * Fintype.card Gal(F/ℚ)),
      relVal ((chain G ρ S w r n).lead t (behind t S L (log b) (marks ρ x)) k) ((chain G ρ S w r n).conditionStepSubspace t (h.step c) k) ≤
        j / n * (s * r) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have e : (j / n : ℝ) + ((n : ℝ≥0)⁻¹ : ℝ≥0) = (j + 1) / n := by push_cast; ring
      have slab := relVal_slab_le curve t hb (marks_mem ρ x) hr low hL below (σ := j / n) (θ := (n : ℝ≥0)⁻¹) (δ := s * δ)
        (ε := 2 * s) (fun κ => (G.perm (ρ κ)⁻¹).sub (h.step c)) (by positivity) (by positivity)
        (by rw [e, div_le_one n₀]; exact_mod_cast hj) one (by positivity) (by push_cast; rwa [inv_mul_eq_div])
        (fibre.mono fun v a p prime mem => by
          simpa only [step_translate, step_perm, map_inv, inv_inv, show c + s - 1 = deg L - 4 by linarith] using
            (steps_of_agree hs (a p prime mem) c).1)
      rw [e, ← before_chain (G := G) ρ curve.toIsPrecurve, ← le_div_iff₀' (by norm_num)] at slab
      rw [Nat.succ_mul, Finset.sum_range_add]
      refine (add_le_add (ih (by omega)) (le_trans (Chain.sum_relVal_lead_le _ _ _ _ _ _ _ fun i hi => ?_) slab)).trans_eq
        (by push_cast; ring)
      rw [condition_chain ρ j hi]
      exact Finset.inf_le (Finset.mem_univ (sheetAt _ _))
  have := blocks n le_rfl
  rw [div_self n₀.ne'] at this
  rw [Chain.leadingTermDistance_eq, before_length ρ curve.toIsPrecurve hn, rank_chain ρ curve.toIsPrecurve hn hr.le one, jump,
    show (chain G ρ S w r n).length = n * Fintype.card Gal(F/ℚ) from rfl]
  linarith

end FontaineMazurTheory.DeRham.Moving
