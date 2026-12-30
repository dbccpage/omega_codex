import Gln.Reciprocity.FontaineMazur.Fibres.Barycentre
import Gln.Reciprocity.FontaineMazur.Fibres.PrimesInShortIntervals

noncomputable section

open Finset Real RealFiltration
open scoped BigOperators NNReal

namespace FontaineMazurTheory.Fibres

open Primes

variable {Λ : DepthSpace} {K : Type} {W : Bundle Λ} {s : Finset ℕ} {b M x x' x₀ ε r : ℝ}
  {z z' : Marking K W}

theorem carries_between {u v l r : ℝ} (zero : ∀ t ∉ Set.Icc l r, z t = 0) (hu : u ≤ x - r)
    (hv : x - l ≤ v) : Carries (between (exp u) (exp v)) z x where
  prime _ hp := (mem_between.1 hp).1
  mem p hp ne := by
    have := not_imp_comm.1 (zero _) ne
    exact mem_between_exp.2 ⟨hp, by linarith [this.2], by linarith [this.1]⟩

theorem norm_le_of_isBounded (dim : W.dim = 1) {y : RealFiltration W.Sub} (h : y.IsBounded M) (hM : 0 ≤ M) :
    ‖y‖ ≤ M := by
  have e : CompleteMetricLattice.mass W.Sub = 1 := dim
  simpa [e] using IsBounded.norm_le h hM

namespace HasSize

variable (h : HasSize b M z)
include h

theorem nonneg : 0 ≤ M := by
  obtain ⟨J, card, -⟩ := h.jumps
  exact (Nat.cast_nonneg _).trans card

theorem mono {M' : ℝ} (hb : 0 ≤ b) (pos : 0 < M) (le : M ≤ M') : HasSize b M' z where
  eq_zero u hu := h.eq_zero u fun m => hu ⟨(neg_le_neg (log_le_log pos le)).trans m.1, m.2⟩
  isBounded u κ := (h.isBounded u κ).mono le
  htLE u κ := (h.htLE u κ).mono (by gcongr)
  jumps := h.jumps.imp fun _ hJ => ⟨hJ.1.trans le, hJ.2⟩

theorem carries (x : ℝ) : Carries (between (exp x) (exp (x + log M))) z x :=
  carries_between h.eq_zero (by simp) (by simp)

theorem norm_le (dim : W.dim = 1) (u : ℝ) (κ : K) : ‖z u κ‖ ≤ M :=
  norm_le_of_isBounded dim (h.isBounded u κ) h.nonneg

theorem exists_jumps : ∃ J : Finset ℝ, (#J : ℝ) ≤ M ∧ ∀ u v, (∀ t ∈ J, |u - v| < |u - t|) → z u = z v := by
  obtain ⟨J, card, eq⟩ := h.jumps
  refine ⟨J, card, fun u v far => ?_⟩
  have out : ∀ t ∈ J, t ∉ Set.uIcc v u := fun t ht m => (far t ht).not_ge (Set.abs_sub_right_of_mem_uIcc m)
  rcases le_total u v with le | le
  · exact eq u v le fun t ht m => out t ht (Set.Icc_subset_uIcc' m)
  · exact (eq v u le fun t ht m => out t ht (Set.Icc_subset_uIcc m)).symm

end HasSize

variable [Fintype K] [Group K] {P : PrimeDepths Λ} {bad : Finset ℕ} {law : ℕ → K → ℝ}
  (V : PlaceDepths P bad law)

omit [Group K] in
theorem placeSum_le_mul {F : ℕ → K → ℝ} {w : ℝ} (h : ∀ p g, F p g ≤ M) (hM : 0 ≤ M)
    (weight : ∑ p ∈ s, log p / p ≤ w) : placeSum V s F ≤ w * M := by
  refine (placeSum_le V (f := fun _ => M) (fun p _ => h p) fun _ _ => hM).trans ?_
  rw [← sum_mul]
  gcongr

variable [W.IsNeutral]

theorem dist_eta_le_of_eq (spread : Spread ε x₀) (hb : 0 < b) (h : Carries s z x) (h' : Carries s z' x)
    (far : ∀ p ∈ s, x₀ ≤ log p) (norm : ∀ u κ, ‖z u κ‖ ≤ M) (norm' : ∀ u κ, ‖z' u κ‖ ≤ M)
    {J : Finset ℝ} (hr : 0 ≤ r) (eq : ∀ u, (∀ t ∈ J, r < |u - t|) → z u = z' u) (κ : K) :
    dist (eta V b z x κ) (eta V b z' x κ) ≤ #J * (2 * r + ε) * (2 * M) := by
  classical
  have hM : 0 ≤ M := (EuclideanCone.norm_nonneg _).trans (norm 0 κ)
  refine (dist_eta_le V hb h h' κ).trans ((placeSum_le V
    (f := fun p => if ∃ t ∈ J, |x - log p - t| ≤ r then 2 * M else 0) (fun p _ g => ?_)
    fun _ _ => by positivity).trans ?_)
  · split_ifs with near
    · exact (dist_triangle_right _ _ 0).trans ((add_le_add (norm _ _) (norm' _ _)).trans (by linarith))
    · rw [eq _ (by simpa using near), dist_self]
  · simp only [mul_ite, mul_zero, ← sum_filter, ← sum_mul]
    gcongr ?_ * _
    exact spread.sum_near_le hr fun p hp =>
      ⟨h.prime p (mem_filter.1 hp).1, far p (mem_filter.1 hp).1, (mem_filter.1 hp).2⟩

namespace HasSize

variable (h : HasSize b M z) (dim : W.dim = 1) (hb : 0 < b) (hM : 1 ≤ M)
include h dim hM

omit [W.IsNeutral] in
theorem placeSum_norm_le (x : ℝ) (κ : K) :
    placeSum V (between (exp x) (exp (x + log M))) (fun p g => ‖z (x - log p) (g⁻¹ * κ)‖) ≤ 4 * M ^ 2 := by
  refine (placeSum_le_mul V (fun _ _ => h.norm_le dim _ _) h.nonneg
    (sum_weight_le (log_nonneg hM) fun p => mem_between_exp.1)).trans ?_
  nlinarith [log_le_sub_one_of_pos (one_pos.trans_le hM)]

include hb

theorem norm_eta_le (x : ℝ) (κ : K) : ‖eta V b z x κ‖ ≤ 4 * M ^ 2 :=
  (Fibres.norm_eta_le V hb (h.carries x) κ).trans (h.placeSum_norm_le V dim hM x κ)

theorem htLE_eta (x : ℝ) (κ : K) : HtLE (eta V b z x κ) (4 * M ^ 4 * (b * exp x)) := by
  refine (Fibres.htLE_eta V hb (h.carries x) κ).mono ?_
  calc _ ≤ b * exp x * (4 * M ^ 2) ^ 2 / 4 := by
        gcongr
        exacts [placeSum_nonneg V fun _ _ _ => EuclideanCone.norm_nonneg _, h.placeSum_norm_le V dim hM x κ]
    _ = _ := by ring

theorem dist_eta_le (spread : Spread r x₀) (hr : r ≤ 1) (hx : x₀ ≤ x) (hx' : x₀ ≤ x') (near : |x' - x| ≤ r)
    (κ : K) : dist (eta V b z x' κ) (eta V b z x κ) ≤ 14 * M ^ 2 * r := by
  wlog le : x ≤ x' generalizing x x'
  · rw [dist_comm]
    exact this hx' hx (by rwa [abs_sub_comm]) (le_of_not_ge le)
  obtain ⟨t, ht, rfl⟩ := exists_nonneg_add_of_le le
  rw [add_sub_cancel_left] at near
  have tr := le_of_abs_le near
  have r0 := spread.nonneg
  have l := log_nonneg hM
  obtain ⟨J, card, eq⟩ := h.exists_jumps
  have c : Carries (between (exp x) (exp (x + t + log M))) z x :=
    carries_between h.eq_zero (by simp) (by linarith)
  have c' : Carries (between (exp x) (exp (x + t + log M))) (fun u => z (u + t)) x :=
    carries_between (l := -log M - t) (r := -t)
      (fun u hu => h.eq_zero _ fun m => hu ⟨by linarith [m.1], by linarith [m.2]⟩) (by linarith) (by linarith)
  have h₁ := dist_eta_le_of_eq V spread hb c c' (fun p hp => hx.trans (mem_between_exp.1 hp).2.1)
    (h.norm_le dim) (fun _ => h.norm_le dim _) r0
    (fun u far => eq _ _ fun a ha => lt_of_le_of_lt (by simpa using near) (far a ha)) κ
  have h₂ : dist (eta V (b * exp t) (fun u => z (u + t)) x κ) (eta V b (fun u => z (u + t)) x κ) ≤
      2 * (2 * r) * (2 * M * M) := by
    refine (dist_eta_scale_le V hb c' (exp_pos t) κ).trans ?_
    gcongr 2 * ?_ * ?_
    · exact placeSum_nonneg V fun _ _ _ => EuclideanCone.norm_nonneg _
    · linarith [abs_exp_sub_one_le (near.trans hr)]
    · refine placeSum_le_mul V (fun _ _ => h.norm_le dim _ _) h.nonneg
        ((spread.sum_le hx (by linarith) fun p => mem_between_exp.1).trans ?_)
      linarith [log_le_sub_one_of_pos (one_pos.trans_le hM)]
  have h₃ : #J * (2 * r + r) * (2 * M) ≤ M * (2 * r + r) * (2 * M) := by gcongr
  rw [eta_add]
  exact (dist_triangle_right _ _ (eta V b (fun u => z (u + t)) x κ)).trans (by linarith)

end HasSize

end FontaineMazurTheory.Fibres
