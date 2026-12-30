import Gln.Reciprocity.FontaineMazur.Traces.Pairing

noncomputable section

open Finset Filter Real CatZeroCone EuclideanCone
open scoped NNReal RealInnerProductSpace BigOperators

namespace FontaineMazurTheory.Traces

variable {Ω Ω' : Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] {s t : Finset ℕ}
  {w b X B c : ℝ}

namespace Model

variable (M : Model) {f g : ∀ p, M.Place p → ℝ}

theorem integral_add (s) (f g : ∀ p, M.Place p → ℝ) :
    M.integral s (fun p v => f p v + g p v) = M.integral s f + M.integral s g := by
  simp only [integral, expect_add_distrib, mul_add, sum_add_distrib]

theorem integral_sub (s) (f g : ∀ p, M.Place p → ℝ) :
    M.integral s (fun p v => f p v - g p v) = M.integral s f - M.integral s g := by
  simp only [integral, expect_sub_distrib, mul_sub, sum_sub_distrib]

theorem integral_const_mul (s) (a : ℝ) (f : ∀ p, M.Place p → ℝ) :
    M.integral s (fun p v => a * f p v) = a * M.integral s f := by
  simp only [integral, ← mul_expect, mul_sum, mul_left_comm a]

theorem integral_mul_const (s) (f : ∀ p, M.Place p → ℝ) (a : ℝ) :
    M.integral s (fun p v => f p v * a) = M.integral s f * a := by
  simp only [mul_comm _ a, integral_const_mul]

theorem integral_neg (s) (f : ∀ p, M.Place p → ℝ) :
    M.integral s (fun p v => -f p v) = -M.integral s f := by
  simpa using M.integral_const_mul s (-1) f

theorem integral_of_primes (s) (f : ℕ → ℝ) :
    M.integral s (fun p _ => f p) = ∑ p ∈ s, log p / p * f p := by simp [integral]

@[simp] theorem integral_const (s) (a : ℝ) : M.integral s (fun _ _ => a) = weight s * a := by
  rw [integral_of_primes, weight, sum_mul]

theorem integral_sum {ι : Type} (s) (t : Finset ι) (f : ι → ∀ p, M.Place p → ℝ) :
    M.integral s (fun p v => ∑ i ∈ t, f i p v) = ∑ i ∈ t, M.integral s (f i) := by
  simp only [integral, expect_sum_comm, mul_sum]
  exact sum_comm

theorem integral_mono_mean (h : ∀ p ∈ s, 𝔼 v, f p v ≤ 𝔼 v, g p v) :
    M.integral s f ≤ M.integral s g :=
  sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (h p hp) (by positivity)

@[gcongr] theorem integral_mono (h : ∀ p ∈ s, ∀ v, f p v ≤ g p v) :
    M.integral s f ≤ M.integral s g :=
  M.integral_mono_mean fun p hp => expect_le_expect fun v _ => h p hp v

theorem integral_congr (h : ∀ p ∈ s, ∀ v, f p v = g p v) : M.integral s f = M.integral s g :=
  (M.integral_mono fun p hp v => (h p hp v).le).antisymm (M.integral_mono fun p hp v => (h p hp v).ge)

theorem integral_le (h : ∀ p ∈ s, ∀ v, f p v ≤ c) : M.integral s f ≤ weight s * c :=
  (M.integral_mono h).trans_eq (M.integral_const s c)

theorem le_integral (h : ∀ p ∈ s, ∀ v, c ≤ f p v) : weight s * c ≤ M.integral s f :=
  (M.integral_const s c).ge.trans (M.integral_mono h)

theorem integral_nonneg (h : ∀ p ∈ s, ∀ v, 0 ≤ f p v) : 0 ≤ M.integral s f := by
  simpa using M.le_integral h

theorem integral_le_add (t : Finset ℕ) (hc : 0 ≤ c) (h : ∀ p ∈ s, p ∉ t → 𝔼 v, f p v ≤ 𝔼 v, g p v)
    (h' : ∀ p ∈ s, p ∈ t → 𝔼 v, f p v ≤ 𝔼 v, g p v + c) :
    M.integral s f ≤ M.integral s g + weight t * c := by
  refine (M.integral_mono_mean (g := fun p v => g p v + if p ∈ t then c else 0) fun p hp => ?_).trans ?_
  · by_cases mem : p ∈ t
    · simpa [mem, expect_add_distrib] using h' p hp mem
    · simpa [mem] using h p hp mem
  · rw [integral_add, integral_of_primes, weight, sum_mul, add_le_add_iff_left]
    simp only [mul_ite, mul_zero, sum_ite_mem]
    exact sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ => by positivity

def gain (s : Finset ℕ) (B : ℝ) (z : ∀ p, M.Place p → M.Point Ω) (y : M.Point Ω) : ℝ :=
  M.integral s fun p v => (M.atDepth v (B / p)).pair y (z p v)

structure IsBarycentre (s : Finset ℕ) (B : ℝ) (z : ∀ p, M.Place p → M.Point Ω) (η : M.Point Ω) :
    Prop where
  pos : 0 < B
  prime : ∀ p ∈ s, p.Prime
  gain_le : ∀ {y c}, M.HeightLE y c → M.gain s B z y ≤ ⟪y, η⟫ + c / B
  height : M.HeightLE η (B * (M.gain s B z η - ‖η‖ ^ 2))

theorem gain_smul (s B) (z : ∀ p, M.Place p → M.Point Ω) (a : ℝ≥0) (y : M.Point Ω) :
    M.gain s B z (a • y) = a * M.gain s B z y := by simp [gain, integral_const_mul]

theorem gain_le_mul (s B) (z : ∀ p, M.Place p → M.Point Ω) (y : M.Point Ω) :
    M.gain s B z y ≤ ‖y‖ * M.integral s fun p v => ‖z p v‖ :=
  (M.integral_mono fun _ _ _ => Points.Pairing.pair_le ..).trans_eq (M.integral_const_mul ..)

theorem isBarycentre_gradient (hs : ∀ p ∈ s, p.Prime) (pos : 0 < B)
    (z : ∀ p, M.Place p → M.Point Ω) :
    M.IsBarycentre s B z (B⁻¹.toNNReal • M.gradient s fun p v => (B / p).toNNReal • z p v) := by
  have eq (y) : ∑ p ∈ s, log p * 𝔼 v, (M.pairing v).pair y ((B / p).toNNReal • z p v) =
      B * M.gain s B z y := by
    rw [gain, integral, mul_sum]
    refine sum_congr rfl fun p hp => ?_
    simp only [M.pairing_pair_smul (hs p hp) _ (div_pos pos (Nat.cast_pos.2 (hs p hp).pos)),
      ← mul_expect]
    ring
  have coe : (B⁻¹.toNNReal : ℝ) = B⁻¹ := coe_toNNReal _ (by positivity)
  refine ⟨pos, hs, fun hy => ?_, M.height_mono (M.height_smul (M.height_gradient hs _) _) (le_of_eq ?_)⟩
  · rw [EuclideanCone.inner_smul_right, coe, inv_mul_eq_div, ← add_div, le_div_iff₀' pos, ← eq]
    exact M.le_inner_gradient hs _ hy
  · rw [eq, gain_smul, EuclideanCone.norm_smul, coe]
    field_simp

theorem exists_isBarycentre (hs : ∀ p ∈ s, p.Prime) (pos : 0 < B) (z : ∀ p, M.Place p → M.Point Ω) :
    ∃ η, M.IsBarycentre s B z η := ⟨_, M.isBarycentre_gradient hs pos z⟩

theorem isBarycentre (z : ∀ p, M.Place p → M.Point Ω) (w : ℝ) (hb : 0 < b) (hX : 0 < X) :
    M.IsBarycentre (window w X) (b * X) z (M.barycentre z w b X) :=
  M.isBarycentre_gradient (fun _ h => (mem_window.1 h).1) (mul_pos hb hX) z

theorem isBarycentre_eta (σ : ∀ p, M.Place p → Equiv.Perm Ω) (x : M.Point Ω) (w : ℝ) (hb : 0 < b)
    (hX : 0 < X) :
    M.IsBarycentre (window w X) (b * X) (fun p v => M.relabel (σ p v) x) (M.eta σ x w b X) :=
  M.isBarycentre _ w hb hX

theorem barycentre_sum (z : ∀ p, M.Place p → M.Point Ω) (z' : ∀ p, M.Place p → M.Point Ω') (w b X) :
    M.barycentre (fun p v => M.sum (z p v) (z' p v)) w b X =
      M.sum (M.barycentre z w b X) (M.barycentre z' w b X) := by
  simp only [barycentre, Points.smul_sum, M.gradient_sum fun _ h => (mem_window.1 h).1]

theorem isBarycentre_zero (hs : ∀ p ∈ s, p.Prime) (pos : 0 < B) :
    M.IsBarycentre s B (fun _ _ => (0 : M.Point Ω)) 0 :=
  ⟨pos, hs, fun h => by simpa [gain] using div_nonneg (M.height_nonneg h) pos.le,
    by simpa [gain] using M.height_zero⟩

namespace IsBarycentre

variable {M} {z z' : ∀ p, M.Place p → M.Point Ω} {η η' u u' : M.Point Ω} (h : M.IsBarycentre s B z η)
include h

theorem norm_sq_le_gain : ‖η‖ ^ 2 ≤ M.gain s B z η :=
  sub_nonneg.1 (nonneg_of_mul_nonneg_right (M.height_nonneg h.height) h.pos)

theorem norm_le_integral : ‖η‖ ≤ M.integral s fun p v => ‖z p v‖ := by
  nlinarith [h.norm_sq_le_gain, M.gain_le_mul s B z η,
    M.integral_nonneg (s := s) fun p _ v => EuclideanCone.norm_nonneg (z p v)]

theorem norm_le (le : ∀ p ∈ s, ∀ v, ‖z p v‖ ≤ c) : ‖η‖ ≤ weight s * c :=
  h.norm_le_integral.trans (M.integral_le le)

theorem heightLE (le : ∀ p ∈ s, ∀ v, ‖z p v‖ ≤ c) : M.HeightLE η (B * ((weight s * c) ^ 2 / 4)) := by
  refine M.height_mono h.height (mul_le_mul_of_nonneg_left ?_ h.pos.le)
  linarith [M.gain_le_mul s B z η, sq_nonneg (‖η‖ - weight s * c / 2),
    mul_le_mul_of_nonneg_left (M.integral_le le) (EuclideanCone.norm_nonneg η)]

theorem test (hu : M.HeightLE u 0) : (M.integral s fun p v => ⟪u, z p v⟫) ≤ ⟪u, η⟫ :=
  (M.integral_mono fun _ _ _ => Points.Pairing.inner_le_pair ..).trans
    ((h.gain_le hu).trans (by simp))

theorem inner_le (hu' : M.HeightLE u' 0) (opposite : IsOpposite u u') :
    ⟪u, η⟫ ≤ -M.integral s fun p v => ⟪u', z p v⟫ := by
  linarith [h.test hu', opposite.inner_add_inner_nonpos η, EuclideanCone.inner_comm u η,
    EuclideanCone.inner_comm u' η]

theorem inner_eq (hu : M.HeightLE u 0) (hu' : M.HeightLE u' 0) (opposite : IsOpposite u u')
    (split : ∀ p ∈ s, ∀ v, Splits u u' (z p v)) : ⟪u, η⟫ = M.integral s fun p v => ⟪u, z p v⟫ := by
  refine le_antisymm ((h.inner_le hu' opposite).trans_eq ?_) (h.test hu)
  rw [← integral_neg]
  refine M.integral_congr fun p hp v => ?_
  rw [EuclideanCone.inner_comm, (split p hp v).inner_eq_neg, neg_neg, EuclideanCone.inner_comm]

theorem mass_eq : M.mass η = M.integral s fun p v => M.mass (z p v) := by
  simpa using h.inner_eq (M.height_whole Ω) (M.height_neg Ω) (M.isOpposite Ω) fun _ _ _ => M.splits _

theorem le_inner (h' : M.IsBarycentre t B z' η') :
    ‖η‖ ^ 2 + (M.gain t B z' η - M.gain s B z η) ≤ ⟪η, η'⟫ := by
  have := h'.gain_le h.height
  rw [mul_div_cancel_left₀ _ h.pos.ne'] at this
  linarith

theorem dist_le (h' : M.IsBarycentre s B z' η') :
    dist η η' ≤ M.integral s fun p v => dist (z p v) (z' p v) := by
  have := M.integral_mono (s := s) fun p _ v =>
    (M.atDepth v (B / p)).four_points_dist η η' (z p v) (z' p v)
  simp only [integral_sub, integral_const_mul] at this
  have a := h.le_inner h'
  have b := h'.le_inner h
  simp only [gain] at a b
  nlinarith [dist_sq_eq η η', EuclideanCone.inner_comm η η',
    M.integral_nonneg (s := s) fun p _ v => @dist_nonneg _ _ (z p v) (z' p v)]

theorem unique (h' : M.IsBarycentre s B z η') : η = η' := by simpa using h.dist_le h'

theorem congr (eq : ∀ p ∈ s, ∀ v, z p v = z' p v) : M.IsBarycentre s B z' η := by
  have : M.gain s B z = M.gain s B z' := funext fun y => M.integral_congr fun p hp v => by rw [eq p hp]
  exact ⟨h.pos, h.prime, this ▸ h.gain_le, this ▸ h.height⟩

theorem relabel (e : Ω ≃ Ω') :
    M.IsBarycentre s B (fun p v => M.relabel e (z p v)) (M.relabel e η) := by
  refine ⟨h.pos, h.prime, fun {y c} hy => ?_, by simpa [gain] using M.height_relabel h.height e⟩
  obtain ⟨y, rfl⟩ := M.relabel_surjective e y
  simpa [gain] using h.gain_le (M.height_relabel hy e.symm)

theorem sum {z' : ∀ p, M.Place p → M.Point Ω'} {η'} (h' : M.IsBarycentre s B z' η') :
    M.IsBarycentre s B (fun p v => M.sum (z p v) (z' p v)) (M.sum η η') := by
  rw [h.unique (M.isBarycentre_gradient h.prime h.pos z),
    h'.unique (M.isBarycentre_gradient h.prime h.pos z')]
  simpa only [Points.smul_sum, M.gradient_sum h.prime] using
    M.isBarycentre_gradient h.prime h.pos fun p v => M.sum (z p v) (z' p v)

theorem sum_zero :
    M.IsBarycentre s B (fun p v => M.sum (z p v) (0 : M.Point Ω')) (M.sum η 0) :=
  h.sum (M.isBarycentre_zero h.prime h.pos)

theorem smul {a : ℝ≥0} (pos : 0 < a) : M.IsBarycentre s (B / a) (fun p v => a • z p v) (a • η) := by
  have pos' : (0 : ℝ) < a := pos
  have eq (y) : M.gain s (B / a) (fun p v => a • z p v) y = a * M.gain s B z y := by
    simp only [gain, pair_smul, integral_const_mul, ← mul_div_assoc, mul_div_cancel_left₀ _ pos'.ne']
  refine ⟨div_pos h.pos pos, h.prime, fun hy => ?_, M.height_mono (M.height_smul h.height a) (le_of_eq ?_)⟩
  · grw [eq, h.gain_le hy, EuclideanCone.inner_smul_right]
    exact le_of_eq (by field_simp)
  · rw [eq, gain_smul, EuclideanCone.norm_smul]
    field_simp

theorem coneAdd_smul (hu : M.HeightLE u 0) (hu' : M.HeightLE u' 0) (opposite : IsOpposite u u')
    (split : ∀ p ∈ s, ∀ v, Splits u u' (z p v)) (a : ∀ p, M.Place p → ℝ≥0) :
    M.IsBarycentre s B (fun p v => z p v ∔ a p v • u)
      (η ∔ (M.integral s fun p v => a p v).toNNReal • u) := by
  obtain ⟨η', h'⟩ := M.exists_isBarycentre h.prime h.pos fun p v => z p v ∔ a p v • u
  have nonneg := M.integral_nonneg (s := s) fun p _ v => (a p v).coe_nonneg
  rwa [← eq_coneAdd_of_dist_le (w := η')]
  · simpa only [dist_comm η, dist_self_coneAdd, EuclideanCone.norm_smul, integral_mul_const,
      coe_toNNReal _ nonneg] using h.dist_le h'
  · have := (M.integral_mono fun p _ v => inner_add_inner_le u (z p v) (a p v • u)).trans (h'.test hu)
    simp only [integral_add, EuclideanCone.inner_smul_right, integral_mul_const,
      ← h.inner_eq hu hu' opposite split, EuclideanCone.inner_self] at this
    simp only [CatZeroCone.inner_smul_left, EuclideanCone.norm_smul, coe_toNNReal _ nonneg]
    linarith [mul_le_mul_of_nonneg_left this nonneg]

theorem coneAdd (hu : M.HeightLE u 0) (hu' : M.HeightLE u' 0) (opposite : IsOpposite u u')
    (split : ∀ p ∈ s, ∀ v, Splits u u' (z p v)) :
    M.IsBarycentre s B (fun p v => z p v ∔ u) (η ∔ (weight s).toNNReal • u) := by
  simpa using h.coneAdd_smul hu hu' opposite split fun _ _ => 1

theorem coneAdd_whole :
    M.IsBarycentre s B (fun p v => z p v ∔ M.whole Ω) (η ∔ (weight s).toNNReal • M.whole Ω) :=
  h.coneAdd (M.height_whole Ω) (M.height_neg Ω) (M.isOpposite Ω) fun _ _ _ => M.splits _

theorem coneAdd_neg :
    M.IsBarycentre s B (fun p v => z p v ∔ M.neg Ω) (η ∔ (weight s).toNNReal • M.neg Ω) :=
  h.coneAdd (M.height_neg Ω) (M.height_whole Ω) (M.isOpposite Ω).symm fun _ _ _ => (M.splits _).symm

theorem norm_le_dist (hz : ∀ p ∈ s, ∀ v, M.HeightLE (z p v) 0) (hu : M.HeightLE u 0)
    (h' : M.IsBarycentre s B (fun p v => z p v ∔ u) η') :
    ‖η‖ ≤ dist η' ((weight s).toNNReal • u) := by
  have a := M.integral_mono (s := s) fun p hp v => M.le_pair_coneAdd v (B / p) (hz p hp v) hu η
  have b := h.le_inner h'
  have c := inner_sub_inner_le η η' ((weight s).toNNReal • u)
  rw [EuclideanCone.inner_smul_right, coe_toNNReal _ (by unfold weight; positivity)] at c
  simp only [gain, integral_add, integral_const] at a b
  nlinarith [@dist_nonneg _ _ η' ((weight s).toNNReal • u)]

end IsBarycentre

section Congruence

variable {p : ℕ} {β : M.Place p → M.Pairing} {ε : ℝ}

theorem abs_expect_pair_sub_le {x x' : M.Place p → M.Point Ω} (h : 𝔼 v, (β v).dis (x v) (x' v) ≤ ε)
    {y : M.Place p → M.Point Ω} (hy : ∀ v, ‖y v‖ ≤ c) :
    |𝔼 v, (β v).pair (y v) (x v) - 𝔼 v, (β v).pair (y v) (x' v)| ≤ c * ε := by
  have : 0 ≤ c := (EuclideanCone.norm_nonneg _).trans (hy (Classical.arbitrary _))
  grw [← expect_sub_distrib, abs_expect_le, ← h, mul_expect]
  exact expect_le_expect fun v _ => ((β v).abs_pair_sub_le_norm_mul_pairingDist ..).trans
    (mul_le_mul_of_nonneg_right (hy v) ((β v).inducedDist_nonneg ..))

theorem abs_norm_sub_le {x x' : M.Point Ω} {σ : M.Place p → Equiv.Perm Ω}
    (h : 𝔼 v, (β v).dis x (M.relabel (σ v) x') ≤ ε) : |‖x‖ - ‖x'‖| ≤ ε :=
  (le_expect univ_nonempty fun v _ => by
    simpa using (β v).abs_norm_sub_le_pairingDist x (M.relabel (σ v) x')).trans h

end Congruence

end Model

end FontaineMazurTheory.Traces
