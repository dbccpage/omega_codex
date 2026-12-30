import Gln.Reciprocity.FontaineMazur.Registers.ApproximatelyEqualFiltrations
import Gln.Reciprocity.FontaineMazur.Traces.PrimesInIntervals

noncomputable section

open Finset Real Filter Discrete FontaineMazurTheory.Fibres
open FontaineMazurTheory.Traces (window mem_window)
open scoped NNReal BigOperators

namespace FontaineMazurTheory.Registers

variable {Λ : DepthSpace} {K : Type} [Fintype K] [Group K] {P : PrimeDepths Λ} {bad : Finset ℕ}
  {law : ℕ → K → ℝ} (V : PlaceDepths P bad law) {G : Ground Λ} [Registers G] (ρ : K →* LocalPerm)
  (x x' : RealFiltration G.Sub) {p j C : ℕ} {w b X M ν δ θ γ : ℝ}

def markEta (w b X : ℝ) : RealFiltration G.Sub :=
  (b * X)⁻¹.toNNReal • barycentre (window w X ×ˢ (univ : Finset K)) (fun v => (b * X / v.1) • V v.1 v.2)
    fun v => ρ v.2 • x

def marking (w : ℝ) : Marking K G.toBundle := fun u κ => if -w < u ∧ u ≤ 0 then (ρ κ)⁻¹ • x else 0

section

variable (hb : 0 < b) (hX : 0 < X)

include hb hX

omit [Group K] in
theorem apart_window (w : ℝ) :
    Depth.Apart (window w X ×ˢ (univ : Finset K)) fun v => (b * X / v.1) • V v.1 v.2 :=
  (V.apart _).smul fun _ _ => by positivity

omit [Group K] in
theorem sum_size_window_le (hw : w ≤ 1) {a : ℝ} (ha : 0 ≤ a) :
    (b * X)⁻¹.toNNReal * ∑ v ∈ window w X ×ˢ (univ : Finset K), size ((b * X / v.1) • V v.1 v.2) * a ≤ 4 * a := by
  rw [Real.coe_toNNReal _ (by positivity), ← sum_mul, ← mul_assoc, sum_product, mul_sum]
  refine mul_le_mul_of_nonneg_right ((sum_le_sum fun p hp => ?_).trans (Traces.Window.weight_le_four hw hX)) ha
  by_cases h : p ∈ bad
  · simp [V.eq_zero h]; positivity
  · dsimp only
    rw [sum_size_smul V (mem_window.1 hp).1 h]
    field_simp
    rfl

theorem norm_markEta_le (hw : w ≤ 1) : ‖markEta V ρ x w b X‖ ≤ 4 * ‖x‖ := by
  have h := apart_window V hb hX w
  grw [markEta, EuclideanCone.norm_smul, norm_barycentre_le h]
  simpa only [EuclideanCone.norm_group_smul] using sum_size_window_le V hb hX hw (EuclideanCone.norm_nonneg x)

theorem dist_markEta_le (hw : w ≤ 1) : dist (markEta V ρ x w b X) (markEta V ρ x' w b X) ≤ 4 * dist x x' := by
  have h := apart_window V hb hX w
  grw [markEta, markEta, EuclideanCone.dist_smul_smul, dist_barycentre_le h]
  simpa only [dist_smul] using sum_size_window_le V hb hX hw dist_nonneg

theorem isPoint_markEta {Ω : Type} [Finite Ω] [Nonempty Ω] {Q : Placement Ω} (point : ∀ g, IsPoint Q (ρ g • x))
    (g : K) : IsPoint Q (ρ g • markEta V ρ x w b X) := by
  have h := apart_window V hb hX w
  rw [markEta, smul_comm, Ground.perm_barycentre h]
  exact (isSubcone_isPoint Q).2 _ _ (isPoint_barycentre h fun v => by simpa [mul_smul] using point (g * v.2))

theorem eta_marking (κ : K) : eta V b (marking ρ x w) (log X) κ = (ρ κ)⁻¹ • markEta V ρ x w b X := by
  have iff {p : ℕ} (hp : p.Prime) : -w < log X - log p ∧ log X - log p ≤ 0 ↔ p ∈ window w X := by
    have pos : (0 : ℝ) < p := mod_cast hp.pos
    rw [mem_window, ← log_le_log_iff hX pos, ← log_lt_log_iff pos (by positivity), log_mul (by positivity) hX.ne',
      log_exp]
    grind
  rw [eta_eq V hb.le (s := window w X) ?_ fun p hp => (mem_window.1 hp).1, exp_log hX, markEta, smul_comm,
    Ground.perm_barycentre (apart_window V hb hX w)]
  · refine congrArg _ (barycentre_congr fun v hv => ?_)
    have mem := (mem_product.1 hv).1
    rw [marking, if_pos ((iff (mem_window.1 mem).1).2 mem), map_mul, map_inv, mul_inv_rev, inv_inv, mul_smul]
  · exact fun p hp ne => by_contra fun h => ne (funext fun κ => if_neg ((iff hp).not.2 h))

theorem mismatch_marking (hp : p.Prime) (hδ : 0 ≤ δ) (κ : K) (h : RealFiltration G.Sub) :
    mismatch V p δ h (fun g => eta V b (marking ρ x w) (log X + j * log p) (g ^ j * κ)) =
      mismatch V p δ (ρ κ • h) fun g => (ρ (g ^ j))⁻¹ • markEta V ρ x w b (p ^ j * X) := by
  have pos : (0 : ℝ) < p ^ j := pow_pos (mod_cast hp.pos) j
  rw [← mismatch_perm V hδ (ρ κ), ← log_pow, add_comm, ← log_mul pos.ne' hX.ne']
  simp only [eta_marking V ρ x hb (mul_pos pos hX), map_mul, mul_inv_rev, mul_smul, smul_inv_smul]

end

variable {x} in
omit [Fintype K] in
theorem hasSize_marking (hb : 0 < b) (hw : w ≤ 1) (hM : 3 ≤ M) (bounded : x.IsBounded M) (ht : HtLE x 0) :
    HasSize b M (marking ρ x w) where
  eq_zero u hu := by
    have : 1 ≤ log M := (le_log_iff_exp_le (by linarith)).2 (by linarith [exp_one_lt_three])
    exact funext fun κ => if_neg (by grind)
  isBounded u κ := by
    unfold marking
    split_ifs
    · exact (G.perm _).isBounded_filt bounded
    · exact Pairing.isBounded_zero.mono (by linarith)
  htLE u κ := by
    refine HtLE.mono (h := 0) ?_ (by positivity)
    unfold marking
    split_ifs
    exacts [ht.filt (G.perm _), htLE_zero]
  jumps := ⟨{-w, 0}, (Nat.cast_le.2 card_le_two).trans (by norm_num; linarith), fun u v le h => by
    have h₁ := h (-w) (by simp)
    have h₂ := h 0 (by simp)
    exact funext fun κ => if_congr (by grind) rfl rfl⟩

structure MarkSetup (C : ℕ) (γ w b M ν δ θ : ℝ) : Prop where
  fibres : HasFibres V G.toBundle C γ
  norm_le : ‖x‖ ≤ 1
  htLE : HtLE x 0
  width_le : w ≤ 1
  scale_pos : 0 < b
  frequency_pos : 0 < ν
  depth_pos : 0 < δ
  depth_le : δ * (C * (γ + log M)) ≤ b * ν
  three_le : 3 ≤ M
  le_size : γ ≤ M
  error_nonneg : 0 ≤ θ
  error_le : θ ≤ 1
  inv_le : M⁻¹ ≤ θ ^ 2
  dist_le : dist (x.truncate M.toNNReal) x ≤ θ ^ 2

namespace MarkSetup

variable {V x} (s : MarkSetup V x C γ w b M ν δ θ)

include s

theorem hasSize : HasSize b M (marking ρ (x.truncate M.toNNReal) w) :=
  hasSize_marking ρ s.scale_pos s.width_le s.three_le
    ((x.isBounded_truncate _).mono (Real.coe_toNNReal _ (by linarith [s.three_le])).le) (s.htLE.truncate _)

omit [Registers G] in
theorem sq_le : θ ^ 2 ≤ 1 := pow_le_one₀ s.error_nonneg s.error_le

theorem bounds (hX : 0 < X) : ‖markEta V ρ x w b X‖ ≤ 4 ∧ ‖markEta V ρ (x.truncate M.toNNReal) w b X‖ ≤ 8 ∧
    dist (markEta V ρ (x.truncate M.toNNReal) w b X) (markEta V ρ x w b X) ≤ 4 * θ ^ 2 := by
  have h : ‖x.truncate M.toNNReal‖ ≤ _ + ‖x‖ := dist_triangle _ x 0
  refine ⟨(norm_markEta_le V ρ _ s.scale_pos hX s.width_le).trans ?_,
    (norm_markEta_le V ρ _ s.scale_pos hX s.width_le).trans ?_,
    (dist_markEta_le V ρ _ _ s.scale_pos hX s.width_le).trans ?_⟩ <;> linarith [s.norm_le, s.dist_le, s.sq_le]

omit [Registers G] in
theorem mul_pos (hp : p.Prime) (j : ℕ) : 0 < (p : ℝ) ^ j * ν :=
  _root_.mul_pos (pow_pos (mod_cast hp.pos) j) s.frequency_pos

theorem far (large : M ^ C ≤ ν) (hp : p.Prime) (good : p ∉ bad) (hj : 1 ≤ j) :
    Agree V ρ p j δ (1000 * θ) (markEta V ρ x w b ν) (markEta V ρ x w b (p ^ j * ν)) := by
  have e := exp_log s.frequency_pos
  have h := s.fibres.far s.scale_pos s.le_size (s.hasSize ρ) (large.trans e.ge) hp good hj s.depth_pos.le
    (by rw [e]; exact s.depth_le)
  simp only [mismatch_marking V ρ _ s.scale_pos s.frequency_pos hp s.depth_pos.le,
    eta_marking V ρ _ s.scale_pos s.frequency_pos, smul_inv_smul, Fintype.expect_const, div_eq_mul_inv] at h
  obtain ⟨a₁, a₂, a₃⟩ := s.bounds ρ s.frequency_pos
  obtain ⟨b₁, b₂, b₃⟩ := s.bounds ρ (s.mul_pos hp j)
  refine ((Agree.mk hp good s.depth_pos h).perturb a₂ (by linarith) b₂ (by linarith)).mono ?_
  nlinarith [s.inv_le, s.error_le, s.error_nonneg]

theorem near {Ω : Type} [Finite Ω] [Nonempty Ω] {Q : Placement Ω} (point : ∀ g, IsPoint Q (ρ g • x)) :
    ∃ (u : RealFiltration G.Sub) (exceptions : Finset ℕ), IsPoint Q u ∧ HtLE u (b * (4 * M ^ (C + 1)) * (1 + ν)) ∧
      ∑ p ∈ exceptions, log p ≤ M ^ C * (1 + ν⁻¹) ∧ ∀ {p : ℕ}, p.Prime → p ∉ bad → p ∉ exceptions →
        ∀ {j : ℕ}, 1 ≤ j → Agree V ρ p j δ (1000 * θ) u (markEta V ρ x w b (p ^ j * ν)) := by
  obtain ⟨κ, h, exceptions, ht, few, le⟩ := s.fibres.near s.scale_pos s.le_size (s.hasSize ρ)
    (fun u κ => by unfold marking; split_ifs <;> simp) (log ν)
  simp only [exp_neg, exp_log s.frequency_pos] at ht few le
  have agree {p : ℕ} (hp : p.Prime) (good : p ∉ bad) (out : p ∉ exceptions) {j : ℕ} (hj : 1 ≤ j) :
      ‖ρ κ • h‖ ≤ 9 ∧ Agree V ρ p j δ (145 * θ ^ 2) (ρ κ • h) (markEta V ρ x w b (p ^ j * ν)) := by
    have := le hp good out hj s.depth_pos.le s.depth_le
    rw [mismatch_marking V ρ _ s.scale_pos s.frequency_pos hp s.depth_pos.le, div_eq_mul_inv] at this
    have a := (Agree.mk hp good s.depth_pos this).mono s.inv_le
    obtain ⟨b₁, b₂, b₃⟩ := s.bounds ρ (s.mul_pos hp j)
    have norm : ‖ρ κ • h‖ ≤ 9 := by nlinarith [a.norm_sub_sq_le, s.sq_le]
    exact ⟨norm, (a.perturb norm norm (by linarith) (by linarith)).mono (by rw [dist_self]; linarith)⟩
  have hM : 0 < M := by linarith [s.three_le]
  have hb := s.scale_pos
  have hν := s.frequency_pos
  set H := b * M ^ C * (1 + ν)
  have hH : 0 < H := by positivity
  obtain ⟨q, hq, large, out⟩ := ((Nat.frequently_atTop_iff_infinite.2 Nat.infinite_setOf_prime).and_eventually
    ((((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop s.depth_pos).eventually_ge_atTop
      (H * M)).and (Nat.cofinite_eq_atTop ▸ (bad ∪ exceptions).eventually_cofinite_notMem))).exists
  rw [notMem_union] at out
  obtain ⟨u, isPoint, height, norm, dist⟩ := (agree hq out.1 out.2 le_rfl).2.exists_point
    (isPoint_markEta V ρ x hb (s.mul_pos hq 1) point) (ht.filt (G.perm (ρ κ))) (by positivity) large
  have four := (s.bounds ρ (s.mul_pos hq 1)).1
  refine ⟨u, exceptions, isPoint, height.mono ?_, few, fun {p} hp good out j hj => ?_⟩
  · grw [pow_le_pow_left₀ (EuclideanCone.norm_nonneg _) four 2]
    exact le_of_eq (by ring)
  · obtain ⟨nine, a⟩ := agree hp good out hj
    have b₁ := (s.bounds ρ (s.mul_pos hp j)).1
    rw [div_mul_cancel_left₀ hH.ne'] at dist
    have close := le_of_sq_le_sq (b := 18 * θ) (dist.trans (by linarith [s.inv_le, sq_nonneg θ]))
      (by linarith [s.error_nonneg])
    refine (a.perturb nine (by linarith) (by linarith) (by linarith)).mono ?_
    rw [dist_self]
    nlinarith [s.error_le, s.error_nonneg]

end MarkSetup

end FontaineMazurTheory.Registers
