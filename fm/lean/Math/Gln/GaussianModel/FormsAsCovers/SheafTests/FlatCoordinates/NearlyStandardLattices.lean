import Gln.GaussianModel.FormsAsCovers.SheafTests.FlatCoordinates.StoppingTimes

noncomputable section
namespace FormsAsCovers.Tests.Flat
open Grand Grand.Chain Tube Set Metric
open scoped Matrix
variable {n : ℕ} {g h : Label n} {v : Fin n → ℝ} {k : Fin n → ℤ} {c : Chain n} {J : Finset (Fin n)} {R a b t : ℝ} {i : Fin n}

theorem comb_apply : comb g v = ∑ i, v i • g i := rfl

@[simp] theorem comb_single : comb g (Pi.single i 1) = g i := by simp [comb]

@[simp] theorem comb_std : comb std v = v := by simp [comb_apply, std, ← Pi.single_smul, Finset.univ_sum_single]

@[simp] theorem int_single : int (Pi.single i 1) = Pi.single i 1 := by ext; simp [int_apply, Pi.single_apply]

@[simp] theorem norm_std : ‖std i‖ = 1 := by simp [std, Pi.norm_single]

@[fun_prop] theorem continuous_comb {α : Type} [TopologicalSpace α] {g : α → Label n} {v : α → Fin n → ℝ} (a : Continuous g) (b : Continuous v) :
    Continuous fun x => comb (g x) (v x) := by simp only [comb_apply]; fun_prop

theorem dist_comb (g h : Label n) (v) : dist (comb g v) (comb h v) ≤ n * dist g h * ‖v‖ :=
  (dist_sum_sum_le_of_le .univ (f := fun i => v i • g i) (a := fun i => v i • h i) (d := fun _ => ‖v‖ * dist g h) fun i _ => by
    grw [dist_smul₀, norm_le_pi_norm v, dist_le_pi_dist g h]).trans (by simp; linarith)

section
variable (d : n * dist g std ≤ 8⁻¹)
include d

theorem norm_comb (v) : 7 / 8 * ‖v‖ ≤ ‖comb g v‖ ∧ ‖comb g v‖ ≤ 9 / 8 * ‖v‖ := by
  have := dist_comb g std v
  grw [d, comb_std, dist_eq_norm, ← abs_norm_sub_norm_le, abs_le] at this
  constructor <;> linarith

theorem le_norm_comb (z : k ≠ 0) : 7 / 8 ≤ ‖comb g (int k)‖ := by linarith [norm_comb d (int k), one_le_int z]

theorem comb_ne_zero (z : k ≠ 0) : comb g (int k) ≠ 0 := norm_pos_iff.1 (by linarith [le_norm_comb d z])

theorem comb_injective : Function.Injective (comb g) :=
  (injective_iff_map_eq_zero _).2 fun v e => norm_le_zero_iff.1 (by linarith [norm_comb d v, norm_eq_zero.2 e])

theorem val_frame : (frame g).1 = (Matrix.of g)ᵀ := by
  have : IsUnit (Matrix.of g)ᵀ := Matrix.mulVec_injective_iff_isUnit.1 fun u v e => comb_injective d <| by
    rwa [Matrix.mulVec_transpose, Matrix.mulVec_transpose, Matrix.vecMul_eq_sum, Matrix.vecMul_eq_sum] at e
  simp only [frame, this, dite_true, IsUnit.unit_spec]

theorem frame_mulVec : (frame g).1 *ᵥ v = comb g v := by rw [val_frame d, Matrix.mulVec_transpose, Matrix.vecMul_eq_sum]; rfl

variable (c) in
theorem exists_shift : ∃ r, ∀ t, (t ∈ (seen c g).times 1 ↔ t + r ∈ c.times 1) ∧ ∀ v, v ∈ pts (seen c g) t ↔ comb g v ∈ pts c (t + r) := by
  refine ⟨-(seen c g).G ((join (frame g) 1)⁻¹ • origin n), fun t => ?_⟩
  have e : join (frame g) 1 • seen c g = c := smul_inv_smul ..
  generalize seen c g = c' at e ⊢
  subst e
  refine ⟨by rw [mem_times_smul, neg_add_cancel_right], fun v => ?_⟩
  rw [← frame_mulVec d]
  exact ((points_smul (u := .toLp 2 v) ..).trans (by rw [neg_add_cancel_right]; rfl)).symm

theorem exists_spans' (s : Stays (seen c g)) :
    ∃ a, (∀ R, Spans c .univ R g a (a + duration (seen c g))) ∧ ∀ t ≠ 0, arrive c (comb g (int t)) = a - age (seen c g) t := by
  obtain ⟨r, e⟩ := exists_shift c d
  have p := s.duration_pos
  rw [duration] at p ⊢
  have st {t} (l : t < stop (seen c g)) : max t (start (seen c g)) ∈ stay (seen c g) (grid n) := s.stay_eq ▸ ⟨le_max_right .., max_lt l (sub_pos.1 p)⟩
  have m k : int k ∈ pts (seen c g) (start (seen c g)) := (max_self (start _) ▸ st (sub_pos.1 p)).2.ge ⟨k, rfl⟩
  refine ⟨start (seen c g) + r, fun R => ⟨by linarith, fun {i} _ => by simpa using ((e _).2 _).1 (m (Pi.single i 1)), by simp, fun {t} l => ?_,
    fun {t v} l q _ => ?_⟩, fun k z => eq_of_forall_ge_iff fun t => ?_⟩
  · simpa using (e (t - r)).1.1 (isLowerSet_times _ 1 (le_max_left ..) (st (by linarith)).1)
  · obtain ⟨v, rfl⟩ := LinearMap.surjective_of_injective (comb_injective d) v
    obtain ⟨k, e⟩ := (st (t := t - r) (by linarith)).2.le (pts_mono (le_max_left ..) (((e _).2 v).2 (by simpa)))
    exact ⟨k, by simp, congrArg (comb g ·.ofLp) e⟩
  · rw [← mem_pts_iff (comb_ne_zero d z) (((e _).2 _).1 (m k)), ← sub_add_cancel t r, ← (e _).2,
      mem_pts_iff (norm_pos_iff.1 (one_pos.trans_le (one_le_int z))) (m k)]
    simp only [age, z, ite_false]
    change enter _ (ι k) ≤ _ ↔ _
    constructor <;> intro <;> linarith

end

theorem exists_spans (s : Stays (seen c g)) (d : n * dist g std ≤ 8⁻¹) :
    ∃ a, (∀ R, Spans c .univ R g a (a + duration (seen c g))) ∧ ∀ t ≠ 0, arrive c (comb g (int t)) = a - age (seen c g) t := exists_spans' d s

theorem Spans.comb_mem (S : Spans c J R g a b) (z : ∀ i ∉ J, k i = 0) : comb g (int k) ∈ pts c a := comb_apply ▸ sum_mem fun i _ => by
  by_cases m : i ∈ J
  · simpa only [int_apply, Int.cast_smul_eq_zsmul] using zsmul_mem (S.mem m) (k i)
  · simp [int_apply, z i m]

theorem Spans.clear (S : Spans c J R g a b) (hR : 1 ≤ R) (d : n * dist g std ≤ 8⁻¹) : Clear c (ball 0 2⁻¹) b := fun t l => ⟨S.atomic l, fun v m q => by
  rw [mem_ball_zero_iff] at q
  obtain ⟨k, -, rfl⟩ := S.span l m (by linarith)
  simp [show k = 0 by by_contra z; linarith [le_norm_comb d z]]⟩

theorem Spans.lone_comb_and_arrive_le (S : Spans c J R g a b) (s : c.z = 0) (hR : 1 ≤ R) (d : n * dist g std ≤ 8⁻¹) (z : k ≠ 0) (o : ∀ i ∉ J, k i = 0) :
    EntersWithoutShortVector c (comb g (int k)) b ∧ arrive c (comb g (int k)) ≤ a :=
  have e {t} := mem_pts_iff (t := t) (comb_ne_zero d z) (S.comb_mem o)
  ⟨⟨s, e.2 le_rfl, (e.1 (S.comb_mem o)).trans_lt S.lt, S.clear hR d⟩, e.1 (S.comb_mem o)⟩

theorem Spans.lone (S : Spans c J R g a b) (s : c.z = 0) (hR : 1 ≤ R) (d : n * dist g std ≤ 8⁻¹) (m : i ∈ J) :
    EntersWithoutShortVector c (g i) b ∧ arrive c (g i) ≤ a := by
  simpa using S.lone_comb_and_arrive_le (k := Pi.single i 1) s hR d (by simp) fun j o => Pi.single_eq_of_ne (by grind) _

theorem Spans.stays (S : Spans c .univ R g a b) (s : c.z = 0) (hR : 1 ≤ R) (d : n * dist g std ≤ 8⁻¹) :
    Stays (seen c g) ∧ b - a ≤ duration (seen c g) := by
  obtain ⟨r, e⟩ := exists_shift c d
  have sub : Ico (a - r) (b - r) ⊆ stay (seen c g) (grid n) := fun t ⟨l, l'⟩ => by
    have m k : comb g (int k) ∈ pts c (t + r) := pts_mono (by linarith) (S.comb_mem (by simp))
    refine ⟨(e t).1.2 (S.atomic (by linarith)), le_antisymm (fun u q => ?_) fun _ ⟨k, q⟩ => q ▸ ((e t).2 _).2 (m k)⟩
    have small : ‖u.ofLp - int (round <| u ·)‖ ≤ 1 / 2 := (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => abs_sub_round _
    obtain ⟨k, -, q⟩ := S.span (v := comb g (u.ofLp - int (round <| u ·))) (t := t + r) (by linarith)
      (map_sub (comb g) _ _ ▸ sub_mem (((e t).2 _).1 q) (m _)) ((norm_comb d _).2.trans (by linarith))
    exact ⟨k + (round <| u ·), WithLp.ofLp_injective 2 (show int _ = _ by rw [map_add, comb_injective d q, sub_add_cancel])⟩
  have l := sub_lt_sub_right S.lt r
  have st : Stays (seen c g) := ⟨by simpa [seen], (nonempty_Ico.2 l).mono sub⟩
  rw [st.stay_eq, Ico_subset_Ico_iff l] at sub
  exact ⟨st, by rw [duration]; linarith⟩

end FormsAsCovers.Tests.Flat
