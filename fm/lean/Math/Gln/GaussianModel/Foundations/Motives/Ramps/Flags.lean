import Gln.GaussianModel.Foundations.Motives.Reductions.Layer
import Gln.GaussianModel.Foundations.Motives.FlagGeometry.TensorFactors

noncomputable section
namespace GaussianFoundations.Motives.RampLaws
open GaussianFoundations.Flag MeasureTheory Set Places Filter Topology

section
variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] {y : Flag α} {s t : ℝ}

theorem lawSupportedIn_Icc_iff₄ : y.LawSupportedIn (Icc s t) ↔ const s ≤ y ∧ y ≤ const t := by
  simp only [lawSupportedIn_Icc_iff, Flag.le_def, const_apply]
  refine and_congr ⟨fun h t => ?_, fun h => by simpa using h s⟩ (forall_congr' fun r => ?_) <;> split_ifs with k
  exacts [h ▸ y.step_le k, bot_le, by simp [k.not_gt], by simp [not_le.1 k]]

theorem isLat_steps (y : Flag α) : IsLat (· ∈ insert ⊥ (insert ⊤ (range y))) ∧ IsChain (· ≤ ·) (insert ⊥ (insert ⊤ (range y))) := by
  have c : IsChain (· ≤ ·) (insert ⊥ (insert ⊤ (range y))) := (y.antitone.isChain_range.insert (by simp)).insert (by simp)
  refine ⟨⟨by simp, by simp, fun a b => ?_, fun a b => ?_⟩, c⟩ <;> obtain h | h := c.total a b
  exacts [by rwa [inf_of_le_left h], by rwa [inf_of_le_right h], by rwa [sup_of_le_right h], by rwa [sup_of_le_left h]]

end

variable {L : Lin} [World L] [Sheaves L] [Places L] [Locals L] (v : L.Place) (N a : ℝ) (y z : L.SubspaceFlag)

abbrev hat : (Loc v N).SubspaceFlag := y.map (redMap v N)

def base : (Loc v N).SubspaceFlag :=
  if h : 0 < N ∧ 0 < a then ofSteps (fun t => twistAt v N (a * t + N / 2))
    (.of_bounded (a := -N / a) (b := N / a) (fun s t l => by have := h.2; gcongr)
      (twistAt_eq_top h.1 (by rw [mul_div_cancel₀ _ h.2.ne']; linarith)) (twistAt_eq_bot h.1 (by rw [mul_div_cancel₀ _ h.2.ne']; linarith)))
    fun _ => tendsto_rk ((continuous_twistAt h.1).comp (by fun_prop)).continuousWithinAt
  else 0

def rampFlag : (Loc v N).SubspaceFlag := base v N a + hat v N y

@[simp] theorem rampFlag_zero : rampFlag v N a 0 = base v N a := by simp [rampFlag]
@[simp] theorem ramp_const_eq_base_shift (c) : rampFlag v N a (const c) = (base v N a).shift c := by simp [rampFlag]
@[simp] theorem rampFlag_shift (c) : rampFlag v N a (y.shift c) = (rampFlag v N a y).shift c := by simp [rampFlag, add_shift]
@[simp] theorem norm_hat : ‖hat v N y‖ = ‖y‖ := (isSpec_redMap v N).norm y
@[simp] theorem mean_hat : (hat v N y).mean = y.mean := (isSpec_redMap v N).mean y
@[simp] theorem d2_ramp_base_eq_norm : d2 (rampFlag v N a y) (base v N a) = ‖y‖ := by simp [rampFlag]

theorem d2_ramp_ramp_le : d2 (rampFlag v N a y) (rampFlag v N a z) ≤ d2 y z := (d2_add_add_le ..).trans (by simpa using (isSpec_redMap v N).d2_le y z)
theorem dist_ramp_ramp_le_dist_hat : dist (rampFlag v N a y) (rampFlag v N a z) ≤ dist (hat v N y) (hat v N z) := (Flag.dist_add_add_le ..).trans (by simp)
theorem dist_ramp_ramp_le : dist (rampFlag v N a y) (rampFlag v N a z) ≤ dist y z := (dist_ramp_ramp_le_dist_hat ..).trans ((isSpec_redMap v N).dist_le y z)

theorem excess_ramp_ramp_le (c) : excess (rampFlag v N a y) (rampFlag v N a z) c ≤ excess y z c := by
  refine le_trans ?_ ((isSpec_redMap v N).excess_le y z c)
  simpa [rampFlag, excess_self _ le_rfl] using excess_add_le (base v N a) (hat v N y) (base v N a) (hat v N z) 0 c

variable {v N a y z} {w : L.SubspaceFlag} {S : Set Site} {b c s t : ℝ}

@[gcongr] theorem ramp_le_ramp_of_le (h : y ≤ z) : rampFlag v N a y ≤ rampFlag v N a z := by unfold rampFlag hat; gcongr

theorem factors_red {C : L.Sub Unit → Prop} (l : IsLat C) (o : ∀ X, C X → On Sᶜ X)
    (e : ∀ X Y, C X → C Y → redAt v N (X ⊓ Y) = redAt v N X ⊓ redAt v N Y) :
    ∃ Q, Factors (On S ·) Q ∧ ∀ w : L.SubspaceFlag, w.In C → (hat v N w).In Q := by
  refine ⟨(· ∈ closure ((redAt v N ·) '' {X | C X})), ⟨isLat_class _, ⟨subset_closure ⟨_, l.bot, by simp⟩, subset_closure ⟨_, l.top, by simp⟩,
    fun a b => map_mem_closure₂ continuous_inf a b ?_, fun a b => map_mem_closure₂ continuous_sup a b ?_⟩, On.closed S _,
    isClosed_closure (s := (redAt v N ·) '' {X | C X}),
    fun {A B} a b => ?_⟩, fun w h t => subset_closure ⟨_, h t, rfl⟩⟩
  · rintro _ ⟨X, x, rfl⟩ _ ⟨Y, y, rfl⟩; exact ⟨_, l.inf x y, e X Y x y⟩
  · rintro _ ⟨X, x, rfl⟩ _ ⟨Y, y, rfl⟩; exact ⟨_, l.sup x y, redAt_sup_iff.2 (e X Y x y)⟩
  · exact closure_minimal (t := {B | rk (A ⊓ B) = rk A * rk B}) (image_subset_iff.2 fun X x => by simpa using rk_inf_redAt a (o X x))
      (isClosed_eq (by fun_prop) (by fun_prop)) b

variable (v N) in
theorem factors_hat (h : w.In (On Sᶜ ·)) : ∃ Q, Factors (On S ·) Q ∧ (hat v N w).In Q :=
  (factors_red (v := v) (N := N) (S := S) (isLat_steps w).1 (by rintro _ (rfl | rfl | ⟨t, rfl⟩); exacts [by simp, by simp, h t]) fun X Y x y => by
    obtain l | l := (isLat_steps w).2.total x y <;> simp [l, (redAt v N).mono l]).imp fun _ k => ⟨k.1, k.2 w fun t => by simp⟩

theorem in_univ (y : L.SubspaceFlag) : y.In (On (∅ : Set Site)ᶜ ·) := fun t => by simp

variable (p : 0 < N) (q : 0 < a)
include p q

theorem base_apply (t) : base v N a t = twistAt v N (a * t + N / 2) := by simp [base, p, q]
theorem on_base : (base v N a).In (On S ·) := fun t => by simp [base_apply p q]
theorem rk_base_inf (t) (X : L.Sub Unit) : rk (base v N a t ⊓ redAt v N X) = rk (base v N a t) * rk X := by rw [base_apply p q, rk_twistAt_inf_redAt]

theorem base_eq_top (h : t ≤ -(N / (2 * a))) : base v N a t = ⊤ := by
  rw [le_neg, div_le_iff₀ (by positivity)] at h; rw [base_apply p q, twistAt_eq_top p (by linarith)]

theorem base_eq_bot (h : N / (2 * a) ≤ t) : base v N a t = ⊥ := by
  rw [div_le_iff₀ (by positivity)] at h; rw [base_apply p q, twistAt_eq_bot p (by linarith)]

theorem lawSupportedIn_base : (base v N a).LawSupportedIn (Icc (-(N / (2 * a))) (N / (2 * a))) :=
  lawSupportedIn_Icc_iff.2 ⟨base_eq_top p q le_rfl, fun _ h => base_eq_bot p q h.le⟩

theorem mean_base : (base v N a).mean = 0 := by
  rw [← CharZero.eq_neg_self_iff, ← (integrates_mean _).eq, ← integral_neg, ← integral_neg_eq_self]
  refine integral_congr_ae ((volume.ae_ne 0).mono fun t n => ?_)
  have : min N (max 0 (a * -t + N / 2)) = N - min N (max 0 (a * t + N / 2)) := by grind
  simp only [base_apply p q, rk_twistAt_eq p, this, sub_div, div_self p.ne']
  obtain h | h := n.lt_or_gt <;> simp [h.le, h.not_ge]

theorem mean_ramp_eq_mean (y : L.SubspaceFlag) : (rampFlag v N a y).mean = y.mean := by simp [rampFlag, mean_base p q]

theorem pair_base (z : L.SubspaceFlag) : pair (base v N a) (hat v N z) = 0 := by
  rw [pair_eq_mul (by simp [rk_base_inf p q]), mean_base p q, zero_mul]

theorem pair_le_pair_ramp_hat (y z : L.SubspaceFlag) : pair y z ≤ pair (rampFlag v N a y) (hat v N z) :=
  le_trans (by simpa [pair_base p q] using (isSpec_redMap v N).pair_le y z) (le_pair_add_left ..)

theorem abs_pair_hat_sub (u : (Loc v N).SubspaceFlag) (z z' : L.SubspaceFlag) : |pair u (hat v N z) - pair u (hat v N z')| ≤ d2 u (base v N a) * d2 z z' := by
  simpa [pair_base p q] using (abs_pair_cross_le u (base v N a) _ _).trans (mul_le_mul_of_nonneg_left ((isSpec_redMap v N).d2_le z z') (by simp))

theorem smul_base (h : 0 < c) : c • base v N (c * a) = base v N a := Flag.ext fun t => by
  rw [Flag.smul_apply _ h, base_apply p q, base_apply p (mul_pos h q)]; congr 2; field_simp

theorem ramp_smul_eq_smul_ramp (h : 0 < c) (y : L.SubspaceFlag) : rampFlag v N a (c • y) = c • rampFlag v N (c * a) y := by
  simp [rampFlag, Flag.smul_add _ _ h.le, smul_base p q h]

theorem ramp_eq_ramp_add_smul_base (h : a ≤ b) (y : L.SubspaceFlag) : rampFlag v N a y = rampFlag v N b y + (b / a - 1) • base v N b := by
  obtain ⟨Q, f, m⟩ := factors_hat v N (in_univ y)
  have r := q.trans_le h
  have e := Flag.add_smul (base v N b) zero_le_one (sub_nonneg.2 ((one_le_div q).2 h))
  rw [Flag.one_smul, add_sub_cancel] at e
  rw [rampFlag, rampFlag, f.add_right_comm (on_base p r) m ((on_base p r).smul f.left _), ← e, ← smul_base p q (div_pos r q), div_mul_cancel₀ _ q.ne']

theorem ramp_in_on_of_in_on (h : y.In (On S ·)) : (rampFlag v N a y).In (On S ·) := (on_base p q).add (fun t => on_redAt (h t)) (isLat_class _) (On.closed S _)

theorem rampFlag_add (h : y.In (On S ·)) (k : w.In (On Sᶜ ·)) : rampFlag v N a (y + w) = rampFlag v N a y + hat v N w := by
  obtain ⟨Q, f, m⟩ := factors_hat v N k
  rw [rampFlag, hat, (isSpec_redMap v N).scales.map_add fun s t => redAt_inf_indep ⟨S, h s, k t⟩]
  simpa [rampFlag] using f.add_add_add_comm (z := hat v N y) (on_base p q) f.right.zero (fun t => on_redAt (h t)) m

omit p q in
theorem pair_add_hat_eq {u : (Loc v N).SubspaceFlag} (o : u.In (On S ·)) (h : z.In (On S ·)) (k : w.In (On Sᶜ ·)) :
    pair u (hat v N (z + w)) = pair u (hat v N z) + u.mean * w.mean := by
  obtain ⟨Q, f, m⟩ := factors_hat v N k
  rw [hat, (isSpec_redMap v N).scales.map_add fun s t => redAt_inf_indep ⟨S, h s, k t⟩, Flag.pair_comm,
    f.pair_add_left (y := hat v N z) (fun t => on_redAt (h t)) m o, Flag.pair_comm, mul_comm, mean_hat]

omit p

theorem base_layer (h : IsLayer N s b) : (base v N a).map (layerMap v h) = (base v b a).shift ((s + b / 2 - N / 2) / a) := Flag.ext fun t => by
  simp only [map_apply, base_apply h.pos' q, base_apply h.pos q, layerMap_apply, layerAt_twistAt, shift_apply]; congr 1; field_simp; ring

theorem map_layerMap_ramp_eq_shift (h : IsLayer N s b) (y : L.SubspaceFlag) : (rampFlag v N a y).map (layerMap v h) = (rampFlag v b a y).shift ((s + b / 2 - N / 2) / a) := by
  have e (t) := meanOn_add_of_pair (y := base v N a) (y' := hat v N y) (z := base v N a)
    (by rw [pair_add_self, pair_self, Flag.pair_comm]) ((t - N / 2) / a)
  simp only [base_apply h.pos' q, mul_div_cancel₀ _ q.ne', sub_add_cancel] at e
  rw [rampFlag, (isQuot_layerMap v h).map_add (e _) (e _), base_layer q, map_layerMap, shift_add, rampFlag]

theorem dist_ramp_le_dist_ramp_mul (p : 0 < b) {n : ℕ} (k : 0 < n) (y z : L.SubspaceFlag) :
    dist (rampFlag v b a y) (rampFlag v b a z) ≤ dist (rampFlag v (n * b) a y) (rampFlag v (n * b) a z) := by
  have h (i : Fin n) : IsLayer (n * b) (i * b) b := ⟨by positivity, p, by rw [← add_one_mul]; gcongr; exact_mod_cast i.2⟩
  have r : 0 < n * b := by positivity
  have g : Grades .univ (fun _ => b / (n * b)) fun i => layerMap v (h i) := ⟨fun _ => by positivity, fun X => by
    simp only [(isQuot_layerMap v _).rk_eq]
    simpa [add_one_mul, twistAt_eq_top r, twistAt_eq_bot r, Finset.sum_range] using
      Finset.sum_range_sub' (fun i : ℕ => rk (X ⊓ twistAt v (n * b) (i * b))) n⟩
  refine le_of_eq_of_le ?_ (g.dist_le _ _)
  simp [map_layerMap_ramp_eq_shift q]; field_simp

end GaussianFoundations.Motives.RampLaws
