import Gln.GaussianModel.Foundations.Nullstellensatz.CocycleCorrection.Averages
import Gln.GaussianModel.Foundations.Nullstellensatz.Symmetry.CompactLieGroups
import Gln.GaussianModel.Foundations.Nullstellensatz.Spins.Basic

noncomputable section
namespace GaussianFoundations.Nullstellensatz.Correction
open Galois MeasureTheory Filter Topology Set Equiv
open scoped RealInnerProductSpace

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x : ℕ → E} {y c : E} {r : ℝ}

theorem norm_le_of_avg (t : Tendsto (avg x) atTop (𝓝 y)) (h : ∀ v, ‖x v - c‖ ≤ r) : ‖y - c‖ ≤ r := by
  refine le_of_tendsto' (t.sub_const c).norm fun n => mem_closedBall_iff_norm.1 ?_
  rw [avg, Finset.smul_sum]
  exact (convex_closedBall c r).sum_mem (fun _ _ => by positivity) (by simp) fun v _ => mem_closedBall_iff_norm.2 (h v)

end

variable {G : Type}

def relabel (π : Perm ℕ) (ω : ℕ → ℕ → G) (a b : ℕ) : G := ω (π a) (π b)

@[fun_prop] theorem measurable_relabel [MeasurableSpace G] (π) : Measurable (relabel (G := G) π) := by unfold relabel; fun_prop

structure IsArray [MeasurableSpace G] {L : Lin} [Sited L] (P : Spins) (W : Label L (ℕ → ℕ → G)) : Prop where
  «on» (a b) : (W.map fun ω => ω a b).In (On (P.sites {a, b}))
  move (a b) : W.image (perm (P.move (swap a b))) = W.map (relabel (swap a b))

theorem IsArray.map [MeasurableSpace G] {L : Lin} [Sited L] {P : Spins} {W : Label L (ℕ → ℕ → G)} (h : IsArray P W) {Φ} (m : Measurable Φ)
    (e : ∀ a b, Function.Commute Φ (relabel (swap a b))) (o : ∀ a b, Measurable[events W (P.sites {a, b})] fun ω => Φ ω a b) : IsArray P (W.map Φ m) :=
  ⟨fun a b => by rw [Label.map_map]; exact (measurable_events _).1 (o a b), fun a b => by simp [Label.image_map, h.move, (e a b).eq]⟩

variable [Group G] [MetricSpace G] (M : MatrixGroup G) {θ : ℝ} {ω : ℕ → ℕ → G}

def Almost (θ : ℝ) (ω : ℕ → ℕ → G) : Prop := ∀ a b c, ‖M (ω a b * ω b c) - M (ω a c)‖ ≤ θ

def via (ω : ℕ → ℕ → G) (a b v : ℕ) : M.E := M (ω a v * (ω b v)⁻¹)

def step (p : M.E → G) (ω : ℕ → ℕ → G) (a b : ℕ) : G := p (limUnder atTop (avg (via M ω a b)))

variable {M} {p : M.E → G}

theorem step_relabel (x y) : Function.Commute (step M p) (relabel (swap x y)) := fun ω => by
  ext a b
  refine congrArg (fun l => p (lim l)) (map_congr ((eventually_ge_atTop (x + y)).mono fun n l => ?_))
  refine congrArg _ (Finset.sum_congr rfl fun v m => ?_)
  have := lt_of_mem_block m
  simp only [via, relabel, swap_apply_of_ne_of_ne (show v ≠ x by omega) (show v ≠ y by omega)]

theorem Almost.step (h : Almost M θ ω) (hp : ∀ y g, 4 * M.κ * ‖y - M g‖ ≤ 1 → M.Nearest y (p y)) (small : 4 * M.κ * θ ≤ 1)
    (t : ∀ a b, ∃ y, Tendsto (avg (via M ω a b)) atTop (𝓝 y)) :
    Almost M ((9 + 27 * M.κ) * θ ^ 2) (step M p ω) ∧ ∀ a b, ‖M (ω a b) - M (step M p ω a b)‖ ≤ 2 * θ := by
  choose y t using t
  have κ := M.κ_pos
  have e : Correction.step M p ω = fun a b => p (y a b) := by ext a b; exact congrArg p (t a b).limUnder_eq
  have h₁ a b v : ‖via M ω a b v - M (ω a b)‖ ≤ θ := by
    rw [via, ← M.norm_sub_right (ω b v), inv_mul_cancel_right, norm_sub_rev]; exact h a b v
  have h₂ a b := norm_le_of_avg (t a b) (h₁ a b)
  have near a b : M.Nearest (y a b) (p (y a b)) := hp _ (ω a b) (by grw [h₂, small])
  have h₃ a b : ‖M (ω a b) - M (p (y a b))‖ ≤ 2 * θ := by
    grw [norm_sub_le_norm_sub_add_norm_sub _ (y a b), near a b (ω a b), norm_sub_rev, h₂, two_mul]
  have h₄ a b v : ‖via M ω a b v - M (p (y a b))‖ ≤ 3 * θ := by grw [norm_sub_le_norm_sub_add_norm_sub _ (M (ω a b)), h₁, h₃]; linarith
  have θ0 := (norm_nonneg _).trans (h₂ 0 0)
  have h₅ a b : ‖y a b - M (p (y a b))‖ ≤ 9 * M.κ * θ ^ 2 := by
    set n := y a b - M (p (y a b))
    have := norm_le_of_avg (x := fun v => ⟪n, via M ω a b v⟫) (c := ⟪n, M (p (y a b))⟫) (r := M.κ * ‖n‖ * (3 * θ) ^ 2)
      (((tendsto_const_nhds (x := n)).inner (t a b)).congr fun k => by simp [avg, inner_smul_right, inner_sum]) fun v => by
        rw [← inner_sub_right]; exact ((near a b).inner_le _).trans (by gcongr; exact h₄ a b v)
    rw [← inner_sub_right, real_inner_self_eq_norm_sq, norm_pow, norm_norm] at this
    obtain z | z := (norm_nonneg n).eq_or_lt
    · rw [← z]; positivity
    · exact le_of_mul_le_mul_left (by linarith) z
  rw [e]; refine ⟨fun a b c => ?_, h₃⟩
  have k₁ := h₅ a b; have k₂ := h₅ b c; have k₃ := h₅ a c
  rw [← M.norm_mul_right (p (y b c))] at k₁; rw [← M.norm_mul_left (p (y a b))] at k₂
  have l₁ := h₄ a b; have l₂ := h₄ b c
  dsimp only; rw [M.map_mul]
  generalize M (p (y a b)) = A at *; generalize M (p (y b c)) = B at *; generalize M (p (y a c)) = C at *
  have k := norm_le_of_avg (x := fun v => via M ω a c v - A * via M ω b c v - via M ω a b v * B) (c := -(A * B)) (r := 3 * θ * (3 * θ))
    ((((t a c).sub ((t b c).const_mul A)).sub ((t a b).mul_const B)).congr fun k => by
      have := M.tower; have := M.comm
      simp only [avg, smul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]; rw [mul_smul_comm, smul_mul_assoc]) fun v => by
      rw [show via M ω a c v = via M ω a b v * via M ω b c v by simp [via, ← M.map_mul, mul_assoc]]
      refine le_trans (le_of_eq ?_) (norm_mul_le_of_le (l₁ v) (l₂ v)); congr 1; noncomm_ring
  refine le_trans (le_of_eq ?_) ((norm_sub_le_of_le (norm_sub_le_of_le (norm_sub_le_of_le k₃ k₁) k₂) k).trans (by linarith))
  congr 1; noncomm_ring

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {L : Lin} [Sited L] {P : Spins} {W : Label L (ℕ → ℕ → G)}

@[fun_prop] theorem measurable_via (a b v) : Measurable fun ω => via M ω a b v := by unfold via; fun_prop

theorem measurable_average (a b) : Measurable fun ω => limUnder atTop (avg (via M ω a b)) :=
  (StronglyMeasurable.limUnder fun _ => (measurable_avg fun v _ => measurable_via a b v).stronglyMeasurable).measurable

theorem measurable_step (m : Measurable p) : Measurable (step M p) :=
  measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun b => m.comp (measurable_average a b)

theorem IsArray.tendsto (h : IsArray P W) (a b) : ∀ᵐ ω ∂W.law, ∃ y, Tendsto (avg (via M ω a b)) atTop (𝓝 y) := by
  let I v w := ∫ ω, ⟪via M ω a b v, via M ω a b w⟫ ∂W.law
  have e x y (l : a + b < x) (k : a + b < y) v w : I v w = I (swap x y v) (swap x y w) := by
    have : W.law = W.law.map (relabel (swap x y)) := congrArg Label.law (h.move x y)
    simp only [I]; conv_lhs => rw [this, integral_map (by fun_prop) ((measurable_via ..).inner (measurable_via ..)).aestronglyMeasurable]
    simp only [via, relabel, swap_apply_of_ne_of_ne (show a ≠ x by omega) (show a ≠ y by omega),
      swap_apply_of_ne_of_ne (show b ≠ x by omega) (show b ≠ y by omega)]
  refine ae_tendsto_avg W.law (measurable_via a b) (fun _ _ => (M.norm_apply _).le) (N := a + b) (c := I (a + b + 1) (a + b + 2)) fun v l w k n => ?_
  refine (e v (a + b + 1) l (by simp) v w).trans ((e (swap v (a + b + 1) w) (a + b + 2) (by grind) (by simp) _ _).trans ?_)
  congr 1 <;> grind

theorem IsArray.step (h : IsArray P W) (m : Measurable p) : IsArray P (W.map (step M p) (measurable_step m)) := by
  refine h.map _ step_relabel fun a b => m.comp (measurable_limit_disjoint (R := fun n => P.sites (block n))
    (fun n k ne => P.disjoint_sites (disjoint_left.2 fun v x y => ne (eq_of_mem_block x y))) (fun n => ?_) (measurable_average a b)
    ((h.tendsto a b).mono fun _ => tendsto_nhds_limUnder))
  refine measurable_avg (x := fun v ω => via M ω a b v) fun v x => ?_
  have o c (e : c = a ∨ c = b) : Measurable[events W (P.sites {a, b} ∪ P.sites (block n))] fun ω => ω c v :=
    ((measurable_events _).2 (h.on c v)).mono (events_mono (P.sites_union .. ▸ P.sites_mono (by grind))) le_rfl
  exact M.measurable.comp ((o a (.inl rfl)).mul (o b (.inr rfl)).inv)

theorem IsArray.exists_cocycle (h : IsArray P W) (θ0 : 0 ≤ θ) (small : (18 + 54 * M.κ) * θ ≤ 1) (k : ∀ᵐ ω ∂W.law, Almost M θ ω) :
    ∃ (Φ : _ → ℕ → ℕ → G) (m : Measurable Φ), IsArray P (W.map Φ m) ∧
      ∀ᵐ ω ∂W.law, (∀ a b c, Φ ω a b * Φ ω b c = Φ ω a c) ∧ ∀ a b, ‖M (ω a b) - M (Φ ω a b)‖ ≤ 4 * θ := by
  obtain ⟨p, m, hp⟩ := M.exists_projection
  have κ := M.κ_pos
  let F n := (Correction.step M p)^[n]
  have mF n : Measurable (F n) := (measurable_step m).iterate n
  have succ n ω : F (n + 1) ω = Correction.step M p (F n ω) := Function.iterate_succ_apply' ..
  have arr n : IsArray P (W.map (F n) (mF n)) := by
    induction n with
    | zero => rwa [← Label.map_id (u := W)] at h
    | succ n i => simpa only [Label.map_map, ← succ] using i.step (M := M) m
  let Φ ω a b := limUnder atTop (F · ω a b)
  have mΦ a b : Measurable (Φ · a b) :=
    (StronglyMeasurable.limUnder fun n => Measurable.stronglyMeasurable (by have := mF n; fun_prop)).measurable
  have key : ∀ᵐ ω ∂W.law, (∀ n, Almost M (θ / 2 ^ n) (F n ω)) ∧ ∀ a b, Tendsto (F · ω a b) atTop (𝓝 (Φ ω a b)) ∧ ‖M (ω a b) - M (Φ ω a b)‖ ≤ 4 * θ := by
    filter_upwards [k, ae_all_iff.2 fun n => ae_all_iff.2 fun a => ae_all_iff.2 fun b =>
      ae_of_ae_map (mF n).aemeasurable ((arr n).tendsto (M := M) a b)] with ω k t
    have le n : (18 + 54 * M.κ) * (θ / 2 ^ n) ≤ 1 := by grw [div_le_self θ0 (one_le_pow₀ one_le_two), small]
    have pos n : 0 ≤ θ / 2 ^ n := by positivity
    have st n (i : Almost M (θ / 2 ^ n) (F n ω)) := i.step hp (by nlinarith [le n, pos n]) (t n)
    have al n : Almost M (θ / 2 ^ n) (F n ω) := by
      induction n with
      | zero => simpa [F]
      | succ n i => rw [succ, pow_succ, ← div_div]; exact fun a b c => ((st n i).1 a b c).trans (by nlinarith [le n, pos n])
    refine ⟨al, fun a b => ?_⟩
    have d n : dist (M (F n ω a b)) (M (F (n + 1) ω a b)) ≤ 4 * θ / 2 / 2 ^ n := by
      rw [dist_eq_norm, succ]; exact ((st n (al n)).2 a b).trans_eq (by ring)
    obtain ⟨y, t⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two (f := fun n => M (F n ω a b)) d)
    obtain ⟨g, rfl⟩ := M.isClosedEmbedding.isClosed_range.mem_of_tendsto t (.of_forall fun _ => mem_range_self _)
    have t' := tendsto_nhds_limUnder ⟨g, M.isClosedEmbedding.tendsto_nhds_iff.2 t⟩
    exact ⟨t', by rw [← dist_eq_norm]; exact dist_le_of_le_geometric_two_of_tendsto₀ (f := fun n => M (F n ω a b)) d ((M.continuous.tendsto _).comp t')⟩
  refine ⟨Φ, measurable_pi_iff.2 fun a => measurable_pi_iff.2 (mΦ a), h.map _ (fun x y ω => ?_) fun a b => ?_,
    key.mono fun ω ⟨al, t⟩ => ⟨fun a b c => ?_, fun a b => (t a b).2⟩⟩
  · ext a b; simp only [Φ, F, ((step_relabel x y).iterate_left _).eq]; rfl
  · refine measurable_limit (F := fun n ω => F n ω a b) (fun n => ?_) (mΦ a b) (key.mono fun _ t => (t.2 a b).1)
    have := (arr n).on a b; rw [Label.map_map] at this; exact (measurable_events _).2 this
  · refine M.injective (sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_tendsto_of_tendsto'
      (((M.continuous.tendsto _).comp ((t a b).1.mul (t b c).1)).sub ((M.continuous.tendsto _).comp (t a c).1)).norm
      (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)) fun n => al n a b c)))

end GaussianFoundations.Nullstellensatz.Correction
