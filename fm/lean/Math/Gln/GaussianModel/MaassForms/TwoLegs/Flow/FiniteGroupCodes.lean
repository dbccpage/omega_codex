import Gln.GaussianModel.MaassForms.TwoLegs.Covers.LargeCovers
import Gln.GaussianModel.Foundations.Motives.NumberFields.Cover.FrobeniusClasses

noncomputable section
namespace Maass.Legs.Flowing
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Filter Topology MeasureTheory

variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Z : Flow} {G : Type} [Group G]

structure IsTwisted (D : PrimeDivisors L Nat.Primes) (frob : Nat.Primes → G) (A : G → ℝ → L.Sub Unit) : Prop where
  uniformContinuous (g) : UniformContinuous (A g)
  cheap (g) : ∀ ε > 0, ∃ C, ∀ t, ∃ X, Bdl X ∧ dist X (A g t) ≤ ε ∧ ht X ≤ C * Real.exp t
  crosses (g) : ∀ ε > 0, ∃ h > 0, ∀ᶠ p in cofinite, ∀ t,
    placesOver D p {v | ε ≤ thickDist D (p, v) (h * Real.exp t) (A g t) (A (g * (frob p)⁻¹) (t + -Real.log p))} ≤ .ofReal ε

def Moves (N : Cover Θ Z) (A : G → ℝ → L.Sub Unit) (z : Z) (g : G) : Prop := ∀ g' t, N.act z (A g' t) = A (g' * g) (t + Z.pos z)

variable [HasCopies L]

theorem eventually_translates {ι : Type} [Finite ι] {θ : Classes Θ.primes Z} {A : Z → L.Sub ι} (h : θ.IsCode A) (full : θ.Full) :
    ∀ᶠ N in covers Θ, ∀ z, ∃ w, Z.pos w = N.1.pos z ∧ ∀ y, N.2.act z (A y) = A (y * w) := by
  filter_upwards [eventually_fieldOf_le h] with N le z
  by_cases! ne : ∀ z, Neutral (A z)
  · obtain ⟨Z', i, ρ, -, -, pos, -, act, -⟩ := CodeSymmetries.out θ h
    exact ⟨i (Z'.real (N.1.pos z)), by simp [pos], fun y => by rw [← act, ρ.const _ (ne y), N.2.act.const _ (ne y)]⟩
  obtain ⟨Ω, cl⟩ := exists_isClosure Θ
  obtain ⟨Z', i, M, e, -, pos, act, fixed⟩ := h.exists_above ne cl
  obtain ⟨g, k⟩ := M.act.action.conjugate (M.act (Z'.real (N.1.pos z))).toSitedFieldEmbedding.toPoint ((N.2.act z).restrict (e.le.trans le)).toSitedFieldEmbedding.toPoint
    fun _ _ X m => N.2.apply_eq M (by simp) (by rwa [M.act.fixed_action, fixed full] at m)
  refine ⟨i (g * Z'.real (N.1.pos z)), by simp [pos, Z'.mem_ker.1 g.2], fun y => ?_⟩
  obtain ⟨X, x⟩ := M.field.exists_incl (e.ge (fieldOf_self A y))
  have : N.2.act z (M.field.incl X) = M.act _ (M.field.incl (M.act.action g X)) := k X
  rwa [M.act.incl_action, x, act, act, mul_assoc, ← map_mul] at this

variable [Finite G] {frob : Nat.Primes → G} {A B : G → ℝ → L.Sub Unit}

section
variable [TopologicalSpace G] [DiscreteTopology G]

variable (Θ frob) in
def classes : Classes Θ.primes (.prod G) :=
  ⟨.univ, fun x => (Flow.prodEquiv G).symm (.ofAdd (Real.log x.1), frob x.1), .univ,
    (Measurable.of_discrete (f := fun p : Nat.Primes => (Flow.prodEquiv G).symm (.ofAdd (Real.log p), frob p))).comp measurable_fst,
    fun _ => rfl, 1, exists_pos_eventually_le_window_univ _ one_pos⟩

omit [HasCopies L] in
theorem IsTwisted.isCode (a : IsTwisted Θ.primes frob A) : (classes Θ frob).IsCode fun z => A (Flow.snd G z) (Flow.pos _ z) where
  uniformContinuous := Metric.uniformContinuous_iff.2 fun ε e => by
    let := Fintype.ofFinite G
    obtain ⟨δ, d, k⟩ := (Metric.uniformContinuous_iff (f := fun t g => A g t)).1 (uniformContinuous_pi.2 a.uniformContinuous) ε e
    obtain ⟨η, h, o⟩ := Metric.mem_nhds_iff.1 ((map_continuous (Flow.snd G)).tendsto 1 ((isOpen_discrete {1}).mem_nhds (by simp)))
    refine ⟨min δ η, lt_min d h, fun x y l => ?_⟩
    rw [lt_min_iff] at l
    have : Flow.snd G x = Flow.snd G y := by
      simpa [mul_inv_eq_one] using o (a := x * y⁻¹) (by rw [Metric.mem_ball, ← dist_mul_right _ _ y]; simpa using l.2)
    exact this ▸ (dist_pi_lt_iff e).1 (k ((Flow.abs_pos_sub_le _ x y).trans_lt l.1)) _
  cheap ε e := by
    choose C h using fun g => a.cheap g ε e
    obtain ⟨M, l⟩ := Finite.exists_le C
    exact ⟨M, fun z => (h (Flow.snd G z) (Flow.pos _ z)).imp fun _ k => ⟨k.1, k.2.1, k.2.2.trans (mul_le_mul_of_nonneg_right (l _) (Real.exp_nonneg _))⟩⟩
  crosses := Motives.Fields.Sharp.crosses fun ε e => by
    choose h pos k using fun g => a.crosses g ε e
    obtain ⟨g, l⟩ := Finite.exists_min h
    refine ⟨h g, pos g, fun z => (k (Flow.snd G z)).mono fun p k => (k (Flow.pos _ z)).trans' (measure_mono fun v m => ?_)⟩
    exact le_trans m (monotone_thickDist _ _ _ (mul_le_mul_of_nonneg_right (l _) (Real.exp_nonneg _)))

end

theorem IsTwisted.eventually_mem (a : IsTwisted Θ.primes frob A) : ∀ᶠ N in covers Θ, ∀ g t, N.2.field (A g t) := by
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  exact (eventually_fieldOf_le a.isCode).mono fun N le g t => (fieldOf_le.1 le).2 ((Flow.prodEquiv G).symm (.ofAdd t, g))

theorem IsTwisted.eventually_moves (a : IsTwisted Θ.primes frob A) (b : IsTwisted Θ.primes frob B) :
    ∀ᶠ N in covers Θ, ∀ z, ∃ g, Moves N.2 A z g ∧ Moves N.2 B z g := by
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  filter_upwards [a.eventually_mem, b.eventually_mem, eventually_translates (a.isCode.sum b.isCode) (most_iff.2 (.of_forall fun _ => trivial))] with N ma mb h z
  obtain ⟨w, pos, e⟩ := h z
  simp only [(N.2.act z).map_prod (ma _ _) (mb _ _), prod_eq_prod] at e
  simp only [Moves, ← pos, ← forall_and]
  exact ⟨Flow.snd G w, fun g t => e ((Flow.prodEquiv G).symm (.ofAdd t, g))⟩

theorem IsTwisted.likely_period (a : IsTwisted Θ.primes frob A) (N : Cover Θ Z) (m : ∀ g t, N.field (A g t)) {g σ : G} {t} (ne : A g t ≠ A (g * σ) t) :
    ∀ᶠ x in likely Θ.primes, ∀ z ∈ N.act.periods x.2, Z.pos z = Real.log x.1 → ¬Moves N A z (frob x.1 * σ) := by
  have d := half_pos (dist_pos.2 ne)
  have near : ∀ᶠ x in likely Θ.primes, dist (val x.2 (A g t)) (val x.2 (A (g * (frob x.1)⁻¹) (t + -Real.log x.1))) < dist (A g t) (A (g * σ) t) / 2 := by
    refine likely_iff.2 (ENNReal.nhds_zero_basis.tendsto_right_iff.2 fun e e0 => ?_)
    obtain ⟨ε, -, p, l⟩ := ENNReal.lt_iff_exists_real_btwn.1 e0
    obtain ⟨h, -, k⟩ := a.crosses g _ (lt_min (ENNReal.ofReal_pos.1 p) d)
    refine k.mono fun p k => (((k t).trans' (measure_mono fun v n => ?_)).trans (ENNReal.ofReal_le_ofReal (min_le_left ..))).trans_lt l
    exact (min_le_right ..).trans ((not_lt.1 n).trans (le_locDist ..))
  filter_upwards [near, (N.unramified (m g t) (m (g * σ) t)).eventually_const_lt (half_lt_self (dist_pos.2 ne))] with x near far z per pos moves
  rw [← per _ _ (m (g * (frob x.1)⁻¹) _), moves, pos] at near
  exact far.not_gt (by simpa [mul_assoc] using near)

theorem eventually_subgroup {ι : Type} [Countable ι] {A : ι → G → ℝ → L.Sub Unit} (a : ∀ i, IsTwisted Θ.primes frob (A i)) {σ : G}
    (two : ∀ g, g = 1 ∨ g = σ) : ∀ᶠ N in covers Θ, (∀ i g t, N.2.field (A i g t)) ∧ ∃ H : Subgroup N.1, IsClosed (H : Set N.1) ∧ H.index ∣ 2 ∧
      (∀ z ∈ H, ∀ i, Moves N.2 (A i) z 1) ∧
      ∀ᶠ x in likely Θ.primes, ∀ z ∈ N.2.act.periods x.2, N.1.pos z = Real.log x.1 → (z ∈ H ↔ frob x.1 = 1 ∨ H = ⊤) := by
  filter_upwards [eventually_countable_forall.2 fun i => (a i).eventually_mem,
    eventually_countable_forall.2 fun i => eventually_countable_forall.2 fun j => (a i).eventually_moves (a j)]
  rintro ⟨Z, N⟩ m pair
  dsimp only at m pair ⊢
  have all z : (∀ i, Moves N (A i) z 1) ∨ ∀ i, Moves N (A i) z σ := by
    by_contra! n
    obtain ⟨⟨i, x⟩, j, y⟩ := n
    obtain ⟨g, k, l⟩ := pair i j z
    obtain rfl | rfl := two g <;> contradiction
  have mul {z z' g g' i} (h : Moves N (A i) z g) (h' : Moves N (A i) z' g') : Moves N (A i) (z * z') (g * g') := fun k t => by
    rw [N.act.mul_apply _ _ (m ..), h, h', mul_assoc, add_assoc, Z.pos_mul]
  have sq : σ * σ = 1 := (two (σ * σ)).elim id fun e => e.trans (mul_eq_left.1 e)
  let H : Subgroup Z := ⟨⟨⟨{z | ∀ i, Moves N (A i) z 1}, fun h h' i => by simpa using mul (h i) (h' i)⟩, fun i g t => by simp [m]⟩,
    fun {z} h i g t => by simpa [m] using congrArg (N.act z⁻¹ ·) (h i g (t + -Z.pos z)).symm⟩
  refine ⟨m, H, ?_, Subgroup.index_dvd_two_iff.2 ?_, fun _ => id, ?_⟩
  · change IsClosed {z | ∀ i g t, _ = _}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun g => isClosed_iInter fun t =>
      isClosed_eq (N.act.continuous (m ..)) (((a i).uniformContinuous _).continuous.comp (by fun_prop))
  all_goals by_cases! top : ∀ z, z ∈ H
  · exact ⟨1, fun _ => .inr (top _)⟩
  · exact top.imp fun z n y => (all y).symm.imp_left fun h i => sq ▸ mul (h i) ((all z).resolve_left n i)
  · exact .of_forall fun _ z _ _ => iff_of_true (top z) (.inr (H.eq_top_iff'.2 top))
  obtain ⟨w, n⟩ := top
  obtain ⟨i, g, t, ne⟩ : ∃ i g t, A i g t ≠ A i (g * σ) t := by
    by_contra! e; exact n fun i g t => by rw [(all w).resolve_left n i, ← e, mul_one]
  filter_upwards [(a i).likely_period N (m i) ne] with x k z per pos
  rw [or_iff_left fun e : H = ⊤ => n (e ▸ trivial)]
  exact ⟨fun h => (two _).resolve_right fun e => k z per pos (by rw [e, sq]; exact h i),
    fun e => (all z).resolve_right fun h => k z per pos (by rw [e, one_mul]; exact h i)⟩

end Maass.Legs.Flowing
