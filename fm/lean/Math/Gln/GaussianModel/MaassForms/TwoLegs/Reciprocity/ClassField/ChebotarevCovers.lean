import Gln.GaussianModel.MaassForms.TwoLegs.Reciprocity.ClassField.PrimeIdealClasses
import Gln.GaussianModel.MaassForms.TwoLegs.Covers.LargeCovers

noncomputable section
namespace Maass.Legs.ReciprocityClassField.ClassField
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Filter Topology MeasureTheory

variable {L : Lin} [World L] {Θ : Integers.Theta L} {Y Z Z' : Flow} {ι : Type} [Finite ι] {X : L.Sub ι} {N : Cover Θ Z} {M : Cover Θ Z'} {E : SubField L} {z : Z} {ε : ℝ}

variable (N E) in
def fixingSubgroupOfFlow : Subgroup Z := .comap Z.phase
  { carrier := {g | ∀ (κ : Type) [Finite κ] (X : L.Sub κ), E X → N.field X → N.act g X = X}
    one_mem' _ _ _ _ := N.act.one_apply
    mul_mem' a b _ _ _ e m := by rw [N.act.mul_apply _ _ m, a _ _ e m, b _ _ e m]
    inv_mem' {g} a _ _ X e m := by nth_rw 1 [← a _ _ e m]; simp [m, N.act.one_apply] }

theorem mem_fixers : z ∈ fixingSubgroupOfFlow N E ↔ ∀ (κ : Type) [Finite κ] (X : L.Sub κ), E X → N.field X → N.act (Z.phase z) X = X := .rfl

theorem phase_eq (h : Z.pos z = 0) : Z.phase z = z := by simp [Flow.phase_apply, h]

@[simp] theorem phase_real (t) : Z.phase (Z.real t) = 1 := by simp [Flow.phase_apply, ← Z.real_add]

theorem real_mem_fixingSubgroupOfFlow (t) : Z.real t ∈ fixingSubgroupOfFlow N E := mem_fixers.2 fun _ _ _ _ m => by rw [phase_real, N.act.one_apply m]

theorem phase_mem_fixingSubgroupOfFlow : Z.phase z ∈ fixingSubgroupOfFlow N E ↔ z ∈ fixingSubgroupOfFlow N E := mul_mem_cancel_left (real_mem_fixingSubgroupOfFlow _)

theorem act_fixingSubgroupOfFlow (h : z ∈ fixingSubgroupOfFlow N E) (e : E X) (m : N.field X) : N.act z X = N.act (Z.real (Z.pos z)) X := by
  nth_rw 1 [← Z.real_mul_phase z, Z.real_comm, N.act.mul_apply _ _ m, h _ X e m]

theorem mem_of_fixingSubgroupOfFlow [HasCopies L] (lo : Θ.field ≤ E) (hi : E ≤ N.field) (m : N.field X) (h : ∀ g ∈ fixingSubgroupOfFlow N E, Z.pos g = 0 → N.act g X = X) : E X :=
  N.facts.intermediate lo hi m fun g k => h g (mem_fixers.2 fun _ _ X e _ => (phase_eq g.2).symm ▸ k _ X e) g.2

variable [Sheaves L] [Places L]

variable (N) in
structure Frob (x : PrimePlace L) (u : Z) : Prop where
  period : u ∈ N.act.periods x.2
  pos : Z.pos u = Real.log x.1

theorem Frob.map {x f} (h : Frob N x z) (r : Restricts N M f) : Frob M x (f z) := ⟨r.periods h.1, (r.pos_eq z).trans h.2⟩

variable [HasCopies L]

variable (N) in
theorem exists_frob : ∀ᶠ x in likely Θ.primes, ∃ u, Frob N x u := N.exists_period.mono fun _ => .imp fun _ h => ⟨h.1, h.2⟩

variable (N) in
theorem frob_unique (lie : Z.Lie) : ∀ᶠ x in likely Θ.primes, ∀ u w, Frob N x u → Frob N x w → u = w := by
  obtain ⟨V, o, lie⟩ := lie
  obtain ⟨r, p, ball⟩ := Metric.mem_nhds_iff.1 o
  exact (Square.small_inertia N p).mono fun x h u w a b => div_eq_one.1 <| (lie (Square.periodGroup N x.2 ⊓ Z.ker)
    fun g m => ball (h g m.1 1 (Square.periodGroup N _).one_mem (by simpa using m.2))).le ⟨div_mem (H := Square.periodGroup N _) a.1 b.1, by simp [a.2, b.2]⟩

variable (N) in
theorem exists_lie_sub {V : Set Z} (h : V ∈ 𝓝 1) : ∃ (Z' : Flow) (M : Cover Θ Z') (f : Z.Hom Z'), Z'.Lie ∧ Restricts N M f.1 ∧ (∀ g, f g = 1 → g ∈ V) ∧
    ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, N.field X → (∀ g, f g = 1 → N.act g X = X) → M.field X := by
  obtain ⟨Z', f, lie, ker⟩ := exists_lie_hom h
  obtain ⟨M, mem, act⟩ := N.exists_quotient f
  exact ⟨Z', M, f, lie, ⟨fun _ _ _ m => (mem.1 m).1, f.surjective, f.pos_map, act⟩, ker, fun a b => mem.2 ⟨a, b⟩⟩

variable (N) in
theorem dense_frob {Q : Z → Prop} (h : ∀ᶠ x in most Θ.primes, ∀ u, Frob N x u → ∀ g, Q (g * u * g⁻¹)) {V} (o : V ∈ 𝓝 z) :
    ∀ᶠ t in atTop, ∃ u, Q u ∧ u * Z.real (-t) ∈ V := by
  obtain ⟨r, p, ball⟩ := Metric.mem_nhds_iff.1 o
  obtain ⟨Y, f, M, lie, δ, d, lift, near⟩ := Square.exists_lie_near N p
  refine (M.dense_periods lie (Q := fun w => ∃ u, (∀ g, Q (g * u * g⁻¹)) ∧ dist (f u) w < δ) ?_ (f z) d).mono fun t ⟨v, w, ⟨u, q, a⟩, c, b⟩ => ?_
  · filter_upwards [h, most_le_likely (near.and (exists_frob N))] with x h ⟨near, u, a⟩ w b e using ⟨u, h u a, near u a.1 w b (a.2.trans e.symm)⟩
  obtain ⟨y, c, l⟩ := lift z (u * Z.real (-t)) w c (by
    rw [map_mul, f.map_real]
    linarith [dist_triangle (f u * Y.real (-t)) (v * Y.real (-t)) w, dist_mul_right (f u) v (Y.real (-t))])
  obtain ⟨g, rfl⟩ := isConj_iff.1 c.symm
  exact ⟨_, q g, ball (by rwa [Metric.mem_ball, mul_assoc, ← Z.real_comm, ← mul_assoc, dist_mul_right, mul_assoc, dist_mul_left])⟩

omit [HasCopies L] in
theorem real_mem_of_open {T : Subgroup Z} (o : IsOpen (T : Set Z)) (t) : Z.real t ∈ T :=
  ((IsClopen.preimage ⟨T.isClosed_of_isOpen o, o⟩ Z.continuous_real).eq_univ ⟨0, by simp⟩).superset (Set.mem_univ t)

open scoped Classical in
variable (N) in
theorem exists_share (lie : Z.Lie) : ∃ Fr : ℕ → Z, (∀ᶠ x in likely Θ.primes, ∀ u, Frob N x u → IsConj (Fr x.1) u) ∧
    ∀ (T : Subgroup Z), T.Normal → IsOpen (T : Set Z) → ∀ ℓ ≥ 0, ∀ᶠ P in atTop, T.index * ∑ p ∈ primesIn ℓ P with Fr p.1 ∈ T, Real.log p / p ≤ ℓ + 3 := by
  obtain ⟨_, Fr, pos, conj, -, cheb⟩ := HasFrobenius.out N lie
  refine ⟨Fr, ?_, fun T normal o ℓ l => ?_⟩
  · filter_upwards [conj, frob_unique N lie] with x ⟨w, m, c⟩ e u a
    rwa [e u w a ⟨m, by obtain ⟨g, rfl⟩ := isConj_iff.1 c; simp [pos]⟩]
  by_cases z : T.index = 0
  · exact .of_forall fun _ => by simp [z]; linarith
  have : T.FiniteIndex := ⟨z⟩
  have := Fintype.ofFinite (Z ⧸ T)
  obtain ⟨f, one, zero, k, bd⟩ := exists_continuous_one_zero_of_isCompact (isCompact_Icc (a := 0) (b := ℓ)) (isOpen_Ioo (a := -1) (b := ℓ + 1)).isClosed_compl
    (Set.disjoint_compl_right_iff_subset.2 (Set.Icc_subset_Ioo (by simp) (by simp)))
  let g := (T : Set Z).indicator (f <| Z.pos ·)
  have c : Continuous g := IsClopen.continuous_indicator ⟨T.isClosed_of_isOpen o, o⟩ (by fun_prop)
  have s : HasCompactSupport g := .of_support_subset_isCompact (Z.isCompact_preimage_pos k) fun _ h => subset_tsupport _ (Set.indicator_apply_ne_zero.1 h).2
  have mass : T.index * ∫ z, g z < ℓ + 3 := calc
    _ = ∫ z, ∑ a : Z ⧸ T, g ((Z.phase a.out)⁻¹ * z) := by
      rw [integral_finsetSum _ fun a _ => (c.integrable_of_hasCompactSupport s).comp_mul_left _]; simp [integral_mul_left_eq_self, Subgroup.index]
    _ = ∫ z, f (Z.pos z) := by
      have e (a : Z ⧸ T) : (Z.phase a.out : Z ⧸ T) = a := by simp [Flow.phase_apply, real_mem_of_open o]
      simp [g, Set.indicator_apply, ← QuotientGroup.eq, e]
    _ = ∫ t in Set.Ioo (-1) (ℓ + 1), f t := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun _ m => zero m, ← integral_map (by fun_prop) (by fun_prop), Z.measurePreserving_pos.map_eq]
    _ ≤ ∫ _ in Set.Ioo (-1) (ℓ + 1), 1 := integral_mono_of_nonneg (.of_forall fun t => (bd t).1) (integrable_const _) (.of_forall fun t => (bd t).2)
    _ < _ := by simp; constructor <;> linarith
  refine (((cheb g c s fun x y => by simp [g, Set.indicator_apply, normal.mem_comm_iff (a := x), add_comm]).const_mul _).eventually_le_const mass).mono
    fun P => le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  refine le_of_eq_of_le (Finset.sum_congr rfl fun p m => ?_) (Summable.sum_le_tsum _ (fun p _ => mul_nonneg (weight_pos p).le (Set.indicator_nonneg (fun _ _ => (bd _).1) _))
    (summable_of_ne_finset_zero (s := primesIn (ℓ + 2) (P - 1)) fun p m => mul_eq_zero_of_right _ (Set.indicator_apply_eq_zero.2 fun _ => zero fun i => m ?_)))
  · simp only [Finset.mem_filter, mem_primesIn, Set.mem_Ico] at m
    rw [show g _ = 1 from (Set.indicator_of_mem (T.mul_mem m.2 (real_mem_of_open o _)) _).trans (one (by simp [pos]; grind)), mul_one]
  · simp [pos] at i ⊢; grind

variable {θ : Classes Θ.primes Y} (s : Spread θ) {c d : Y}

namespace Spread

variable (N) in
def rel : Subgroup (Z × Y) where
  carrier := {p | Z.pos p.1 = Y.pos p.2 ∧ ∀ (ι : Type) [Finite ι] (X : L.Sub ι), classField θ X → N.field X → N.act p.1 X = s.act p.2 X}
  one_mem' := ⟨by simp, fun _ _ _ a b => (N.act.one_apply b).trans (s.act.one_apply a).symm⟩
  mul_mem' {p _} h k := ⟨by simp [h.1, k.1], fun _ _ X a b => by
    rw [Prod.fst_mul, N.act.mul_apply _ _ b, k.2 _ _ (h.2 _ X a b ▸ s.act.mem _ a) (N.act.mem _ b), h.2 _ X a b, s.act.apply_apply _ _ a]; rfl⟩
  inv_mem' {p} h := ⟨by simp [h.1], fun _ _ X a b => by
    obtain ⟨w, -, e⟩ := Square.exists_act_eq (le_inf le_classField N.le) inf_le_right ((s.act p.2⁻¹).restrict inf_le_left) (fun _ _ _ => s.act.const _) (s.act_theta _)
    have m : N.field (s.act p.2⁻¹ X) := (show N.act w X = s.act p.2⁻¹ X from e ⟨a, b⟩) ▸ N.act.mem w b
    simpa [m, a, Acts.one_apply] using congrArg (N.act p.1⁻¹ ·) (h.2 _ _ (s.act.mem _ a) m).symm⟩

variable {s} in
theorem rel_act (h : (z, c) ∈ s.rel N) (a : classField θ X) (b : N.field X) : N.act z X = s.act c X := h.2 _ X a b

variable {s} in
theorem rel_pos (h : (z, c) ∈ s.rel N) : Z.pos z = Y.pos c := h.1

variable (N) in
theorem surjective (c) : ∃ z, (z, c) ∈ s.rel N :=
  (Square.exists_act_eq (le_inf le_classField N.le) inf_le_right ((s.act c).restrict inf_le_left) (fun _ _ _ => s.act.const _) (s.act_theta _)).imp
    fun _ h => ⟨h.1, fun _ _ _ a b => h.2 ⟨a, b⟩⟩

theorem near_class (a : classField θ X) (b : N.field X) (e : 0 < ε) :
    ∀ᶠ x in most Θ.primes, x ∈ θ.given → ∀ u, Frob N x u → dist (N.act u⁻¹ X) (s.act (θ.cls x)⁻¹ X) < ε := by
  filter_upwards [most_le_likely (N.dist_period b (half_pos e)), eventually_inf_principal.1 (((s.isCode_act a).tendsto_val 1).eventually_lt_const (half_pos e))]
    with x h k g u f
  obtain ⟨z, r⟩ := s.surjective N (θ.cls x)⁻¹
  have := h u f.1 z (by simp [rel_pos r, f.2, θ.pos_cls])
  rw [← (N.act u⁻¹).dist_eq b (N.act.mem _ b), N.act.apply_apply _ _ b, mul_inv_cancel_right, rel_act r a b] at this
  rw [s.act.one_apply a, one_mul] at k
  linarith [k g]

theorem le_of_split [Finite Z.ker] (split : ∀ᶠ x in most Θ.primes, x ∈ θ.given → Frob N x (Z.real (Real.log x.1))) :
    N.field ≤ classField θ ∧ ∀ c, (Z.real (Y.pos c), c) ∈ s.rel N := by
  obtain ⟨A, m, fin, inj⟩ := N.exists_primitive
  obtain ⟨θ', all, code⟩ := N.exists_classes m inj
  replace code := code m fin
  have a : θ.IsCode fun c => N.act (Z.real (Y.pos c)) A := isCode_comp code (Z.ofLine.comp Y.toLine.1) (fun _ => Z.pos_real _) fun ε e => by
    filter_upwards [split, N.asymptotic m inj most_le_likely (θ := θ'.cls) (by simpa [all, N.act.one_apply m] using code.tendsto_val 1)
      (Metric.ball_mem_nhds 1 e)] with x h k g
    exact ⟨by simp [all], by rw [← dist_mul_left (θ'.cls x)⁻¹, inv_mul_cancel]; exact k (Z.real (Y.pos _)) (θ.pos_cls x ▸ (h g).1) (by simp [Classes.pos_cls])⟩
  have real {z c} (r : (z, c) ∈ s.rel N) : z = Z.real (Y.pos c) := inj <| by
    simpa [m, N.act.one_apply] using (rel_act r (code_mem a 1) (N.act.mem _ m)).trans (s.act_code a c 1)
  refine ⟨fun _ _ X x => (N.facts.intermediate (le_inf (le_classField (θ := θ)) N.le) inf_le_right x fun g k => ?_).1, fun c => (s.surjective N c).elim fun z r => real r ▸ r⟩
  have : g.1 = 1 := inj ((k _ A ⟨by simpa [N.act.one_apply m] using code_mem a 1, m⟩).trans (N.act.one_apply m).symm)
  simp [this, N.act.one_apply x]

end Spread
end Maass.Legs.ReciprocityClassField.ClassField
