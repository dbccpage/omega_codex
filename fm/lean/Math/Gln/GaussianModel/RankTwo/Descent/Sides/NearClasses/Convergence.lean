import Gln.GaussianModel.RankTwo.Descent.Sides.NearClasses.ShallowField
import Gln.GaussianModel.RankTwo.Descent.Sides.NearClasses.FormulaLimits
import Gln.GaussianModel.RankTwo.Descent.Sides.NearModuleModels
import Gln.GaussianModel.RankTwo.Descent.DirectImage.ModelSpecialisation

noncomputable section
namespace RankTwoForms.Descent.Near
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology MeasureTheory Surf Points
open scoped RealInnerProductSpace

section
variable {k : Lin} [Tensor k] [Complete k] {T : Surf k} {X Y : ℕ → Sys (Fun k)} {d : ℕ → Fin 2 → ℝ} {a : Fin 2 → ℝ} {ε : ℝ}

theorem terms_le (c : T.V.family.Converges Y) (same : T.V.family.cls Y = T.V.family.cls X) (t : Tendsto d (hyperfilter ℕ) (𝓝 a))
    (h : ∀ᶠ n in hyperfilter ℕ, T.Fixed (X n) ∧ (T.cls (X n)).1 ≤ d n) (e : 0 < ε) : ∀ᶠ n in hyperfilter ℕ,
    (∀ i, (T.cls (Y n)).1 i ≤ (T.cls (X n)).1 i + ε) ∧ dot (T.cls (Y n)) (T.cls (Y n)) ≤ dot (T.cls (X n)) (T.cls (X n)) + ε := by
  have key {u v : ℕ → ℝ} {w} (s : Tendsto v (hyperfilter ℕ) (𝓝 w)) (h : ∀ c, (∀ᶠ n in hyperfilter ℕ, u n ≤ c) → w ≤ c) : ∀ᶠ n in hyperfilter ℕ, v n ≤ u n + ε := by
    filter_upwards [s.eventually_le_const (lt_add_of_pos_right _ (half_pos e)), Ultrafilter.eventually_not.2 (mt (h (w - ε / 2)) (by linarith))] with n a b
    linarith
  refine (eventually_all.2 fun i => key ((tendsto_fst_proj c).apply_nhds i) fun v l => ?_).and (key (w := T.V.family.dot (T.V.family.cls X) (T.V.family.cls X)) ?_
    (rational_of_fixed t h).2.2)
  · obtain ⟨r, l, -⟩ := rational_of_fixed (t.update i (tendsto_const_nhds (x := v))) ((h.and l).mono fun n h => ⟨h.1.1, le_update_iff.2 ⟨h.2, fun j _ => h.1.2 j⟩⟩)
    simpa [same, Varieties.degree_cls r] using l i
  · exact same ▸ (c.tendsto_dot c).congr fun n => by rw [dot_cls, ← Varieties.dot_apply]; exact (congrArg _ (one_pow 2)).trans (div_one _)

theorem squeeze {J : Type*} {l : Filter J} {β γ : J → T.SystemClass₂} {d : J → Fin 2 → ℝ} {ν : T.SystemClass₂} (t : Tendsto γ l (𝓝 ν)) (n : Nef ((a, 0) - ν))
    (deg : ∀ ε > 0, ∀ᶠ j in l, (∀ i, (γ j).1 i ≤ (β j).1 i + ε) ∧ (β j).1 ≤ d j ∧ d j 0 + d j 1 ≤ ν.1 0 + ν.1 1 + ε)
    (sq : ∀ Z, T.Fixed Z → ∀ ε > 0, ∀ᶠ j in l, dot (γ j + T.cls Z) (γ j + T.cls Z) ≤ dot (β j + T.cls Z) (β j + T.cls Z) + ε) :
    Tendsto d l (𝓝 ν.1) ∧ Tendsto β l (𝓝 ν) := by
  have s : Tendsto (fun j => (d j, (β j).1)) l (𝓝 (ν.1, ν.1)) := Metric.tendsto_nhds.2 fun ε e => by
    have p : 0 < ε / 4 := by positivity
    filter_upwards [deg _ p, Metric.tendsto_nhds.1 t.fst_nhds _ p] with j
    simp only [Prod.dist_eq, max_lt_iff, dist_pi_lt_iff e, dist_pi_lt_iff p, Pi.le_def, Fin.forall_fin_two, Real.dist_eq, abs_lt]
    grind only
  refine ⟨s.fst_nhds, (Prod.tendsto_iff ..).2 ⟨s.snd_nhds, Metric.tendsto_nhds.2 fun ε e => ?_⟩⟩
  obtain ⟨Z, z, h⟩ := n.exists_near (show 0 < ε / 4 by positivity)
  have h : ‖ν.2 + (T.cls Z).2‖ < ε / 4 := by simpa [add_comm] using (norm_snd_le _).trans_lt h
  have u := (s.snd_nhds.add_const (T.cls Z).1).apply_nhds
  have v := t.add_const (T.cls Z)
  filter_upwards [sq Z z ((ε / 4) ^ 2) (by positivity), (((u 0).mul (u 1)).sub ((v.dot v).div_const 2)).eventually_le_const (u := (ε / 4) ^ 2)
    (by rw [dot_self, Prod.fst_add, Prod.snd_add]; nlinarith [norm_nonneg (ν.2 + (T.cls Z).2)])] with j a b
  rw [dot_self (β j + _), Prod.fst_add, Prod.snd_add] at a
  have : ‖(β j).2 + (T.cls Z).2‖ ≤ ε / 2 := le_of_sq_le_sq (by nlinarith) (by positivity)
  rw [← dist_add_right _ _ (T.cls Z).2]
  exact (dist_le_norm_add_norm ..).trans_lt (by linarith)

end

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {A : Coeff S} {B : Shallow S} {x : A.Spec B.coeff} {U : Set Lattices.Lat} {s : ℝ × ℝ}
  {X X' : ℕ → ℕ → Sys (Fun A.k)} {Y Y' : ℕ → ℕ → Sys (Fun B.K)}

abbrev terms : Filter (ℕ × ℕ) := atTop.curry (hyperfilter ℕ)

structure Models (x : A.Spec B.coeff) (s : ℝ × ℝ) (U : Set Lattices.Lat) (X : ℕ → ℕ → Sys (Fun A.k)) (Y : ℕ → ℕ → Sys (Fun B.K)) : Prop where
  deep (n) : A.surf.V.family.Converges (X n)
  le (n m) : (X n m).kernel ≤ (X n m).source
  shallow (n) : B.coeff.surf.V.family.Converges (Y n)
  same (n) : B.coeff.surf.V.family.cls (Y n) = B.coeff.surf.V.family.cls fun m => Fun.sys x.point (X n m)
  degree : ∀ ε > 0, ∀ᶠ n in atTop, ∑ i, (A.surf.proj (A.surf.V.family.cls (X n))).1 i ≤ ∑ i, nearDegrees s U i + ε
  typed : ∀ ε > 0, ∀ᶠ n in atTop, ∀ᶠ z in atTop.curry late, ∀ᶠ m in hyperfilter ℕ, ∃ Z, B.Q.Typed s Z U z.1 z.2 ε ∧
    dist (B.coeff.surf.cls Z) (B.coeff.surf.cls (Y n m)) ≤ ε

namespace Models
variable (h : Models x s U X Y)
include h

theorem takes (n) : ∀ᶠ m in hyperfilter ℕ, x.Takes (A.surf.cls (X n m)) (B.coeff.surf.cls (Fun.sys x.point (X n m))) :=
  (h.deep n).term.mono fun m p => x.takes_cls p (h.le n m)

theorem takes_terms : ∀ᶠ j in terms, x.Takes (A.surf.cls (X j.1 j.2)) (B.coeff.surf.cls (Fun.sys x.point (X j.1 j.2))) :=
  eventually_curry_iff.2 (.of_forall h.takes)

variable (s0 : 0 < s.1 ∧ 0 < s.2) (u : MeasurableSet U)
include s0 u

theorem exists_shallow (h' : Models x s Uᶜ X' Y') : ∃ ν, B.Q.IsNear s U ν ∧ Tendsto (fun j => B.coeff.surf.cls (Y j.1 j.2)) terms (𝓝 ν) := by
  have other {δ} (d : 0 < δ) : ∀ᶠ z in atTop.curry late, ∃ Z, B.Q.Typed s Z Uᶜ z.1 z.2 δ :=
    (h'.typed δ d).exists.elim fun _ k => k.mono fun _ k => let ⟨_, Z, z, _⟩ := k.exists; ⟨Z, z⟩
  obtain ⟨ν, t⟩ : ∃ ν, Tendsto (fun j => B.coeff.surf.cls (Y j.1 j.2)) terms (𝓝 ν) := CompleteSpace.complete <| Metric.cauchy_iff.2 ⟨map_neBot, fun ε e => by
    obtain ⟨δ, k, d⟩ := ((eventually_curry_iff.1 (B.Q.fine_dist s0 u (show 0 < ε / 5 by positivity))).and eventually_mem_nhdsWithin).exists
    obtain ⟨n₀, a⟩ := eventually_atTop.1 (h.typed δ d)
    have near (n) (l : n₀ ≤ n) : ∀ᶠ m₀ in hyperfilter ℕ, ∀ᶠ m in hyperfilter ℕ, dist (B.coeff.surf.cls (Y n m)) (B.coeff.surf.cls (Y n₀ m₀)) ≤ ε / 5 :=
      let ⟨_, ⟨k, _, y⟩, a, b⟩ := ((k.and (other d)).and ((a n₀ le_rfl).and (a n l))).exists
      a.mono fun _ ⟨_, z, p⟩ => b.mono fun _ ⟨_, z', q⟩ => k z' z y q p
    obtain ⟨m₀, b⟩ := (near n₀ le_rfl).exists
    refine ⟨Metric.closedBall (B.coeff.surf.cls (Y n₀ m₀)) (ε / 5 + ε / 5), eventually_curry_iff.2 (eventually_atTop.2 ⟨n₀, fun n l => ?_⟩),
      fun _ a _ b => (dist_triangle_right ..).trans_lt ((add_le_add a b).trans_lt (by linarith))⟩
    obtain ⟨_, a, b⟩ := ((near n l).and b).exists
    exact a.mono fun _ a => (dist_triangle ..).trans (add_le_add a b)⟩
  refine ⟨ν, fun ε e => ?_, t⟩
  obtain ⟨n, a, b⟩ := ((h.typed _ (half_pos e)).and (eventually_curry_iff.1 (Metric.tendsto_nhds.1 t _ (half_pos e)))).exists
  filter_upwards [eventually_curry_iff.1 (a.and (other e)), eventually_ge_atTop 0] with _ a a0
  refine a.mono fun _ ⟨a, Z', z'⟩ => ?_
  obtain ⟨m, ⟨Z, z, a⟩, b⟩ := (a.and b).exists
  exact ⟨Z, Z', z.mono s0 a0 (by linarith), z', (dist_triangle ..).trans ((add_le_add a b.le).trans (add_halves ε).le)⟩

theorem tendsto {ν} (n : B.Q.IsNear s U ν) (t : Tendsto (fun j => B.coeff.surf.cls (Y j.1 j.2)) terms (𝓝 ν)) :
    Tendsto (fun j => (A.surf.cls (X j.1 j.2)).1) terms (𝓝 ν.1) ∧ Tendsto (fun j => B.coeff.surf.cls (Fun.sys x.point (X j.1 j.2))) terms (𝓝 ν) := by
  have k (n) := ((h.deep n).term.mono fun m p => x.isPoint.fixed p (rank_sysAt _ (h.le n m))).and ((h.takes n).mono fun _ h => h.fst_le)
  have d (n) := tendsto_fst_proj (h.deep n)
  refine squeeze t (n.compl s0 u).nef (fun ε e => eventually_curry_iff.2 ((h.degree _ (half_pos e)).mono fun j l => ?_))
    fun Z z ε e => eventually_curry_iff.2 (.of_forall fun j => ?_)
  · simp only [Fin.sum_univ_two, ← n.fst s0 u] at l
    filter_upwards [terms_le (h.shallow j) (h.same j) (d j) (k j) e, k j,
      (((d j).apply_nhds 0).add ((d j).apply_nhds 1)).eventually_le_const (l.trans_lt (add_lt_add_right (half_lt_self e) _))] with m a b c using ⟨a.1, b.2, c⟩
  · have c : B.coeff.surf.V.family.Converges fun _ => Z := ⟨z, .of_forall fun _ => z, fun _ => tendsto_const_nhds.congr fun _ => (div_one _).symm⟩
    filter_upwards [terms_le (X := (fun m => Fun.sys x.point (X j m)) * fun _ => Z) ((h.shallow j).mul c)
      (by rw [Varieties.cls_mul (h.shallow j).rational z, Varieties.cls_mul (rational_of_fixed (d j) (k j)).1 z, h.same]) ((d j).add_const (B.coeff.surf.cls Z).1)
      ((k j).mono fun m h => ⟨h.1.mul z, by simpa [cls_mul h.1 z] using h.2⟩) e, k j, (h.shallow j).term] with m a b c
    simpa only [Pi.mul_apply, cls_mul b.1 z, cls_mul (S := B.coeff.surf) c z] using a.2

omit s0 in
theorem exists_deep (h' : Models x s Uᶜ X' Y') (e : s = B.sides) : ∃ ν, IsNearSet x U (limUnder terms fun j => A.surf.cls (X j.1 j.2)) ν := by
  have s0 : 0 < s.1 ∧ 0 < s.2 := e ▸ B.sides_pos
  obtain ⟨ν, n, t⟩ := h.exists_shallow s0 u h'
  obtain ⟨_, n', t'⟩ := h'.exists_shallow s0 u.compl ((compl_compl U).symm ▸ h)
  obtain rfl := n'.unique s0 u.compl (n.compl s0 u)
  obtain ⟨a, b⟩ := h.tendsto s0 u n t
  obtain ⟨a', b'⟩ := h'.tendsto s0 u.compl n' t'
  obtain ⟨η, p, q⟩ := Coeff.Spec.Takes.converge h.takes_terms h'.takes_terms b b' a a'
  subst e
  rw [p.limUnder_eq]
  exact ⟨ν, u, n, .of_tendsto p b h.takes_terms, .of_tendsto q b' h'.takes_terms⟩

end Models

theorem exists_sets (H : HasImages S) (N : NearData A) : ∃ θ : ℚ → A.surf.SystemClass₂, ∀ (B : Shallow S) (x : A.Spec B.coeff) φ, Measurable φ → N.NearSidesAt x φ →
    ∀ q : ℚ, ∃ ν, IsNearSet x {Λ | q < φ Λ} (θ q) ν := by
  choose X₀ model using fun i n => H A.k A.f (N.Y i n) _ (N.nonneg i n) (N.degree i n) (N.sound i n)
  have some (i n) := model i n (N.sound i n).choose
  choose X m c using fun i n => exists_moves (some i n).rational
  refine ⟨fun q => limUnder terms fun j => A.surf.cls (X (q, true) j.1 j.2), fun B x φ u h q => ?_⟩
  have r (i n) := x.isPoint.rational (some i n).rational (some i n).le
  choose Y m' c' using fun i n => exists_moves (r i n)
  have k (i) : Models x B.sides (level φ i) (X i) (Y i) := by
    refine ⟨c i, fun n => (m i n).le, c' i, fun n => ?_, fun ε e => (h i ε e).mono fun n h => ?_, fun ε e => ?_⟩
    · rw [← (m' i n).cls_eq (r i n).over (c' i n).rational, ((m i n).point (some i n).le x.point).cls_eq (r i n).over (x.isPoint.rational (c i n).rational (m i n).le)]
    · simp only [← (m i n).cls_eq (some i n).rational.over (c i n).rational, proj_fst, Varieties.degree_cls (some i n).rational]
      exact (some i n).deg.trans (h.1.trans (by simp [nearDegrees]))
    · obtain ⟨δ, d, k⟩ := B.Q.typed_of_model (U := level φ i) B.sides_pos (by unfold level; measurability) e
      exact (h i δ d).mono fun n ⟨l, M₀, M, t, y⟩ => k _ M _ _ _ (N.nonneg i n) l
        ((model i n M₀).map x.point x.comm (Y' := (N.Y i n).map x.point) le_rfl rfl rfl fun J A δ _ => t J A δ) y (m' i n) (c' i n)
  have a := k (q, true); have b := k (q, false)
  simp only [level, iff_true, Bool.false_eq_true, iff_false] at a b
  exact a.exists_deep (measurableSet_lt measurable_const u) b rfl

end RankTwoForms.Descent.Near
