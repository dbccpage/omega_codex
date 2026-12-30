import Gln.GaussianModel.RankTwo.Arithmetic.Sampling.Defs
import Gln.GaussianModel.RankTwo.Arithmetic.Sampling.Values.LieCovers
import Gln.GaussianModel.RankTwo.Arithmetic.Sampling.Values.FrobeniusCongruence
import Gln.GaussianModel.RankTwo.Arithmetic.Sampling.Values.ApproximateRationality
import Gln.GaussianModel.RankTwo.Square.FarImages.TaylorTests

namespace RankTwoForms.Arithmetic.Values
open GaussianFoundations GaussianFoundations.Places GaussianFoundations.Motives GaussianFoundations.Integers RankTwoForms.Square Lin.Sub Filter Topology
open Real (log)

section
variable {L : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] {Θ : Integers.Theta L} [Nonempty Θ.Over] {ι κ : Type} [Finite ι] [Finite κ] {Z : Flow} {θ ε : ℝ}
  (Q : Square Θ) [Q.Crossings] [Q.Taylor] [Q.Reciprocity] {C : Closure Θ} {N : Cover Θ Z} {π : C.G →ₜ* Z} (f : Mat κ ι) {A B : L.Sub κ}
  {Y : L.Sub ι}

theorem exists_limit (a : C.field A) (b : Θ.field B) (y : C.field Y) (p : 0 < θ) : ∃ c, ∀ k, Tendsto (fun x : PrimePlace L =>
    exc (redAt x.2 (θ * Q.unit x) ((C.gal k A ⊓ Θ.tr x.1.frob B).map f)) (redAt x.2 (θ * Q.unit x) (C.gal k Y))) (most Θ.primes) (𝓝 c) := by
  have rat {P : Galois.SubField L} {A} (a : P A) : IsRat Θ P fun t => (A ⊓ Θ.tr t B).map f := ((IsRat.const a).inf (.tr b)).map f
  have mem t : Θ.field (Θ.tr t B) := Θ.cover.act.mem _ b
  have both t := C.field.inf a (C.le (mem t))
  refine ⟨Q.taylor θ 0 (fun t => (A ⊓ Θ.tr t B).map f) fun _ => Y, fun k => ?_⟩
  rw [← ((rat a).isFn C.le).taylor_emb ((IsRat.const y).isFn C.le) (fun t => C.field.map (both t)) (fun _ => y) (C.gal k) C.le
    (fun _ m => (C.gal.fixed_iff.1 m).2 k) p]
  convert tendsto_taylor Q (rat (A := C.gal k A) trivial) (.const (X := C.gal k Y) trivial) p using 4 with t
  rw [PHom.map_map _ _ (both t), PHom.map_inf _ a (C.le (mem t)), (C.gal.fixed_iff.1 (mem t)).2]

theorem exists_value (h : C.Contains N π) (a : C.field A) (b : N.field B) (y : Θ.field Y) (p : 0 < θ) (e : 0 < ε) :
    ∃ c, ∀ k, ∀ᶠ x in most Θ.primes, ∀ u ∈ N.act.periods x.2, N.posn u = x.1.frob →
      |exc (redAt x.2 (θ * Q.unit x) ((C.gal k A ⊓ N.act (π k * u) B).map f)) (redAt x.2 (θ * Q.unit x) Y) - c| ≤ ε := by
  obtain ⟨S, count, oA, oB, oY⟩ : ∃ S : Set Site, S.Countable ∧ On S A ∧ On S B ∧ On S Y := by
    obtain ⟨⟨_, a, oA⟩, ⟨_, b, oB⟩, _, y, oY⟩ := exists_on A, exists_on B, exists_on Y
    exact ⟨_, a.union (b.union y), On.inl oA, On.inr (On.inl oB), On.inr (On.inr oY)⟩
  have e' : 0 < ε / 3 := by positivity
  obtain ⟨E, E', m, m', o, o', compl, pos, rat⟩ := exists_event N b count oB e'
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt (mul_pos e' pos) (2 * Nat.card ι)
  obtain ⟨s, cross⟩ := exists_crossing Q N m' p d
  obtain ⟨R, r, lower, upper⟩ := rat (-s)
  have late := N.act.mem (Z.real s) m'
  obtain ⟨c, lim⟩ := exists_limit Q f a (B := Θ.tr (s, 0) R) (Θ.cover.act.mem _ r) (C.field.sup (C.le y) (C.field.pow (h.le late))) p
  have one : rk E + rk E' = 1 := by simpa [compl.sup_eq_top, compl.inf_eq_bot] using (rk_sup_add_inf E E').symm
  refine ⟨c / rk E, fun k => ?_⟩
  specialize lim k
  rw [PHom.map_sup _ (C.le y) (C.field.pow (h.le late)), PHom.map_pow _ (h.le late), h.gal k late, (C.gal.fixed_iff.1 y).2,
    N.act.apply_apply _ _ m'] at lim
  have hz : N.posn (Z.real s * π k) = (s, 0) := by rw [N.toLogPosition_mul, h.position_pi_eq_zero, add_zero, ← h.real, N.position_leg]; ext <;> simp
  have hB u : N.act (Z.real s * π k * u) (N.act (Z.real (-s)) B) = N.act (π k * u) B := by
    rw [N.act.apply_apply _ _ b, Z.real_neg, mul_assoc, inv_mul_cancel_left]
  replace oA : On S (C.gal k A) := (C.gal k).on a oA
  generalize Z.real s * π k = z, C.gal k A = A at lim hz hB oA ⊢
  filter_upwards [cross z hz, eventually_regular Q, Metric.tendsto_nhds.1 lim _ (mul_pos e' pos),
    most_le_likely ((N.unramified (N.act.mem z m) (N.act.mem z m')).eventually_const_lt (sub_lt_self _ d))] with x cross reg close apart u per hu
  have depth := mul_pos p reg.1
  have hR : Θ.tr x.1.frob (Θ.tr (s, 0) R) = N.act (z * u) R := (Θ.cover.act.apply_apply _ _ r).trans (Θ.cover.apply_eq N.toAbove (by simp [hz, hu]) r)
  have b' := N.act.mem (Z.real (-s)) b
  replace oB := N.act.on (π k * u) b oB
  have q := N.act.on (z * u) m o
  have q' := N.act.on (z * u) m' o'
  rw [← (N.act (z * u)).exc_apply_apply (by in_class) (N.le r), PHom.map_inf _ b' (by in_class), PHom.map_pow _ m, hB] at lower
  rw [← (N.act (z * u)).exc_apply_apply (N.le r) (by in_class), PHom.map_sup _ b' (by in_class), PHom.map_pow _ m', hB] at upper
  have expr (X X') : exc ((A ⊓ X).map f) ((A ⊓ X').map f) ≤ exc X X' := (excess_map_le₃ ..).trans (by simpa using excess_inf_inf A X A X')
  have key := abs_event_le (v := x.2) (a := θ * Q.unit x) (X := (A ⊓ N.act (π k * u) B).map f) (R := (A ⊓ N.act (z * u) R).map f) (η := ε / 3 * rk E)
    (δ := δ) (by in_class) oY q q' (N.act.on z m' o') (by rwa [(N.act _).rk_eq m, (N.act _).rk_eq m']) ?_ ?_ ?_
    ((reg.2.2.locDist_eq depth ..).ge.trans (cross u per hu))
  · rw [hR, Real.dist_eq] at close
    rw [(N.act _).rk_eq m] at key
    rw [sub_div' pos.ne', abs_div, abs_of_pos pos, div_le_iff₀ pos, abs_le]
    constructor <;> linarith [abs_le.1 key, abs_lt.1 close]
  · rw [← map_inf_pow (On.indep_compl ((On S).inf oA oB) q), inf_assoc]
    exact (expr ..).trans lower
  · refine (excess_mono₃ le_rfl ?_).trans ((expr ..).trans upper)
    grw [inf_le_inf_right _ (le_sup_left : A ≤ A ⊔ (N.act (z * u) E').pow κ)]
    rw [← inf_sup_pow (On.indep_compl oA q') (On.indep_compl oB q'), Lin.Sub.map_sup]
    exact sup_le_sup_left (by simpa using (map_inf_pow (Q := N.act (z * u) E') .top_left f).trans_le inf_le_right) _
  · have h := reg.2.2.rk_val_sup_le depth (N.act (z * u) E) (N.act (z * u) E')
    have k := rk_sup_add_inf (redAt x.2 (θ * Q.unit x) (N.act (z * u) E)) (redAt x.2 (θ * Q.unit x) (N.act (z * u) E'))
    rw [N.act.val_mul per m, N.act.val_mul per m'] at h
    rw [(N.act _).dist_eq m m'] at apart
    simp only [dist_eq_two_mul_excess, exc, Spec.rk_eq, (N.act _).rk_eq m, (N.act _).rk_eq m'] at apart k
    have : rk (E ⊔ E') = 1 := by simp [compl.sup_eq_top]
    linarith

omit [HasCopies L] in
theorem abs_le_of_near {v a c} {X X' : L.Sub ι} (h : |exc (redAt v a X') (redAt v a Y) - c| ≤ θ) (l : dist X X' ≤ ε - θ) :
    |exc (redAt v a X) (redAt v a Y) - c| ≤ ε :=
  (abs_sub_le ..).trans ((add_le_add ((abs_excess_sub_le_dist ..).trans (((redAt ..).dist_le ..).trans l)) h).trans_eq (sub_add_cancel ..))

theorem exists_uniform (h : C.Contains N π) (a : C.field A) (b : N.field B) (y : Θ.field Y) (p : 0 < θ) (e : 0 < ε) :
    ∃ c, ∀ᶠ x in most Θ.primes, ∀ k, ∀ u ∈ N.act.periods x.2, N.posn u = x.1.frob →
      |exc (redAt x.2 (θ * Q.unit x) ((C.gal k A ⊓ N.act (π k * u) B).map f)) (redAt x.2 (θ * Q.unit x) Y) - c| ≤ ε := by
  have e' : 0 < ε / 3 := by positivity
  refine (exists_value Q f h a b y p e').imp fun c l => ?_
  obtain ⟨s, cover⟩ := finite_cover_nhds fun k => (Metric.tendsto_nhds.1 ((C.gal.continuous a).tendsto k) _ e').and
    (Metric.tendsto_nhds.1 ((C.gal.continuous (h.le b)).tendsto k) _ e')
  filter_upwards [s.eventually_all.2 fun k _ => l k] with x l k u per hu
  obtain ⟨j, m, near, near'⟩ := Set.mem_iUnion₂.1 (cover.ge (Set.mem_univ k))
  refine abs_le_of_near (l j m u per hu) ((dist_map_le ..).trans ((dist_inf_inf ..).trans ?_))
  rw [N.act.dist_mul b b, ← h.gal k b, ← h.gal j b]
  linarith

theorem exists_cover (C : Closure Θ) (s : Finset C.Test) {V : Set C.G} (e : 0 < ε) (n : V ∈ 𝓝 1) :
    ∃ (Z : Flow) (N : Cover Θ Z) (π : C.G →ₜ* Z) (τ : Cls → Z), Z.Lie ∧ Set.range π = {z | N.posn z = 0} ∧ (∀ g, π g = 1 → g ∈ V) ∧
      (∀ t, N.leg (t, 0) = Z.real t) ∧ (∀ x, N.leg x = N.leg (x.1, x.2.1, 0)) ∧ (∀ c, N.posn (τ c) = (0, 0, rayClass c)) ∧
      ∀ z : Z, ∃ r > 0, ∀ T ∈ s, ∃ c, ∀ᶠ x in most Θ.primes, ∀ u ∈ N.act.periods x.2, N.posn u = x.1.frob →
        ∀ t g k, dist (N.leg t * π g * τ t.2.2) (z * (π k * u * (π k)⁻¹)) < r → |T.value Q x t g k - c| ≤ ε := by
  have e' : 0 < ε / 5 := by positivity
  choose κ _ f A B a b near using fun T : C.Test => T.isFunction.near _ e'
  obtain ⟨Z, N, π, lie, small, sub, dense⟩ := C.exists_lie (inter_mem n (s.eventually_all.2 fun T _ =>
    Metric.tendsto_nhds.1 ((C.gal.continuous (b T)).tendsto' 1 _ (C.gal.one_apply (b T))) _ e'))
  choose τ cls lift using sub.lift
  refine ⟨Z, N, π, τ, lie, sub.range, fun g h => (small g h).1, sub.real, sub.main, cls, fun z => Eventually.exists_gt (s.eventually_all.2 fun T m => ?_)⟩
  obtain ⟨Y, y, close⟩ := dense (b T) fun g h => (dist_comm ..).trans_le (h.2 T m).le
  obtain ⟨r₀, pos, cont⟩ := Metric.uniformContinuous_iff.1 (N.act.uniformContinuous y) _ e'
  filter_upwards [eventually_lt_nhds pos] with r l
  refine (exists_uniform Q (f T) sub (a T) (N.act.mem z y) (Y := ker T.f) (by in_class) T.pos e').imp fun c h => ?_
  obtain ⟨t₀, far⟩ := eventually_remote.1 (near T)
  filter_upwards [h, eventually_regular Q, most_le_likely ((tendsto_log_prime.comp tendsto_fst_likely).eventually_ge_atTop (t₀ + r - Z.pos z))]
    with x h reg (large : _ ≤ log x.1) u per hu t g k d
  rw [← dist_mul_right _ _ (π k), mul_assoc z, inv_mul_cancel_right] at d
  have late := (abs_le.1 ((Z.abs_pos_sub_le ..).trans d.le)).1
  simp only [← N.toLogPosition_fst, N.toLogPosition_mul, N.position_leg, sub.position_pi_eq_zero, cls, hu, add_zero, zero_add, Prod.fst_add, posn_apply, RayPrime.frob_fst] at late large
  rw [Closure.Test.value, integral_rkAt (Θ.primes.div_nonneg _) reg.2.1 (mul_pos T.pos reg.1)]
  have expr (A X X' : L.Sub _) : dist ((A ⊓ X).map (f T)) ((A ⊓ X').map (f T)) ≤ dist X X' :=
    (dist_map_le ..).trans (by simpa using dist_inf_inf A X A X')
  have y' := N.act.mem (N.leg t * π g * τ t.2.2) y
  rw [← (C.gal g).dist_eq (b T) (sub.le y), ← (C.act t).dist_eq (C.gal.mem _ (b T)) (C.gal.mem _ (sub.le y)), ← lift _ t g y rfl] at close
  have h₁ := (dist_triangle ..).trans (add_le_add (far t (by linarith) g) ((expr ..).trans close))
  have both := C.field.inf (a T) (sub.le y')
  rw [← (C.gal k).dist_eq (T.mem t g) (C.field.map both), PHom.map_map _ _ both, PHom.map_inf _ (a T) (sub.le y'), sub.gal k y',
    N.act.apply_apply _ _ y] at h₁
  refine abs_le_of_near (h k u per hu) ?_
  rw [N.act.apply_apply _ _ y]
  exact ((dist_triangle ..).trans (add_le_add h₁ ((expr ..).trans (cont (d.trans l)).le))).trans (by linarith)

end

instance inst : Values := ⟨fun C Q _ _ _ _ _ s _ _ => exists_cover Q C s⟩

end RankTwoForms.Arithmetic.Values
