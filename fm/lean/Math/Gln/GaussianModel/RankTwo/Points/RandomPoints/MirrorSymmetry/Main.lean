import Gln.GaussianModel.RankTwo.Points.RandomPoints.MirrorSymmetry.MeanTests
import Gln.GaussianModel.RankTwo.Points.RandomPoints.MirrorSymmetry.FineSequences
import Gln.GaussianModel.RankTwo.Points.RandomPoints.HaarLaw

noncomputable section
namespace RankTwoForms.Points
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Square Lin.Sub Filter Topology MeasureTheory ValuedField Real Mirror

variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {Y : Coordinate W} {Θ : Integers.Theta L} (Q : Square Θ) [Q.Crossings]
  [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} (R : S.Realises Y) {ι : Type} [Finite ι] {n : ℕ} (b : Bool) (s : Leg) {F : Far W} {f : SitedFieldEmbedding S.const.lin F.K}
  (e : PointExpr S.const.lin ι n)

namespace Mirror

variable (S) in
def ground : SitedFieldEmbedding S.const.lin S.const.lin := SitedFieldEmbedding.comp (if b then .id _ else (Symmetry.mirror S).const) (Symmetry.act S (.ofLegs s s)).const

theorem ground_eq (X : S.const.lin.Sub ι) :
    ground S b s X = S.const.toLin ((if b then .id _ else S.mirror) (S.act (.ofLegs s s) (S.const.incl X))) :=
  (SubField.toLin_incl _).symm.trans (congrArg _ (by cases b <;> simp [ground]))

theorem of_one : Member.ofLegs 1 1 = 1 := Member.ofLegs_self 1

abbrev denseLeg (j : ℕ) : Leg := TopologicalSpace.denseSeq Leg j

variable (Y f) in
def atStandard (z : F.I → Fin n → G) : F.K.Sub ι :=
  e.value (f.comp (ground S b s)) fun k m => F.value Y.toRules (point F (ofInt (side b)) (z · k)) (moved b s m)

theorem atStandard_scale (z) : atStandard Y true s f e z = F.evalBy Y.toRules f e (.act S (.ofLegs s s)) fun k => point F (ofInt 1) (z · k) := rfl

theorem atStandard_zero (z) : atStandard Y true 1 f e z = F.eval Y.toRules f e fun k => point F (ofInt 1) (z · k) := by
  simp [atStandard, PointExpr.value_eq, ground_eq, moved, side, of_one]

theorem atStandard_mirror (z) : atStandard Y false 1 f e z = F.evalBy Y.toRules f e (.mirror S) fun k => point F (ofInt .fricke) (z · k) := by
  have : ground S false 1 e.K = (Symmetry.mirror S).const e.K := (ground_eq ..).trans (.trans (congrArg _ (by simp [of_one])) (SubField.toLin_incl _))
  simp [atStandard, PointExpr.value_eq, this, moved, side, of_one]

variable (Y F) in
theorem definable_value (j) (u : Member → Member) : F.limit.Definable fun z : F.I → Fin n → G × Motives.Qbar => e.value j fun k m => F.value Y.toRules (z · k) (u m) :=
  .eval (fun _ => (F.definable_value_pi ..).perm _) _ e

theorem HasStandard.ae (h : HasStandard Y F) {k} (l : IsLevel F k) (P : (Fin n → Member → F.K.Sub Unit) → Prop)
    (m : Measurable fun z : F.I → Fin n → G × Motives.Qbar => P fun k => F.value Y.toRules (z · k))
    (a : ∀ᶠ z in ((Weight.loeb F.𝒰 fun i => std (k i)).pow n).ae, P fun k => F.value Y.toRules (point F (ofInt 1) (z k))) :
    ∀ᶠ z in (F.w.pow n).ae, P fun k => F.value Y.toRules (z k) := (Weight.ae_iff _).2 <|
  (h.mean l 1 ({z : Fin n → Lattices.Lat × _ | ¬P fun k => (z k).2}.indicator 1) (measurable_one.indicator m.not.setOf)
    ((Bdd.const 1).indicator _)).trans ((Weight.ae_iff _).1 a)

theorem scale_of_rat {z} (h : ∀ j a (M : Mat ι (Fin a)) (q : ℚ), 0 < (q : ℝ) →
    test (denseLeg j * q) M (F.evalBy Y.toRules f e (.act S (.ofLegs (denseLeg j) (denseLeg j))) z) = test q M (F.eval Y.toRules f e z)) (t : Leg) :
    SameReducedTests t (F.eval Y.toRules f e z) (F.evalBy Y.toRules f e (.act S (.ofLegs t t)) z) := by
  have m (u : Member) : Continuous fun s => u * .ofLegs s s :=
    continuous_induced_rng.2 (by simp [Function.comp_def, continuous_pi_iff, continuous_const, continuous_const_mul])
  have k : Continuous fun s => (Symmetry.act S (.ofLegs s s)).const e.K :=
    S.const.incl.isometry.comp_continuous_iff.1 (by simpa [Function.comp_def] using (S.act.continuous _).comp (m 1))
  have c : Continuous fun s => F.evalBy Y.toRules f e (.act S (.ofLegs s s)) z :=
    continuous_relImage (f.isometry.continuous.comp k) <| continuous_iff_continuousAt.2 fun s =>
      tendsto_blockOf (fun y : Fin n × Member => ((F.continuous_value Y.toRules (z y.1)).comp (m y.2)).tendsto s) (e.g · |>.1) (e.g · |>.2)
  refine div_one (t : ℝ) ▸ sameTests_of_forall_rat one_pos t.pos fun a M q o => ?_
  rw [one_mul]
  refine (TopologicalSpace.denseRange_denseSeq Leg).induction_on t (isClosed_eq (continuous_iff_continuousAt.2 fun s => ?_) continuous_const) (h · a M q o)
  refine ((continuousAt_test M (F.evalBy Y.toRules f e (.act S (.ofLegs s s)) z) (θ := s * q)).tendsto.comp ((Leg.continuous_log.fst.rexp.tendsto s).mul_const _)).congr_dist
    (squeeze_zero (fun _ => dist_nonneg) (fun t => ?_) (tendsto_iff_dist_tendsto_zero.1 (c.tendsto s)))
  exact ((lipschitz_test M (θ := t * q)).dist_le_mul ..).trans (by simp [dist_comm])

theorem HasStandard.scale (r : HasStandard Y F) {k} (l : IsLevel F k) (h : ∀ᶠ z in ((Weight.loeb F.𝒰 fun i => std (k i)).pow n).ae, ∀ j, SameReducedTests (denseLeg j)
    (F.eval Y.toRules f e fun k => point F (ofInt 1) (z k)) (F.evalBy Y.toRules f e (.act S (.ofLegs (denseLeg j) (denseLeg j))) fun k => point F (ofInt 1) (z k))) :
    ∀ᶠ z in (F.w.pow n).ae, ∀ t : Leg, SameReducedTests t (F.eval Y.toRules f e z) (F.evalBy Y.toRules f e (.act S (.ofLegs t t)) z) := by
  let u j := Member.ofLegs (denseLeg j) (denseLeg j)
  refine (r.ae l (fun A => ∀ j a (M : Mat ι (Fin a)) (q : ℚ), 0 < (q : ℝ) → test (denseLeg j * q) M
    (e.value (f.comp (Symmetry.act S (u j)).const) fun k m => A k (m * u j)) = test q M (e.value f A)) ?_ ?_).mono ?_
  · refine .forall fun j => .forall fun a => .forall fun M => .forall fun q => .forall fun o => ?_
    have x := (definable_value Y F e (f.comp (Symmetry.act S (u j)).const) (· * u j)).measurable_test M (mul_pos (denseLeg j).pos o)
    have y := (definable_value Y F e f fun m => m).measurable_test M o
    exact x.eq y
  · exact h.mono fun z h s a M q o => (h s).test_eq M o
  exact fun z h => scale_of_rat e h

theorem HasStandard.mirror (r : HasStandard Y F) {k} (l : IsLevel F k) (h : ∀ᶠ z in ((Weight.loeb F.𝒰 fun i => std (k i)).pow n).ae,
    SameReducedTests 1 (F.eval Y.toRules f e fun k => point F (ofInt 1) (z k)) (F.evalBy Y.toRules f e (.mirror S) fun k => point F (ofInt .fricke) (z k)))
    {β : Type} [MeasurableSpace β] {T : F.K.Sub ι → β} (Φ : (Fin n → Lattices.Lat) → β → ℝ) (t : F.Statistic T) (m : Measurable Φ.uncurry) (bdd : Bdd fun x : _ × _ => Φ x.1 (T x.2)) :
    (F.w.pow n fun z => Φ (fun k => F.plane (z k)) (T (F.evalBy Y.toRules f e (.mirror S) z))) = F.w.pow n fun z => Φ (fun k => F.plane (z k)) (T (F.eval Y.toRules f e z)) := by
  obtain ⟨C, bdd⟩ := bdd
  simp only [Prod.forall] at bdd
  have p : Measurable fun (z : F.I → Fin n → G × Motives.Qbar) k => F.plane (z · k) :=
    measurable_pi_iff.2 fun k => F.measurable_plane.comp (Loeb.measurable_map F.𝒰 fun _ (z : Fin n → G × Motives.Qbar) => z k)
  have c j u := m.comp (p.prodMk (t.measurable (definable_value Y F e j u)))
  have x γ j (u : Member → Member) k := r.mean l γ (fun z => Φ (fun k => (z k).1) (T (e.value j fun k m => (z k).2 (u m)))) k ⟨C, fun _ => bdd ..⟩
  simp only [Function.comp_def, Function.uncurry_apply_pair] at c
  refine (x .fricke (f.comp (Symmetry.mirror S).const) (Symmetry.mirror S).member (c _ _)).trans (.trans ?_ (x 1 f (fun m => m) (c _ _)).symm)
  refine Weight.congr_ae _ (h.mono fun z h => ?_) ⟨C, fun _ => bdd ..⟩ ⟨C, fun _ => bdd ..⟩
  have k g : F.plane (point F (ofInt .fricke) g) = F.plane (point F (ofInt 1) g) := F.plane_congr (.of_forall fun i => by simp [-ofInt_fricke])
  simp only [k]; exact congrArg (Φ _) (t.congr h)

variable [Q.HasMembers Y] [Q.Pointwise] [Q.Taylor] [Q.Reciprocity] [Q.Rationals] [HasCopies L] [Q.Kernels] [Q.Margins] (same : ∀ p, Θ.primes.div p = W.primes.div p)
include same

theorem exists_near {ε : ℝ} (pos : 0 < ε) : ∃ Ψ : Case W n Q → ∀ (ν : Type) [Finite ν], Mat ι ν → ℝ → ℝ, ∀ b (s : Leg), ∀ᶠ c in usual W n Q, ∀ f, c.F.Embeds R f →
    ∀ (ν : Type) [Finite ν] M, ∀ θ > 0, dist (test (c.u * s * θ) M (atStandard Y b s f e c.z)) (Ψ c ν M θ) ≤ ε := by
  obtain ⟨α, _, p, x, C, base, near⟩ := SubField.exists_expr (R.const_eq.le (S.const.incl_mem e.K)) pos
  have const : S.const C := R.const_eq.ge (SubField.adjoin_const base)
  obtain ⟨g₀, h₀, first⟩ := exists_normal' (Σ _ : α, Unit) ((Σ _ : e.α, Unit) ⊕ ι)
  obtain ⟨g, h, second⟩ := exists_normal g₀ h₀
  have a := stable_blockFn Y (e.g · |>.1) Q (e.g · |>.2)
  have v := Stable.fixed (n := n) (isFn_blockFn Y p x Q id)
  have k := Stable.fixed (Q := Q) (n := n) (.const (Θ.neutral_mem (R.neutral base)))
  obtain ⟨Ψ, all⟩ := (a.prod (v.prod k)).universal same g h
  refine ⟨fun c => Ψ c.F.𝒰 c.z, fun b s => (all b s).mono fun c all f E ν _ M θ o => ?_⟩
  let j := f.comp (ground S b s)
  have one : (atFar Θ b s c.F fun _ _ => R.emb C) = j (S.const.toLin C) := by
    cases b <;> simp [j, ground_eq, const, R.act_base _ base, R.mirror_base base, E.base base, atFar, turned, Θ.tr_neutral _ (R.neutral base)]
  have two g m : (atFar Θ b s c.F fun _ => Y.fn g m) = j (S.const.toLin (S.value g.g m g.sheet)) := by
    cases b <;> simp [atFar_anchor Y Q, j, ground_eq, S.act_value, E.value _ _ _, moved, side]
  have := c.unit.pos
  dsimp only
  rw [← all ν M θ o, a.atFar_prod b s (v.prod k), v.atFar_prod b s k _ c.z, ← second, ← first, atFar_blockFn Y Q, atFar_block Y Q, one]
  refine ((lipschitz_test M (θ := c.u * s * θ)).dist_le_mul ..).trans ((one_mul _).trans_le ((dist_relImage ..).trans (le_of_eq_of_le ?_ near.le)))
  convert (j.dist_eq e.K ((S.const.toLin C).relImage (blockOf (fun x : Anchor × Member => S.const.toLin (S.value x.1.g x.2 x.1.sheet)) p x))).trans (S.const.incl.dist_eq ..).symm using 1
  · simp [two, Function.uncurry_def]; rfl
  simp [const]

theorem eventually_sameTests_atStandard : ∀ᶠ c in usual W n Q, ∀ f, c.F.Embeds R f → SameReducedTests s (atStandard Y true 1 f e c.z) (atStandard Y b s f e c.z) := by
  choose Ψ h using fun m : ℕ => exists_near Q R e same (Nat.one_div_pos_of_nat (n := m))
  filter_upwards [eventually_countable_forall.2 (h · true 1), eventually_countable_forall.2 (h · b s)] with c x y f E
  refine ⟨s.pos, fun M θ o => dist_le_zero.1 <| ge_of_tendsto' (mul_zero (2 : ℝ) ▸ tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 2) fun m => ?_⟩
  have p := c.unit.pos
  convert (dist_triangle_right ..).trans (add_le_add (y m f E _ M _ (div_pos o p)) (x m f E _ M _ (div_pos o p))) using 1
  · rw [Leg.coe_one]; congr 2 <;> field_simp
  exact two_mul _

include Q

theorem most_symmetric : ∀ᶠ F in mostFar W, HasStandard Y F → ∀ u, F.HasUnit Q u → ∀ f, F.Embeds R f → F.Symmetric Y.toRules f e := by
  refine Eventually.mono (f := mostFar W) ((eventually_countable_forall.2 fun j => eventually_sameTests_atStandard Q R true (denseLeg j) e same).and (eventually_sameTests_atStandard Q R false 1 e same))
    fun F h random u unit f E => ?_
  replace h := ae_pow_of_typical (h u unit _ (isLevel_floor F))
  refine ⟨random.scale e (isLevel_floor F) (h.mono fun z h s => ?_), random.mirror e (isLevel_floor F) (h.mono fun z h => ?_)⟩
  · simpa only [atStandard_zero, atStandard_scale (denseLeg s)] using h.1 s f E
  simpa only [Leg.coe_one, atStandard_zero, atStandard_mirror] using h.2 f E

end Mirror

theorem symmetries [Q.HasMembers Y] [Q.Pointwise] [Q.Taylor] [Q.Reciprocity] [Q.Rationals] [HasCopies L] [Q.Kernels] [Q.Margins]
    (same : ∀ p, Θ.primes.div p = W.primes.div p) : Symmetries R where
  typical e := by
    filter_upwards [typicalFar_le_mostFar (most_symmetric Q R e same), typical_hasStandard Y, typical_hasUnit Q same] with F h r ⟨u, k⟩ using h r u k
  fine := by
    filter_upwards [typical_hasStandard Y, typical_hasUnit Q same] with F r ⟨u, k⟩ h f E _ _ _ e using h.of_mostFar (most_symmetric Q R e same) r u k f E

end RankTwoForms.Points
