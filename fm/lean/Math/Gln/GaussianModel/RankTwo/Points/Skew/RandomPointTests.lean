import Gln.GaussianModel.RankTwo.Points.Skew.GenericFibres
import Gln.GaussianModel.RankTwo.Points.Blocks.NearLegValues
import Gln.GaussianModel.RankTwo.Points.RandomPoints.SmallNumbers.Defs
import Gln.GaussianModel.RankTwo.Points.RandomPoints.TypicalPrimes
import Gln.GaussianModel.RankTwo.GenericSurface.FunctionField.LegSymmetries
import Gln.GaussianModel.RankTwo.GenericSurface.GenericLimit.Main
import Gln.GaussianModel.RankTwo.Foundations.Weights.LawOfLargeNumbersSample

noncomputable section
namespace RankTwoForms.Points.Skew
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Filter Topology ValuedField Generic Blocks Finset Equiv Weight Real
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {L Ω : Lin} [World L] {W : AllFields τ L} [Tensor Ω] {S : GenericSurface Ω} (Y : Coordinate W) {α κ : Type} [Finite α] [Finite κ] {n : ℕ}
  (p : α → Perm Site) (x : α → Fin n × Member) (φ : Mat (Σ _ : α, Unit) κ) {ε r : ℝ}

abbrev movingTest : Test := ⟨n, p, fun a => (.inr (x a).1, (x a).2), φ⟩

def nearBlock (r : ℝ) (B : Fin n → G) (ζ : Fin n → ℕ) : L.Sub (Σ _ : α, Unit) :=
  blockOf (fun x : Fin n × Member => Y.member (onLine (B x.1) (.real r, 1) (ζ x.1)) x.2.mirror) p x

theorem rk_map_block {L : Lin} [Tensor L] {β : Type} {A : β → L.Sub Unit} (h : ∀ b, rk (A b) = 1 / 2) (x : α → β) :
    rk ((blockOf A p x).map φ) = Nat.card α / 2 - rk (blockOf A p x ⊓ .ker φ) := by
  have := Fintype.ofFinite α
  have := rk_exact φ (blockOf A p x)
  simp [h] at this ⊢; linarith

theorem legs_le {m : Member} (o : 0 < r) (l : m.scale 0 * 1 ≤ m.scale 1 * r) : ((m.leg 0 * 1 : Leg) : ℝ) ≤ (m.leg 1 * .real r : Leg) := by
  rwa [Leg.coe_mul, Leg.coe_mul, Leg.coe_one, Leg.coe_real o]

theorem tendsto_farLegs : Tendsto (fun r : ℝ => (Leg.real r, (1 : Leg))) atTop farLegs :=
  GenericLegs.far_iff.2 (tendsto_id.congr' ((eventually_gt_atTop 0).mono fun r o => by simp [Leg.coe_real o]))

variable {Y} in
theorem generic_le (R : S.Realises Y) :
    (movingTest p x φ).generic S ≤ Nat.card α / 2 - Y.generic p (fun a => (.inr (x a).1, (x a).2.mirror)) (.ker φ) := by
  refine (Weight.le_of_forall_pos _ (g := fun _ => _) (fun ε e => ?_) (.rk _) (.const _)).trans_eq ((Weight.const ..).trans (by rw [IsMean.mass_eq, one_mul]))
  obtain ⟨ξ, o, h⟩ := Y.hasGeneric.generic_le α n ε e
  filter_upwards [(ultrafilterLimitMean (hyperfilter ℕ)).ae_pow (n := n)
    ((eventually_all.2 fun a => R.ex_generic (x a).2 ξ o).filter_mono (ae_ultrafilterLimitMean.trans_le Nat.hyperfilter_le_atTop))] with k ex
  rw [rk_map_block p φ (by rintro ⟨_ | _, _⟩ <;> exact S.rk_value)]
  have far : Tendsto _ _ genericLegs := tendsto_farLegs.mono_right le_sup_left
  have t := R.fixed p (fun a => (S.generic (k (x a).1), (x a).2)) (.ker φ) (R.base.comap R.base.bot)
  have := ge_of_tendsto (b := Y.generic p (fun a => (.inr (x a).1, (x a).2.mirror)) (.ker φ)) ((t.comp far).add_const ε) <| by
    filter_upwards [far.eventually (eventually_all.2 fun a => ex (x a).1 a)] with r ex
    have near (a) := near_flip (x a).2 (P := .ofPoint (S.generic (k (x a).1)) (.real r) 1) rfl
    dsimp only [Function.comp]
    convert h p _ _ ⟨fun i => (flip (.ofPoint (S.generic (k i)) (.real r) 1)).B, 1, .real r⟩ (Class.comap _ (Class.bot _)) fun a => _ using 4
    · exact congrArg Lin.Sub.sigma (funext fun a => congrArg _ (Y.val_eq (near a)).symm)
    · simp [R.base.bot]
    · exact (congrArg₂ (· - ·) (Y.ex_eq (near a)) (Y.hasGeneric.least_moving _)).trans_le ((sub_zero _).trans_le (ex a))
  rw [sub_add, sub_le_sub_iff_left, sub_le_iff_le_add]; exact this

variable {Y} in
theorem near_generic (R : S.Realises Y) (s : Scattered Y.toRules) (e : 0 < ε) : ∀ᶠ r in atTop, ∀ᶠ q : RayPrime in cofinite, (movingTest p x φ).generic S ≤
    ((bases.pow n).prod ((slopes q).pow n) fun a => rk ((nearBlock Y p x r a.1 fun j => a.2 j % q).map φ)) + ε := by
  set g := (movingTest p x φ).generic S
  obtain ⟨M, m, small⟩ := ((eventually_gt_atTop 0).and ((tendsto_id.const_div_atTop (|g| * (n * ∫ Λ, altitude Λ))).eventually_le_const (half_pos e))).exists
  obtain ⟨c, o, h⟩ := s.test p (fun a => (.inr (x a).1, (x a).2.mirror)) (K := .ker φ) M (Class.comap _ (Class.bot _)) _ (half_pos e)
  filter_upwards [tendsto_farLegs.eventually h, eventually_gt_atTop 0,
    eventually_all.2 fun a => (tendsto_id.const_mul_atTop ((x a).2.pos 1)).eventually_ge_atTop ((x a).2.scale 0 * 1)] with r h pos fits
  simp only [Leg.coe_real pos, Leg.coe_one] at h
  filter_upwards [tendsto_prime.inv_tendsto_atTop.eventually_le_const (show 0 < c * (1 / r) by positivity)] with q large
  have key (B : Fin n → G) : g ≤ ((slopes q).pow n fun ζ => rk ((nearBlock Y p x r B fun j => ζ j % q).map φ)) + ε / 2 + |g| * ∑ i, min 1 |size (B i) / M| := by
    by_cases! b : ∀ i, size (B i) ≤ M
    · have := h ((slopes q).map fun y => (y % q : ℕ)) (fun z => by
        refine le_trans ?_ ((slopes_eq_le q (Function.invFun Nat.cast z)).trans large)
        rw [Weight.prob, map_apply]
        refine IsFinite.mono (slopes q) fun y => Set.indicator_apply_le' ?_ fun _ => by positivity
        rintro rfl; rw [Function.leftInverse_invFun Nat.cast_injective]; simp) B b
      rw [Stable.pow_map] at this
      replace this := (le_abs_self _).trans ((Weight.abs_le _).trans this)
      have eq (ζ : Fin n → ℕ) : (nearBlock Y p x r B fun j => ζ j % q) =
          blockOf (fun x => Y.val (entryAt (.real r, 1) B (fun j => (ζ j % q : ℕ)) x)) p fun a => (.inr (x a).1, (x a).2.mirror) :=
        congrArg Lin.Sub.sigma <| funext fun a => congrArg _ <| Y.val_eq <| by
          have := Near.upper_nat (B := (x a).2.g * B (x a).1) (α := 0) (legs_le pos (fits a)) (ζ (x a).1 % q)
          rwa [zero_add, mul_assoc] at this
      simp only [eq, rk_map_block p φ fun _ => Y.rk_val _, Weight.map_sub, Weight.const, IsMean.mass_eq] at this ⊢
      linarith [generic_le p x φ R, show 0 ≤ |g| * ∑ i, min 1 |size (B i) / M| by positivity]
    · obtain ⟨i, b⟩ := b
      grw [← single_le_sum (fun _ _ => by positivity) (mem_univ i), min_eq_left (((one_le_div m).2 b.le).trans (le_abs_self _)),
        ← IsFinite.nonneg _ fun _ => rk_nonneg _]
      linarith [le_abs_self g]
  have b : Bdd fun B => min 1 |size B / M| := .of_mem (a := 0) fun _ => ⟨by positivity, min_le_left ..⟩
  have tail : (bases fun B => min 1 |size B / M|) ≤ (∫ Λ, altitude Λ) / M := by
    have i := (b.comp basis).integrable (μ := MeasureTheory.volume)
      ((show Continuous fun B => min 1 |size B / M| by fun_prop).measurable.comp measurable_basis).aestronglyMeasurable
    rw [bases, map_apply, ofMeasure_apply i, ← MeasureTheory.integral_div]
    exact MeasureTheory.integral_mono i (integrable_altitude.div_const M) fun _ => (min_le_right ..).trans (abs_of_pos (div_pos (size_pos _) m)).le
  have := Bdd.sum univ fun i => b.comp fun B : Fin n → G => B i
  have := (bases.pow n).mono key (b' := ((bdd_apply _ (.rk _)).add (.const _)).add (.mul (.const _) this))
  simp only [Weight.map_add, Weight.const, IsMean.mass_eq, Weight.const_mul, bases.pow_sum fun B => min 1 |size B / M|] at this
  grw [tail] at this
  rw [prod_apply]; dsimp at small; linear_combination this + small

theorem pow_prod_map {P Q : Type} (μ : Weight P) (σ : Weight Q) [σ.IsFinite] (n) (Φ : (Fin n → P) → (Fin n → Q) → ℝ) :
    ((μ.prod σ).pow n fun z => Φ (z · |>.1) (z · |>.2)) = μ.pow n fun a => σ.pow n (Φ a) := by
  induction n with
  | zero => exact congrArg₂ Φ (Subsingleton.elim ..) (Subsingleton.elim ..)
  | succ n h =>
    simp only [pow_succ_apply, prod_apply]
    refine μ.congr fun a => .trans (σ.congr fun b => ?_) (IsFinite.comm σ _ _).symm
    rw [← h fun y z => Φ (Fin.cons a y) (Fin.cons b z)]
    exact Weight.congr _ fun _ => congrArg₂ Φ (Fin.comp_cons Prod.fst ..) (Fin.comp_cons Prod.snd ..)

variable [Sheaves L] [Places L]

abbrev draw (F : Far W) := F.lattice.prod (F.slope.prod F.slope)

theorem typical_gap (m : Member) (rate : HasRate (Y.translate m.g).toRules) : ∀ᶠ F in typicalFar W, ∀ ε > 0, ∀ᶠ u in atTop, ∀ᶠ v in 𝓝 u, (draw F fun ω =>
    dist (red (F.member Y.toRules (fun i => onLine (basis (ω.1 i)) (.real (exp v), 1) (ω.2.1 i % F.p i)) m.mirror))
      (red (F.value Y.toRules (F.point ω.1 ω.2.1 ω.2.2) (m * .of 1 (exp u))))) ≤ ε := by
  filter_upwards [rate.typical true] with F h ε e
  filter_upwards [(tendsto_exp_atTop.comp (tendsto_atTop_add_const_right _ ((m.leg 1).log.1 - (m.leg 0).log.1) tendsto_id)).eventually (h ε e),
    eventually_ge_atTop (-(m.leg 1).log.1), eventually_ge_atTop (2 * (m.leg 0).log.1 - (m.leg 1).log.1)] with u h a b
  filter_upwards [(Continuous.tendsto (f := fun v => (m.leg 1 * .exp (v, 0), m.leg 0)) (by fun_prop) u).eventually
    (h _ (by simp [← exp_sub, -Leg.coe_mul, -Member.coe_leg]; ring) (by rw [log_exp]; exact abs_le.2 ⟨by simp; linarith, by simp; linarith⟩))] with v h
  have s := isLimit_ultralimit F.𝒰 fun i => slopes (F.p i)
  have l := ((isLimit_ultralimit F.𝒰 fun _ => .ofMeasure MeasureTheory.volume).map fun _ => basis).map₂ (s.map₂ s fun _ => Prod.mk) fun _ => Prod.mk
  refine le_trans (le_of_eq ?_) ((F.le_gap l (hasLim_val ..) (hasLim_val ..)).trans h)
  simp only [map_apply, prod_apply]
  simp [Far.fibre, Far.member, Far.value, Rules.member, Member.problem, nearAt, farAt, onLine, crossing, rowBasis, Problem.translate, Leg.real, Prod.mk_zero_zero]

theorem typical_near (o : 0 < r) (l : ∀ a, (x a).2.scale 0 * 1 ≤ (x a).2.scale 1 * r) : ∀ᶠ F in typicalFar W,
    (ultrafilterLimitMean F.𝒰 fun i => (bases.pow n).prod ((slopes (F.p i)).pow n) fun a => rk ((nearBlock Y p x r a.1 fun j => a.2 j % F.p i).map φ)) ≤
      (draw F).pow n fun ω => rk ((red (F.limit.lim fun i => nearBlock Y p x r (fun j => basis ((ω j).1 i)) fun j => (ω j).2.1 i % F.p i)).map φ) := by
  have := Fintype.ofFinite α
  refine (typical_keeps (bases.pow n) φ (X := nearBlock Y p x r) (by unfold nearBlock; infer_instance) (fun ζ => ?_)
    (fun B ζ => Class.sigma _ fun _ => Invariant.bdl_perm _ (Y.bdl _)) fun B => ?_).mono fun F h => h ((draw F).pow n |>.map fun ω i => (fun j => basis ((ω j).1 i), fun j => (ω j).2.1 i)) ?_
  · exact Lin.Sub.continuous_sigmaSub.comp (continuous_pi fun a => (perm _).continuous.comp
      (continuous_val Y.toRules (i := .zero) (s := (x a).2.leg 1 * .real r) (w := (x a).2.leg 0 * 1) 0 (g := fun B => (x a).2.g * (B * upper (ζ (x a).1 : Adele))) (by fun_prop) |>.comp (continuous_apply (x a).1)))
  · choose C h using fun a => size_onLine (l := (_, _)) (legs_le o (l a)) ((x a).2.g * B (x a).1)
    refine ⟨∑ a, Y.C * C a, fun t o ζ z => ?_⟩
    simp only [nearBlock, blockOf, Rules.member]
    rw [ht_sigma fun _ => Invariant.bdl_perm _ (Y.bdl _), sum_mul]; gcongr with a
    simpa [Invariant.ht_perm _ (Y.bdl _), Member.problem, onLine, mul_assoc] using Y.ht_le (h a t o _ (z (x a).1))
  · have s := isLimit_ultralimit F.𝒰 fun i => slopes (F.p i)
    convert (((isLimit_ultralimit F.𝒰 fun _ => .ofMeasure MeasureTheory.volume).map₂ (s.map₂ s fun _ y _ => y) fun _ Λ y => (basis Λ, y)).pow n).map
      fun _ z => ((z · |>.1), (z · |>.2)) using 1
    · ext i Φ
      refine (pow_prod_map bases _ n fun a b => Φ (a, b)).symm.trans ?_
      rw [map_apply]; congr 2; ext; simp [bases]
    · ext Φ; exact (Stable.pow_map (draw F) (fun ω i => (basis (ω.1 i), ω.2.1 i)) fun z => Φ fun i => (fun j => (z j i).1, fun j => (z j i).2)).symm

variable {Y} [Complete Ω] in
theorem typical_keepsTest (R : S.Realises Y) (s : Scattered Y.toRules) (rate : ∀ g, HasRate (Y.translate g).toRules) (t : Test) (h : ∀ a, (t.x a).1.isRight) :
    ∀ᶠ F in typicalFar W, ∀ f, (F.sample R f).KeepsTest F.w t := by
  obtain @⟨n, α, κ, _, _, p, y, φ⟩ := t
  obtain ⟨x, rfl⟩ : ∃ x : α → Fin n × Member, (fun a => (.inr (x a).1, (x a).2)) = y := ⟨fun a => ((y a).1.getRight (h a), (y a).2), by simp⟩
  have := Fintype.ofFinite α
  filter_upwards [eventually_all.2 fun a => typical_gap Y (x a).2 (rate _),
    eventually_countable_forall.2 fun v : ℚ => eventually_imp_distrib_left.2 (typical_near Y p x φ (exp_pos v))] with F gap keeps f ε e
  obtain ⟨η, e, small⟩ := exists_pos_mul_lt e (Fintype.card α + 1)
  rw [← map_exp_atTop, eventually_map]
  filter_upwards [eventually_all.2 fun a => gap a η e, (tendsto_atTop_add_const_right _ (-1) tendsto_id).eventually <| eventually_forall_ge_atTop.2 <|
    tendsto_exp_atTop.eventually <| (near_generic p x φ R s e).and <|
      eventually_all.2 fun a => (tendsto_id.const_mul_atTop ((x a).2.pos 1)).eventually_ge_atTop ((x a).2.scale 0 * 1)] with u gap late
  obtain ⟨v, gap, l⟩ := Rat.denseRange_cast.mem_nhds ((eventually_all.2 gap).and (eventually_ge_nhds (show u + -1 < u by simp)))
  obtain ⟨near, fits⟩ := late v l
  replace near := ge_of_tendsto ((tendsto_ultrafilterLimitMean F.𝒰 _ (bdd_apply' _ (.rk _))).add_const η) (F.tendsto_cofinite.eventually near)
  grw [keeps v fits] at near
  replace gap := sum_le_card_nsmul univ _ η fun a _ => ((draw F).pow_eval _ (x a).1).trans_le (gap a)
  rw [← Weight.map_sum, nsmul_eq_mul, card_univ] at gap
  grw [near, ← small, add_one_mul, ← add_assoc, add_le_add_iff_right, ← gap, Far.w, Stable.pow_map, ← Weight.map_add]
  refine Weight.mono _ (fun ω => ?_) (.rk _) (.add (.rk _) (.sum _ fun _ => .dist _ _))
  refine sub_le_iff_le_add'.1 ((le_abs_self _).trans ((abs_rk_sub_le _ _).trans ((dist_map_le ..).trans_eq ?_)))
  simp only [nearBlock, Sample.block, Test.block, blockOf, ValuedLimit.lim_sigma, ValuedLimit.lim_perm, Lax.map_sigma, Point.map_perm, dist_sigma, Emb.dist_eq]
  rfl

end RankTwoForms.Points.Skew
