import Gln.GaussianModel.Foundations.SlidingFunctions.Values.BackgroundMarking.FarCells
import Gln.GaussianModel.Foundations.Motives.GaloisMarks.BoundedMarking
import Gln.GaussianModel.Foundations.Motives.GaloisCurves.Equidistribution

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Cells.Build
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open Rules (IsOpenProfile mass comass)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z Z₁ : Flow} (T : Tower D Z) [HasCurves T] (q : Z.Hom Z₁)
  {W : Set Z₁} {ν X j : ℝ} {χ : Z₁ → ℝ}

theorem genus_nonneg (E : Type*) [Field E] [NumberField E] : 0 ≤ genus E := add_nonneg zero_le_one <| log_nonneg <| by
  rw [NumberField.rootDiscr_def]; exact one_le_rpow (mod_cast Int.one_le_abs (NumberField.discr_ne_zero _)) (by positivity)

structure Smooth (X : ℝ) (χ : Z₁ → ℝ) : Prop extends IsColour χ where
  le (E : IntermediateField ℚ Qbar) [NumberField E] [IsGalois ℚ E] (a : ℝ) {ι : ℝ} : ι ∈ Ioc 0 (1 / 2) →
    ∑' g : GalQ ⧸ E.fixingSubgroup, T.old.energy (cell (fun z => ↑(T.galois z)) (χ ∘ q) a ι g) ≤ .ofReal (X * (genus E + log ι⁻¹) * ι * exp a)

theorem exists_smooth (lie : Z₁.Lie) {A U : Set Z₁} (a : IsClosed A) (u : IsOpen U) (s : A ⊆ U) :
    ∃ χ, IsColour χ ∧ (∀ᶠ X in atTop, Smooth T q X χ) ∧ (∀ z, Z₁.phase z ∈ A → χ z = 1) ∧ ∀ z, 0 < χ z → Z₁.phase z ∈ U := by
  obtain ⟨χ, t, l, h⟩ := T.curves.exists_auxiliaryFunction (.ofHom q) lie a u s
  have c : IsColour χ := ⟨t.1, fun z => ⟨t.2 z, l z⟩, t.3⟩
  obtain ⟨C, e⟩ := T.curves.energy_le (.ofHom q) lie t
  refine ⟨χ, c, (eventually_ge_atTop (3 * |C|)).mono fun X big => ⟨c, fun E _ _ a ι ⟨p, k⟩ => ?_⟩, fun z => (h z).1, fun z p => by_contra fun n => p.ne' ((h z).2 n)⟩
  have hump : IsShortUnimodal ((Ioo a (a + ι)).indicator fun _ => 1) := ⟨fun x => by rw [indicator_apply]; split_ifs <;> simp,
    isOpen_Ioo.lowerSemicontinuous_indicator zero_le_one, fun r => OrdConnected.convex ⟨fun x hx y hy z hz => by simp only [indicator_apply] at *; grind⟩,
    a, support_indicator_subset.trans (Ioo_subset_Ioo_right (by linarith))⟩
  refine le_of_eq_of_le (tsum_congr fun g => ?_) ((e E _ hump).trans (ENNReal.ofReal_le_ofReal ?_))
  · unfold cell; congr 2; ext z; classical simp [indicator_apply]
  have n := add_nonneg (genus_nonneg E) (log_nonneg ((one_le_inv₀ p).2 (by linarith)))
  have i : ∫ ξ in Ioo a (a + ι), exp ξ ≤ exp a * 3 * ι := (le_abs_self _).trans <| (norm_setIntegral_le_of_norm_le_const (C := exp a * 3) (f := exp) (by simp)
    fun x m => by grw [norm_eq_abs, abs_exp, show x ≤ a + 1 by linarith [m.2], exp_add, exp_one_lt_three.le]).trans (by simp [p.le])
  have : 0 ≤ ∫ ξ in Ioo a (a + ι), exp ξ := by positivity
  simp only [← indicator_mul_right, integral_indicator measurableSet_Ioo, mul_one]
  rw [show ∫ _ in Ioo a (a + ι), (1 : ℝ) = ι by simp [p.le]]
  generalize genus E + _ = g at *
  grw [← big]; conv_lhs => rw [mul_assoc]
  exact (mul_le_mul (le_abs_self C) (mul_le_mul_of_nonneg_left i n) (by positivity) (abs_nonneg _)).trans_eq (by ring)

structure Cover (W : Set Z₁) (ν X : ℝ) : Prop where
  lie : Z₁.Lie
  nonempty_cellColouring : Nonempty (CellColouring (Smooth T q X) W ν X)
  good (p : Nat.Primes) : X ≤ p → ∀ u ∈ T.inertia p, q u = 1
  weighs : Weighs D (X ^ 10)
  windows : Marks.Weighs (X ^ 10)

theorem eventually_good (lie : Z₁.Lie) : ∀ᶠ p in cofinite, ∀ u ∈ T.inertia p, q u = 1 :=
  (T.old.curve (.ofHom q) lie).eventually_good.mono fun p => (T.old.good_iff _ lie p).1

theorem eventually_cover (lie : Z₁.Lie) : ∀ᶠ X in atTop, ∀ W ν, Nonempty (CellColouring (Smooth T q X) W ν X) → Cover T q W ν X := by
  obtain ⟨M, -, w⟩ := Marks.exists_weighs
  filter_upwards [(tendsto_pow_atTop (n := 10) (by norm_num)).eventually ((eventually_weighs D).and (eventually_ge_atTop M)),
    (eventually_cofinite.1 (eventually_good T q lie)).eventually_all.2 fun p _ => eventually_gt_atTop (p : ℝ)] with X a b W ν P
  exact ⟨lie, P, fun p l => by_contra fun n => l.not_gt (b p n), a.1, w.mono a.2⟩

theorem exists_trivial : ∃ (Z₁ : Flow) (q : Z.Hom Z₁), (∀ u, Z.pos u = 0 → q u = 1) ∧ ∀ᶠ X in atTop, ∀ ν ≥ 0, Cover T q univ ν X := by
  let q := Z.toQuotient Z.ker Z.isCompact_ker.isClosed le_rfl
  have k u (h : Z.pos u = 0) : q u = 1 := Flow.toQuotient_eq_one.2 h
  have lie : (Z.quotient Z.ker Z.isCompact_ker.isClosed le_rfl).Lie := Integers.lie_iff.2 ⟨univ, univ_mem, fun S _ => S.eq_bot_iff_forall.2 fun ⟨z, m⟩ _ => by
    obtain ⟨u, rfl⟩ := q.surjective z; exact Subtype.ext (k u m)⟩
  obtain ⟨χ, -, s, e, -⟩ := exists_smooth T q lie isClosed_univ isOpen_univ subset_rfl
  obtain rfl : χ = 1 := funext fun z => e z trivial
  exact ⟨_, q, k, by filter_upwards [s, eventually_cover T q lie, eventually_ge_atTop 1] with X s c l ν p using c _ _ ⟨.one s p l⟩⟩

theorem exists_cover (I : Subgroup Z) [I.Normal] (c : IsClosed (I : Set Z)) (l : I ≤ Z.ker) {U : Set Z} (n : U ∈ 𝓝 1) (p : 0 < ν) :
    ∃ (Z₁ : Flow) (q : Z.Hom Z₁) (W : Set Z₁), Z₁.Lie ∧ (∀ u ∈ I, q u = 1) ∧
      ∀ᶠ j in atTop, Cover T q W ν j ∧ ∀ u, q u ∈ W → |Z.pos u| ≤ exp (-j) → ∃ a ∈ U, a⁻¹ * u ∈ I := by
  let f := Z.toQuotient I c l
  obtain ⟨V, v, sub⟩ := exists_nhds_one_split (map_one f ▸ f.isOpenMap.image_mem_nhds n)
  obtain ⟨Z₁, g, lie, ker⟩ := Integers.exists_lie_hom v
  obtain ⟨r, r0, ball⟩ := Metric.mem_nhds_iff.1 (map_one g ▸ g.isOpenMap.image_mem_nhds v)
  refine ⟨Z₁, g.comp f, {z | dist (Z₁.phase z) 1 < r / 2}, lie, fun u m => by simp [f, Flow.toQuotient_eq_one.2 m], ?_⟩
  filter_upwards [eventually_cover T (g.comp f) lie, eventually_nonempty_cellColouring (exists_smooth T (g.comp f) lie) (half_pos r0) p,
    tendsto_exp_neg_atTop_nhds_zero.eventually_le_const (half_pos r0)] with j a b small
  refine ⟨a _ _ b, fun u (h : _ < _) k => ?_⟩
  have := Z₁.dist_mul_mul_le (Z₁.real (Z₁.pos (g.comp f u))) (Z₁.phase (g.comp f u)) (Z₁.real 0) 1
  rw [Z₁.real_mul_phase, Z₁.dist_real, Flow.Hom.pos_map, sub_zero, Z₁.real_zero, one_mul] at this
  obtain ⟨x, m, e⟩ := ball (a := g.comp f u) (Metric.mem_ball.2 (by linarith))
  obtain ⟨a, m, e⟩ := sub x m _ (ker (x⁻¹ * f u) (by simp [e]))
  exact ⟨a, m, Flow.toQuotient_eq.1 (e.trans (mul_inv_cancel_left ..))⟩

variable {T q} in
theorem Cover.compositum (h : Cover T q W ν X) {H : Subgroup GalQ} (t : Tame j H) (l : 1 ≤ j) (k : j ≤ X) (big : 3 ≤ X) :
    ∃ (Y : Flow) (r : Z.Hom Y) (lie : Y.Lie) (Γ : Type) (_ : Group Γ) (_ : Fintype Γ) (σ : Y →* Γ) (d : Y.Hom Z₁), IsLocallyConstant σ ∧
      (∀ z, d (r z) = q z) ∧ (∀ z, σ (r z) = 1 ↔ T.galois z ∈ H) ∧ (∀ z, q z = 1 → T.galois z ∈ H → r z = 1) ∧
      ∀ χ, Smooth T q X χ → HasSmallCellEnergy (T.old.curve (.ofHom r) lie).toCurve σ (exp (-j)) (X ^ 3) (χ ∘ d) := by
  obtain ⟨E, _, gal, rfl, g, -⟩ := t
  have : E.fixingSubgroup.Normal := (InfiniteGalois.normal_iff_isGalois _).2 gal
  have : DiscreteTopology (GalQ ⧸ E.fixingSubgroup) := QuotientGroup.discreteTopology E.fixingSubgroup_isOpen
  have fin : Fintype (GalQ ⧸ E.fixingSubgroup) := @Fintype.ofFinite _ finite_of_compact_of_discrete
  obtain ⟨Y, r, f, lie, e, ker, re⟩ := Onto.exists_lie (q.1.prod (.comp ⟨QuotientGroup.mk' E.fixingSubgroup, QuotientGroup.continuous_mk⟩ T.galois))
    (Local.noSmall_prod h.lie Local.noSmall_discrete)
  replace e z : f (r z) = (q z, ↑(T.galois z)) := e z
  let d : Y.Hom Z₁ := ⟨.comp (.fst _ _) f, q.surjective.forall.2 fun z => ⟨r z, congrArg Prod.fst (e z)⟩,
    r.surjective.forall.2 fun z => by change Z₁.pos (f _).1 = _; simp [e, r.pos_hom], fun t => by change (f _).1 = _; simp [← re, e]⟩
  let σ := (MonoidHom.snd _ _).comp f.toMonoidHom
  have ed z : d (r z) = q z := congrArg Prod.fst (e z)
  have es z : σ (r z) = ↑(T.galois z) := congrArg Prod.snd (e z)
  have lc : IsLocallyConstant σ := (IsLocallyConstant.iff_continuous _).2 (map_continuous f).snd
  refine ⟨Y, ⟨r.hom, r.surjective, r.pos_hom, re⟩, lie, _, _, fin, σ, d, lc, ed, fun z => (es z).congr_left.trans (QuotientGroup.eq_one_iff _),
    fun z a b => (ker z).2 ⟨by rw [← q.pos_map, a, Z₁.pos_one], Prod.ext a ((QuotientGroup.eq_one_iff _).2 b)⟩, fun χ s => ?_⟩
  have c : IsColour (χ ∘ d) := ⟨s.continuous.comp (map_continuous d), fun _ => s.mem _, by simp [s.mul_real]⟩
  refine ⟨c, fun a ι m => ?_⟩
  have p : 0 < ι := lt_of_lt_of_le (by positivity) m.1
  refine le_of_eq_of_le ?_ ((s.le E a ⟨p, m.2.trans (by grw [← l]; exact exp_neg_one_lt_half.le)⟩).trans ?_)
  · rw [tsum_fintype]
    refine Finset.sum_congr rfl fun γ _ => (T.old.energy_curve r lie (c.isOpen lc ..)).trans (congrArg _ (funext fun z => ?_))
    simp only [Function.comp, cell_apply, ed]; rw [es, r.pos_hom]
  · gcongr ENNReal.ofReal (?_ * _ * _)
    have := log_le_log (by positivity) m.1
    rw [log_pow, log_exp] at this
    grw [show genus E + log ι⁻¹ ≤ X * X by rw [log_inv]; push_cast at this; nlinarith]; linarith

end GaussianFoundations.SlidingFunctions.Cells.Build
