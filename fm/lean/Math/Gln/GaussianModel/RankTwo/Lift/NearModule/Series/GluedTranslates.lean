import Gln.GaussianModel.RankTwo.Arithmetic.Assembly.ReducedMeans
import Gln.GaussianModel.RankTwo.Arithmetic.Assembly.SmallPlaceSets
import Gln.GaussianModel.RankTwo.Lift.NearModule.Limit.OneSetModule
import Gln.GaussianModel.RankTwo.Lift.NearModule.Series.NeutralSubspaces
import Gln.GaussianModel.RankTwo.Square.FarImages.ExcessLaws
import Gln.GaussianModel.RankTwo.Square.ModerateSize.Gluing.Defs

noncomputable section
namespace RankTwoForms.Lift.Near
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points Descent Arithmetic Arithmetic.ArithmeticSynthesis Filter Topology MeasureTheory Real
open scoped ENNReal

theorem volume_lattice (x : Lattices.Lat) : volume {x} = 0 := by
  by_contra n
  have : Countable Lattices.Lat := Set.countable_univ_iff.1 <| (Measure.countable_meas_level_set_pos (μ := volume) measurable_id).mono fun y _ => by
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq Lattices.G x y
    simpa [← measure_smul volume g {x}, pos_iff_ne_zero] using n
  suffices Countable Adele from NeZero.ne _ (Set.countable_univ.measure_zero (volume : Measure Adele))
  refine (Function.Injective.countable (f := fun t : Adele => ((Lattices.upper t : Lattices.Lat), Lattices.coord (Lattices.upper t))) fun a b e => ?_)
  simpa using congr((Lattices.basis $e.1 * Lattices.ofInt $e.2) 0 1)

theorem exists_proper {U : Set Lattices.Lat} (m : MeasurableSet U) {ε : ℝ} (p : 0 < ε) :
    ∃ V, MeasurableSet V ∧ volume.real V ∈ Set.Ioo 0 1 ∧ volume.real (symmDiff V U) ≤ ε := by
  obtain ⟨O, x, o, l⟩ := Set.exists_isOpen_lt_of_lt (μ := volume) {((1 : Lattices.G) : Lattices.Lat)} (.ofReal (min ε 1)) (by simpa [volume_lattice])
  have ⟨a, b⟩ : volume.real O < ε ∧ volume.real O < 1 := lt_min_iff.1 (ENNReal.toReal_lt_of_lt_ofReal l)
  have c : 0 < volume.real O := ENNReal.toReal_pos (o.measure_ne_zero _ ⟨_, x rfl⟩) (by finiteness)
  have le (U) : volume.real (symmDiff O U) ≤ volume.real O + volume.real U := (measureReal_mono Set.symmDiff_subset_union).trans (measureReal_union_le ..)
  have := probReal_compl_eq_one_sub (μ := volume) o.measurableSet; have := probReal_compl_eq_one_sub (μ := volume) m
  obtain z | z := le_or_gt (volume.real U) 0; exact ⟨O, o.measurableSet, ⟨c, b⟩, by linarith [le U]⟩
  obtain u | u := lt_or_ge (volume.real U) 1; exact ⟨U, m, ⟨z, u⟩, by simpa using p.le⟩
  exact ⟨Oᶜ, o.measurableSet.compl, ⟨by linarith, by linarith⟩, by rw [← compl_symmDiff_compl, compl_compl]; linarith [le Uᶜ]⟩

variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings]
  [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {Y : Coordinate W} {R : S.Realises Y} {t d : ℕ → ℝ}

theorem red_le_of_reductionRankModulo {𝒞 c} {P : Arithmetic.Path W} {B : P.Chosen R 𝒞} {d} (A : B.Residue Q d) (s : ∀ᶠ i in P.𝒰, Sound Q c (P.x i) ∧ 0 < d i)
    (X Z : P.I → L.Sub Unit) [HasLim X] [HasLim Z] (h : ∀ ε > 0, ∀ᶠ i in P.𝒰, Q.reductionRankModulo (P.x i) (d i) (X i) (Z i) ≤ ε) : A.red (ulim P.𝒰 X) ≤ A.red (ulim P.𝒰 Z) := by
  have : ((𝓝[>] (0 : ℝ)).curry (P.𝒰 : Filter P.I)).NeBot := (frequently_true_iff_neBot _).1 ((frequently_curry_iff _).2 (.of_forall fun _ => .of_forall fun _ => trivial))
  have k := (tendsto_means A.isReduction (s.mono fun _ h => (mul_pos h.2 h.1.unit_pos).le) tendsto_id (.fst + .snd) (fun i => (X i).prod (Z i))
    (m := fun y => meanAt (P.v y.2) (y.1 * (d y.2 * Q.unit (P.x y.2))) (.fst + .snd) ((X y.2).prod (Z y.2))) (by simp)).sub
      ((tendsto_rk_ultralimit P.𝒰 Z).comp (tendsto_snd.mono_left curry_le_prod))
  refine excess_eq_zero₂.1 ((exc_nonneg ..).antisymm' (le_of_forall_gt_imp_ge_of_dense fun ε p => le_trans (by simp [exc, Lin.Sub.sup_eq_map]) (le_of_tendsto k ?_)))
  refine eventually_curry_iff.2 (eventually_of_mem (Ioc_mem_nhdsGT one_pos) fun a ⟨a0, a1⟩ => (s.and (h ε p)).mono fun i ⟨⟨s, d0⟩, l⟩ => l.trans' ?_)
  have o := s.ord_eq ▸ s.order_pos; have u := s.unit_pos
  have e := excTo_eq_testAt (Θ.primes.div (P.p i)) (P.v i) (div_pos (mul_pos d0 u) o).le (X i) (Z i)
  simp only [testAt, mul_div_cancel₀ _ o.ne'] at e
  rw [Square.reductionRankModulo, e, mul_div_cancel_left₀ _ (by positivity)]
  exact sub_le_sub_right (intervalIntegral.integral_mono_on zero_le_one (integrable_rkAt ..) (integrable_rkAt ..) fun s m => by
    have := m.1; rw [mul_div_cancel₀ _ o.ne']; gcongr Remote.rkAt _ (_ * ?_) _ _; exact mul_le_of_le_one_left (by positivity) a1) _

theorem exists_glued [Q.Gluing] [H : Q.Rationals] (D : Arithmetic.Depths t d) {J : ℕ → Posn → L.Sub Unit} (r : Q.Rational Θ.field atTop t J)
    (o : ∀ n σ, On (zone 0 ∪ reserved ∪ zone 6) (J n σ)) : ∃ y, Q.Rational Θ.field atTop t y ∧ (∀ n σ, Θ.field (y n σ)) ∧
      (∃ T : Set Site, T.Countable ∧ ∀ n σ, On T (y n σ)) ∧ ∀ ε > 0, ∀ᶠ z in usual Θ t, ∀ σ : Posn, σ.1 - log z.2.1 ∈ Set.Icc 0 2 →
        Q.reductionRankModulo z.2 (d z.1) (y z.1 σ) (J z.1 z.2.1.frob) + Q.reductionRankModulo z.2 (d z.1) (J z.1 z.2.1.frob) (y z.1 σ) ≤ ε := by
  obtain ⟨B, b, f, near⟩ := Square.Gluing.glue le_rfl r D.moderate
  have c : (zone 0 ∪ reserved ∪ zone 6).Countable := by simp [countable_zone]
  choose T cT oT using fun n => (f n).1.sites
  choose g fix sub using fun n => exists_perm_zone 7 c (cT n) (by simp [disjoint_zone])
  refine ⟨_, (H.out le_rfl r.tendsto).copy g b, fun n σ => Θ.field.perm_mem _ ((f n).2 σ),
    ⟨_, c.union (countable_zone 7), fun n σ => On.mono (On.image (oT n σ) _) (sub n)⟩, fun ε p δ q => ?_⟩
  obtain ⟨η, η0, l, l'⟩ := ((eventually_le_nhds p).and ((ENNReal.continuous_ofReal.tendsto 0).eventually_le_const (u := δ) (by simpa))).exists_gt
  refine (near η η0).mono fun n h s k => (measure_mono fun x m => ?_).trans ((h s k).trans l')
  simp only [Set.mem_ofPred_eq, not_forall, not_le] at m; obtain ⟨σ, i, m⟩ := m
  rw [← On.fixed (o n _) (fix n), Square.reductionRankModulo_perm, Square.reductionRankModulo_perm] at m
  exact ⟨σ, i, l.trans_lt m⟩

theorem exists_isNear (𝒦 : Classes S) {φ} (type : IsType φ) {N : Coeff S} (X : (ℚ × Bool) × ℕ → Presented N.k S) {V : (ℚ × Bool) × ℕ → _} (m : ∀ i, MeasurableSet (level φ i))
    (mV : ∀ a, MeasurableSet (V a)) (close : ∀ a, volume.real (symmDiff (V a) (level φ a.1)) ≤ 1 / (a.2 + 1)) (ξ : ℝ) :
    ∃ η, ∀ (B : Shallow S) (x : N.Spec B.coeff), B.ξ = ξ → (∀ a, Works (X a) x (V a)) → 𝒦.IsNear x φ η := by
  by_cases w : ∃ (B : Shallow S) (x : N.Spec B.coeff), B.ξ = ξ ∧ ∀ a, Works (X a) x (V a); swap; exact ⟨0, fun B x e h => (w ⟨B, x, e, h⟩).elim⟩
  obtain ⟨B₀, _, e₀, w⟩ := w
  refine (𝒦.exists_near ⟨fun i n => X (i, n), _, fun i n => ?_, fun _ _ => (w _).degree, fun i n => let ⟨M, _, g, _⟩ := (w (i, n)).out; ⟨M, g⟩⟩ type).imp
    fun η h B x e w => h B x fun i ε p => ?_
  · have : 0 ≤ 2 - volume.real (V (i, n)) := by linarith [measureReal_le_one (μ := volume) (s := V (i, n))]
    positivity
  have pos := exp_pos (-ξ)
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1 + exp (-ξ))).eventually_le_const (u := ε) (by simpa)] with n l
  obtain ⟨M₀, M, -, takes, sides⟩ := (w (i, n)).out
  have := abs_le.1 ((abs_measureReal_sub_le_measureReal_symmDiff (mV (i, n)).nullMeasurableSet (m i).nullMeasurableSet).trans (close (i, n)))
  refine ⟨?_, M₀, M, takes, _, mV (i, n), (close _).trans (l.trans' (le_mul_of_one_le_left (by positivity) (by linarith))), ?_⟩
  · rw [e, e₀, div_eq_mul_inv _ (exp ξ), ← exp_neg]; nlinarith
  · simpa [exp_neg, div_eq_mul_inv] using sides ε p

theorem HasSeries.nearSide [Q.Gluing] [Q.Rationals] (h : HasSeries Q R t d) (same : ∀ p, Θ.primes.div p = W.primes.div p) (top : Tendsto t atTop atTop)
    (D : Arithmetic.Depths t d) (𝒦 : Classes S) {φ} (type : IsType φ) : Nonempty (NearSide R (Canonical R) Q 𝒦 φ t d) := by
  have m (i) : MeasurableSet (level φ i) := (measurableSet_lt measurable_const type.measurable).iff (.const _)
  choose V mV proper close using fun a : _ × ℕ => exists_proper (m a.1) (Nat.one_div_pos_of_nat (n := a.2))
  choose α _ J r o s typ u usu out using fun a => h (V a) (mV a) (proper a)
  choose y rational mem sites glue using fun b : Σ a, α a => exists_glued D (r b.1 b.2) (o b.1 b.2)
  choose shape index out using out
  have : Nonempty (Σ a, α a) := ⟨default, index _ 0 0⟩
  obtain ⟨f, onto⟩ := exists_surjective_nat (Σ a, α a)
  choose inv eq using onto
  obtain ⟨c, far, -, good, usual, slow⟩ := exists_stages_slow (W := W) (p := fun _ _ => True)
    ((eventually_countable_forall.2 fun a => slow_eventually (q := fun _ => (· ∈ u a)) (.of_forall fun _ => usu a)).and <|
      eventually_countable_forall.2 fun b : _ × ℕ => slow_eventually (.of_forall fun _ => glue b.1 _ (Nat.one_div_pos_of_nat (n := b.2)))) (by simp)
  choose bad rare typical using fun k : ℕ => Points.Legs.exists_bad (eventually_countable_forall.2 typ) same (δ := (k : ℝ≥0∞)⁻¹) (by simp)
  choose unit sound using fun k : ℕ => exists_sound Q (δ := (k : ℝ≥0∞)⁻¹) (by simp)
  let all k n := {x | (n, x) ∉ good} ∪ (bad k ∪ {x | ¬Sound Q (unit k) x})
  refine ⟨y ∘ f, (rational <| f ·), (mem <| f ·), (sites <| f ·), fun k n => {z | z.1 - z.2.1.leg.log ∈ box → z.2 ∈ all k n}, fun δ p => ?_, fun 𝒰 ξ N y' le => ?_⟩
  · obtain ⟨k, l⟩ := ENNReal.exists_inv_nat_lt (a := δ / 6) (by simpa using p.ne')
    refine ⟨k, ((usual _ (by simp : 0 < (k : ℝ≥0∞)⁻¹)).and (top.eventually (eventually_forall_ge_atTop.2 ((rare k).and (sound k))))).mono fun n ⟨a, b⟩ s m => ?_⟩
    grw [legs_le_window, measure_union_le, measure_union_le, a s m, (b s m).1, (b s m).2, ← ENNReal.mul_le_of_le_div l.le]; exact le_of_eq (by ring)
  refine (exists_isNear 𝒦 type (fun a => presented (shape a ξ) ξ.1 fun k => y' (inv ⟨a, index a ξ k⟩)) m mV close ξ.1).imp
    fun η h P B n A e k l pos avoid val => h _ _ (congrArg Prod.fst pos) fun a => ?_
  replace l := l.mono_right le
  simp only [all, Set.mem_ofPred_eq, Classical.not_imp, Set.mem_union, not_or, not_not, eventually_and] at avoid
  have ⟨i, j⟩ := slow ⟨P.toFar, n, _, far.comp l⟩ rfl avoid.2.1
  refine out a ξ P B n A N e _ (typical k _ avoid.2.2.1 a) pos l (i a) fun m => ?_
  rw [val, Function.comp_apply, eq]
  obtain ⟨T, cT, oT⟩ := sites ⟨a, index a ξ m⟩
  have := HasLim.of_on cT fun i => oT (n i) (posn (P.σ i))
  have := HasLim.of_on (by simp [countable_zone]) fun i => o a (index a ξ m) (n i) (P.p i).frob
  refine le_antisymm ?_ ?_ <;> refine red_le_of_reductionRankModulo A (avoid.2.2.2.and ((D.tendsto.comp l).eventually_gt_atTop 0)) _ _ fun ε p => ?_ <;>
    obtain ⟨q, lt⟩ := exists_nat_one_div_lt p <;> filter_upwards [j (⟨a, index a ξ m⟩, q), avoid.1] with i h m using le_trans (by simp) ((h (posn (P.σ i)) m.1).trans lt.le)

end RankTwoForms.Lift.Near
