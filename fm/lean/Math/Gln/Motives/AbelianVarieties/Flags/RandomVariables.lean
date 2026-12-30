import Gln.GaussianModel.Foundations.Flag.Opposite
import Mathlib.Order.PrimeSeparator
import Mathlib.Order.Sublattice
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.OuterMeasure.OfAddContent
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.Real

noncomputable section
namespace AbelianMotives.Flags
open GaussianFoundations MeasureTheory ProbabilityTheory Filter Topology Set
open scoped symmDiff

universe u

theorem exists_stone (β : Type u) [DistribLattice β] [BoundedOrder β] : ∃ (Ω : Type u) (φ : β → Set Ω), φ ⊥ = ∅ ∧ φ ⊤ = univ ∧
    (∀ X Y, φ (X ⊔ Y) = φ X ∪ φ Y) ∧ (∀ X Y, φ (X ⊓ Y) = φ X ∩ φ Y) ∧
    ∀ (X : ℕ → β) Y, Antitone X → ⋂ n, φ (X n) ⊆ φ Y → ∃ n, X n ≤ Y := by
  refine ⟨{J : Order.Ideal β // J.IsPrime}, fun X => {J | X ∉ J.1}, ?_, ?_, fun X Y => ?_, fun X Y => ?_, fun X Y anti h => ?_⟩
  · ext J; simp
  · exact eq_univ_of_forall fun J => J.2.toIsProper.top_notMem
  · ext J; simp only [mem_ofPred_eq, mem_union, Order.Ideal.sup_mem_iff]; tauto
  · ext J
    exact ⟨fun h => ⟨fun x => h (J.1.lower inf_le_left x), fun x => h (J.1.lower inf_le_right x)⟩,
      fun h k => (J.2.mem_or_mem k).elim h.1 h.2⟩
  · by_contra! n
    have F : Order.IsPFilter {Z | ∃ n, X n ≤ Z} := .of_def ⟨X 0, 0, le_rfl⟩
      (by
        rintro a ⟨i, hi⟩ b ⟨j, hj⟩
        exact ⟨X (max i j), ⟨_, le_rfl⟩, (anti (le_max_left ..)).trans hi, (anti (le_max_right ..)).trans hj⟩)
      (by rintro x y l ⟨i, hi⟩; exact ⟨i, hi.trans l⟩)
    obtain ⟨J, p, l, d⟩ := DistribLattice.prime_ideal_of_disjoint_filter_ideal (F := F.toPFilter) (I := Order.Ideal.principal Y)
      (disjoint_left.2 fun Z ⟨i, hi⟩ k => n i (hi.trans k))
    exact h (a := ⟨J, p⟩) (mem_iInter.2 fun i => disjoint_left.1 d ⟨i, le_rfl⟩) (l Order.Ideal.mem_principal_self)

theorem exists_dist_eq {α β : Type*} [MetricSpace α] [CompleteSpace α] (e : β → α) (d : β → ℝ) (b : ℕ → β)
    (z : Tendsto (fun n => d (b n)) atTop (𝓝 0)) (t : ∀ c, Tendsto (fun n => dist (e (b n)) (e c)) atTop (𝓝 (d c))) :
    ∃ x, ∀ c, dist x (e c) = d c := by
  obtain ⟨x, l⟩ := cauchySeq_tendsto_of_complete (u := fun n => e (b n)) <| Metric.cauchySeq_iff.2 fun ε p => by
    obtain ⟨k, h⟩ := (z.eventually_lt_const (half_pos p)).exists
    obtain ⟨N, h⟩ := eventually_atTop.1 ((t (b k)).eventually_lt_const h)
    exact ⟨N, fun i hi j hj => by linarith [h i hi, h j hj, dist_triangle_right (e (b i)) (e (b j)) (e (b k))]⟩
  exact ⟨x, fun c => tendsto_nhds_unique (l.dist tendsto_const_nhds) (t c)⟩

variable {α : Type u} [Lattice α] [BoundedOrder α] [RankLattice α] {T : Type*} [m : MeasurableSpace T] {μ : Measure T} {e : Set T → α}

structure Events (μ : Measure T) (e : Set T → α) : Prop where
  rk_eq (A : Set T) : MeasurableSet A → rk (e A) = μ.real A
  union (A B : Set T) : MeasurableSet A → MeasurableSet B → e (A ∪ B) = e A ⊔ e B

namespace Events
variable {A B : Set T}

theorem mono (h : Events μ e) (a : MeasurableSet A) (b : MeasurableSet B) (l : A ⊆ B) : e A ≤ e B := by
  rw [← sup_eq_right, ← h.union A B a b, union_eq_right.2 l]

theorem inter [IsFiniteMeasure μ] (h : Events μ e) (a : MeasurableSet A) (b : MeasurableSet B) : e (A ∩ B) = e A ⊓ e B := by
  refine eq_of_le_of_rk_le (le_inf (h.mono (a.inter b) a inter_subset_left) (h.mono (a.inter b) b inter_subset_right)) ?_
  have x := rk_sup_add_inf (e A) (e B)
  rw [← h.union A B a b, h.rk_eq _ (a.union b), h.rk_eq _ a, h.rk_eq _ b] at x
  have y := measureReal_union_add_inter (μ := μ) (s := A) b
  rw [h.rk_eq _ (a.inter b)]; linarith

theorem congr (h : Events μ e) (a : MeasurableSet A) (b : MeasurableSet B) (l : A =ᵐ[μ] B) : e A = e B := by
  have x {A B : Set T} (a : MeasurableSet A) (b : MeasurableSet B) (l : A =ᵐ[μ] B) : e B = e (A ∪ B) := by
    refine eq_of_le_of_rk_le (h.mono b (a.union b) subset_union_right) ?_
    rw [h.rk_eq _ (a.union b), h.rk_eq _ b]
    exact (measureReal_congr (union_ae_eq_right.2 (ae_le_set.1 l.le))).le
  rw [x a b l, x b a l.symm, union_comm]

variable [CompleteSpace α]

theorem extend {𝒜 : Set (Set T)} (μ : Measure T) [IsFiniteMeasure μ] (a : IsSetAlgebra 𝒜) (gen : m = .generateFrom 𝒜) (e : Set T → α)
    (union : ∀ V ∈ 𝒜, ∀ W ∈ 𝒜, e (V ∪ W) = e V ⊔ e W) (r : ∀ V ∈ 𝒜, rk (e V) = μ.real V) :
    ∃ u : Set T → α, Events μ u ∧ ∀ V ∈ 𝒜, u V = e V := by
  have D := Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite μ a gen
  have d {V W} (v : V ∈ 𝒜) (w : W ∈ 𝒜) : dist (e V) (e W) = μ.real (V ∆ W) := by
    have x {V W} (v : V ∈ 𝒜) (w : W ∈ 𝒜) : exc (e V) (e W) = μ.real (V \ W) := by
      rw [exc, ← union V v W w, r _ (a.union_mem v w), r W w, ← measureReal_sdiff subset_union_right (D.measurable W w), union_sdiff_right]
    rw [dist_eq_excess_add_excess, x v w, x w v, measureReal_symmDiff_eq (D.measurable V v) (D.measurable W w)]
  have tri (A B C : Set T) : μ.real (A ∆ C) ≤ μ.real (A ∆ B) + μ.real (B ∆ C) := measureReal_symmDiff_le C
  have seq {V} (h : MeasurableSet V) : ∃ W : ℕ → 𝒜, Tendsto (fun n => μ.real (V ∆ W n)) atTop (𝓝 0) := by
    choose W w l using fun n : ℕ => D.approx V h (by simp) (1 / (n + 1)) (by positivity)
    exact ⟨fun n => ⟨W n, w n⟩, squeeze_zero (by simp) (fun n => (ENNReal.toReal_lt_of_lt_ofReal (l n)).le) tendsto_one_div_add_atTop_nhds_zero_nat⟩
  have ex V : ∃ X : α, MeasurableSet V → ∀ W : 𝒜, dist X (e W) = μ.real (V ∆ W) := by
    by_cases h : MeasurableSet V; swap; · exact ⟨⊥, (absurd · h)⟩
    obtain ⟨W, l⟩ := seq h
    refine (exists_dist_eq (fun W : 𝒜 => e W) (fun W => μ.real (V ∆ W)) W l fun C => ?_).imp fun _ k _ => k
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (by simp) (fun n => ?_) l)
    rw [d (W n).2 C.2, Real.dist_eq, abs_le]
    have := tri (W n) V C; rw [symmDiff_comm _ V] at this
    constructor <;> linarith [tri V (W n) C]
  choose f k using ex
  have lim {V} (h : MeasurableSet V) {W : ℕ → 𝒜} (l : Tendsto (fun n => μ.real (V ∆ W n)) atTop (𝓝 0)) : Tendsto (fun n => e (W n)) atTop (𝓝 (f V)) :=
    tendsto_iff_dist_tendsto_zero.2 (l.congr fun n => by rw [dist_comm, k V h])
  refine ⟨f, ⟨fun V h => ?_, fun V V' h h' => ?_⟩, fun V v => by simpa using k V (D.measurable V v) ⟨V, v⟩⟩
  · simpa [show e ∅ = ⊥ by simpa using r ∅ a.empty_mem, Set.symmDiff_def, dist_eq_rk] using k _ h ⟨∅, a.empty_mem⟩
  · obtain ⟨W, l⟩ := seq h; obtain ⟨W', l'⟩ := seq h'
    refine tendsto_nhds_unique (lim (h.union h') (W := fun n => ⟨_, a.union_mem (W n).2 (W' n).2⟩) ?_)
      (((lim h l).sup_nhds (lim h' l')).congr fun n => (union _ (W n).2 _ (W' n).2).symm)
    exact squeeze_zero (by simp) (fun n => (measureReal_mono union_symmDiff_union_subset).trans (measureReal_union_le ..)) (by simpa using l.add l')

end Events

theorem exists_space [CompleteSpace α] {B : Set α} (sub : IsSublattice B) (bot : ⊥ ∈ B) (top : ⊤ ∈ B) (cpl : ∀ X ∈ B, ∃ X' ∈ B, IsCompl X X')
    (dis : ∀ X ∈ B, ∀ Y ∈ B, ∀ Z ∈ B, X ⊓ (Y ⊔ Z) = X ⊓ Y ⊔ X ⊓ Z) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsFiniteMeasure μ) (e : Set Ω → α) (φ : B → Set Ω),
      Events μ e ∧ e univ = ⊤ ∧ Monotone φ ∧ ∀ X, MeasurableSet (φ X) ∧ e (φ X) = X := by
  let S : Sublattice α := ⟨B, sub.supClosed, sub.infClosed⟩
  let _ : DistribLattice S := .ofInfSupLe fun X Y Z => (dis _ X.2 _ Y.2 _ Z.2).le
  let _ : BoundedOrder S := { top := ⟨⊤, top⟩, bot := ⟨⊥, bot⟩, le_top := fun _ => (le_top : _ ≤ (⊤ : α)), bot_le := fun _ => (bot_le : (⊥ : α) ≤ _) }
  obtain ⟨Ω, φ, fb, ft, fs, fi, fc⟩ := exists_stone S
  have refl {X Y : S} (h : φ X ⊆ φ Y) : X ≤ Y := (fc (fun _ => X) Y antitone_const (by rwa [iInter_const])).choose_spec
  have inj : Function.Injective φ := fun X Y h => le_antisymm (refl h.le) (refl h.ge)
  have mono : Monotone φ := fun X Y h => by rw [← sup_eq_right.2 h, fs]; exact subset_union_left
  have : Nonempty S := ⟨⊥⟩
  obtain ⟨e, he⟩ : ∃ e : Set Ω → α, ∀ X, e (φ X) = X := ⟨fun V => (Function.invFun φ V : S), fun X => congrArg Subtype.val (Function.leftInverse_invFun inj X)⟩
  have a : IsSetAlgebra (range φ) := by
    refine ⟨⟨⊥, fb⟩, ?_, ?_⟩
    · rintro _ ⟨X, rfl⟩
      obtain ⟨Y, y, c⟩ := cpl _ X.2
      refine ⟨⟨Y, y⟩, (IsCompl.compl_eq (.of_eq ?_ ?_)).symm⟩
      · exact (fi ..).symm.trans ((congrArg φ (Subtype.ext c.inf_eq_bot)).trans fb)
      · exact (fs ..).symm.trans ((congrArg φ (Subtype.ext c.sup_eq_top)).trans ft)
    · rintro _ _ ⟨X, rfl⟩ ⟨Y, rfl⟩; exact ⟨_, fs X Y⟩
  have union : ∀ V ∈ range φ, ∀ W ∈ range φ, e (V ∪ W) = e V ⊔ e W := by
    rintro _ ⟨X, rfl⟩ _ ⟨Y, rfl⟩; rw [← fs, he, he, he]; rfl
  have inter : ∀ V ∈ range φ, ∀ W ∈ range φ, e (V ∩ W) = e V ⊓ e W := by
    rintro _ ⟨X, rfl⟩ _ ⟨Y, rfl⟩; rw [← fi, he, he, he]; rfl
  have eb : e ∅ = ⊥ := by rw [← fb, he]; rfl
  let m : MeasurableSpace Ω := .generateFrom (range φ)
  let c : AddContent ENNReal (range φ) := a.isSetRing.addContent_of_union (fun V => .ofReal (rk (e V))) (by simp [eb]) fun v w d => by
    rw [← ENNReal.ofReal_add (by simp) (by simp), ← rk_sup_add_inf, ← inter _ v _ w]; simp [d.inter_eq, eb, union _ v _ w]
  have z ⦃V : ℕ → Set Ω⦄ (v : ∀ n, V n ∈ range φ) (anti : Antitone V) (em : ⋂ n, V n = ∅) : Tendsto (fun n => c (V n)) atTop (𝓝 0) := by
    choose X hX using v
    obtain ⟨N, hN⟩ := fc X ⊥ (fun i j l => refl (by rw [hX, hX]; exact anti l)) (by simp [hX, em])
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n l
    have : V n = ∅ := subset_eq_empty (anti l) (by rw [← hX, le_bot_iff.1 hN, fb])
    rw [this, addContent_empty]
  have σ := isSigmaSubadditive_of_addContent_iUnion_eq_tsum a.isSetRing
    (addContent_iUnion_eq_sum_of_tendsto_zero a.isSetRing c (fun _ _ => ENNReal.ofReal_ne_top) z)
  let μ := c.measure a.isSetRing.isSetSemiring le_rfl σ
  have q {V} (v : V ∈ range φ) : μ V = .ofReal (rk (e V)) := c.measure_eq _ rfl σ v
  have fin : IsFiniteMeasure μ := ⟨by simp [q a.univ_mem]⟩
  obtain ⟨u, hu, k⟩ := Events.extend μ a rfl e union fun V v => by simp [Measure.real, q v]
  refine ⟨Ω, m, μ, fin, u, φ, hu, ?_, mono, fun X => ⟨.basic _ ⟨X, rfl⟩, (k _ ⟨X, rfl⟩).trans (he X)⟩⟩
  rw [k _ a.univ_mem, ← ft, he]; rfl

theorem Events.exists_measurable_superlevel_eq [IsFiniteMeasure μ] (h : Events μ e) (top : e univ = ⊤) (y : GaussianFoundations.Flag α) {A : ℝ → Set T} (anti : Antitone A)
    (a : ∀ t, MeasurableSet (A t)) (k : ∀ t, e (A t) = y t) : ∃ Y : T → ℝ, Measurable Y ∧ ∀ t, e {ω | t ≤ Y ω} = y t := by
  classical
  let W (ω : T) : EReal := ⨆ q : ℚ, if ω ∈ A q then ((q : ℝ) : EReal) else ⊥
  have w : Measurable W := .iSup fun q => .ite (a q) measurable_const measurable_const
  have s (t : ℝ) : MeasurableSet {ω | (t : EReal) ≤ W ω} := measurableSet_le measurable_const w
  have x (t : ℝ) : e {ω | (t : EReal) ≤ W ω} = y t := by
    refine le_antisymm (ge_of_tendsto (y.tendsto_lt t) ?_) (k t ▸ h.mono (a t) (s t) fun ω o => ?_)
    · filter_upwards [self_mem_nhdsWithin] with r l
      refine k r ▸ h.mono (s t) (a r) fun ω o => ?_
      obtain ⟨q, p⟩ := lt_iSup_iff.1 ((EReal.coe_lt_coe_iff.2 l).trans_le o)
      split_ifs at p with c
      · exact anti (EReal.coe_lt_coe_iff.1 p).le c
      · exact absurd p not_lt_bot
    · change (t : EReal) ≤ W ω
      refine le_of_forall_lt fun c l => ?_
      obtain ⟨q, p, p'⟩ := EReal.lt_iff_exists_rat_btwn.1 l
      exact lt_iSup_iff.2 ⟨q, by rwa [if_pos (anti (EReal.coe_lt_coe_iff.1 p').le o)]⟩
  have x' (t : ℝ) : μ.real {ω | (t : EReal) ≤ W ω} = rk (y t) := by rw [← h.rk_eq _ (s t), x]
  have nt : μ {ω | W ω = ⊤} = 0 := by
    rw [← measureReal_eq_zero_iff]
    refine le_antisymm (ge_of_tendsto' (by simpa using Flag.tendsto_rk y.tendsto_atTop) fun t => ?_) measureReal_nonneg
    exact x' t ▸ measureReal_mono fun ω (o : W ω = ⊤) => (o ▸ le_top : (t : EReal) ≤ W ω)
  have nb : μ {ω | W ω = ⊥} = 0 := by
    rw [← measureReal_eq_zero_iff]
    refine le_antisymm (ge_of_tendsto' (by simpa using (Flag.tendsto_rk y.tendsto_atBot).const_sub (rk (⊤ : α))) fun t => ?_) measureReal_nonneg
    rw [← x', ← top, h.rk_eq _ .univ, ← measureReal_compl (s t)]
    exact measureReal_mono fun ω (o : W ω = ⊥) => by simp [o]
  have w' : Measurable fun ω => (W ω).toReal := w.ereal_toReal
  refine ⟨_, w', fun t => (h.congr (measurableSet_le measurable_const w') (s t) ?_).trans (x t)⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 nt, measure_eq_zero_iff_ae_notMem.1 nb] with ω p p'
  change (t ≤ (W ω).toReal) = ((t : EReal) ≤ W ω)
  rw [← EReal.coe_le_coe_iff, EReal.coe_toReal p p']

theorem ae_eq_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι] {X : (ι → ℝ) → T → ℝ} {v : ι → ℝ} (l : ∀ c, MemLp (X c) 2 μ)
    (h : ∀ c c', ∫ ω, X c ω * X c' ω ∂μ = ∑ k, c k * c' k * v k) (c : ι → ℝ) :
    X c =ᵐ[μ] fun ω => c ⬝ᵥ fun k => X (Pi.single k 1) ω := by
  set g : T → ℝ := fun ω => c ⬝ᵥ fun k => X (Pi.single k 1) ω with hg
  have lg : MemLp g 2 μ := memLp_finsetSum _ fun k _ => (l _).const_mul _
  have x {f : T → ℝ} (lf : MemLp f 2 μ) : ∫ ω, g ω * f ω ∂μ = ∑ k, c k * ∫ ω, X (Pi.single k 1) ω * f ω ∂μ := by
    simp only [hg, dotProduct, Finset.sum_mul, mul_assoc]
    rw [integral_finsetSum]
    · simp only [integral_const_mul]
    · exact fun k _ => ((l _).integrable_mul lf).const_mul _
  have y (c') : ∫ ω, g ω * X c' ω ∂μ = ∑ k, c k * c' k * v k := by
    rw [x (l c')]; simp [h, Pi.single_apply, mul_assoc]
  have z : ∫ ω, g ω * g ω ∂μ = ∑ k, c k * c k * v k := by
    rw [x lg]; simp only [mul_comm _ (g _), y]; simp [Pi.single_apply, mul_assoc]
  have i := ((l c).sub lg).integrable_sq
  have i1 : Integrable (fun ω => X c ω * X c ω) μ := (l c).integrable_mul (l c)
  have i2 : Integrable (fun ω => 2 * (g ω * X c ω)) μ := (lg.integrable_mul (l c)).const_mul 2
  have i3 : Integrable (fun ω => g ω * g ω) μ := lg.integrable_mul lg
  have i4 : Integrable (fun ω => X c ω * X c ω - 2 * (g ω * X c ω)) μ := i1.sub i2
  have : ∫ ω, (X c - g) ω ^ 2 ∂μ = 0 := by
    rw [show (fun ω => (X c - g) ω ^ 2) = fun ω => X c ω * X c ω - 2 * (g ω * X c ω) + g ω * g ω by ext; simp; ring,
      integral_add i4 i3, integral_sub i1 i2, integral_const_mul, h, y, z]
    ring
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) i).1 this] with ω p
  simpa [sub_eq_zero] using p

theorem eq_pi_gaussianReal {ι : Type*} [Fintype ι] {ν : Measure (ι → ℝ)} [IsFiniteMeasure ν] {v : ι → ℝ} (pos : ∀ k, 0 ≤ v k)
    (h : ∀ c, ν.map (c ⬝ᵥ ·) = gaussianReal 0 (∑ k, c k ^ 2 * v k).toNNReal) : ν = Measure.pi fun k => gaussianReal 0 (v k).toNNReal := by
  classical
  refine Measure.ext_of_charFunDual (funext fun f => ?_)
  have x : (f : (ι → ℝ) → ℝ) = ((fun k => f (Pi.single k 1)) ⬝ᵥ ·) := by
    ext g; conv_lhs => rw [pi_eq_sum_univ' g]
    simp [dotProduct, mul_comm]
  have y (k : ι) : (f.comp (.single ℝ (fun _ => ℝ) k) : ℝ → ℝ) = (f (Pi.single k 1) * ·) := by
    ext t; rw [mul_comm, ← smul_eq_mul, ← map_smul, ← Pi.single_smul]; simp
  rw [charFunDual_pi, charFunDual_eq_charFun_map_one]
  simp only [charFunDual_eq_charFun_map_one, y, charFun_map_mul, charFun_gaussianReal]
  generalize (fun k => f (Pi.single k 1)) = c at x
  have w (k : ι) : f (Pi.single k 1) = c k := by simp [x]
  rw [← Complex.exp_sum]
  simp only [w]
  rw [x, h, charFun_gaussianReal, Real.coe_toNNReal _ (Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (pos k))]
  simp [Real.coe_toNNReal _ (pos _), Finset.sum_div, mul_comm]

theorem exists_events_of_boolean [CompleteSpace α] {B : Set α} (sub : IsSublattice B) (bot : ⊥ ∈ B) (top : ⊤ ∈ B)
    (cpl : ∀ X ∈ B, ∃ X' ∈ B, IsCompl X X') (dis : ∀ X ∈ B, ∀ Y ∈ B, ∀ Z ∈ B, X ⊓ (Y ⊔ Z) = X ⊓ Y ⊔ X ⊓ Z)
    {ι : Type*} [Fintype ι] {q : (ι → ℝ) → GaussianFoundations.Flag α} (mem : ∀ c t, q c t ∈ B) {v : ι → ℝ} (pos : ∀ k, 0 ≤ v k)
    (hp : ∀ c c', Flag.pair (q c) (q c') = ∑ k, c k * c' k * v k) (hl : ∀ c, (q c).law = gaussianReal 0 (∑ k, c k ^ 2 * v k).toNNReal) :
    ∃ ev : Set (ι → ℝ) → α, Events (Measure.pi fun k => gaussianReal 0 (v k).toNNReal) ev ∧ ∀ c t, q c t = ev {g | t ≤ c ⬝ᵥ g} := by
  classical
  obtain ⟨Ω, _, μ, _, e, φ, h, et, mono, k⟩ := exists_space sub bot top cpl dis
  choose X mX hX using fun c => h.exists_measurable_superlevel_eq et (q c) (A := fun t => φ ⟨q c t, mem c t⟩) (fun s t l => mono ((q c).antitone l))
    (fun t => (k _).1) fun t => (k _).2
  have s (c t) : MeasurableSet {ω | t ≤ X c ω} := measurableSet_le measurable_const (mX c)
  have law (c) : (q c).law = μ.map (X c) := Flag.law_eq _ fun t => by
    rw [map_measureReal_apply (mX c) measurableSet_Ici, ← hX, h.rk_eq _ (s c t)]; rfl
  have l (c) : MemLp (X c) 2 μ := by
    have := (q c).memLp
    rw [law] at this
    exact this.comp_of_map (mX c).aemeasurable
  have p (c c') : ∫ ω, X c ω * X c' ω ∂μ = ∑ k, c k * c' k * v k := by
    have m : Measurable fun ω => (X c ω, X c' ω) := (mX c).prodMk (mX c')
    rw [← hp, Flag.pair, Flag.joint_eq_map (q c) (q c') (P := μ) m fun a b => by
      rw [← hX, ← hX, ← h.inter (s c a) (s c' b), h.rk_eq _ ((s c a).inter (s c' b))]; rfl,
      integral_map m.aemeasurable (by fun_prop)]
  have ae := ae_eq_dotProduct l p
  let G (ω : Ω) (k : ι) : ℝ := X (Pi.single k 1) ω
  have mG : Measurable G := measurable_pi_iff.2 fun k => mX _
  have md (c : ι → ℝ) : Measurable (c ⬝ᵥ · : (ι → ℝ) → ℝ) := Finset.measurable_sum _ fun k _ => (measurable_pi_apply k).const_mul _
  have g := eq_pi_gaussianReal (ν := μ.map G) pos fun c => by
    rw [Measure.map_map (md c) mG, ← hl, law]; exact Measure.map_congr (ae c).symm
  refine ⟨fun A => e (G ⁻¹' A), ⟨fun A a => ?_, fun A B a b => h.union _ _ (mG a) (mG b)⟩, fun c t => ?_⟩
  · rw [← g, map_measureReal_apply mG a, h.rk_eq _ (mG a)]
  · rw [← hX]
    refine h.congr (s c t) (mG (measurableSet_le measurable_const (md c))) ?_
    filter_upwards [ae c] with ω o
    exact congrArg (t ≤ ·) o

end AbelianMotives.Flags
