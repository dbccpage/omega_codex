import Gln.GaussianModel.QuaternionForms.Threefold.Curve.Frame

noncomputable section
namespace QuaternionForms.Walls
open Set Filter Topology MeasureTheory
open scoped ENNReal ContDiff Quaternion RightActions
set_option linter.unusedSectionVars false
open Grad

variable {X κ : Type} [Fintype κ] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X] [SigmaCompactSpace X]
  {H : Set (X → ℝ≥0∞)} [Boxed H] {U K : Set X} {Y : Cut H U} {φ ψ f g w : X → ℝ} {r : ℝ}

namespace Grad

theorem tendsto_Ω {h : ℕ → X → ℝ} {ε : ℕ → ℝ} (t : TestOn φ U) (k : ∀ x ∈ tsupport φ, K ∈ boxes H x) (a : ∀ n, AffineOn H (h n) K)
    (l : ∀ n, ∀ x ∈ K, |h n x| ≤ ε n) (z : Tendsto ε atTop (𝓝 0)) (b : SmoothOn H g (tsupport φ)) : Tendsto (fun n => Y.Ω φ (h n) g) atTop (𝓝 0) := by
  have A (n) : SmoothOn H (h n) (tsupport φ) := fun x m => AffineAt.smoothAt ⟨K, k x m, a n⟩
  have key {ψ} (u : IsTest ψ) (s : tsupport ψ ⊆ tsupport φ) (p : 0 ≤ ψ) : Tendsto (fun n => Y.Ω ψ (h n) g) atTop (𝓝 0) := by
    obtain ⟨C, c⟩ := Y.energy_le ⟨u, s.trans t.2⟩ fun x m => k x (s m)
    refine squeeze_zero_norm (a := fun n => √(C * ε n ^ 2 * |(Y.Ω ψ g g).re|)) (fun n => Real.le_sqrt_of_sq_le ?_)
      ((Continuous.tendsto' (f := fun e => √(C * e ^ 2 * _)) (by fun_prop) 0 0 (by simp)).comp z)
    refine (Y.cauchy ⟨u, s.trans t.2⟩ p (fun x m => A n x (s m)) fun x m => b x (s m)).trans ((le_abs_self _).trans ?_)
    grw [abs_mul, abs_re_le, c _ _ (a n) (l n)]
  obtain ⟨C, c⟩ := t.bounded
  have u : IsTest |φ| := ⟨t.measurable.abs, ⟨C, by simpa using c⟩, t.compact.abs⟩
  have s : tsupport |φ| ⊆ tsupport φ := tsupport_comp_subset abs_zero φ
  have e (n) := (Y.measure_Ω (h n) g).apply_add t.1 u (fun x m => ⟨t.2 m, A n x m, b x m⟩) fun x m => ⟨t.2 (s m), A n x (s m), b x (s m)⟩
  simpa [e] using (key (t.1.add u) ((tsupport_add _ _).trans (union_subset subset_rfl s)) fun x => add_abs_nonneg (φ x)).sub (key u s (abs_nonneg φ))

variable (F : Frame Y) {K' : Set X} {u v : X → Vec}

structure Fits (K : Set X) (f : X → ℝ) (u : X → Vec) : Prop where
  compact : IsCompact K
  subset : K ⊆ U
  smooth : SmoothOn H f K
  memLp : MemLp u 2 (F.μ.restrict K)

structure Weak (K : Set X) (f : X → ℝ) (u : X → Vec) : Prop extends Fits F K f u where
  dens {K' : Set X} {h : H} : K' ⊆ K → IsCompact K' → SmoothOn H (coord h) K' → Dens F.μ K' (Y.Ω · (coord h) f) fun x => herm (F.v h x) (u x)

structure Strong (K : Set X) (f : X → ℝ) (u : X → Vec) : Prop extends Fits F K f u where
  dens {K' : Set X} {g : X → ℝ} {v : X → Vec} : K' ⊆ K → Weak F K' g v → Dens F.μ K' (Y.Ω · f g) fun x => herm (u x) (v x)

variable {F}

theorem Fits.mono (a : Fits F K f u) (k : IsCompact K') (s : K' ⊆ K) : Fits F K' f u :=
  ⟨k, s.trans a.subset, fun x m => a.smooth x (s m), a.memLp.mono_measure (Measure.restrict_mono_set _ s)⟩

theorem Weak.mono (a : Weak F K f u) (k : IsCompact K') (s : K' ⊆ K) : Weak F K' f u := ⟨a.1.mono k s, fun t => a.dens (t.trans s)⟩

theorem weak_coord {h} (k : IsCompact K) (s : K ⊆ U) (a : SmoothOn H (coord h) K) : Weak F K (coord h) (F.v h) :=
  ⟨⟨k, s, a, (memLp_two_iff_integrable_sq_norm (F.measurable h).aestronglyMeasurable).2 (by simpa using reL.integrable_comp (F.dens k s a a).integrable)⟩,
    fun t k b => F.dens k (t.trans s) b fun x m => a x (t m)⟩

theorem strong_coord {h} (k : IsCompact K) (s : K ⊆ U) (a : SmoothOn H (coord h) K) : Strong F K (coord h) (F.v h) :=
  ⟨(weak_coord k s a).1, fun t b => b.dens subset_rfl b.compact fun x m => a x (t m)⟩

namespace Strong

theorem mono (a : Strong F K f u) (k : IsCompact K') (s : K' ⊆ K) : Strong F K' f u := ⟨a.1.mono k s, fun t => a.dens (t.trans s)⟩

theorem weak (a : Strong F K f u) : Weak F K f u := ⟨a.1, fun s k b => by
  simpa using (a.dens s (weak_coord k (s.trans a.subset) b)).swap (s.trans a.subset) (a.mono k s).smooth b⟩

theorem pair (a : Strong F K f u) (b : Strong F K g v) : Dens F.μ K (Y.Ω · f g) fun x => herm (u x) (v x) := a.dens subset_rfl b.weak

theorem iff (a : Strong F K f u) : Strong F K f v ↔ u =ᵐ[F.μ.restrict K] v := by
  refine ⟨fun b => ?_, fun e => ⟨⟨a.compact, a.subset, a.smooth, a.memLp.ae_eq e⟩, fun s b =>
    (a.dens s b).congr ((ae_restrict_of_ae_restrict_of_subset s e).mono fun x e => by rw [e])⟩⟩
  filter_upwards [(a.pair a).unique (b.pair a), (a.pair b).unique (b.pair b)] with x e e'
  simpa [-sub_herm, -herm_sub, sub_eq_zero] using congrArg reL (show herm (u x - v x) (u x - v x) = 0 by simp [e, e'])

theorem empty : Strong F ∅ f u := ⟨⟨isCompact_empty, empty_subset _, nofun, by simp⟩, fun s _ => subset_empty_iff.1 s ▸ .empty (Y.measure_Ω _ _)⟩

theorem union (a : Strong F K f u) (b : Strong F K' f u) : Strong F (K ∪ K') f u := by
  refine ⟨⟨a.compact.union b.compact, union_subset a.subset b.subset, fun x m => m.elim (a.smooth x) (b.smooth x), ?_⟩, fun {L g v} s c => ?_⟩
  · exact (memLp_two_iff_integrable_sq_norm (aestronglyMeasurable_union_iff.2 ⟨a.memLp.aestronglyMeasurable, b.memLp.aestronglyMeasurable⟩)).2
      (IntegrableOn.union (a.memLp.integrable_norm_pow two_ne_zero) (b.memLp.integrable_norm_pow two_ne_zero))
  have d {K} (a : Strong F K f u) := a.dens inter_subset_right (c.mono (c.compact.inter a.compact) inter_subset_left)
  have := (d a).union (d b)
  rw [← inter_union_distrib_left, inter_eq_left.2 s] at this
  exact this ((Y.measure_Ω f g).mono fun x m => ⟨c.subset m, (s m).elim (a.smooth x) (b.smooth x), c.smooth x m⟩)

theorem chain [DecidableEq κ] {h : κ → X → ℝ} {u : κ → X → Vec} {Φ : (κ → ℝ) → ℝ} (k : IsCompact K) (s : K ⊆ U) (a : ∀ i, Strong F K (h i) (u i))
    (p : ContDiff ℝ ∞ Φ) (e : ∀ x ∈ K, f =ᶠ[boxes H x] fun y => Φ (h · y)) : Strong F K f fun x => ∑ i, pd i Φ (h · x) • u i x := by
  have c (i) := continuousOn_expr (contDiff_partialDeriv₂ p i) fun i => (a i).smooth
  refine ⟨⟨k, s, fun x m => ((smoothAt_pi.2 fun i => (a i).smooth x m).comp p).congr (e x m),
    memLp_finsetSum _ fun i _ => memLp_smul k (c i) (a i).memLp⟩, fun l b => ?_⟩
  simp only [sum_herm, smul_herm]
  exact (Dens.sum b.compact fun i => ((a i).dens l b).mul ((c i).mono l)).of_eq fun φ t n =>
    (Y.chain ⟨t, n.trans b.subset⟩ (fun i x m => (a i).smooth x (l (n m))) p fun x m => e x (l (n m))).1 _ fun x m => b.smooth x (n m)

theorem linear (a : Strong F K f u) (b : Strong F K g v) (r s : ℝ) : Strong F K (r • f + s • g) (r • u + s • v) := by
  have := chain (f := r • f + s • g) (h := ![f, g]) (u := ![u, v]) (Φ := fun y => ∑ i, ![r, s] i * y i) a.compact a.subset (Fin.forall_fin_two.2 ⟨a, b⟩)
    (by fun_prop) fun _ _ => .of_forall (by simp)
  simp only [partialDeriv_linear] at this
  simpa [Pi.add_def] using this

theorem sub (a : Strong F K f u) (b : Strong F K g v) : Strong F K (f - g) (u - v) := by simpa [sub_eq_add_neg] using a.linear b 1 (-1)

theorem norm_sq {u : Lp Vec 2 (F.μ.restrict K)} (a : Strong F K f u) : ‖u‖ ^ 2 = (Y.Ω (K.indicator 1) f f).re := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simpa using (((a.pair a).clm reL).indicator a.compact.measurableSet subset_rfl).symm

end Strong

variable (F)

theorem exists_linear (k : IsCompact K) (s : K ⊆ U) (b : ∀ x ∈ K, K' ∈ boxes H x) (a : f ∈ linearOn H K') : ∃ u, Strong F K f u := by
  have c (r : ℝ) : ∃ u, Strong F K (fun _ => r) u := ⟨_, .chain (κ := Empty) (h := 0) (u := 0) k s nofun (contDiff_const (c := r)) fun _ _ => .rfl⟩
  induction a using Submodule.span_induction with
  | mem f m =>
    obtain rfl | ⟨h, ⟨m, c, n⟩, rfl⟩ := m
    exacts [c 1, ⟨_, strong_coord (h := ⟨h, m⟩) k s fun x l => AffineAt.smoothAt ⟨K', b x l, affineOn_coord m c n⟩⟩]
  | zero => exact c 0
  | add f g _ _ a b => exact ⟨_, by simpa using a.choose_spec.linear b.choose_spec 1 1⟩
  | smul r f _ a => exact ⟨_, by simpa using a.choose_spec.linear a.choose_spec r 0⟩

theorem exists_affine (k : IsCompact K) (s : K ⊆ U) (b : ∀ x ∈ K, K' ∈ boxes H x) (a : AffineOn H f K') : ∃ u, Strong F K f u := by
  choose l m e using fun n : ℕ => a ((1 / 2) ^ n) (by positivity)
  have h (n) : ∃ u : Lp Vec 2 (F.μ.restrict K), Strong F K (l n) u :=
    (exists_linear F k s b (m n)).elim fun u a => ⟨_, a.iff.2 a.memLp.coeFn_toLp.symm⟩
  choose u h using h
  have i := tsupport_indicator (φ := 1) k.isClosed subset_rfl
  obtain ⟨C, c⟩ := Y.energy_le ⟨isTest_indicator k.measurableSet subset_rfl k, i.trans s⟩ fun x m => b x (i m)
  obtain ⟨v, lim⟩ := cauchySeq_tendsto_of_complete <| cauchySeq_of_le_geometric (f := u) (1 / 2) (√C * 2) (by norm_num) fun n => by
    rw [dist_eq_norm, mul_assoc, ← Real.sqrt_sq (x := 2 * (1 / 2) ^ n) (by positivity), ← Real.sqrt_mul' _ (sq_nonneg _)]
    refine Real.le_sqrt_of_sq_le <| (((h n).sub (h (n + 1))).iff.2 (Lp.coeFn_sub _ _).symm).norm_sq.trans_le <| (le_of_abs_le (abs_re_le _)).trans <|
      c _ _ (affineOn_linear (sub_mem (m _) (m _))) fun x m => ?_
    have p := abs_le.1 (e n x m)
    have q := abs_le.1 (e (n + 1) x m)
    rw [pow_succ] at q
    rw [Pi.sub_apply, abs_le]
    constructor <;> linarith
  refine ⟨v, ⟨k, s, fun x m => AffineAt.smoothAt ⟨K', b x m, a⟩, Lp.memLp v⟩, fun {L g w} o d =>
    ⟨d.compact, integrable_herm ((Lp.memLp v).mono_measure (Measure.restrict_mono_set _ o)) d.memLp, fun {φ} t p => ?_⟩⟩
  have T : TestOn φ U := ⟨t, p.trans d.subset⟩
  have B (x) (m : x ∈ tsupport φ) := b x (o (p m))
  have G : SmoothOn H g (tsupport φ) := fun x m => d.smooth x (p m)
  refine tendsto_nhds_unique (l := atTop) (f := fun n => Y.Ω φ (l n) g) ?_ ?_
  · have E (n) := Ω_linear (f := fun x => f x + -1 * l n x) (h := ![f, l n]) Y T ![1, -1] (Fin.forall_fin_two.2
      ⟨fun x k => AffineAt.smoothAt ⟨K', B x k, a⟩, fun x k => AffineAt.smoothAt ⟨K', B x k, affineOn_linear (m n)⟩⟩) G fun _ _ => .of_forall (by simp)
    have := tendsto_Ω (Y := Y) T B (fun n => a.add ((affineOn_linear (m n)).const_mul (r := -1)))
      (by simpa only [neg_one_mul, ← sub_eq_add_neg] using e) (tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 / 2) (by norm_num) (by norm_num)) G
    simp only [E] at this
    simpa using this.const_sub (Y.Ω φ f g)
  · have M : MemLp (φ • L.indicator w) 2 (F.μ.restrict K) :=
      (memLp_test t).smul (((memLp_indicator_iff_restrict d.compact.measurableSet).2 d.memLp).restrict K)
    have E (u : Lp Vec 2 (F.μ.restrict K)) : (hermitianFormBilin.lpPairing _ 2 2).flip M.toLp u = ∫ x, φ x • herm (u x) (w x) ∂F.μ := by
      rw [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lpPairing_eq_integral,
        ← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := F.μ) (smul_test_eq_zero (p.trans o))]
      refine integral_congr_ae (M.coeFn_toLp.mono fun x e => (congrArg (herm (u x)) e).trans ?_)
      by_cases m : x ∈ L
      exacts [by simp [m], by simp [image_eq_zero_of_notMem_tsupport (mt (@p x) m)]]
    rw [← E]
    exact ((map_continuous _).tendsto _).comp lim |>.congr fun n => (E (u n)).trans (((h n).dens o d).eq t p).symm

theorem exists_local {x} (m : x ∈ U) (a : SmoothAt H f x) : ∃ K ∈ boxes H x, (∃ u, Strong F K f u) ∧ ∃ p, Dens F.μ K (Y.Δ · f) p := by
  obtain ⟨n, h, Φ, p, a, e⟩ := a
  choose B b a using a
  have : ∀ᶠ y in boxes H x, y ∈ U ∧ (∀ i, B i ∈ boxes H y) ∧ f =ᶠ[boxes H y] fun y => Φ (h · y) :=
    .and (Y.isRegion x m) (.and (eventually_all.2 fun i => isRegion_interior x (b i)) (isRegion_interior x e))
  obtain ⟨K, o, s, k, -⟩ := exists_box this
  choose s b e using s
  choose u d using fun i => exists_affine F k s (fun x m => b m i) (a i)
  refine ⟨K, o, ⟨_, .chain k s d p e⟩, _, (Dens.sum k fun i => .sum k fun j => (((d i).pair (d j)).clm reL).mul
    (continuousOn_expr (contDiff_partialDeriv₂ (contDiff_partialDeriv₂ p j) i) fun i => (d i).smooth)).of_eq fun φ t l => ?_⟩
  have S (i) : SmoothOn H (h i) (tsupport φ) := fun x m => (d i).smooth x (l m)
  refine (Y.chain ⟨t, l.trans s⟩ S p fun x m => e (l m)).2.trans <| add_eq_right.2 <| Finset.sum_eq_zero fun i _ => ?_
  exact Y.Δ_affine (test_mul ⟨t, l.trans s⟩ fun x m => (smoothAt_pi.2 (S · x m)).comp (contDiff_partialDeriv₂ p i))
    fun x m => ⟨_, b (l (tsupport_mul_subset_left m)) i, a i⟩

theorem glue {E : Type} [NormedAddCommGroup E] (c : H.Countable) (μ : Measure X) {S : Set X} (o : IsOpen S) (P : Set X → (X → E) → Prop)
    (mono : ∀ {K K' u}, P K u → IsCompact K' → K' ⊆ K → P K' u) (iff : ∀ {K u v}, P K u → (P K v ↔ u =ᵐ[μ.restrict K] v)) (empty : ∀ {u}, P ∅ u)
    (union : ∀ {K K' u}, P K u → P K' u → K ∪ K' ⊆ S → P (K ∪ K') u)
    (h : ∀ x : S, ∃ K ∈ boxes H x.1, IsCompact K ∧ K ⊆ S ∧ ∃ u, AEStronglyMeasurable u (μ.restrict K) ∧ P K u) :
    ∃ u, StronglyMeasurable u ∧ (∀ x ∉ S, u x = 0) ∧ ∀ {K}, IsCompact K → K ⊆ S → P K u := by
  choose B b k s u m p using h
  obtain ⟨T, t, e⟩ := exists_subcover c b
  have := t.to_subtype
  choose! v e' using fun x m => show ∃ v, ∃ y : T, x ∈ B y ∧ u y x = v from (e x m).elim fun y h => ⟨_, ⟨y, h.1⟩, h.2, rfl⟩
  have a (y) : u y =ᵐ[μ.restrict (B y)] v := (ae_restrict_iff' (k y).measurableSet).2 <| by
    filter_upwards [ae_all_iff.2 fun z : T => ae_imp_of_ae_restrict <| (iff (mono (p y) ((k y).inter (k z)) inter_subset_left)).1
      (mono (p z) ((k y).inter (k z)) inter_subset_right)] with x h m
    exact (e' x (s y m)).elim fun z e => (h z ⟨m, e.1⟩).trans e.2
  obtain ⟨w, n, d⟩ : AEStronglyMeasurable v (μ.restrict S) := (AEStronglyMeasurable.iUnion fun y : T => (m y).congr (a y)).mono_set
    fun x m => mem_iUnion.2 ((e' x m).imp fun _ h => h.1)
  refine ⟨_, n.indicator o.measurableSet, fun _ m => indicator_of_notMem m _, fun {K} l i => ?_⟩
  obtain ⟨L, i, -, p⟩ := l.induction_on (p := fun K => ∃ L, K ⊆ L ∧ L ⊆ S ∧ P L (S.indicator w)) ⟨∅, subset_rfl, empty_subset _, empty⟩
    (fun _ _ s ⟨L, i, p⟩ => ⟨L, s.trans i, p⟩)
    (fun _ _ ⟨_, i, s, p⟩ ⟨_, j, t, q⟩ => ⟨_, union_subset_union i j, union_subset s t, union p q (union_subset s t)⟩)
    fun x m => ⟨_, mem_nhdsWithin_of_mem_nhds (nhds_le_boxes (b ⟨x, i m⟩)), _, subset_rfl, s _, (iff (p _)).2 <| (a _).trans <|
      ae_restrict_of_ae_restrict_of_subset (s _) (d.trans (indicator_ae_eq_restrict o.measurableSet).symm)⟩
  exact mono p l i

end Grad

theorem Cut.nonempty_gradient (Y : Cut H U) (c : H.Countable) : Nonempty Y.Gradient := by
  obtain ⟨F⟩ := nonempty_frame Y c
  have o (f) := (isRegion_smooth Y f).isOpen
  choose d m z a using fun f => glue c F.μ (o f) (Strong F · f) Strong.mono Strong.iff .empty (fun a b _ => a.union b) fun x =>
    let ⟨K, b, ⟨u, a⟩, _⟩ := exists_local F x.2.1 x.2.2
    ⟨K, b, a.compact, subset_inter a.subset a.smooth, u, a.memLp.aestronglyMeasurable, a⟩
  choose Δ n z' b using fun f => glue c F.μ (o f) (fun K => Dens F.μ K (Y.Δ · f)) Dens.mono (fun d => ⟨d.unique, d.congr⟩) (.empty (Y.measure_Δ f))
    (fun a b s => a.union b ((Y.measure_Δ f).mono s)) fun x =>
      let ⟨K, b, ⟨_, a⟩, p, d⟩ := exists_local F x.2.1 x.2.2
      ⟨K, b, a.compact, subset_inter a.subset a.smooth, p, d.integrable.aestronglyMeasurable, d⟩
  refine ⟨{
    μ := F.μ, d, Δ, minimal := ?_
    ae_mem := F.minimal.mono fun _ ⟨_, h⟩ => h.1.1
    measurable_d f := (m f).measurable
    measurable_Δ f := (n f).measurable
    junk h := ⟨z _ _ h, z' _ _ h⟩
    memLp_d k s h := (a _ k (subset_inter s h)).memLp
    integrableOn_Δ k s h := (b _ k (subset_inter s h)).integrable
    Ω_eq t p q := ((a _ t.compact (subset_inter t.2 p)).pair (a _ t.compact (subset_inter t.2 q))).eq t.1 subset_rfl
    Δ_eq t p := (b _ t.compact (subset_inter t.2 p)).eq t.1 subset_rfl }⟩
  filter_upwards [F.minimal, (ae_ball_iff c).2 fun h m => ae_of_compact (o (coord ⟨h, m⟩)) fun K s k =>
    (a _ k s).iff.1 (strong_coord k (fun _ m => (s m).1) fun _ m => (s m).2)] with x ⟨h, s, n⟩ e
  exact ⟨h, h.2, (e h h.2 s).trans_ne n⟩

end QuaternionForms.Walls
