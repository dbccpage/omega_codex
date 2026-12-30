import Gln.GaussianModel.QuaternionForms.Walls.Smooth.Affine

noncomputable section
namespace QuaternionForms.Walls
open Set Filter Topology MeasureTheory
open scoped ENNReal ContDiff

variable {X X' X'' κ : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace X''] {H H₁ : Set (X → ℝ≥0∞)} {H' : Set (X' → ℝ≥0∞)}
  {H'' : Set (X'' → ℝ≥0∞)} {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {x : X} {K U V : Set X} {f g φ ψ : X → ℝ} {u w : X → F} {h : X → ℝ≥0∞} {r : ℝ} {q : Form X} {c c' : Multiset (Form X)} {π : X' → X}

namespace Elem

theorem smoothAt_expr [Fintype κ] {t : κ → X → ℝ} {Φ : (κ → ℝ) → F} (d : ContDiff ℝ ∞ Φ) (a : ∀ i, AffineAt H (t i) x)
    (e : u =ᶠ[boxes H x] fun y => Φ (t · y)) : SmoothAt H u x :=
  let σ := Fintype.equivFin κ
  ⟨_, t ∘ σ.symm, fun y => Φ fun i => y (σ i), by fun_prop, fun _ => a _, by simpa using e⟩

theorem exists_global [FiniteDimensional ℝ F] {Φ : F → G} {O C : Set F} (d : ContDiffOn ℝ ∞ Φ O) (o : IsOpen O) (k : IsCompact C) (s : C ⊆ O) :
    ∃ Ψ, ContDiff ℝ ∞ Ψ ∧ ∀ y ∈ C, Ψ =ᶠ[𝓝 y] Φ := by
  obtain ⟨χ, a, b, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (modelWithCornersSelf ℝ F) (n := ⊤) o.isClosed_compl k.isClosed
    (disjoint_compl_left_iff.2 s)
  rw [eventually_nhdsSet_iff_forall] at a b
  refine ⟨fun y => χ y • Φ y, contDiff_iff_contDiffAt.2 fun y => ?_, fun y m => (b y m).mono fun z e => by simp [e]⟩
  by_cases m : y ∈ O
  · exact χ.contMDiff.contDiff.contDiffAt.smul (d.contDiffAt (o.mem_nhds m))
  · exact (contDiffAt_const (c := 0)).congr_of_eventuallyEq ((a y m).mono fun z e => by simp [e])

theorem tendsto_affine (k : ∀ h ∈ H, Continuous h) (a : AffineAt H f x) : Tendsto f (boxes H x) (𝓝 (f x)) := by
  obtain ⟨K, m, a⟩ := a
  have i := mem_of_mem_boxes m
  refine Metric.tendsto_nhds.2 fun ε p => ?_
  obtain ⟨l, n, b⟩ := a (ε / 3) (by positivity)
  have t : Tendsto l (boxes H x) (𝓝 (l x)) := linearOn_induction (P := fun l => Tendsto l (boxes H x) (𝓝 (l x))) n tendsto_const_nhds
    (fun h m _ n => (ENNReal.tendsto_toReal (n x i)).comp (tendsto_coord m (k h m))) (fun _ _ => .add) fun r _ a => a.const_mul r
  filter_upwards [m, Metric.tendsto_nhds.1 t (ε / 3) (by positivity)] with y j d
  grind [b x i, b y j, Real.dist_eq]

end Elem
open Elem

theorem SmoothAt.congr (a : SmoothAt H u x) (e : w =ᶠ[boxes H x] u) : SmoothAt H w x :=
  let ⟨n, h, Φ, d, a, k⟩ := a
  ⟨n, h, Φ, d, a, e.trans k⟩

theorem SmoothAt.continuousAt (a : SmoothAt H u x) : ContinuousAt u x := by
  obtain ⟨n, h, Φ, d, a, e⟩ := a
  refine (d.continuous.continuousAt.comp (continuousAt_pi.2 fun i => ?_)).congr (e.filter_mono nhds_le_boxes).symm
  obtain ⟨K, m, a⟩ := a i
  exact a.concOn.continuousOn.continuousAt (nhds_le_boxes m)

theorem SmoothAt.comp {Φ : F → G} (a : SmoothAt H u x) (d : ContDiff ℝ ∞ Φ) : SmoothAt H (fun x => Φ (u x)) x :=
  let ⟨n, h, _, k, a, e⟩ := a
  ⟨n, h, _, d.comp k, a, e.fun_comp Φ⟩

theorem SmoothAt.comp_on [FiniteDimensional ℝ F] {Φ : F → G} {O C : Set F} (a : SmoothAt H u x) (d : ContDiffOn ℝ ∞ Φ O) (o : IsOpen O)
    (k : IsCompact C) (s : C ⊆ O) (m : ∀ᶠ y in boxes H x, u y ∈ C) : SmoothAt H (fun x => Φ (u x)) x :=
  let ⟨_, d, e⟩ := exists_global d o k s
  (a.comp d).congr (m.mono fun _ m => (e _ m).eq_of_nhds.symm)

theorem SmoothAt.comp_of_eventually [T2Space X] [Boxed H] [FiniteDimensional ℝ F] {Φ : F → G} {O : Set F} (a : SmoothAt H u x)
    (d : ContDiffOn ℝ ∞ Φ O) (o : IsOpen O) (m : ∀ᶠ y in boxes H x, u y ∈ O) : SmoothAt H (fun x => Φ (u x)) x := by
  obtain ⟨K, n, s, k, -⟩ := exists_box (inter_mem m (isRegion_smoothAt x a))
  exact a.comp_on d o (k.image_of_continuousOn fun y i => (SmoothAt.continuousAt (s i).2).continuousWithinAt)
    (image_subset_iff.2 fun y i => (s i).1) (mem_of_superset n (subset_preimage_image u K))

theorem SmoothAt.tendsto (k : ∀ h ∈ H, Continuous h) (a : SmoothAt H u x) : Tendsto u (boxes H x) (𝓝 (u x)) := by
  obtain ⟨n, h, Φ, d, a, e⟩ := a
  rw [(e.filter_mono nhds_le_boxes).eq_of_nhds]
  exact ((d.continuous.tendsto _).comp (tendsto_pi_nhds.2 fun i => tendsto_affine k (a i))).congr' e.symm

theorem smoothAt_coords [Fintype κ] {t : κ → X → ℝ≥0∞} {Φ : (κ → ℝ) → F} {R : NNReal} (m : ∀ a, t a ∈ H) (k : ∀ a, Continuous (t a))
    (d : ContDiff ℝ ∞ Φ) (i : ∀ y, Φ (fun a => min (y a) R) = Φ y) : SmoothAt H (fun x => Φ fun a => (min (t a x) R).toReal) x := by
  have (a : κ) : ∃ f, AffineAt H f x ∧ ∀ᶠ y in boxes H x, (min (t a y) R).toReal = min (f y) R := by
    have l := tendsto_coord (x := x) (m a) (k a)
    by_cases e : t a x = ⊤
    · exact ⟨fun _ => R, affineAt_const, (l.eventually_const_le (u := (R : ℝ≥0∞)) (by simp [e])).mono fun y b => by simp [b]⟩
    · exact ⟨_, affineAt_coord (m a) (k a) e, (l.eventually_ne e).mono fun y b => ENNReal.toReal_min b ENNReal.coe_ne_top⟩
  choose f a e using this
  exact smoothAt_expr d a ((eventually_all.2 e).mono fun y e => by simp only [e, i])

theorem smoothAt_pi [Fintype κ] {u : X → κ → F} : SmoothAt H u x ↔ ∀ a, SmoothAt H (u · a) x := by
  refine ⟨fun s a => s.comp (contDiff_apply ℝ F a), fun s => ?_⟩
  choose n h Φ d a e using s
  exact smoothAt_expr (t := fun i : Σ a, Fin (n a) => h i.1 i.2) (Φ := fun y a => Φ a fun i => y ⟨a, i⟩)
    (contDiff_pi.2 fun a => (d a).comp (by fun_prop)) (fun _ => a ..) ((eventually_all.2 e).mono fun _ => funext)

@[fun_prop, simp] theorem smoothAt_const {a : F} : SmoothAt H (fun _ => a) x :=
  (affineAt_const (r := 0)).smoothAt.comp (Φ := fun _ => a) contDiff_const

@[fun_prop] theorem SmoothAt.prodMk {w : X → G} (a : SmoothAt H u x) (b : SmoothAt H w x) : SmoothAt H (fun x => (u x, w x)) x := by
  obtain ⟨n, h, Φ, d, a, e⟩ := a
  obtain ⟨n', h', Φ', d', a', e'⟩ := b
  exact smoothAt_expr (t := Sum.elim h h') (Φ := fun y => (Φ fun i => y (.inl i), Φ' fun i => y (.inr i))) (by fun_prop) (Sum.rec a a') (e.prodMk e')

@[fun_prop] theorem SmoothAt.add (a : SmoothAt H u x) (b : SmoothAt H w x) : SmoothAt H (fun x => u x + w x) x :=
  (a.prodMk b).comp (contDiff_fst.add contDiff_snd)

@[fun_prop] theorem SmoothAt.sub (a : SmoothAt H u x) (b : SmoothAt H w x) : SmoothAt H (fun x => u x - w x) x :=
  (a.prodMk b).comp (contDiff_fst.sub contDiff_snd)

@[fun_prop] theorem SmoothAt.neg (a : SmoothAt H u x) : SmoothAt H (fun x => -u x) x := a.comp contDiff_neg

@[fun_prop] theorem SmoothAt.smul (a : SmoothAt H f x) (b : SmoothAt H u x) : SmoothAt H (fun x => f x • u x) x :=
  (a.prodMk b).comp contDiff_smul

@[fun_prop] theorem SmoothAt.mul (a : SmoothAt H f x) (b : SmoothAt H g x) : SmoothAt H (fun x => f x * g x) x := a.smul b
@[fun_prop] theorem SmoothAt.div_const (a : SmoothAt H f x) : SmoothAt H (fun x => f x / r) x := a.comp (contDiff_id.div_const r)
@[fun_prop] theorem SmoothAt.pow {n : ℕ} (a : SmoothAt H f x) : SmoothAt H (fun x => f x ^ n) x := a.comp (contDiff_id.pow n)
@[fun_prop] theorem SmoothAt.exp (a : SmoothAt H f x) : SmoothAt H (fun x => Real.exp (f x)) x := a.comp Real.contDiff_exp

@[fun_prop] theorem SmoothAt.sum {s : Finset κ} {t : κ → X → F} (a : ∀ i ∈ s, SmoothAt H (t i) x) : SmoothAt H (fun x => ∑ i ∈ s, t i x) x := by
  rw [← Finset.sum_fn]
  exact Finset.sum_induction t (SmoothAt H · x) (fun _ _ => .add) smoothAt_const a

@[fun_prop] theorem SmoothAt.prod {s : Finset κ} {t : κ → X → ℝ} (a : ∀ i ∈ s, SmoothAt H (t i) x) : SmoothAt H (fun x => ∏ i ∈ s, t i x) x := by
  rw [← Finset.prod_fn]
  exact Finset.prod_induction t (SmoothAt H · x) (fun _ _ => .mul) smoothAt_const a

theorem SmoothOn.smoothAt [T2Space X] (a : SmoothOn H u (tsupport u)) (k : HasCompactSupport u) (x) : SmoothAt H u x := by
  obtain m | ⟨y, m, e⟩ := boxes_dichotomy H k x
  · exact (smoothAt_const (a := 0)).congr (mem_of_superset m fun _ => image_eq_zero_of_notMem_tsupport)
  · simpa only [SmoothAt, AffineAt, e] using a y m

end QuaternionForms.Walls
