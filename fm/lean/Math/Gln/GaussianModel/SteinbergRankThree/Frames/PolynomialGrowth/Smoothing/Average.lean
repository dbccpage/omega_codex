import Gln.GaussianModel.SteinbergRankThree.Frames.PolynomialGrowth.Smoothing.MeanSubspace
import Gln.GaussianModel.SteinbergRankThree.Frames.PolynomialGrowth.DenseFunctions
import Gln.GaussianModel.SteinbergRankThree.Frames.JetShadows.Actions
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.Degree
import Gln.GaussianModel.SteinbergRankThree.Generation.Uniformity.BoundedFunctions

namespace SteinbergRankThree.Smooth.Averages
open Filter Topology GaussianFoundations GaussianFoundations.Galois Maass Set MeasureTheory Surface.Var

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var}
  {Φ : Type} [Group Φ] [TopologicalSpace Φ] (μ : Measure G) [IsProbabilityMeasure μ] {X : G → Ω.Sub Unit} {B : Ω.Sub Unit} {u : Label Ω ℝ}
  {Z : Set Site} {c w : ℝ} {α : Profile G}

theorem dist_act_sq_le (h : Averages u Z (v.act · B)) (k : u.In v.const.toClass) (b : v.field B) {g : G}
    (l : ∀ f : G → ℝ, Continuous f → (∀ x, f x ∈ Icc 0 1) → ∫ x, f (x * g) ∂μ ≤ ∫ x, f x ∂μ + c) :
    dist (v.act g (mean μ u (v.act · B))) (mean μ u (v.act · B)) ^ 2 ≤ 2 * c := by
  obtain ⟨a, e⟩ := h.map μ (v.act g).toPartialRankEmbedding v.field.closed (fun V => v.const_le (k V)) (fun x => v.act.mem x b) (fun V => v.act_const g (k V))
    h.label fun x => (v.act g).toPPoint.on (v.act.mem x b) (h.off x)
  rw [e, a.dist_eq μ h]
  refine dist_centre_sq_le μ a.measurable h.measurable fun f c m => ?_
  simpa only [v.act.mul_apply _ _ b] using l (fun x => f (v.act x B)) (c.comp (v.act.continuous b)) fun _ => m _

variable [IsRich Ω]

theorem degree_le (h : Averages u Z X) (z : Z.Countable) (k : u.In v.const.toClass) (x : ∀ g, v.field (X g))
    (d : ∀ᵐ g ∂μ, (v.degreeGauge w).IsBoundedOnFrames (X g) c) : (v.degreeGauge w).IsBoundedOnFrames (mean μ u X) c :=
  degreeGauge_of_near (h.mem μ v.field.closed (fun V => v.const_le (k V)) x) fun _ p =>
    let ⟨_, _, _, _, _, r, y, e⟩ := h.exists_sorted μ (p := ((v.degreeGauge w).IsBoundedOnFrames · c)) d p
    ⟨_, degreeGauge_mix k.partition z h.label.partition r (fun j => (y j).1) fun j => (y j).2, e⟩

theorem acts_le (h : Averages u Z X) (z : Z.Countable) (k : u.In v.const.toClass) (x : ∀ g, v.field (X g)) (e : S.IsCell α)
    (l : ∀ᵐ g ∂μ, v.acts α (X g) (X g) ≤ c) : v.acts α (mean μ u X) (mean μ u X) ≤ c := by
  obtain ⟨W, w, o⟩ := exists_on_of_stronglyMeasurable h.measurable
  obtain ⟨U, D, d⟩ := v.exists_jetEmb e (z.union w)
  rw [disjoint_union_right] at d
  let C : Class Ω := v.field.toClass ⊓ On Uᶜ
  have cl : C.Closed := fun ι _ => (v.field.closed ι).inter (On.closed _ ι)
  have y (g) : C (X g) := ⟨x g, On.mono (o g) d.2.subset_compl_left⟩
  have i : u.In C := fun V => ⟨v.const_le (k V), On.mono (h.label V) d.1.subset_compl_left⟩
  obtain ⟨a, m⟩ := h.map μ D.emb cl i y (fun V => D.const (k V) (i V).2) h.label fun g =>
    On.mono (D.on (x g) (y g).2 (h.off g)) (union_subset d.1.subset_compl_right le_rfl)
  have t {A : Ω.Sub Unit} (a : C A) : dist A (D.emb A) = 2 * v.acts α A A := by
    have := D.emb.rk_eq a
    rw [D.acts_eq a.1 a.2 a.2, dist_eq_excess_add_excess]; simp only [exc, sup_comm]; linarith
  have r := h.dist_le μ a (ε := 2 * c) (l.mono fun g l => by rw [t (y g)]; linarith)
  rw [← m, t (h.mem μ cl i y)] at r; linarith

theorem bounded {R : v.Symmetries Φ} (h : Averages u Z (v.act · B)) (z : Z.Countable) (k : u.In R.const.toClass) (b : R.Steady B) {𝒦 : Set G}
    (c : IsCompact 𝒦) (s : ∀ᵐ g ∂μ, g ∈ 𝒦) : R.Bounded (mean μ u (v.act · B)) := by
  have i : u.In R.field.toClass := fun V => R.le (k V)
  have x (g) : R.field (v.act g B) := let ⟨φ, _, e⟩ := R.translate g; e b.mem ▸ R.act.mem φ b.mem
  refine Symmetries.bounded_iff_gauge.2 ⟨h.mem μ R.field.closed i x, fun φ => (b.degree φ c).imp fun C d t => ?_⟩
  let σ := R.act (φ * R.Fr t)
  have j : σ.toPPoint.Extends σ := ⟨le_rfl, fun _ => rfl⟩
  obtain ⟨a, e⟩ := h.map μ (u' := u.value j.toFound i) σ.toPartialRankEmbedding R.field.closed i x (fun _ => rfl) (fun V => σ.toPPoint.on (i V) (h.label V))
    fun g => σ.toPPoint.on (x g) (h.off g)
  rw [e]
  exact a.degree_le μ z (fun V => R.const_le (R.act_const _ (k V))) (fun g => R.field_le (R.act.mem _ (x g))) (s.mono fun g m => d g m t)

end SteinbergRankThree.Smooth.Averages
