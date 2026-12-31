import Gln.GaussianModel.QuaternionForms.Tree.Overlap
import Gln.GaussianModel.QuaternionForms.Disc.Potential.Theorems

noncomputable section
namespace QuaternionForms.Ram
open Set Function MeasureTheory Topology Filter
open scoped ENNReal
set_option linter.unusedSectionVars false

variable {F D B B' R R' : Type} [VField F] [VComplete F] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [Scaled.Discrete D]
  [NRing B] [NRing B'] [NRing R] [NRing R'] [HasConst B] [HasConst B'] {c : Const F →ᵣ B} {c' : Const F →ᵣ B'} {d : Const F →ᵣ R} {d' : Const F →ᵣ R'}
  {S : Scaling F D} (Δ : Disc S) (V : Vars c d Unit) {y : Pt B} {p q : Pt R} {a b : Point c} {P : Profile D} {s k m n : ℝ} {σ τ : D}
  {u w w' : Pt R → ℝ≥0∞}

instance : BorelSpace (inertia D) := Subtype.borelSpace _
instance : SecondCountableTopology (inertia D) := TopologicalSpace.Subtype.secondCountableTopology _

theorem greenAt_comap {x z : Point d} {x' z' : Point d'} {φ : R →ᵣ R'} (p : Pt R') (h : ∀ a, φ (x a) = x' a := by simp)
    (k : ∀ a, φ (z a) = z' a := by simp) : Δ.greenAt x z (p.comap φ) = Δ.greenAt x' z' p := by
  obtain rfl : φ.comp d = d' := NHom.ext fun a => by simpa using h (𝒪.ofConst F a)
  rw [Δ.greenAt_comap]; congr <;> exact Point.ext ‹_›

theorem greenFunctionAt_comap_eq {x z : Point d} (x' z' : Point d') {φ : R →ᵣ R'} (p : Pt R') (h : ∀ a, φ (x a) = x' a := by simp)
    (k : ∀ a, φ (z a) = z' a := by simp) : Δ.GAt P x z (p.comap φ) = Δ.GAt P x' z' p := by rw [PreDisc.GAt, greenAt_comap Δ p h k]; rfl

theorem depthAt_comap {x : Point d} (x' : Point d') {φ : R →ᵣ R'} (p : Pt R') (h : ∀ a, φ (x a) = x' a := by simp) :
    x.depthAt (p.comap φ) = x'.depthAt p := by
  obtain rfl : φ.comp d = d' := NHom.ext fun a => by simpa using h (𝒪.ofConst F a)
  rw [Point.depthAt_comap]; congr; exact Point.ext h

variable (S) in
def mv (σ : D) (p : Pt R) : Pt R := p.comap (V.move S fun _ => σ)

abbrev pot (P : Profile D) (a : Point c) : Pt R → ℝ≥0∞ := Δ.GAt P (V.var ()) (V.old a)

def cap (P : Profile D) (a : Point c) (s : ℝ) (p : Pt R) : ℝ≥0∞ := min (pot Δ V P a p) (.ofReal s)

abbrev omega (y : Pt B) (a : Point c) (s : ℝ) : Measure (Pt R) := Δ.zeros V y (cap Δ V (unit D) a s)

variable (S) in
def orbit (p : Pt R) : Measure (Pt R) := (prob (inertia D)).map (mv S V · p)

structure Generic (y : Pt B) (a : Point c) (s : ℝ) (p : Pt R) : Prop where
  pos : 0 < s
  depth : a.depthAt y ≠ 0
  mem : p ∈ V.space y
  eq : orbit S V p = omega Δ V y a s

variable {V}

theorem point_eq : V.point y a = y.comap (V.lift (.id B) (fun _ => a) fun _ => NHom.id_apply) := rfl

theorem greenAt_extendedPoint (h : p ∈ V.space y) : Δ.greenAt (V.old a) (V.old b) p = Δ.greenAt a b y := by rw [← (V.mem_space.1 h).1]; exact (greenAt_comap Δ p).symm
theorem GAt_extendedPoint (h : p ∈ V.space y) : Δ.GAt P (V.old a) (V.old b) p = Δ.GAt P a b y := by simp only [PreDisc.GAt, greenAt_extendedPoint Δ h]
theorem depthAt_of_mem_space (h : p ∈ V.space y) : (V.old a).depthAt p = a.depthAt y := by rw [← (V.mem_space.1 h).1]; exact (depthAt_comap _ p).symm

@[simp] theorem mv_one : mv S V 1 p = p := by rw [mv, V.hom_ext (φ := V.move S _) (ψ := .id R) (by simp) (by simp), Pt.comap_id]
@[simp] theorem mv_mv : mv S V σ (mv S V τ p) = mv S V (σ * τ) p := by simp only [mv, Pt.comap_comap]; congr 1; apply V.hom_ext <;> simp [S.int_mul]
theorem mv_point : mv S V σ (V.point y a) = V.point y (S.move σ a) := by simp only [mv, point_eq, Pt.comap_comap]; congr 1; apply V.hom_ext <;> simp

theorem mv_mem (h : p ∈ V.space y) : mv S V σ p ∈ V.space y := by
  refine ⟨Eq.trans ?_ h.1, fun i => ?_⟩
  · rw [mv, Pt.comap_comap]; congr 1; ext; simp
  · rw [mv, depthAt_comap (S.move σ (V.var i)) p]; simpa using h.2 i

theorem point_mem (h : a.depthAt y ≠ 0) : V.point y a ∈ V.space y := by
  refine ⟨Eq.trans ?_ y.comap_id, fun i => ?_⟩
  · rw [point_eq, Pt.comap_comap]; congr 1; ext; simp
  · rwa [point_eq, depthAt_comap a y, pos_iff_ne_zero]

theorem continuous_mv (h : p ∈ V.space y) : Continuous (mv S V · p) :=
  (V.continuousOn_move S).comp_continuous (f := fun σ => (fun _ => σ, p)) (by fun_prop) fun _ => ⟨trivial, trivial, h.2⟩

theorem greenAt_mv : Δ.greenAt (V.var ()) (V.old a) (mv S V σ p) = Δ.greenAt (S.move σ (V.var ())) (V.old a) p := greenAt_comap Δ p

theorem pot_mv_eq_pot_sharp : pot Δ V P a (mv S V σ p) = pot Δ V (P.sharp σ) a p := by
  rw [pot, mv, greenFunctionAt_comap_eq Δ (S.move σ (V.var ())) (V.old a) p]; simp only [Δ.greenAt_eq_green_map, S.map_move, Δ.G_move_left]

theorem pot_unit_mv_of_pos_eq_zero (m : pos σ = 0) : pot Δ V (unit D) a (mv S V σ p) = pot Δ V (unit D) a p := by rw [pot_mv_eq_pot_sharp]; congr; ext; simp [unit_apply, m, expo]
theorem pot_point_eq_GAt : pot Δ V P a (V.point y b) = Δ.GAt P b a y := by rw [point_eq]; exact greenFunctionAt_comap_eq Δ b a y

instance : IsProbabilityMeasure (orbit S V p) := by unfold orbit; infer_instance

theorem lintegral_orbit (h : p ∈ V.space y) (k : IsPot (V.space y) u) : ∫⁻ q, u q ∂orbit S V p = ∫⁻ σ, u (mv S V σ p) ∂prob (inertia D) := by
  have c := continuous_mv (S := S) h
  exact lintegral_map' (k.aemeasurable (((ae_map_iff c.aemeasurable (isCompact_inertia.image c).measurableSet).2
    ((ae_prob isCompact_inertia).mono fun σ m => ⟨σ, m, rfl⟩)).mono fun _ ⟨_, _, e⟩ => e ▸ mv_mem h)) c.aemeasurable

theorem continuousAt_potential_unit (h : p ∈ V.space y) (t : a.depthAt y ≠ 0) : ContinuousAt (pot Δ V (unit D) a) p := by
  refine Δ.continuousAt_greenAt _ _ (h.2 ()).ne' (by rwa [depthAt_of_mem_space h]) ?_
  rw [show {σ | 0 < unit D σ} = inertia D by ext; simp [unit_apply, apply_ite], IsClopen.frontier_eq ⟨isCompact_inertia.isClosed, Scaled.Discrete.isOpen⟩]
  simp

theorem hasMass_pot_of_depthAt_ne_zero (t : a.depthAt y ≠ 0) : V.HasMass {y} (pot Δ V P a) P.mass :=
  let ⟨_, _, p, l⟩ := ENNReal.lt_iff_exists_real_btwn.1 (pos_iff_ne_zero.2 t); Δ.hasMass_greenFunctionAt V (ENNReal.ofReal_pos.1 p) (by simpa using l.le)

theorem hasMass_cap (t : a.depthAt y ≠ 0) (p : 0 < s) : V.HasMass {y} (cap Δ V P a s) P.mass := (hasMass_pot_of_depthAt_ne_zero Δ t).min_const p

variable [y.IsAnchored]

theorem zeros_add (h : V.HasMass {y} w m) (k : V.HasMass {y} w' n) : Δ.zeros V y (fun p => w p + w' p) = Δ.zeros V y w + Δ.zeros V y w' :=
  (Δ.riesz_add (Δ.integrable_of_hasMass h) (Δ.integrable_of_hasMass k)).2

theorem zeros_mul (h : V.HasMass {y} w m) : Δ.zeros V y (fun p => .ofReal k * w p) = ENNReal.ofReal k • Δ.zeros V y w :=
  (Δ.riesz_const_mul (Δ.integrable_of_hasMass h) _).2

theorem zeros_pot_unit_eq_orbit (t : a.depthAt y ≠ 0) : Δ.zeros V y (pot Δ V (unit D) a) = orbit S V (V.point y a) := by
  simp only [Δ.zeros_greenFunctionAt V t, measure_unit, orbit, mv_point]

theorem isProbabilityMeasure_omega (t : a.depthAt y ≠ 0) (p : 0 < s) : IsProbabilityMeasure (omega Δ V y a s) :=
  ⟨by simpa using Δ.zeros_univ (hasMass_cap Δ (V := V) (P := unit D) t p)⟩

theorem ae_cap (p : 0 < s) : ∀ᵐ q ∂Δ.zeros V y (cap Δ V P a s), q ∈ V.space y ∧ pot Δ V P a q = .ofReal s :=
  Δ.ae_zeros.and (by simpa only [Fintype.sum_unique] using! Δ.ae_eq_of_min V (y := y) (fun _ : Unit => P) (fun _ => a) p)

theorem lintegral_omega (t : a.depthAt y ≠ 0) (p : 0 < s) (i : Δ.Integrable V y u) :
    ∫⁻ p, u p ∂omega Δ V y a s = Δ.boundary V y u + ∫⁻ p, cap Δ V (unit D) a s p ∂Δ.zeros V y u := by
  simpa using Δ.reciprocity i (hasMass_cap Δ (P := unit D) t p)

theorem map_cap (V' : Vars c' d' Unit) {β : B →ᵣ B'} {φ : R →ᵣ R'} {a' : Point c'} {y' : Pt B'} (e : y'.comap β = y) (t : a.depthAt y ≠ 0) (p : 0 < s)
    (h : ∀ b, φ (V.alg b) = V'.alg (β b) := by simp) (k : ∀ b, φ (V.var () b) = V'.var () b := by simp) (l : ∀ b, β (a b) = a' b := by simp) :
    (Δ.zeros V' y' (cap Δ V' P a' s)).map (Pt.comap φ) = Δ.zeros V y (cap Δ V P a s) := by
  rw [← (Δ.map_zeros V' β φ h k e (Δ.integrable_of_hasMass (hasMass_cap Δ t p))).2.2]
  refine congrArg (fun u => (Δ.zeros V' y' u).map _) (funext fun q => ?_)
  rw [cap, cap, pot, pot, greenFunctionAt_comap_eq Δ (V'.var ()) (V'.old a') q k (by simp [h, l])]

theorem lintegral_omega_le (t : a.depthAt y ≠ 0) (ps : 0 < s) (pk : 0 ≤ k) (m : p ∈ V.space y) (i : IsPot (V.space y) u)
    (h : ∀ ⦃E : Type⦄ [VField E] ⦃e : Const F →ᵣ 𝒪 E⦄ (z x b : Point e), Δ.overlap x b = pot Δ V (unit D) a p → b.depth = a.depthAt y →
      .ofReal k * min (Δ.overlap z b) (.ofReal s) ≤ Δ.G P z x) :
    .ofReal k * ∫⁻ q, u q ∂omega Δ V y a s ≤ ∫⁻ σ, u (mv S V σ p) ∂P.measure := by
  have := V.hasConst; have := V.isAnchored m
  let W := Vars.tensor d
  have t' : (V.old a).depthAt p ≠ 0 := by rwa [depthAt_of_mem_space m]
  have j := i.comap (V.second W) (K' := W.space p) fun q n => ⟨by rw [← (V.mem_space.1 m).1, ← (W.mem_space.1 n).1]; simp; congr 1; ext; simp,
    fun i => by rw [depthAt_comap (W.var i) q]; exact n.2 i⟩
  have e := map_cap Δ (V := V) (P := unit D) (φ := V.second W) (a' := V.old a) W (V.mem_space.1 m).1 t ps
  have := Δ.lintegral_zeros_mono ((hasMass_cap Δ (P := unit D) t' ps).const_mul pk) (hasMass_pot_of_depthAt_ne_zero Δ (P := P) (m.2 ()).ne') (fun q n => by
    simpa only [cap, Δ.greenAt_eq_green_map, G_unit] using h _ _ _ (by rw [pot, ← GAt_extendedPoint Δ n, Δ.greenAt_eq_green_map, G_unit]) ((depthAt_of_mem_space n).trans (depthAt_of_mem_space m))) j
  rw [zeros_mul Δ (hasMass_cap Δ t' ps), lintegral_smul_measure, Δ.zeros_greenFunctionAt W (m.2 ()).ne'] at this
  rw [omega, ← e]
  refine le_trans (by rw [smul_eq_mul]; gcongr; exact lintegral_map_le _ (by fun_prop))
    (this.trans ((lintegral_map_le _ (by simpa only [mv_point] using (continuous_mv (S := S) (point_mem (V := W) (m.2 ()).ne')).aemeasurable)).trans (lintegral_mono fun σ => le_of_eq ?_)))
  simp only [point_eq, mv, Pt.comap_comap]; congr 2; apply V.hom_ext <;> simp

theorem map_omega (t : a.depthAt y ≠ 0) (p : 0 < s) (m : pos σ = 0) : (omega Δ V y a s).map (mv S V σ) = omega Δ V y a s := by
  have e (q) : cap Δ V (unit D) a s (Pt.comap (V.move S fun _ => σ⁻¹) q) = cap Δ V (unit D) a s q := congrArg (min · _) (pot_unit_mv_of_pos_eq_zero Δ (by simpa))
  have := (Δ.zeros_move V (σ := σ⁻¹) (Δ.integrable_of_hasMass (hasMass_cap Δ (P := unit D) t p))).2.2
  simpa [e, expo, m] using! this.symm

variable (V) in
theorem exists_generic (t : a.depthAt y ≠ 0) (ps : 0 < s) : ∃ p, Generic Δ V y a s p := by
  have := isProbabilityMeasure_omega Δ (V := V) t ps
  obtain ⟨r, -, pr, l⟩ := ENNReal.lt_iff_exists_real_btwn.1 (lt_min (ENNReal.ofReal_pos.2 ps) (pos_iff_ne_zero.2 t))
  let K := {p ∈ V.space y | ∀ i, .ofReal r ≤ (V.var i).depthAt p} ∩ pot Δ V (unit D) a ⁻¹' Ici (.ofReal s)
  have k : IsClosed K := ContinuousOn.preimage_isClosed_of_isClosed (fun p m => (continuousAt_potential_unit Δ m.1 t).continuousWithinAt)
    (V.isCompact_space (ENNReal.ofReal_pos.1 pr)).isClosed isClosed_Ici
  have o : ∀ᵐ p ∂omega Δ V y a s, p ∈ K := by
    filter_upwards [ae_cap Δ ps] with p ⟨m, e⟩
    refine ⟨⟨m, fun _ => l.le.trans ?_⟩, e.ge⟩
    simpa [← e, ← depthAt_of_mem_space m, Δ.greenAt_eq_green_map, overlap_origin] using! Δ.min_le_overlap ((V.var ()).map p.hom) ((V.old a).map p.hom) (Δ.residue.origin _)
  obtain ⟨p, m⟩ : ∃ p, p ∈ (omega Δ V y a s).support := not_forall_not.1 fun n => by
    simpa using isCompact_univ.measure_zero_of_nhdsWithin (μ := omega Δ V y a s) fun p _ => by simpa using Measure.notMem_support_iff_exists.1 (n p)
  have h {C} (c : IsClosed C) (a : ∀ᵐ p ∂omega Δ V y a s, p ∈ C) : p ∈ C := Measure.support_subset_of_isClosed c a m
  have m := (h k o).1.1
  have : (orbit S V p).InnerRegular := .map_of_continuous (continuous_mv m)
  refine ⟨p, ps, t, m, Pt.measure_ext fun u b => ?_⟩
  have c : ContinuousOn (fun q : Pt R × D => u (mv S V q.2 q.1)) (K ×ˢ univ) := b.continuous.comp_continuousOn
    ((V.continuousOn_move S).comp (f := fun q : Pt R × D => (fun _ => q.2, q.1)) (by fun_prop) fun _ h => ⟨trivial, trivial, h.1.1.1.2⟩)
  have i : Integrable (fun q : Pt R × D => u (mv S V q.2 q.1)) ((omega Δ V y a s).prod (prob (inertia D))) := by
    rw [← restrict_prob_self isCompact_inertia subset_rfl, ← Measure.restrict_eq_self_of_ae_mem o, Measure.prod_restrict]
    exact (c.mono (prod_mono_right (subset_univ _))).integrableOn_compact (k.isCompact.prod isCompact_inertia)
  have e := (integral_eq_iff_of_ae_le (integrable_const (∫ q, u q ∂omega Δ V y a s)) i.integral_prod_left (o.mono fun q n => ?_)).1 ?_
  · rw [orbit, integral_map (continuous_mv m).aemeasurable b.continuous.aestronglyMeasurable]
    refine (h (ContinuousOn.preimage_isClosed_of_isClosed ?_ k isClosed_singleton) (o.and e.symm)).2
    rw [continuousOn_iff_continuous_domRestrict, ← map_prob_subgroupOf isCompact_inertia.isClosed isCompact_inertia le_rfl]
    simp only [domRestrict_def, (MeasurableEmbedding.subtype_coe measurableSet_inertia).integral_map]
    simpa [comp_def, fn_apply] using (fn (prob (⊤ : Subgroup (inertia D)))).continuous.comp (ContinuousMap.curry
      ⟨_, c.comp_continuous (f := fun q : K × inertia D => (q.1.1, q.2.1)) (by fun_prop) (by simp)⟩).continuous
  · have := lintegral_omega_le Δ (P := unit D) t ps zero_le_one n.1.1 b.isContinuousPotential₂.isPot fun E _ _ z x b e _ => by
      simp [← min_overlap Δ (e ▸ n.2 : .ofReal s ≤ Δ.overlap x b)]
    rwa [ENNReal.ofReal_one, one_mul, measure_unit, ← ofReal_integral_eq_lintegral_ofReal (integrable_cont b.continuous) (ae_of_all _ b.nonneg),
      ← ofReal_integral_eq_lintegral_ofReal (integrable_prob isCompact_inertia (b.continuous.comp' (continuous_mv n.1.1))) (ae_of_all _ fun _ => b.nonneg _),
      ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ => b.nonneg _)] at this
  · rw [integral_integral_swap (f := fun q σ => u (mv S V σ q)) i, integral_congr_ae (g := fun _ => ∫ q, u q ∂omega Δ V y a s) ((ae_prob isCompact_inertia).mono fun σ m => ?_)]
    · simp
    conv_rhs => rw [← map_omega Δ t ps m]
    exact (integral_map (Pt.continuous_comap _).aemeasurable b.continuous.aestronglyMeasurable).symm

namespace Generic
variable {Δ} (h : Generic Δ V y a s p)
include h

theorem move (σ : inertia D) : Generic Δ V y a s (mv S V σ p) := by
  refine ⟨h.pos, h.depth, mv_mem h.mem, ?_⟩
  conv_rhs => rw [← h.eq, orbit, ← map_mul_right_prob isCompact_inertia σ.2, Measure.map_map (continuous_mv h.mem).measurable (by fun_prop)]
  simp [orbit, comp_def]

theorem unique (k : Generic Δ V y a s q) : ∃ σ : inertia D, mv S V σ p = q := by
  have c := (isCompact_inertia.image (continuous_mv (S := S) h.mem)).measurableSet
  have : ∀ᵐ x ∂orbit S V p, x ∈ (mv S V · p) '' inertia D :=
    (ae_map_iff (continuous_mv h.mem).aemeasurable c).2 ((ae_prob isCompact_inertia).mono fun σ m => ⟨σ, m, rfl⟩)
  rw [h.eq, ← k.eq] at this
  obtain ⟨τ, n, σ, m, e⟩ := ((ae_prob isCompact_inertia).and (ae_of_ae_map (continuous_mv k.mem).aemeasurable this)).exists
  exact ⟨⟨τ, n⟩⁻¹ * ⟨σ, m⟩, by simpa using congrArg (mv S V τ⁻¹) e⟩

theorem centre (l : .ofReal s ≤ Δ.GAt (unit D) a b y) : Generic Δ V y b s p := by
  refine ⟨h.pos, fun z => ?_, h.mem, h.eq.trans (Δ.riesz_congr fun q m => ?_).2⟩
  · simp [Δ.greenAt_eq_green_map, overlap_of_depth Δ (.inr z), h.pos.not_ge] at l
  · rw [← GAt_extendedPoint Δ m] at l
    simp only [cap, Δ.greenAt_eq_green_map, G_unit] at l ⊢; exact min_overlap Δ l _

theorem overlap (t : b.depthAt y ≠ 0) : pot Δ V (unit D) b p = min (Δ.GAt (unit D) b a y) (.ofReal s) := by
  have m := hasMass_pot_of_depthAt_ne_zero Δ (V := V) (P := unit D) t
  have e (b p) : ∀ᵐ σ ∂prob (inertia D), pot Δ V (unit D) b (mv S V σ p) = pot Δ V (unit D) b p := (ae_prob isCompact_inertia).mono fun _ => pot_unit_mv_of_pos_eq_zero Δ
  have := lintegral_omega Δ h.depth h.pos (Δ.integrable_of_hasMass m)
  rw [← h.eq, Δ.boundary_of_hasMass m, zeros_pot_unit_eq_orbit Δ t, lintegral_orbit h.mem m.isPot, lintegral_orbit (point_mem t) (hasMass_cap Δ h.depth h.pos).isPot,
    lintegral_congr_ae (e b p)] at this
  unfold cap at this
  rw [lintegral_congr_ae ((e a (V.point y b)).mono fun _ e => congrArg (min · (ENNReal.ofReal s)) e)] at this
  simpa [pot_point_eq_GAt] using this

theorem comap {V' : Vars c' d' Unit} {β : B' →ᵣ B} {φ : R' →ᵣ R} {a' : Point c'} {y' : Pt B'} [y'.IsAnchored] (e : y.comap β = y')
    (f : ∀ b, φ (V'.alg b) = V.alg (β b)) (k : ∀ b, φ (V'.var () b) = V.var () b) (l : ∀ b, β (a' b) = a b) : Generic Δ V' y' a' s (p.comap φ) := by
  have t : a'.depthAt y' ≠ 0 := by rw [← e, depthAt_comap a y l]; exact h.depth
  refine ⟨h.pos, t, ⟨?_, fun i => by rw [depthAt_comap (V.var i) p k]; exact h.mem.2 i⟩, ?_⟩
  · rw [← e, ← (V.mem_space.1 h.mem).1]; simp; congr 1; exact NHom.ext f
  rw [omega, ← map_cap Δ V e t h.pos f k l, ← omega, ← h.eq, orbit, orbit, Measure.map_map (by fun_prop) (continuous_mv h.mem).measurable]
  congr 1; ext1 σ; simp only [comp_apply, mv, Pt.comap_comap]; congr 1; apply V'.hom_ext <;> simp [f, k]

end Generic
end QuaternionForms.Ram
