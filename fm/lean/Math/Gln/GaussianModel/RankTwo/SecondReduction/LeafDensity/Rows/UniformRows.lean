import Gln.GaussianModel.RankTwo.Congruence.Rows.MarkedPoints.LatticeLaws
import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.SmallErrors
import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.SlopesAndCrossings
import Gln.GaussianModel.RankTwo.Points.Rows.Bezout
import Gln.GaussianModel.RankTwo.Points.Rows.RandomRowLaw
import Gln.GaussianModel.RankTwo.SecondReduction.Tiles

noncomputable section
namespace RankTwoForms.Integers.Dense.Rows
open GaussianFoundations Maass Lattices Planes Points Filter Topology MeasureTheory Finset

theorem tendsto_riemann {Φ : Angle → ℝ} (m : Measurable Φ) (b : Bdd Φ) (c : ∀ᵐ z, ContinuousAt Φ z) :
    Tendsto (fun p : RayPrime => (∑ j, Φ (p.angle j)) / p.1) cofinite (𝓝 (∫ z, Φ z)) := by
  have e : (cofinite : Filter RayPrime) = comap RayPrime.val atTop := Filter.ext fun _ => RayPrime.eventually_iff.trans (by simp [(atTop_basis.comap _).mem_iff, Set.subset_def]; rfl)
  have : (cofinite : Filter RayPrime).IsCountablyGenerated := e ▸ inferInstance
  obtain ⟨δ, t, dense⟩ : ∃ δ : RayPrime → ℝ, Tendsto δ cofinite (𝓝 0) ∧ ∀ (p : RayPrime) z, ∃ j, ‖z - p.angle j‖ ≤ δ p := let ⟨C, _, h⟩ := RayPrime.angle_spaced
    ⟨_, ((tendsto_pow_atTop two_ne_zero).comp (tendsto_fldRoot.comp (tendsto_natCast_atTop_atTop.comp RayPrime.tendsto_val))).const_div_atTop C, (h · |>.2)⟩
  let U (p : RayPrime) (z) := ⨆ j, if ‖z - p.angle j‖ ≤ δ p then |Φ z - Φ (p.angle j)| else 0
  have pos (p z) : 0 ≤ U p z := Real.iSup_nonneg fun _ => by positivity
  have mU (p) : Measurable (U p) := .iSup fun _ => .ite (measurableSet_le (by fun_prop) measurable_const) (by fun_prop) measurable_const
  obtain ⟨C, o, h⟩ := b.exists_pos
  have bU (p z) : |U p z| ≤ C + C := (abs_of_nonneg (pos p z)).trans_le (ciSup_le fun j => by split; exacts [by grw [abs_sub, h, h], by positivity])
  have lim := tendsto_integral_filter_of_dominated_convergence (μ := volume) (l := cofinite) (f := fun _ => (0 : ℝ)) _ (.of_forall fun p => (mU p).aestronglyMeasurable)
    (.of_forall fun p => .of_forall (bU p)) (integrable_const _) <| c.mono fun z c => Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun η e => by
      obtain ⟨r, o, k⟩ := Metric.continuousAt_iff.1 c η e
      refine (t.eventually_lt_const o).mono fun p l => mem_closedBall_zero_iff.2 ((abs_of_nonneg (pos p z)).trans_le (ciSup_le fun j => ?_))
      split_ifs with n
      exacts [(abs_sub_comm ..).trans_le (k (by rw [dist_eq_norm']; exact n.trans_lt l)).le, e.le]
  rw [integral_zero] at lim
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (by simp) (fun p => ?_) lim)
  have i (j) := ((b.integrable (μ := volume) m.aestronglyMeasurable)).comp_add_right (p.angle j)
  have i' (j) := (Bdd.integrable (μ := volume) ⟨_, bU p⟩ (mU p).aestronglyMeasurable).comp_add_right (p.angle j)
  have := norm_integral_le_of_norm_le (f := fun z => ∑ j, Φ (z + p.angle j) - ∑ j, Φ (p.angle j)) (integrable_finsetSum univ fun j _ => i' j) <| .of_forall fun z => by
    obtain ⟨k, l⟩ := dense p z
    rw [← Equiv.sum_comp (.addLeft k) fun j => Φ (p.angle j), ← sum_sub_distrib]
    exact norm_sum_le_of_le _ fun j _ => le_ciSup_of_le (Set.finite_range _).bddAbove (k + j) (by simp [l])
  have q : (0 : ℝ) < p.1 := mod_cast p.2.pos
  rw [integral_sub (integrable_finsetSum _ fun j _ => i j) (integrable_const _), integral_finsetSum _ fun j _ => i j, integral_finsetSum _ fun j _ => i' j] at this
  rw [norm_sub_rev, sub_div' q.ne', norm_div, Real.norm_of_nonneg q.le, div_le_iff₀' q, mul_comm]
  simpa [integral_add_right_eq_self] using this

theorem integral_le_of_leaves {f : G → ℝ} {c} (R) (m : Measurable f) (b : Bdd f) (p : 0 ≤ c) (h : ∀ g, ∫ θ in Adele.cell 1, f (g * slide θ) ≤ c) : ∫ g, f g ∂boxLaw 0 R 1 ≤ c := by
  rw [Congruence.Rows.integral_horo R f]
  refine le_of_not_gt fun l => l.not_ge ((integral_mono (.of_integral_ne_zero (p.trans_lt l).ne') (integrable_const c) fun y => ?_).trans ?_)
  · simpa [← horo_add] using h (horo y 0)
  · rw [integral_const]; exact mul_le_of_le_one_left p measureReal_le_one

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {F : Far W} [F.Principal] {Ω : Type} {E : (F.I → G) → ℝ} {c c' : ℝ}

structure IsLaw (w : Weight (F.I → G)) : Prop extends w.IsMean where
  le {E : (F.I → G) → ℝ} {f : F.I → Lattices.Lat × Lattices.Lat → ℝ} {C c : ℝ} : 0 ≤ c →
    (∀ᶠ i in F.𝒰, Measurable (f i) ∧ (∀ x, f i x ∈ Set.Icc 0 C) ∧ ∀ l, ∑ j, f i (l, neighbourLattice₂ (F.p i) l j) ≤ c * (F.p i : ℕ)) →
    (∀ b, ∀ᶠ i in F.𝒰, E b ≤ f i (farLine (F.p i) (b i), b i)) → Bdd E → w E ≤ c

variable (F) in
def randomLaw : Weight (F.I → G) := F.w.map fun z i => (z i).1

variable (F) in
def leafLaw (g : G) : Weight (F.I → G) := F.slope.map fun j i => g * slide ((F.p i).angle (j i)).lift * fricke

instance : (randomLaw F).IsMean := inferInstanceAs (Weight.map _ _).IsMean
instance (g) : (leafLaw F g).IsMean := inferInstanceAs (Weight.map _ _).IsMean

theorem isLaw_random : IsLaw (randomLaw F) where
  le {E f C c} p h l b := by
    simpa [randomLaw] using F.isRandomRow.mean_le (u := fun x => E fun i => (x.1 i).1) (ψ := fun i x _ => f i x) (C := C) (c := c)
      (h.mono fun i h => ⟨fun _ => h.1, fun x _ => (abs_of_nonneg (h.2.1 x).1).trans_le (h.2.1 x).2, (div_le_iff₀ (by positivity)).2 <| by
        simpa using (integral_mono_of_nonneg (μ := volume) (.of_forall fun _ => sum_nonneg fun _ _ => (h.2.1 _).1) (integrable_const _)
          (.of_forall h.2.2)).trans (show _ ≤ c * ((F.p i : ℕ) + 1) by simpa [mul_add])⟩) (.of_forall fun _ => l _) (b.comp _)

theorem exists_lift_angle (p : RayPrime) (j : ℕ) : ∃ a : FldInt, (p.angle j).lift = j * p.inv + a :=
  ⟨_, by rw [p.angle_natCast, Angle.lift_coe, sub_eq_add_neg, ← map_neg]⟩

theorem farLine_quarter (p : RayPrime) [p.Principal] (g : G) : farLine p (g * fricke) = (g * dil p.leg : G) := by
  rw [farLine_eq, mul_assoc, dil_inv, ← dil_mul_fricke, ← mul_assoc, mk_mul_fricke]

theorem farLine_leaf (p : RayPrime) [p.Principal] (g : G) (j : ℕ) : farLine p (g * slide (p.angle j).lift * fricke) = (g * dil p.leg : G) := by
  obtain ⟨a, e⟩ := exists_lift_angle p j
  rw [farLine_quarter, mul_assoc, slide_mul_dil, ← mul_assoc, e, p.val_leg, mul_add, mul_left_comm, p.gen_mul_inv, mul_one]
  simpa only [map_add, map_mul, map_natCast] using mk_mul_slide (g * dil p.leg) (j + p.gen * a)

theorem mk_leaf (p : RayPrime) (g : G) (j : ℕ) : ((g * slide (p.angle j).lift : G) : Lattices.Lat) = (g * slide (j * p.inv) : G) := by
  obtain ⟨a, e⟩ := exists_lift_angle p j
  rw [e, slide_add, ← mul_assoc, mk_mul_slide]

theorem slopes_mod (p : RayPrime) (f : ℕ → ℝ) : (slopes p fun j => f (j % p)) = (∑ j ∈ range p, f j) / (p : ℕ) := by
  rw [sum_range]; exact Points.Rows.slopes_mod p (f ·)

theorem slopes_cast (p : RayPrime) (f : ZMod p → ℝ) : (slopes p fun j => f j) = (∑ j, f j) / (p : ℕ) := by
  rw [← sum_nbij' (s := range p) (f := fun j => f j) Nat.cast ZMod.val (by simp) (by simp [ZMod.val_lt]) (by simp +contextual [Nat.mod_eq_of_lt]) (by simp) (by simp)]
  simpa using slopes_mod p (f ·)

theorem isLaw_leaf (g) : IsLaw (leafLaw F g) where
  le {E f C c} _ h l b := by
    let u (i) (j : ℕ) := f i ((g * dil (F.p i).leg : G), (g * slide ((F.p i).angle j).lift : G))
    have k : ∀ᶠ i in F.𝒰, ∀ j, |u i j| ≤ C := h.mono fun i h _ => (abs_of_nonneg (h.2.1 _).1).trans_le (h.2.1 _).2
    have t (j : F.I → ℕ) := tendsto_ultrafilterLimitMean_of_le (k.mono fun i k => k (j i % F.p i))
    have b' : Bdd _ := ⟨C, fun j => le_of_tendsto (t j).abs (k.mono fun _ k => k _)⟩
    refine (F.slope.mono (fun j => ge_of_tendsto (t j) ((l _).mono fun i l => l.trans_eq (by simp [u, farLine_leaf]))) (b.comp _) b').trans
      (le_of_tendsto (Weight.tendsto_ultralimit₃ (fun i => slopes (F.p i)) (f := fun i j => u i (j % F.p i)) t b') (h.mono fun i h => ?_))
    rw [slopes_mod, div_le_iff₀ (mod_cast (F.p i).2.pos)]
    simp only [u, mk_leaf, ← hop_eq_dilation_of_class_eq_zero (F.p i).cls_eq_zero]
    exact (le_add_of_nonneg_left (h.2.1 _).1).trans ((hecke_lower (F.p i) (fun l => f i (_, l)) g).ge.trans (h.2.2 _))

structure Steady (E : (F.I → G) → ℝ) : Prop where
  bdd : Bdd E
  le : ∀ η > 0, ∃ δ > 0, ∀ v b : F.I → G, (∀ᶠ i in F.𝒰, move (v i) ≤ δ) → E (v * b) ≤ E b + η

namespace Steady
variable (h : Steady E)
include h

theorem exists_nhds (g : G) {η} (e : 0 < η) : ∃ U ∈ 𝓝 g, ∀ B : F.I → G, (∀ᶠ i in F.𝒰, B i ∈ U) → ∀ b : F.I → G,
    |(E fun i => B i * b i) - E fun i => g * b i| ≤ η := by
  obtain ⟨δ, d, h⟩ := h.le η e
  refine ⟨{B | move (B * g⁻¹) ≤ δ}, Tendsto.eventually_le_const (by simpa) (show ContinuousAt (fun B => move (B * g⁻¹)) g by fun_prop), fun B m b => ?_⟩
  simp only [abs_sub_le_iff, sub_le_iff_le_add']
  exact ⟨by simpa [Pi.mul_def, mul_assoc] using h _ (g * b ·) m,
    by simpa [Pi.mul_def, mul_assoc] using h _ (B * b) (m.mono fun _ => (move_inv _).trans_le)⟩

theorem eq_of_tendsto {B : F.I → G} {g} (t : Tendsto B F.𝒰 (𝓝 g)) (b : F.I → G) : (E fun i => B i * b i) = E fun i => g * b i :=
  eq_of_forall_dist_le fun _ e => let ⟨_, u, k⟩ := h.exists_nhds g e; k B (t u) b

theorem abs_sub (c : ℝ) : Steady fun b => |E b - c| := ⟨(h.bdd.sub (.const c)).abs, fun _ e => by
  obtain ⟨U, u, k⟩ := h.exists_nhds 1 e
  obtain ⟨δ, d, u⟩ := nhds_one_basis.mem_iff.1 u
  exact ⟨δ, d, fun v b m => (abs_sub_le _ (E b) _).trans (by rw [add_comm]; simpa [Pi.mul_def] using k v (m.mono fun _ m => u m) b)⟩⟩

theorem continuous_mean (w : Weight Ω) [w.IsMean] (b : Ω → F.I → G) : Continuous fun g : G => w fun ω => E fun i => g * b ω i :=
  continuous_iff_continuousAt.2 fun g => Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun _ e =>
    let ⟨_, u, k⟩ := h.exists_nhds g e; mem_of_superset u fun B m => w.abs_sub_le_const fun _ => k (fun _ => B) (.of_forall fun _ => m) _

theorem continuous : Continuous fun g : G => E fun _ => g * fricke := h.continuous_mean (.dirac ()) fun _ _ => fricke

theorem continuous_leaf (g : G) : Continuous fun θ : Adele => E fun _ => g * slide θ * fricke := h.continuous.comp (by fun_prop)

theorem leaf (g) : leafLaw F g E = ∫ θ in Adele.cell 1, E fun _ => g * slide θ * fricke := by
  have c := h.continuous_leaf g
  rw [← Angle.preserving_lift.map_eq, integral_map (by fun_prop) c.aestronglyMeasurable]
  refine tendsto_nhds_unique (l := (F.𝒰 : Filter F.I)) ?_ ((tendsto_riemann (c.measurable.comp Angle.measurable_lift) (h.bdd.comp _)
    (Angle.ae_continuousAt_lift.mono fun _ => c.continuousAt.comp)).comp (f := F.p) fun _ m => (RayPrime.eventually_iff.1 m).elim fun P k => (F.tendsto.eventually_ge_atTop P).mono fun _ => k _)
  refine (Weight.tendsto_ultralimit₃ (fun i => slopes (F.p i)) (fun j => ?_) (h.bdd.comp _)).congr fun i => slopes_cast (F.p i) _
  obtain ⟨θ, -, t⟩ := (isCompact_closedBall 0 Adele.cellSize).ultrafilter_le_nhds (F.𝒰.map fun i => ((F.p i).angle (j i)).lift)
    (le_principal_iff.2 (univ_mem' (f := (F.𝒰 : Filter F.I)) (by simp [Angle.norm_lift_le])))
  replace t : Tendsto (fun i => ((F.p i).angle (j i)).lift) F.𝒰 (𝓝 θ) := t
  exact ((c.tendsto _).comp t).trans_eq
    (congrArg _ (h.eq_of_tendsto (((show Continuous fun θ : Adele => g * slide θ by fun_prop).tendsto _).comp t) fun _ => fricke).symm)

theorem measurable_line : Measurable fun l => F.slope fun y => E fun i => rowBasis l (y i) := (h.continuous_mean F.slope _).measurable.comp measurable_basis

theorem bdd_line : Bdd fun l => F.slope fun y => E fun i => rowBasis l (y i) := F.slope.bdd_apply (h.bdd.comp _)

theorem random : randomLaw F E = ∫ l, F.slope fun y => E fun i => rowBasis l (y i) := by
  have k (γ : ℕ → G) := lattice_eq_integral (Φ := fun l => F.slope fun y => E fun i => basis (l i) * γ (y i))
    (h.continuous_mean F.slope fun y i => γ (y i)) (F.slope.bdd_apply (h.bdd.comp _)) (F.slope.bdd_apply (h.bdd.comp _))
    fun _ _ t => F.slope.congr fun _ => h.eq_of_tendsto t _
  simpa [randomLaw, F.w_apply, crossing, rowBasis] using k fun y => ofInt (.upper y * .fricke)

variable (p : ∀ b, 0 ≤ E b) (l : ∀ w, IsLaw w → w E ≤ c)
include p l

theorem small_leaf (R) : Congruence.Rows.Small R c fun g => E fun _ => g * fricke := ⟨h.continuous.measurable, h.bdd.comp _, fun _ => p _,
  integral_le_of_leaves R h.continuous.measurable (h.bdd.comp _) ((Weight.nonneg _ p h.bdd).trans (l _ isLaw_random)) fun g => h.leaf g ▸ l _ (isLaw_leaf g)⟩

end Steady

variable (F) in
theorem eventually_small_line {C} (o : 0 < C) (lt : c < c') : ∀ᶠ R in atTop, ∀ E, Steady E → (∀ b, E b ∈ Set.Icc 0 C) → randomLaw F E ≤ c →
    Congruence.Rows.Small R c' fun g => F.slope fun y => E fun i => rowBasis g (y i) :=
  (Congruence.Rows.eventually_lattice (div_pos (sub_pos.2 lt) o)).mono fun R k E h p l => by
    refine ⟨h.measurable_line.comp measurable_mk, h.bdd_line.comp _, fun _ => F.slope.nonneg (fun _ => (p _).1) (h.bdd.comp _), ?_⟩
    have := le_of_abs_le (k _ C h.measurable_line fun _ => F.slope.abs_le_const fun _ => (abs_of_nonneg (p _).1).trans_le (p _).2)
    rw [← h.random, div_mul_cancel₀ _ o.ne'] at this
    linarith

end RankTwoForms.Integers.Dense.Rows
