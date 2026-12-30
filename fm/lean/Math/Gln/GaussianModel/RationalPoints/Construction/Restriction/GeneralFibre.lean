import Gln.GaussianModel.RationalPoints.Construction.Restriction.QuotientSections
import Gln.GaussianModel.RationalPoints.Construction.Restriction.Quadratic
import Gln.GaussianModel.RationalPoints.Construction.Restriction.Piece

noncomputable section
namespace GaussianFoundations.Points.Construction
open Filter Topology MeasureTheory Rules Lin.Sub
variable {L : Lin} [World L] {ι : Type} [Finite ι] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] {V : Vars c}
  {E β : Type*} [AddCommGroup E] [Module ℝ E] [ShiftRightModule c.spectrum E] {p : ShiftEquivariantMap E (Axis c → c.spectrum.N)} {g g' : Form E} {l : Filter β}

def Cut.slopeLawHZero (μ : Measure ℝ) (a : ℝ) : ℝ := ∫ σ, max (σ + a) 0 ∂μ

variable (V p l) in
structure Cut.General (Y Y' : β → L.Sub ι) (R : ℝ) (g g' : Form E) (law : E → Measure ℝ) : Prop where
  rk_eq : ∀ᶠ q in l, rk (Y' q) - rk (Y q) = R
  subq (u : E) : ∀ᶠ q in l, V.IsFiniteDegreeSubquotient (p u) (Y q) (Y' q)
  left (u : E) : ∀ᶠ q in l, V.deg (p u) (Y q) = g u
  right (u : E) : ∀ᶠ q in l, V.deg (p u) (Y' q) = g' u
  slopes (u : E) : ∀ᶠ q in l, V.slopes (p u) (Y q) (Y' q) = law u

variable [c.spectrum.Growth]

namespace Vars
variable {x : Axis c → c.spectrum.N} {Y Y' : L.Sub ι}

theorem IsFiniteDegreeSubquotient.isLaw (h : V.IsFiniteDegreeSubquotient x Y Y') : IsFiniteMeasure (V.slopes x Y Y') ∧ (V.slopes x Y Y').real .univ = rk Y' - rk Y ∧ Integrable (fun σ => σ) (V.slopes x Y Y') ∧
    ∫ σ, σ ∂V.slopes x Y Y' = V.deg x Y' - V.deg x Y ∧ V.h0 x Y Y' = Cut.slopeLawHZero (V.slopes x Y Y') := by
  have s := (V.lifts x).isFiniteDegreeSubquotient_eval h
  have m := measurableEmbedding_addRight (V.ν (V.lift x))
  have r := slopes_univ s
  rw [PartialRankEmbedding.rk_eq _ (moving_of_subsheaf h.left.1), PartialRankEmbedding.rk_eq _ (moving_of_subsheaf h.right.1)] at r
  unfold Vars.slopes
  refine ⟨inferInstance, by rwa [map_measureReal_apply m.measurable .univ], m.integrable_map_iff.2 ((integrable_slopes s).add (integrable_const _)), ?_, funext fun a => ?_⟩
  · rw [m.integral_map, integral_add (integrable_slopes s) (integrable_const _), integral_slopes s, integral_const, r, Vars.deg, Vars.deg, smul_eq_mul]; ring
  · rw [Cut.slopeLawHZero, m.integral_map, Vars.h0, h0_eq_integral s]; simp only [add_assoc, add_comm a]

theorem IsFiniteDegreeSubquotient.h0_zero_le (h : V.IsFiniteDegreeSubquotient x Y Y') : V.h0 x Y Y' 0 ≤ -V.deg x Y := GaussianFoundations.h0_le ((V.lifts x).isFiniteDegreeSubquotient_eval h) fun X k _ l => by
  obtain ⟨b, s⟩ := (V.lifts x).fits.bundle_and_slopesLe_eval_ambient
  have := slopesLe_zero.1 ((alike_pow ι (isSubbundlePair_bot b)).le s) _ k (by simp)
    ((l.trans (PHom.mono _ (moving_of_subsheaf h.right.1) (Class.pow _ V.moving_ambient) h.le_ambient_pow)).trans_eq (PHom.map_pow _ V.moving_ambient))
  rw [Vars.deg, PartialRankEmbedding.rk_eq _ (moving_of_subsheaf h.left.1)]; simp at this; linarith

theorem tendsto_h0_of_deg {A B : β → L.Sub ι} (s : ∀ i, V.IsFiniteDegreeSubquotient x (A i) (B i)) (h : V.IsFiniteDegreeSubquotient x Y Y') (a : Tendsto A l (𝓝 Y)) (b : Tendsto B l (𝓝 Y'))
    (ha : Tendsto (fun i => V.deg x (A i)) l (𝓝 (V.deg x Y))) (hb : Tendsto (fun i => V.deg x (B i)) l (𝓝 (V.deg x Y'))) (u : ℝ) :
    Tendsto (fun i => V.h0 x (A i) (B i) u) l (𝓝 (V.h0 x Y Y' u)) :=
  have key {A : β → L.Sub ι} {Y} (a : Tendsto A l (𝓝 Y)) (h : Tendsto (fun i => V.deg x (A i)) l (𝓝 (V.deg x Y))) :
      Tendsto (fun i => ht (V.ev (V.lift x) (A i))) l (𝓝 (ht (V.ev (V.lift x) Y))) := by
    simpa [Vars.deg] using (((continuous_rk.tendsto _).comp a).const_mul (V.ν (V.lift x))).sub h
  Cut.tendsto_h0 (fun i => (V.lifts x).isFiniteDegreeSubquotient_eval (s i)) ((V.lifts x).isFiniteDegreeSubquotient_eval h) ((PartialRankEmbedding.tendsto_iff _ (.of_forall fun i => moving_of_subsheaf (s i).left.1) (moving_of_subsheaf h.left.1)).2 a)
    ((PartialRankEmbedding.tendsto_iff _ (.of_forall fun i => moving_of_subsheaf (s i).right.1) (moving_of_subsheaf h.right.1)).2 b) (key a ha) (key b hb) tendsto_const_nhds

theorem eventually_forall_deg [FiniteDimensional ℝ E] {Y : β → L.Sub ι} (h : ∀ u, ∀ᶠ q in l, V.Fin (p u) (Y q) ∧ Y q ≤ V.amb.pow ι ∧ V.deg (p u) (Y q) = g u) :
    ∀ᶠ q in l, ∀ u, V.Fin (p u) (Y q) ∧ V.deg (p u) (Y q) = g u := by
  let b := Module.finBasis ℝ E
  filter_upwards [h 0, eventually_all.2 fun i => h (b i), eventually_all.2 fun i => eventually_all.2 fun j => h (b i + b j)] with q h₀ h₁ h₂ u
  have k := quadratic p (s := .range b) h₀.1.1 h₀.2.1 (top_unique (b.span_eq ▸ Submodule.span_le.2 Probe.subset_span)) (Set.forall_mem_range.2 fun i => (h₁ i).1)
  refine (k u).imp_right (·.trans ?_)
  rw [← b.sum_repr u]
  simp only [Form.apply_sum, map_smul, LinearMap.smul_apply, Form.bil_eq _ (b _) (b _)]
  simp only [← (k _).2, h₁, h₂]

end Vars

namespace Cut.General
variable {Y Y' : β → L.Sub ι} {R : ℝ} {law : E → Measure ℝ} (G : General V p l Y Y' R g g' law)
include G

theorem h0_eq (u) : ∀ᶠ q in l, V.h0 (p u) (Y q) (Y' q) = slopeLawHZero (law u) := by
  filter_upwards [G.subq u, G.slopes u] with q h e using e ▸ h.isLaw.2.2.2.2

theorem isLaw [l.NeBot] (u) : IsFiniteMeasure (law u) ∧ (law u).real .univ = R ∧ Integrable (fun σ => σ) (law u) ∧ ∫ σ, σ ∂law u = (g' - g) u := by
  obtain ⟨q, h, e, r, a, b⟩ := ((G.subq u).and <| (G.slopes u).and <| G.rk_eq.and <| (G.left u).and (G.right u)).exists
  have := h.isLaw
  rw [e, r, a, b] at this; exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1⟩

variable [FiniteDimensional ℝ E]

theorem all : ∀ᶠ q in l, (∀ u, V.IsFiniteDegreeSubquotient (p u) (Y q) (Y' q)) ∧ (∀ u, V.deg (p u) (Y q) = g u) ∧ ∀ u, V.deg (p u) (Y' q) = g' u := by
  filter_upwards [G.subq 0, Vars.eventually_forall_deg fun u => ((G.subq u).and (G.left u)).mono fun _ h => ⟨h.1.left, h.1.le.trans h.1.le_ambient_pow, h.2⟩,
    Vars.eventually_forall_deg fun u => ((G.subq u).and (G.right u)).mono fun _ h => ⟨h.1.right, h.1.le_ambient_pow, h.2⟩] with q h a b
  exact ⟨fun u => ⟨(a u).1, (b u).1, h.le, h.le_ambient_pow⟩, fun u => (a u).2, fun u => (b u).2⟩

variable [l.NeBot] [CountableInterFilter l]

theorem graphs (x v : E) : ∀ᶠ q in l, ∀ z : Z, V.h0 (p (Probe.shift z x + v)) (Y q) (Y' q) = slopeLawHZero (law (Probe.shift z x + v)) := by
  obtain ⟨s, n, d⟩ := TopologicalSpace.exists_countable_dense Z
  have good := G.all.and ((eventually_countable_ball n).2 fun z _ => G.h0_eq (Probe.shift z x + v))
  filter_upwards [good] with q ⟨⟨h, a, b⟩, e⟩ z
  obtain ⟨q', ⟨⟨h', a', b'⟩, e'⟩, k⟩ := (good.and (G.h0_eq (Probe.shift z x + v))).exists
  rw [← k]; ext u
  exact congrFun ((Vars.continuous_h0_graph h a b x v (continuous_const (y := u))).ext_on d (Vars.continuous_h0_graph h' a' b' x v continuous_const)
    fun z m => congrFun ((e z m).trans (e' z m).symm) u) z

theorem toSlopes : Slopes R (g' - g) fun u => slopeLawHZero (law u) := by
  have key (u) := ((G.subq u).and <| (G.h0_eq u).and <| G.rk_eq.and <| (G.left u).and (G.right u)).exists
  choose q h e r a b using key
  have s (u) := (V.lifts _).isFiniteDegreeSubquotient_eval (h u)
  refine ⟨fun u => have := (G.isLaw u).1; ⟨_, HarderNarasimhanLattice.hasSubgradient_integral_posPart_add (G.isLaw u).2.2.1⟩, fun u _ _ _ => e u ▸ h0_mono (s u) (by gcongr), fun u t t' l => ?_,
    fun u _ => e u ▸ h0_nonneg (s u) _, fun u t => ?_, fun z u t => ?_, ⟨-g, fun u => by simpa [e, a] using (h u).h0_zero_le⟩, fun x v f k => ?_⟩
  · have := h0_le_add (s u) (add_le_add_left l (V.ν (V.lift (p u))))
    rw [PartialRankEmbedding.rk_eq _ (Vars.moving_of_subsheaf (h u).left.1), PartialRankEmbedding.rk_eq _ (Vars.moving_of_subsheaf (h u).right.1), r] at this
    simp only [← e, Vars.h0]; linarith
  · simpa [e, r, a, b, mul_comm] using Vars.le_h0 (h u) (h u).right (h u).le le_rfl t
  · obtain ⟨q, h, e, e'⟩ := ((G.subq u).and <| (G.h0_eq u).and (G.h0_eq (Probe.shift z u))).exists
    rw [← e, ← e', p.map_shift]; exact Vars.h0_shift h z t
  · obtain ⟨q, ⟨h, a, b⟩, e⟩ := (G.all.and (G.graphs x v)).exists
    simpa only [e] using Vars.continuous_h0_graph h a b x v k

theorem cut {x v : E} {D} (d : V.Lifts (p x) D) {Q : ℝ → c.spectrum.N → ℝ} {W : Pole c → ℝ → c.spectrum.N → ℝ}
    (lower : ∀ᶠ a in atTop, ∀ t, ∀ᶠ q in l, d.fits.wide.HasFiniteSectionDegree (V.ev D (Y q)) (a + V.ν D) (p v) t ∧ d.fits.q (Y q) a (p v) t = Q a t)
    (inc : ∀ μ, Tendsto (fun a => Q a 0 - Q (a - μ) 0) atTop (𝓝 (μ * g v))) {r : ℝ} (rank : ∀ᶠ q in l, rk (Y q) = r)
    (upper : ∀ a t, ∀ᶠ B in Pole.large c, ∀ᶠ q in l, B.Off V (Y q) (Y' q) ∧ d.fits.wide.HasFiniteSectionDegree (B.sheaf (V.ev D (Y q)) (V.ev D (Y' q))) (a + B.order + V.ν D) (p v) t ∧
      d.fits.quot B (Y q) (Y' q) a (p v) t = W B a t)
    (a t) {ψ b : Z → ℝ} {b₀ ε : ℝ} (s : c.spectrum.Divisor ψ) (cb : Continuous b) (ib : Integrable fun z => ψ z * b z) (mean : ∫ z, ψ z * b z = mass ψ * b₀) (pos : 0 < ε) :
    ∀ᶠ B in Pole.large c, W B (a + mass ψ) t - W B a (t + c.spectrum.classOf ψ) ≤ cost (fun u => slopeLawHZero (law u)) x v ψ b b₀ a t + ε := by
  obtain ⟨T, m, good⟩ := ((upper (a + mass ψ) t).and (upper a (t + c.spectrum.classOf ψ))).exists_mem
  let large := comap Pole.order atTop ⊓ 𝓟 T
  refine Eventually.filter_mono (f₂ := large) (le_inf inf_le_left (le_principal_iff.2 m)) ?_
  have order : Tendsto Pole.order large atTop := tendsto_inf_left tendsto_comap
  have mem : ∀ᶠ B in large, B ∈ T := mem_inf_of_right (mem_principal_self _)
  have far (a : ℝ) := tendsto_atTop_add_const_left _ a order
  have twist := d.tendsto_twist_general ((rank.and G.all).mono fun _ ⟨r, h, e, _⟩ => ⟨r, (h 0).le.trans (h 0).le_ambient_pow, fun u => ⟨(h u).left, e u⟩⟩) lower inc
  have roch := (((twist t).comp (far (a + mass ψ))).sub ((twist (t + c.spectrum.classOf ψ)).comp (far a))).add ((inc (mass ψ)).comp (far (a + mass ψ)))
  by_contra! k
  obtain ⟨B, lim, k⟩ := exists_seq_forall_of_frequently (k.and_eventually (mem.and (((far (a + mass ψ)).eventually lower).and ((far a).eventually lower))))
  obtain ⟨q, ⟨h, e, -⟩, rfl, hx, hz, H⟩ := (G.all.and <| rank.and <| (G.h0_eq x).and <| (G.graphs x v).and <| eventually_countable_forall.2 fun i =>
    (good _ (k i).2.1).1.and <| (good _ (k i).2.1).2.and <| ((k i).2.2.1 t).and ((k i).2.2.2 (t + c.spectrum.classOf ψ))).exists
  have int (a t u) := G.toSlopes.integrable (b := fun z => a * Z.exp z + 2 * Zeros.Spectrum.N.eval t z + u + b z) s x v (by have := t.continuous_eval; fun_prop)
    (by simpa only [mul_add (ψ _) _ (b _)] using (integral_affine s a t u).1.fun_add ib)
  have i₀ := int (a + mass ψ) t 0
  have i₁ := int a (t + c.spectrum.classOf ψ) (-comass ψ)
  simp only [add_zero, ← sub_eq_add_neg] at i₀ i₁
  obtain ⟨i, le⟩ := (eventually_map.1 <| d.eventually_quot_cut (a := a + mass ψ) (t := t) (v := v) (order.mono_left lim) (eventually_map.2 (.of_forall fun i => (H i).1.1)) h e
    (by convert tendsto_map'_iff.2 ((roch.comp lim).congr fun i => ?_) using 2
        · rw [inner_add_right]; ring
        · simp only [Function.comp_apply, add_sub_right_comm _ (B i).order, add_sub_cancel_right, (H i).2.2.1.2, (H i).2.2.2.2]; ring)
    s cb ib mean i₀ i₁ (fun z => by rw [hz]) (fun z => by rw [hz, add_sub_cancel_right]) pos).exists
  have := le (H i).1.2.1
  rw [add_sub_cancel_right, hx, (H i).1.2.2, (H i).2.1.2.2] at this
  exact (k i).1.not_ge (by unfold cost; linarith)

end Cut.General
end GaussianFoundations.Points.Construction
