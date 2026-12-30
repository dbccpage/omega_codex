import Gln.GaussianModel.RationalPoints.Construction.Restriction.Twists
import Gln.GaussianModel.RationalPoints.Construction.QuadraticForms.QuadraticDegree

noncomputable section
namespace GaussianFoundations.Points.Construction.Vars
open Filter Topology MeasureTheory Rules Lin.Sub
open scoped ENNReal
variable {L : Lin} [World L] {ι : Type} [Finite ι] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] {V : Vars c} {Φ : Z → ℝ} {Y : L.Sub ι}
  {x v : Axis c → c.spectrum.N} {E : Type*} [AddCommGroup E] [Module ℝ E] [ShiftRightModule c.spectrum E] (p : ShiftEquivariantMap E (Axis c → c.spectrum.N))

open Classical in
variable (V) in
def height (x : Axis c → c.spectrum.N) (Y : L.Sub ι) : ℝ≥0∞ := if V.Fin x Y then .ofReal (-V.deg x Y) else ⊤

open Classical in
variable (V) in
def form (Y : L.Sub ι) : Form E := if h : (fun x => V.deg (p x) Y) ∈ forms E then ⟨_, h⟩ else 0

theorem height_eq (h : V.Fin x Y) : V.height x Y = .ofReal (-V.deg x Y) := ite_eq_left h

theorem height_le {a : NNReal} : V.height x Y ≤ a ↔ V.Fin x Y ∧ -a ≤ V.deg x Y := by
  unfold height; split <;> simp [*, ENNReal.ofReal_le_coe, neg_le]

variable [c.spectrum.Growth] [FiniteDimensional ℝ E]

theorem finite_and_le_deg_of_tendsto_probe [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] {β : Type*} {l : Filter β} [l.NeBot] {v : β → E} {x : E}
    {X : β → L.Sub ι} {a : ℝ} (t : Tendsto v l (𝓝 x)) (s : Tendsto X l (𝓝 Y))
    (h : ∀ᶠ i in l, V.Fin (p (v i)) (X i) ∧ X i ≤ V.amb.pow ι ∧ a ≤ V.deg (p (v i)) (X i)) : V.Fin (p x) Y ∧ a ≤ V.deg (p x) Y :=
  let f (F : V.axes) : E →ₗ[ℝ] c.spectrum.N := .proj F.1 ∘ₗ p.toLinearMap
  le_deg_of_tendsto (⨆ F, LinearMap.range (f F)) (fun i F m => Submodule.mem_iSup_of_mem ⟨F, m⟩ ⟨v i, rfl⟩)
    (fun F m => ((f ⟨F, m⟩).continuous_of_finiteDimensional.tendsto x).comp t) s h

theorem lowerSemicontinuous_height₂ [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] (l : Y ≤ V.amb.pow ι) :
    LowerSemicontinuous fun x => V.height (p x) Y := fun x a k => by
  lift a to NNReal using k.ne_top
  by_contra! h
  have := frequently_iff_neBot.1 h
  refine k.not_ge (height_le.2 (finite_and_le_deg_of_tendsto_probe p (l := 𝓝 x ⊓ 𝓟 {x | V.height (p x) Y ≤ a}) (tendsto_inf_left tendsto_id) tendsto_const_nhds ?_))
  exact mem_inf_of_right fun _ m => (height_le.1 m).imp_right (.intro l)

theorem lintegral_height_le [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] {x v : E} (l : Y ≤ V.amb.pow ι) (s : Smooth Φ)
    (pr : c.spectrum.Principal Φ) (μ : mass Φ = 1) (ν : comass Φ = 1) (hx : V.Fin (p x) Y) (hv : V.Fin (p v) Y) :
    ∫⁻ z, .ofReal (Φ z) * V.height (p (Probe.shift z x + v)) Y ≤ V.height (p x) Y + V.height (p v) Y := by
  let P : Peel.Mixture c Bool := ⟨1, fun b => cond b (p x) (p v), fun _ => one_pos⟩
  obtain ⟨X, b, t, d⟩ := exists_bounded (P := P) (mix_C.2 ⟨hx.1, l, Bool.forall_bool.2 ⟨hv, hx⟩⟩)
  have k (n) := mix_C.1 (b n).choose_spec.mem
  have m (n) : Measurable fun z : Z => V.height (p (Probe.shift z x + v)) (X n) :=
    ((lowerSemicontinuous_height₂ p (k n).2.1).comp (g := fun z : Z => Probe.shift z x + v) ((Probe.continuous_shift.comp (.prodMk_left x)).add continuous_const)).measurable
  have key (n) : ∫⁻ z, .ofReal (Φ z) * V.height (p (Probe.shift z x + v)) (X n) ≤ .ofReal (-V.deg (p x) (X n) + -V.deg (p v) (X n)) := by
    have e (a : ℝ≥0∞) : a = ⨆ N : ℕ, a ⊓ N := by rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
    conv_lhs => enter [2, z]; rw [e (height ..), ENNReal.mul_iSup]
    rw [lintegral_iSup (fun _ => s.continuous.measurable.ennreal_ofReal.fun_mul ((m n).min measurable_const)) fun _ _ _ _ => by dsimp only; gcongr]
    refine iSup_le fun N => ?_
    let g (z : Z) := (V.height (p (Probe.shift z x + v)) (X n) ⊓ N).toReal
    have i : Integrable fun z => Φ z * g z := s.test.integrable.mul_bdd (c := N) ((m n).min measurable_const).ennreal_toReal.aestronglyMeasurable
      (.of_forall fun z => by simpa [g] using ENNReal.toReal_mono (ENNReal.natCast_ne_top N) inf_le_right)
    refine le_trans (by rw [ofReal_integral_eq_lintegral_ofReal i (.of_forall fun z => mul_nonneg (s.nonneg z) ENNReal.toReal_nonneg)]; simp [g, ENNReal.ofReal_mul (s.nonneg _)])
      (ENNReal.ofReal_le_ofReal (p := ∫ z, Φ z * g z) (le_of_forall_pos_le_add fun ε q => ?_))
    have cut := (V.lifts (p x)).eventually_cut (v := P.v false) (g := fun z => -g z) ((k n).2.2 true) (k n).2.1 ⟨pr.fin, s.nonneg⟩ (by simpa using i) (fun z f => by
      rw [show Probe.shift z (p x) + P.v false = p (Probe.shift z x + v) by simp [P]] at f ⊢
      exact le_neg.1 (ENNReal.toReal_le_of_le_ofReal (neg_nonneg.2 (deg_nonpos f (k n).2.1)) (inf_le_left.trans (height_eq f).le))) 0 q
    simp only [pr.classOf, add_zero, mul_neg, integral_neg] at cut
    obtain ⟨_, y⟩ := (Moderate.of_bounded (b n) ((k n).2.2 true)).exists
    have := le_of_tendsto (y.tendsto_increment (V.lifts (p x)) false _) (((y.eventually_hasFiniteSectionDegree (V.lifts (p x)) false).mono fun _ h => h 0).mp cut)
    simp only [μ, ν, P, Bool.cond_false] at this; linarith
  rw [height_eq hx, height_eq hv]
  refine le_trans ?_ ((ENNReal.tendsto_ofReal ((d true).neg.add (d false).neg)).liminf_eq.trans_le ENNReal.ofReal_add_le)
  refine le_trans (lintegral_mono fun z => ?_) ((lintegral_liminf_le fun n => s.continuous.measurable.ennreal_ofReal.fun_mul (m n)).trans (liminf_le_liminf (.of_forall key)))
  rw [ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top]; gcongr
  refine (le_liminf_iff).2 fun a o => ?_
  lift a to NNReal using o.ne_top
  by_contra! h
  exact o.not_ge (height_le.2 ((V.isClosed_deg _ _).mem_of_frequently_of_tendsto (h.mono fun _ => height_le.1) t))

theorem quadratic {s : Set E} (h : V.SubsheafClass Y) (l : Y ≤ V.amb.pow ι) (gen : Probe.span s = ⊤) (fin : ∀ x ∈ s, V.Fin (p x) Y) (x : E) :
    V.Fin (p x) Y ∧ V.deg (p x) Y = V.form p Y x := by
  let e := (Module.finBasis ℝ E).equivFun
  let := NormedAddCommGroup.induced E _ e e.injective
  let := NormedSpace.induced ℝ E _ e
  obtain ⟨Φ, sm, pr, μ, ν⟩ := c.spectrum.exists_principal one_pos one_pos
  have iff {x} : V.height x Y ≠ ⊤ ↔ V.Fin x Y := by simp [height]
  obtain ⟨g, pos, k⟩ := exists_form (h := fun x => V.height (p x) Y) (lowerSemicontinuous_height₂ p l) (by simp [height, fin_zero h l]) (fun z x => by
      rw [p.map_shift]
      by_cases f : V.Fin (p x) Y
      · rw [height_eq f, ← ENNReal.ofReal_mul (Z.exp_pos z).le, mul_neg, ← deg_shift f l]; exact height_eq ((fin_shift l z).2 f)
      · rw [not_not.1 (iff.not.2 f), ENNReal.mul_top (by simp [Z.exp_pos])]; exact ite_eq_right ((fin_shift l z).not.2 f))
    gen (fun x m => iff.2 (fin x m)) sm pr μ ν fun x v a b => lintegral_height_le p l sm pr μ ν (iff.1 a) (iff.1 b)
  have f (x) := iff.1 ((k x).trans_ne ENNReal.ofReal_ne_top)
  have : (fun x => V.deg (p x) Y) = ⇑(-g) := funext fun x => by
    simpa [neg_eq_iff_eq_neg] using (ENNReal.ofReal_eq_ofReal_iff (neg_nonneg.2 (deg_nonpos (f x) l)) (pos x)).1 ((height_eq (f x)).symm.trans (k x))
  exact ⟨f x, by rw [form, dite_eq_left (this ▸ (-g).mem)]; rfl⟩

variable {p} in
theorem form_apply (h : ∀ x, V.Fin (p x) Y) (l : Y ≤ V.amb.pow ι) (x : E) : V.form p Y x = V.deg (p x) Y :=
  (quadratic p (s := .univ) (h 0).1 l (top_unique Probe.subset_span) (fun x _ => h x) x).2.symm

end GaussianFoundations.Points.Construction.Vars
