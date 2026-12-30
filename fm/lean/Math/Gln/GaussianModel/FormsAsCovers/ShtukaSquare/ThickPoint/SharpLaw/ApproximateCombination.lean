import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.SharpLaw.Defs
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.Defs
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Density.RuzsaCovering

noncomputable section

namespace FormsAsCovers.Blur.Thick.Ladder
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Grand Grand.Variety Filter Topology Powers
open QuaternionForms hiding red ulim
open Grand.Volume (sp Apt single Rep vol)
open Grand.Toric (points)
open FormsAsCovers.Blur.True (ground)
open Submodule (span subset_span)
open scoped Pointwise Grand.Volume

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] (𝓖 : Setting L n) {s t ε : ℝ}

local notation "𝔽" => Op (Sht (matrices L) n)
local notation "𝕂" => Op (SubField.lin (True.Ground.k (ground 𝓖)))

theorem flow_mul (p : 0 < s) (q : 0 < t) (a : 𝔽) : flow s (flow t a) = flow (s * t) a := Op.graph_inj.1 (by
  simp only [flow, graph_ofFEmb, Sht.flow_flow, Real.log_mul p.ne' q.ne'])

@[simp] theorem flow_one (a : 𝔽) : flow 1 a = a := Op.graph_inj.1 (by simp [flow])

theorem flow_inv (p : 0 < t) (a : 𝔽) : flow t⁻¹ (flow t a) = a := by rw [flow_mul (inv_pos.2 p) p, inv_mul_cancel₀ p.ne', flow_one]

theorem exists_flow_const (p : 0 < t) : ∃ f : 𝕂 →+* 𝕂, ∀ a, flow t (emb 𝕂 𝔽 a) = emb 𝕂 𝔽 (f a) := exists_constHom ((ground 𝓖).flow p)

variable {𝓖} {R : Unit → 𝓖.factor.Ruler} (𝓢 : ((ground 𝓖).fibre 𝓖).smallness.Stable late (((ground 𝓖).fibre 𝓖).ruler R)) {d : ℕ}

theorem exists_rungs (e : 𝓢.D = d) : ∃ P X, Rungs (((ground 𝓖).fibre 𝓖).monos 𝓢) P d ∧ ((ground 𝓖).fibre 𝓖).smallness.Bounded late X ∧ Vol.Fills (((ground 𝓖).fibre 𝓖).monos 𝓢) X P := by
  obtain ⟨X, -, b, f⟩ := ((ground 𝓖).fibre 𝓖).exists_box 𝓢 () (R ()).polytope (R ()).nonneg
  have poly := isPolytope_lift (𝓕 := fun _ : Unit => 𝓖.factor) (j := ()) (R ()).polytope
  have z : 0 ≤ lift (𝓕 := fun _ : Unit => 𝓖.factor) () (R ()).Q := fun _ => (R ()).nonneg _
  refine ⟨_, _, ⟨Toric.convex_points _, by simpa [Toric.mem_points], (Volume.exists_digits poly z).imp fun _ h => h.2, fun {t} p => ?_, fun h => Vol.Agree.trans h (.symm h)⟩, ?_, f⟩
  · obtain ⟨W, -, o, w⟩ := f t p
    have one := ((ground 𝓖).fibre 𝓖).vol_ruler 𝓢 e
    have := ((ground 𝓖).fibre 𝓖).hasMult 𝓢 e (poly.ratCast_smul p.le) (V := W) (by rwa [Volume.points_smul p])
    rw [Fintype.sum_unique] at one
    rw [Volume.vol_smul _ (by fun_prop), one, mul_one] at this
    exact ⟨W, o, w, this⟩
  convert ((ground 𝓖).fibre 𝓖).bounded_family (X := fun _ => X) fun _ => b using 1
  exact funext fun i => by simp [Compositum.family, Compositum.prod_apply]

variable (𝓖)

theorem exists_near_single (a : 𝔽) {S : Set Site} (c : S.Countable) (p : 0 < ε) : ∃ x ∈ span 𝕂ᵐᵒᵖ {b : 𝔽 | Lies Sᶜ b}, ‖a - x‖ ≤ ε := by
  obtain ⟨R⟩ : Nonempty (Unit → 𝓖.factor.Ruler) := inferInstance
  obtain ⟨𝓢⟩ : Nonempty (((ground 𝓖).fibre 𝓖).smallness.Stable late (((ground 𝓖).fibre 𝓖).ruler R)) := inferInstance
  obtain ⟨d, e⟩ := ((ground 𝓖).fibre 𝓖).exists_nat 𝓢
  obtain ⟨P, -, r, -⟩ := exists_rungs 𝓢 e
  obtain ⟨W, o, -, w⟩ := r.fills one_pos
  have lim : Tendsto (fun t => 1 ⊔ single fun _ : ℕ => flow t a) (𝓝[>] 0) 𝓢.counter.small := 𝓢.small_of_tiny (.of_forall fun _ => le_sup_left) fun δ z =>
    (True.eventually_tinySet_flow ((ground 𝓖).fibre 𝓖) () a z).mono fun t ⟨X, A, r, o, s, t⟩ => .of_forall fun _ =>
      ⟨X, A, r, o, Finset.coe_subset.2 (Finset.union_subset (Finset.one_subset.2 o) (Finset.singleton_subset_iff.2 (Set.mem_of_eq_of_mem
        (congrArg (flow _) (Op.graph_inj.1 (by simp [True.Ground.fibre]))) (s rfl)))), t⟩
  obtain ⟨t, ⟨-, M, -, apt, frac⟩, (t0 : 0 < t)⟩ := ((lim.eventually (eventually_frac w (by simp) o p)).and eventually_mem_nhdsWithin).exists
  obtain ⟨i, _, -, ⟨σ, rfl⟩, h⟩ := frac.exists
  obtain ⟨ap, x, m, near⟩ := h (flow t a) (by simp)
  obtain ⟨f, const⟩ := exists_flow_const 𝓖 (inv_pos.2 t0)
  obtain ⟨B, sep, x, m, near⟩ : ∃ B : Finset 𝔽, (∀ b ∈ B, b ⫫ a) ∧ ∃ x ∈ sp 𝕂 B, ‖a - x‖ ≤ ε := by
    refine ⟨_, ?_, _, map_mem_span_image₂ f (flow t⁻¹).toRingHom const (M := σ⁻¹.1 • M i) ((Volume.finsetSpan_smul ..).ge ⟨x, m, rfl⟩), le_trans ?_ ((rank_mul_le_right σ⁻¹.1 _).trans near)⟩
    · refine Finset.forall_mem_image.2 (Finset.forall_mem_image.2 fun b k => ?_)
      have : σ⁻¹.1 ⫫ flow t a := ap.symm.of fun g e => (Units.inv_eq_of_mul_eq_one_right (by rw [← e, ← smul_mul', σ.mul_inv, smul_one])).symm
      have := apt.1 i (flow t a) (by simp) b k
      have : σ⁻¹.1 * b ⫫ flow t a := by apart
      exact ((this.of fun g e => (map_smul (flow t⁻¹) ..).symm.trans (congrArg _ e)).symm.of fun g e => by rw [← flow_inv t0 a, ← map_smul, e]).symm
    rw [← (flow t⁻¹).rank_map (σ⁻¹.1 * _), mul_sub, σ.inv_mul_cancel_left, map_sub, flow_inv t0]; rfl
  obtain ⟨T, count, off, on⟩ := (pi_apart.2 fun b : B => sep b b.2).exists_countable
  obtain ⟨g, fix, far⟩ := (Dense.lies_sites count |>.mono (T := (S \ T)ᶜ) fun _ h k => k.2 h).exists_copy (c.mono Set.sdiff_subset) off
  replace fix s m : g s = s := congrFun fix ⟨s, m⟩
  refine ⟨g • x, Submodule.span_mono ?_ (copy_mem_span g m), by rwa [← on.fixed fix, ← smul_sub, rank_smul]⟩
  rintro _ ⟨b, k, rfl⟩
  refine ((far.inter (off.image g)).apply ⟨b, k⟩).mono ?_
  rintro _ ⟨h, s, k, rfl⟩ m
  exact h ⟨m, fun i => k (g.injective (fix _ i) ▸ i)⟩

theorem exists_near {ι : Type} [Fintype ι] (m : ι → 𝔽) {S : Set Site} (count : S.Countable) (p : 0 < ε) :
    ∃ (H : Type) (_ : Fintype H) (b : H → 𝔽) (c : H → ι → 𝕂), Lies Sᶜ b ∧ ∀ i, ‖m i - ∑ h, b h * emb 𝕂 𝔽 (c h i)‖ ≤ ε := by
  classical
  choose x mem near using fun i => exists_near_single 𝓖 (m i) count p
  choose k c b e using fun i => Submodule.mem_span_set'.1 (mem i)
  refine ⟨(i : ι) × Fin (k i), inferInstance, fun h => b h.1 h.2, fun h i => if h.1 = i then (c h.1 h.2).unop else 0, lies_pi.2 fun h => (b h.1 h.2).2, fun i => ?_⟩
  rw [Fintype.sum_sigma, Fintype.sum_eq_single i fun j ne => by simp [ne]]
  simpa [← e i] using near i

end FormsAsCovers.Blur.Thick.Ladder
