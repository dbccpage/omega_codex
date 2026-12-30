import Gln.GaussianModel.QuaternionForms.Disc.Potential.Jensen

set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory
open scoped ENNReal NNReal

variable {F D B B' R R' ι : Type} [VField F] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [NRing B] [NRing B'] [NRing R] [NRing R']
  [HasConst B] [HasConst B'] {c : Const F →ᵣ B} {c' : Const F →ᵣ B'} {d : Const F →ᵣ R} {d' : Const F →ᵣ R'} {y : Pt B} {K : Set (Pt B)}
  {s m n : ℝ} {u w : Pt R → ℝ≥0∞}

variable [VComplete F] {S : Scaling F D} {P : Profile D} {σ τ : D} {ψ χ : Pt R → ℝ≥0∞} {N N' : ℝ≥0}

namespace DiscPotential

variable (Δ : Disc S) {V : Vars c d Unit} {p : Pt R}

variable (S V) in
abbrev mv (σ : D) : Pt R → Pt R := Pt.comap (V.move S fun _ => σ)

theorem t_mv : V.t (mv S V σ p) = .ofReal (expo σ) * V.t p := (depthAt_comap (x' := S.move σ (V.var ())) (by simp) p).trans (by simp)

theorem mapsTo_mv : MapsTo (mv S V σ) (V.space y) (V.space y) := fun p m =>
  ⟨.trans (by ext; simp) m.1.out, fun _ => (ENNReal.mul_pos (by simp) (t_pos m).ne').trans_eq t_mv.symm⟩

theorem ofReal_discExp_mul_ofReal_inv : ENNReal.ofReal (expo σ) * .ofReal (expo σ⁻¹) = 1 := by rw [← ENNReal.ofReal_mul (by simp)]; simp

variable (S σ) in
theorem proper_mv (h : IsProper (V.space y) V.t N ψ) : IsProper (V.space y) V.t (N * (expo σ).toNNReal) fun p => ψ (mv S V σ p) :=
  let ⟨ε, p, _, k, e⟩ := h.out
  ⟨mul_pos h.pos (by simp), ε, p, _, k.comap _ (mapsTo_mv (S := S) (σ := σ)), fun x m => by rw [e _ (mapsTo_mv m), t_mv, ← mul_assoc]; rfl⟩

theorem greenFunctionAt_comap {x z : Point d} {x' z' : Point d'} {φ : R →ᵣ R'} (h : ∀ a, φ (x a) = x' a) (k : ∀ a, φ (z a) = z' a) (p : Pt R') :
    Δ.GAt P x z (p.comap φ) = Δ.GAt P x' z' p := by
  obtain rfl : φ.comp d = d' := NHom.ext fun a => by simpa using h (𝒪.ofConst F a)
  rw [Δ.greenAt_comap₂, show x.map φ = x' from Point.ext h, show z.map φ = z' from Point.ext k]

theorem le_of_profiles {f g : D → ℝ≥0∞} (a : Continuous f) (b : Continuous g) (h : ∀ P : Profile D, ∫⁻ σ, f σ ∂P.measure ≤ ∫⁻ σ, g σ ∂P.measure) :
    f σ ≤ g σ := by
  by_contra! n
  obtain ⟨r, r₁, r₂⟩ := exists_between n
  obtain ⟨s, s₁, s₂⟩ := exists_between r₂
  obtain ⟨P, z, l⟩ := ((Profile.thin_ne_zero σ).and (Profile.thin_subset
    (((a.tendsto σ).eventually_const_le s₂).and ((b.tendsto σ).eventually_le_const r₁)))).exists
  have e := P.ae_pos.mono fun _ p => l (Profile.mem_tsupport p)
  have := (lintegral_mono_ae (e.mono fun _ => And.left)).trans ((h P).trans (lintegral_mono_ae (e.mono fun _ => And.right)))
  simp only [lintegral_const] at this
  exact s₁.not_ge ((ENNReal.mul_le_mul_iff_left (by simpa) (by simp)).1 this)

variable (S) in
theorem continuousOn_mv : ContinuousOn (fun q : Pt R × D => mv S V q.2 q.1) (V.space y ×ˢ univ) :=
  (V.continuousOn_move S).comp (f := fun q : Pt R × D => (fun _ => q.2, q.1)) (by fun_prop) fun _ m => ⟨trivial, trivial, m.1.2⟩

variable [y.IsAnchored]

theorem smoothed_comm (h : V.HasMass {y} u m) (k : V.HasMass {y} w n) :
    ∫⁻ p, ∫⁻ σ, w (mv S V σ p) ∂P.measure ∂Δ.zeros V y u = ∫⁻ p, ∫⁻ σ, u (mv S V σ p) ∂P.adj.measure ∂Δ.zeros V y w := by
  have := V.hasConst
  have W := Vars.tensor d
  have e {u w n} (P : Profile D) (k : V.HasMass {y} w n) : ∫⁻ p, ∫⁻ σ, w (mv S V σ p) ∂P.measure ∂Δ.zeros V y u =
      ∫⁻ p, ∫⁻ q, Δ.GAt P (W.var ()) (W.old (V.var ())) q ∂Δ.zeros W p (fun q => w (q.comap (V.second W))) ∂Δ.zeros V y u := by
    refine lintegral_congr_ae (Δ.ae_zeros.mono fun p m => ?_)
    have := V.isAnchored m
    have k := (over_second V W).mass (K' := {p}) (by simpa using m.1) k
    have e σ : (W.point p (S.move σ (V.var ()))).comap (V.second W) = mv S V σ p := by
      rw [point_eq, Pt.comap_comap]; exact congrArg p.comap (V.hom_ext (by simp) (by simp))
    simpa [e, Δ.boundary_of_hasMass k] using Δ.poisson_jensen W (P := P) (t_pos m).ne' (Δ.integrable_of_hasMass k)
  rw [e P k, e P.adj h, Δ.fubini W h k (Δ.baire_greenAt _ _)]
  refine lintegral_congr fun p => lintegral_congr fun q => ?_
  rw [greenFunctionAt_comap Δ (x' := W.old (V.var ())) (z' := W.var ()) (by simp) (by simp), Δ.greenAt_eq_green_map, Δ.greenAt_eq_green_map, Δ.G_adj]

theorem moved_comm (h : Test y V N ψ) (k : Test y V N' χ) (a : Continuous ψ) (b : Continuous χ) :
    ∫⁻ p, χ (mv S V σ p) ∂pz Δ.toSeriesSpace V y ψ = .ofReal (expo σ) * ∫⁻ p, ψ (mv S V σ⁻¹ p) ∂pz Δ.toSeriesSpace V y χ := by
  have c {N χ} (ψ) (k : Test y V N χ) (b : Continuous χ) : Continuous fun σ => ∫⁻ p, χ (mv S V σ p) ∂pz Δ.toSeriesSpace V y ψ := by
    obtain ⟨M, l⟩ := k.2
    refine continuous_iff_continuousAt.2 fun σ => tendsto_lintegral_filter_of_dominated_convergence (fun _ => M)
      (.of_forall fun _ => b.measurable.comp (Pt.measurable_comap _)) (.of_forall fun _ => ae_rieszMeasure_mem_space.mono fun _ m => l _ (mapsTo_mv m))
      (lintegral_const_lt_top (by simp)).ne (ae_rieszMeasure_mem_space.mono fun p m => ?_)
    exact (b.comp ((continuousOn_mv S).comp_continuous (.prodMk_right p) fun _ => ⟨m, trivial⟩)).tendsto σ
  have s {χ : Pt R → ℝ≥0∞} (ψ) (b : Continuous χ) (P : Profile D) :=
    lintegral_lintegral_swap (μ := pz Δ.toSeriesSpace V y ψ) (ν := P.measure) (f := fun p σ => χ (mv S V σ p)) <| by
      have := (b.comp_continuousOn (continuousOn_mv S (V := V) (y := y))).aemeasurable (μ := (pz Δ.toSeriesSpace V y ψ).prod P.measure) (measurableSet_space.prod .univ)
      rwa [← Measure.prod_restrict, Measure.restrict_eq_self_of_ae_mem ae_rieszMeasure_mem_space, Measure.restrict_univ] at this
  have e P := smoothed_comm Δ (P := P) h.hasMass k.hasMass
  simp only [Δ.zeros_of_proper h.1, Δ.zeros_of_proper k.1, s _ a, s _ b] at e
  simp only [Profile.lintegral_adj] at e
  have d : Continuous fun σ => ENNReal.ofReal (expo σ) * ∫⁻ p, ψ (mv S V σ⁻¹ p) ∂pz Δ.toSeriesSpace V y χ :=
    (ENNReal.continuous_ofReal.comp continuous_expMap₂).ennreal_mul ((c χ h a).comp continuous_inv) (by simp) (by simp)
  exact (le_of_profiles (c ψ k b) d fun P => (e P).le).antisymm (le_of_profiles d (c ψ k b) fun P => (e P).ge)

theorem zeros_mv_of (i : Δ.Integrable V y u) (h : ∀ N ψ, Test y V N ψ → Continuous ψ →
      ∫⁻ p, u (mv S V σ p) ∂pz Δ.toSeriesSpace V y ψ = Δ.boundary V y u * N + .ofReal (expo σ) * ∫⁻ p, ψ (mv S V σ⁻¹ p) ∂Δ.zeros V y u) :
    Δ.Integrable V y (fun p => u (mv S V σ p)) ∧ Δ.boundary V y (fun p => u (mv S V σ p)) = Δ.boundary V y u ∧
      Δ.zeros V y (fun p => u (mv S V σ p)) = ENNReal.ofReal (expo σ) • (Δ.zeros V y u).map (mv S V σ⁻¹) := by
  have p := i.1.comap _ (mapsTo_mv (S := S) (σ := σ))
  have r : Δ.IsRiesz V y (fun p => u (mv S V σ p)) (Δ.boundary V y u) (ENNReal.ofReal (expo σ) • (Δ.zeros V y u).map (mv S V σ⁻¹)) := by
    refine isRiesz_of_smooth p (Measure.ae_smul_measure ((ae_map_iff (by fun_prop) measurableSet_space).2 (Δ.ae_zeros.mono mapsTo_mv)) _) ?_
      fun N ε g a b c d => ?_
    · have := (Δ.isRiesz i).regular.smul (x := max (.ofReal (expo σ⁻¹)) 1) (by simp)
      rw [← withDensity_smul _ (by fun_prop)] at this
      have : ((Δ.zeros V y u).withDensity fun p => min (V.t (mv S V σ⁻¹ p)) 1).Regular := @regular_of_le _ _ _ _ _ _ _ _ this <|
        withDensity_mono (.of_forall fun p => by simp only [t_mv, Pi.smul_apply, smul_eq_mul, mul_min]; gcongr <;> simp)
      rw [withDensity_smul_measure, map_withDensity (by fun_prop)]
      exact (regular_map (by fun_prop)).smul (by simp)
    · rw [h _ _ (test_smooth a b d) (continuous_smooth c), lintegral_smul_measure, lintegral_map (continuous_smooth c).measurable (by fun_prop), smul_eq_mul]
  have := r.regular
  have j : Δ.Integrable V y fun p => u (mv S V σ p) := ⟨p, by
    rw [gauss_eq, ENNReal.ofReal_one, r.lintegral test_one.1 test_one.2, ← setLIntegral_univ, ← withDensity_apply _ .univ]; finiteness⟩
  exact ⟨j, Δ.riesz_eq j r⟩

end DiscPotential

namespace Disc
open DiscPotential

variable (Δ : Disc S) (V : Vars c d Unit) [y.IsAnchored]

theorem zeros_move (h : Δ.Integrable V y u) : let u' (p : Pt R) := u (p.comap (V.move S fun _ => σ))
    Δ.Integrable V y u' ∧ Δ.boundary V y u' = Δ.boundary V y u ∧
      Δ.zeros V y u' = ENNReal.ofReal (expo σ) • (Δ.zeros V y u).map (Pt.comap (V.move S fun _ => σ⁻¹)) := by
  refine zeros_mv_of Δ h fun N ψ t c => ?_
  have e := (zeros_mv_of Δ (σ := σ⁻¹) (Δ.integrable_of_hasMass t.hasMass) fun _ χ k d => by
    rw [Δ.boundary_of_hasMass t.hasMass, Δ.zeros_of_proper t.1, moved_comm Δ k t d c]; simp).2.2
  have a := Δ.ae_zeros (V := V) (y := y) (u := fun p => ψ (mv S V σ⁻¹ p))
  have f := formula h (proper_mv S σ⁻¹ t.1)
  rw [inv_inv, Δ.zeros_of_proper t.1] at e
  rw [e, Measure.ae_ennreal_smul_measure_iff (by simp)] at a
  rw [pz, ← Δ.zeros_of_proper (proper_mv S σ⁻¹ t.1), e, lintegral_smul_measure, ← lintegral_of_map rfl h.1 a, smul_eq_mul] at f
  rw [← one_mul (lintegral _ _), ← ofReal_discExp_mul_ofReal_inv (σ := σ), mul_assoc, f, mul_add, ENNReal.coe_mul, ← mul_assoc _ (N : ℝ≥0∞), mul_left_comm,
    ← ENNReal.ofReal, ofReal_discExp_mul_ofReal_inv, mul_one]

theorem gauss_move (h : 0 < s) : (Δ.gauss V y s).map (Pt.comap (V.move S fun _ => σ)) = Δ.gauss V y (expo σ * s) := by
  have k := mul_pos (expPosition_pos σ) h
  have a := (Δ.zeros_move V (σ := σ⁻¹) (Δ.integrable_of_hasMass (test_real (y := y) h).hasMass)).2.2
  have b := (Δ.riesz_const_mul (Δ.integrable_of_hasMass (test_real (V := V) (y := y) k).hasMass) (expo σ⁻¹).toNNReal).2
  rw [inv_inv, Δ.zeros_min_t h] at a
  rw [Δ.zeros_min_t k, ENNReal.smul_def, ← ENNReal.ofReal] at b
  have := congrArg (ENNReal.ofReal (expo σ) • ·) (a.symm.trans (.trans (congrArg _ (funext fun p => by
    rw [t_mv, mul_min, ← ENNReal.ofReal_mul (by simp)]; simp)) b))
  simpa only [smul_smul, ofReal_discExp_mul_ofReal_inv, one_smul] using this

end Disc
end QuaternionForms
