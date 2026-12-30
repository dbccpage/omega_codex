import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Density.Values
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Shtuka.Points

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Blur.Dense
open Grand GaussianFoundations GaussianFoundations.Galois Maass Filter Topology 𝔸 Matrix Far Powers.Shtuka
open GaussianFoundations.Integers (constants)
open RamanujanBound.Cusp (GA global)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] {ι : Type} [Finite ι] {X A : (Sht (matrices L) n).Sub ι} {Y : FarPoint n → L.Sub ι} {ε Λ : ℝ}

theorem legFunctions_flow (h : legFunctions _ n X) (ξ) : legFunctions _ n (Sht.flow _ n ξ X) := legFunctions_iff.2 fun γ => by rw [Sht.act_flow, legFunctions_iff.1 h]

variable (L n) in
theorem exists_turn (γ) : ∃ f : _ → Fin n → GaussianFoundations.Motives.Qbar,
    (∀ {P : FarPoint n → Prop}, (∀ᶠ x in generic (matrices L) n, P x) → ∀ᶠ x in generic (matrices L) n, (∀ g, x.g * g = g * x.g) → P ⟨x.g, f x.α⟩) ∧
    ∀ x : GenericPoint (matrices L) n, (∀ i g, (x.pt i).g * g = g * (x.pt i).g) → ∀ {ι : Type} [Finite ι] {X : (Sht (matrices L) n).Sub ι} {Y}, Sht.HasValues X Y →
      x.emb (Sht.act _ (resGL n (global γ)) X) = ulim x.𝒰 fun i => Y ⟨(x.pt i).g, f (x.pt i).α⟩ := by
  have t := tendsto_generic_rat (matrices L) (fun _ => restrictScalarsRat₂ n γ) (tendsto_generic_mul _ (inv_mem (restrictScalarsGL_mem n (global γ))))
  have e {h} (std : ∀ g, h * g = g * h) : (resGL n (global γ))⁻¹ * h * ratGL (restrictScalarsRat₂ n γ) = h := by rw [← std, restrictScalarsGL_global, inv_mul_cancel_right]
  refine ⟨(· ᵥ* (restrictScalarsRat₂ n γ).1.map (↑)), fun h => (t.eventually h).mono fun x k std => by simpa only [e std] using k, fun x std _ _ X Y v => ?_⟩
  let y : GenericPoint (matrices L) n := ⟨x.𝒰, x.le_atTop, _, t.comp x.tendsto⟩
  refine (x.isGeneric.emb_act X (restrictScalarsGL_mem ..)).trans ((IsGeneric.emb_congr _ _ y.isGeneric (funext₂ fun w l => ?_)).trans ((v.emb_eq y).trans ?_))
  · exact congrArg (ulim x.𝒰) (funext fun i => congrFun₂ (((x.pt i).model_act _ _).trans (FarPoint.model_mul_rat _ _ (restrictScalarsRat₂ n γ)).symm) w l)
  · simp only [y, Function.comp_apply, e (std _)]

theorem directions_dist_le (v : Sht.HasValues A Y) (p : 0 < ε) : ∀ᶠ x in generic (matrices L) n, ∀ Z, ∀ᶠ α in directions x.g, dist Z (Y x) ≤ dist Z (Y ⟨x.g, α⟩) + ε := by
  have η : 0 < ε / 6 := by positivity
  obtain ⟨e, near⟩ := Sht.exists_gap_lt A η
  have good : ∀ᶠ x in generic (matrices L) n, _ ∧ |irregularity (matrices L) e (x.model (matrices L))| < ε / 6 :=
    ((v.tendsto e).eventually_lt_const near).and (Metric.tendsto_nhds.1 ((tendsto_count (matrices L) e.domain).add (tendsto_count _ e.kernel)) _ η)
  filter_upwards [good, eventually_isLinear _, (tendsto_fieldLattice _).eventually (eventually_most _ good)] with x a lin most Z
  filter_upwards [most, directions_gap_le (matrices L) e lin.2 Z η] with α b l
  linarith [e.dist_le_gap (constants L).incl (x.model (matrices L)) Z (Y x), e.gap_le_dist (constants L).incl (FarPoint.model (matrices L) ⟨x.g, α⟩) Z (Y ⟨x.g, α⟩),
    a.1, b.1, lt_of_abs_lt a.2, neg_lt_of_abs_lt b.2]

variable [NeZero n]

theorem legFunctions_legs {Z : L.Sub ι} (z : legField L n Z) : legFunctions _ n (Sht.leg₁ L n Z) ∧ legFunctions _ n (Sht.leg₂ L n Z) := by
  refine ⟨legFunctions_iff.2 fun _ => Sht.act_leg₁ z _, legFunctions_iff.2 fun γ => ?_⟩
  rw [Sht.act_leg₂ z (restrictScalarsGL_mem ..), ← Sht.flow_leg₂ z, restrictScalarsGL_global, absDet_rationalGL, Real.log_one, Sht.flow_zero]

theorem act_special (h : legFunctions _ n X) {g : GA (frank n) (Fld n)} (d : g.det = 1) : Sht.act _ (resGL n g) X = X := (adelic _ n).special_fixes (continuous_adelic X) h d

theorem legFunctions_act (h : legFunctions _ n X) (g) : legFunctions _ n (Sht.act _ g X) := by
  by_cases m : g ∈ linearGL n
  · obtain ⟨g, rfl⟩ := exists_restrictScalarsGL_eq m; exact (adelic _ n).field_act (continuous_adelic X) h g
  · rwa [Sht.act_of_notMem m]

theorem emb_mem_base {B : Base} (x : B.Point L n) (h : legFunctions _ n X) : B.base L (x.emb X) := by
  have rep : ∀ᶠ i in B.𝒰, ∃ A δ, (x.pt i).g * ratGL δ = resGL n A := x.generic.isLinear.mono fun i l =>
    let ⟨δ, m⟩ := l.1.exists_linear; (exists_restrictScalarsGL_eq m).imp fun _ e => ⟨δ, e.symm⟩
  obtain ⟨A, rep⟩ := rep.choice
  let c (ξ : ℝ) : GA (frank n) (Fld n) := RamanujanBound.Cusp.Volume.corner 0 (RamanujanBound.Cusp.dilate _ (-ξ / Module.finrank ℚ (Fld n)))
  obtain ⟨X', lim⟩ := (adelic _ n).exists_tendsto (continuous_adelic X) h (𝒰 := B.𝒰) (g := fun i => c (B.ξ i) * (A i)⁻¹) <| x.density.congr' <| rep.mono fun i ⟨δ, e⟩ => by
    have : absDet (x.pt i).g = GaussianFoundations.Ideles.inorm (A i).det := by simpa using congrArg absDet e
    simp only [c, map_mul, map_inv, RamanujanBound.Cusp.Volume.det_corner, RamanujanBound.Cusp.inorm_dilate, density, this]
    rw [Real.log_mul (Real.exp_ne_zero _) (inv_pos.2 (GaussianFoundations.Ideles.inorm_pos _)).ne', Real.log_exp, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 Module.finrank_pos.ne')]; ring
  refine ((B.base L).closed ι).closure_subset (Metric.mem_closure_iff.2 fun ε p => ?_)
  have η : 0 < ε / 4 := by positivity
  obtain ⟨S, s, near⟩ := dist_values_le h (hasValues_val X) η
  have good := (x.tendsto.eventually_mem s).and (rep.and (Metric.tendsto_nhds.1 lim _ η))
  obtain ⟨G, m, good⟩ := good.exists_mem
  refine ⟨_, B.base_iff.2 ⟨fun ξ => val X (x.pt (Function.invFunOn B.ξ G ξ)), rfl⟩, ?_⟩
  rw [x.emb_eq]
  refine (dist_ultralimit_le (c := 3 * ε / 4) (eventually_of_mem m fun i k => ?_)).trans_lt (by linarith)
  obtain ⟨k', e⟩ := Function.invFunOn_pos (f := B.ξ) ⟨i, k, rfl⟩
  beta_reduce
  generalize Function.invFunOn B.ξ G (B.ξ i) = j at k' e ⊢
  obtain ⟨a, ⟨_, r⟩, d⟩ := good i k
  obtain ⟨b, ⟨_, r'⟩, d'⟩ := good j k'
  have := near _ a _ b r r'
  rw [(Kbar L).incl.isometry.dist_eq, ← ((adelic (matrices L) n).σ (c (B.ξ i))).isometry.dist_eq, ← Action.mul, ← Action.mul] at this
  rw [e] at d'
  linarith [dist_triangle_right ((adelic _ n).σ (c (B.ξ i) * (A i)⁻¹) X) ((adelic _ n).σ (c (B.ξ i) * (A j)⁻¹) X) X']

theorem rawHull_base_le {B : Base} (x : B.Point L n) (l : 0 ≤ Λ) (N A : (Sht (matrices L) n).Sub ι) :
    rawHull (B.base L) Λ (x.emb N) (x.emb A) ≤ rawHull (legFunctions _ n) Λ N A := le_rawHull fun _ m => (rawHull_le l (emb_mem_base x m)).trans (by simp)

omit [NeZero n] in
theorem le_rawHull_of_orbit {Ω : Lin} [Tensor Ω] {k : SubField Ω} (y : SitedFieldEmbedding (Sht (matrices L) n) Ω)
    (h : ∀ C, k C → ∀ γ, exc C (y (Sht.act _ (resGL n (global γ)) A)) ≤ exc C (y A)) (p : 0 < Λ) (J : ℕ) :
    J * (rawHull (legFunctions _ n) Λ ⊤ A / (J + Λ)) ≤ rawHull k J ⊤ (y A) := le_rawHull fun C m => by
  have z : 0 < J + Λ := by positivity
  obtain ⟨γ, le⟩ := ((adelic (matrices L) n).comap global).exists_points (N := ⊤) (A := A) (Class.top _) p.le
    (div_nonneg (le_rawHull fun _ _ => add_nonneg (exc_nonneg ..) (mul_nonneg p.le (exc_nonneg ..))) z.le) J (mul_div_cancel₀ _ z.ne').le
  have (s : Finset (Fin J)) : exc C (y (s.inf fun j => Sht.act _ (resGL n (global (γ j))) A)) ≤ s.card * exc C (y A) := by
    induction s using Finset.cons_induction with
    | empty => simp [exc]
    | cons j s _ ih => grw [Finset.inf_cons, y.map_inf, excess_inf_le₂, ih, h C m, Finset.card_cons]; push_cast; linarith
  rw [← y.excess_hom_eq, y.map_top] at le
  exact le.trans ((excess_triangle₄ _ C _).trans (add_le_add le_rfl ((this .univ).trans (by simp))))

omit [NeZero n] in
theorem exists_directions (x : GenericPoint (matrices L) n) (std : ∀ i g, (x.pt i).g * g = g * (x.pt i).g) (v : Sht.HasValues A Y) (l : 0 ≤ Λ) {b : ℝ} (b0 : 0 ≤ b) (J : ℕ)
    (h : (J + Λ) * b ≤ rawHull (legFunctions _ n) Λ ⊤ A) : ∃ α : Fin J → ℕ → _, (∀ j, Tendsto (fun i => ⟨(x.pt i).g, α j i⟩) x.𝒰 (generic (matrices L) n)) ∧
      J * b ≤ exc ⊤ (Finset.univ.inf fun j => ulim x.𝒰 fun i => Y ⟨(x.pt i).g, α j i⟩) := by
  obtain ⟨γ, le⟩ := ((adelic (matrices L) n).comap global).exists_points (Class.top _) l b0 J h
  choose f t e using fun j => exists_turn L n (γ j)
  refine ⟨fun j i => f j (x.pt i).α, fun j => tendsto_iff_eventually.2 fun _ k => (x.tendsto.eventually (t j k)).mono fun i k => k (std i), le.trans_eq ?_⟩
  rw [← x.emb.excess_hom_eq, Finset.apply_inf_eq_inf_comp (x.emb ·) (by simp) (by simp), x.emb.map_top]
  exact congrArg _ (Finset.inf_congr rfl fun j _ => e j x std v)

end FormsAsCovers.Blur.Dense
