import Gln.GaussianModel.QuaternionForms.Disc.Potential.Jensen
import Gln.GaussianModel.QuaternionForms.Disc.Equation.TheoremsPart02
import Gln.GaussianModel.QuaternionForms.ValuedField.Law.Fraction

set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory
open scoped ENNReal NNReal

variable {F D B B' R R' ι : Type} [VField F] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [NRing B] [NRing B'] [NRing R] [NRing R']
  [HasConst B] [HasConst B'] {c : Const F →ᵣ B} {c' : Const F →ᵣ B'} {d : Const F →ᵣ R} {d' : Const F →ᵣ R'} {y : Pt B} {K : Set (Pt B)}
  {s m n : ℝ} {u w : Pt R → ℝ≥0∞}

variable [VComplete F] {S : Scaling F D} {E : Type} [VField E] {P : Profile D} {z : Point c}

namespace DiscPotential

open Valued.LengthLaw in
theorem len_monic (x : 𝒪 F →ᵣ 𝒪 E) {ξ : 𝒪 F} {a b r : ℝ} {e : E} (w : Within a b (ξ : F)) (p : 0 < a) (o : a ≤ b) (l : b < r) (q : 0 < s)
    (h : (s * r : ℝ) ≤ v e) :
    len (ξ : F) * min x.depth (.ofReal s) ≤ len (x ξ + e : E) ∧ (x.depth ≤ .ofReal s → len (x ξ + e : E) = len (ξ : F) * x.depth) := by
  have b₀ := p.trans_le o
  have r₀ := b₀.trans l
  have k (m : x.depth ≤ .ofReal s) : len (x ξ + e : E) = len (ξ : F) * x.depth := by
    have t := ENNReal.toReal_le_of_le_ofReal q.le m
    have i := (x.within_depth (ENNReal.ofReal_toReal (ne_top_of_le_ne_top (by simp) m)).symm (by simp) w).rks_eq_one le_rfl
    have j : (x.depth.toReal * b : ℝ) < v e := lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 (by nlinarith)) h
    rw [len_eq_lenTo ((rks_add_of_rks_eq_zero (rks_eq_zero j) _).trans i), lenTo_add_of_le_v j.le, ← len_eq_lenTo i, x.len_depth (.inr w.unit), mul_comm]
  refine ⟨?_, k⟩
  rcases le_total x.depth (.ofReal s) with m | m
  · rw [k m, min_eq_left m]
  refine le_trans ?_ (lenTo_le_len (s * r) _)
  rw [min_eq_right m, lenTo_add_of_le_v h, len_eq_lenTo (w.rks_eq_one l.le), ← ENNReal.ofReal_mul' q.le, mul_comm]
  refine ENNReal.ofReal_le_ofReal ?_
  by_cases f : x.depth = ∞
  · rw [x.lenTo_depth_top f (by positivity), rks_eq_zero (s := 0) (lt_of_lt_of_le (by simpa) w.le), sub_zero, mul_one]
    gcongr; exact lenTo_le r₀.le _
  have t := (ENNReal.ofReal_le_iff_le_toReal f).1 m
  have t₀ := q.trans_le t
  rw [x.lenTo_depth (ENNReal.ofReal_toReal f).symm t₀, ← div_le_iff₀' t₀]
  simpa [lenTo_of_nonpos le_rfl, div_mul_eq_mul_div] using (concaveOn_lenTo (ξ : F)).2 (mem_Ici.2 r₀.le) self_mem_Ici (div_pos q t₀).le
    (sub_nonneg.2 (div_le_one_of_le₀ t t₀.le)) (add_sub_cancel ..)

theorem exists_majorant (Δ : Disc S) (n : P ≠ 0) {r : ℝ} (h : 1 < r) : ∃ (C : ℝ≥0) (a : Pair F), Δ.Vanishes P a ∧
    ∀ {E : Type} [VField E] {e : Const F →ᵣ 𝒪 E} (x z : Point e) {s : ℝ}, 0 < s → (∀ σ, 0 < P σ → .ofReal (r * s) ≤ .ofReal (expo σ) * z.depth) →
      C * min x.depth (.ofReal s) ≤ len (x.pair z a : E) ∧ (x.depth ≤ .ofReal s → len (x.pair z a : E) = C * x.depth) := by
  have r₀ := one_pos.trans h
  obtain ⟨τ, t, m⟩ := P.isCompact_tsupport.exists_isMinOn (nonempty_iff_ne_empty.2 (mt Profile.tsupport_eq_empty.1 n)) continuous_expMap₂.continuousOn
  have c := div_pos (expPosition_pos τ) r₀
  obtain ⟨P', i, l⟩ := P.exists_inside_subset (isOpen_lt (continuous_const (y := expo τ / r)) continuous_expMap₂)
    fun σ i => (div_lt_self (expPosition_pos τ) h).trans_le (m i)
  obtain ⟨A, Q, f, -, -, k⟩ := Profile.exists_fitsInside_mass l
  obtain ⟨s₃, k, l₃⟩ := exists_between ((lt_div_iff₀' c).2 k)
  obtain ⟨s₂, k, l₂⟩ := exists_between k
  obtain ⟨s₁, k, l₁⟩ := exists_between k
  have p := Q.mass_nonneg.trans_lt k
  obtain ⟨ξ, w⟩ := exists_within (E := F) l₁
  lift ξ to 𝒪 F using le_trans (by simpa using p.le) w.le
  have o := Δ.covering (x := .id F) (y := Δ.residue.origin _) (s := A.mass) f.fits (by simp [Δ.G_origin_right Δ.residue.depth_origin, Point.depth])
  rw [Δ.ker_origin, Δ.ker_id] at o
  obtain ⟨ϖ, a, -, d, z⟩ := Δ.exists_vanishes_monic i Q.mass_nonneg o (ξ := ξ) (lt_of_lt_of_le (by simpa) w.le)
    (mul_pos c (p.trans (l₁.trans l₂))).le ((lt_div_iff₀' c).1 l₃)
  refine ⟨(len (ξ : F)).toNNReal, _, z, fun {E _ e} x z s q k => ?_⟩
  have j : .ofReal (r * s) ≤ .ofReal (expo τ) * z.depth := closure_minimal (t := {σ | .ofReal (r * s) ≤ .ofReal (expo σ) * z.depth})
    (fun σ i => k σ (Profile.pos_iff.2 i))
    (isClosed_le continuous_const ((ENNReal.continuous_ofReal.comp continuous_expMap₂).ennreal_mul continuous_const (by simp) (by simp))) t
  have j := z.hom.le_v_depth (t := r * s / expo τ) (by rw [ENNReal.ofReal_div_of_pos (expPosition_pos τ)]; exact ENNReal.div_le_of_le_mul' j)
    (div_nonneg (by positivity) (by simp)) d.le
  rw [show r * s / expo τ * (expo τ / r * s₃) = s * s₃ by field_simp [discExp_ne_zero]] at j
  rw [ENNReal.coe_toNNReal (ne_top_of_le_ne_top (by simp) w.len_le)]
  simpa using len_monic x.hom w p l₁.le l₂ q (j.trans (v_le_mul_right (x.pair z a).v_nonneg _))

theorem lintegral_dist_le {U : Set (Pt R)} {μ ν : Measure (Pt R)} (a : ∀ᵐ p ∂μ, p ∈ U) (b : ∀ᵐ p ∂ν, p ∈ U)
    (l : ∀ u, IsPot U u → ∫⁻ p, u p ∂ν ≤ ∫⁻ p, u p ∂μ) [Fintype ι] {g : ι → Pt R → ℝ≥0∞} (h : ∀ i, IsPot U (g i))
    (e : ∀ i, ∫⁻ p, g i p ∂μ = ∫⁻ p, g i p ∂ν) (f : ∀ i, ∫⁻ p, g i p ∂ν ≠ ∞) (r : ι → ℝ) :
    ∫⁻ p, ‖∑ i, r i * (g i p).toReal‖ₑ ∂μ ≤ ∫⁻ p, ‖∑ i, r i * (g i p).toReal‖ₑ ∂ν := by
  let u (r : ι → ℝ) p := ∑ i, .ofReal (r i) * g i p
  have P r : IsPot U (u r) := .sum fun i _ => (h i).const_mul (by simp)
  have M := ((P r).min (P (-r))).const_mul (c := 2) (by simp)
  have k {μ : Measure (Pt R)} (a : ∀ᵐ p ∂μ, p ∈ U) (f : ∀ i, ∫⁻ p, g i p ∂μ ≠ ∞) :
      ∫⁻ p, ‖∑ i, r i * (g i p).toReal‖ₑ ∂μ + ∫⁻ p, 2 * min (u r p) (u (-r) p) ∂μ = ∑ i, (.ofReal (r i) + .ofReal (-r i)) * ∫⁻ p, g i p ∂μ := by
    simp only [← lintegral_const_mul'' _ ((h _).aemeasurable a)]
    rw [← lintegral_add_right' _ (M.aemeasurable a), ← lintegral_finsetSum' _ fun i _ => ((h i).aemeasurable a).const_mul _]
    refine lintegral_congr_ae ((ae_all_iff.2 fun i => ae_lt_top' ((h i).aemeasurable a) (f i)).mono fun p t => ?_)
    have n r : u r p ≠ ∞ := ENNReal.sum_ne_top.2 fun i _ => ENNReal.mul_ne_top (by simp) (t i).ne
    have d : ∑ i, r i * (g i p).toReal = (u r p).toReal - (u (-r) p).toReal := by
      rw [ENNReal.toReal_sum (ENNReal.sum_ne_top.1 (n r)), ENNReal.toReal_sum (ENNReal.sum_ne_top.1 (n (-r))), ← Finset.sum_sub_distrib]
      simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal', ← sub_mul, Pi.neg_apply, max_zero_sub_max_neg_zero_eq_self]
    simp only [d, add_mul, Finset.sum_add_distrib]
    change _ = u r p + u (-r) p
    have a := n r; have b := n (-r)
    generalize u r p = x at a; generalize u (-r) p = y at b
    rw [← ENNReal.toReal_eq_toReal_iff' (by simp [ENNReal.mul_eq_top, a]) (by finiteness), ENNReal.toReal_add (by simp) (by simp [ENNReal.mul_eq_top, a]),
      ENNReal.toReal_add a b]
    simp [ENNReal.toReal_min a b]; grind
  have i := k a fun i => e i ▸ f i
  have j := k b f
  simp only [e] at i
  have t := j.trans_ne (ENNReal.sum_ne_top.2 fun i _ => ENNReal.mul_ne_top (by simp) (f i))
  exact ENNReal.le_of_add_le_add_right (ENNReal.add_ne_top.1 t).2 ((add_le_add le_rfl (l _ M)).trans (i.trans j.symm).le)

theorem le_zeros (Δ : Disc S) {V : Vars c d Unit} [y.IsAnchored] (d : z.depthAt y ≠ 0) (h : V.HasMass {y} w n)
    (l : ∀ p ∈ V.space y, Δ.GAt P (V.var ()) (V.old z) p ≤ w p) : (P.measure.map fun σ => V.point y (S.move σ z)) ≤ Δ.zeros V y w := by
  have := finite_zeros Δ.toSeriesSpace h
  have c := continuous_point S V d
  refine map_le c fun Q q => le_trans ?_ ((polar_le _ (hasMass_singleton_greenFunctionAt Δ V d Q) h (fun p m => le_trans (by simpa only [Δ.greenAt_eq_green_map] using Δ.G_mono q) (l p m))
    (Δ.isPotential_greenAt (P := Q) (V.var ()) (V.old z) _)).trans (measure_mono_ae (Δ.ae_zeros.mono fun p m e => by_contra fun n => greenFunctionAt_ne_top_of_notMem_image m n e)))
  rw [Δ.zeros_greenFunctionAt V d, ← Q.measure_univ]
  exact (Measure.le_map_apply c.aemeasurable _).trans' (measure_mono_ae (Q.ae_pos.mono fun σ p _ => greenFunctionAt_point_eq_top d p))

end DiscPotential

open DiscPotential in
theorem Disc.harnack (Δ : Disc S) (Q : Profile D) {r : ℝ} (h : 1 < r) : ∃ M : ℝ≥0, ∀ {B R ι : Type} [NRing B] [HasConst B] [NRing R] [Fintype ι] {c : Const F →ᵣ B}
    {d : Const F →ᵣ R} (V : Vars c d Unit) (y : Pt B) [y.IsAnchored] {s : ℝ} (a₀ : ℝ) (a : ι → ℝ) (P : ι → Profile D) (x : ι → Point c) (z : Point c), 0 < s →
      (∀ i σ, 0 < P i σ → (S.move σ (x i)).depthAt y ≤ .ofReal s) → (∀ σ, 0 < Q σ → .ofReal (r * s) ≤ (S.move σ z).depthAt y) →
        let f p := a₀ + ∑ i, a i * (Δ.GAt (P i) (V.var ()) (V.old (x i)) p).toReal
        ∫⁻ σ, ‖f (V.point y (S.move σ z))‖ₑ ∂Q.measure ≤ M * ∫⁻ p, ‖f p‖ₑ ∂Δ.gauss V y s := by
  by_cases n : Q = 0
  · exact ⟨0, by simp [n]⟩
  obtain ⟨C, b, van, H⟩ := exists_majorant Δ n h
  use C
  intro B R ι _ _ _ _ c d V y _ s a₀ a P x z q low high f
  have dz : z.depthAt y ≠ 0 := fun e => let ⟨σ, p⟩ := Profile.ne_zero_iff.1 n; (mul_pos (one_pos.trans h) q).not_ge (by simpa [e] using high σ p)
  let w (p : Pt R) := p.len ((V.var ()).pair (V.old z) b)
  have e (p : Pt R) : len (((V.var ()).map p.hom).pair ((V.old z).map p.hom) b : p.Field) = w p := by
    rw [show ((V.var ()).map p.hom).pair ((V.old z).map p.hom) = p.hom.comp ((V.var ()).pair (V.old z)) from
      ConfigurationRing.hom_ext (by simp) (by simp [Fin.forall_fin_two])]
    exact p.len_hom _
  replace H p (m : p ∈ V.space y) : C * min (V.t p) (.ofReal s) ≤ w p ∧ (V.t p ≤ .ofReal s → w p = C * V.t p) :=
    e p ▸ H _ _ q fun σ k => (high σ k).trans (by rw [S.depthAt_move, ← depthAt_of_comap_eq m.1]; rfl)
  have t := (test_real (V := V) (y := y) q).hasMass
  have M : V.HasMass {y} w C := of_ratio (by simp) (.len _) <| tendsto_const_nhds.congr' <| by
    filter_upwards [edge_mem, tendsto_edge.eventually_le_const (ENNReal.ofReal_pos.2 q)] with p m l
    simp [(H p m.1).2 l, ENNReal.mul_div_cancel_right m.2.1 m.2.2]
  have G i : Δ.Integrable V y (Δ.GAt (P i) (V.var ()) (V.old (x i))) ∧ ∀ᵐ p ∂Δ.zeros V y (Δ.GAt (P i) (V.var ()) (V.old (x i))), V.t p ≤ .ofReal s := by
    by_cases d : (x i).depthAt y = 0
    · refine ⟨integrable_of_le (DiscPotential.integrable_const 0) (Δ.isPotential_greenAt _ _ _) fun _ m => (greenFunctionAt_eq_zero_of_depthAt_eq_zero d m).le, ?_⟩
      rw [(Δ.riesz_congr (w := fun _ => (0 : ℝ≥0)) fun _ => greenFunctionAt_eq_zero_of_depthAt_eq_zero d).2, (Δ.riesz_const 0).2]; simp
    · refine ⟨Δ.integrable_of_hasMass (hasMass_singleton_greenFunctionAt Δ V d _), ?_⟩
      rw [Δ.zeros_greenFunctionAt V d, ae_map_iff (continuous_point S V d).aemeasurable (measurableSet_le measurable_t measurable_const)]
      exact (P i).ae_pos.mono fun σ p => t_point.trans_le (low i σ p)
  let g (i : Option ι) : Pt R → ℝ≥0∞ := i.elim (fun _ => (1 : ℝ≥0)) fun i => Δ.GAt (P i) (V.var ()) (V.old (x i))
  replace G : ∀ i, Δ.Integrable V y (g i) ∧ ∀ᵐ p ∂Δ.zeros V y (g i), V.t p ≤ .ofReal s :=
    Option.rec ⟨DiscPotential.integrable_const 1, by rw [show Δ.zeros V y (g none) = 0 from (Δ.riesz_const 1).2]; simp⟩ G
  have := lintegral_dist_le (Δ.ae_zeros (V := V) (y := y) (u := w)) (Measure.ae_smul_measure (DiscPotential.ae_gauss (T := Δ.toSeriesSpace) (s := s)) C)
    (fun u p => by
      rw [← Δ.zeros_min_t q, ← (Δ.riesz_const_mul (Δ.integrable_of_hasMass t) C).2]
      exact Δ.lintegral_zeros_mono (mass_smul t C) M (fun p m => (H p m).1) p) (fun i => (G i).1.1)
    (fun i => by
      rw [Δ.reciprocity (G i).1 M, lintegral_smul_measure, lintegral_gauss (G i).1 q, ENNReal.smul_def, smul_eq_mul, mul_add, ← lintegral_const_mul' _ _ (by simp)]
      refine congrArg₂ _ (by simp [mul_comm]) (lintegral_congr_ae ?_)
      filter_upwards [(G i).2, Δ.ae_zeros] with p l m
      rw [(H p m).2 l, min_eq_left l])
    (fun i => by rw [lintegral_smul_measure, gauss_eq]; exact ENNReal.mul_ne_top (by simp) ((test_real q).lt_top (G i).1).ne) (·.elim a₀ a)
  simp only [Fintype.sum_option, g, Option.elim, ENNReal.coe_one, ENNReal.toReal_one, mul_one, lintegral_smul_measure] at this
  have m i := (Δ.baire_greenAt (P := P i) (V.var ()) (V.old (x i))).borel
  rw [← lintegral_map (f := fun p => ‖f p‖ₑ) (by fun_prop) (continuous_point S V dz).measurable]
  exact (lintegral_mono' (le_zeros Δ dz M fun p _ => by rw [← e, Δ.greenAt_eq_green_map]; exact Δ.G_le_len van) le_rfl).trans this

end QuaternionForms
