import Gln.GaussianModel.QuaternionForms.Position.QuotientsAndSubgroups.Places
import Gln.GaussianModel.QuaternionForms.Disc.Potential.Theorems

noncomputable section
namespace QuaternionForms
open Set Function Filter Topology MeasureTheory Quaternion
open scoped ENNReal

variable {F D B R : Type} [VField F] [VComplete F] [NRing B] [HasConst B] [NRing R] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D]
  {S : Scaling F D} {Δ : Disc S} {Z : Shape D} {c : Const F →ᵣ B} {d : Const F →ᵣ R} {s ℓ : ℝ}

def PreDisc.Exact (Δ : PreDisc S) (Z : Shape D) (x y : Point d) (p : Pt R) : Prop :=
  ∀ a, Δ.PlacesAt Z ![x, y] p a → Δ.greenAt x y p = Z.measure (a 0) (a 1)

namespace Supplement

theorem ae_unequal (l : Scaled.Line D) {a b : ℍ} (m : a ≠ 0) (n : b ≠ 0) : ∀ᵐ σ ∂Z.measure a b, σ ∈ unequal D a b :=
  withDensity_absolutelyContinuous _ _ |>.ae_le (show ∀ᵐ σ ∂haar D, _ by simpa [ae_iff, mem_unequal m n] using l.haar_fibre _)

section
variable {x y : Point d} {p : Pt R} {a : Fin 2 → ℍ}

theorem exists_limit (h : Δ.Obeys Z) (k : Δ.PlacesAt Z ![x, y] p a) (m : p ∈ closure {q | Δ.Exact Z x y q}) :
    ∃ (l : Filter (ℍ × ℍ)) (z : ℍ × ℍ), l.NeBot ∧ l ≤ 𝓝 z ∧ Z.density z.1 z.2 = Z.density (a 0) (a 1) ∧ ∀ P : Profile D,
      (∀ σ ∈ tsupport P, ¬x.EqAt (S.move σ y) p) → Tendsto (fun z => ∫⁻ σ, Z.density z.1 z.2 σ ∂P.measure) l (𝓝 (Δ.GAt P x y p)) := by
  obtain ⟨l, e, t⟩ := mem_closure_iff_ultrafilter.1 m
  have o : ∀ᶠ q in 𝓝 p, ∀ i, (![x, y] i).depthAt q ≠ 0 ∧ (![x, y] i).depthAt q ≠ ⊤ := eventually_all.2 fun i =>
    have c := (![x, y] i).continuous_depthAt.continuousAt (x := p)
    (c.eventually_ne (k.depth_ne_zero i)).and (c.eventually_ne (k.depth_ne_top i))
  obtain ⟨b, f⟩ := Eventually.choice (r := Δ.PlacesAt Z ![x, y]) ((o.filter_mono t).mono fun q n => h _ (n · |>.1) (n · |>.2))
  obtain ⟨a', k', tb⟩ := Disc.exists_tendsto_places (f := id) t k.depth_ne_zero k.depth_ne_top f
  refine ⟨Filter.map (fun q => (b q 0, b q 1)) l, (a' 0, a' 1), inferInstance, (tb 0).prodMk_nhds (tb 1), k'.density_eq k 0 1, fun P n => ?_⟩
  refine tendsto_map' (((Δ.continuousAt_greenAt x y (k.depth_ne_zero 0) (k.depth_ne_zero 1)
    fun σ m => n σ (closure_mono (fun _ k => ne_of_gt k) m.1)).tendsto.mono_left t).congr' ?_)
  filter_upwards [e, f] with q e f
  rw [PreDisc.GAt, e _ f, Z.lintegral_measure]; rfl

theorem exact_of_closure (h : Δ.Obeys Z) (l : Scaled.Cyclic D ℓ) (m : p ∈ closure {q | Δ.Exact Z x y q}) (n : ∀ σ, ¬x.EqAt (S.move σ y) p) :
    Δ.Exact Z x y p := by
  intro a k
  obtain ⟨u, z, _, t, e, g⟩ := exists_limit h k m
  rw [Shape.measure, ← e, ← Shape.measure, eq_comm]
  have fin (K) (c : IsCompact K) : Δ.greenAt x y p K < ⊤ := Δ.greenAt_eq x y ▸ Δ.green_lt_top c fun σ _ => n σ
  have le := Profile.restrict_le_restrict (μ := Z.measure z.1 z.2) isOpen_univ (fun K _ => fin K) fun P _ => by
    rw [Z.lintegral_measure, ← PreDisc.GAt, ← (g P fun σ _ => n σ).liminf_eq]
    refine le_trans (le_of_eq_of_le (lintegral_congr fun σ => ?_) (lintegral_liminf_le fun _ => by fun_prop)) (liminf_le_liminf_of_le t)
    exact (Continuous.tendsto (f := fun z : ℍ × ℍ => Z.density z.1 z.2 σ) (by fun_prop) z).liminf_eq.symm
  simp only [Measure.restrict_univ] at le
  obtain ⟨θ, f⟩ := l.exists_frobenius
  refine Measure.ext_of_iUnion_eq_univ (s := fun i : ℤ => {σ | pos σ = pos (θ ^ i)}) (by simpa [eq_univ_iff_forall, f] using l.exists_int) fun i => ?_
  generalize θ ^ i = τ
  have c : IsCompact {σ : D | pos σ = pos τ} := isProperMap_pos.isCompact_preimage isCompact_singleton
  have o : IsOpen {σ : D | pos σ = pos τ} := l.isLocallyConstant.isOpen_fiber _
  have := isFiniteMeasure_restrict.2 ((le _).trans_lt (fin _ c)).ne
  refine Measure.eq_of_le_of_measure_univ_eq (Measure.restrict_mono le_rfl le) ?_
  have := g (.ind {σ | pos σ = pos τ}) fun σ _ => n σ
  simp only [Profile.measure_ind c o, PreDisc.GAt, Profile.lintegral_ind c o, ← withDensity_apply _ o.measurableSet, ← Shape.measure.eq_1,
    Z.measure_coset _ _ l] at this
  rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ, Z.measure_coset _ _ l]
  exact tendsto_nhds_unique (((continuous_newton continuous_fst (continuous_snd.mul continuous_const)).tendsto z).mono_left t) this

end

variable (Δ) (V : Vars c d Unit) (y : Pt B) [y.IsAnchored]

omit [HasConst B] [VComplete F] in
theorem depthAt_eq_depthAt_comap (z : Point c) (p : Pt R) : (V.old z).depthAt p = z.depthAt (p.comap V.alg) := (z.depthAt_comap ..).symm

theorem ae_green_null (p : 0 < s) (z : Point c) {K : Set D} (k : IsCompact K) (n : haar D K = 0) :
    ∀ᵐ p ∂Δ.gauss V y s, Δ.greenAt (V.var ()) (V.old z) p K = 0 := by
  choose U u o l using fun i : ℕ => K.exists_isOpen_lt_of_lt (μ := haar D) (i : ℝ≥0∞)⁻¹ (by simp [n])
  choose P one sub le using fun i => Profile.exists_bump k (o i) (u i)
  have : ∫⁻ p, ⨅ i, Δ.GAt (P i) (V.var ()) (V.old z) p ∂Δ.gauss V y s ≤ .ofReal s * 0 := by
    refine ge_of_tendsto' (ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero (by simp)) fun i => (lintegral_mono fun _ => iInf_le _ i).trans ?_
    rw [Δ.lintegral_greenFunctionAt_gauss V p]
    refine (lintegral_mono fun _ => min_le_left _ _).trans ?_
    rw [lintegral_const, Profile.measure_univ, ← Profile.lintegral_haar]
    gcongr
    exact (lintegral_le_meas (by simpa using le i) fun σ m => by simp [image_eq_zero_of_notMem_tsupport (mt (sub i ·) m)]).trans (l i).le
  rw [mul_zero, nonpos_iff_eq_zero, lintegral_eq_zero_iff (.iInf fun _ => (Δ.lowerSemicontinuous_greenAt _ _).measurable)] at this
  filter_upwards [this] with q e
  exact nonpos_iff_eq_zero.1 (le_of_le_of_eq (le_iInf fun i => meas_le_lintegral₀ (by fun_prop) fun σ m => by simp [one i σ m]) e)

theorem support_gauss_subset (p : 0 < s) {C : Set (Pt R)} (k : IsClosed C) (h : s ∈ closure {r | C ∈ ae (Δ.gauss V y r)}) :
    (Δ.gauss V y s).support ⊆ C := by
  refine fun q m => not_not.1 fun n => ?_
  obtain ⟨f, z, o, b⟩ := exists_continuous_zero_one_of_isClosed k isClosed_singleton (disjoint_singleton_right.2 n)
  have t : ContinuousAt (fun r => ∫ x, f x ∂Δ.gauss V y r) s :=
    (Variety.continuousAt_integral_gauss (by simpa using p) f.continuous).comp (f := fun (r : ℝ) (_ : Unit) => r.toNNReal)
      (continuous_pi fun _ => continuous_real_toNNReal).continuousAt
  have e : ∫ x, f x ∂Δ.gauss V y s = 0 := tendsto_nhds_unique_of_frequently_eq t tendsto_const_nhds
    ((mem_closure_iff_frequently.1 h).mono fun r a => integral_eq_zero_of_ae (mem_of_superset a z))
  rw [integral_eq_zero_iff_of_nonneg (fun x => (b x).1) (Potential.integrable f.continuous)] at e
  exact one_ne_zero ((o rfl).symm.trans (Measure.support_subset_of_isClosed (isClosed_eq f.continuous continuous_const) e m))

end Supplement
open Supplement

theorem PreDisc.Obeys.ae_exact (h : Δ.Obeys Z) (V : Vars c d Unit) (y : Pt B) [y.IsAnchored] (p : 0 < s) (z : Point c) :
    ∀ᵐ p ∂Δ.gauss V y s, Δ.Exact Z (V.var ()) (V.old z) p := by
  obtain l | ⟨ℓ, l⟩ := Scaled.line_or_cyclic D
  · filter_upwards [Δ.ae_gauss V p, ae_green_null Δ V y p z (isProperMap_pos.isCompact_preimage isCompact_singleton)
      (l.haar_fibre (Real.log ((z.depthAt y).toReal⁻¹ / s⁻¹)))] with q e n a k
    have f : ‖a 0‖ ^ 2 = s⁻¹ := by simpa [p.le] using congrArg (·.toReal⁻¹) ((k.depth 0).symm.trans e.2)
    have g : ‖a 1‖ ^ 2 = (z.depthAt y).toReal⁻¹ := by simpa [e.1] using congrArg (·.toReal⁻¹) ((k.depth 1).symm.trans (depthAt_eq_depthAt_comap V z q))
    rw [← Measure.restrict_eq_self_of_ae_mem (ae_unequal l (k.ne_zero 0) (k.ne_zero 1)), ← k.green]
    rw [Δ.greenAt_eq] at n ⊢
    refine (Measure.restrict_eq_self_of_ae_mem ((measure_eq_zero_iff_ae_notMem.1 n).mono fun σ m => ?_)).symm
    rwa [Supplement.mem_unequal (k.ne_zero 0) (k.ne_zero 1), f, g]
  have : (Δ.gauss V y s).support ⊆ closure {q | Δ.Exact Z (V.var ()) (V.old z) q} := by
    refine support_gauss_subset Δ V y p isClosed_closure (closure_mono (fun r m => ?_)
      (((countable_range fun n : ℤ => Real.exp (n * ℓ) * (z.depthAt y).toReal).dense_compl ℝ).open_subset_closure_inter isOpen_Ioi p))
    refine (Δ.ae_gauss V m.1).mono fun q e => subset_closure fun a k => ?_
    have u : unequal D (a 0) (a 1) = univ := eq_univ_of_forall fun σ => k.mem_unequal.2 fun f => by
      change (S.move σ (V.old z)).depthAt q = V.t q at f
      obtain ⟨n, i⟩ := l.exists_int σ
      exact m.2 ⟨n, by simpa [depthAt_eq_depthAt_comap, e, expo, i, Real.exp_nonneg, m.1.out.le] using congrArg ENNReal.toReal f⟩
    simpa [u, Δ.greenAt_eq] using k.green 0 1
  have n := Δ.ae_not_eqAt V (y := y) ((Vars.hasMass_t.min_const p).isPot) (fun _ _ => min_le_right ..) z
  rw [Δ.zeros_min_t p] at n
  filter_upwards [n, Measure.support_mem_ae_of_regular] with q n m using exact_of_closure h l (this m) n

theorem PreDisc.Obeys.ae_sheet (h : Δ.Obeys Z) (t : Z.image (inertia D) = ⊤) (V : Vars c d Unit) (y : Pt B) [y.IsAnchored] {z : Point c}
    (o : z.depthAt y = 1) : ∀ᵐ p ∂Δ.gauss V y 1, ∃ γ ∈ inertia D, Δ.greenAt (V.var ()) (V.old z) p = (Z.measure 1 1).map (γ * ·) := by
  filter_upwards [h.ae_exact V y one_pos z, Δ.ae_gauss V one_pos] with p k e
  have d : ∀ i, ((![V.var (), V.old z] i).map p.hom).depth = 1 := Fin.forall_fin_two.2 ⟨e.2.trans (by simp), (depthAt_eq_depthAt_comap V z p).trans (e.1 ▸ o)⟩
  obtain ⟨a, q, f⟩ := h.exists_eq (fun i => (![V.var (), V.old z] i).map p.hom) (j := 1) (q := 1) (fun i => by simp only [d]; simp)
    (fun i => by simp only [d]; simp) ((d 1).trans (by simp))
  obtain ⟨g, i⟩ := exists_unit' (a := 1) (b := a 0) (by rw [q.norm_eq, d]; simp)
  obtain ⟨γ, m, r⟩ := Z.mem_image.1 (t.ge (Subgroup.mem_top g⁻¹))
  obtain ⟨g', m', j⟩ := rep_one_iff.1 (mul_inv_cancel γ ▸ (rep_u Z γ).mul (Rep.inv ⟨_, r, rfl⟩))
  replace j : a 0 = 1 * (Z.u γ)⁻¹ * g'.1 := by rw [← j]; simp [i, mem_inertia.1 m]
  have : Z.measure (a 0) 1 = Z.measure (1 * (Z.u γ)⁻¹) 1 := congrArg (haar D).withDensity (funext fun _ => j ▸ newton_mul_mem_left m' ..)
  exact ⟨γ, m, by rw [k a q, f, this, Z.measure_move_left, discExp_eq_one_iff_pos_eq_zero.2 (mem_inertia.1 m)]; simp⟩

end QuaternionForms
