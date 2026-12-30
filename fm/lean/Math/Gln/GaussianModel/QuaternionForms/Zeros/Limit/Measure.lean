import Gln.GaussianModel.QuaternionForms.Zeros.Limit.MonicApproximation
import Gln.GaussianModel.QuaternionForms.Zeros.Limit.WeakLimits

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace Variety
open Zeros

variable {E B B' R R' ι ι' κ : Type} [VField E] [NRing B] [NRing B'] [NRing R] [NRing R'] [Fintype ι] [Fintype ι'] [Fintype κ]
  {Z : Variety B R ι} {y : Pt B} {K : Set (Pt B)} {i : ι} {n n' s s' : ι → ℝ≥0} {m m' c : ℝ≥0} {ψ ψ' : ι → Pt R → ℝ≥0∞} {u f g : Pt R → ℝ≥0∞}

theorem _root_.QuaternionForms.Zeros.integral_basic {p : Pt R → ℝ} (b : IsBasicPotential p) (μ : Measure (Pt R)) : ∫ x, p x ∂μ = (∫⁻ x, .ofReal (p x) ∂μ).toReal :=
  integral_eq_lintegral_of_nonneg_ae (.of_forall b.nonneg) b.continuous.aestronglyMeasurable

theorem _root_.QuaternionForms.Zeros.ext_isPot {μ ν : Measure (Pt R)} (_ : μ.Regular) (_ : ν.Regular) (h : ∀ u, IsPot univ u → ∫⁻ x, u x ∂μ = ∫⁻ x, u x ∂ν) :
    μ = ν := Pt.measure_ext fun _ b => by rw [integral_basic b, integral_basic b, h _ b.isContinuousPotential₂.isPot]

instance finite_zeros : IsFiniteMeasure (Z.zeros y ψ) := inferInstance

theorem zeros_congr (e : ∀ i, EqOn (ψ i) (ψ' i) (Z.space y)) : Z.zeros y ψ = Z.zeros y ψ' := by
  have : Z.pairing y ψ = Z.pairing y ψ' := by
    have e i x (m : x ∈ Z.space y) := e i m
    ext; simp +contextual only [pairing, e]
  unfold zeros; rw [this]

variable [anch : y.IsAnchored]

theorem exists_zeros (h : ∀ i, Z.Proper y i (n i) (ψ i)) :
    ∃ μ : Measure (Pt R), μ.Regular ∧ ∀ u, IsPot (Z.space y) u → ∫⁻ x, u x ∂μ = Z.pairing y ψ u := by
  choose A δ pos deep using fun i => exists_approx_depth anch.out (h i)
  have t := tendsto_finsetProd .univ fun i _ => (A i).tendsto
  obtain ⟨ν, r, mass, null, lim⟩ := exists_cluster (Approx.measure_univ A) t
  have closed {C} (c : IsClosed C) (h : ∀ k, ∀ᵐ x ∂Z.common y fun i => (A i).a k, x ∈ C) : ∀ᵐ x ∂ν, x ∈ C :=
    null _ c.isOpen_compl (.of_forall fun k => Measure.ae_smul_measure (h k) _)
  have mem : ∀ᵐ x ∂ν, x ∈ Z.space y := by
    filter_upwards [closed (isClosed_eq (Pt.continuous_comap Z.alg) continuous_const) fun k => (isCommon_common fun i => (A i).monic k).comap,
      ae_all_iff.2 fun i => closed (isClosed_le continuous_const (Z.continuous_depth i)) fun k =>
        deep i y rfl _ _ k (fun i => (A i).monic k) rfl] with x a b
    exact ⟨a, fun i => (ENNReal.coe_pos.2 (pos i)).trans_le (b i)⟩
  have sup {u} (p : IsPot (Z.space y) u) := iSup_eq_of_tendsto (Approx.monotone A p) (Approx.tendsto_pairing A p)
  have cont {p} (c : IsContinuousPotential (Z.space y) p) : ∫⁻ x, .ofReal (p x) ∂ν = Z.pairing y ψ fun x => .ofReal (p x) := by
    obtain ⟨w, k, -, -, e⟩ := c.exists_continuous
    have q {μ : Measure (Pt R)} (m : ∀ᵐ x ∂μ, x ∈ Z.space y) : ∫⁻ x, .ofReal (p x) ∂μ = ∫⁻ x, .ofReal (w x) ∂μ :=
      lintegral_congr_ae (m.mono fun x s => congrArg _ (e s))
    exact (q mem).trans (lim w _ k ((Approx.tendsto_pairing A c.isPot).congr fun k => q (Approx.ae_mem A k)))
  refine ⟨ν, r, fun u p => ?_⟩
  obtain ⟨w, c, e⟩ := p 1 one_pos
  replace e : Rises (Z.space y) (fun k x => .ofReal (w k x)) fun x => u x + .ofReal 1 := fun x m => (e x m).imp_left ENNReal.ofReal_mono.comp
  have q {μ : Measure (Pt R)} (m : ∀ᵐ x ∂μ, x ∈ Z.space y) := e.lintegral m fun k => (c k).isPot.aemeasurable m
  have := tendsto_atTop_iSup (Approx.monotone A (p.add (.const (.ofReal 1))))
  rw [iSup_congr fun k => q (Approx.ae_mem A k), iSup_comm, iSup_congr fun k => (sup (c k).isPot).trans (cont (c k)).symm, ← q mem] at this
  simp only [lintegral_add_right _ measurable_const, ENNReal.ofReal_one, lintegral_one, mass, Approx.measure_univ] at this
  exact (ENNReal.add_left_inj ENNReal.coe_ne_top).1 (tendsto_nhds_unique this ((Approx.tendsto_pairing A p).add (ENNReal.tendsto_coe.2 t)))

theorem lintegral_zeros (h : ∀ i, Z.Proper y i (n i) (ψ i)) (p : IsPot (Z.space y) u) : ∫⁻ x, u x ∂Z.zeros y ψ = Z.pairing y ψ u := by
  simpa only [zeros, exists_zeros h, dite_true] using (exists_zeros h).choose_spec.2 u p

theorem ae_mem_space : ∀ᵐ x ∂Z.zeros y ψ, x ∈ Z.space y := by
  unfold zeros; split_ifs with h
  swap; simp
  refine (lintegral_indicator_one (Z.measurableSet_space y).compl).symm.trans ?_
  rw [h.choose_spec.2 _ ((IsPot.const 0).congr fun x m => by simp [m])]
  simp only [pairing, ENNReal.iSup_eq_zero, lintegral_indicator_one (Z.measurableSet_space y).compl]
  exact fun a c k => mul_eq_zero_of_right _ (ae_mem_space_common fun i => (k i).1.choose_spec)

theorem Approx.tendsto_zeros (A : ∀ i, Z.Approx {y} i (n' i) (ψ i)) (h : ∀ i, Z.Proper y i (n i) (ψ i)) (p : IsPot (Z.space y) u) :
    Tendsto (fun k => ∫⁻ x, u x ∂measure A k) atTop (𝓝 (∫⁻ x, u x ∂Z.zeros y ψ)) := lintegral_zeros h p ▸ tendsto_pairing A p

theorem Approx.iSup_eq (A : ∀ i, Z.Approx {y} i (n' i) (ψ i)) (h : ∀ i, Z.Proper y i (n i) (ψ i)) (p : IsPot (Z.space y) u) :
    ⨆ k, ∫⁻ x, u x ∂measure A k = ∫⁻ x, u x ∂Z.zeros y ψ := iSup_eq_of_tendsto (monotone A p) (tendsto_zeros A h p)

theorem Approx.zeros_null (A : ∀ i, Z.Approx {y} i (n' i) (ψ i)) (h : ∀ i, Z.Proper y i (n i) (ψ i)) {U} (o : IsOpen U)
    (z : ∀ᶠ k in atTop, measure A k U = 0) : Z.zeros y ψ U = 0 := by
  obtain ⟨ν, r, -, null, lim⟩ := exists_cluster (measure_univ A) (tendsto_finsetProd .univ fun i _ => (A i).tendsto)
  obtain rfl : ν = Z.zeros y ψ := Pt.measure_ext fun p b => by
    rw [integral_basic b, integral_basic b, lim p _ b.continuous (tendsto_zeros A h b.isContinuousPotential₂.isPot)]
  exact null U o z

theorem zeros_univ (h : ∀ i, Z.Proper y i (n i) (ψ i)) : Z.zeros y ψ univ = (∏ i, n i : ℝ≥0) := by
  have A i := (exists_approx (h i)).some
  refine tendsto_nhds_unique ?_ (ENNReal.tendsto_coe.2 (tendsto_finsetProd .univ fun i _ => (A i).tendsto))
  simpa only [lintegral_one, Approx.measure_univ] using Approx.tendsto_zeros A h (.const 1)

theorem zeros_eq_common (h : ∀ i, Z.Proper y i (n i) (ψ i)) {a : ι → R} (k : ∀ i, Z.Monic {y} i (n' i) (a i))
    (e : ∀ i, ∀ x ∈ Z.space y, x.len (a i) = ψ i x) : Z.zeros y ψ = Z.common y a := by
  let A i : Z.Approx {y} i (n' i) (ψ i) := ⟨fun _ => a i, fun _ => 1, _, fun _ => k i, by simp, Rises.const.congr fun x m => by simp [e i x m]⟩
  exact ext_isPot inferInstance inferInstance fun u p => by simp [← Approx.iSup_eq A h (p.mono (subset_univ _)), Approx.measure, A]

theorem lintegral_zeros_mono (h : ∀ i, Z.Proper y i (n i) (ψ i)) (k : ∀ i, Z.Proper y i (n' i) (ψ' i))
    (l : ∀ i, ∀ x ∈ Z.space y, ψ i x ≤ ψ' i x) (p : IsPot (Z.space y) u) : ∫⁻ x, u x ∂Z.zeros y ψ ≤ ∫⁻ x, u x ∂Z.zeros y ψ' := by
  rw [lintegral_zeros h p, lintegral_zeros k p]
  exact iSup₂_mono fun a c => iSup_const_mono fun q i => ⟨(q i).1, fun x m => ((q i).2 x m).trans (l i x m)⟩

theorem zeros_mul (h : ∀ i, Z.Proper y i (n i) (ψ i)) (p : ∀ i, 0 < s i) :
    Z.zeros y (fun i x => s i * ψ i x) = (∏ i, s i) • Z.zeros y ψ := by
  have A i := (exists_approx (h i)).some
  let A' i : Z.Approx {y} i (s i * n i) fun x => s i * ψ i x := ⟨_, fun k => s i * (A i).c k, _, (A i).monic,
    by simpa only [mul_assoc] using (A i).tendsto.const_mul (s i), by simpa only [mul_assoc, ENNReal.coe_mul] using (A i).rises.const_mul (s i)⟩
  refine ext_isPot inferInstance inferInstance fun u q => ?_
  replace q := q.mono (subset_univ (Z.space y))
  rw [lintegral_smul_measure, ← Approx.iSup_eq A h q, ← Approx.iSup_eq A' (fun i => (h i).const_mul (p i)) q, ENNReal.smul_iSup]
  simp only [Approx.measure, A', lintegral_smul_measure, Finset.prod_mul_distrib, mul_smul]

theorem ext_proper (i) {μ ν : Measure (Pt R)} (a : μ.Regular) (b : ν.Regular) (p : ∀ᵐ x ∂μ, x ∈ Z.space y) (q : ∀ᵐ x ∂ν, x ∈ Z.space y)
    (h : ∀ m f, Z.Proper y i m f → ∫⁻ x, f x ∂μ = ∫⁻ x, f x ∂ν) : μ = ν := by
  have main {u} (k : IsPot (Z.space y) u) : ∫⁻ x, u x ∂μ + μ univ = ∫⁻ x, u x ∂ν + ν univ := by
    have o (j : ℕ) := isProper_min_add (t := Z.depth i) (n := j + 1) (by positivity) one_pos k
    have e {μ : Measure (Pt R)} (p : ∀ᵐ x ∂μ, x ∈ Z.space y) := (Z.rises_min_depth y i 1 u).lintegral p fun j => (o j).isPot.aemeasurable p
    simpa [lintegral_add_right] using (e p).trans ((iSup_congr fun j => h _ _ (o j)).trans (e q).symm)
  have : μ univ = ν univ := by simpa using main (.const 0)
  exact ext_isPot a b fun u k => (ENNReal.add_left_inj (measure_ne_top ν univ)).1 (this ▸ main (k.mono (subset_univ _)))

section
variable [DecidableEq ι]

omit anch in
theorem proper_update (h : ∀ j ≠ i, Z.Proper y j (n j) (ψ j)) (p : Z.Proper y i m f) (j) : Z.Proper y j (update n i m j) (update ψ i f j) := by
  obtain rfl | q := eq_or_ne j i <;> simp [*]

theorem reciprocity (h : ∀ j ≠ i, Z.Proper y j (n j) (ψ j)) (p : Z.Proper y i m f) (q : Z.Proper y i m' g) :
    ∫⁻ x, f x ∂Z.zeros y (update ψ i g) = ∫⁻ x, g x ∂Z.zeros y (update ψ i f) := by
  have main {m m' f g} (p : Z.Proper y i m f) (q : Z.Proper y i m' g) : ∫⁻ x, f x ∂Z.zeros y (update ψ i g) ≤ ∫⁻ x, g x ∂Z.zeros y (update ψ i f) := by
    rw [lintegral_zeros (proper_update h q) p.isPot, lintegral_zeros (proper_update h p) q.isPot]
    obtain rfl : ‹DecidableEq ι› = fun _ _ => Classical.propDecidable _ := Subsingleton.elim ..
    classical simpa [pairing_system] using System.pairing_le_update (ψ := update ψ i g) (exists_approx p).some.tends
  exact (main p q).antisymm (main q p)

theorem zeros_add (h : ∀ j ≠ i, Z.Proper y j (n j) (ψ j)) (p : Z.Proper y i m f) (q : Z.Proper y i m' g) :
    Z.zeros y (update ψ i fun x => f x + g x) = Z.zeros y (update ψ i f) + Z.zeros y (update ψ i g) :=
  ext_proper i inferInstance regular_add ae_mem_space (ae_add_measure_iff.2 ⟨ae_mem_space, ae_mem_space⟩) fun _ _ k => by
    rw [lintegral_add_measure, reciprocity h k p, reciprocity h k q, reciprocity h k (p.add q), lintegral_add_left' (p.isPot.aemeasurable ae_mem_space)]

theorem zeros_const_mul (h : ∀ j ≠ i, Z.Proper y j (n j) (ψ j)) (p : Z.Proper y i m f) (q : 0 < c) :
    Z.zeros y (update ψ i fun x => c * f x) = c • Z.zeros y (update ψ i f) :=
  ext_proper i inferInstance inferInstance ae_mem_space (Measure.ae_smul_measure ae_mem_space _) fun _ _ k => by
    rw [lintegral_smul_measure, reciprocity h k p, reciprocity h k (p.const_mul q), lintegral_const_mul' _ _ ENNReal.coe_ne_top]; rfl

end

variable [Unique ι] [VComplete E] {ν : Measure (Pt R)} {a b : R} {φ : B →ᵣ 𝒪 E} {γ : Type*} [MulAction 𝔖 γ] [Nominal γ] {z : γ}

variable (z) in
theorem Monic.exists_length (h : Z.Monic {y} default m a) (e : φ.pt = y) (p : b ⫫ Z.act) :
    ∃ g : 𝔖, g • a ⫫ z ∧ ∫⁻ x, x.len b ∂Z.common y (fun _ => a) = Z.length φ {b, g • a} := by
  obtain ⟨g, k⟩ := exists_apart_copy a (z, b, Z.act)
  simp only [apart_prod] at k
  have h' : Z.Monic {y} default m (g • a) :=
    let ⟨ξ, ϖ, c, p, l, e⟩ := h; ⟨g • ξ, g • ϖ, g • c, p.smul g, by simpa using l, by simp [e]⟩
  refine ⟨g, k.1, ?_⟩
  rw [← common_smul (n := fun _ => m) (Unique.forall_iff.2 h) fun _ => g,
    lintegral_len_common (n := fun _ => m) (Unique.forall_iff.2 h') Subsingleton.pairwise (fun _ => k.2.2) (fun _ => k.2.1.symm) p e, range_const]

theorem lintegral_len_zeros_le (h : Z.Proper y default m f) (e : φ.pt = y) (s : ∀ᵐ x ∂ν, x ∈ Z.space y) (p : b ⫫ Z.act)
    (l : ∀ a, a ⫫ z → Z.length φ {b, a} ≤ ∫⁻ x, x.len a ∂ν) : ∫⁻ x, x.len b ∂Z.zeros y (fun _ => f) ≤ ∫⁻ x, f x ∂ν := by
  have h' : ∀ i, Z.Proper y i m f := Unique.forall_iff.2 h
  have A i := (exists_approx (h' i)).some
  refine (Approx.iSup_eq A h' (.len b)).ge.trans (iSup_le fun k => ?_)
  obtain ⟨g, q, r⟩ := ((A default).monic k).exists_length z e p
  grw [Approx.measure, lintegral_smul_measure, Fintype.prod_unique, eq_const_of_unique fun i => (A i).a k, const_def.symm, r, l _ q, ENNReal.smul_def,
    smul_eq_mul, lintegral_const_mul_le]
  exact lintegral_mono_ae (s.mono fun x m => by simpa using (A default).rises.le k m)

theorem le_lintegral_len_zeros (h : Z.Proper y default m f) (e : φ.pt = y) (s : ∀ᵐ x ∂ν, x ∈ Z.space y) (p : b ⫫ Z.act)
    (l : ∀ a, a ⫫ z → ∫⁻ x, x.len a ∂ν ≤ Z.length φ {b, a}) : ∫⁻ x, f x ∂ν ≤ ∫⁻ x, x.len b ∂Z.zeros y fun _ => f := by
  have h' : ∀ i, Z.Proper y i m f := Unique.forall_iff.2 h
  have A i := (exists_approx (h' i)).some
  rw [← Approx.iSup_eq A h' (.len b), (A default).rises.lintegral s (by fun_prop)]
  refine iSup_mono fun k => ?_
  obtain ⟨g, q, r⟩ := ((A default).monic k).exists_length z e p
  grw [Approx.measure, lintegral_smul_measure, Fintype.prod_unique, eq_const_of_unique fun i => (A i).a k, const_def.symm, r, ← l _ q]
  simp [lintegral_const_mul', ENNReal.smul_def]

end Variety
end QuaternionForms
