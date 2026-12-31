import Gln.GaussianModel.Foundations.SlidingFunctions.Box.Defs
import Gln.GaussianModel.Foundations.SlidingFunctions.FunctionSpace.Constructions
import Gln.GaussianModel.Foundations.SlidingFunctions.Systems.Levels

noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real Matrix
variable {ℓ : ℕ} [Fact ℓ.Prime] {Z : Flow} {M : Coefs ℓ} (γ : Z →ₜ* GalQ)

namespace Box

theorem s_pos (M : Coefs ℓ) : 0 < M.s := by
  have := M.independent.fintype_card_le_finrank
  simp at this; omega

theorem dvd_of_mem_level {n g} (h : g ∈ M.level n) (i j) : (ℓ : ℤ_[ℓ]) ^ n ∣ (M.act g - 1) i j := by
  have : (PadicInt.toZModPow n).mapMatrix (M.act g - 1) = 0 := by rw [map_sub, map_one, sub_eq_zero]; exact h
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow]
  exact congrFun₂ this i j

theorem map_real (t) : γ (Z.real t) = 1 := by
  simpa using TotallyDisconnectedSpace.eq_of_continuous _ ((map_continuous γ).comp Z.continuous_real) t 0

theorem isClopen_coset (M : Coefs ℓ) (n σ) : IsClopen {ζ | σ * γ ζ ∈ M.level n} :=
  IsClopen.preimage (s := (M.level n : Set GalQ)) ⟨Subgroup.isClosed_of_isOpen _ (M.isOpen_level n), M.isOpen_level n⟩ (by fun_prop)

theorem index_pos (M : Coefs ℓ) (n) : 0 < (M.level n).index :=
  have := Subgroup.quotient_finite_of_isOpen _ (M.isOpen_level n)
  Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite

variable {γ} in
theorem volume_coset (h : Function.Surjective γ) (M : Coefs ℓ) (n σ) {I : Set ℝ} (m : MeasurableSet I) :
    volume.real {ζ | Z.pos ζ ∈ I ∧ σ⁻¹ * γ ζ ∈ M.level n} = volume.real I / (M.level n).index := by
  have := Subgroup.quotient_finite_of_isOpen _ (M.isOpen_level n)
  have := Fintype.ofFinite (GalQ ⧸ M.level n)
  let S (σ) := {ζ | Z.pos ζ ∈ I ∧ σ⁻¹ * γ ζ ∈ M.level n}
  have e (τ) : volume (S τ) = volume (S σ) := by
    obtain ⟨u, e⟩ := h (τ * σ⁻¹)
    have : γ (Z.phase u) = τ * σ⁻¹ := by simp [Z.phase_apply, map_real, e]
    rw [← measure_preimage_mul _ (Z.phase u)]; simp [S, Z.pos_mul, this, mul_assoc]
  have u : Z.pos ⁻¹' I = ⋃ q : GalQ ⧸ M.level n, S q.out := by ext; simp [S, ← QuotientGroup.eq]
  have := Z.volume_preimage_pos m
  rw [u, measure_iUnion (f := fun q : GalQ ⧸ M.level n => S q.out) (fun q q' d => disjoint_left.2 (by simp only [S, ← QuotientGroup.eq, QuotientGroup.out_eq']; grind))
    fun _ => (Z.measurable_pos m).inter (isClopen_coset γ M n _).2.measurableSet] at this
  have p := index_pos M n
  rw [eq_div_iff (by positivity)]
  simp [Measure.real, ← this, e, Subgroup.index, mul_comm]; rfl

end Box

instance Frame.nonempty (M : Coefs ℓ) : Nonempty (Frame M) := by
  let f (σ) (j) : ℚ_[ℓ] := M.form 0 σ j
  have sp : ⊤ ≤ Submodule.span ℚ_[ℓ] (range f) := by
    by_contra h
    obtain ⟨φ, n, k⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_of_le_not_ge le_top h)
    obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ_[ℓ]) fun i => φ fun j => if i = j then 1 else 0
    choose x hx using hd
    replace hx (i) : (x i : ℚ_[ℓ]) = d.1 * φ fun j => if i = j then 1 else 0 := hx i
    have := M.faithful x fun σ => PadicInt.ext <| by
      have : φ (f σ) = 0 := k (Submodule.subset_span ⟨σ, rfl⟩)
      rw [φ.pi_apply_eq_sum_univ] at this
      simpa [dotProduct, PadicInt.coe_sum, hx, mul_left_comm _ (d.1 : ℚ_[ℓ]), ← Finset.mul_sum, f, Coefs.form] using this
    refine n (LinearMap.ext fun y => (φ.pi_apply_eq_sum_univ y).trans (Finset.sum_eq_zero fun i _ => ?_))
    simp [show (φ fun j => if i = j then 1 else 0) = 0 by simpa [this] using hx i]
  let b := Module.Basis.ofSpan sp
  let b' := b.reindex (b.indexEquiv (Pi.basisFun _ _))
  choose σ hσ using show ∀ i, b' i ∈ range f from fun i => Module.Basis.ofSpan_subset sp ⟨_, (b.reindex_apply _ i).symm⟩
  let A : Matrix (Fin M.s) (Fin M.s) ℤ_[ℓ] := .of fun i => M.form 0 (σ i)
  have d : A.det ≠ 0 := fun e => by
    have : IsUnit (PadicInt.Coe.ringHom.mapMatrix A) := linearIndependent_rows_iff_isUnit.1 (by
      convert b'.linearIndependent; exact funext hσ)
    rw [isUnit_iff_isUnit_det, ← RingHom.map_det, e] at this; simp at this
  refine ⟨σ, A.det.valuation + 1, linearIndependent_rows_of_det_ne_zero d, fun i g h => ?_⟩
  have k : ℓ * A.det ∣ (ℓ : ℤ_[ℓ]) ^ (A.det.valuation + 1) := by
    rw [pow_succ']; gcongr; nth_rw 1 [PadicInt.unitCoeff_spec d]; simp
  choose E hE using fun i j => k.trans (Box.dvd_of_mem_level h i j)
  have : M.act g = 1 + (ℓ : ℤ_[ℓ]) • (of E * A.adjugate) * A := by
    rw [← sub_eq_iff_eq_add', smul_mul, mul_assoc, adjugate_mul]; ext1 i j; rw [hE]; simp [mul_assoc]
  refine ⟨M.form 0 (σ i) ᵥ* (of E * A.adjugate), ?_⟩
  rw [Coefs.form, map_mul, ← vecMul_vecMul, this, vecMul_add, vecMul_one, ← vecMul_vecMul _ _ A, vecMul_eq_sum _ A, vecMul_smul]; rfl

namespace Frame
open Box
variable (B : Frame M)

def cell (i : Fin M.s) : Set Z := {ζ | Z.pos ζ ∈ Ioo 0 (1 / 2) ∧ (B.σ i)⁻¹ * γ ζ ∈ M.level B.a}

def top : ℝ := 2 * (M.level B.a).index

theorem one_le_top : 1 ≤ B.top := by unfold top; have := index_pos M B.a; norm_cast; omega

theorem top_pos : 0 < B.top := one_pos.trans_le B.one_le_top

theorem measurableSet_cell (i) : MeasurableSet (B.cell γ i) :=
  (Z.measurable_pos measurableSet_Ioo).inter (isClopen_coset γ M _ _).2.measurableSet

theorem eq_of_mem {i j g} (h : (B.σ i)⁻¹ * g ∈ M.level B.a) (k : (B.σ j)⁻¹ * g ∈ M.level B.a) : i = j := by
  obtain ⟨e, h⟩ := B.near i _ (mul_mem h (inv_mem k))
  by_contra n
  have := Fintype.linearIndependent_iffₛ.1 B.independent (Pi.single j 1) (fun a => Pi.single (M := fun _ => ℤ_[ℓ]) i 1 a + ℓ * e a)
    (by simpa [add_smul, Finset.sum_add_distrib, mul_assoc, Pi.single_apply] using h) j
  exact PadicInt.irreducible_p.not_isUnit (.of_mul_eq_one (e j) (by simpa [n] using this.symm))

theorem strength_eq : B.strength γ = (⋃ i, B.cell γ i).indicator fun _ => B.top := by
  classical
  ext; simp [strength, indicator_apply, cell, top]

theorem indicator_strength (i) : (B.cell γ i).indicator (B.strength γ) = (B.cell γ i).indicator fun _ => B.top := by
  rw [strength_eq, indicator_indicator, inter_eq_left.2 (subset_iUnion ..)]

@[fun_prop] theorem measurable_strength : Measurable (B.strength γ) :=
  B.strength_eq γ ▸ measurable_const.indicator (.iUnion (B.measurableSet_cell γ))

theorem strength_nonneg (γ : Z → GalQ) (ζ) : 0 ≤ B.strength γ ζ := by unfold strength; positivity

theorem strength_le (γ : Z → GalQ) (ζ) : B.strength γ ζ ≤ B.top := by unfold strength; split_ifs; exacts [le_rfl, B.top_pos.le]

variable {B γ} in
theorem mem_cell {ζ} (h : B.strength γ ζ ≠ 0) : ∃ i, ζ ∈ B.cell γ i := by
  rw [strength_eq] at h; exact mem_iUnion.1 (mem_of_indicator_ne_zero h)

variable {B γ} in
theorem pos_mem {ζ} (h : B.strength γ ζ ≠ 0) : Z.pos ζ ∈ Ioo 0 (1 / 2) := (mem_cell h).elim fun _ => And.left

theorem strength_mul {ζ u} (h : γ u ∈ M.level B.a) (p : Z.pos (ζ * u) ∈ Ioo 0 (1 / 2) ↔ Z.pos ζ ∈ Ioo 0 (1 / 2)) :
    B.strength γ (ζ * u) = B.strength γ ζ := by
  unfold strength; congr 1; rw [p, map_mul]; simp only [← mul_assoc, mul_mem_cancel_right h]

theorem ae_cell : ∀ᵐ ζ, ∀ᶠ ζ' in 𝓝 ζ, ∀ i, ζ' ∈ B.cell γ i ↔ ζ ∈ B.cell γ i := by
  filter_upwards [Z.measurePreserving_pos.quasiMeasurePreserving.ae ((volume.ae_ne 0).and (volume.ae_ne (1 / 2)))] with ζ h
  have (x) (h : Z.pos ζ ≠ x) : ∀ᶠ ζ' in 𝓝 ζ, |Z.pos ζ' - Z.pos ζ| < |Z.pos ζ - x| :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa [sub_eq_zero])
  refine eventually_all.2 fun i => ?_
  have o := isClopen_coset γ M B.a (B.σ i)⁻¹
  filter_upwards [this _ h.1, this _ h.2, eventually_imp_distrib_left.2 (o.2.eventually_mem (x := ζ)),
    eventually_imp_distrib_left.2 (o.compl.2.eventually_mem (x := ζ))] with ζ' a b c d
  refine and_congr ?_ ⟨not_imp_not.1 d, c⟩
  simp only [mem_Ioo, lt_abs, abs_lt] at a b ⊢; clear * - a b; grind

theorem ae_continuousAt_cell (i) : ∀ᵐ ζ, ContinuousAt ((B.cell γ i).indicator (B.strength γ)) ζ := by
  classical
  exact (B.ae_cell γ).mono fun ζ h => tendsto_nhds_of_eventually_eq (h.mono fun _ h => by rw [indicator_strength]; simp [indicator_apply, h])

theorem ae_strength : ∀ᵐ ζ, ∀ᶠ ζ' in 𝓝 ζ, B.strength γ ζ' = B.strength γ ζ := by
  classical
  exact (B.ae_cell γ).mono fun ζ h => h.mono fun _ h => by simp [strength_eq, indicator_apply, h]

theorem ae_continuousAt_strength : ∀ᵐ ζ, ContinuousAt (B.strength γ) ζ := (B.ae_strength γ).mono fun _ => tendsto_nhds_of_eventually_eq

variable {γ} in
theorem integral_cell (h : Function.Surjective γ) (i) : ∫ ζ, (B.cell γ i).indicator (B.strength γ) ζ = 1 := by
  have := index_pos M B.a
  rw [indicator_strength, integral_indicator_const _ (B.measurableSet_cell γ i), cell, volume_coset h _ _ _ measurableSet_Ioo]
  simp [top]; field_simp

theorem sum_cell (ζ) : ∑ i, (B.cell γ i).indicator (B.strength γ) ζ = B.strength γ ζ := by
  by_cases h : B.strength γ ζ = 0
  · exact h ▸ Finset.sum_eq_zero fun _ _ => by simp [h]
  obtain ⟨i, m⟩ := mem_cell h
  rw [Fintype.sum_eq_single i fun j n => indicator_of_notMem (fun k => n (B.eq_of_mem k.2 m.2)) _, indicator_of_mem m]

variable {γ} in
theorem integral_strength (h : Function.Surjective γ) : ∫ ζ, B.strength γ ζ = M.s := by
  rw [← funext (B.sum_cell γ), integral_finsetSum _ fun i _ => integrable_of_integral_eq_one (B.integral_cell h i)]
  simp [B.integral_cell h]

@[simps! -fullyApplied] def style : Style M Z := .ofStrength (B.strength γ) 0 (by fun_prop) (B.strength_nonneg γ)
  ⟨B.top, fun ζ => ⟨B.strength_le γ ζ, fun h => by grind [pos_mem h, B.one_le_top]⟩⟩

variable {B γ} in
theorem fits {A : Style M Z} {n} (e : A.strength = B.strength γ) (p : 0 < n) : A.Fits B.top n := by
  have : 1 ≤ (n : ℝ) ^ (1 / 20 : ℝ) := one_le_rpow (mod_cast p) (by norm_num)
  refine ⟨e ▸ B.strength_le γ, fun h => ?_, {0}, by simpa using B.one_le_top, fun ζ h => ⟨0, by simp, ?_⟩⟩ <;>
    grind [pos_mem (e ▸ h), unitBand]

theorem fits_style {n} (p : 0 < n) : (B.style γ).Fits B.top n := fits rfl p

end GaussianFoundations.SlidingFunctions.Frame
