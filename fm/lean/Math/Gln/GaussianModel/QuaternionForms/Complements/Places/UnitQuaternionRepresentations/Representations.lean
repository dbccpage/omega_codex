import Gln.GaussianModel.QuaternionForms.LocalFactors.NewtonPotentialPoles
import Gln.GaussianModel.QuaternionForms.Cone.InertiaCosets

noncomputable section
namespace QuaternionForms.Text.Spins
open Complex Spin Quaternion MeasureTheory Module Finset

def matrix : S3 →* Matrix (Fin 2) (Fin 2) ℂ where
  toFun q := !![⟨q.1.re, q.1.imI⟩, ⟨q.1.imJ, q.1.imK⟩; ⟨-q.1.imJ, q.1.imK⟩, ⟨q.1.re, -q.1.imI⟩]
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.ext_iff]
  map_mul' p q := by ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.ext_iff] <;> constructor <;> ring

theorem matrix_inv (q : S3) (i j) : matrix q⁻¹ i j = star (matrix q j i) := by
  have : (q⁻¹).1 = star q.1 := by simpa using GaussianFoundations.Lie.S3.inv_eq q
  simp only [matrix, MonoidHom.coe_mk, OneHom.coe_mk, this]
  fin_cases i <;> fin_cases j <;> simp [Complex.ext_iff]

theorem matrix_ofCircle (z : Circle) (i j) : matrix (ofCircle z) i j = if i = j then if i = 1 then z.1⁻¹ else z else 0 := by
  rw [← Circle.coe_inv, Circle.coe_inv_eq_conj]
  fin_cases i <;> fin_cases j <;> simp [matrix, Complex.ext_iff]

variable (n : ℕ)

def power : S3 →* Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ where
  toFun q := .of fun f g => ∏ i, matrix q (f i) (g i)
  map_one' := by ext; simp [Matrix.one_apply, prod_boole, funext_iff]
  map_mul' p q := by ext; simp only [map_mul, Matrix.of_apply, Matrix.mul_apply, Fintype.prod_sum, prod_mul_distrib]

def Tensors : Submodule ℂ (EuclideanSpace ℂ (Fin n → Fin 2)) where
  carrier := {x | ∀ (e : Equiv.Perm (Fin n)) f, x (f ∘ e) = x f}
  zero_mem' := by simp
  add_mem' a b e f := by simp [a e f, b e f]
  smul_mem' _ _ a e f := by simp [a e f]

def spin : Representation ℂ S3 (Tensors n) :=
  .subrepresentation ((Matrix.toLpLinAlgEquiv (R := ℂ) (n := Fin n → Fin 2) 2).toMulEquiv.toMonoidHom.comp (power n)) (Tensors n) fun q x m e f =>
    show ∑ g, (∏ i, matrix q (f (e i)) (g i)) * x g = ∑ g, (∏ i, matrix q (f i) (g i)) * x g from
      (Fintype.sum_equiv (e.symm.arrowCongr (.refl _)) _ _ fun g => congr($(Equiv.prod_comp e fun i => matrix q (f i) (g i)) * $(m e g)).symm).symm

theorem spin_apply (q : S3) (x : Tensors n) (f) : (spin n q x).1 f = ∑ g, (∏ i, matrix q (f i) (g i)) * x.1 g := rfl

theorem unitary_spin : IsUnitaryRep (G := S3) (V := Tensors n) (spin n) := by
  refine ⟨fun q x => ?_, fun x => continuous_induced_rng.2 ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun f => ?_))⟩
  · have : star (power n q) = power n q⁻¹ := by ext; simp [power, matrix_inv]
    exact ContinuousLinearMap.norm_map_of_mem_unitary (Unitary.map_mem (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n → Fin 2))
      (Matrix.mem_unitaryGroup_iff.2 (by rw [this, ← map_mul, mul_inv_cancel, map_one]) : power n q ∈ _)) x.1
  have c (i j) : Continuous (matrix · i j) := by fin_cases i <;> fin_cases j <;> simp [matrix, Complex.mk_eq_add_mul_I] <;> fun_prop
  change Continuous fun q => ∑ g, (∏ i, matrix q (f i) (g i)) * x.1 g
  fun_prop

def count (f : Fin n → Fin 2) : Fin (n + 1) := ⟨#{i | f i = 1}, Nat.lt_succ_of_le ((card_le_univ _).trans (by simp))⟩

theorem count_surjective : Function.Surjective (count n) := fun k => by
  obtain ⟨s, -, e⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := k) (by simpa using k.is_le)
  exact ⟨fun i => if i ∈ s then 1 else 0, Fin.ext (by simpa [count])⟩

theorem exists_perm {f g : Fin n → Fin 2} (h : count n f = count n g) : ∃ e : Equiv.Perm (Fin n), g ∘ e = f := by
  have one : Fintype.card {i // f i = 1} = Fintype.card {i // g i = 1} := by simpa [Fintype.card_subtype] using! congrArg Fin.val h
  refine ⟨.ofFiberEquiv fun c => Fintype.equivOfCardEq ?_, funext (Equiv.ofFiberEquiv_map (f := f) (g := g) _)⟩
  revert c
  exact Fin.forall_fin_two.2 ⟨by simp only [show ∀ c : Fin 2, c = 0 ↔ ¬c = 1 by decide, Fintype.card_subtype_compl, one], one⟩

def coordinates : (Fin (n + 1) → ℂ) ≃ₗ[ℂ] Tensors n := .ofBijective
  ⟨⟨fun c => ⟨.toLp 2 (c ∘ count n), fun e f => congrArg c (Fin.ext (by simp only [count]; exact card_equiv e (by simp)))⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  ⟨fun _ _ e => (count_surjective n).injective_comp_right (congrArg (·.1.1) e), fun x => ⟨fun k => x.1 (Function.surjInv (count_surjective n) k), by
    ext f
    obtain ⟨e, h⟩ := exists_perm n (Function.surjInv_eq (count_surjective n) (count n f))
    exact (congrArg x.1 h.symm).trans (x.2 e f)⟩⟩

def weights : Basis (Fin (n + 1)) ℂ (Tensors n) := (Pi.basisFun ℂ _).map (coordinates n)

theorem finrank_spin : finrank ℂ (Tensors n) = n + 1 := by simpa using finrank_eq_card_basis (weights n)

theorem spin_weights (z : Circle) (k) : spin n (ofCircle z) (weights n k) = z.1 ^ (n - 2 * k.1 : ℤ) • weights n k := by
  have w (f) : (weights n k).1 f = if count n f = k then 1 else 0 := by rw [← Pi.single_apply, ← Pi.basisFun_apply ℂ]; rfl
  ext f
  simp only [spin_apply, matrix_ofCircle, Fintype.prod_ite_zero, ← funext_iff, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  change _ = _ * (weights n k).1 f
  rw [w]; split_ifs with h
  · have := card_filter_add_card_filter_not (s := univ) (f · = 1)
    rw [prod_ite, prod_const, prod_const, inv_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ z.coe_ne_zero, ← h]
    congr 2; simp only [count, card_univ, Fintype.card_fin] at this ⊢; omega
  · simp

theorem trace_diagonal {V ι : Type} [AddCommGroup V] [Module ℂ V] [Fintype ι] (b : Basis ι ℂ V) {T : V →ₗ[ℂ] V} {c : ι → ℂ} (e : ∀ i, T (b i) = c i • b i) :
    T.trace ℂ V = ∑ i, c i := by
  classical simp [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace, LinearMap.toMatrix_apply, e]

theorem trace_spin (q : S3) : (spin n q).trace ℂ _ = spinChar n q := by
  have re : (ofCircle (.exp q.1.re.arccos)).1.re = q.1.re := by simp [Real.cos_arccos (abs_le.1 (abs_re_le q)).1 (abs_le.1 (abs_re_le q)).2]
  generalize Circle.exp _ = z at re
  obtain ⟨g, e⟩ := GaussianFoundations.Lie.S3.conj_of_re re
  rw [show spinChar n q = spinChar n (ofCircle z) by simp only [spinChar, re], spinChar_ofCircle, sum_range, ← trace_diagonal (weights n) (spin_weights n z), ← e]
  exact (spin n).char_conj _ g

variable {G K V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {π : Representation ℂ G V} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

omit [IsTopologicalGroup G] [FiniteDimensional ℂ V] in
theorem unitary_sub (u : IsUnitaryRep π) {U s} : IsUnitaryRep (π.subrepresentation U s) := ⟨fun _ _ => u.norm _ _, fun x => (u.continuous x).subtype_mk _⟩

omit [IsTopologicalGroup G] [FiniteDimensional ℂ V] in
theorem unitary_comp {K : Type} [Group K] [TopologicalSpace K] (u : IsUnitaryRep π) {j : K →* G} (c : Continuous j) : IsUnitaryRep (π.comp j) :=
  ⟨fun _ => u.norm _, fun x => (u.continuous x).comp c⟩

theorem mean_trace (u : IsUnitaryRep π) (μ : Measure K) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {j : K →* G} (c : Continuous j) {N : Subgroup G} [N.Normal]
    (e : j.range = N) (g) : ∫ τ, (π (g * j τ)).trace ℂ V ∂μ = (π.toInvariants N g).trace ℂ _ := by
  have i (x) : Integrable (fun τ => π (j τ) x) μ := Factors.integrable μ ((u.continuous x).comp c)
  let U := Representation.invariants (π.comp N.subtype)
  let P : V →ₗ[ℂ] U := .codRestrict U ⟨⟨fun x => ∫ τ, π (j τ) x ∂μ, fun x y => by simp [integral_add (i x) (i y)]⟩, fun a x => by simp [integral_smul]⟩
    fun x g => let ⟨σ, e⟩ := e.ge g.2; ((π g).toContinuousLinearMap.integral_comp_comm (i x)).symm.trans (.trans (by simp [e]) (integral_mul_left_eq_self _ σ))
  trans ((U.subtype ∘ₗ π.toInvariants N g) ∘ₗ P).trace ℂ V
  · have cont (x) : Continuous fun τ => π (g * j τ) x := (u.continuous x).comp (c.const_mul g)
    simp only [LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℂ V)]
    rw [integral_finsetSum _ fun _ _ => Factors.integrable μ (continuous_const.inner (cont _))]
    congr 1; ext a
    exact .trans (by simp) (((innerSL ℂ (stdOrthonormalBasis ℂ V a)).comp (π g).toContinuousLinearMap).integral_comp_comm (i _))
  rw [LinearMap.trace_comp_comm']
  congr 1; ext x
  exact (integral_congr_ae (.of_forall fun τ => (π.toInvariants N g x).2 ⟨_, e.le ⟨τ, rfl⟩⟩)).trans (by simp)

variable (H : Subgroup S3) [IsClosed (H : Set S3)]

abbrev spinFixed := Representation.toInvariants ((spin n).comp (Subgroup.normalizer (H : Set S3)).subtype) (H.subgroupOf (Subgroup.normalizer (H : Set S3)))

def spinDim : ℕ := finrank ℂ (Representation.invariants ((spin n).comp H.subtype))

theorem trace_spinFixed (q) : (spinFixed n H q).trace ℂ _ = spinCoeff H n q := by
  have := Spin.compactSpace (H := H)
  have : IsProbabilityMeasure (Measure.haarMeasure (G := H) ⊤) := ⟨Measure.haarMeasure_self (K₀ := ⊤)⟩
  rw [← mean_trace (unitary_comp (unitary_spin n) continuous_subtype_val) (Measure.haarMeasure (G := H) ⊤) (j := Subgroup.inclusion H.le_normalizer)
    (continuous_inclusion H.le_normalizer) (Subgroup.inclusion_range _), spinCoeff, haarOn_def, integral_map (by fun_prop) (Continuous.aestronglyMeasurable (by fun_prop))]
  exact (integral_congr_ae (.of_forall fun _ => trace_spin n _)).trans integral_complex_ofReal

theorem spinDim_eq : (spinDim n H : ℝ) = spinCoeff H n 1 := by
  refine ofReal_injective (.trans ?_ (trace_spinFixed n H 1))
  rw [map_one, LinearMap.trace_one]
  exact congrArg (fun U : Submodule ℂ (Tensors n) => (finrank ℂ U : ℂ)) (le_antisymm (fun x m g => m ⟨g.1.1, g.2⟩) fun x m g => m ⟨⟨g.1, H.le_normalizer g.2⟩, g.2⟩)

theorem hasSum_trace {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] (Y : Shape D) {σ : D} (p : 0 < pos σ) :
    HasSum (fun n : ℕ => Real.exp (-(n / 2) * pos σ) • (spinFixed n Y.H ⟨Y.rot σ, Y.rot_mem_normalizer σ⟩).trace ℂ _) (Y.density 1 1 σ).toReal := by
  rw [Y.density_one_one]
  refine (hasSum_ofReal.2 (hasSum_newton Y.H (Factors.radius_lt p) _)).congr_fun fun n => ?_
  rw [trace_spinFixed, ← Real.exp_nat_mul]; simp; left; ring_nf

end QuaternionForms.Text.Spins
