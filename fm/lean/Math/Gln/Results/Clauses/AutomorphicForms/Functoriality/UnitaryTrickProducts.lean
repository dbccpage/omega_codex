import Gln.Results.Clauses.AutomorphicForms.Functoriality.AlgebraicRepresentations
import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.TensorRepresentations
import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.HaarMean
import Gln.Results.Clauses.GaloisRepresentations.SatoTateLaw.WeylCriterionMean
import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.SelfAdjointGroups

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Matrix MeasureTheory

noncomputable section
namespace MainClauses.ArithmeticGeometry.FunctorialOperations.Trick
open SatoTateMaximalCompact

variable {N m : Type} [Fintype N] [DecidableEq N] [Fintype m] [DecidableEq m]

section
variable {C : Type} [Group C] [TopologicalSpace C] [IsTopologicalGroup C] [CompactSpace C] {j : C →* GL N ℂ}

omit [IsTopologicalGroup C] in
theorem integral_mem [MeasurableSpace C] [BorelSpace C] (μ : Measure C) [IsProbabilityMeasure μ] (hj : Continuous j) {h : C → ℂ} (hh : Continuous h)
    {p : GL N ℂ → ℂ} (hp : p ∈ regularFunctionsGL N) : (fun g => ∫ x, p (g * j x) * h x ∂μ) ∈ regularFunctionsGL N := by
  have key : ∀ p ∈ Submodule.span ℂ {f : GL N ℂ → ℂ | ∃ a b i k, f = fun g => tens a b g i k}, Continuous p ∧ (fun g => ∫ x, p (g * j x) * h x ∂μ) ∈ regularFunctionsGL N := by
    intro p hp
    induction hp using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨a, b, i, k, rfl⟩ := hf
      have c (i k) := ZariskiClosure.continuous _ (st_tens.mem (n := N) a b i k)
      refine ⟨c i k, ?_⟩
      have e : (fun g => ∫ x, tens a b (g * j x) i k * h x ∂μ) = fun g => ∑ l, tens a b g i l * ∫ x, tens a b (j x) l k * h x ∂μ := by
        funext g
        simp only [st_tens.mul, Matrix.mul_apply, Finset.sum_mul, mul_assoc, ← integral_const_mul]
        exact integral_finsetSum _ fun l _ => WeylCriterionMean.intg μ (continuous_const.mul (((c l k).comp hj).mul hh))
      rw [e]
      exact ZariskiClosure.sum_mem' fun l => ZariskiClosure.mul_mem' (st_tens.mem a b i l) (ZariskiClosure.const_mem _)
    | zero => exact ⟨continuous_const, by simpa using ZariskiClosure.const_mem (n := N) 0⟩
    | add f f' _ _ a b =>
      refine ⟨a.1.add b.1, ?_⟩
      convert ZariskiClosure.add_mem' a.2 b.2 using 2 with g
      simp only [Pi.add_apply, add_mul]
      exact integral_add (WeylCriterionMean.intg μ ((a.1.comp (continuous_const.mul hj)).mul hh)) (WeylCriterionMean.intg μ ((b.1.comp (continuous_const.mul hj)).mul hh))
    | smul c f _ a =>
      refine ⟨a.1.const_smul c, ?_⟩
      convert ZariskiClosure.mul_mem' (ZariskiClosure.const_mem c) a.2 using 2 with g
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
  exact (key p (st_tens.span p hp)).2

theorem regular (hj : Continuous j) (inj : Function.Injective j) (T : C →* Matrix m m ℂ) (hT : Continuous T) :
    ∃ F : GL N ℂ → Matrix m m ℂ, (∀ a b, (fun g => F g a b) ∈ regularFunctionsGL N) ∧ ∀ c, F (j c) = T c := by
  borelize C
  let μ : Measure C := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure μ := ⟨by simpa using Measure.haarMeasure_self (G := C) (K₀ := ⊤)⟩
  let W : Submodule ℂ (Matrix m m ℂ) :=
    { carrier := {M | ∃ F : GL N ℂ → Matrix m m ℂ, (∀ a b, (fun g => F g a b) ∈ regularFunctionsGL N) ∧ ∀ c, F (j c) = M * T c}
      zero_mem' := ⟨fun _ => 0, fun _ _ => ZariskiClosure.const_mem _, fun c => (Matrix.zero_mul _).symm⟩
      add_mem' := fun ⟨F, a, e⟩ ⟨F', a', e'⟩ => ⟨fun g => F g + F' g, fun p q => ZariskiClosure.add_mem' (a p q) (a' p q), fun c => by simp only [e, e', Matrix.add_mul]⟩
      smul_mem' := fun z _ ⟨F, a, e⟩ => ⟨fun g => z • F g, fun p q => ZariskiClosure.mul_mem' (ZariskiClosure.const_mem z) (a p q), fun c => by simp only [e, Matrix.smul_mul]⟩ }
  have hi : Continuous fun x => T x⁻¹ := hT.comp continuous_inv
  have cs (p) (hp : p ∈ regularFunctionsGL N) : Continuous fun x => p (j x) • T x⁻¹ := ((ZariskiClosure.continuous p hp).comp hj).smul hi
  have mem (p) (hp : p ∈ regularFunctionsGL N) : (WeylCriterionMean.matrixIntegral μ fun x => p (j x) • T x⁻¹) ∈ W := by
    refine ⟨fun g => WeylCriterionMean.matrixIntegral μ fun x => p (g * j x) • T x⁻¹, fun a b => integral_mem μ hj (hi.matrix_elem a b) hp, fun c => ?_⟩
    beta_reduce
    rw [← Matrix.one_mul (WeylCriterionMean.matrixIntegral μ fun x => p (j x) • T x⁻¹), WeylCriterionMean.mul_matrixIntegral_mul μ _ _ (cs p hp), ← WeylCriterionMean.mi_mul_left_eq μ _ c⁻¹]
    congr 1
    funext x
    simp only [← map_mul, mul_inv_cancel_left, _root_.mul_inv_rev, inv_inv, Matrix.one_mul, Matrix.smul_mul]
  suffices (1 : Matrix m m ℂ) ∈ W by
    obtain ⟨F, a, e⟩ := this
    exact ⟨F, a, fun c => (e c).trans (Matrix.one_mul _)⟩
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W 1).1 fun L hL => ?_
  have hh : Continuous fun x => L (T x⁻¹) := (LinearMap.continuous_of_finiteDimensional L).comp hi
  have zero (p) (hp : p ∈ regularFunctionsGL N) : ∫ x, p (j x) * L (T x⁻¹) ∂μ = 0 := by
    have := (Submodule.mem_dualAnnihilator L).1 hL _ (mem p hp)
    rw [WeylCriterionMean.map_matrixIntegral μ L (cs p hp)] at this
    simpa only [map_smul, smul_eq_mul] using this
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hh.continuousOn
  have B0 : 0 < B + 1 := lt_of_le_of_lt ((norm_nonneg _).trans (hB 1 trivial)) (lt_add_one B)
  have sq : ∫ x, star (L (T x⁻¹)) * L (T x⁻¹) ∂μ = 0 := by
    refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
    obtain ⟨p, hp, near⟩ := Compact.exists_near j _ hj inj hh.star (ε / (B + 1)) (div_pos hε B0)
    have := WeylCriterionMean.integral_near μ (hh.star.mul hh) (((ZariskiClosure.continuous p hp).comp hj).mul hh) (ε := ε) fun x => by
      show ‖star (L (T x⁻¹)) * L (T x⁻¹) - p (j x) * L (T x⁻¹)‖ ≤ ε
      rw [← sub_mul, norm_mul, ← div_mul_cancel₀ ε B0.ne']
      exact mul_le_mul (near x) ((hB x trivial).trans (lt_add_one B).le) (norm_nonneg _) (div_pos hε B0).le
    rw [zero_add, ← sub_zero (∫ x, star (L (T x⁻¹)) * L (T x⁻¹) ∂μ), ← zero p hp]
    exact this
  have e (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.ofReal_pow]; exact Complex.conj_mul' z
  simp only [e] at sq
  rw [integral_complex_ofReal, Complex.ofReal_eq_zero] at sq
  have c2 : Continuous fun x => ‖L (T x⁻¹)‖ ^ 2 := hh.norm.pow 2
  have := (c2.ae_eq_iff_eq μ continuous_zero).1 ((integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _)
    ((BoundedContinuousFunction.mkOfCompact ⟨_, c2⟩).integrable μ)).1 sq)
  simpa using congrFun this 1
end

theorem curve (g : GL N ℂ) : ∃ γ : ℂ → GL N ℂ, (∀ p q, Differentiable ℂ fun z => (γ z).val p q) ∧
    (∀ t : ℝ, ∃ u : unitaryGroup N ℂ, γ (t * Complex.I) = Unitary.toUnits u) ∧ γ 1 = g := by
  obtain ⟨U, l, hU, e⟩ := SelfAdj.spectral _ (SelfAdj.posDef g)
  refine ⟨fun z => g * SelfAdj.pw U l ((z - 1) / 2), fun p q => ?_, fun t => ⟨⟨_, mem_unitaryGroup_iff'.2 ?_⟩, Units.ext rfl⟩, by simp [SelfAdj.oneParameterSubgroup_zero₅]⟩
  · simp only [Units.val_mul, Matrix.mul_apply]
    exact Differentiable.fun_sum fun k _ => ((SelfAdj.diff_entry U l k q).comp (by fun_prop)).const_mul _
  · rw [← Units.val_mul, ← Units.coe_star, ← Units.val_mul, star_mul, mul_assoc, ← mul_assoc (star g), e, SelfAdj.star_pw_eq_of_unitary hU, ← SelfAdj.oneParameterSubgroup_add₃, ← SelfAdj.oneParameterSubgroup_add₃]
    have : star (((t : ℂ) * Complex.I - 1) / 2) + (1 + (t * Complex.I - 1) / 2) = 0 := by simp; ring
    rw [this, SelfAdj.oneParameterSubgroup_zero₅, Units.val_one]

theorem holomorphic {f : GL N ℂ → ℂ} (hf : f ∈ regularFunctionsGL N) : ∃ φ : (N → N → ℂ) → ℂ, ∀ g : GL N ℂ, DifferentiableAt ℂ φ g.val ∧ f g = φ g.val := by
  have d (P : MvPolynomial (N × N) ℂ) : Differentiable ℂ fun M : N → N → ℂ => P.eval fun q => Matrix.of M q.1 q.2 := by
    induction P using MvPolynomial.induction_on with
    | C c => simp
    | add P Q a b => simp only [map_add]; exact a.add b
    | mul_X P j a =>
      simp only [map_mul, MvPolynomial.eval_X]
      refine a.mul ?_
      simp only [of_apply]
      fun_prop
  obtain ⟨c, P, hP⟩ := ZariskiClosure.clear _ hf
  refine ⟨fun M => P.eval (fun q => Matrix.of M q.1 q.2) / (Matrix.of M).det ^ c, fun g => ?_⟩
  have ne : g.val.det ^ c ≠ 0 := pow_ne_zero _ (GeneralLinearGroup.det_ne_zero _)
  constructor
  · have := d (mvPolynomialX N N ℂ).det
    simp only [ZariskiClosure.eval_det] at this
    simp only [div_eq_mul_inv]
    have i : DifferentiableAt ℂ (fun M : N → N → ℂ => (Matrix.of M).det ^ c) g.val := (this g.val).pow c
    exact (d P g.val).mul (i.inv ne)
  · exact eq_div_of_mul_eq ne ((mul_comm _ _).trans (hP g))

theorem compact_unitary : CompactSpace (unitaryGroup N ℂ) := isCompact_iff_compactSpace.1
  ((isCompact_closedBall (0 : ℂ) 1).matrix.of_isClosed_subset isClosed_unitary fun _ h i j => mem_closedBall_zero_iff.2 (entry_norm_bound_of_unitary h i j))

theorem continuous_toUnits : Continuous (Unitary.toUnits : unitaryGroup N ℂ → GL N ℂ) :=
  Units.continuous_iff.2 ⟨continuous_subtype_val, continuous_subtype_val.comp continuous_inv⟩

theorem continuous_toHomUnits {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {R : G →* Matrix m m ℂ} (h : Continuous R) : Continuous R.toHomUnits :=
  Units.continuous_iff.2 ⟨h, h.comp continuous_inv⟩

theorem algebraic {n m : ℕ} (r : GL (Fin n) ℂ →* GL (Fin m) ℂ)
    (h : ∀ p q, ∃ φ : (Fin n → Fin n → ℂ) → ℂ, ∀ g : GL (Fin n) ℂ, DifferentiableAt ℂ φ g.val ∧ (r g).val p q = φ g.val) : IsAlgebraic r := by
  have := compact_unitary (N := Fin n)
  obtain ⟨F, hF, e⟩ := regular continuous_toUnits Unitary.toUnits_injective ((Units.coeHom _).comp (r.comp Unitary.toUnits)) (continuous_matrix fun p q => by
    obtain ⟨φ, hφ⟩ := h p q
    refine continuous_iff_continuousAt.2 fun u => .congr ?_ (.of_forall fun u => (hφ (Unitary.toUnits u)).2.symm)
    exact ContinuousAt.comp (f := fun u : unitaryGroup (Fin n) ℂ => u.val) (hφ (Unitary.toUnits u)).1.continuousAt continuous_subtype_val.continuousAt)
  intro p q
  convert hF p q using 2 with g
  obtain ⟨γ, d, u, rfl⟩ := curve g
  obtain ⟨φ, hφ⟩ := h p q
  obtain ⟨ψ, hψ⟩ := holomorphic (hF p q)
  have d' : Differentiable ℂ fun z p q => (γ z).val p q := differentiable_pi.2 fun p => differentiable_pi.2 (d p)
  rw [(hφ _).2, (hψ _).2, ← sub_eq_zero]
  refine SelfAdj.entire (F := fun z => φ (γ z).val - ψ (γ z).val) (fun z => DifferentiableAt.sub
    (DifferentiableAt.comp (g := φ) (f := fun z p q => (γ z).val p q) z (hφ _).1 (d' z)) (DifferentiableAt.comp (g := ψ) (f := fun z p q => (γ z).val p q) z (hψ _).1 (d' z))) (fun t => ?_) 1
  obtain ⟨v, hv⟩ := u t
  rw [← (hφ _).2, ← (hψ _).2, hv, e]
  exact sub_self _

section
variable {ι : Type} {τ : ι → Type} {n : ι → ℕ}

variable (τ n) in
abbrev G : Type := ∀ i, τ i → GL (Fin (n i)) ℂ
variable (τ n) in
abbrev K : Type := ∀ i, τ i → unitaryGroup (Fin (n i)) ℂ

def incl : K τ n →* G τ n where
  toFun u i t := Unitary.toUnits (u i t)
  map_one' := funext₂ fun _ _ => map_one Unitary.toUnits
  map_mul' _ _ := funext₂ fun _ _ => map_mul Unitary.toUnits _ _

def IsHolomorphicInEntries (F : G τ n → Matrix m m ℂ) : Prop := ∀ p q, ∃ φ : (∀ i, τ i → Fin (n i) → Fin (n i) → ℂ) → ℂ, ∀ a : G τ n,
  DifferentiableAt ℂ φ (fun i t => (a i t).val) ∧ F a p q = φ fun i t => (a i t).val

def IsHolomorphicAlongEntireCurves (F : G τ n → Matrix m m ℂ) : Prop := ∀ γ : ℂ → G τ n, (∀ i t p q, Differentiable ℂ fun z => (γ z i t).val p q) → ∀ p q, Differentiable ℂ fun z => F (γ z) p q

variable {F F' : G τ n → Matrix m m ℂ}

omit [Fintype m] [DecidableEq m] in
theorem IsHolomorphicAlongEntireCurves.unique (h : IsHolomorphicAlongEntireCurves F) (h' : IsHolomorphicAlongEntireCurves F') (e : ∀ u, F (incl u) = F' (incl u)) (g : G τ n) : F g = F' g := by
  choose γ d u e1 using fun i t => curve (g i t)
  choose u hu using u
  obtain rfl : g = fun i t => γ i t 1 := funext₂ fun i t => (e1 i t).symm
  ext p q
  rw [← sub_eq_zero]
  refine SelfAdj.entire (F := fun z => F (fun i t => γ i t z) p q - F' (fun i t => γ i t z) p q) ((h _ d p q).sub (h' _ d p q)) (fun t => ?_) 1
  have : (fun i s => γ i s (t * Complex.I)) = incl fun i s => u i s t := funext₂ fun i s => hu i s t
  rw [this, e, sub_self]

omit [DecidableEq m] in
theorem diff {h : ℂ → Matrix m m ℂ} (x y : Matrix m m ℂ) (hd : ∀ p q, Differentiable ℂ fun z => h z p q) (p q : m) : Differentiable ℂ fun z => (x * h z * y) p q := by
  simp only [Matrix.mul_apply]
  exact Differentiable.fun_sum fun a _ => (Differentiable.fun_sum fun b _ => (hd b a).const_mul _).mul_const _

omit [DecidableEq m] in
theorem IsHolomorphicAlongEntireCurves.mul (h : IsHolomorphicAlongEntireCurves F) (x y : Matrix m m ℂ) : IsHolomorphicAlongEntireCurves fun g => x * F g * y := fun γ d => diff x y (h γ d)

omit [Fintype m] [DecidableEq m] in
theorem IsHolomorphicAlongEntireCurves.move (h : IsHolomorphicAlongEntireCurves F) (a b : G τ n) : IsHolomorphicAlongEntireCurves fun g => F (a * g * b) := fun γ d => h (fun z => a * γ z * b) fun i t => diff (a i t).val (b i t).val (d i t)

variable [Finite ι] [∀ i, Finite (τ i)]

omit [Fintype m] [DecidableEq m] in
theorem IsHolomorphicInEntries.ent (h : IsHolomorphicInEntries F) : IsHolomorphicAlongEntireCurves F := fun γ d p q z => by
  let _ := Fintype.ofFinite ι
  let _ := fun i => Fintype.ofFinite (τ i)
  obtain ⟨φ, hφ⟩ := h p q
  have d' : Differentiable ℂ fun z i t p q => (γ z i t).val p q :=
    differentiable_pi.2 fun i => differentiable_pi.2 fun t => differentiable_pi.2 fun p => differentiable_pi.2 (d i t p)
  exact ((hφ (γ z)).1.comp z (d' z)).congr_of_eventuallyEq (.of_forall fun z => (hφ (γ z)).2)

theorem extend (T : K τ n →* Matrix m m ℂ) (hT : Continuous T) : ∃ R : G τ n →* Matrix m m ℂ, Continuous R ∧ IsHolomorphicInEntries R ∧ ∀ u, R (incl u) = T u := by
  classical
  let _ := Fintype.ofFinite ι
  let _ := fun i => Fintype.ofFinite (τ i)
  have := fun i => compact_unitary (N := Fin (n i))
  let B (M : ∀ i, τ i → Fin (n i) → Fin (n i) → ℂ) := blockDiagonal' fun x : Σ i, τ i => Matrix.of (M x.1 x.2)
  let β : G τ n →* Matrix (Σ x : Σ i, τ i, Fin (n x.1)) (Σ x : Σ i, τ i, Fin (n x.1)) ℂ :=
    { toFun a := B fun i t => (a i t).val
      map_one' := blockDiagonal'_one
      map_mul' a b := blockDiagonal'_mul (fun x : Σ i, τ i => (a x.1 x.2).val) fun x => (b x.1 x.2).val }
  have cβ : Continuous β.toHomUnits := continuous_toHomUnits
    (Continuous.matrix_blockDiagonal' (A := fun (a : G τ n) (x : Σ i, τ i) => (a x.1 x.2).val) (continuous_pi fun x : Σ i, τ i => Units.continuous_val.comp ((continuous_apply x.2).comp (continuous_apply x.1))))
  have dB : Differentiable ℂ fun M p q => B M p q := differentiable_pi.2 fun p => differentiable_pi.2 fun q => by
    simp only [B, blockDiagonal'_apply, of_apply]
    split_ifs <;> fun_prop
  obtain ⟨F, hF, e⟩ := regular (j := β.toHomUnits.comp incl)
    (cβ.comp (continuous_pi fun i => continuous_pi fun t => continuous_toUnits.comp ((continuous_apply t).comp (continuous_apply i))))
    (fun u v h => funext₂ fun i t => Subtype.ext (congrFun (blockDiagonal'_injective
      (a₁ := fun x : Σ i, τ i => (u x.1 x.2).val) (a₂ := fun x => (v x.1 x.2).val) (congrArg Units.val h)) ⟨i, t⟩)) T hT
  let R (a : G τ n) := F (β.toHomUnits a)
  have e' (u) : R (incl u) = T u := e u
  have hol : IsHolomorphicInEntries R := fun p q => by
    obtain ⟨φ, hφ⟩ := holomorphic (hF p q)
    exact ⟨fun M => φ (B M), fun a => ⟨DifferentiableAt.comp (g := φ) (f := fun M p q => B M p q) _ (hφ (β.toHomUnits a)).1 (dB _), (hφ _).2⟩⟩
  refine ⟨⟨⟨R, ?_⟩, fun a b => ?_⟩, continuous_matrix fun p q => (ZariskiClosure.continuous _ (hF p q)).comp cβ, hol, e'⟩
  · rw [← map_one incl, e', map_one]
  · have := (hol.ent.move 1 b).unique (hol.ent.mul 1 (R b)) (fun u => ?_) a
    · simpa only [one_mul] using this
    have := (hol.ent.move (incl u) 1).unique (hol.ent.mul (R (incl u)) 1) (fun v => ?_) b
    · simpa only [one_mul, mul_one] using this
    simp only [mul_one, ← map_mul, e']
end

end MainClauses.ArithmeticGeometry.FunctorialOperations.Trick
