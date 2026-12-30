import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.Defs

set_option autoImplicit false

noncomputable section

open Matrix MeasureTheory
open scoped ComplexOrder

namespace MainClauses.ArithmeticGeometry.SatoTateMaximalCompact

namespace Compact

variable {C : Type} [Group C] [TopologicalSpace C] [IsTopologicalGroup C] [CompactSpace C]

variable (C) in
theorem exists_integral : ∃ I : C(C, ℂ) →ₗ[ℂ] ℂ, I 1 = 1 ∧ (∀ (c : C) (f g : C(C, ℂ)), (∀ x, g x = f (c * x)) → I g = I f) ∧
    (∀ f g : C(C, ℂ), (∀ x, g x = star (f x)) → I g = star (I f)) ∧ ∀ f : C(C, ℂ), (∀ x, 0 < f x) → 0 < I f := by
  borelize C
  let μ : Measure C := Measure.haarMeasure ⊤
  haveI : IsProbabilityMeasure μ := ⟨by
    have := Measure.haarMeasure_self (G := C) (K₀ := ⊤)
    simpa using this⟩
  have hi : ∀ f : C(C, ℂ), Integrable f μ := fun f => (BoundedContinuousFunction.mkOfCompact f).integrable μ
  refine ⟨⟨⟨fun f => ∫ x, f x ∂μ, fun f g => ?_⟩, fun a f => ?_⟩, ?_, fun c f g h => ?_, fun f g h => ?_, fun f h => ?_⟩
  · exact integral_add (hi f) (hi g)
  · exact integral_smul a f
  · simp
  · change ∫ x, g x ∂μ = ∫ x, f x ∂μ
    simp_rw [h]
    exact integral_mul_left_eq_self f c
  · change ∫ x, g x ∂μ = star (∫ x, f x ∂μ)
    simp_rw [h]
    exact integral_conj
  · change 0 < ∫ x, f x ∂μ
    have h1 : ∀ x, f x = ((f x).re : ℂ) := fun x => by
      apply Complex.ext
      · simp
      · simpa using ((Complex.pos_iff.1 (h x)).2).symm
    have h2 : ∫ x, f x ∂μ = ((∫ x, (f x).re ∂μ : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      exact integral_congr_ae (Filter.Eventually.of_forall h1)
    rw [h2, Complex.zero_lt_real]
    have h3 : ∀ x, 0 < (f x).re := fun x => (Complex.pos_iff.1 (h x)).1
    rw [integral_pos_iff_support_of_nonneg (fun x => (h3 x).le) (hi f).re]
    have : Function.support (fun x => (f x).re) = Set.univ := Set.eq_univ_of_forall fun x => (h3 x).ne'
    rw [this]
    simp

theorem exists_mean {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [T2Space E] (f : C → E) (hf : Continuous f) :
    ∃ y : E, (∀ W : Submodule ℂ E, (∀ c, f c ∈ W) → y ∈ W) ∧
      (∀ (c : C) (L : E →ₗ[ℂ] E) (v : E), (∀ x, f (c * x) = L (f x) + v) → y = L y + v) ∧
      (∀ φ ψ : E →ₗ[ℂ] ℂ, (∀ x, ψ (f x) = star (φ (f x))) → ψ y = star (φ y)) ∧
      ∀ φ : E →ₗ[ℂ] ℂ, (∀ x, 0 < φ (f x)) → 0 < φ y := by
  obtain ⟨I, h1, h2, h3, h4⟩ := exists_integral C
  let F : Module.Dual ℂ E →ₗ[ℂ] C(C, ℂ) :=
    { toFun := fun φ => ⟨fun x => φ (f x), (LinearMap.continuous_of_finiteDimensional φ).comp hf⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨y, hy⟩ := (Module.evalEquiv ℂ E).surjective (I ∘ₗ F)
  have hy' : ∀ φ : Module.Dual ℂ E, φ y = I (F φ) := fun φ => LinearMap.congr_fun hy φ
  refine ⟨y, fun W hW => ?_, fun c L v h => ?_, fun φ ψ h => ?_, fun φ h => ?_⟩
  · rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
    intro φ hφ
    have : F φ = 0 := ContinuousMap.ext fun x => (Submodule.mem_dualAnnihilator φ).1 hφ _ (hW x)
    rw [hy', this, map_zero]
  · rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
    intro φ
    have e1 : I (F (φ ∘ₗ L) + φ v • 1) = I (F φ) := h2 c _ _ fun x => by
      change φ (L (f x)) + φ v * 1 = φ (f (c * x))
      rw [h, map_add, mul_one]
    rw [map_add, map_smul, h1, ← hy', ← hy', smul_eq_mul, mul_one] at e1
    rw [map_sub, map_add, ← e1]
    exact sub_self _
  · rw [hy', hy']
    exact h3 _ _ h
  · rw [hy']
    exact h4 _ h

variable {m : Type} [Fintype m] [DecidableEq m]

def entry (i j : m) : Matrix m m ℂ →ₗ[ℂ] ℂ where
  toFun a := a i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def value (v : m → ℂ) : Matrix m m ℂ →ₗ[ℂ] ℂ where
  toFun a := star v ⬝ᵥ a *ᵥ v
  map_add' a b := by rw [add_mulVec, dotProduct_add]
  map_smul' a b := by rw [smul_mulVec, dotProduct_smul]; rfl

theorem exists_form (T : C →* Matrix m m ℂ) (hT : Continuous T) : ∃ q : Matrix m m ℂ, q.PosDef ∧ ∀ c, (T c)ᴴ * q * T c = q := by
  have hc : Continuous fun x : C => T x⁻¹ := hT.comp continuous_inv
  obtain ⟨q, -, h2, h3, h4⟩ := exists_mean (fun x : C => (T x⁻¹)ᴴ * T x⁻¹) (hc.matrix_conjTranspose.matrix_mul hc)
  refine ⟨q, posDef_iff_dotProduct_mulVec.2 ⟨?_, fun v hv => h4 (value v) fun x => ?_⟩, fun c => ?_⟩
  · ext i j
    refine (h3 (entry j i) (entry i j) fun x => ?_).symm
    exact ((isHermitian_conjTranspose_mul_self (T x⁻¹)).apply i j).symm
  · change 0 < star v ⬝ᵥ ((T x⁻¹)ᴴ * T x⁻¹) *ᵥ v
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose, star_star]
    refine dotProduct_star_self_pos_iff.2 fun h => hv ?_
    have : T x *ᵥ (T x⁻¹ *ᵥ v) = v := by rw [mulVec_mulVec, ← map_mul, mul_inv_cancel, map_one, one_mulVec]
    rw [← this, h, mulVec_zero]
  · have := h2 c⁻¹ (LinearMap.mulRight ℂ (T c) ∘ₗ LinearMap.mulLeft ℂ (T c)ᴴ) 0 fun x => by
      simp [Matrix.mul_assoc]
    simpa using this.symm

theorem isSemisimple (T : C →* Matrix m m ℂ) (hT : Continuous T) : IsSemisimple (Set.range T) := by
  intro U hU
  obtain ⟨π, hπ⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  let e : Matrix m m ℂ := LinearMap.toMatrix' (U.subtype ∘ₗ π)
  have he : ∀ v, e *ᵥ v = π v := fun v => LinearMap.toMatrix'_mulVec _ v
  have he1 : ∀ v, e *ᵥ v ∈ U := fun v => by rw [he]; exact (π v).2
  have he2 : ∀ v ∈ U, e *ᵥ v = v := fun v hv => by
    rw [he]
    exact congrArg Subtype.val (LinearMap.congr_fun hπ ⟨v, hv⟩)
  have hx : ∀ a b : Matrix m m ℂ, (∀ v, a *ᵥ v = b *ᵥ v) → a = b := fun a b h => Matrix.toLin'.injective (LinearMap.ext h)
  have hc : Continuous fun x : C => T x⁻¹ := hT.comp continuous_inv
  obtain ⟨y, -, h2, -, -⟩ := exists_mean (fun x : C => T x * e * T x⁻¹) ((hT.matrix_mul continuous_const).matrix_mul hc)
  have a1 : y = e * y := by
    have := h2 1 (LinearMap.mulLeft ℂ e) 0 fun x => by
      rw [one_mul, add_zero, LinearMap.mulLeft_apply]
      refine hx _ _ fun v => ?_
      simp only [← mulVec_mulVec]
      exact (he2 _ (hU _ ⟨x, rfl⟩ _ (he1 _))).symm
    simpa using this
  have a2 : y * e = e := by
    have := h2 1 (LinearMap.mulRight ℂ (1 - e)) e fun x => by
      have : T x * e * T x⁻¹ * e = e := by
        refine hx _ _ fun v => ?_
        simp only [← mulVec_mulVec]
        rw [he2 _ (hU _ ⟨x⁻¹, rfl⟩ _ (he1 _)), mulVec_mulVec, ← map_mul, mul_inv_cancel, map_one, one_mulVec]
      rw [one_mul, LinearMap.mulRight_apply, mul_sub, mul_one, this, sub_add_cancel]
    rw [LinearMap.mulRight_apply, mul_sub, mul_one, sub_add, eq_comm, sub_eq_self, sub_eq_zero] at this
    exact this
  have a3 : ∀ c, y * T c = T c * y := fun c => by
    have := h2 c (LinearMap.mulRight ℂ (T c⁻¹) ∘ₗ LinearMap.mulLeft ℂ (T c)) 0 fun x => by
      simp [Matrix.mul_assoc]
    have h : y = T c * y * T c⁻¹ := by simpa using this
    calc y * T c = T c * y * T c⁻¹ * T c := by rw [← h]
      _ = T c * y := by rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
  have hp : LinearMap.IsProj U (Matrix.toLin' y) := by
    refine ⟨fun v => ?_, fun v hv => ?_⟩
    · rw [toLin'_apply, a1, ← mulVec_mulVec]
      exact he1 _
    · rw [toLin'_apply, ← he2 v hv, mulVec_mulVec, a2]
  refine ⟨LinearMap.ker (Matrix.toLin' y), hp.isCompl, ?_⟩
  rintro _ ⟨c, rfl⟩ v hv
  rw [LinearMap.mem_ker, toLin'_apply] at hv ⊢
  rw [mulVec_mulVec, a3, ← mulVec_mulVec, hv, mulVec_zero]

theorem entry_mem (F : GL m ℂ → Matrix m m ℂ) (hF : ∀ i j, (fun g => F g i j) ∈ regularFunctionsGL m) (a b : Matrix m m ℂ) (i j : m) :
    (fun g => (a * F g * b) i j) ∈ regularFunctionsGL m := by
  have : (fun g => (a * F g * b) i j) = ∑ l, ∑ k, (a i k * b l j) • fun g => F g k l := by
    funext g
    simp only [mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
  rw [this]
  exact sum_mem fun l _ => sum_mem fun k _ => Subalgebra.smul_mem _ (hF k l) _

theorem val_mem (i j : m) : (fun g : GL m ℂ => g.val i j) ∈ regularFunctionsGL m := Algebra.subset_adjoin (Or.inl ⟨i, j, rfl⟩)

theorem inv_mem (i j : m) : (fun g : GL m ℂ => g⁻¹.val i j) ∈ regularFunctionsGL m := Algebra.subset_adjoin (Or.inr ⟨i, j, rfl⟩)

theorem star_mem (j : C →* GL m ℂ) (hj : Continuous j) : ∀ p ∈ regularFunctionsGL m, ∃ p' ∈ regularFunctionsGL m, ∀ c, star (p (j c)) = p' (j c) := by
  obtain ⟨q, hq, h⟩ := exists_form ((Units.coeHom _).comp j) (Units.continuous_val.comp hj)
  obtain ⟨u, rfl⟩ := hq.isUnit
  have h' : ∀ c, (j c).valᴴ = u.val * (j c)⁻¹.val * u⁻¹.val := fun c => by
    have : (j c).valᴴ * u.val * (j c).val = u.val := h c
    rw [Units.eq_mul_inv_iff_mul_eq, Units.eq_mul_inv_iff_mul_eq, this]
  intro p hp
  induction hp using Algebra.adjoin_induction with
  | mem p hp =>
    rcases hp with ⟨i, k, rfl⟩ | ⟨i, k, rfl⟩
    · exact ⟨_, entry_mem (fun g => g⁻¹.val) inv_mem u.val u⁻¹.val k i, fun c => congrFun (congrFun (h' c) k) i⟩
    · refine ⟨_, entry_mem (fun g => g.val) val_mem u.val u⁻¹.val k i, fun c => ?_⟩
      have := h' c⁻¹
      rw [map_inv, inv_inv] at this
      exact congrFun (congrFun this k) i
  | algebraMap r => exact ⟨_, Subalgebra.algebraMap_mem _ (star r), fun c => rfl⟩
  | add p₁ p₂ _ _ h₁ h₂ =>
    obtain ⟨a, ha, ha'⟩ := h₁
    obtain ⟨b, hb, hb'⟩ := h₂
    exact ⟨a + b, add_mem ha hb, fun c => by rw [Pi.add_apply, Pi.add_apply, star_add, ha', hb']⟩
  | mul p₁ p₂ _ _ h₁ h₂ =>
    obtain ⟨a, ha, ha'⟩ := h₁
    obtain ⟨b, hb, hb'⟩ := h₂
    exact ⟨a * b, mul_mem ha hb, fun c => by rw [Pi.mul_apply, Pi.mul_apply, star_mul', ha', hb']⟩

theorem exists_near (j : C →* GL m ℂ) (f : C → ℂ) (hj : Continuous j) (hi : Function.Injective j) (hf : Continuous f) (ε : ℝ) (hε : ε > 0) :
    ∃ p ∈ regularFunctionsGL m, ∀ c, ‖f c - p (j c)‖ ≤ ε := by
  let A : StarSubalgebra ℂ C(C, ℂ) :=
    { carrier := {g | ∃ p ∈ regularFunctionsGL m, ∀ c, g c = p (j c)}
      mul_mem' := by
        rintro a b ⟨p, hp, ha⟩ ⟨q, hq, hb⟩
        exact ⟨p * q, mul_mem hp hq, fun c => by rw [ContinuousMap.mul_apply, Pi.mul_apply, ha, hb]⟩
      add_mem' := by
        rintro a b ⟨p, hp, ha⟩ ⟨q, hq, hb⟩
        exact ⟨p + q, add_mem hp hq, fun c => by rw [ContinuousMap.add_apply, Pi.add_apply, ha, hb]⟩
      algebraMap_mem' := fun r => ⟨_, Subalgebra.algebraMap_mem _ r, fun c => by simp⟩
      star_mem' := by
        rintro a ⟨p, hp, ha⟩
        obtain ⟨p', hp', h⟩ := star_mem j hj p hp
        exact ⟨p', hp', fun c => by rw [ContinuousMap.star_apply, ha, h]⟩ }
  have hs : A.SeparatesPoints := by
    intro x y hxy
    have : ∃ i k, (j x).val i k ≠ (j y).val i k := by
      by_contra h
      refine hxy (hi (Units.ext (Matrix.ext fun i k => ?_)))
      by_contra h'
      exact h ⟨i, k, h'⟩
    obtain ⟨i, k, h⟩ := this
    let g : C(C, ℂ) := ⟨fun c => (j c).val i k, (Units.continuous_val.comp hj).matrix_elem i k⟩
    exact ⟨g, ⟨g, ⟨_, val_mem i k, fun c => rfl⟩, rfl⟩, h⟩
  have ht := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hs
  have hm : (⟨f, hf⟩ : C(C, ℂ)) ∈ closure (A : Set C(C, ℂ)) := by
    have : (⟨f, hf⟩ : C(C, ℂ)) ∈ A.topologicalClosure := ht ▸ StarSubalgebra.mem_top
    exact this
  obtain ⟨g, ⟨p, hp, hg⟩, hd⟩ := Metric.mem_closure_iff.1 hm ε hε
  refine ⟨p, hp, fun c => ?_⟩
  rw [← hg, ← dist_eq_norm]
  exact (ContinuousMap.dist_apply_le_dist (f := ⟨f, hf⟩) (g := g) c).trans hd.le

end Compact

theorem st_compact : St_Zar → St_Compact := fun _ =>
  { mean := fun f hf => let ⟨y, h1, h2, _⟩ := Compact.exists_mean f hf; ⟨y, h1, h2⟩
    form := Compact.exists_form
    semisimple := Compact.isSemisimple
    dense := Compact.exists_near }

end MainClauses.ArithmeticGeometry.SatoTateMaximalCompact
