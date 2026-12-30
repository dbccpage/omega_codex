import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodRingComparison.InvariantBasis

set_option autoImplicit false

open Matrix

namespace MainClauses.ArithmeticGeometry.Ring.Admissible

variable {n : ℕ}

theorem pick {k B T : Type} [Field k] [CommRing B] [CharZero B] (field : IsField B) [CommRing T] [Algebra k T] [Algebra B T]
    (gen : ∀ t, t ∈ Submodule.span B (Set.range (algebraMap k T))) (int : ∀ a : k, IsIntegral B (algebraMap k T a))
    (V : Submodule k (Fin n → T)) (h : Submodule.span T V.carrier = ⊤) :
    ∃ Y : Matrix (Fin n) (Fin n) T, IsUnit Y ∧ ∀ j, (fun l => Y l j) ∈ V := by
  have : Algebra.IsIntegral B T := ⟨fun t =>
    (Submodule.span_le (p := Subalgebra.toSubmodule (integralClosure B T))).2 (by rintro _ ⟨a, rfl⟩; exact int a) (gen t)⟩
  have all (y) : y ∈ Submodule.span B V.carrier := by
    have key : ∀ y ∈ Submodule.span T V.carrier, ∀ t : T, t • y ∈ Submodule.span B V.carrier := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        intro t
        have ht := gen t
        induction ht using Submodule.span_induction with
        | mem t ht =>
          obtain ⟨a, rfl⟩ := ht
          rw [algebraMap_smul]
          exact Submodule.subset_span (V.smul_mem a hy)
        | zero => simp
        | add s t _ _ a b => rw [add_smul]; exact add_mem a b
        | smul c t _ a => rw [smul_assoc]; exact Submodule.smul_mem _ c a
      | zero => simp
      | add x y _ _ a b => intro t; rw [smul_add]; exact add_mem (a t) (b t)
      | smul c y _ a => intro t; rw [smul_smul]; exact a _
    simpa using key y (h.ge Submodule.mem_top) 1
  let S : AddSubmonoid (Matrix (Fin n) (Fin n) T) :=
    { carrier := {Y | ∀ j, (fun l => Y l j) ∈ V}
      zero_mem' := fun _ => V.zero_mem
      add_mem' := fun a b j => V.add_mem (a j) (b j) }
  let _ := field.toField
  refine (ReciprocityAllWeights.LocalGlobalCompatibility.DeRham.exists_isUnit (B := B) S ?_).imp fun _ h => h.symm
  let c (j : Fin n) : (Fin n → T) →ₗ[B] Matrix (Fin n) (Fin n) T :=
    { toFun y := .of fun l j' => if j' = j then y l else 0
      map_add' _ _ := by ext l j'; by_cases e : j' = j <;> simp [e]
      map_smul' _ _ := by ext l j'; by_cases e : j' = j <;> simp [e] }
  have sum : (1 : Matrix (Fin n) (Fin n) T) = ∑ j, c j (Pi.single j 1) := by
    ext l j
    simp [c, Matrix.sum_apply, Matrix.one_apply, Pi.single_apply]
  rw [sum]
  refine sum_mem fun j _ => Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span (c j) (all _))
  rintro _ ⟨y, hy, rfl⟩ j'
  by_cases e : j' = j
  · simpa [c, e] using hy
  · simp only [c, LinearMap.coe_mk, AddHom.coe_mk, of_apply, ite_eq_right e]; exact V.zero_mem

theorem unit_of_integral {k S T : Type} [Field k] [CommRing S] [CommRing T] [Algebra k S] [Algebra k T] (f : S →ₐ[k] T)
    (inj : Function.Injective f) {x : S} (int : IsIntegral k (f x)) (unit : IsUnit (f x)) : IsUnit x := by
  rw [isIntegral_algHom_iff f inj] at int
  have : Module.Finite k (Algebra.adjoin k {x}) := Algebra.finite_adjoin_simple_of_isIntegral int
  have : IsArtinianRing (Algebra.adjoin k {x}) := .of_finite k _
  have : IsUnit (⟨x, Algebra.self_mem_adjoin_singleton k x⟩ : Algebra.adjoin k {x}) := by
    rw [IsArtinianRing.isUnit_iff_mem_nonZeroDivisors, mem_nonZeroDivisors_iff_right]
    intro y hy
    have : f y * f x = 0 := by rw [← map_mul, show y.val * x = 0 from congrArg Subtype.val hy, map_zero]
    exact Subtype.ext (inj ((unit.mul_left_eq_zero.1 this).trans (map_zero f).symm))
  exact this.map (Algebra.adjoin k {x}).val

theorem expand {T : Type} [CommRing T] (W : GL (Fin n) T) (y : Fin n → T) : y = ∑ j, (W⁻¹.val *ᵥ y) j • fun l => W.val l j := by
  conv_lhs => rw [← one_mulVec y, ← W.mul_inv, ← mulVec_mulVec]
  ext l; simp [mulVec, dotProduct, mul_comm]

theorem span_top {S T : Type} [CommRing S] [CommRing T] (f : S →+* T) {V : Set (Fin n → S)} {V' : Set (Fin n → T)}
    (maps : ∀ v ∈ V, (fun l => f (v l)) ∈ V') (h : Submodule.span S V = ⊤) : Submodule.span T V' = ⊤ := by
  have key : ∀ y ∈ Submodule.span S V, (fun l => f (y l)) ∈ Submodule.span T V' := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span (maps y hy)
    | zero => simp only [Pi.zero_apply, map_zero]; exact zero_mem _
    | add x y _ _ a b => simp only [Pi.add_apply, map_add]; exact add_mem a b
    | smul c y _ a => simp only [Pi.smul_apply, smul_eq_mul, map_mul]; exact Submodule.smul_mem _ (f c) a
  refine Submodule.eq_top_iff'.2 fun y => ?_
  rw [pi_eq_sum_univ y]
  refine sum_mem fun i _ => Submodule.smul_mem _ _ ?_
  simpa [apply_ite f] using key (fun j => if i = j then 1 else 0) (h.ge Submodule.mem_top)

theorem coordinates {T : Type} [CommRing T] (s : T →+* T) {A : Matrix (Fin n) (Fin n) T} (W : GL (Fin n) T) (hW : A * W.val.map s = W.val)
    {y : Fin n → T} (hy : (A *ᵥ fun l => s (y l)) = y) (j) : s ((W⁻¹.val *ᵥ y) j) = (W⁻¹.val *ᵥ y) j := by
  have e : W⁻¹.val.map s = W⁻¹.val * A := by
    have : W.val.map s * W⁻¹.val.map s = 1 := by rw [← Matrix.map_mul, W.mul_inv, Matrix.map_one _ (map_zero s) (map_one s)]
    rw [← mul_one A, ← this, ← mul_assoc A, hW, ← mul_assoc, W.inv_mul, one_mul]
  rw [RingHom.map_mulVec, e, ← mulVec_mulVec]
  exact congrFun (congrArg _ hy) j

theorem relative_basis {F k : Type} [Field F] [Field k] [Algebra F k] {K₀ K : IntermediateField F k} (le : K₀ ≤ K) [FiniteDimensional F K] :
    ∃ (e : ℕ) (a : Fin e → k), (∀ i, a i ∈ K) ∧ LinearIndependent K₀ a ∧ (∀ x ∈ K, ∃ c : Fin e → K₀, x = ∑ i, a i * c i) ∧
      Module.finrank F K₀ * e = Module.finrank F K := by
  have : FiniteDimensional F (IntermediateField.extendScalars le) := ‹FiniteDimensional F K›
  have : FiniteDimensional K₀ (IntermediateField.extendScalars le) := .right F K₀ _
  have : Module.Free K₀ (IntermediateField.extendScalars le) := Module.Free.of_divisionRing _ _
  let b := Module.finBasis K₀ (IntermediateField.extendScalars le)
  refine ⟨_, fun i => b i, fun i => (b i).2, b.linearIndependent.map' (IntermediateField.extendScalars le).val.toLinearMap
    (LinearMap.ker_eq_bot.2 Subtype.val_injective), fun x hx => ⟨b.repr ⟨x, hx⟩, ?_⟩, ?_⟩
  · have := congrArg (IntermediateField.extendScalars le).val (b.sum_repr ⟨x, hx⟩)
    rw [map_sum] at this
    exact this.symm.trans (Finset.sum_congr rfl fun i _ => mul_comm _ _)
  · rw [← IntermediateField.relfinrank_eq_finrank_of_le, IntermediateField.finrank_bot_mul_relfinrank le]

end MainClauses.ArithmeticGeometry.Ring.Admissible
