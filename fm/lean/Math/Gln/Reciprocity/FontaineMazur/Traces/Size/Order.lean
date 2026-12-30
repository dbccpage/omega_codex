import Gln.Reciprocity.FontaineMazur.Traces.Size.Polynomial

noncomputable section

open MvPolynomial Finset Filter

namespace FontaineMazurTheory.Traces.Size

structure Order (K : Type) [CommRing K] where
  σ : Type
  ι : Type
  [fintypeVariables : Fintype σ]
  [fintypeBasis : Fintype ι]
  [nonempty : Nonempty ι]
  θ : MvPolynomial σ ℤ →+* K
  e : ι → K
  independent : ∀ v : ι → MvPolynomial σ ℤ, ∑ i, θ (v i) * e i = 0 → v = 0
  exists_mul : ∀ i j, ∃ v : ι → MvPolynomial σ ℤ, ∑ k, θ (v k) * e k = e i * e j

namespace Order

attribute [instance] fintypeVariables fintypeBasis nonempty

variable {K : Type} [CommRing K] (O : Order K) {a x x' : K} {D H D' H' : ℕ}

abbrev Poly : Type := MvPolynomial O.σ ℤ

def val : (O.ι → O.Poly) →+ K :=
  .mk' (fun v => ∑ i, O.θ (v i) * O.e i) fun v w => by simp [add_mul, sum_add_distrib]

theorem val_apply (v : O.ι → O.Poly) : O.val v = ∑ i, O.θ (v i) * O.e i := rfl

@[simp] theorem val_smul (f : O.Poly) (v : O.ι → O.Poly) : O.val (f • v) = O.θ f * O.val v := by
  simp [val_apply, mul_sum, mul_assoc]

@[simp] theorem val_single [DecidableEq O.ι] (i : O.ι) (f : O.Poly) :
    O.val (Pi.single i f) = O.θ f * O.e i := by
  simp [val_apply, Pi.single_apply, apply_ite]

theorem val_injective : Function.Injective O.val := (injective_iff_map_eq_zero _).2 O.independent

theorem θ_mul_e_ne_zero {f : O.Poly} (h : f ≠ 0) (i : O.ι) : O.θ f * O.e i ≠ 0 := by
  classical
  rw [← val_single, map_ne_zero_iff _ O.val_injective]
  simpa using h

theorem θ_ne_zero {f : O.Poly} (h : f ≠ 0) : O.θ f ≠ 0 :=
  left_ne_zero_of_mul (O.θ_mul_e_ne_zero h (Classical.arbitrary _))

def Holds (x : K) (D H : ℕ) : Prop := ∃ v, O.val v = x ∧ ∀ i, Bounded (v i) D H

def HasSize (a : K) (D : ℕ) : Prop :=
  ∃ y : O.Poly, y ≠ 0 ∧ Bounded y D D ∧ ∀ i, O.Holds (O.θ y * (a * O.e i)) D D

theorem holds_e (i : O.ι) : O.Holds (O.e i) D H := by
  classical
  refine ⟨Pi.single i 1, by simp, fun j => ?_⟩
  rw [Pi.single_apply]
  split_ifs <;> simp

theorem eventually_holds (h : ∃ v, O.val v = x) : ∀ᶠ D in atTop, O.Holds x D D := by
  obtain ⟨v, hv⟩ := h
  exact (eventually_all.2 fun i => eventually_bounded (v i)).mono fun _ h => ⟨v, hv, h⟩

theorem hasSize_one : O.HasSize 1 D := ⟨1, one_ne_zero, .one, fun i => by simpa using O.holds_e i⟩

variable {O}

theorem Holds.mono (h : O.Holds x D H) (hD : D ≤ D') (hH : H ≤ H') : O.Holds x D' H' :=
  h.imp fun _ h => ⟨h.1, fun i => (h.2 i).mono hD hH⟩

theorem HasSize.mono (h : O.HasSize a D) (hD : D ≤ D') : O.HasSize a D' :=
  h.imp fun _ h => ⟨h.1, h.2.1.mono hD hD, fun i => (h.2.2 i).mono hD hD⟩

theorem Holds.θ_mul {f : O.Poly} (h : O.Holds x D' H') (hf : Bounded f D H) :
    O.Holds (O.θ f * x) (D + D') (H + H') := by
  obtain ⟨v, rfl, hv⟩ := h
  exact ⟨f • v, O.val_smul .., fun i => hf.mul (hv i)⟩

theorem Holds.sum {κ : Type*} [Fintype κ] {x : κ → K} {c : ℕ} (h : ∀ j, O.Holds (x j) D H)
    (hc : Fintype.card κ ≤ 2 ^ c) : O.Holds (∑ j, x j) D (H + c) := by
  choose v eq hv using h
  exact ⟨∑ j, v j, by simp [eq], fun i => by
    rw [Finset.sum_apply]; exact .sum (fun j _ => hv j i) hc⟩

theorem Holds.mul_of_basis (h : O.Holds x D H) (ha : ∀ i, O.Holds (a * O.e i) D' H') :
    O.Holds (a * x) (D + D') (H + H' + Fintype.card O.ι) := by
  obtain ⟨v, rfl, hv⟩ := h
  simp only [val_apply, mul_sum, mul_left_comm a]
  exact .sum (fun i => (ha i).θ_mul (hv i)) Nat.lt_two_pow_self.le

variable (O)

theorem exists_holds_mul : ∃ C, ∀ {x x' D H D' H'}, O.Holds x D H → O.Holds x' D' H' →
    O.Holds (x * x') (D + D' + C) (H + H' + C) := by
  obtain ⟨C, hC⟩ := (eventually_all.2 fun i => eventually_all.2 fun j =>
    O.eventually_holds (O.exists_mul i j)).exists
  refine ⟨C + 2 * Fintype.card O.ι, fun {x x' D H D' H'} h h' => ?_⟩
  have this (i) := mul_comm (O.e i) x ▸ h.mul_of_basis (hC i)
  exact (h'.mul_of_basis this).mono (by omega) (by omega)

variable [IsDomain K]

theorem exists_norm : ∃ C, ∀ {x D H}, O.Holds x D H → x ≠ 0 → ∃ y : O.Poly, y ≠ 0 ∧
    Bounded y (C * (D + 1)) (C * (H + 1)) ∧
    ∀ i, ∃ z, O.Holds z (C * (D + 1)) (C * (H + 1)) ∧ O.θ y * O.e i = x * z := by
  classical
  obtain ⟨C, hC⟩ := O.exists_holds_mul
  set s := Fintype.card O.ι
  set c := Fintype.card (Equiv.Perm O.ι)
  have le (D : ℕ) : s * (D + 0 + C) + c ≤ (s * C + s + c) * (D + 1) := by
    linarith [Nat.zero_le (s * C * D + c * D + s)]
  have le' (D : ℕ) := (Nat.le_add_right _ _).trans (le D)
  refine ⟨s * C + s + c, fun {x D H} h ne => ?_⟩
  obtain ⟨M, eq, hM⟩ : ∃ M : Matrix O.ι O.ι O.Poly, (∀ i, O.val (M i) = x * O.e i) ∧
      ∀ i j, Bounded (M i j) (D + 0 + C) (H + 0 + C) := by
    choose M eq hM using fun i => hC h (O.holds_e (D := 0) (H := 0) i)
    exact ⟨M, eq, hM⟩
  have mul (w) : O.val (Matrix.vecMul w M) = x * O.val w := by
    rw [Matrix.vecMul_eq_sum, map_sum, O.val_apply w, mul_sum]
    exact sum_congr rfl fun i _ => by rw [val_smul, eq]; ring
  refine ⟨M.det, fun zero => ?_, (Bounded.det hM).mono (le' D) (le H), fun i =>
    ⟨_, ⟨M.adjugate i, rfl, fun j => (Bounded.adjugate hM i j).mono (le' D) (le H)⟩, ?_⟩⟩
  · obtain ⟨w, hw, e⟩ := Matrix.exists_vecMul_eq_zero_iff.2 zero
    exact mul_ne_zero ne ((map_ne_zero_iff _ O.val_injective).2 hw) (by rw [← mul, e, map_zero])
  · rw [← mul, ← Matrix.mul_apply_eq_vecMul, Matrix.adjugate_mul, ← val_single]
    congr 1
    funext j
    simp [Pi.single_apply, Matrix.one_apply, eq_comm]

theorem exists_hasSize_quotient : ∃ C, ∀ {a x D}, O.Holds x D D → x ≠ 0 → O.Holds (a * x) D D →
    O.HasSize a (C * (D + 1)) := by
  obtain ⟨C, hC⟩ := O.exists_holds_mul
  obtain ⟨C', hC'⟩ := O.exists_norm
  refine ⟨C' + C + 1, fun {a x D} h ne ha => ?_⟩
  obtain ⟨y, ne, hy, hz⟩ := hC' h ne
  have le : D + C' * (D + 1) + C ≤ (C' + C + 1) * (D + 1) := by linarith [Nat.zero_le (C * D)]
  refine ⟨y, ne, hy.mono (by omega) (by omega), fun i => ?_⟩
  obtain ⟨z, hz, eq⟩ := hz i
  rw [mul_left_comm, eq, ← mul_assoc]
  exact (hC ha hz).mono le le

theorem exists_of_isAlgebraic (σ : Type) [Finite σ] [Algebra (MvPolynomial σ ℤ) K]
    [FaithfulSMul (MvPolynomial σ ℤ) K] (s : Finset K)
    (h : ∀ a ∈ s, IsAlgebraic (MvPolynomial σ ℤ) a) :
    ∃ (O : Order K) (D : ℕ), ∀ a ∈ s, O.HasSize a D := by
  classical
  have := Fintype.ofFinite σ
  choose! c c0 integral using fun a ha => (h a ha).exists_integral_multiple
  let A := Algebra.adjoin (MvPolynomial σ ℤ) ((fun a => c a • a) '' s)
  obtain ⟨n, g, span⟩ := Submodule.fg_iff_exists_fin_generating_family.1
    (show A.toSubmodule.FG from fg_adjoin_of_finite (s.finite_toSet.image _)
      (Set.forall_mem_image.2 integral))
  have mem (i) : g i ∈ A := span.le (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨I, independent, maximal⟩ := exists_maximal_linearIndepOn (MvPolynomial σ ℤ) g
  have this (i) : ∃ y : MvPolynomial σ ℤ, y ≠ 0 ∧
      y • g i ∈ Submodule.span (MvPolynomial σ ℤ) (g '' I) := by
    by_cases hi : i ∈ I
    · exact ⟨1, one_ne_zero, Submodule.subset_span ⟨i, hi, by simp⟩⟩
    · exact maximal i hi
  choose b b0 hb using this
  obtain ⟨y, y0, hy⟩ : ∃ y : MvPolynomial σ ℤ, y ≠ 0 ∧ ∀ x ∈ A,
      ∃ v : I → MvPolynomial σ ℤ, ∑ i, v i • g i = y • x := by
    refine ⟨∏ i, b i, prod_ne_zero_iff.2 fun i _ => b0 i, fun x hx => ?_⟩
    rw [← Submodule.mem_span_range_iff_exists_fun, ← Set.image_eq_range]
    obtain ⟨w, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (span.ge hx)
    rw [smul_sum]
    refine sum_mem fun i _ => ?_
    rw [smul_comm, ← prod_erase_mul _ _ (mem_univ i), mul_smul]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (hb i))
  have y0' : algebraMap _ K y ≠ 0 := by simpa using y0
  have : Nonempty I := by
    obtain ⟨v, hv⟩ := hy 1 (one_mem _)
    by_contra! empty
    exact y0' (by simpa [Algebra.smul_def] using hv.symm)
  have sum (v : I → MvPolynomial σ ℤ) : ∑ i, algebraMap _ K (v i) * (algebraMap _ K y * g i) =
      algebraMap _ K y * ∑ i, v i • g i := by
    simp only [Algebra.smul_def, mul_sum, mul_left_comm]
  let O : Order K :=
    { σ, ι := I, θ := algebraMap _ K, e := fun i => algebraMap _ K y * g i
      independent := fun v hv => _root_.funext <| Fintype.linearIndependent_iff.1 independent v <|
        (mul_eq_zero.1 (sum v ▸ hv)).resolve_left y0'
      exists_mul := fun i j => (hy _ (mul_mem (mem i) (mem j))).imp fun v hv => by
        rw [sum, hv, Algebra.smul_def]; ring }
  refine ⟨O, ((eventually_all_finset s (l := atTop)).2 fun a ha => ?_).exists⟩
  have this (i : I) : ∃ v : I → MvPolynomial σ ℤ,
      ∑ k, algebraMap _ K (v k) * (algebraMap _ K y * g k) =
        algebraMap _ K (y * c a) * (a * (algebraMap _ K y * g i)) :=
    (hy _ (mul_mem (Algebra.subset_adjoin ⟨a, ha, rfl⟩) (mem i))).imp fun v hv => by
      rw [sum, hv]; simp only [Algebra.smul_def, map_mul]; ring
  filter_upwards [eventually_bounded (y * c a),
    eventually_all.2 fun i => O.eventually_holds (this i)] with D h h'
  exact ⟨y * c a, mul_ne_zero y0 (c0 a ha), h, h'⟩

theorem exists_hasSize [CharZero K] (s : Finset K) :
    ∃ (O : Order K) (D : ℕ), ∀ a ∈ s, O.HasSize a D := by
  obtain ⟨t, ht⟩ := (AlgebraicIndependent.matroid ℤ K).exists_isBasis (s : Set K) (by simp)
  obtain ⟨independent, sub, algebraic⟩ := AlgebraicIndependent.matroid_isBasis_iff.1 ht
  have : Finite t := s.finite_toSet.subset sub
  let : Algebra (MvPolynomial t ℤ) K := (aeval (R := ℤ) (Subtype.val : t → K)).toRingHom.toAlgebra
  have : FaithfulSMul (MvPolynomial t ℤ) K :=
    (faithfulSMul_iff_algebraMap_injective ..).2 independent
  refine exists_of_isAlgebraic t s fun a ha => ?_
  have independent : AlgebraicIndependent ℤ (Subtype.val : t → K) := independent
  have h := algebraic a ha
  rw [← Subtype.range_val (s := t)] at h
  exact IsAlgebraic.of_ringHom_of_comp_eq independent.aevalEquiv (RingHom.id K) h
    independent.aevalEquiv.surjective Function.injective_id rfl

end Order

end FontaineMazurTheory.Traces.Size
