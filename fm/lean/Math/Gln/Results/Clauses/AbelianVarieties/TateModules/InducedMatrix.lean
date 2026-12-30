import Gln.Results.Clauses.AbelianVarieties.Statements.GaloisSteps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open CategoryTheory AlgebraicGeometry MonObj NumberField Matrix

namespace InducedTateMatrix
variable {ℓ : ℕ} [Fact ℓ.Prime] {H : Type} [AddGroup H] {n m : ℕ}

theorem exists_split (c : ℚ_[ℓ]) : ∃ (a k : ℕ) (z : ℚ_[ℓ]), ‖z‖ ≤ 1 ∧ c = a * ((ℓ : ℚ_[ℓ]) ^ k)⁻¹ + z := by
  have hp : (1 : ℝ) < ℓ := by exact_mod_cast (Fact.out : ℓ.Prime).one_lt
  have h0 : (ℓ : ℚ_[ℓ]) ≠ 0 := by exact_mod_cast (Fact.out : ℓ.Prime).ne_zero
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ‖c‖ hp
  have hy : ‖(ℓ : ℚ_[ℓ]) ^ k * c‖ ≤ 1 := by
    rw [norm_mul, norm_pow, Padic.norm_p, inv_pow, inv_mul_le_iff₀ (by positivity), _root_.mul_one]
    exact hk.le
  obtain ⟨y, hy'⟩ : ∃ y : ℤ_[ℓ], (y : ℚ_[ℓ]) = (ℓ : ℚ_[ℓ]) ^ k * c := ⟨⟨_, hy⟩, rfl⟩
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 (PadicInt.appr_spec k y)
  refine ⟨PadicInt.appr y k, k, z, z.2, ?_⟩
  have h := congrArg (fun t : ℤ_[ℓ] => (t : ℚ_[ℓ])) hz
  simp only [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast, PadicInt.coe_sub, hy'] at h
  have hk0 : (ℓ : ℚ_[ℓ]) ^ k ≠ 0 := pow_ne_zero _ h0
  field_simp
  linear_combination -h

theorem matrix_unique (q : (Fin m → ℚ_[ℓ]) →+ H) (hq : ∀ x, q x = 0 ↔ ∀ i, ‖x i‖ ≤ 1) (M M' : Matrix (Fin m) (Fin n) ℚ_[ℓ])
    (h : ∀ x, q (M *ᵥ x) = q (M' *ᵥ x)) : M = M' := by
  have hD : ∀ x i, ‖((M - M') *ᵥ x) i‖ ≤ 1 := fun x => (hq _).1 (by rw [sub_mulVec, map_sub, h, sub_self])
  ext i j
  by_contra hne
  have hne' : (M - M') i j ≠ 0 := by simpa [sub_eq_zero] using hne
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm ℚ_[ℓ]
  have := hD (Pi.single j (c / (M - M') i j)) i
  rw [mulVec_single] at this
  simp only [Pi.smul_apply, col_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] at this
  rw [mul_div_cancel₀ _ hne'] at this
  exact absurd hc (not_lt.2 this)

theorem exists_column (q : (Fin m → ℚ_[ℓ]) →+ H) (hq : ∀ x, q x = 0 ↔ ∀ i, ‖x i‖ ≤ 1) (y : ℕ → H) (h0 : y 0 = 0)
    (hy : ∀ k, ℓ • y (k + 1) = y k) (hr : ∀ k, ∃ w, q w = y k) : ∃ w, ∀ k, q (((ℓ : ℚ_[ℓ]) ^ k)⁻¹ • w) = y k := by
  have hl : (ℓ : ℚ_[ℓ]) ≠ 0 := by exact_mod_cast (Fact.out : ℓ.Prime).ne_zero
  let C : ℕ → Set (Fin m → ℚ_[ℓ]) := fun k => {w | q (((ℓ : ℚ_[ℓ]) ^ k)⁻¹ • w) = y k}
  have key : (⋂ k, C k).Nonempty := by
    refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C (fun k w hw => ?_) (fun k => ?_) ?_ (fun k => ?_)
    · have hw' : q (((ℓ : ℚ_[ℓ]) ^ (k + 1))⁻¹ • w) = y (k + 1) := hw
      change q _ = y k
      rw [← hy, ← hw', ← map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ_[ℓ], smul_smul]
      congr 2
      rw [pow_succ]
      field_simp
    · obtain ⟨w, hw⟩ := hr k
      refine ⟨(ℓ : ℚ_[ℓ]) ^ k • w, ?_⟩
      change q _ = y k
      rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hl), one_smul, hw]
    · have : C 0 = Metric.closedBall 0 1 := by
        ext w
        simp [C, h0, hq, pi_norm_le_iff_of_nonneg]
      rw [this]
      exact isCompact_closedBall _ _
    · obtain ⟨v, hv⟩ := hr k
      have : C k = ⋂ i, {w | ‖(((ℓ : ℚ_[ℓ]) ^ k)⁻¹ • w - v) i‖ ≤ 1} := by
        ext w
        simp only [C, Set.mem_ofPred_eq, Set.mem_iInter]
        rw [← hq, map_sub, hv, sub_eq_zero]
      rw [this]
      exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
  obtain ⟨w, hw⟩ := key
  exact ⟨w, fun k => Set.mem_iInter.1 hw k⟩

theorem exists_matrix (q : (Fin m → ℚ_[ℓ]) →+ H) (hq : ∀ x, q x = 0 ↔ ∀ i, ‖x i‖ ≤ 1) (f : (Fin n → ℚ_[ℓ]) →+ H)
    (hf : ∀ x, (∀ i, ‖x i‖ ≤ 1) → f x = 0) (hr : ∀ x, ∃ w, q w = f x) :
    ∃ M : Matrix (Fin m) (Fin n) ℚ_[ℓ], ∀ x, q (M *ᵥ x) = f x := by
  have hl : (ℓ : ℚ_[ℓ]) ≠ 0 := by exact_mod_cast (Fact.out : ℓ.Prime).ne_zero
  have hs : ∀ (j : Fin n) (z : ℚ_[ℓ]), ‖z‖ ≤ 1 → f (Pi.single j z) = 0 := fun j z hz => hf _ fun i => by
    by_cases h : i = j
    · subst h; simpa using hz
    · simp [h]
  have hcol : ∀ j : Fin n, ∃ w, ∀ k, q (((ℓ : ℚ_[ℓ]) ^ k)⁻¹ • w) = f (Pi.single j ((ℓ : ℚ_[ℓ]) ^ k)⁻¹) := fun j => by
    refine exists_column q hq _ (hs j _ (by simp)) (fun k => ?_) fun k => hr _
    rw [← map_nsmul, ← Pi.single_smul', nsmul_eq_mul]
    congr 2
    rw [pow_succ]
    field_simp
  choose w hw using hcol
  have hw0 : ∀ j i, ‖w j i‖ ≤ 1 := fun j => (hq _).1 (by simpa [hs j 1 (by simp)] using hw j 0)
  have hc : ∀ j (c : ℚ_[ℓ]), q (c • w j) = f (Pi.single j c) := fun j c => by
    obtain ⟨a, k, z, hz, rfl⟩ := exists_split c
    have hz' : q (z • w j) = 0 := (hq _).2 fun i => by
      rw [Pi.smul_apply, norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans (hw0 j i)
    rw [add_smul, map_add, hz', Pi.single_add, map_add, hs j z hz, mul_smul, Nat.cast_smul_eq_nsmul, map_nsmul, hw, ← nsmul_eq_mul,
      Pi.single_smul', map_nsmul]
  refine ⟨Matrix.of fun i j => w j i, fun x => ?_⟩
  let g : (Fin n → ℚ_[ℓ]) →+ H := q.comp (Matrix.mulVecLin (Matrix.of fun i j => w j i)).toAddMonoidHom
  have hx : x ∈ g.eqLocus f := by
    rw [← Finset.univ_sum_single x]
    refine AddSubgroup.sum_mem _ fun j _ => ?_
    change q (Matrix.of (fun i j => w j i) *ᵥ Pi.single j (x j)) = f _
    rw [← hc]
    congr 1
    ext i
    simp [mul_comm]
  exact hx

variable {K : Type} [Field K]

def coord {A : AbelianVariety K} (T : Tate ℓ A) : (Fin T.N → ℚ_[ℓ]) →+ Additive (specAlong (algebraMap K (AlgebraicClosure K)) ⟶ A.X) :=
  AddMonoidHom.mk' (fun x => Additive.ofMul (T.p (.ofAdd x))) fun a b => by rw [ofAdd_add, map_mul, ofMul_mul]

theorem coord_ker {A : AbelianVariety K} (T : Tate ℓ A) (x) : coord T x = 0 ↔ ∀ i, ‖x i‖ ≤ 1 := T.ker x

theorem unique {A : AbelianVariety K} (T : Tate ℓ A) (M M' : Matrix (Fin T.N) (Fin n) ℚ_[ℓ])
    (h : ∀ x, T.p (.ofAdd (M *ᵥ x)) = T.p (.ofAdd (M' *ᵥ x))) : M = M' :=
  matrix_unique (coord T) (coord_ker T) M M' fun x => congrArg Additive.ofMul (h x)

theorem exists_induces [NumberField K] {A B : AbelianVariety K} (S : Tate ℓ A) (T : Tate ℓ B) (φ : A.X ⟶ B.X) [IsMonHom φ] : ∃ M, S.Induces T φ M := by
  let f : (Fin S.N → ℚ_[ℓ]) →+ Additive (specAlong (algebraMap K (AlgebraicClosure K)) ⟶ B.X) :=
    AddMonoidHom.mk' (fun x => Additive.ofMul (S.p (.ofAdd x) ≫ φ)) fun a b => by rw [ofAdd_add, map_mul, MonObj.mul_comp, ofMul_mul]
  obtain ⟨M, hM⟩ := exists_matrix (coord T) (coord_ker T) f
    (fun x hx => by
      change S.p (.ofAdd x) ≫ φ = 1
      rw [(S.ker x).2 hx, MonObj.one_comp])
    (fun x => by
      obtain ⟨k, hk⟩ := (S.range (S.p (.ofAdd x))).1 ⟨_, rfl⟩
      obtain ⟨w, hw⟩ := (T.range (S.p (.ofAdd x) ≫ φ)).2 ⟨k, by rw [← MonObj.pow_comp, hk, MonObj.one_comp]⟩
      exact ⟨w.toAdd, congrArg Additive.ofMul hw⟩)
  exact ⟨M, fun x => congrArg Additive.toMul (hM x)⟩

end InducedTateMatrix

theorem induced : St_induced := by
  intro K _ _ ℓ _ A B S T φ hφ
  refine ⟨?_, fun M hM σ => ?_, fun ψ M M' hM hM' x => ?_⟩
  · obtain ⟨M, hM⟩ := InducedTateMatrix.exists_induces S T φ
    exact ⟨M, hM, fun M' hM' => InducedTateMatrix.unique T _ _ fun x => (hM' x).trans (hM x).symm⟩
  · refine InducedTateMatrix.unique T _ _ fun x => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, hM]
    apply Over.OverMorphism.ext
    rw [T.gal, hM, Over.comp_left, Over.comp_left, S.gal, Category.assoc]
  · rw [add_mulVec, ofAdd_add, map_mul, hM, hM', MonObj.comp_mul]

end MainClauses.AbelianCuspForms
