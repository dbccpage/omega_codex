import Gln.Reciprocity.RegularWeight.Adeles.UnitaryGroup.Rank
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.LocalData
import Mathlib
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open Matrix
noncomputable section
namespace IwahoriModel
namespace IwahoriLevelReduction
open UnitaryShimuraModels
variable {k : Type} [Field k] [NumberField k] {w : FinitePlace₂ k} {N : ℕ}

def IsIntegralEchelonPair (W : Submodule (Kw w) (Fin N → Kw w)) (P : Finset (Fin N)) (U U' : Matrix (Fin N) (Fin N) (Kw w)) :
    Prop :=
  U * U' = 1 ∧ U' * U = 1 ∧ IsIntegralMatrix₅ U ∧ IsIntegralMatrix₅ U' ∧ ∀ x, (∀ i ∉ P, (U' *ᵥ x) i = 0) → x ∈ W

theorem integralMatrix_mul_echelon {A B : Matrix (Fin N) (Fin N) (Kw w)} (hA : IsIntegralMatrix₅ A) (hB : IsIntegralMatrix₅ B) : IsIntegralMatrix₅ (A * B) :=
  fun i j => by
  rw [Matrix.mul_apply]
  refine Valuation.map_sum_le _ fun l _ => ?_
  rw [map_mul]
  exact (mul_le_mul' (hA i l) (hB l j)).trans (by rw [one_mul])

theorem val_single_le (j a : Fin N) : Valued.v ((Pi.single j (1 : Kw w) : Fin N → Kw w) a) ≤ 1 := by
  rw [Pi.single_apply]; split_ifs <;> simp

def columnElementaryMatrix (u : Fin N → Kw w) (j : Fin N) (s : Kw w) : Matrix (Fin N) (Fin N) (Kw w) :=
  1 + s • vecMulVec (u - Pi.single j 1) (Pi.single j 1)

theorem columnElementaryMatrix_zero (u : Fin N → Kw w) (j : Fin N) : columnElementaryMatrix u j 0 = 1 := by simp [columnElementaryMatrix]

theorem columnElementaryMatrix_mul (u : Fin N → Kw w) (j : Fin N) (hu : u j = 1) (s t : Kw w) :
    columnElementaryMatrix u j s * columnElementaryMatrix u j t = columnElementaryMatrix u j (s + t) := by
  have hB : vecMulVec (u - Pi.single j 1) (Pi.single j (1 : Kw w)) *
      vecMulVec (u - Pi.single j 1) (Pi.single j 1) = 0 := by
    ext a b
    simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.zero_apply]
    rw [Finset.sum_eq_single j]
    · simp [hu]
    · intro l _ hl; simp [Pi.single_apply, hl]
    · simp
  simp only [columnElementaryMatrix, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.smul_mul,
    Matrix.mul_smul, hB, smul_zero, add_smul]
  abel_nf

theorem integral_columnElementaryMatrix (u : Fin N → Kw w) (j : Fin N) (hu : ∀ i, Valued.v (u i) ≤ 1) (s : Kw w)
    (hs : Valued.v s ≤ 1) : IsIntegralMatrix₅ (columnElementaryMatrix u j s) := fun a b => by
  simp only [columnElementaryMatrix, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
  refine Valuation.map_add_le _ ?_ ?_
  · rw [Matrix.one_apply]; split_ifs <;> simp
  · rw [map_mul, map_mul]
    exact mul_le_one' hs (mul_le_one' (Valuation.map_sub_le _ (hu a) (val_single_le j a)) (val_single_le j b))

theorem columnElementaryMatrix_mulVec (u : Fin N → Kw w) (j : Fin N) (s : Kw w) (z : Fin N → Kw w) :
    columnElementaryMatrix u j s *ᵥ z = z + (s * z j) • (u - Pi.single j 1) := by
  rw [columnElementaryMatrix, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec,
    single_one_dotProduct]
  ext a
  simp only [Pi.add_apply, Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul]
  ring_nf

theorem exists_echelon_insert_pivot (W : Submodule (Kw w) (Fin N → Kw w)) (P : Finset (Fin N)) (U U' : Matrix (Fin N) (Fin N) (Kw w))
    (h : IsIntegralEchelonPair W P U U') (y : Fin N → Kw w) (hy : U *ᵥ y ∈ W) (i₀ : Fin N) (hi₀ : i₀ ∉ P) (hy0 : y i₀ ≠ 0) :
    ∃ j ∉ P, ∃ V V' : Matrix (Fin N) (Fin N) (Kw w), IsIntegralEchelonPair W (insert j P) V V' := by
  classical
  obtain ⟨h1, h2, hU, hU', h5⟩ := h
  set v : Fin N → Kw w := fun i => if i ∈ P then 0 else y i with hv
  set r : Fin N → Kw w := fun i => if i ∈ P then y i else 0 with hr
  have hvr : v = y - r := by ext i; simp only [hv, hr, Pi.sub_apply]; split_ifs <;> simp
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i => Valued.v (v i)) ⟨i₀, Finset.mem_univ _⟩
  have hvi₀ : v i₀ = y i₀ := by simp [hv, hi₀]
  have hvj : v j ≠ 0 := by
    intro h0
    have := hj i₀ (Finset.mem_univ _)
    rw [h0, map_zero, hvi₀] at this
    exact hy0 ((Valuation.zero_iff _).1 (le_antisymm this zero_le))
  have hjP : j ∉ P := fun hm => hvj (by simp [hv, hm])
  set u : Fin N → Kw w := (v j)⁻¹ • v with hu
  have hu1 : u j = 1 := by simp [hu, hvj]
  have hui : ∀ i, Valued.v (u i) ≤ 1 := by
    intro i
    have hne : Valued.v (v j) ≠ 0 := (Valuation.ne_zero_iff _).2 hvj
    simp only [hu, Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀]
    rw [inv_mul_le_iff₀ (zero_lt_iff.2 hne), mul_one]
    exact hj i (Finset.mem_univ _)
  have hUr : U *ᵥ r ∈ W := h5 _ (fun i hi => by
    rw [Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]; simp [hr, hi])
  have hUu : U *ᵥ u ∈ W := by
    rw [hu, Matrix.mulVec_smul, hvr, Matrix.mulVec_sub]
    exact W.smul_mem _ (W.sub_mem hy hUr)
  refine ⟨j, hjP, U * columnElementaryMatrix u j 1, columnElementaryMatrix u j (-1) * U', ?_, ?_, integralMatrix_mul_echelon hU (integral_columnElementaryMatrix u j hui 1 (by simp)),
    integralMatrix_mul_echelon (integral_columnElementaryMatrix u j hui (-1) (by simp)) hU', ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (columnElementaryMatrix u j 1), columnElementaryMatrix_mul u j hu1, add_neg_cancel, columnElementaryMatrix_zero,
      Matrix.one_mul, h1]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc U', h2, Matrix.one_mul, columnElementaryMatrix_mul u j hu1, neg_add_cancel, columnElementaryMatrix_zero]
  intro x hx
  set z := U' *ᵥ x with hz
  have hx' : ∀ i ∉ insert j P, z i - z j * u i = 0 := by
    intro i hi
    have := hx i hi
    rw [← Matrix.mulVec_mulVec, ← hz, columnElementaryMatrix_mulVec] at this
    have hij : i ≠ j := fun e => hi (e ▸ Finset.mem_insert_self _ _)
    simpa [Pi.single_apply, hij, sub_eq_add_neg, mul_add, add_comm, add_left_comm, add_assoc] using this
  have hq : U *ᵥ (z - z j • u) ∈ W := h5 _ (fun i hi => by
    rw [Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]
    by_cases hij : i = j
    · subst hij; simp [hu1]
    · simpa using hx' i (by simp [hij, hi]))
  have hxe : x = U *ᵥ (z - z j • u) + z j • (U *ᵥ u) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_add_cancel, hz, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
  rw [hxe]
  exact W.add_mem hq (W.smul_mem _ hUu)

theorem isIntegralEchelonPair_empty (W : Submodule (Kw w) (Fin N → Kw w)) : IsIntegralEchelonPair W ∅ 1 1 := by
  refine ⟨by simp, by simp, fun a b => ?_, fun a b => ?_, fun x hx => ?_⟩
  · rw [Matrix.one_apply]; split_ifs <;> simp
  · rw [Matrix.one_apply]; split_ifs <;> simp
  · have : x = 0 := funext fun i => by simpa using hx i (Finset.notMem_empty i)
    rw [this]; exact W.zero_mem

theorem echelonP (W : Submodule (Kw w) (Fin N → Kw w)) :
    ∃ (P : Finset (Fin N)) (U U' : Matrix (Fin N) (Fin N) (Kw w)), IsIntegralEchelonPair W P U U' ∧
      ∀ x ∈ W, ∀ i ∉ P, (U' *ᵥ x) i = 0 := by
  classical
  let p : ℕ → Prop := fun n => ∃ (P : Finset (Fin N)) (U U' : Matrix (Fin N) (Fin N) (Kw w)),
    IsIntegralEchelonPair W P U U' ∧ P.card = n
  have hb : ∀ n, p n → n ≤ N := by
    rintro n ⟨P, -, -, -, rfl⟩; simpa using P.card_le_univ
  have h0 : p 0 := ⟨∅, 1, 1, isIntegralEchelonPair_empty W, rfl⟩
  obtain ⟨P, U, U', hI, hc⟩ := Nat.findGreatest_spec (Nat.zero_le N) h0
  refine ⟨P, U, U', hI, fun x hx i hi => by_contra fun hne => ?_⟩
  have hy : U *ᵥ (U' *ᵥ x) ∈ W := by rw [Matrix.mulVec_mulVec, hI.1, Matrix.one_mulVec]; exact hx
  obtain ⟨j, hj, V, V', hV⟩ := exists_echelon_insert_pivot W P U U' hI _ hy i hi hne
  have hp : p (P.card + 1) := ⟨_, _, _, hV, Finset.card_insert_of_notMem hj⟩
  have := Nat.le_findGreatest (hb _ hp) hp
  omega

theorem finrank_eq_card_of_echelonPair (W : Submodule (Kw w) (Fin N → Kw w)) (P : Finset (Fin N))
    (U U' : Matrix (Fin N) (Fin N) (Kw w)) (h : IsIntegralEchelonPair W P U U') (h2 : ∀ x ∈ W, ∀ i ∉ P, (U' *ᵥ x) i = 0) :
    Module.finrank (Kw w) W = P.card := by
  classical
  let f : W →ₗ[Kw w] (P → Kw w) :=
    LinearMap.funLeft (Kw w) (Kw w) (Subtype.val : P → Fin N) ∘ₗ U'.mulVecLin ∘ₗ W.subtype
  have hf : Function.Bijective f := by
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      have hz : U' *ᵥ (x : Fin N → Kw w) = 0 := funext fun i => by
        by_cases hi : i ∈ P
        · exact congr_fun hx ⟨i, hi⟩
        · exact h2 x x.2 i hi
      have : (x : Fin N → Kw w) = 0 := by
        rw [← Matrix.one_mulVec (x : Fin N → Kw w), ← h.1, ← Matrix.mulVec_mulVec, hz, Matrix.mulVec_zero]
      exact Subtype.ext this
    · intro g
      let z : Fin N → Kw w := fun i => if hi : i ∈ P then g ⟨i, hi⟩ else 0
      have hUz : U' *ᵥ (U *ᵥ z) = z := by rw [Matrix.mulVec_mulVec, h.2.1, Matrix.one_mulVec]
      refine ⟨⟨U *ᵥ z, h.2.2.2.2 _ fun i hi => by rw [hUz]; simp [z, hi]⟩, funext fun i => ?_⟩
      simp [f, LinearMap.funLeft, hUz, z]
  rw [(LinearEquiv.ofBijective f hf).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

theorem exPermFin (P : Finset (Fin N)) : ∃ σ : Fin N ≃ Fin N, ∀ i, σ i ∈ P ↔ (i : ℕ) < P.card := by
  classical
  have hle : P.card ≤ N := by simpa using P.card_le_univ
  have c1 : Fintype.card {i : Fin N // (i : ℕ) < P.card} = Fintype.card {i : Fin N // i ∈ P} := by
    rw [Fintype.card_subtype, Fin.card_filter_val_lt, Fintype.card_coe]; omega
  let e := Fintype.equivOfCardEq c1
  let f : {i : Fin N // ¬ (i : ℕ) < P.card} ≃ {i : Fin N // ¬ i ∈ P} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, c1])
  refine ⟨Equiv.subtypeCongr e f, fun i => ?_⟩
  by_cases hi : (i : ℕ) < P.card
  · have : Equiv.subtypeCongr e f i = e ⟨i, hi⟩ := by simp [Equiv.subtypeCongr, hi]
    rw [this]; simp [hi, (e ⟨i, hi⟩).2]
  · have : Equiv.subtypeCongr e f i = f ⟨i, hi⟩ := by simp [Equiv.subtypeCongr, hi]
    rw [this]; simp [hi, (f ⟨i, hi⟩).2]

theorem echelonFin (W : Submodule (Kw w) (Fin N → Kw w)) :
    ∃ U U' : Matrix (Fin N) (Fin N) (Kw w), U * U' = 1 ∧ U' * U = 1 ∧ IsIntegralMatrix₅ U ∧ IsIntegralMatrix₅ U' ∧
      ∀ x, x ∈ W ↔ ∀ i : Fin N, Module.finrank (Kw w) W ≤ (i : ℕ) → (U' *ᵥ x) i = 0 := by
  obtain ⟨P, U, U', h, h2⟩ := echelonP W
  obtain ⟨σ, hσ⟩ := exPermFin P
  refine ⟨U.submatrix id σ, U'.submatrix σ id, ?_, ?_, fun i j => h.2.2.1 i (σ j),
    fun i j => h.2.2.2.1 (σ i) j, ?_⟩
  · rw [Matrix.submatrix_mul_equiv, h.1, Matrix.submatrix_id_id]
  · rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, h.2.1, Matrix.submatrix_one_equiv]
  intro x
  rw [finrank_eq_card_of_echelonPair W P U U' h h2]
  have hv : ∀ i, (U'.submatrix σ id *ᵥ x) i = (U' *ᵥ x) (σ i) := fun i => rfl
  simp only [hv]
  constructor
  · intro hx i hi
    exact h2 x hx _ (fun hm => by have := (hσ i).1 hm; omega)
  · intro hx
    refine h.2.2.2.2 x fun k hk => ?_
    have := hx (σ.symm k) (by
      by_contra hlt
      push Not at hlt
      exact hk (by simpa using (hσ (σ.symm k)).2 hlt))
    simpa using this
end IwahoriLevelReduction
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open Matrix
noncomputable section
namespace IwahoriModel
namespace IwahoriLevelReduction
open UnitaryShimuraModels
variable {k : Type} [Field k] [NumberField k] {w : FinitePlace₂ k} {N : ℕ}

theorem exUnif (w : FinitePlace₂ k) (m : ℕ) : ∃ a : Kw w, Valued.v a = WithZero.exp (-(m : ℤ)) := by
  obtain ⟨π, hπ⟩ := IsDedekindDomain.HeightOneSpectrum.intValuation_exists_uniformizer w
  refine ⟨algebraMap k (Kw w) (algebraMap (NumberField.RingOfIntegers k) k π) ^ m, ?_⟩
  have hv : Valued.v (algebraMap k (Kw w) (algebraMap (NumberField.RingOfIntegers k) k π)) =
      w.valuation k (algebraMap (NumberField.RingOfIntegers k) k π) :=
    IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w _
  rw [map_pow, hv, w.valuation_of_algebraMap, hπ, ← WithZero.exp_nsmul]
  congr 1; simp

theorem echelonW' (W : Submodule (Kw w) (Fin N → Kw w)) :
    ∃ U U' : Matrix (Fin N) (Fin N) (Kw w), U * U' = 1 ∧ U' * U = 1 ∧ IsIntegralMatrix₅ U ∧ IsIntegralMatrix₅ U' ∧
      ∀ x, x ∈ W ↔ ∀ i : Fin N, Module.finrank (Kw w) W ≤ (i : ℕ) → (U' *ᵥ x) i = 0 :=
  echelonFin W

theorem echelonW (W : Submodule (Kw w) (Fin N → Kw w)) :
    ∃ (U U' : Matrix (Fin N) (Fin N) (Kw w)) (P : Finset (Fin N)), U * U' = 1 ∧ U' * U = 1 ∧ IsIntegralMatrix₅ U ∧ IsIntegralMatrix₅ U' ∧
      ∀ x, x ∈ W ↔ ∀ i ∉ P, (U' *ᵥ x) i = 0 := by
  obtain ⟨U, U', h1, h2, h3, h4, h5⟩ := echelonW' W
  exact ⟨U, U', Finset.univ.filter (fun i : Fin N => (i : ℕ) < Module.finrank (Kw w) W), h1, h2, h3, h4,
    fun x => (h5 x).trans ⟨fun h i hi => h i (by simpa using hi), fun h i hi => h i (by simpa using hi)⟩⟩

theorem integralMatrix_mul₂ {A B : Matrix (Fin N) (Fin N) (Kw w)} (hA : IsIntegralMatrix₅ A) (hB : IsIntegralMatrix₅ B) : IsIntegralMatrix₅ (A * B) := fun i j => by
  rw [Matrix.mul_apply]
  refine Valuation.map_sum_le _ fun l _ => ?_
  rw [map_mul]
  exact (mul_le_mul' (hA i l) (hB l j)).trans (by rw [one_mul])

theorem exLine0 (W W' : Submodule (Kw w) (Fin N → Kw w))
    (hr : Module.finrank (Kw w) W = Module.finrank (Kw w) W') :
    ∃ Y Y' : Matrix (Fin N) (Fin N) (Kw w), Y * Y' = 1 ∧ Y' * Y = 1 ∧ IsIntegralMatrix₅ Y ∧ IsIntegralMatrix₅ Y' ∧
      W' = W.comap Y.mulVecLin := by
  obtain ⟨U, U', u1, u2, hU, hU', hW⟩ := echelonW' W
  obtain ⟨V, V', v1, v2, hV, hV', hW'⟩ := echelonW' W'
  refine ⟨U * V', V * U', ?_, ?_, integralMatrix_mul₂ hU hV', integralMatrix_mul₂ hV hU', ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc V', v2, Matrix.one_mul, u1]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc U', u2, Matrix.one_mul, v1]
  ext x
  rw [Submodule.mem_comap, Matrix.mulVecLin_apply, hW, hW', hr]
  simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, u2, Matrix.one_mul]

def valuationCongruenceIdeal (w : FinitePlace₂ k) (m : ℕ) : Ideal (Valued.v : Valuation (Kw w) (WithZero (Multiplicative ℤ))).integer where
  carrier := {x | Valued.v (x : Kw w) ≤ WithZero.exp (-(m : ℤ))}
  zero_mem' := by simp
  add_mem' := fun {a b} ha hb => by
    show Valued.v ((a : Kw w) + b) ≤ _
    exact (Valued.v.map_add _ _).trans (max_le ha hb)
  smul_mem' := fun c x hx => by
    show Valued.v ((c : Kw w) * x) ≤ _
    rw [map_mul]
    exact (mul_le_mul' c.2 hx).trans (by rw [one_mul])

theorem invCong {m : ℕ} (hm : 0 < m) (A : Matrix (Fin N) (Fin N) (Kw w))
    (hA : ∀ i j, Valued.v (A i j) ≤ WithZero.exp (-(m : ℤ))) :
    ∃ Y : Matrix (Fin N) (Fin N) (Kw w), (1 - A) * Y = 1 ∧ Y * (1 - A) = 1 ∧ IsIntegralMatrix₅ Y ∧
      ∀ i j, Valued.v ((Y - 1) i j) ≤ WithZero.exp (-(m : ℤ)) := by
  have lt1 : WithZero.exp (-(m : ℤ)) < 1 := by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
  let AO : Matrix (Fin N) (Fin N) (Valued.v : Valuation (Kw w) (WithZero (Multiplicative ℤ))).integer :=
    fun i j => ⟨A i j, (hA i j).trans lt1.le⟩
  let B := 1 - AO
  have hB : B.map (Subring.subtype _) = 1 - A := by
    ext i j
    simp only [B, Matrix.map_apply, Matrix.sub_apply, map_sub, Matrix.one_apply]
    split_ifs <;> simp [AO]
  have hd : B.det - 1 ∈ valuationCongruenceIdeal w m := by
    rw [← Ideal.Quotient.eq, map_one, RingHom.map_det]
    have : (Ideal.Quotient.mk (valuationCongruenceIdeal w m)).mapMatrix AO = 0 := by
      ext i j
      exact Ideal.Quotient.eq_zero_iff_mem.2 (by show Valued.v (A i j) ≤ _; exact hA i j)
    simp only [B, map_sub, map_one, this, sub_zero, det_one]
  have hv : Valued.v ((B.det : _) : Kw w) = 1 := by
    have e : Valued.v (((B.det : _) : Kw w) - 1) < Valued.v (1 : Kw w) := by
      rw [map_one]; exact lt_of_le_of_lt (show Valued.v (((B.det : _) : Kw w) - 1) ≤ _ from hd) lt1
    exact Valuation.map_eq_of_sub_lt _ e |>.trans (map_one _)
  have hu : IsUnit B.det := (Valuation.integer.integers _).isUnit_of_one
    (isUnit_iff_ne_zero.2 fun h => by simp [show ((B.det : _) : Kw w) = 0 from h] at hv) hv
  refine ⟨B⁻¹.map (Subring.subtype _), ?_, ?_, fun i j => (B⁻¹ i j).2, ?_⟩
  · rw [← hB, ← Matrix.map_mul, Matrix.mul_nonsing_inv _ hu, Matrix.map_one _ (map_zero _) (map_one _)]
  · rw [← hB, ← Matrix.map_mul, Matrix.nonsing_inv_mul _ hu, Matrix.map_one _ (map_zero _) (map_one _)]
  · intro i j
    have e : B⁻¹.map (Subring.subtype _) - 1 = B⁻¹.map (Subring.subtype _) * A := by
      have h2 : B⁻¹.map (Subring.subtype _) * (1 - A) = 1 := by
        rw [← hB, ← Matrix.map_mul, Matrix.nonsing_inv_mul _ hu, Matrix.map_one _ (map_zero _) (map_one _)]
      rw [Matrix.mul_sub, Matrix.mul_one] at h2
      rw [← h2, sub_sub_cancel]
    rw [e, Matrix.mul_apply]
    refine Valuation.map_sum_le _ fun l _ => ?_
    rw [map_mul]
    exact (mul_le_mul' (B⁻¹ i l).2 (hA l j)).trans (by rw [one_mul])

theorem exLine (m : ℕ) (W W' : Submodule (Kw w) (Fin N → Kw w))
    (hr : Module.finrank (Kw w) W = Module.finrank (Kw w) W')
    (h : ∀ y : Fin N → Kw w, (∀ i, Valued.v (y i) ≤ WithZero.exp (m : ℤ)) →
      ((∃ a ∈ W, ∃ z, IntV z ∧ y = a + z) ↔ ∃ a ∈ W', ∃ z, IntV z ∧ y = a + z)) :
    ∃ Y Y' : Matrix (Fin N) (Fin N) (Kw w), Y * Y' = 1 ∧ Y' * Y = 1 ∧ IsIntegralMatrix₅ Y ∧ IsIntegralMatrix₅ Y' ∧
      (∀ i j, Valued.v ((Y - 1) i j) ≤ WithZero.exp (-(m : ℤ))) ∧ W' = W.comap Y.mulVecLin := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain ⟨Y, Y', h1, h2, h3, h4, h5⟩ := exLine0 W W' hr
    refine ⟨Y, Y', h1, h2, h3, h4, fun i j => ?_, h5⟩
    rw [Matrix.sub_apply, Matrix.one_apply]
    refine (Valuation.map_sub _ _ _).trans (max_le ((h3 i j).trans (by simp)) ?_)
    split_ifs <;> simp
  obtain ⟨U, U', P, u1, u2, hU, hU', hW⟩ := echelonW W
  obtain ⟨ϖ, hϖ⟩ := exUnif w m
  have hϖ0 : ϖ ≠ 0 := fun e => WithZero.exp_ne_zero (by rw [← hϖ, e, map_zero])
  have col : ∀ k ∈ P, (fun i => U i k) ∈ W := fun k hk => (hW _).2 fun i hi => by
    show ∑ j, U' i j * U j k = 0
    rw [← Matrix.mul_apply, u2, Matrix.one_apply_ne (fun e => hi (by rw [e]; exact hk))]
  have hz : ∀ k, ∃ z : Fin N → Kw w, IntV z ∧ (k ∈ P → (fun i => U i k) - ϖ • z ∈ W') := by
    intro k
    by_cases hk : k ∈ P
    · have hy : ∀ i, Valued.v ((ϖ⁻¹ • fun i => U i k) i) ≤ WithZero.exp (m : ℤ) := fun i => by
        rw [Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀, hϖ, ← WithZero.exp_neg, neg_neg]
        exact (mul_le_mul' le_rfl (hU i k)).trans (by rw [mul_one])
      obtain ⟨a, ha, z, hz, e⟩ := (h _ hy).1 ⟨_, W.smul_mem _ (col k hk), 0, fun i => by simp, by rw [add_zero]⟩
      refine ⟨z, hz, fun _ => ?_⟩
      have ea : a = ϖ⁻¹ • (fun i => U i k) - z := by rw [e]; abel
      have : (fun i => U i k) - ϖ • z = ϖ • a := by
        rw [ea, smul_sub, smul_smul, mul_inv_cancel₀ hϖ0, one_smul]
      rw [this]; exact W'.smul_mem _ ha
    · exact ⟨0, fun i => by simp, fun h => (hk h).elim⟩
  choose Z hZi hZ using hz
  let A : Matrix (Fin N) (Fin N) (Kw w) := (ϖ • Matrix.of fun i k => Z k i) * U'
  have hA : ∀ i j, Valued.v (A i j) ≤ WithZero.exp (-(m : ℤ)) := fun i j => by
    simp only [A, Matrix.mul_apply]
    refine Valuation.map_sum_le _ fun l _ => ?_
    rw [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, map_mul, map_mul, hϖ]
    calc _ ≤ WithZero.exp (-(m : ℤ)) * 1 * 1 := mul_le_mul' (mul_le_mul' le_rfl (hZi l i)) (hU' l j)
      _ = _ := by rw [mul_one, mul_one]
  obtain ⟨Y, y1, y2, hY, hY1⟩ := invCong hm A hA
  have le1 : WithZero.exp (-(m : ℤ)) ≤ 1 := by rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega
  refine ⟨Y, 1 - A, y2, y1, hY, fun i j => ?_, hY1, ?_⟩
  · rw [Matrix.sub_apply]
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ((hA i j).trans le1))
    rw [Matrix.one_apply]; split_ifs <;> simp
  have AU : (1 - A) * U = U - ϖ • Matrix.of fun i k => Z k i := by
    simp only [A, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, u2, Matrix.mul_one]
  have hs : ∀ (M : Matrix (Fin N) (Fin N) (Kw w)) (c : Fin N → Kw w), (∀ i ∉ P, c i = 0) →
      M *ᵥ c = ∑ k ∈ P, c k • fun i => M i k := fun M c hc => by
    ext i
    rw [Finset.sum_apply]
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.sum_subset (Finset.subset_univ P) (fun k _ hk => by rw [hc k hk, mul_zero])]
    exact congrArg _ (Finset.sum_congr rfl fun k _ => mul_comm _ _)
  have sub : W.map (1 - A).mulVecLin ≤ W' := by
    rintro _ ⟨x, hx, rfl⟩
    have ex : (1 - A) *ᵥ x = (U - ϖ • Matrix.of fun i k => Z k i) *ᵥ (U' *ᵥ x) := by
      rw [← AU, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec x U U', u1, Matrix.one_mulVec]
    rw [Matrix.mulVecLin_apply, ex, hs _ _ ((hW x).1 hx)]
    refine Submodule.sum_mem _ fun k hk => W'.smul_mem _ ?_
    convert hZ k hk using 1
    funext i
    simp [Matrix.sub_apply, Matrix.smul_apply]
  have inj : Function.Injective (1 - A).mulVecLin := fun x y e => by
    have := congrArg (Y *ᵥ ·) e
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, y2, Matrix.one_mulVec] at this
    exact this
  have eqW : W.map (1 - A).mulVecLin = W' := Submodule.eq_of_le_of_finrank_eq sub (by
    rw [← hr]; exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ inj W)).symm)
  ext x
  rw [← eqW, Submodule.mem_comap, Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, y2, Matrix.one_mulVec]
    exact hy
  · intro hx
    exact ⟨_, hx, by simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, y1, Matrix.one_mulVec]⟩
end IwahoriLevelReduction
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open scoped TensorProduct
open Polynomial
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂.KernelCotangentCokernel

section
variable {S : Type} [CommRing S] {V : Type} [AddCommGroup V] [Module S V]

theorem eig_bezout (c0 : S) (q : S[X]) (hu : IsUnit (q.eval c0)) :
    ∃ a : S[X], a * (X - C c0) + C (hu.unit⁻¹ : Sˣ).1 * q = 1 := by
  have hr : (X - C c0) * ((q - C (q.eval c0)) /ₘ (X - C c0)) = q - C (q.eval c0) :=
    (mul_divByMonic_eq_iff_isRoot).2 (by simp)
  refine ⟨-(C (hu.unit⁻¹ : Sˣ).1 * ((q - C (q.eval c0)) /ₘ (X - C c0))), ?_⟩
  have h1 : C (hu.unit⁻¹ : Sˣ).1 * C (q.eval c0) = 1 := by
    rw [← C_mul]; simp
  linear_combination (-(C (hu.unit⁻¹ : Sˣ).1)) * hr + h1

def eigProj (A : Module.End S V) (q : S[X]) (u : S) : Module.End S V := u • aeval A q

theorem eig_range (A : Module.End S V) (c0 : S) (q : S[X]) (hp : aeval A ((X - C c0) * q) = 0) (u : S) (v : V) :
    eigProj A q u v ∈ LinearMap.ker (A - c0 • (1 : Module.End S V)) := by
  have h : (A - c0 • (1 : Module.End S V)) * aeval A q = 0 := by
    rw [← hp, map_mul]; congr 1; simp [Algebra.algebraMap_eq_smul_one]
  simp only [LinearMap.mem_ker, eigProj, LinearMap.smul_apply, map_smul]
  rw [← Module.End.mul_apply, h, LinearMap.zero_apply, smul_zero]

theorem eig_id (A : Module.End S V) (c0 : S) (q : S[X]) (hu : IsUnit (q.eval c0)) (a : S[X])
    (ha : a * (X - C c0) + C (hu.unit⁻¹ : Sˣ).1 * q = 1) :
    aeval A a * (A - c0 • (1 : Module.End S V)) + eigProj A q (hu.unit⁻¹ : Sˣ).1 = 1 := by
  have := congrArg (aeval A) ha
  simp only [map_add, map_mul, map_sub, aeval_X, aeval_C, map_one] at this
  simpa [eigProj, Algebra.algebraMap_eq_smul_one, smul_mul_assoc] using this
end

section
variable {S : Type} [CommRing S] {V : Type} [AddCommGroup V] [Module S V] (W : Type) [AddCommGroup W] [Module S W]

structure SimpleEigenData (V : Type) [AddCommGroup V] [Module S V] where
  A : Module.End S V
  c0 : S
  q : S[X]
  hp : aeval A ((X - C c0) * q) = 0
  hu : IsUnit (q.eval c0)

variable (E : SimpleEigenData (S := S) V)

abbrev SimpleEigenData.P : Submodule S V := LinearMap.ker (E.A - E.c0 • (1 : Module.End S V))

def SimpleEigenData.ret : V →ₗ[S] E.P :=
  LinearMap.codRestrict E.P (eigProj E.A E.q (E.hu.unit⁻¹ : Sˣ).1) (eig_range E.A E.c0 E.q E.hp _)

theorem SimpleEigenData.proj_eq : E.P.subtype ∘ₗ E.ret = eigProj E.A E.q (E.hu.unit⁻¹ : Sˣ).1 := rfl

theorem SimpleEigenData.ret_sub : E.ret ∘ₗ E.P.subtype = LinearMap.id := by
  obtain ⟨a, ha⟩ := eig_bezout E.c0 E.q E.hu
  have hi := eig_id E.A E.c0 E.q E.hu a ha
  ext ⟨v, hv⟩
  have h0 : (E.A - E.c0 • (1 : Module.End S V)) v = 0 := hv
  have := congrArg (fun T : Module.End S V => T v) hi
  simp only [LinearMap.add_apply, Module.End.mul_apply, h0, map_zero, zero_add, Module.End.one_apply] at this
  simpa [SimpleEigenData.ret] using this

theorem SimpleEigenData.inj : Function.Injective (E.P.subtype.lTensor W) := by
  intro s t h
  have := congrArg (E.ret.lTensor W) h
  rwa [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, E.ret_sub,
    LinearMap.lTensor_id, LinearMap.id_apply, LinearMap.id_apply] at this

theorem SimpleEigenData.ker_tensor (t : W ⊗[S] V) (ht : (E.A - E.c0 • (1 : Module.End S V)).lTensor W t = 0) :
    E.P.subtype.lTensor W (E.ret.lTensor W t) = t := by
  obtain ⟨a, ha⟩ := eig_bezout E.c0 E.q E.hu
  have hi := congrArg (fun T : Module.End S V => T.lTensor W t) (eig_id E.A E.c0 E.q E.hu a ha)
  simp only [LinearMap.lTensor_add, LinearMap.add_apply, Module.End.mul_eq_comp, LinearMap.lTensor_comp,
    LinearMap.comp_apply, ht, map_zero, zero_add, Module.End.one_eq_id, LinearMap.lTensor_id,
    LinearMap.id_apply] at hi
  have ht' : (E.A - E.c0 • LinearMap.id).lTensor W t = 0 := ht
  rw [ht', map_zero, zero_add] at hi
  rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, E.proj_eq]
  exact hi

theorem SimpleEigenData.sub_ker (s : W ⊗[S] E.P) :
    (E.A - E.c0 • (1 : Module.End S V)).lTensor W (E.P.subtype.lTensor W s) = 0 := by
  rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
  have : (E.A - E.c0 • (1 : Module.End S V)) ∘ₗ E.P.subtype = 0 := by
    ext ⟨v, hv⟩; exact hv
  rw [this, LinearMap.lTensor_zero, LinearMap.zero_apply]

variable {V' : Type} [AddCommGroup V'] [Module S V'] (E' : SimpleEigenData (S := S) V') (f : V →ₗ[S] V')
  (hmap : ∀ x ∈ E.P, f x ∈ E'.P)

theorem SimpleEigenData.ker_iff (s : W ⊗[S] E.P) :
    (f.restrict hmap).lTensor W s = 0 ↔ f.lTensor W (E.P.subtype.lTensor W s) = 0 := by
  have hc : E'.P.subtype ∘ₗ f.restrict hmap = f ∘ₗ E.P.subtype := rfl
  have h2 : f.lTensor W (E.P.subtype.lTensor W s) = E'.P.subtype.lTensor W ((f.restrict hmap).lTensor W s) := by
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, ← hc, LinearMap.lTensor_comp, LinearMap.comp_apply]
  rw [h2]
  constructor
  · intro h; rw [h, map_zero]
  · intro h; exact E'.inj W (by rw [h, map_zero])

def SimpleEigenData.kerEquiv : LinearMap.ker ((f.restrict hmap).lTensor W) ≃ₗ[S]
    ↥(LinearMap.ker (f.lTensor W) ⊓ LinearMap.ker ((E.A - E.c0 • (1 : Module.End S V)).lTensor W)) :=
  LinearEquiv.ofBijective
    (LinearMap.codRestrict _ ((E.P.subtype.lTensor W).comp (LinearMap.ker ((f.restrict hmap).lTensor W)).subtype) fun s =>
      Submodule.mem_inf.2 ⟨(E.ker_iff W E' f hmap s.1).1 s.2, E.sub_ker W s.1⟩)
    ⟨fun s t h => Subtype.ext (E.inj W (congrArg Subtype.val h)), fun t =>
      ⟨⟨E.ret.lTensor W t.1, by
        rw [LinearMap.mem_ker, E.ker_iff W E' f hmap, E.ker_tensor W t.1 (Submodule.mem_inf.1 t.2).2]
        exact (Submodule.mem_inf.1 t.2).1⟩,
        Subtype.ext (E.ker_tensor W t.1 (Submodule.mem_inf.1 t.2).2)⟩⟩

theorem SimpleEigenData.kerEquiv_apply (s) : (E.kerEquiv W E' f hmap s).1 = E.P.subtype.lTensor W s.1 := rfl
end
end IwahoriModel.IwahoriLevelModel₂.KernelCotangentCokernel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
open Polynomial IsLocalRing
open scoped Classical
noncomputable section
variable [Rank]
namespace IwahoriModel.IwahoriLevelModel₂.KernelCotangentCokernel

section
variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]

theorem pow_succ_sub_mem (I : Ideal A) (e : A) (he : e * e - e ∈ I) (n : ℕ) : e ^ (n + 1) - e ∈ I := by
  induction n with
  | zero => simp
  | succ n ih =>
    have : e ^ (n + 1 + 1) - e = e * (e ^ (n + 1) - e) + (e * e - e) := by ring
    rw [this]; exact I.add_mem (I.mul_mem_left _ ih) he

theorem aeval_idem_mod (I : Ideal A) (e : A) (he : e * e - e ∈ I) (p : R[X]) :
    aeval e p - (algebraMap R A (p.eval 0) * (1 - e) + algebraMap R A (p.eval 1) * e) ∈ I := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have h := I.add_mem hp hq
    convert h using 1
    simp only [map_add, eval_add]; ring
  | monomial n a =>
    cases n with
    | zero =>
      have : aeval e (monomial 0 a) - (algebraMap R A ((monomial 0 a).eval 0) * (1 - e) +
          algebraMap R A ((monomial 0 a).eval 1) * e) = 0 := by
        simp only [aeval_monomial, eval_monomial, pow_zero, mul_one]; ring
      rw [this]; exact I.zero_mem
    | succ n =>
      have : aeval e (monomial (n + 1) a) - (algebraMap R A ((monomial (n + 1) a).eval 0) * (1 - e) +
          algebraMap R A ((monomial (n + 1) a).eval 1) * e) = algebraMap R A a * (e ^ (n + 1) - e) := by
        simp only [aeval_monomial, eval_monomial, one_pow, mul_one, zero_pow (Nat.succ_ne_zero n), mul_zero,
          map_zero, zero_mul, zero_add]; ring
      rw [this]; exact I.mul_mem_left _ (pow_succ_sub_mem I e he n)

theorem aeval_charpoly_lmul' [Module.Free R A] [Module.Finite R A] (a : A) :
    aeval a (Algebra.lmul R A a).charpoly = 0 := by
  have h := LinearMap.aeval_self_charpoly (Algebra.lmul R A a)
  have h2 : aeval (Algebra.lmul R A a) (Algebra.lmul R A a).charpoly =
      Algebra.lmul R A (aeval a (Algebra.lmul R A a).charpoly) :=
    Polynomial.aeval_algHom_apply (Algebra.lmul R A) a _
  rw [h2] at h
  have h3 := congrArg (fun f : Module.End R A => f 1) h
  simpa using h3

theorem isCoprime_prod_X_sub_C {s t : Multiset R} (h : ∀ a ∈ s, ∀ b ∈ t, IsUnit (a - b)) :
    IsCoprime (s.map fun a => X - C a).prod (t.map fun b => X - C b).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [isCoprime_one_left]
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    refine IsCoprime.mul_left ?_ (ih fun x hx y hy => h x (Multiset.mem_cons_of_mem hx) y hy)
    clear ih
    induction t using Multiset.induction_on with
    | empty => simp [isCoprime_one_right]
    | cons b t ih2 =>
      rw [Multiset.map_cons, Multiset.prod_cons]
      exact IsCoprime.mul_right (isCoprime_X_sub_C_of_isUnit_sub (h a (Multiset.mem_cons_self a s) b
        (Multiset.mem_cons_self b t)))
        (ih2 fun x hx y hy => h x hx y (Multiset.mem_cons_of_mem hy))

theorem eval_prod_X_sub_C (s : Multiset R) (z : R) :
    ((s.map fun a => X - C a).prod).eval z = (s.map fun a => z - a).prod := by
  rw [Polynomial.eval_multiset_prod, Multiset.map_map]
  congr 1
  exact Multiset.map_congr rfl fun a _ => by simp

theorem isUnit_prod_of_notMem [IsLocalRing R] (s : Multiset R) (hs : ∀ a ∈ s, IsUnit a) : IsUnit s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons]
    exact (hs a (Multiset.mem_cons_self a s)).mul (ih fun x hx => hs x (Multiset.mem_cons_of_mem hx))

theorem lift_idem [IsLocalRing R] [Module.Free R A] [Module.Finite R A] (e₀ : A)
    (he : e₀ * e₀ - e₀ ∈ Ideal.map (algebraMap R A) (maximalIdeal R)) (s : Multiset R)
    (hs : (Algebra.lmul R A e₀).charpoly = (s.map fun a => X - C a).prod) :
    ∃ e : A, IsIdempotentElem e ∧ e - e₀ ∈ Ideal.map (algebraMap R A) (maximalIdeal R) := by
  set I := Ideal.map (algebraMap R A) (maximalIdeal R)
  set s₁ := s.filter (· ∈ maximalIdeal R)
  set s₂ := s.filter (· ∉ maximalIdeal R)
  set g := (s₁.map fun a => X - C a).prod
  set h := (s₂.map fun a => X - C a).prod
  have hχ : (Algebra.lmul R A e₀).charpoly = g * h := by
    rw [hs, ← Multiset.prod_add, ← Multiset.map_add, Multiset.filter_add_not]
  have hcop : IsCoprime g h := isCoprime_prod_X_sub_C fun a ha b hb => by
    have ha' := (Multiset.mem_filter.1 ha).2
    have hb' := notMem_maximalIdeal.1 (Multiset.mem_filter.1 hb).2
    have : a - b ∉ maximalIdeal R := fun hab => by
      apply (maximalIdeal.isMaximal R).ne_top
      rw [Ideal.eq_top_iff_one]
      obtain ⟨w, hw⟩ := hb'.exists_left_inv
      have : b = a - (a - b) := by ring
      have hbm : b ∈ maximalIdeal R := by rw [this]; exact Ideal.sub_mem _ ha' hab
      rw [← hw]; exact Ideal.mul_mem_left _ _ hbm
    exact notMem_maximalIdeal.1 this
  obtain ⟨u, v, huv⟩ := hcop
  have hz : aeval e₀ (g * h) = 0 := by rw [← hχ]; exact aeval_charpoly_lmul' e₀
  have h1 : aeval e₀ (u * g) + aeval e₀ (v * h) = 1 := by rw [← map_add, huv, map_one]
  refine ⟨aeval e₀ (u * g), ?_, ?_⟩
  · have h0 : aeval e₀ (u * g) * aeval e₀ (v * h) = 0 := by
      rw [← map_mul, show u * g * (v * h) = u * v * (g * h) by ring, map_mul, hz, mul_zero]
    show aeval e₀ (u * g) * aeval e₀ (u * g) = aeval e₀ (u * g)
    have : aeval e₀ (u * g) = 1 - aeval e₀ (v * h) := by rw [← h1]; ring
    calc aeval e₀ (u * g) * aeval e₀ (u * g) = aeval e₀ (u * g) * (1 - aeval e₀ (v * h)) := by
          rw [← this]
      _ = aeval e₀ (u * g) := by rw [mul_sub, h0, mul_one, sub_zero]
  ·
    have hχI := aeval_idem_mod I e₀ he (g * h)
    rw [hz, zero_sub, neg_mem_iff] at hχI
    have hsq : e₀ * (1 - e₀) ∈ I := by
      have : e₀ * (1 - e₀) = -(e₀ * e₀ - e₀) := by ring
      rw [this]; exact I.neg_mem he
    have hA : algebraMap R A ((g * h).eval 0) * (1 - e₀) ∈ I := by
      have := I.mul_mem_left (1 - e₀) hχI
      have e1 : (1 - e₀) * (algebraMap R A ((g * h).eval 0) * (1 - e₀) + algebraMap R A ((g * h).eval 1) * e₀) =
          algebraMap R A ((g * h).eval 0) * (1 - e₀) + (algebraMap R A ((g * h).eval 0) *
            (-(e₀ * (1 - e₀))) + algebraMap R A ((g * h).eval 1) * (e₀ * (1 - e₀))) := by ring
      rw [e1] at this
      have hr : algebraMap R A ((g * h).eval 0) * (-(e₀ * (1 - e₀))) + algebraMap R A ((g * h).eval 1) *
          (e₀ * (1 - e₀)) ∈ I := I.add_mem (I.mul_mem_left _ (I.neg_mem hsq)) (I.mul_mem_left _ hsq)
      have := I.sub_mem this hr
      simpa using this
    have hB : algebraMap R A ((g * h).eval 1) * e₀ ∈ I := by
      have := I.mul_mem_left e₀ hχI
      have e1 : e₀ * (algebraMap R A ((g * h).eval 0) * (1 - e₀) + algebraMap R A ((g * h).eval 1) * e₀) =
          algebraMap R A ((g * h).eval 1) * e₀ + (algebraMap R A ((g * h).eval 0) * (e₀ * (1 - e₀)) +
            algebraMap R A ((g * h).eval 1) * (e₀ * e₀ - e₀)) := by ring
      rw [e1] at this
      have hr : algebraMap R A ((g * h).eval 0) * (e₀ * (1 - e₀)) + algebraMap R A ((g * h).eval 1) *
          (e₀ * e₀ - e₀) ∈ I := I.add_mem (I.mul_mem_left _ hsq) (I.mul_mem_left _ he)
      have := I.sub_mem this hr
      simpa using this
    have hu0 : IsUnit (h.eval 0) := by
      rw [eval_prod_X_sub_C]
      refine isUnit_prod_of_notMem _ fun x hx => ?_
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx
      have := notMem_maximalIdeal.1 (Multiset.mem_filter.1 ha).2
      simpa using this.neg
    have hu1 : IsUnit (g.eval 1) := by
      rw [eval_prod_X_sub_C]
      refine isUnit_prod_of_notMem _ fun x hx => ?_
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx
      have ha' := (Multiset.mem_filter.1 ha).2
      refine notMem_maximalIdeal.1 fun h1m => (maximalIdeal.isMaximal R).ne_top ?_
      rw [Ideal.eq_top_iff_one]
      have : (1 : R) = (1 - a) + a := by ring
      rw [this]; exact Ideal.add_mem _ h1m ha'
    obtain ⟨w0, hw0⟩ := hu0.exists_left_inv
    obtain ⟨w1, hw1⟩ := hu1.exists_left_inv
    have hg0 : algebraMap R A (g.eval 0) * (1 - e₀) ∈ I := by
      have := I.mul_mem_left (algebraMap R A w0) hA
      rw [eval_mul] at this
      convert this using 1
      rw [← mul_assoc, ← map_mul, show w0 * (g.eval 0 * h.eval 0) = (w0 * h.eval 0) * g.eval 0 by ring, hw0,
        one_mul]
    have hh1 : algebraMap R A (h.eval 1) * e₀ ∈ I := by
      have := I.mul_mem_left (algebraMap R A w1) hB
      rw [eval_mul] at this
      convert this using 1
      rw [← mul_assoc, ← map_mul, show w1 * (g.eval 1 * h.eval 1) = (w1 * g.eval 1) * h.eval 1 by ring, hw1,
        one_mul]
    have hP := aeval_idem_mod I e₀ he (u * g)
    have hev1 : (u * g).eval 1 = 1 - v.eval 1 * h.eval 1 := by
      have := congrArg (eval 1) huv
      simp only [eval_add, eval_mul, eval_one] at this
      rw [eval_mul]; linear_combination this
    have key : aeval e₀ (u * g) - e₀ = (aeval e₀ (u * g) - (algebraMap R A ((u * g).eval 0) * (1 - e₀) +
        algebraMap R A ((u * g).eval 1) * e₀)) + (algebraMap R A (u.eval 0) * (algebraMap R A (g.eval 0) * (1 - e₀))
        - algebraMap R A (v.eval 1) * (algebraMap R A (h.eval 1) * e₀)) := by
      rw [hev1, eval_mul]; simp only [map_mul, map_sub, map_one]; ring
    rw [key]
    exact I.add_mem hP (I.sub_mem (I.mul_mem_left _ hg0) (I.mul_mem_left _ hh1))
end

section
variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] (𝒪 : ValuationSubring Ω)

theorem monic_splits (f : 𝒪[X]) (hf : f.Monic) : ∃ s : Multiset 𝒪, f = (s.map fun a => X - C a).prod := by
  set F := f.map (algebraMap 𝒪 Ω)
  have hF : F.Monic := hf.map _
  have hroot : ∀ x ∈ F.roots, x ∈ 𝒪 := by
    intro x hx
    have hint : IsIntegral 𝒪 x := ⟨f, hf, by
      rw [Polynomial.eval₂_eq_eval_map]; exact (Polynomial.mem_roots hF.ne_zero).1 hx⟩
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
    rw [← hy]; exact y.2
  let s : Multiset 𝒪 := F.roots.pmap (fun x hx => (⟨x, hx⟩ : 𝒪)) hroot
  have hs : s.map (algebraMap 𝒪 Ω) = F.roots := by
    simp only [s, Multiset.map_pmap]
    exact Multiset.pmap_eq_map _ _ _ _ |>.trans (Multiset.map_id _)
  refine ⟨s, Polynomial.map_injective (algebraMap 𝒪 Ω) (IsFractionRing.injective 𝒪 Ω) ?_⟩
  rw [Polynomial.map_multiset_prod, Multiset.map_map]
  have : (map (algebraMap 𝒪 Ω) ∘ fun a : 𝒪 => X - C a) = (fun b : Ω => X - C b) ∘ algebraMap 𝒪 Ω := by
    funext a; simp
  rw [this, ← Multiset.map_map, hs]
  exact (prod_multiset_X_sub_C_of_monic_of_roots_card_eq hF (IsAlgClosed.card_roots_eq_natDegree)).symm

theorem lift_idem_val {A : Type} [CommRing A] [Algebra 𝒪 A] [Module.Free 𝒪 A] [Module.Finite 𝒪 A] (e₀ : A)
    (he : e₀ * e₀ - e₀ ∈ Ideal.map (algebraMap 𝒪 A) (maximalIdeal 𝒪)) :
    ∃ e : A, IsIdempotentElem e ∧ e - e₀ ∈ Ideal.map (algebraMap 𝒪 A) (maximalIdeal 𝒪) := by
  obtain ⟨s, hs⟩ := monic_splits 𝒪 _ (LinearMap.charpoly_monic (Algebra.lmul 𝒪 A e₀))
  exact lift_idem e₀ he s hs
end
end IwahoriModel.IwahoriLevelModel₂.KernelCotangentCokernel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
open Polynomial IsLocalRing
open scoped Classical
noncomputable section
variable [Rank]
namespace IwahoriModel.IwahoriLevelModel₂.KernelCotangentCokernel

section
variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]

theorem prod_sub_pow_mem (J : Ideal R) (z : A) (s : Multiset R) (hs : ∀ r ∈ s, r ∈ J) :
    (s.map fun r => z - algebraMap R A r).prod - z ^ Multiset.card s ∈ J.map (algebraMap R A) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ]
    have ih' := ih fun r hr => hs r (Multiset.mem_cons_of_mem hr)
    have ha : algebraMap R A a ∈ J.map (algebraMap R A) := Ideal.mem_map_of_mem _ (hs a (Multiset.mem_cons_self a s))
    have : (z - algebraMap R A a) * (s.map fun r => z - algebraMap R A r).prod - z ^ Multiset.card s * z =
        z * ((s.map fun r => z - algebraMap R A r).prod - z ^ Multiset.card s) -
          algebraMap R A a * (s.map fun r => z - algebraMap R A r).prod := by ring
    rw [this]
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ ih') (Ideal.mul_mem_right _ _ ha)

theorem aeval_prod_X_sub_C (z : A) (s : Multiset R) :
    aeval z (s.map fun a => X - C a).prod = (s.map fun r => z - algebraMap R A r).prod := by
  rw [map_multiset_prod, Multiset.map_map]
  congr 1
  exact Multiset.map_congr rfl fun a _ => by simp

theorem ker_fg [Module.Finite R A] (ε : A →ₐ[R] R) : (RingHom.ker ε).FG := by
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top : (⊤ : Submodule R A).FG)
  refine ⟨s.image fun a => a - algebraMap R A (ε a), le_antisymm ?_ ?_⟩
  · rw [Ideal.span_le]
    intro x hx
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx
    obtain ⟨a, _, rfl⟩ := hx
    simp [RingHom.mem_ker]
  · intro z hz
    have hz0 : ε z = 0 := hz
    have key : ∀ y ∈ Submodule.span R (s : Set A), y - algebraMap R A (ε y) ∈
        Ideal.span ((s.image fun a => a - algebraMap R A (ε a) : Finset A) : Set A) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem a ha => exact Ideal.subset_span (by simp only [Finset.coe_image]; exact ⟨a, ha, rfl⟩)
      | zero => simp
      | add a b _ _ ha hb =>
        have := Ideal.add_mem _ ha hb
        convert this using 1; simp only [map_add]; ring
      | smul r a _ ha =>
        have := Ideal.mul_mem_left _ (algebraMap R A r) ha
        convert this using 1
        rw [map_smul, Algebra.smul_def, smul_eq_mul, map_mul]; ring
    have := key z (by rw [hs]; trivial)
    simpa [hz0] using this
end

section
variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] (𝒪 : ValuationSubring Ω)

theorem conn_of_idem {A : Type} [CommRing A] [Algebra 𝒪 A] [Module.Free 𝒪 A] [Module.Finite 𝒪 A]
    (ε : A →ₐ[𝒪] 𝒪) (hI : ∀ e : A, IsIdempotentElem e → e = 0 ∨ e = 1) :
    ∃ k : ℕ, RingHom.ker ε ^ k ≤ (maximalIdeal 𝒪).map (algebraMap 𝒪 A) := by
  refine Ideal.exists_pow_le_of_le_radical_of_fg ?_ (ker_fg ε)
  intro z hz
  have hz0 : ε z = 0 := hz
  obtain ⟨s, hs⟩ := monic_splits 𝒪 _ (LinearMap.charpoly_monic (Algebra.lmul 𝒪 A z))
  set s₁ := s.filter (· ∈ maximalIdeal 𝒪)
  set s₂ := s.filter (· ∉ maximalIdeal 𝒪)
  set g := (s₁.map fun a => X - C a).prod
  set h := (s₂.map fun a => X - C a).prod
  have hχ : (Algebra.lmul 𝒪 A z).charpoly = g * h := by
    rw [hs, ← Multiset.prod_add, ← Multiset.map_add, Multiset.filter_add_not]
  have hcop : IsCoprime g h := isCoprime_prod_X_sub_C fun a ha b hb => by
    have ha' := (Multiset.mem_filter.1 ha).2
    have hb' := notMem_maximalIdeal.1 (Multiset.mem_filter.1 hb).2
    refine notMem_maximalIdeal.1 fun hab => (maximalIdeal.isMaximal 𝒪).ne_top ?_
    rw [Ideal.eq_top_iff_one]
    obtain ⟨w, hw⟩ := hb'.exists_left_inv
    have hbm : b ∈ maximalIdeal 𝒪 := by
      have : b = a - (a - b) := by ring
      rw [this]; exact Ideal.sub_mem _ ha' hab
    rw [← hw]; exact Ideal.mul_mem_left _ _ hbm
  obtain ⟨u, v, huv⟩ := hcop
  have hz' : aeval z (g * h) = 0 := by rw [← hχ]; exact aeval_charpoly_lmul' z
  have hg0 : g.eval 0 = 0 := by
    have h1 : ε (aeval z (g * h)) = (g * h).eval 0 := by
      rw [← Polynomial.aeval_algHom_apply, hz0, Polynomial.coe_aeval_eq_eval]
    rw [hz', map_zero, eval_mul] at h1
    rcases mul_eq_zero.1 h1.symm with h2 | h2
    · exact h2
    · exfalso
      rw [eval_prod_X_sub_C] at h2
      have hx := Multiset.prod_eq_zero_iff.1 h2
      obtain ⟨a, ha, hx0⟩ := Multiset.mem_map.1 hx
      have ha0 : a = 0 := by simpa using hx0
      exact (Multiset.mem_filter.1 ha).2 (ha0 ▸ (maximalIdeal 𝒪).zero_mem)
  have hid : IsIdempotentElem (aeval z (u * g)) := by
    have h1 : aeval z (u * g) + aeval z (v * h) = 1 := by rw [← map_add, huv, map_one]
    have h0 : aeval z (u * g) * aeval z (v * h) = 0 := by
      rw [← map_mul, show u * g * (v * h) = u * v * (g * h) by ring, map_mul, hz', mul_zero]
    show aeval z (u * g) * aeval z (u * g) = aeval z (u * g)
    have : aeval z (u * g) = 1 - aeval z (v * h) := by rw [← h1]; ring
    calc aeval z (u * g) * aeval z (u * g) = aeval z (u * g) * (1 - aeval z (v * h)) := by rw [← this]
      _ = aeval z (u * g) := by rw [mul_sub, h0, mul_one, sub_zero]
  have hε : ε (aeval z (u * g)) = 0 := by
    rw [← Polynomial.aeval_algHom_apply, hz0, Polynomial.coe_aeval_eq_eval, eval_mul, hg0, mul_zero]
  have he0 : aeval z (u * g) = 0 := by
    rcases hI _ hid with h2 | h2
    · exact h2
    · rw [h2, map_one] at hε; exact absurd hε one_ne_zero
  have hgz : aeval z g = 0 := by
    have h1 : aeval z (u * g) + aeval z (v * h) = 1 := by rw [← map_add, huv, map_one]
    rw [he0, zero_add] at h1
    calc aeval z g = aeval z g * aeval z (v * h) := by rw [h1, mul_one]
      _ = aeval z v * aeval z (g * h) := by simp only [map_mul]; ring
      _ = 0 := by rw [hz', mul_zero]
  refine ⟨Multiset.card s₁, ?_⟩
  have := prod_sub_pow_mem (maximalIdeal 𝒪) z s₁ fun r hr => (Multiset.mem_filter.1 hr).2
  rw [← aeval_prod_X_sub_C] at this
  change aeval z g - _ ∈ _ at this
  rw [hgz, zero_sub, neg_mem_iff] at this
  exact this
end
end IwahoriModel.IwahoriLevelModel₂.KernelCotangentCokernel
end
end
