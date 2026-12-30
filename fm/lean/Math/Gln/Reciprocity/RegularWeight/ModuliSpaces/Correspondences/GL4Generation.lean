import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.ReductionSystems
import Gln.Reciprocity.RegularWeight.Adeles.UnitaryGroup.FixedPoints
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.SubspaceProjections
import Gln.Functoriality.SmallRank.Lattices.LatticeTypes.ReductionOfSubspaces
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open Matrix
noncomputable section
namespace IwahoriModel.IsogenyCorrespondence
namespace DoubleCosetGeneration
open _root_.IwahoriModel.SG
variable {E : Type} [Field E] [NumberField E] {v : AutomorphyLiftingStatement.Pl E}

def diagonalUnitsHom₂ (v : AutomorphyLiftingStatement.Pl E) : (Fin (2 * Rank.r) → (DefiniteUnitaryGroup.Ew E v)ˣ) →* LocalGL₃ v where
  toFun t := ⟨diagonal fun i => (t i).val, diagonal fun i => ((t i)⁻¹).val, by simp, by simp⟩
  map_one' := Units.ext (by simp)
  map_mul' a b := Units.ext (by simp [diagonal_mul_diagonal])

theorem diagonalUnit_val₃ (t : Fin (2 * Rank.r) → (DefiniteUnitaryGroup.Ew E v)ˣ) : (diagonalUnitsHom₂ v t).val = diagonal fun i => (t i).val := rfl
theorem diagonalUnit_inv_val (t : Fin (2 * Rank.r) → (DefiniteUnitaryGroup.Ew E v)ˣ) : ((diagonalUnitsHom₂ v t)⁻¹).val = diagonal fun i => ((t i)⁻¹).val := rfl

theorem integralMatrix_diagonal₂ (d : Fin (2 * Rank.r) → DefiniteUnitaryGroup.Ew E v) (h : ∀ i, Valued.v (d i) ≤ 1) : UnitarySimilitudeShimura.IsIntegralLocalMatrix₂ (diagonal d) := fun i j => by
  by_cases e : i = j
  · subst e; simpa using h i
  · simp [diagonal_apply_ne _ e]

theorem integralMatrix_one_submatrix (σ τ : Fin (2 * Rank.r) → Fin (2 * Rank.r)) : UnitarySimilitudeShimura.IsIntegralLocalMatrix₂ ((1 : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (DefiniteUnitaryGroup.Ew E v)).submatrix σ τ) := fun i j => by
  by_cases e : σ i = τ j <;> simp [one_apply, e]

def localPermutationElement (v : AutomorphyLiftingStatement.Pl E) (σ : Equiv.Perm (Fin (2 * Rank.r))) : LocalGL₃ v :=
  ⟨(1 : Matrix _ _ (DefiniteUnitaryGroup.Ew E v)).submatrix σ (Equiv.refl _), (1 : Matrix _ _ (DefiniteUnitaryGroup.Ew E v)).submatrix (Equiv.refl _) σ,
    by rw [submatrix_mul_equiv, mul_one, submatrix_one_equiv],
    by rw [submatrix_mul_equiv, mul_one, submatrix_one_equiv]⟩

theorem permMatrix_mem_integralGL (σ : Equiv.Perm (Fin (2 * Rank.r))) : localPermutationElement v σ ∈ UnitarySimilitudeShimura.IntegralGLSet v (2 * Rank.r) := ⟨integralMatrix_one_submatrix _ _, integralMatrix_one_submatrix _ _⟩

theorem diagonalUnit_mem_integralGL (t : Fin (2 * Rank.r) → (DefiniteUnitaryGroup.Ew E v)ˣ) (h : ∀ i, Valued.v (t i).val = 1) : diagonalUnitsHom₂ v t ∈ UnitarySimilitudeShimura.IntegralGLSet v (2 * Rank.r) := by
  refine ⟨integralMatrix_diagonal₂ _ fun i => (h i).le, integralMatrix_diagonal₂ _ fun i => ?_⟩
  rw [Units.val_inv_eq_inv_val, map_inv₀, h, inv_one]

theorem diagonal_mulSingle_mem_doubleCoset (i : Fin (2 * Rank.r)) (ϖ : (DefiniteUnitaryGroup.Ew E v)ˣ) (h : Valued.v ϖ.val = WithZero.exp (-1 : ℤ)) :
    diagonalUnitsHom₂ v (Pi.mulSingle i ϖ) ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v (2 * Rank.r) 1 := by
  have : NeZero (2 * Rank.r) := ⟨by have := Rank.pos; omega⟩
  refine ⟨localPermutationElement v (Equiv.swap 0 i), permMatrix_mem_integralGL _, (localPermutationElement v (Equiv.swap 0 i))⁻¹, ⟨(permMatrix_mem_integralGL _).2, ?_⟩, ϖ.val, h, ?_⟩
  · simpa using (permMatrix_mem_integralGL (v := v) (Equiv.swap 0 i)).1
  · show diagonal _ = (1 : Matrix _ _ (DefiniteUnitaryGroup.Ew E v)).submatrix (Equiv.swap 0 i) (Equiv.refl _) * _ *
      (1 : Matrix _ _ (DefiniteUnitaryGroup.Ew E v)).submatrix (Equiv.refl _) (Equiv.swap 0 i)
    have e1 : ∀ D : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (DefiniteUnitaryGroup.Ew E v), (1 : Matrix _ _ (DefiniteUnitaryGroup.Ew E v)).submatrix (Equiv.swap 0 i) (Equiv.refl _) * D *
        (1 : Matrix _ _ (DefiniteUnitaryGroup.Ew E v)).submatrix (Equiv.refl _) (Equiv.swap 0 i) = D.submatrix (Equiv.swap 0 i) (Equiv.swap 0 i) := fun D => by
      have : D = D.submatrix (Equiv.refl _) (Equiv.refl _) := by simp
      rw [this, submatrix_mul_equiv, one_mul, submatrix_mul_equiv, mul_one]
      simp
    rw [e1, submatrix_diagonal_equiv]
    congr 1
    ext j
    by_cases hj : j = i
    · subst hj; simp
    · have : ¬ (Equiv.swap 0 i j).val < 1 := by
        intro hlt
        have h00 : ((0 : Fin (2 * Rank.r)) : ℕ) = 0 := by simp
        have h0 : Equiv.swap 0 i j = 0 := Fin.ext (by omega)
        exact hj (by simpa using (Equiv.swap_apply_eq_iff.1 h0))
      simp only [Function.comp_apply, if_neg this, Pi.mulSingle_eq_of_ne hj, Units.val_one]
theorem unit_dec (ϖ x : (DefiniteUnitaryGroup.Ew E v)ˣ) (h : Valued.v ϖ.val = WithZero.exp (-1 : ℤ)) :
    ∃ (n : ℤ) (u : (DefiniteUnitaryGroup.Ew E v)ˣ), Valued.v u.val = 1 ∧ x = ϖ ^ n * u := by
  have hx : Valued.v x.val ≠ 0 := (Valuation.ne_zero_iff _).2 x.ne_zero
  refine ⟨-WithZero.log (Valued.v x.val), ϖ ^ (WithZero.log (Valued.v x.val)) * x, ?_, by simp [_root_.zpow_neg]⟩
  have : Valued.v ((ϖ ^ (WithZero.log (Valued.v x.val)) : (DefiniteUnitaryGroup.Ew E v)ˣ)).val = (WithZero.exp (WithZero.log (Valued.v x.val)))⁻¹ := by
    rw [Units.val_zpow_eq_zpow_val, map_zpow₀, h, ← WithZero.exp_zsmul]
    simp [WithZero.exp_neg]
  rw [Units.val_mul, map_mul, this, WithZero.exp_log hx, inv_mul_cancel₀ hx]

theorem diagonalUnit_mem_subgroup (H : Subgroup (LocalGL₃ v)) (hK : ∀ g ∈ UnitarySimilitudeShimura.IntegralGLSet v (2 * Rank.r), g ∈ H) (hT : ∀ g ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v (2 * Rank.r) 1, g ∈ H)
    (ϖ : (DefiniteUnitaryGroup.Ew E v)ˣ) (h : Valued.v ϖ.val = WithZero.exp (-1 : ℤ)) (t : Fin (2 * Rank.r) → (DefiniteUnitaryGroup.Ew E v)ˣ) : diagonalUnitsHom₂ v t ∈ H := by
  have hH : t ∈ H.comap (diagonalUnitsHom₂ v) := by
    rw [← Finset.univ_prod_mulSingle t]
    refine Subgroup.prod_mem _ fun i _ => ?_
    obtain ⟨n, u, hu, e⟩ := unit_dec ϖ (t i) h
    rw [e, Pi.mulSingle_mul, Pi.mulSingle_zpow]
    have a1 : Pi.mulSingle i ϖ ∈ H.comap (diagonalUnitsHom₂ v) := hT _ (diagonal_mulSingle_mem_doubleCoset i ϖ h)
    have a2 : Pi.mulSingle i u ∈ H.comap (diagonalUnitsHom₂ v) := hK _ (diagonalUnit_mem_integralGL _ fun j => ?_)
    · exact mul_mem (zpow_mem a1 n) a2
    by_cases hj : j = i
    · subst hj; simpa using hu
    · simp [Pi.mulSingle_eq_of_ne hj]
  exact hH

theorem transvection_mem_integralGL (i j : Fin (2 * Rank.r)) (hij : i ≠ j) (g : LocalGL₃ v) (hg : g.val = transvection i j 1)
    (hi : (g⁻¹).val = transvection i j (-1)) : g ∈ UnitarySimilitudeShimura.IntegralGLSet v (2 * Rank.r) := by
  have hint : ∀ c : DefiniteUnitaryGroup.Ew E v, Valued.v c ≤ 1 → UnitarySimilitudeShimura.IsIntegralLocalMatrix₂ (transvection i j c) := fun c hc a b => by
    simp only [transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · split_ifs <;> simp
    · split_ifs <;> simp [hc]
  exact ⟨hg ▸ hint _ (by simp), hi ▸ hint _ (by simp)⟩

theorem tr_conj {F : Type} [Field F] (i j : Fin (2 * Rank.r)) (hij : i ≠ j) (c : F) (d : Fin (2 * Rank.r) → F) (hi : d i = c) (hj : d j = 1)
    (a b : Fin (2 * Rank.r)) : d a * transvection i j 1 a b = transvection i j c a b * d b := by
  simp only [transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  by_cases h : i = a ∧ j = b
  · obtain ⟨rfl, rfl⟩ := h
    simp [hij, hi, hj]
  · rw [if_neg h, if_neg h]
    by_cases e : a = b
    · subst e; simp [mul_comm]
    · simp [e]

theorem gen (H : Subgroup (LocalGL₃ v)) (hK : ∀ g ∈ UnitarySimilitudeShimura.IntegralGLSet v (2 * Rank.r), g ∈ H) (hT : ∀ g ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v (2 * Rank.r) 1, g ∈ H)
    (ϖ : (DefiniteUnitaryGroup.Ew E v)ˣ) (h : Valued.v ϖ.val = WithZero.exp (-1 : ℤ)) (g : LocalGL₃ v) : g ∈ H := by
  have key : ∃ g' ∈ H, g'.val = g.val := by
    refine diagonal_transvection_induction_of_det_ne_zero (fun M => ∃ g' ∈ H, g'.val = M) g.val
      ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero (fun D hD => ?_) (fun t => ?_) ?_
    · have hne : ∀ i, D i ≠ 0 := fun i e => hD (by
        rw [det_diagonal]; exact Finset.prod_eq_zero (Finset.mem_univ i) e)
      exact ⟨_, diagonalUnit_mem_subgroup H hK hT ϖ h fun i => Units.mk0 _ (hne i), by simp [diagonalUnit_val₃]⟩
    · by_cases hc : t.c = 0
      · exact ⟨1, one_mem _, by simp [TransvectionStruct.toMatrix, hc, transvection_zero]⟩
      · let d := diagonalUnitsHom₂ v (Pi.mulSingle t.i (Units.mk0 _ hc))
        let e : LocalGL₃ v := ⟨transvection t.i t.j 1, transvection t.i t.j (-1),
          by rw [transvection_mul_transvection_same _ _ t.hij]; simp,
          by rw [transvection_mul_transvection_same _ _ t.hij]; simp⟩
        have he : e ∈ H := hK _ (transvection_mem_integralGL t.i t.j t.hij e rfl rfl)
        refine ⟨d * e * d⁻¹, mul_mem (mul_mem (diagonalUnit_mem_subgroup H hK hT ϖ h _) he) (inv_mem (diagonalUnit_mem_subgroup H hK hT ϖ h _)), ?_⟩
        have hde : d.val * e.val = t.toMatrix * d.val := by
          show diagonal _ * transvection _ _ _ = transvection _ _ _ * diagonal _
          refine Matrix.ext fun a b => ?_
          rw [diagonal_mul, mul_diagonal]
          have e1 : (Pi.mulSingle (M := fun _ => (DefiniteUnitaryGroup.Ew E v)ˣ) t.i (Units.mk0 t.c hc) t.i).val = t.c := by
            rw [Pi.mulSingle_eq_same]; rfl
          have e2 : (Pi.mulSingle (M := fun _ => (DefiniteUnitaryGroup.Ew E v)ˣ) t.i (Units.mk0 t.c hc) t.j).val = 1 := by
            rw [Pi.mulSingle_eq_of_ne t.hij.symm]; rfl
          exact tr_conj t.i t.j t.hij t.c (fun k => (Pi.mulSingle (M := fun _ => (DefiniteUnitaryGroup.Ew E v)ˣ) t.i (Units.mk0 t.c hc) k).val) e1 e2 a b
        rw [Units.val_mul, Units.val_mul, hde, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
    · rintro A B - - ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      exact ⟨a * b, mul_mem ha hb, rfl⟩
  obtain ⟨g', hg, e⟩ := key
  rwa [← Units.ext e]
theorem v_nat (n : ℕ) : Valued.v ((n : DefiniteUnitaryGroup.Ew E v)) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (Valuation.map_add _ _ _).trans (max_le ih (by simp))

theorem v_int (n : ℤ) : Valued.v ((n : DefiniteUnitaryGroup.Ew E v)) ≤ 1 := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using v_nat m
  · simpa using v_nat m

theorem v_cop {l m : ℕ} (hp : l.Prime) (hl : Valued.v ((l : DefiniteUnitaryGroup.Ew E v)) = WithZero.exp (-1 : ℤ)) (hm : ¬ l ∣ m) :
    Valued.v ((m : DefiniteUnitaryGroup.Ew E v)) = 1 := by
  have hc : IsCoprime (m : ℤ) (l : ℤ) :=
    Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hm).symm
  obtain ⟨a, b, e⟩ := hc
  have e' : ((a : DefiniteUnitaryGroup.Ew E v)) * m + b * l = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → DefiniteUnitaryGroup.Ew E v) e
  have h1 : Valued.v ((b : DefiniteUnitaryGroup.Ew E v) * l) < 1 := by
    rw [map_mul, hl]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (v_int b)) (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num)
  refine le_antisymm (v_nat m) ?_
  by_contra hlt
  have h2 : Valued.v ((a : DefiniteUnitaryGroup.Ew E v) * m) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (v_int a)) (not_le.1 hlt)
  have h3 := Valuation.map_add_lt _ h2 h1
  rw [e', map_one] at h3
  exact lt_irrefl _ h3

theorem int_of_nsmul {m : ℕ} (hm : Valued.v ((m : DefiniteUnitaryGroup.Ew E v)) = 1) {a : VLf v} (h : IsIntegralLocalVector (m • a)) : IsIntegralLocalVector a := fun i => by
  have := h i
  rwa [Pi.smul_apply, nsmul_eq_mul, map_mul, hm, one_mul] at this

theorem int_sub {a b : VLf v} (ha : IsIntegralLocalVector a) (hb : IsIntegralLocalVector b) : IsIntegralLocalVector (a - b) := fun i =>
  (Valuation.map_sub _ _ _).trans (max_le (ha i) (hb i))

theorem int_nsmul (n : ℕ) {a : VLf v} (ha : IsIntegralLocalVector a) : IsIntegralLocalVector (n • a) := fun i => by
  rw [Pi.smul_apply, nsmul_eq_mul, map_mul]
  exact mul_le_one' (v_nat n) (ha i)

theorem int_mv (l r : ℕ) (M : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (DefiniteUnitaryGroup.Ew E v)) (hM : ∀ i j, Valued.v ((l : DefiniteUnitaryGroup.Ew E v) ^ r * M i j) ≤ 1)
    {a : VLf v} (ha : IsIntegralLocalVector a) : IsIntegralLocalVector ((l ^ r) • (M *ᵥ a)) := fun i => by
  rw [Pi.smul_apply, nsmul_eq_mul, mulVec, dotProduct, Finset.mul_sum]
  refine Valuation.map_sum_le _ fun j _ => ?_
  rw [← mul_assoc, map_mul]
  push_cast
  exact mul_le_one' (hM i j) (ha j)

variable {k : Type} [Field k] [NumberField k] {D : Dat k} {L : SplitPlaceIdempotents D.O D.I} {w : D.I}

theorem lat_fix (lw : PELLocalDataAtPlace D L w v) (δ : LocalGL₃ v) (r : ℕ) (hB : HasBoundedDenominators L.l r δ) (m : ℕ) (hm : ¬ L.l ∣ m) (y : D.V)
    (hy : m • y ∈ D.Λ) : L.l ^ r • (lw.inc δ)⁻¹ • y - L.l ^ r • y ∈ D.Λ := by
  obtain ⟨a, b, z, hz, rfl⟩ := lw.dec y
  have hmv := v_cop L.prime lw.deg.2 hm
  have e1 : m • (lw.ι₁ a + lw.ι₂ b + z) = lw.ι₁ (m • a) + lw.ι₂ (m • b) + m • z := by
    simp only [smul_add, map_nsmul]
  rw [e1] at hy
  obtain ⟨ha, hb, -⟩ := (lw.mem _ _ _ (nsmul_mem hz m)).1 hy
  have ha' := int_of_nsmul hmv ha
  have hb' := int_of_nsmul hmv hb
  have e2 : L.l ^ r • (lw.inc δ)⁻¹ • (lw.ι₁ a + lw.ι₂ b + z) - L.l ^ r • (lw.ι₁ a + lw.ι₂ b + z) =
      lw.ι₁ (L.l ^ r • (δ⁻¹.val *ᵥ a) - L.l ^ r • a) + lw.ι₂ (L.l ^ r • (δ.valᵀ *ᵥ b) - L.l ^ r • b) + 0 := by
    have e3 : (lw.inc δ)⁻¹ • (lw.ι₁ a + lw.ι₂ b + z) = lw.ι₁ (δ⁻¹.val *ᵥ a) + lw.ι₂ (δ.valᵀ *ᵥ b) + z := by
      rw [← map_inv, smul_add, smul_add, lw.inc₁, lw.inc₂, lw.inc₀ _ z hz, inv_inv]
    rw [e3]
    simp only [smul_add, map_sub, map_nsmul]
    abel
  rw [e2]
  refine (lw.mem _ _ 0 (zero_mem _)).2 ⟨int_sub (int_mv _ _ _ hB.2 ha') (int_nsmul _ ha'),
    int_sub (int_mv _ _ _ (fun i j => hB.1 j i) hb') (int_nsmul _ hb'), zero_mem _⟩

theorem map_sp_eq_pow_smul {A B : Type} [AddCommGroup A] [AddCommGroup B] (lw : PELLocalDataAtPlace D L w v) (δ : LocalGL₃ v) (r : ℕ) (hB : HasBoundedDenominators L.l r δ)
    (sp : D.V →+ A) (sp' : D.V →+ B) (f : A →+ B) (H : ∀ y, f (sp (lw.inc δ • y)) = sp' (L.l ^ r • y))
    (hΛ : ∀ y ∈ D.Λ, sp' y = 0) (m : ℕ) (hm : ¬ L.l ∣ m) (y : D.V) (hy : m • y ∈ D.Λ) :
    f (sp y) = L.l ^ r • sp' y := by
  have h1 := H ((lw.inc δ)⁻¹ • y)
  rw [smul_inv_smul] at h1
  rw [h1, ← map_nsmul, ← sub_eq_zero, ← map_sub]
  exact hΛ _ (lat_fix lw δ r hB m hm y hy)
end DoubleCosetGeneration
end IwahoriModel.IsogenyCorrespondence
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open scoped Classical
open IsDedekindDomain NumberField Matrix AutomorphyLiftingStatement DefiniteUnitaryGroup UnitarySimilitudeShimura UnitarySimilitudeShimura.CC
noncomputable section
namespace IwahoriModel.AdelicLattices
namespace LatticeReductionBounds
open _root_.ModularityOverCMFields.LatticeReductionBounds (ReducedSubspace₂ card_compl valuation_uniformizer_lt_one₄)
variable {E : Type} [Field E] [NumberField E] {w : Pl E}

theorem exists_valuation_pow_mul_le_one {l : ℕ} (hl : Valued.v (l : Ew E w) = WithZero.exp (-1 : ℤ)) (x : Ew E w) :
    ∃ r : ℕ, ∀ r' ≥ r, Valued.v ((l : Ew E w) ^ r' * x) ≤ 1 := by
  by_cases hx : Valued.v x = 0
  · exact ⟨0, fun r' _ => by rw [map_mul, hx, mul_zero]; exact zero_le⟩
  · refine ⟨(WithZero.log (Valued.v x)).toNat, fun r' hr => ?_⟩
    rw [map_mul, map_pow, hl, ← WithZero.exp_log hx, ← WithZero.exp_nsmul, ← WithZero.exp_add,
      ← WithZero.exp_zero, WithZero.exp_le_exp]
    simp only [nsmul_eq_mul]
    omega

theorem exists_valuation_pow_mul_entry_le_one {l : ℕ} (hl : Valued.v (l : Ew E w) = WithZero.exp (-1 : ℤ))
    (A : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Ew E w)) :
    ∃ r : ℕ, ∀ r' ≥ r, ∀ i j, Valued.v ((l : Ew E w) ^ r' * A i j) ≤ 1 := by
  choose r hr using fun p : Fin (2 * Rank.r) × Fin (2 * Rank.r) => exists_valuation_pow_mul_le_one hl (A p.1 p.2)
  exact ⟨Finset.univ.sup r, fun r' h i j =>
    hr (i, j) r' ((Finset.le_sup (Finset.mem_univ (i, j))).trans h)⟩

theorem integralMatrix_of_mem_tset {j : ℕ} {δ : GLw w (2 * Rank.r) } (h : δ ∈ HeckeDoubleCoset₂ w (2 * Rank.r) j) : IsIntegralLocalMatrix₂ δ.val := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_Tset_iff_doubleCoset_dj.1 h
  have hd : IsIntegralLocalMatrix₂ (dj w (2 * Rank.r) j).val := fun r s => by
    rw [diagUniformizer_val, diagonal_apply]
    split_ifs
    · exact valuation_uniformizer_lt_one₄.le
    · simp
    · simp
  rw [Units.val_mul, Units.val_mul]
  exact isIntegralLocalMatrix_mul_square (isIntegralLocalMatrix_mul_square (mem_integralGL_iff.1 ha).1 hd) (mem_integralGL_iff.1 hb).1

theorem zs_mul_val_apply (g : GLw w (2 * Rank.r)) (a b : Fin (2 * Rank.r)) : (zs w (2 * Rank.r) * g).val a b = (pw w).val * g.val a b := by
  rw [Units.val_mul, scalarUniformizer_val₂, Matrix.smul_mul, Matrix.one_mul]
  rfl

theorem v_det_inv {j : ℕ} (hj : j ≤ 2 * Rank.r) {δ : GLw w (2 * Rank.r)} (h : δ ∈ HeckeDoubleCoset₂ w (2 * Rank.r) j) :
    Valued.v (δ⁻¹).val.det = WithZero.exp (j : ℤ) := by
  have h1 : Valued.v δ.val.det * Valued.v (δ⁻¹).val.det = 1 := by
    rw [← map_mul, ← det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, det_one, map_one]
  rw [v_det_T hj h] at h1
  rw [eq_inv_of_mul_eq_one_right h1, WithZero.exp_neg, inv_inv]

theorem mem_lattice_iff_smul_mem {η : GLw w (2 * Rank.r)} (y : Fin (2 * Rank.r) → Ew E w) :
    y ∈ lat w (2 * Rank.r) η ↔ (pw w).val • y ∈ lat w (2 * Rank.r) (zs w (2 * Rank.r) * η) := by
  have hf : ((zs w (2 * Rank.r)).val *ᵥ ·) = ((pw w).val • · : (Fin (2 * Rank.r) → Ew E w) → _) := by
    funext z
    rw [scalarUniformizer_val₂, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [UnitarySimilitudeShimura.CC.lat_mul, hf]
  exact (Function.Injective.mem_set_image (smul_right_injective _ (pw w).ne_zero)).symm

theorem flat_one {U : Submodule (Ew E w) (Fin (2 * Rank.r) → Ew E w)} {δ : GLw w (2 * Rank.r)} :
    IwahoriModel.IsFLat U 1 δ ↔ lat w (2 * Rank.r) δ = Lam (ReducedSubspace₂ U) := by
  unfold IwahoriModel.IsFLat
  rw [lat_K (one_mem _), Set.ext_iff]
  simp only [mem_preimageLattice_reduction_iff]

theorem flat_inv {U : Submodule (Ew E w) (Fin (2 * Rank.r) → Ew E w)} {η : GLw w (2 * Rank.r)}
    {P : Submodule (kw w) (Fin (2 * Rank.r) → kw w)} (hl : lat w (2 * Rank.r) (zs w (2 * Rank.r) * η) = Lam P)
    (hR : Module.finrank (kw w) (ReducedSubspace₂ U) = Rank.r) (hP : Module.finrank (kw w) P = Rank.r) :
    IwahoriModel.IsFLat U η 1 ↔ IsCompl (ReducedSubspace₂ U) P := by
  unfold IwahoriModel.IsFLat
  rw [lat_K (one_mem _)]
  exact key (M := lat w (2 * Rank.r) η) (fun y => by rw [mem_lattice_iff_smul_mem, hl]) hR hP

theorem count {U : Submodule (Ew E w) (Fin (2 * Rank.r) → Ew E w)} (hR : Module.finrank (kw w) (ReducedSubspace₂ U) = Rank.r) :
    Nat.card {η : GLw w (2 * Rank.r) ⧸ KOs w (2 * Rank.r) // η.out⁻¹ ∈ HeckeDoubleCoset₂ w (2 * Rank.r) Rank.r ∧ IwahoriModel.IsFLat U η.out 1} =
      Nat.card {P : Submodule (kw w) (Fin (2 * Rank.r) → kw w) // IsCompl (ReducedSubspace₂ U) P} := by
  have hrr : 2 * Rank.r - Rank.r = Rank.r := by omega
  have hS : ∀ η : {η : GLw w (2 * Rank.r) ⧸ KOs w (2 * Rank.r) // η.out⁻¹ ∈ HeckeDoubleCoset₂ w (2 * Rank.r) Rank.r ∧ IwahoriModel.IsFLat U η.out 1},
      ∃ P : {P : Submodule (kw w) (Fin (2 * Rank.r) → kw w) // IsCompl (ReducedSubspace₂ U) P},
        lat w (2 * Rank.r) (zs w (2 * Rank.r) * η.1.out) = Lam P.1 := fun η => by
    have h : zs w (2 * Rank.r) * η.1.out ∈ HeckeDoubleCoset₂ w (2 * Rank.r) Rank.r := by
      have h' := (inv_T (j := Rank.r) (show Rank.r ≤ 2 * Rank.r by omega) _).1 η.2.1
      rwa [hrr] at h'
    obtain ⟨S, hSf, hSl⟩ := exists_subspace_lat_eq_of_mem_Tset (j := Rank.r) (n := 2 * Rank.r) (by omega) h
    exact ⟨⟨S, (flat_inv hSl hR (hSf.trans hrr)).1 η.2.2⟩, hSl⟩
  choose f hf using hS
  refine Nat.card_congr (Equiv.ofBijective f ⟨fun η η' e => ?_, fun P => ?_⟩)
  · have h0 := lat_inj (((hf η).trans (by rw [e])).trans (hf η').symm)
    have h1 : (η'.1.out)⁻¹ * η.1.out ∈ KOs w (2 * Rank.r) := by
      have : (zs w (2 * Rank.r) * η'.1.out)⁻¹ * (zs w (2 * Rank.r) * η.1.out) = (η'.1.out)⁻¹ * η.1.out := by group
      rwa [this] at h0
    apply Subtype.ext
    rw [← QuotientGroup.out_eq' η.1, ← QuotientGroup.out_eq' η'.1]
    exact (QuotientGroup.eq.2 h1).symm
  · obtain ⟨P, hP⟩ := P
    have hPf : Module.finrank (kw w) P = Rank.r := by
      have := Submodule.finrank_add_eq_of_isCompl hP
      rw [Module.finrank_fin_fun, hR] at this
      omega
    obtain ⟨δ, hδ, hl⟩ := exists_mem_Tset_lat_eq_Lam (j := Rank.r) (n := 2 * Rank.r) (by omega) P (hPf.trans hrr.symm)
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (KOs w (2 * Rank.r)) ((zs w (2 * Rank.r))⁻¹ * δ)
    have h1 : zs w (2 * Rank.r) * ((((zs w (2 * Rank.r))⁻¹ * δ : GLw w (2 * Rank.r)) : GLw w (2 * Rank.r) ⧸ KOs w (2 * Rank.r))).out = δ * k := by
      rw [hk]; group
    have hlat : lat w (2 * Rank.r) (zs w (2 * Rank.r) * ((((zs w (2 * Rank.r))⁻¹ * δ : GLw w (2 * Rank.r)) : GLw w (2 * Rank.r) ⧸ KOs w (2 * Rank.r))).out) = Lam P := by
      rw [h1, lat_mul_K _ k.2, hl]
    have hT := (inv_T (j := Rank.r) (show Rank.r ≤ 2 * Rank.r by omega) _).2 (by rw [hrr]; exact h1 ▸ LocalHeckeLift.mul_mem_Tset_right k.2 hδ)
    refine ⟨⟨_, hT, (flat_inv hlat hR hPf).2 hP⟩, Subtype.ext (Lam_inj ?_)⟩
    exact (hf _).symm.trans hlat

end LatticeReductionBounds
end IwahoriModel.AdelicLattices

open _root_.ModularityOverCMFields.LatticeReductionBounds (ReducedSubspace₂ card_compl valuation_uniformizer_lt_one₄) in
open _root_.IwahoriModel.AdelicLattices.LatticeReductionBounds in
theorem IwahoriModel.latT_holds : IwahoriModel.LatticesOfHeckeType := by
  intro E _ _ u l hd
  have hl := hd.2
  refine ⟨fun δ => ?_, fun j hj δ hδ => ⟨⟨?_, ?_⟩, integralMatrix_of_mem_tset hδ, ?_⟩, fun U hU => ?_⟩
  · obtain ⟨r, hr⟩ := exists_valuation_pow_mul_entry_le_one hl δ.val
    obtain ⟨r₂, hr₂⟩ := exists_valuation_pow_mul_entry_le_one hl (δ⁻¹).val
    exact ⟨max r r₂, fun r' h => ⟨hr r' (le_of_max_le_left h), hr₂ r' (le_of_max_le_right h)⟩⟩
  · intro a b
    rw [pow_one, map_mul]
    exact mul_le_one' (by rw [hl]; exact (WithZero.exp_le_exp.2 (by omega)).trans_eq WithZero.exp_zero) (integralMatrix_of_mem_tset hδ a b)
  · intro a b
    have h : UnitarySimilitudeShimura.CC.zs u (2 * Rank.r) * δ⁻¹ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ u (2 * Rank.r) (2 * Rank.r - j) := (UnitarySimilitudeShimura.CC.inv_T hj _).1 (by rwa [inv_inv])
    have := integralMatrix_of_mem_tset h a b
    rwa [zs_mul_val_apply, map_mul, UnitarySimilitudeShimura.CC.valuation_uniformizer₃, ← hl, ← map_mul, ← pow_one (l : DefiniteUnitaryGroup.Ew E u)] at this
  · rw [map_mul, map_pow, hl, v_det_inv hj hδ, ← WithZero.exp_nsmul, ← WithZero.exp_add]
    congr 1
    push_cast [Nat.cast_sub hj]
    simp
    ring
  · have hR := finrank_reduction_eq hU
    obtain ⟨δ', hδ', hl'⟩ := UnitarySimilitudeShimura.CC.exists_mem_Tset_lat_eq_Lam (j := Rank.r) (n := 2 * Rank.r) (by omega) (ReducedSubspace₂ U) (hR.trans (by omega))
    refine ⟨fun δ h => ?_, ⟨δ', flat_one.2 hl'⟩, trivial⟩
    have h0 := UnitarySimilitudeShimura.CC.lat_inj ((flat_one.1 h).trans hl'.symm)
    have := UnitarySimilitudeShimura.LocalHeckeLift.mul_mem_Tset_right h0 hδ'
    rwa [mul_inv_cancel_left] at this
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open scoped Classical
open IsDedekindDomain NumberField Matrix AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace IwahoriModel.AdelicLattices
namespace AdaptedLatticeKernels
open UnitarySimilitudeShimura UnitarySimilitudeShimura.CC
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {n : ℕ}

theorem upper_Wd {T : Matrix (Fin n) (Fin n) (Ew E w)} {d : ℕ} (h : ∀ i j, j < i → T i j = 0)
    {x : Fin n → Ew E w} (hx : x ∈ FirstCoordsSubspace (Ew E w) n d) : T *ᵥ x ∈ FirstCoordsSubspace (Ew E w) n d := by
  refine mem_Wd.2 fun i hi => ?_
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : j < i
  · rw [h i j hj, zero_mul]
  · rw [mem_Wd.1 hx j (by have : i.val ≤ j.val := not_lt.1 hj; omega), mul_zero]

theorem adapted (U : Submodule (Ew E w) (Fin n → Ew E w)) :
    ∃ k ∈ KOs w n, ∀ x, x ∈ U ↔ (k⁻¹).val *ᵥ x ∈ FirstCoordsSubspace (Ew E w) n (Module.finrank (Ew E w) U) := by
  have hd : Module.finrank (Ew E w) U ≤ n := by
    have := Submodule.finrank_le U
    rwa [Module.finrank_fin_fun] at this
  obtain ⟨e, he⟩ := exists_equiv' (FirstCoordsSubspace (Ew E w) n (Module.finrank (Ew E w) U)) U (finrank_Wd hd)
  have hu : IsUnit (LinearMap.toMatrix' e.toLinearMap).det := by
    rw [LinearMap.det_toMatrix']; exact LinearEquiv.isUnit_det' e
  let h : GLw w n := Matrix.GeneralLinearGroup.mkOfDetNeZero _ hu.ne_zero
  obtain ⟨k, hk, H⟩ := SymplecticTransfer.exists_upper h⁻¹ n
  have hk' : k ∈ KOs w n := by rw [LocalHeckeLift.kos_eq]; exact hk
  refine ⟨k, hk', ?_⟩
  have hsub : ∀ x ∈ FirstCoordsSubspace (Ew E w) n (Module.finrank (Ew E w) U), k.val *ᵥ x ∈ U := fun x hx => by
    have e1 : k.val = h.val * (h⁻¹ * k).val := by rw [← Units.val_mul, mul_inv_cancel_left]
    rw [e1, ← Matrix.mulVec_mulVec]
    have hT := upper_Wd (T := (h⁻¹ * k).val) (fun i j hij => H i j hij (by omega)) hx
    show LinearMap.toMatrix' e.toLinearMap *ᵥ _ ∈ U
    rw [LinearMap.toMatrix'_mulVec, ← he]
    exact ⟨_, hT, rfl⟩
  have hinj : Function.Injective k.val.mulVecLin := fun a b hab => by
    have := congrArg ((k⁻¹).val *ᵥ ·) hab
    simpa [Matrix.mulVec_mulVec] using this
  have heq : (FirstCoordsSubspace (Ew E w) n (Module.finrank (Ew E w) U)).map k.val.mulVecLin = U := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩; exact hsub x hx
    · rw [← (Submodule.equivMapOfInjective _ hinj _).finrank_eq, finrank_Wd hd]
  intro x
  constructor
  · intro hx
    rw [← heq] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    simpa [Matrix.mulVec_mulVec] using hy
  · intro hx
    simpa [Matrix.mulVec_mulVec] using hsub _ hx

theorem valuation_dotProduct_le_one {x y : Fin n → Ew E w} (hx : ∀ i, Valued.v (x i) ≤ 1) (hy : ∀ i, Valued.v (y i) ≤ 1) :
    Valued.v (x ⬝ᵥ y) ≤ 1 :=
  Valuation.map_sum_le _ fun i _ => by
    rw [map_mul]; exact mul_le_one' (hx i) (hy i)

theorem lt_one_le {x : WithZero (Multiplicative ℤ)} (h : x < 1) : x ≤ WithZero.exp (-1 : ℤ) := by
  rcases eq_or_ne x 0 with rfl | h0
  · exact zero_le
  · rw [← WithZero.exp_log h0] at h ⊢
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at h
    rw [WithZero.exp_le_exp]; omega

variable {u : Pl E}
open _root_.IwahoriModel (VLf LocalGL₃ perp)

theorem exists_int_sub (U : Submodule (Ew E u) (VLf u)) (y : VLf u)
    (h : ∀ m, IwahoriModel.IsIntegralLocalVector m → m ∈ perp U → Valued.v (y ⬝ᵥ m) ≤ 1) : ∃ a ∈ U, IwahoriModel.IsIntegralLocalVector (y - a) := by
  obtain ⟨k, hk, H⟩ := adapted U
  obtain ⟨h1, h2⟩ := mem_integralGL_iff.1 hk
  set d := Module.finrank (Ew E u) U
  set t := (k⁻¹).val *ᵥ y with ht
  have hti : ∀ j : Fin (2 * Rank.r), ¬ j.val < d → Valued.v (t j) ≤ 1 := fun j hj => by
    have e : t j = y ⬝ᵥ (((k⁻¹).val)ᵀ *ᵥ Pi.single j 1) := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, ht, dotProduct_comm]; simp
    rw [e]
    refine h _ (fun i => ?_) (fun z hz => ?_)
    · simp only [Matrix.mulVec_single_one, Matrix.col_apply]
      exact h2 j i
    · rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
      simpa using mem_Wd.1 ((H z).1 hz) j hj
  let a' : VLf u := fun i => if i.val < d then t i else 0
  refine ⟨k.val *ᵥ a', (H _).2 ?_, ?_⟩
  · have : (k⁻¹).val *ᵥ (k.val *ᵥ a') = a' := by simp [Matrix.mulVec_mulVec]
    rw [this]; exact mem_Wd.2 fun i hi => by simp [a', hi]
  · have e : y - k.val *ᵥ a' = k.val *ᵥ (t - a') := by
      rw [Matrix.mulVec_sub, ht]; simp [Matrix.mulVec_mulVec]
    rw [e]
    refine (isIntegralLocalVector_mulVec_and_integralLift h1 fun i => ?_).1
    by_cases hi : i.val < d
    · simp [a', hi]
    · simpa [a', hi] using hti i hi

theorem int_of_exists (U : Submodule (Ew E u) (VLf u)) {y m : VLf u} (h : ∃ a ∈ U, IwahoriModel.IsIntegralLocalVector (y - a))
    (hm : IwahoriModel.IsIntegralLocalVector m) (hp : m ∈ perp U) : Valued.v (y ⬝ᵥ m) ≤ 1 := by
  obtain ⟨a, ha, hy⟩ := h
  have : y ⬝ᵥ m = (y - a) ⬝ᵥ m := by
    rw [sub_dotProduct, dotProduct_comm a m, hp a ha, sub_zero]
  rw [this]; exact valuation_dotProduct_le_one hy hm

theorem dual_iff {δ : LocalGL₃ u} {W U : Submodule (Ew E u) (VLf u)} (hU : perp U = W.comap δ.val.mulVecLin) (y : VLf u) :
    (∃ a ∈ U, IwahoriModel.IsIntegralLocalVector (δ.valᵀ *ᵥ y - a)) ↔
      ∀ m ∈ UnitarySimilitudeShimura.lat u (2 * Rank.r) δ ∩ (W : Set (VLf u)), Valued.v (y ⬝ᵥ m) ≤ 1 := by
  have key : ∀ n, y ⬝ᵥ (δ.val *ᵥ n) = (δ.valᵀ *ᵥ y) ⬝ᵥ n := fun n => by
    rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  constructor
  · rintro h m ⟨⟨n, hn, rfl⟩, hmW⟩
    rw [key]
    exact int_of_exists U h hn (by rw [hU]; exact hmW)
  · intro h
    refine exists_int_sub U _ fun n hn hp => ?_
    rw [← key]
    rw [hU] at hp
    exact h _ ⟨⟨n, hn, rfl⟩, hp⟩

theorem dual_same {δ δ' : LocalGL₃ u} {W U U' : Submodule (Ew E u) (VLf u)} (hU : perp U = W.comap δ.val.mulVecLin)
    (hU' : perp U' = W.comap δ'.val.mulVecLin) (hl : UnitarySimilitudeShimura.lat u (2 * Rank.r) δ ∩ (W : Set (VLf u)) = UnitarySimilitudeShimura.lat u (2 * Rank.r) δ' ∩ (W : Set (VLf u)))
    (y : VLf u) : (∃ a ∈ U, IwahoriModel.IsIntegralLocalVector (δ.valᵀ *ᵥ y - a)) ↔ ∃ a ∈ U', IwahoriModel.IsIntegralLocalVector (δ'.valᵀ *ᵥ y - a) := by
  rw [dual_iff hU, dual_iff hU', hl]

theorem quot_iff {δ : LocalGL₃ u} (W : Submodule (Ew E u) (VLf u)) (y : VLf u) :
    (∃ a ∈ W.comap δ.val.mulVecLin, IwahoriModel.IsIntegralLocalVector ((δ⁻¹).val *ᵥ y - a)) ↔ W.mkQ y ∈ W.mkQ '' UnitarySimilitudeShimura.lat u (2 * Rank.r) δ := by
  have hc : ∀ x : VLf u, δ.val *ᵥ ((δ⁻¹).val *ᵥ x) = x := fun x => by simp [Matrix.mulVec_mulVec]
  constructor
  · rintro ⟨a, ha, hi⟩
    refine ⟨_, ⟨_, hi, rfl⟩, ?_⟩
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, Matrix.mulVec_sub, hc]
    have : y - δ.val *ᵥ a - y = - (δ.val *ᵥ a) := by abel
    rw [this]; exact W.neg_mem ha
  · rintro ⟨_, ⟨n, hn, rfl⟩, e⟩
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at e
    refine ⟨(δ⁻¹).val *ᵥ y - n, ?_, ?_⟩
    · show δ.val *ᵥ ((δ⁻¹).val *ᵥ y - n) ∈ W
      rw [Matrix.mulVec_sub, hc]
      have : y - δ.val *ᵥ n = - (δ.val *ᵥ n - y) := by abel
      rw [this]; exact W.neg_mem e
    · have : (δ⁻¹).val *ᵥ y - ((δ⁻¹).val *ᵥ y - n) = n := by abel
      rw [this]; exact hn
end AdaptedLatticeKernels
end IwahoriModel.AdelicLattices
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open scoped Classical
open IsDedekindDomain NumberField Matrix AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace IwahoriModel.AdelicLattices
namespace AdaptedLatticeKernels
open UnitarySimilitudeShimura UnitarySimilitudeShimura.CC
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {n : ℕ}

theorem integralMatrix_adjugate {M : Matrix (Fin n) (Fin n) (Ew E w)} (hM : IsIntegralLocalMatrix₂ M) : IsIntegralLocalMatrix₂ M.adjugate := by
  have e : M.adjugate = (integralLiftMatrix M).adjugate.map (co w) := by
    conv_lhs => rw [← co_integralLiftMatrix hM]
    exact (RingHom.map_adjugate (co w) (integralLiftMatrix M)).symm
  rw [e]; exact fun i j => int_co _

theorem K_of_sub {γ δ : GLw w n} (h : lat w n δ ⊆ lat w n γ) (hd : Valued.v δ.val.det = Valued.v γ.val.det) :
    γ⁻¹ * δ ∈ KOs w n := by
  have hI : IsIntegralLocalMatrix₂ (γ⁻¹ * δ).val := fun i j => by
    have h1 : δ.val *ᵥ Pi.single j 1 ∈ lat w n δ := ⟨Pi.single j 1, fun k => by
      by_cases hk : k = j
      · subst hk; simp
      · simp [hk], rfl⟩
    obtain ⟨y, hy, hy'⟩ := h h1
    have h2 : (γ⁻¹ * δ).val *ᵥ Pi.single j 1 = y := by
      rw [Units.val_mul, ← Matrix.mulVec_mulVec, hy', Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
    have h3 := congrFun h2 i
    rw [Matrix.mulVec_single_one] at h3
    have h4 : (γ⁻¹ * δ).val i j = y i := by rw [← h3]; rfl
    rw [h4]; exact hy i
  have hγ0 : Valued.v γ.val.det ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact (γ.isUnit.map Matrix.detMonoidHom).ne_zero
  have hdet : Valued.v (γ⁻¹ * δ).val.det = 1 := by
    have e : γ.val.det * (γ⁻¹ * δ).val.det = δ.val.det := by
      rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel_left]
    have e2 := congrArg Valued.v e
    rw [map_mul, hd] at e2
    exact mul_left_cancel₀ hγ0 (e2.trans (mul_one _).symm)
  refine mem_integralGL_iff.2 ⟨hI, fun i j => ?_⟩
  rw [Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, map_mul,
    map_inv₀, hdet, inv_one, one_mul]
  exact integralMatrix_adjugate hI i j

variable {u : Pl E}
open _root_.IwahoriModel (VLf LocalGL₃ IsFLat)

theorem lat_one (y : VLf u) : y ∈ UnitarySimilitudeShimura.lat u (2 * Rank.r) (1 : LocalGL₃ u) ↔ IwahoriModel.IsIntegralLocalVector y := by
  constructor
  · rintro ⟨z, hz, e⟩
    have : y = z := by simpa using e
    rw [this]; exact hz
  · intro h; exact ⟨y, h, by simp⟩

theorem prod_step {M : Type} [CommMonoid M] (c : M) (a b N : ℕ) (h : N = a + b) :
    ∏ i : Fin N, (if i.val < a then (1 : M) else c) = c ^ b := by
  subst h
  rw [Fin.prod_univ_add]
  have h1 : ∀ i : Fin a, (if (Fin.castAdd b i).val < a then (1 : M) else c) = 1 := fun i => if_pos i.isLt
  have h2 : ∀ i : Fin b, (if (Fin.natAdd a i).val < a then (1 : M) else c) = c := fun i => if_neg (by simp)
  simp only [h1, h2]
  simp

theorem flat_iff {δ : LocalGL₃ u} {W : Submodule (Ew E u) (VLf u)} (hW : Module.finrank (Ew E u) W = Rank.r) {ϖ : Ew E u}
    (hϖ : Valued.v ϖ = WithZero.exp (-1 : ℤ)) (hI : IsIntegralLocalMatrix₂ δ.val) (hd : Valued.v δ.val.det = WithZero.exp (-(Rank.r : ℤ))) :
    (∀ m ∈ UnitarySimilitudeShimura.lat u (2 * Rank.r) δ, ∃ a ∈ W, ∃ b, IwahoriModel.IsIntegralLocalVector b ∧ m = ϖ • b + a) ↔ IsFLat W 1 δ := by
  have h0 : ϖ ≠ 0 := unif_ne hϖ
  constructor
  · intro H
    obtain ⟨k, hk, Hk⟩ := adapted W
    rw [hW] at Hk
    obtain ⟨k1, k2⟩ := mem_integralGL_iff.1 hk
    let D : LocalGL₃ u := Matrix.GeneralLinearGroup.mkOfDetNeZero
      (diagonal fun i : Fin (2 * Rank.r) => if i.val < Rank.r then 1 else ϖ) (by
        rw [det_diagonal]
        refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
        split_ifs
        exacts [one_ne_zero, h0])
    have hDdet : Valued.v D.val.det = WithZero.exp (-(Rank.r : ℤ)) := by
      show Valued.v (diagonal fun i : Fin (2 * Rank.r) => if i.val < Rank.r then 1 else ϖ).det = _
      have hv1 : ∀ i : Fin (2 * Rank.r), Valued.v (if i.val < Rank.r then (1 : Ew E u) else ϖ) =
          if i.val < Rank.r then 1 else WithZero.exp (-1 : ℤ) := fun i => by
        split_ifs
        exacts [map_one _, hϖ]
      rw [det_diagonal, map_prod]
      simp only [hv1]
      rw [prod_step _ Rank.r Rank.r _ (two_mul _), ← WithZero.exp_nsmul]
      congr 1
      simp
    have hM : ∀ a ∈ W, IwahoriModel.IsIntegralLocalVector a → ∀ b, IwahoriModel.IsIntegralLocalVector b → ∀ c : Ew E u, Valued.v c < 1 →
        a + c • b ∈ UnitarySimilitudeShimura.lat u (2 * Rank.r) (k * D) := fun a haW ha b hb c hc => by
      have hA := (isIntegralLocalVector_mulVec_and_integralLift k2 ha).1
      have hB := (isIntegralLocalVector_mulVec_and_integralLift k2 hb).1
      have hz := mem_Wd.1 ((Hk a).1 haW)
      set A := (k⁻¹).val *ᵥ a
      set B := (k⁻¹).val *ᵥ b
      have ht : (k⁻¹).val *ᵥ (a + c • b) = A + c • B := by rw [Matrix.mulVec_add, Matrix.mulVec_smul]
      let x : VLf u := fun i => if i.val < Rank.r then (A + c • B) i else ϖ⁻¹ * (A + c • B) i
      have hvc : Valued.v (ϖ⁻¹ * c) ≤ 1 := by
        rw [map_mul, map_inv₀, hϖ]
        exact inv_mul_le_one_of_le₀ (lt_one_le hc) zero_le
      refine ⟨x, fun i => ?_, ?_⟩
      · by_cases hi : i.val < Rank.r
        · simp only [x, if_pos hi, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          refine (Valuation.map_add_le _ (hA i) ?_)
          rw [map_mul]; exact mul_le_one' hc.le (hB i)
        · simp only [x, if_neg hi, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hz i hi, zero_add]
          rw [← mul_assoc, map_mul]; exact mul_le_one' hvc (hB i)
      · have hD : D.val *ᵥ x = A + c • B := by
          funext i
          show ((diagonal fun i : Fin (2 * Rank.r) => if i.val < Rank.r then 1 else ϖ) *ᵥ x) i = _
          rw [Matrix.mulVec_diagonal]
          by_cases hi : i.val < Rank.r
          · simp only [x, if_pos hi, one_mul]
          · simp only [x, if_neg hi]; rw [mul_inv_cancel_left₀ h0]
        rw [Units.val_mul, ← Matrix.mulVec_mulVec, hD, ← ht]
        simp [Matrix.mulVec_mulVec]
    have hϖ1 : Valued.v ϖ < 1 := by
      rw [hϖ, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
    have hdec : ∀ m ∈ UnitarySimilitudeShimura.lat u (2 * Rank.r) δ, ∃ a ∈ W, IwahoriModel.IsIntegralLocalVector a ∧ ∃ b, IwahoriModel.IsIntegralLocalVector b ∧ m = a + ϖ • b := fun m hm => by
      obtain ⟨a, ha, b, hb, e⟩ := H m hm
      refine ⟨a, ha, ?_, b, hb, by rw [e, add_comm]⟩
      obtain ⟨z, hz, ez⟩ := hm
      have hmi := (isIntegralLocalVector_mulVec_and_integralLift hI hz).1
      rw [← ez] at hmi
      have : a = m - ϖ • b := by rw [e]; abel
      intro i
      rw [this, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      refine (Valuation.map_sub_le _ (hmi i) ?_)
      rw [map_mul]; exact mul_le_one' hϖ1.le (hb i)
    have hsub : UnitarySimilitudeShimura.lat u (2 * Rank.r) δ ⊆ UnitarySimilitudeShimura.lat u (2 * Rank.r) (k * D) := fun m hm => by
      obtain ⟨a, ha, hai, b, hb, e⟩ := hdec m hm
      rw [e]; exact hM a ha hai b hb ϖ hϖ1
    have hdet : Valued.v δ.val.det = Valued.v (k * D).val.det := by
      rw [hd, Units.val_mul, Matrix.det_mul, map_mul, v_det_K hk, one_mul, hDdet]
    have hlat : UnitarySimilitudeShimura.lat u (2 * Rank.r) δ = UnitarySimilitudeShimura.lat u (2 * Rank.r) (k * D) := by
      have := lat_mul_K (k * D) (K_of_sub hsub hdet)
      rwa [mul_inv_cancel_left] at this
    intro y
    constructor
    · intro hy
      obtain ⟨a, ha, hai, b, hb, e⟩ := hdec y hy
      exact ⟨a, ⟨(lat_one a).2 hai, ha⟩, b, (lat_one b).2 hb, ϖ, hϖ1, e⟩
    · rintro ⟨a, ⟨ha, haW⟩, b, hb, c, hc, rfl⟩
      rw [hlat]; exact hM a haW ((lat_one a).1 ha) b ((lat_one b).1 hb) c hc
  · intro H m hm
    obtain ⟨a, ⟨_, haW⟩, b, hb, c, hc, e⟩ := (H m).1 hm
    refine ⟨a, haW, (ϖ⁻¹ * c) • b, fun i => ?_, ?_⟩
    · rw [Pi.smul_apply, smul_eq_mul, map_mul, map_mul, map_inv₀, hϖ]
      exact mul_le_one' (inv_mul_le_one_of_le₀ (lt_one_le hc) zero_le) ((lat_one b).1 hb i)
    · rw [e, smul_smul, mul_inv_cancel_left₀ h0, add_comm]

end AdaptedLatticeKernels
end IwahoriModel.AdelicLattices
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField IsLocalRing
open scoped Matrix
noncomputable section
namespace IwahoriModel.AdelicLattices
namespace AdaptedLatticeKernels
open _root_.IwahoriModel
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS Inv tp IsOrderLinearHom orderActionOnPoints IsFrob Ord KEq)
open _root_.UnitaryShimuraModels.AbS
variable {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E}

theorem v_inv_det (δ : LocalGL₃ u) : Valued.v (δ⁻¹).val.det = (Valued.v δ.val.det)⁻¹ := by
  rw [Matrix.coe_units_inv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', map_inv₀]

theorem exists_val {l r : ℕ} (hl : Valued.v (l : DefiniteUnitaryGroup.Ew E u) = WithZero.exp (-1 : ℤ)) {δ : LocalGL₃ u} (hB : HasBoundedDenominators l r δ) :
    ∃ a : ℕ, Valued.v ((l : DefiniteUnitaryGroup.Ew E u) ^ (2 * Rank.r * r) * (δ⁻¹).val.det) = WithZero.exp (-(a : ℤ)) := by
  have hl0 : (l : DefiniteUnitaryGroup.Ew E u) ≠ 0 := UnitarySimilitudeShimura.CC.unif_ne hl
  set M := (l : DefiniteUnitaryGroup.Ew E u) ^ r • (δ⁻¹).val with hMd
  have hM : UnitarySimilitudeShimura.IsIntegralLocalMatrix₂ M := fun i j => by simpa [M] using hB.2 i j
  have e : (l : DefiniteUnitaryGroup.Ew E u) ^ (2 * Rank.r * r) * (δ⁻¹).val.det = M.det := by
    rw [hMd, Matrix.det_smul, Fintype.card_fin, ← pow_mul, mul_comm r (2 * Rank.r)]
  have hd0 : (δ⁻¹).val.det ≠ 0 := ((δ⁻¹).isUnit.map Matrix.detMonoidHom).ne_zero
  have hne : Valued.v M.det ≠ 0 := by
    rw [Valuation.ne_zero_iff, ← e]; exact mul_ne_zero (pow_ne_zero _ hl0) hd0
  have hle : Valued.v M.det ≤ 1 := by
    have e2 : M.det = UnitarySimilitudeShimura.CC.co u (UnitarySimilitudeShimura.CC.integralLiftMatrix M).det := by
      conv_lhs => rw [← UnitarySimilitudeShimura.CC.co_integralLiftMatrix hM]
      exact (RingHom.map_det (UnitarySimilitudeShimura.CC.co u) (UnitarySimilitudeShimura.CC.integralLiftMatrix M)).symm
    rw [e2]; exact UnitarySimilitudeShimura.CC.int_co _
  rw [e]
  rw [← WithZero.exp_log hne, ← WithZero.exp_zero, WithZero.exp_le_exp] at hle
  refine ⟨(-(WithZero.log (Valued.v M.det))).toNat, ?_⟩
  conv_lhs => rw [← WithZero.exp_log hne]
  congr 1
  omega

variable {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W] {κ : Type} [Field κ] {g : ℕ}
  {L : SplitPlaceIdempotents O W} {w : W} {t : ℕ}

theorem ker₁ {S : ReductionSystem κ g L w u t} {p : S.P} {δ : LocalGL₃ u} {r : ℕ} {φ : Hom (S.ob p).X (S.ob (S.act p δ)).X}
    (hφ : S.Red p δ r φ) (hz : ∀ y, S.s₁ (S.act p δ) y = 0 ↔ ∃ a ∈ S.W₂ (S.act p δ), IsIntegralLocalVector (y - a))
    (hW : S.W₂ (S.act p δ) = (S.W₂ p).comap δ.val.mulVecLin) (y : VLf u) :
    Hom.app φ _ (S.s₁ p y) = 0 ↔ (S.W₂ p).mkQ (L.l ^ r • y) ∈ (S.W₂ p).mkQ '' UnitarySimilitudeShimura.lat u (2 * Rank.r) δ := by
  have e : Hom.app φ _ (S.s₁ p y) = S.s₁ (S.act p δ) (L.l ^ r • ((δ⁻¹).val *ᵥ y)) := by
    have := hφ.h₁ ((δ⁻¹).val *ᵥ y)
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec] at this
    rw [this, map_nsmul]
  have e2 : (δ⁻¹).val *ᵥ (L.l ^ r • y) = L.l ^ r • ((δ⁻¹).val *ᵥ y) := Matrix.mulVec_smul _ _ _
  rw [e, hz, hW, ← IwahoriModel.AdelicLattices.AdaptedLatticeKernels.quot_iff, e2]

theorem ker₂ {S : ReductionSystem κ g L w u t} {p : S.P} {δ : LocalGL₃ u} {r : ℕ} {φ : Hom (S.ob p).X (S.ob (S.act p δ)).X}
    (hφ : S.Red p δ r φ) (hz : ∀ y, S.s₂ (S.act p δ) y = 0 ↔ ∃ a ∈ conn (S.s₂ (S.act p δ)), IsIntegralLocalVector (y - a))
    (y : VLf u) : Hom.app φ _ (S.s₂ p y) = 0 ↔
      ∃ a ∈ conn (S.s₂ (S.act p δ)), IsIntegralLocalVector (δ.valᵀ *ᵥ (L.l ^ r • y) - a) := by
  have e : Hom.app φ _ (S.s₂ p y) = S.s₂ (S.act p δ) (L.l ^ r • (δ.valᵀ *ᵥ y)) := by
    have := hφ.h₂ (δ.valᵀ *ᵥ y)
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.transpose_one, Matrix.one_mulVec] at this
    rw [this, map_nsmul]
  have e2 : δ.valᵀ *ᵥ (L.l ^ r • y) = L.l ^ r • (δ.valᵀ *ᵥ y) := Matrix.mulVec_smul _ _ _
  rw [e, hz, e2]
end AdaptedLatticeKernels
end IwahoriModel.AdelicLattices
namespace IwahoriModel
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS Inv tp IsOrderLinearHom orderActionOnPoints IsFrob Ord KEq)
open _root_.UnitaryShimuraModels.AbS

theorem rSysEq_of_frobeniusAtPlaceRecognition (hR : ReductionSystemSubspaces) (hP : OrdinaryIsogenyDeterminedByPoints) (hF : FrobeniusAtPlaceRecognition) (hL : LatticesOfHeckeType) : RSysEq := by
  intro O _ _ _ _ _ W _ L g κ _ _ E _ _ u w t S hl hdeg hnt p δ δ' r φ φ' hB hB' hφ hφ'
  have hw := hR O W L g κ E u w t S hl hdeg hnt
  have hl0 : (L.l : DefiniteUnitaryGroup.Ew E u) ≠ 0 := UnitarySimilitudeShimura.CC.unif_ne hdeg.2
  constructor
  · intro hb hs
    obtain ⟨a, ha⟩ := IwahoriModel.AdelicLattices.AdaptedLatticeKernels.exists_val hdeg.2 hB
    have ha' : Valued.v ((L.l : DefiniteUnitaryGroup.Ew E u) ^ (2 * Rank.r * r) * (δ'⁻¹).val.det) = WithZero.exp (-(a : ℤ)) := by
      rw [← ha, map_mul, map_mul, IwahoriModel.AdelicLattices.AdaptedLatticeKernels.v_inv_det, IwahoriModel.AdelicLattices.AdaptedLatticeKernels.v_inv_det, hs.2.2]
    refine hP O W L g κ hl w r t (S.ob p) (S.ob (S.act p δ)) (S.ob (S.act p δ')) (S.c p) (S.c _) (S.c _) φ φ' a hnt
      (S.rk p) (S.pol p) (S.pol _) (S.pol _) hφ.atPlace₃ hφ'.atPlace₃ hb (((hw p).2.2.2.1).1 hb) (hφ.dg a ha).1 (hφ'.dg a ha').1 ?_
    rintro x (hx | hx)
    · obtain ⟨n, hn, -⟩ := id hx
      obtain ⟨y, -, rfl⟩ := (S.sp₁ p).surj n x hx hn
      rw [IwahoriModel.AdelicLattices.AdaptedLatticeKernels.ker₁ hφ (hw (S.act p δ)).2.1 ((hw p).1 δ).2,
        IwahoriModel.AdelicLattices.AdaptedLatticeKernels.ker₁ hφ' (hw (S.act p δ')).2.1 ((hw p).1 δ').2, hs.2.1]
    · obtain ⟨n, hn, -⟩ := id hx
      obtain ⟨y, -, rfl⟩ := (S.sp₂ p).surj n x hx hn
      rw [IwahoriModel.AdelicLattices.AdaptedLatticeKernels.ker₂ hφ (hw (S.act p δ)).2.2.1, IwahoriModel.AdelicLattices.AdaptedLatticeKernels.ker₂ hφ' (hw (S.act p δ')).2.2.1]
      exact IwahoriModel.AdelicLattices.AdaptedLatticeKernels.dual_same ((hw p).1 δ).1 ((hw p).1 δ').1 hs.1 _
  · intro hO hT hr
    subst hr
    obtain ⟨-, hT2, -⟩ := hL E u L.l hdeg
    obtain ⟨-, hint, hv⟩ := hT2 Rank.r (by omega) δ hT
    have hTyp : L.IsIsogenyOfHeckeType w Rank.r (S.c p) (S.c (S.act p δ)) φ :=
      { toAtW := hφ.atPlace₃, dv := hφ.dv hint, dg := (hφ.dg _ hv).1,
        dgc := by
          have h2 := (hφ.dg _ hv).2
          rwa [show 4 * Rank.r * 1 - (2 * Rank.r - Rank.r) = 2 * Rank.r + Rank.r by omega] at h2 }
    obtain ⟨hW12, hfin⟩ := (hw p).2.2.2.2.1 hO
    have hdet : Valued.v δ.val.det = WithZero.exp (-(Rank.r : ℤ)) := by
      simpa using UnitarySimilitudeShimura.CC.v_det_T (j := Rank.r) (by omega) hT
    rw [(hF O W L g κ hl w t (S.ob p) (S.ob (S.act p δ)) (S.c p) (S.c _) hnt (S.rk p) (S.pol p) (S.pol _)).2.1 φ hTyp hO,
      ← IwahoriModel.AdelicLattices.AdaptedLatticeKernels.flat_iff hfin hdeg.2 hint hdet, hW12]
    have h1 : ∀ y : VLf u, L.l ^ 1 • y = (L.l : DefiniteUnitaryGroup.Ew E u) • y := fun y => by
      rw [pow_one, Nat.cast_smul_eq_nsmul]
    have hz := (hw p).2.1
    have hk := fun y => IwahoriModel.AdelicLattices.AdaptedLatticeKernels.ker₁ hφ (hw (S.act p δ)).2.1 ((hw p).1 δ).2 y
    constructor
    · intro H m hm
      have hy : (L.l : DefiniteUnitaryGroup.Ew E u) • ((L.l : DefiniteUnitaryGroup.Ew E u)⁻¹ • m) = m := smul_inv_smul₀ hl0 m
      have hk0 := (hk ((L.l : DefiniteUnitaryGroup.Ew E u)⁻¹ • m)).2 ⟨m, hm, by rw [h1, hy]⟩
      obtain ⟨a, ha, hi⟩ := (hz _).1 (H _ (And.intro hk0 ((S.sp₁ p).pr _)))
      refine ⟨(L.l : DefiniteUnitaryGroup.Ew E u) • a, (S.W₂ p).smul_mem _ ha, _, hi, ?_⟩
      rw [smul_sub, hy]; abel
    · rintro H x ⟨hx, hpr⟩
      obtain ⟨n, hn, -⟩ := id hpr
      obtain ⟨y, -, rfl⟩ := (S.sp₁ p).surj n x hpr hn
      obtain ⟨m, hm, e⟩ := (hk y).1 hx
      obtain ⟨a, ha, b, hb, rfl⟩ := H m hm
      rw [h1, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at e
      have e3 : a - ((L.l : DefiniteUnitaryGroup.Ew E u) • b + a - (L.l : DefiniteUnitaryGroup.Ew E u) • y) = (L.l : DefiniteUnitaryGroup.Ew E u) • (y - b) := by
        rw [smul_sub]; abel
      have e2 : y - b ∈ S.W₂ p := by
        have := (S.W₂ p).smul_mem ((L.l : DefiniteUnitaryGroup.Ew E u)⁻¹) ((S.W₂ p).sub_mem ha e)
        rwa [e3, inv_smul_smul₀ hl0] at this
      exact (hz y).2 ⟨y - b, e2, by rw [sub_sub_cancel]; exact hb⟩

end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix
noncomputable section
namespace IwahoriModel.AdelicLattices
namespace LevelSubgroupIntegrality
open _root_.IwahoriModel _root_.IwahoriModel.SG
variable {E : Type} [Field E] [NumberField E] {v : AutomorphyLiftingStatement.Pl E}

theorem v_nat (n : ℕ) : Valued.v (n : DefiniteUnitaryGroup.Ew E v) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ]; exact Valuation.map_add_le _ ih (by simp)

theorem v_int (n : ℤ) : Valued.v (n : DefiniteUnitaryGroup.Ew E v) ≤ 1 := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa using v_nat (v := v) m
  · rw [Int.cast_neg, Valuation.map_neg]; simpa using v_nat (v := v) m

theorem v_unit {l n : ℕ} (hp : l.Prime) (hl : Valued.v (l : DefiniteUnitaryGroup.Ew E v) = WithZero.exp (-1 : ℤ)) (hn : ¬ l ∣ n) :
    Valued.v (n : DefiniteUnitaryGroup.Ew E v) = 1 := by
  have hc : IsCoprime (n : ℤ) (l : ℤ) := Int.isCoprime_iff_gcd_eq_one.2 (by
    rw [Int.gcd_natCast_natCast]; exact Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 hn))
  obtain ⟨a, b, hab⟩ := hc
  refine le_antisymm (v_nat n) (not_lt.1 fun h => ?_)
  have hl1 : WithZero.exp (-1 : ℤ) < 1 := by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  have h1 : Valued.v ((a : DefiniteUnitaryGroup.Ew E v) * n + b * l) < 1 := by
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' (v_int a)) h
    · rw [map_mul, hl]; exact lt_of_le_of_lt (mul_le_of_le_one_left' (v_int b)) hl1
  have h2 : ((a : DefiniteUnitaryGroup.Ew E v) * n + b * l) = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → DefiniteUnitaryGroup.Ew E v) hab
  rw [h2, map_one] at h1; exact lt_irrefl _ h1

theorem integralVector_zero : IsIntegralLocalVector (0 : VLf v) := fun i => by simp

theorem integralVector_of_nsmul {l n : ℕ} (hp : l.Prime) (hl : Valued.v (l : DefiniteUnitaryGroup.Ew E v) = WithZero.exp (-1 : ℤ))
    (hn : ¬ l ∣ n) {a : VLf v} (h : IsIntegralLocalVector (n • a)) : IsIntegralLocalVector a := fun i => by
  have := h i
  rwa [Pi.smul_apply, nsmul_eq_mul, map_mul, v_unit hp hl hn, one_mul] at this

theorem integralVector_mulVec {M : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (DefiniteUnitaryGroup.Ew E v)} (hM : ∀ i j, Valued.v (M i j) ≤ 1) {a : VLf v}
    (ha : IsIntegralLocalVector a) : IsIntegralLocalVector (M *ᵥ a) := fun i => by
  show Valued.v (∑ j, M i j * a j) ≤ 1
  exact Valuation.map_sum_le Valued.v fun j _ => by rw [map_mul]; exact mul_le_one' (hM i j) (ha j)

theorem integralVector_mulVec_iff {M N : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (DefiniteUnitaryGroup.Ew E v)} (hM : ∀ i j, Valued.v (M i j) ≤ 1)
    (hN : ∀ i j, Valued.v (N i j) ≤ 1) (hNM : N * M = 1) {a : VLf v} : IsIntegralLocalVector (M *ᵥ a) ↔ IsIntegralLocalVector a :=
  ⟨fun h => by have := integralVector_mulVec hN h; rwa [mulVec_mulVec, hNM, one_mulVec] at this, integralVector_mulVec hM⟩

variable {k : Type} [Field k] [NumberField k] {D : Dat k} {L : SplitPlaceIdempotents D.O D.I} {w : D.I} (lw : PELLocalDataAtPlace D L w v)

theorem mem1 (a : VLf v) : lw.ι₁ a ∈ D.Λ ↔ IsIntegralLocalVector a := by
  have h := lw.mem a 0 0 (Submodule.zero_mem _)
  rw [map_zero, add_zero, add_zero] at h
  rw [h]; exact ⟨fun h => h.1, fun h => ⟨h, integralVector_zero, Submodule.zero_mem _⟩⟩

theorem valuation_entry_le_one_of_stabilizes_lattice (γ : D.G) (M : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (DefiniteUnitaryGroup.Ew E v)) (hγ : ∀ y, γ • y ∈ D.Λ ↔ y ∈ D.Λ)
    (h1 : ∀ a, γ • lw.ι₁ a = lw.ι₁ (M *ᵥ a)) : ∀ i j, Valued.v (M i j) ≤ 1 := fun i j => by
  have hc : IsIntegralLocalVector (Pi.single j 1 : VLf v) := fun r => by
    by_cases h : r = j
    · subst h; simp
    · rw [Pi.single_eq_of_ne h]; simp
  have := (mem1 lw _).1 (by rw [← h1]; exact (hγ _).2 ((mem1 lw _).2 hc)) i
  rw [mulVec_single_one] at this; exact this
end LevelSubgroupIntegrality
end AdelicLattices
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open NumberField Matrix
noncomputable section
namespace IwahoriModel.AdelicLattices
namespace LevelSubgroupIntegrality
open _root_.IwahoriModel _root_.IwahoriModel.SG
variable {E : Type} [Field E] [NumberField E] {v : AutomorphyLiftingStatement.Pl E}
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {L : SplitPlaceIdempotents D.O D.I} {w : D.I} (lw : PELLocalDataAtPlace D L w v)

theorem integralVector_sub {x y : VLf v} (hx : IsIntegralLocalVector x) (hy : IsIntegralLocalVector y) : IsIntegralLocalVector (x - y) :=
  fun i => Valuation.map_sub_le _ (hx i) (hy i)

theorem integralVector_smul₂ {c : DefiniteUnitaryGroup.Ew E v} {x : VLf v} (hc : Valued.v c ≤ 1) (hx : IsIntegralLocalVector x) : IsIntegralLocalVector (c • x) := fun i => by
  rw [Pi.smul_apply, smul_eq_mul, map_mul]; exact mul_le_one' hc (hx i)

theorem lvl_gen (γ : D.G) (M M' : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (DefiniteUnitaryGroup.Ew E v)) (c N : ℕ)
    (h1 : ∀ a, γ • lw.ι₁ a = lw.ι₁ (M *ᵥ a)) (h2 : ∀ a, γ • lw.ι₂ a = lw.ι₂ (M' *ᵥ a))
    (h0 : ∀ z ∈ lw.Vo, γ • z = z) (hM : ∀ i j, Valued.v ((c : DefiniteUnitaryGroup.Ew E v) * M i j) ≤ 1)
    (hM' : ∀ i j, Valued.v ((c : DefiniteUnitaryGroup.Ew E v) * M' i j) ≤ 1) (hN : ¬ L.l ∣ N) {y : D.V} (hy : N • y ∈ D.Λ) :
    c • (γ • y) - c • y ∈ D.Λ := by
  obtain ⟨α, β, z, hz, rfl⟩ := lw.dec y
  have hl := lw.deg.2
  have hy' : lw.ι₁ (N • α) + lw.ι₂ (N • β) + N • z ∈ D.Λ := by
    simpa only [map_nsmul, smul_add] using hy
  obtain ⟨hα, hβ, -⟩ := (lw.mem _ _ _ (lw.Vo.toAddSubmonoid.nsmul_mem hz N)).1 hy'
  have hα' := integralVector_of_nsmul L.prime hl hN hα
  have hβ' := integralVector_of_nsmul L.prime hl hN hβ
  have key : ∀ (P : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (DefiniteUnitaryGroup.Ew E v)), (∀ i j, Valued.v ((c : DefiniteUnitaryGroup.Ew E v) * P i j) ≤ 1) →
      ∀ x : VLf v, IsIntegralLocalVector x → IsIntegralLocalVector (c • (P *ᵥ x) - c • x) := fun P hP x hx => by
    rw [← Nat.cast_smul_eq_nsmul (DefiniteUnitaryGroup.Ew E v), ← Nat.cast_smul_eq_nsmul (DefiniteUnitaryGroup.Ew E v), ← smul_mulVec]
    exact integralVector_sub (integralVector_mulVec (fun i j => by rw [Matrix.smul_apply, smul_eq_mul]; exact hP i j) hx)
      (integralVector_smul₂ (v_nat c) hx)
  have e : c • (γ • (lw.ι₁ α + lw.ι₂ β + z)) - c • (lw.ι₁ α + lw.ι₂ β + z) =
      lw.ι₁ (c • (M *ᵥ α) - c • α) + lw.ι₂ (c • (M' *ᵥ β) - c • β) + 0 := by
    rw [smul_add γ, smul_add γ, h1, h2, h0 z hz]; simp only [map_sub, map_nsmul, smul_add]; abel
  rw [e]
  exact (lw.mem _ _ 0 (Submodule.zero_mem _)).2 ⟨key M hM α hα', key M' hM' β hβ', Submodule.zero_mem _⟩

theorem nsmul_inv' (n : ℕ) (hn : n ≠ 0) (y : D.V) : n • ((n : ℚ)⁻¹ • y) = y := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn), one_smul]

theorem inc_mem_level_iff (i : Lev D) (hn : ¬ L.l ∣ i.n) (hm : ¬ L.l ∣ i.m) (a : LocalGL₃ v) : lw.inc a ∈ i.K ↔ a ∈ KLf v := by
  rw [UnitarySimilitudeShimura.CC.mem_integralGL_iff]
  constructor
  · intro h
    have h' : lw.inc a⁻¹ ∈ i.K := by rw [map_inv]; exact i.K.inv_mem h
    exact ⟨valuation_entry_le_one_of_stabilizes_lattice lw _ _ h.1 (lw.inc₁ a), valuation_entry_le_one_of_stabilizes_lattice lw _ _ h'.1 (lw.inc₁ a⁻¹)⟩
  · rintro ⟨h1, h2⟩
    have g1 : ∀ i j, Valued.v (((1 : ℕ) : DefiniteUnitaryGroup.Ew E v) * a.val i j) ≤ 1 := fun i j => by
      rw [Nat.cast_one, one_mul]; exact h1 i j
    have g2 : ∀ i j, Valued.v (((1 : ℕ) : DefiniteUnitaryGroup.Ew E v) * ((a⁻¹).val)ᵀ i j) ≤ 1 := fun i j => by
      rw [Nat.cast_one, one_mul]; exact h2 j i
    refine ⟨fun y => ?_, fun j => ?_, fun r => ?_⟩
    · obtain ⟨α, β, z, hz, rfl⟩ := lw.dec y
      rw [smul_add, smul_add, lw.inc₁, lw.inc₂, lw.inc₀ a z hz, lw.mem _ _ _ hz, lw.mem _ _ _ hz,
        integralVector_mulVec_iff h1 h2 (Units.inv_mul a),
        integralVector_mulVec_iff (M := ((a⁻¹).val)ᵀ) (N := a.valᵀ) (fun i j => h2 j i) (fun i j => h1 j i)
          (by rw [← transpose_mul, Units.inv_mul, transpose_one])]
    · have := lvl_gen lw (lw.inc a) _ _ 1 i.n (lw.inc₁ a) (lw.inc₂ a) (lw.inc₀ a) g1 g2 hn
        (y := (i.n : ℚ)⁻¹ • D.e j) (by rw [nsmul_inv' _ (by have := i.hn; omega)]; exact D.e_mem j)
      simpa only [one_smul] using this
    · have := lvl_gen lw (lw.inc a) _ _ 1 i.m (lw.inc₁ a) (lw.inc₂ a) (lw.inc₀ a) g1 g2 hm (i.hx r)
      simpa only [one_smul] using this

theorem exists_local_component_commute (i : Lev D) (a : D.G) (ha : a ∈ i.K) :
    ∃ b ∈ KLf v, ∀ δ, Commute (a * (lw.inc b)⁻¹) (lw.inc δ) := by
  have ha' : a⁻¹ ∈ i.K := i.K.inv_mem ha
  refine ⟨lw.cw a, UnitarySimilitudeShimura.CC.mem_integralGL_iff.2 ⟨valuation_entry_le_one_of_stabilizes_lattice lw a _ ha.1 (lw.cw₁ a), by
    rw [← map_inv]; exact valuation_entry_le_one_of_stabilizes_lattice lw a⁻¹ _ ha'.1 (lw.cw₁ a⁻¹)⟩, fun δ => ?_⟩
  obtain ⟨ν, hν⟩ := lw.cw₂ a
  have x1 : ∀ c, (a * (lw.inc (lw.cw a))⁻¹) • lw.ι₁ c = lw.ι₁ c := fun c => by
    rw [mul_smul, ← map_inv, lw.inc₁, lw.cw₁, mulVec_mulVec, Units.mul_inv, one_mulVec]
  have x2 : ∀ c, (a * (lw.inc (lw.cw a))⁻¹) • lw.ι₂ c = lw.ι₂ (ν • c) := fun c => by
    rw [mul_smul, ← map_inv, lw.inc₂, inv_inv, hν]
    try simp only [smul_mulVec]
    rw [mulVec_mulVec, ← transpose_mul, Units.mul_inv, transpose_one, one_mulVec]
  have x0 : ∀ z ∈ lw.Vo, (a * (lw.inc (lw.cw a))⁻¹) • z = a • z := fun z hz => by
    rw [mul_smul, ← map_inv, lw.inc₀ _ z hz]
  have e : ∀ y : D.V, ((a * (lw.inc (lw.cw a))⁻¹) * lw.inc δ) • y = (lw.inc δ * (a * (lw.inc (lw.cw a))⁻¹)) • y := by
    intro y
    obtain ⟨α, β, z, hz, rfl⟩ := lw.dec y
    have l1 : ((a * (lw.inc (lw.cw a))⁻¹) * lw.inc δ) • (lw.ι₁ α + lw.ι₂ β + z) =
        lw.ι₁ (δ.val *ᵥ α) + lw.ι₂ (ν • ((δ⁻¹.val)ᵀ *ᵥ β)) + a • z := by
      rw [mul_smul, smul_add (lw.inc δ), smul_add (lw.inc δ), lw.inc₁, lw.inc₂, lw.inc₀ δ z hz,
        smul_add, smul_add, x1, x2, x0 z hz]
    have r1 : (lw.inc δ * (a * (lw.inc (lw.cw a))⁻¹)) • (lw.ι₁ α + lw.ι₂ β + z) =
        lw.ι₁ (δ.val *ᵥ α) + lw.ι₂ (ν • ((δ⁻¹.val)ᵀ *ᵥ β)) + a • z := by
      rw [mul_smul, smul_add (a * (lw.inc (lw.cw a))⁻¹), smul_add (a * (lw.inc (lw.cw a))⁻¹), x1, x2, x0 z hz,
        smul_add, smul_add, lw.inc₁, lw.inc₂, lw.inc₀ δ _ (lw.cw₀ a z hz), mulVec_smul]
    rw [l1, r1]
  have := D.G_faith ((a * (lw.inc (lw.cw a))⁻¹ * lw.inc δ) * (lw.inc δ * (a * (lw.inc (lw.cw a))⁻¹))⁻¹)
    fun y => by rw [mul_smul, e, smul_inv_smul, sub_self]; exact Submodule.zero_mem _
  exact mul_inv_eq_one.1 this
end LevelSubgroupIntegrality
end AdelicLattices
end IwahoriModel
end
end
