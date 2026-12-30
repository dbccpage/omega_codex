import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.TensorLatticeStatements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CohomologyBounds.CoherentBaseChange
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryFaces.GlobalIwasawa
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryFaces.GeneralLinearFaces
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.NilpotentEntryBounds
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.FiniteDifferences
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DegreeShifting.SkewMatrixMultiple
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.LatticeCoordinates
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.IntegralDuality.UniversalCoefficients
import Gln.Reciprocity.RegularWeight.NumberFields.CMFields.PlacesUnderEmbeddings
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.Topology
section
namespace IntegralDuality

theorem chineseRemainderElementExists_of : WeightedShifting.SiegelBlockStatements.ChineseRemainderElementExists := by
  intro F _ _ p _ k w hw hc
  exact ChineseRemainderSelfAdjointElement.exists_selfAdjoint_chineseRemainder_elem p k w hw hc

end IntegralDuality
end
section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality
namespace ScalarUnitExistence
section partA
open Matrix
open IwahoriModel (Rank)
open IwahoriModel.VH (UUq siegel)
variable [Rank] {F : Type} [Field F] [StarRing F]
def scalarGL₂ (t : F) (ht : t ≠ 0) : GL (Fin Rank.r) F :=
  ⟨t • 1, t⁻¹ • 1, by rw [smul_mul_smul_comm, mul_inv_cancel₀ ht, one_mul, one_smul],
    by rw [smul_mul_smul_comm, inv_mul_cancel₀ ht, one_mul, one_smul]⟩
theorem sc_val (t : F) (ht : t ≠ 0) : (scalarGL₂ t ht).val = t • 1 := rfl
theorem sc_inv_val (t : F) (ht : t ≠ 0) : (scalarGL₂ t ht)⁻¹.val = t⁻¹ • 1 := rfl
theorem sc_inv_star (t : F) (ht : t ≠ 0) : ((scalarGL₂ t ht)⁻¹.val)ᴴ = (star t)⁻¹ • 1 := by
  rw [sc_inv_val, conjTranspose_smul, conjTranspose_one, star_inv₀]
def dMat (t : F) (ht : t ≠ 0) : UnitaryLift.EvenUnitaryGroup Rank.r F := UnitaryLift.mH (scalarGL₂ t ht)
theorem mat_dMat (t : F) (ht : t ≠ 0) : UnitaryLift.mat (dMat t ht) = fromBlocks (t • 1) 0 0 ((star t)⁻¹ • 1) := by
  rw [dMat, UnitaryLift.mat_siegelLevi₂, sc_val, sc_inv_star]
theorem mat_dMat_inv (t : F) (ht : t ≠ 0) : UnitaryLift.mat (dMat t ht)⁻¹ = fromBlocks (t⁻¹ • 1) 0 0 (star t • 1) := by
  rw [dMat, ← map_inv, UnitaryLift.mat_siegelLevi₂, inv_inv]
  show fromBlocks (t⁻¹ • 1) 0 0 ((scalarGL₂ t ht).val)ᴴ = _
  rw [sc_val, conjTranspose_smul, conjTranspose_one]
theorem dMat_mem_siegel (t : F) (ht : t ≠ 0) : dMat t ht ∈ siegel F := by
  show (UnitaryLift.mat (dMat t ht)).toBlocks₂₁ = 0
  rw [mat_dMat, toBlocks_fromBlocks₂₁]
theorem conj_mat (t : F) (ht : t ≠ 0) (g : UnitaryLift.EvenUnitaryGroup Rank.r F) :
    UnitaryLift.mat ((dMat t ht)⁻¹ * g * dMat t ht) = fromBlocks (UnitaryLift.mat g).toBlocks₁₁ (((t * star t)⁻¹) • (UnitaryLift.mat g).toBlocks₁₂)
      ((t * star t) • (UnitaryLift.mat g).toBlocks₂₁) (UnitaryLift.mat g).toBlocks₂₂ := by
  have hs : star t ≠ 0 := star_ne_zero.2 ht
  rw [UnitaryLift.mat_mul, UnitaryLift.mat_mul, mat_dMat, mat_dMat_inv, ← fromBlocks_toBlocks (UnitaryLift.mat g), fromBlocks_multiply,
    fromBlocks_multiply]
  simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero,
    zero_add, smul_smul]
  congr 1
  · rw [mul_inv_cancel₀ ht, one_smul]
  · rw [mul_inv, mul_comm]
  · rw [inv_mul_cancel₀ hs, one_smul]
end partA
section partB
open NumberField
open AdelicSymplecticBasics (Pl Fv toV)
open Matrix
open IwahoriModel (Rank)
open IwahoriModel.VH (UUq rationalToAdelicUnitary₂ unitaryLocalComponent ix4 siegel)
open ScalarUnitExistence
variable [Rank] {F : CharactersWithLocalConditions.Fld} [NumberField F] [IsCMField F]
def dEnt (v : Pl F) (t : F) (i : Fin (2 * Rank.r)) : Fv F v := if i.val < Rank.r then toV v t else toV v (star t)⁻¹
theorem cmpUU_dMat_eq_diagonal (v : Pl F) (t : F) (ht : t ≠ 0) :
    (unitaryLocalComponent v (rationalToAdelicUnitary₂ F (dMat t ht))).val = diagonal (dEnt v t) := by
  refine Matrix.ext fun a b => ?_
  obtain ⟨p, rfl⟩ := ix4.surjective a
  obtain ⟨q, rfl⟩ := ix4.surjective b
  rw [← WeightedShifting.NilpotentBlockIndices.ent]
  show toV v (UnitaryLift.mat (dMat t ht) p q) = _
  rw [mat_dMat, diagonal_apply, dEnt]
  rcases p with i | i <;> rcases q with j | j
  · have hi := WeightedShifting.NilpotentBlockIndices.val_blockIndex_inl i
    by_cases h : i = j
    · subst h; simp [hi]
    · have : ix4 (Sum.inl i : UnitaryLift.EvenUnitaryIndex Rank.r) ≠ ix4 (Sum.inl j) := fun e => h (by simpa using ix4.injective e)
      simp [h, this]
  · have : ix4 (Sum.inl i : UnitaryLift.EvenUnitaryIndex Rank.r) ≠ ix4 (Sum.inr j) := fun e => by simpa using ix4.injective e
    simp [this]
  · have : ix4 (Sum.inr i : UnitaryLift.EvenUnitaryIndex Rank.r) ≠ ix4 (Sum.inl j) := fun e => by simpa using ix4.injective e
    simp [this]
  · have hi := WeightedShifting.NilpotentBlockIndices.rank_le_val_blockIndex_inr i
    by_cases h : i = j
    · subst h; simp [not_lt.2 hi]
    · have : ix4 (Sum.inr i : UnitaryLift.EvenUnitaryIndex Rank.r) ≠ ix4 (Sum.inr j) := fun e => h (by simpa using ix4.injective e)
      simp [h, this]
theorem norm_dEnt_eq_one (v : Pl F) (t : F) (h1 : ‖toV v t‖ = 1) (h2 : ‖toV v (star t)‖ = 1) (i : Fin (2 * Rank.r)) :
    ‖dEnt v t i‖ = 1 := by
  rw [dEnt]; split_ifs
  · exact h1
  · rw [map_inv₀, norm_inv, h2, inv_one]
theorem norm_dEnt_sub_one_le (v : Pl F) (t : F) {ε : ℝ} (h2 : ‖toV v (star t)‖ = 1) (h3 : ‖toV v t - 1‖ ≤ ε)
    (h4 : ‖toV v (star t) - 1‖ ≤ ε) (i : Fin (2 * Rank.r)) : ‖dEnt v t i - 1‖ ≤ ε := by
  rw [dEnt]; split_ifs
  · exact h3
  · have hs : toV v (star t) ≠ 0 := by intro h; rw [h, norm_zero] at h2; exact zero_ne_one h2
    rw [map_inv₀, show (toV v (star t))⁻¹ - 1 = (1 - toV v (star t)) / toV v (star t) by field_simp, norm_div, h2,
      div_one, norm_sub_rev]
    exact h4
theorem mem_K (v : Pl F) (t : F) (ht : t ≠ 0) (hn : ∀ i, ‖dEnt v t i‖ = 1) :
    unitaryLocalComponent v (rationalToAdelicUnitary₂ F (dMat t ht)) ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin (2 * Rank.r)) := by
  refine SymplecticTransfer.mem_integralGL_iff_norm_det.2 ⟨fun a b => ?_, ?_⟩
  · rw [cmpUU_dMat_eq_diagonal, diagonal_apply]; split_ifs
    · exact (hn a).le
    · simp
  · rw [cmpUU_dMat_eq_diagonal, det_diagonal, norm_prod]
    exact Finset.prod_eq_one fun i _ => hn i
theorem cmpUU_dMat_mem_Km (v : Pl F) (t : F) (ht : t ≠ 0) (hn : ∀ i, ‖dEnt v t i‖ = 1) (m : ℕ)
    (hs : ∀ i, ‖dEnt v t i - 1‖ ≤ (SymplecticTransfer.qv v)⁻¹ ^ m) : unitaryLocalComponent v (rationalToAdelicUnitary₂ F (dMat t ht)) ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v (2 * Rank.r) m := by
  refine (WeightedShifting.SmallMatrixCongruence.mem_principalCongruence_iff_integral _ m _).2 ⟨mem_K v t ht hn, fun a b => ?_⟩
  rw [cmpUU_dMat_eq_diagonal, Matrix.sub_apply, diagonal_apply, Matrix.one_apply]
  split_ifs
  · exact hs a
  · rw [sub_zero, norm_zero]; exact WeightedShifting.SmallMatrixCongruence.qpos (2 * Rank.r) m
theorem cmpUU_dMat_mem_iwahori (v : Pl F) (t : F) (ht : t ≠ 0) (hn : ∀ i, ‖dEnt v t i‖ = 1) :
    unitaryLocalComponent v (rationalToAdelicUnitary₂ F (dMat t ht)) ∈ AutomorphicRepresentationsGL.Iw v (2 * Rank.r) := by
  refine Subgroup.subset_closure ⟨mem_K v t ht hn, fun a b hab => ?_⟩
  rw [cmpUU_dMat_eq_diagonal, diagonal_apply, if_neg (Ne.symm (ne_of_lt hab)), norm_zero]
  exact zero_lt_one
theorem mem_lev (iw : Prop) (v : Pl F) (t : F) (ht : t ≠ 0) (hn : ∀ i, ‖dEnt v t i‖ = 1) :
    unitaryLocalComponent v (rationalToAdelicUnitary₂ F (dMat t ht)) ∈ WeightedShifting.unitaryLocalLevel iw v := by
  unfold WeightedShifting.unitaryLocalLevel; split_ifs
  · exact cmpUU_dMat_mem_iwahori v t ht hn
  · exact mem_K v t ht hn
end partB
section partC
open NumberField
open AdelicSymplecticBasics (Pl Fv toV)
open IwahoriModel (Rank)
variable [Rank] {F : CharactersWithLocalConditions.Fld} [NumberField F] [IsCMField F]
theorem pnorm_le (v : Pl F) (p : ℕ) : ‖(p : Fv F v)‖ ≤ 1 := by
  have := SymplecticTransfer.norm_toCompletion_integer_le_one (v := v) (p : 𝓞 F)
  simpa using this
theorem pnorm_lt (v : Pl F) (p : ℕ) (h : v ∈ UnitaryTraceFormula.ovP F p) : ‖(p : Fv F v)‖ < 1 := by
  have := (SymplecticTransfer.norm_toCompletion_lt_one_iff₂ (v := v) (p : 𝓞 F)).2 h
  simpa using this
theorem pnorm_eq (v : Pl F) (p : ℕ) (h : v ∉ UnitaryTraceFormula.ovP F p) : ‖(p : Fv F v)‖ = 1 := by
  refine le_antisymm (pnorm_le v p) (not_lt.1 fun h' => h ?_)
  have : ‖toV v ((p : 𝓞 F) : F)‖ < 1 := by simpa using h'
  exact (SymplecticTransfer.norm_toCompletion_lt_one_iff₂ (v := v) (p : 𝓞 F)).1 this
theorem pnorm_pos (v : Pl F) (p : ℕ) [Fact p.Prime] : 0 < ‖(p : Fv F v)‖ :=
  norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
theorem norm_conjPlace_of_star_eq (u : Pl F) (x : F) (hx : star x = x) : ‖toV (UnitaryLift.cP u) x‖ = ‖toV u x‖ := by
  rw [← WeightedShifting.NilpotentEntryBound.norm_star, hx]
theorem norm_star_eq_norm_conjPlace (u : Pl F) (x : F) : ‖toV u (star x)‖ = ‖toV (UnitaryLift.cP u) x‖ := WeightedShifting.NilpotentEntryBound.norm_star u x
theorem norm_star_sub_one_eq_conjPlace (u : Pl F) (t : F) : ‖toV u (star t) - 1‖ = ‖toV (UnitaryLift.cP u) t - 1‖ := by
  rw [← map_one (toV u), ← map_sub, ← star_one, ← star_sub, WeightedShifting.NilpotentEntryBound.norm_star, map_sub, map_one]
theorem unit_of {v : Pl F} {y a : Fv F v} (ha : ‖a‖ = 1) (h : ‖y - a‖ < 1) : ‖y‖ = 1 := by
  have e : y = a + (y - a) := by abel
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [ha]; exact (ne_of_lt h).symm), ha]
  exact max_eq_left h.le
theorem exT (w : Pl F) (p : ℕ) (S : Finset (Pl F)) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : F, (w ∈ S → ‖toV w t - (1 + p)‖ ≤ ε) ∧ ∀ u ∈ S, u ≠ w → ‖toV u t - 1‖ ≤ ε := by
  classical
  let x : (v : Pl F) → Fv F v := fun v => toV v (if v = w then 1 + (p : F) else 1)
  obtain ⟨t, ht, -⟩ := SymplecticTransfer.IteratedFiniteDifferences.strong_approx x ((Set.finite_singleton w).eventually_cofinite_notMem.mono fun v hv => by
    have hv' : v ≠ w := by simpa using hv
    simp [x, hv']) S hε
  refine ⟨t, fun hw => ?_, fun u hu hne => ?_⟩
  · have := ht w hw
    simp only [x, ↓reduceIte, map_add, map_one, map_natCast] at this
    rwa [norm_sub_rev] at this
  · have := ht u hu
    simp only [x, if_neg hne, map_one] at this
    rwa [norm_sub_rev] at this
end partC
end ScalarUnitExistence
end IntegralDuality
end
end
section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality
namespace IntegralProductBound
section partD
open NumberField
open AdelicSymplecticBasics (Pl Fv toV)
open AutomorphyLiftingStatement hiding Pl
variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {p : ℕ} [Fact p.Prime]
theorem mem_Ol' {x : Ql p} : x ∈ Ol p ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, ← NNReal.coe_le_coe]; rfl
theorem int_map {w : Pl F} (hp : ‖(p : Fv F w)‖ < 1) (e : Fv F w →+* Ql p) (he : Continuous e) {u : Fv F w}
    (hu : ‖u‖ ≤ 1) : ‖e u‖ ≤ 1 := by
  by_contra hlt
  rw [not_le] at hlt
  have hc : ContinuousAt e 0 := he.continuousAt
  have hb : e ⁻¹' Metric.ball 0 1 ∈ nhds (0 : Fv F w) := by
    apply hc.preimage_mem_nhds; rw [map_zero]; exact Metric.ball_mem_nhds 0 one_pos
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hb
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ hp
  have hq : 0 < ‖(p : Ql p)‖ ^ N := pow_pos (norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)) N
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (‖(p : Ql p)‖ ^ N)⁻¹ hlt
  have hz : (p : Fv F w) ^ N * u ^ n ∈ Metric.ball (0 : Fv F w) δ := by
    rw [mem_ball_zero_iff, norm_mul, norm_pow, norm_pow]
    calc ‖(p : Fv F w)‖ ^ N * ‖u‖ ^ n ≤ ‖(p : Fv F w)‖ ^ N * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hu) (pow_nonneg (norm_nonneg _) _)
      _ < δ := by rw [mul_one]; exact hN
  have h1 := hball hz
  rw [Set.mem_preimage, mem_ball_zero_iff, map_mul, map_pow, map_pow, map_natCast, norm_mul, norm_pow, norm_pow] at h1
  have h2 : 1 < ‖(p : Ql p)‖ ^ N * ‖e u‖ ^ n := by
    have := mul_lt_mul_of_pos_left hn hq
    rwa [mul_inv_cancel₀ hq.ne'] at this
  exact absurd h1 (not_lt.2 h2.le)
theorem cong {w : Pl F} (hp : ‖(p : Fv F w)‖ < 1) (e : Fv F w →+* Ql p) (he : Continuous e) (k : ℕ) {y a : Fv F w}
    (h : ‖y - a‖ ≤ ‖(p : Fv F w)‖ ^ k) : ∃ o : Ol p, e y - e a = (p : Ql p) ^ k * o := by
  have hp0 : (p : Fv F w) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hpk : (p : Fv F w) ^ k ≠ 0 := pow_ne_zero k hp0
  have hu : ‖(y - a) / (p : Fv F w) ^ k‖ ≤ 1 := by
    rw [norm_div, norm_pow, div_le_one (pow_pos (norm_pos_iff.2 hp0) k)]; exact h
  refine ⟨⟨e ((y - a) / (p : Fv F w) ^ k), mem_Ol'.2 (int_map hp e he hu)⟩, ?_⟩
  show _ = (p : Ql p) ^ k * e ((y - a) / (p : Fv F w) ^ k)
  rw [← map_natCast e p, ← map_pow, ← map_mul, mul_div_cancel₀ _ hpk, map_sub]
end partD
section partE
open NumberField
open AdelicSymplecticBasics (Pl Fv toV)
variable {F : CharactersWithLocalConditions.Fld} [NumberField F]
theorem norm_le_one_of_valuation_le_one (v : Pl F) (x : F) (h : v.valuation F x ≤ 1) : ‖toV v x‖ ≤ 1 := by
  rw [Valued.toNormedField.norm_le_one_iff]
  show Valued.v ((x : v.adicCompletion F)) ≤ 1
  rw [IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
  exact h
variable {v : Pl F}
theorem inv_sub {y : Fv F v} (hy : ‖y‖ = 1) : ‖y⁻¹ - 1‖ = ‖y - 1‖ := by
  have h0 : y ≠ 0 := by intro h; rw [h, norm_zero] at hy; exact zero_ne_one hy
  rw [show y⁻¹ - 1 = (1 - y) / y by field_simp, norm_div, hy, div_one, norm_sub_rev]
theorem ultra {a b : Fv F v} {ε : ℝ} (ha : ‖a‖ ≤ ε) (hb : ‖b‖ ≤ ε) : ‖a + b‖ ≤ ε :=
  (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
theorem sub_mul_le {a x y : Fv F v} {ε : ℝ} (hx : ‖x‖ = 1) (h1 : ‖x - a‖ ≤ ε) (h2 : ‖y - 1‖ ≤ ε) :
    ‖a - x * y‖ ≤ ε := by
  rw [show a - x * y = -(x - a) + x * (1 - y) by ring]
  refine ultra (by rw [norm_neg]; exact h1) ?_
  rw [norm_mul, hx, one_mul, norm_sub_rev]; exact h2
theorem c_sub {a x : Fv F v} (hx : ‖x‖ = 1) : ‖a * x⁻¹ - 1‖ = ‖a - x‖ := by
  have h0 : x ≠ 0 := by intro h; rw [h, norm_zero] at hx; exact zero_ne_one hx
  rw [show a * x⁻¹ - 1 = (a - x) / x by field_simp, norm_div, hx, div_one]
theorem le_one_sub {a b : Fv F v} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a - b‖ ≤ 1 := by
  rw [sub_eq_add_neg]; exact ultra ha (by rw [norm_neg]; exact hb)
end partE
section partF
open NumberField
open AdelicSymplecticBasics (Pl Fv toV)
open IwahoriModel (Rank)
open ScalarUnitExistence IntegralProductBound
variable [Rank] {F : CharactersWithLocalConditions.Fld} [NumberField F] [IsCMField F]
theorem epsProd {ι : Type} [DecidableEq ι] (S : Finset ι) (f : ι → ℝ) (h0 : ∀ i, 0 < f i) (h1 : ∀ i, f i ≤ 1) :
    0 < ∏ i ∈ S, f i ∧ ∀ i ∈ S, ∏ j ∈ S, f j ≤ f i := by
  refine ⟨Finset.prod_pos fun i _ => h0 i, fun i hi => ?_⟩
  rw [← Finset.mul_prod_erase S f hi]
  exact mul_le_of_le_one_right (h0 i).le (Finset.prod_le_one₀ (fun _ _ => (h0 _).le) fun _ _ => h1 _)
theorem norm_toV_inv_prime_pow_mul_le_one (u : Pl F) (p k : ℕ) [Fact p.Prime] (A : F) (h : ‖toV u A‖ ≤ ‖(p : Fv F u)‖ ^ k) :
    ‖toV u (((p : F) ^ k)⁻¹ * A)‖ ≤ 1 := by
  rw [map_mul, map_inv₀, map_pow, map_natCast, norm_mul, norm_inv, norm_pow]
  exact (inv_mul_le_one₀ (pow_pos (pnorm_pos u p) k)).2 h
theorem star_inv_natCast_pow_mul (p k : ℕ) (A : F) (h : star A = A) : star (((p : F) ^ k)⁻¹ * A) = ((p : F) ^ k)⁻¹ * A := by
  rw [star_mul', star_inv₀, star_pow, star_natCast, h]
theorem mul_bd {u : Pl F} {a b : Fv F u} {α β : ℝ} (ha : ‖a‖ ≤ α) (hb : ‖b‖ ≤ β) (hα : 0 ≤ α) : ‖a * b‖ ≤ α * β := by
  rw [norm_mul]; exact mul_le_mul ha hb (norm_nonneg _) hα
theorem norm_toV_conjPlace_le_of_star_eq (u : Pl F) (p k : ℕ) (A : F) (hA : star A = A) (h : ‖toV u A‖ ≤ ‖(p : Fv F u)‖ ^ k) :
    ‖toV (UnitaryLift.cP u) A‖ ≤ ‖(p : Fv F (UnitaryLift.cP u))‖ ^ k := by
  rw [norm_conjPlace_of_star_eq u A hA]
  have := norm_conjPlace_of_star_eq u (p : F) (star_natCast p)
  rw [map_natCast, map_natCast] at this
  rw [this]; exact h
end partF
end IntegralProductBound
end IntegralDuality
end
end
section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality
namespace NormOneElementData
section partG
open NumberField
open AdelicSymplecticBasics (Pl Fv toV)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
open Matrix
open ScalarUnitExistence ScalarUnitExistence ScalarUnitExistence IntegralProductBound IntegralProductBound WeightedShifting.SiegelIwahoriStatements
theorem tData [Rank] {iw : Prop} {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {k : ℕ}
    {S : Finset (Pl F)} {w w₀ : Pl F} {m : Pl F → ℕ} {J : ∀ u : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F u))}
    {lam : J w₀ →* Multiplicative (ZMod (p ^ k))} {X : AddSubgroup (Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv F w₀))}
    {pr : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) →* GLa F Rank.r} {prq : siegel F →* GLq F Rank.r} (hy : SiegelIwahoriHypotheses iw F p k S w w₀ m J lam X pr prq) :
    ∃ (t : F) (ht : t ≠ 0), (∀ u ∈ S, unitaryLocalComponent u (rationalToAdelicUnitary₂ F (dMat t ht)) ∈ J u) ∧ (∀ u ∈ S, ‖toV u t‖ = 1) ∧
      (∀ u ∈ S, ‖toV u (star t)‖ = 1) ∧ ‖toV w t - (1 + p)‖ ≤ ‖(p : Fv F w)‖ ^ k ∧
      ‖toV w (star t) - 1‖ ≤ ‖(p : Fv F w)‖ ^ k ∧ ∀ u ∈ UnitaryTraceFormula.ovP F p, u ≠ w → u ≠ cP w →
        ‖toV u t - 1‖ ≤ ‖(p : Fv F u)‖ ^ k ∧ ‖toV u (star t) - 1‖ ≤ ‖(p : Fv F u)‖ ^ k := by
  obtain ⟨r₁, hd⟩ := hy.isCuspidalType₂.deep
  have hwS : w ∈ S := hy.ovp hy.wover
  have hcw := hy.spl w hwS
  let f : Pl F → ℝ := fun u => (SymplecticTransfer.qv u)⁻¹ ^ (m u + r₁ + 1) * ‖(p : Fv F u)‖ ^ k
  have hq0 : ∀ u : Pl F, ∀ n : ℕ, 0 < (SymplecticTransfer.qv u)⁻¹ ^ n := fun u n => pow_pos (inv_pos.2 (SymplecticTransfer.residueCard_pos₃ u)) n
  have hq1 : ∀ u : Pl F, ∀ n : ℕ, (SymplecticTransfer.qv u)⁻¹ ^ n ≤ 1 := fun u n =>
    pow_le_one₀ (inv_nonneg.2 (SymplecticTransfer.residueCard_pos₃ u).le) (inv_le_one_of_one_le₀ (SymplecticTransfer.one_lt_residueCard₇ u).le)
  have hp1 : ∀ u : Pl F, ‖(p : Fv F u)‖ ^ k ≤ 1 := fun u => pow_le_one₀ (norm_nonneg _) (pnorm_le u p)
  classical
  obtain ⟨hε0, hεf⟩ := IntegralProductBound.epsProd S f (fun u => mul_pos (hq0 u _) (pow_pos (pnorm_pos u p) k))
    (fun u => mul_le_one₀ (hq1 u _) (pow_nonneg (norm_nonneg _) _) (hp1 u))
  set ε := ∏ u ∈ S, f u with hεd
  have hεq : ∀ u ∈ S, ∀ n ≤ m u + r₁ + 1, ε ≤ (SymplecticTransfer.qv u)⁻¹ ^ n := fun u hu n hn =>
    ((hεf u hu).trans (mul_le_of_le_one_right (hq0 u _).le (hp1 u))).trans
      (pow_le_pow_of_le_one (inv_nonneg.2 (SymplecticTransfer.residueCard_pos₃ u).le) (inv_le_one_of_one_le₀ (SymplecticTransfer.one_lt_residueCard₇ u).le) hn)
  have hεp : ∀ u ∈ S, ε ≤ ‖(p : Fv F u)‖ ^ k := fun u hu =>
    (hεf u hu).trans (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (hq1 u _))
  have hε1 : ε < 1 := (hεq w hwS _ le_rfl).trans_lt (pow_lt_one₀ (inv_nonneg.2 (SymplecticTransfer.residueCard_pos₃ w).le)
    (inv_lt_one_of_one_lt₀ (SymplecticTransfer.one_lt_residueCard₇ w)) (by omega))
  obtain ⟨t, htw, hto⟩ := exT w p S hε0
  have htw := htw hwS
  have hpw : ‖(p : Fv F w)‖ < 1 := pnorm_lt w p hy.wover
  have hn1 : ∀ u ∈ S, ‖toV u t‖ = 1 := fun u hu => by
    by_cases h : u = w
    · rw [h]
      have h1p : ‖(1 + p : Fv F w)‖ = 1 := unit_of (a := 1) norm_one (by rw [add_sub_cancel_left]; exact hpw)
      exact unit_of h1p (htw.trans_lt hε1)
    · exact unit_of norm_one ((hto u hu h).trans_lt hε1)
  have hn2 : ∀ u ∈ S, ‖toV u (star t)‖ = 1 := fun u hu => by rw [norm_star_eq_norm_conjPlace]; exact hn1 _ (hy.spl u hu).2
  have ht0 : t ≠ 0 := fun h => by
    have := hn1 w hwS; rw [h, map_zero, norm_zero] at this; exact zero_ne_one this
  have hs1 : ∀ u ∈ S, cP u ≠ w → ‖toV u (star t) - 1‖ ≤ ε := fun u hu h => by
    rw [norm_star_sub_one_eq_conjPlace]; exact hto _ (hy.spl u hu).2 h
  refine ⟨t, ht0, fun u hu => ?_, hn1, hn2, htw.trans (hεp w hwS), (hs1 w hwS hcw.1).trans
    (hεp w hwS), fun u hu h1 h2 => ⟨(hto u (hy.ovp hu) h1).trans (hεp u (hy.ovp hu)), (hs1 u (hy.ovp hu)
      (fun e => h2 (by rw [← e, UnitaryLift.conjPlace_conjPlace₆]))).trans (hεp u (hy.ovp hu))⟩⟩
  have hn := norm_dEnt_eq_one u t (hn1 u hu) (hn2 u hu)
  by_cases h1 : u = w
  · rw [h1, hy.jw]; rw [h1] at hn; exact mem_lev iw w t ht0 hn
  by_cases h2 : u = cP w
  · rw [h2, hy.level_conjPlace_eq_integral]; rw [h2] at hn; exact mem_K _ t ht0 hn
  have hcu : cP u ≠ w := fun e => h2 (by rw [← e, UnitaryLift.conjPlace_conjPlace₆])
  by_cases h3 : u = w₀
  · have hs := norm_dEnt_sub_one_le u t (hn2 u hu) ((hto u hu h1).trans (hεq u hu r₁ (by omega)))
      ((hs1 u hu hcu).trans (hεq u hu r₁ (by omega)))
    rw [h3] at hn hs ⊢
    exact (hd _ (cmpUU_dMat_mem_Km w₀ t ht0 hn r₁ hs)).1
  by_cases h4 : u = cP w₀
  · rw [h4, hy.top]; rw [h4] at hn; exact mem_K _ t ht0 hn
  · rw [hy.level_eq_congruence u hu h3 h4 h1 h2]
    exact cmpUU_dMat_mem_Km u t ht0 hn (m u) (norm_dEnt_sub_one_le u t (hn2 u hu) ((hto u hu h1).trans (hεq u hu _ (by omega)))
      ((hs1 u hu hcu).trans (hεq u hu _ (by omega))))
end partG
section partH
open NumberField
open AdelicSymplecticBasics (Pl Fv toV)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
open Matrix
open ScalarUnitExistence ScalarUnitExistence ScalarUnitExistence IntegralProductBound IntegralProductBound WeightedShifting.SiegelIwahoriStatements
variable [Rank] {F : Fld} [NumberField F] [IsCMField F]
theorem c_star (t : F) : star (t * star t)⁻¹ = (t * star t)⁻¹ := by
  rw [star_inv₀, star_mul', star_star, mul_comm]
theorem norm_inv_mul_star_sub_one_le {p : ℕ} [Fact p.Prime] {k : ℕ} {S : Finset (Pl F)} {w : Pl F} (hspl : ∀ u ∈ S, cP u ≠ u ∧ cP u ∈ S)
    (hwp : w ∈ UnitaryTraceFormula.ovP F p) (hwS : w ∈ S) {e : F} (he : WeightedShifting.SiegelBlockStatements.IsChineseRemainderElement p k w e) {t : F} (hn1 : ∀ u ∈ S, ‖toV u t‖ = 1)
    (hn2 : ∀ u ∈ S, ‖toV u (star t)‖ = 1) (hw1 : ‖toV w t - (1 + p)‖ ≤ ‖(p : Fv F w)‖ ^ k)
    (hw2 : ‖toV w (star t) - 1‖ ≤ ‖(p : Fv F w)‖ ^ k) (ho : ∀ u ∈ UnitaryTraceFormula.ovP F p, u ≠ w → u ≠ cP w →
        ‖toV u t - 1‖ ≤ ‖(p : Fv F u)‖ ^ k ∧ ‖toV u (star t) - 1‖ ≤ ‖(p : Fv F u)‖ ^ k) (u : Pl F) (hu : u ∈ S) :
    ‖toV u (t * star t)⁻¹‖ = 1 ∧ ‖toV u ((1 - e) * ((t * star t)⁻¹ - 1))‖ ≤ ‖(p : Fv F u)‖ ^ k ∧
      ‖toV u (e * ((1 + p : F) * (t * star t)⁻¹ - 1))‖ ≤ ‖(p : Fv F u)‖ ^ k := by
  have hT : ∀ v ∈ S, ‖toV v t * toV v (star t)‖ = 1 := fun v hv => by rw [norm_mul, hn1 v hv, hn2 v hv, one_mul]
  have hc : ∀ v : Pl F, toV v (t * star t)⁻¹ = 1 * (toV v t * toV v (star t))⁻¹ := fun v => by
    rw [map_inv₀, map_mul, one_mul]
  have hcn : ∀ v ∈ S, ‖toV v (t * star t)⁻¹‖ = 1 := fun v hv => by rw [hc, one_mul, norm_inv, hT v hv, inv_one]
  have hE : ∀ v : Pl F, ‖toV v e‖ ≤ 1 := fun v => norm_le_one_of_valuation_le_one v e (he.1 v)
  have h1p : ∀ v : Pl F, ‖(1 + p : Fv F v)‖ ≤ 1 := fun v => ultra norm_one.le (pnorm_le v p)
  have hC1 : ∀ v ∈ S, ‖toV v (t * star t)⁻¹ - 1‖ ≤ 1 := fun v hv => le_one_sub (hcn v hv).le norm_one.le
  have hE1 : ∀ v : Pl F, ‖1 - toV v e‖ ≤ 1 := fun v => le_one_sub norm_one.le (hE v)
  have hC2 : ∀ v ∈ S, ‖(1 + p : Fv F v) * toV v (t * star t)⁻¹ - 1‖ ≤ 1 := fun v hv =>
    le_one_sub (by rw [norm_mul, hcn v hv, mul_one]; exact h1p v) norm_one.le
  have eA : ∀ v : Pl F, toV v ((1 - e) * ((t * star t)⁻¹ - 1)) = (1 - toV v e) * (toV v (t * star t)⁻¹ - 1) :=
    fun v => by rw [map_mul, map_sub, map_sub, map_one]
  have eB : ∀ v : Pl F, toV v (e * ((1 + p : F) * (t * star t)⁻¹ - 1)) =
      toV v e * ((1 + p : Fv F v) * toV v (t * star t)⁻¹ - 1) := fun v => by
    rw [map_mul, map_sub, map_mul, map_add, map_one, map_natCast]
  have sA : star ((1 - e) * ((t * star t)⁻¹ - 1)) = (1 - e) * ((t * star t)⁻¹ - 1) := by
    rw [star_mul', star_sub, star_sub, star_one, he.2.1, c_star]
  have sB : star (e * ((1 + p : F) * (t * star t)⁻¹ - 1)) = e * ((1 + p : F) * (t * star t)⁻¹ - 1) := by
    rw [star_mul', star_sub, star_mul', star_add, star_one, star_natCast, he.2.1, c_star]
  have hpk0 : ∀ v : Pl F, 0 ≤ ‖(p : Fv F v)‖ ^ k := fun v => pow_nonneg (norm_nonneg _) _
  have hA : ‖toV w ((1 - e) * ((t * star t)⁻¹ - 1))‖ ≤ ‖(p : Fv F w)‖ ^ k := by
    rw [eA]
    have := mul_bd (by rw [norm_sub_rev]; exact he.2.2.1) (hC1 w hwS) (hpk0 w)
    rwa [mul_one] at this
  have hB : ‖toV w (e * ((1 + p : F) * (t * star t)⁻¹ - 1))‖ ≤ ‖(p : Fv F w)‖ ^ k := by
    rw [eB]
    have h : ‖(1 + p : Fv F w) * toV w (t * star t)⁻¹ - 1‖ ≤ ‖(p : Fv F w)‖ ^ k := by
      rw [hc, one_mul, c_sub (hT w hwS)]
      exact sub_mul_le (hn1 w hwS) hw1 hw2
    have := mul_bd (hE w) h zero_le_one
    rwa [one_mul] at this
  refine ⟨hcn u hu, ?_, ?_⟩
  · by_cases hp : u ∈ UnitaryTraceFormula.ovP F p
    · by_cases h1 : u = w
      · rw [h1]; exact hA
      by_cases h2 : u = cP w
      · rw [h2]; exact norm_toV_conjPlace_le_of_star_eq w p k _ sA hA
      obtain ⟨o1, o2⟩ := ho u hp h1 h2
      rw [eA]
      have h : ‖toV u (t * star t)⁻¹ - 1‖ ≤ ‖(p : Fv F u)‖ ^ k := by
        rw [hc, c_sub (hT u hu)]; exact sub_mul_le (hn1 u hu) o1 o2
      have := mul_bd (hE1 u) h zero_le_one
      rwa [one_mul] at this
    · rw [pnorm_eq u p hp, one_pow, eA]
      have := mul_bd (hE1 u) (hC1 u hu) zero_le_one
      rwa [one_mul] at this
  · by_cases hp : u ∈ UnitaryTraceFormula.ovP F p
    · by_cases h1 : u = w
      · rw [h1]; exact hB
      by_cases h2 : u = cP w
      · rw [h2]; exact norm_toV_conjPlace_le_of_star_eq w p k _ sB hB
      rw [eB]
      have := mul_bd (he.2.2.2 u hp h1 h2) (hC2 u hu) (hpk0 u)
      rwa [mul_one] at this
    · rw [pnorm_eq u p hp, one_pow, eB]
      have := mul_bd (hE u) (hC2 u hu) zero_le_one
      rwa [one_mul] at this
end partH
section partI
open NumberField
open AdelicSymplecticBasics (Pl Fv toV)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
open Matrix
open ScalarUnitExistence ScalarUnitExistence ScalarUnitExistence IntegralProductBound IntegralProductBound IntegralProductBound NormOneElementData NormOneElementData WeightedShifting.SiegelIwahoriStatements
theorem smul_condition_of_coprime_nsmul_mem {F : Fld} [NumberField F] {Mx : Type} [AddCommGroup Mx] [Module F Mx] {M : AddSubgroup Mx} {p k : ℕ}
    [Fact p.Prime] (A : F) (Y : Mx) (n : ℕ) (hn : n.Coprime p)
    (h : n • ((((p : F) ^ k)⁻¹ * A) • Y) ∈ M) : WeightedShifting.SiegelBlockStatements.CoprimeMultipleMemPrimePowLattice M p k (A • Y) := by
  refine ⟨n, hn, _, h, ?_⟩
  have hp : ((p : F) ^ k) ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  rw [← Nat.cast_smul_eq_nsmul F n, ← Nat.cast_smul_eq_nsmul F (p ^ k), ← Nat.cast_smul_eq_nsmul F n, smul_smul,
    smul_smul, smul_smul, Nat.cast_pow]
  congr 1
  field_simp
theorem smulSub1 {F : Fld} [NumberField F] {Mx : Type} [AddCommGroup Mx] [Module F Mx] (a c : F) (Y : Mx) :
    a • (c • Y - Y) = (a * (c - 1)) • Y := by
  rw [← smul_smul, sub_smul, one_smul]
open ScalarUnitExistence ScalarUnitExistence ScalarUnitExistence IntegralProductBound IntegralProductBound IntegralProductBound NormOneElementData NormOneElementData NormOneElementData WeightedShifting.SiegelIwahoriStatements in
theorem tW_main : WeightedShifting.SiegelBlockStatements.CentralElementScaling := by
  intro _ iw F _ _ p _ k S w w₀ m J lam X pr prq hy hm e he
  obtain ⟨t, ht0, hmem, hn1, hn2, hw1, hw2, ho⟩ := tData hy
  have hwS : w ∈ S := hy.ovp hy.wover
  have hcong : dMat t ht0 ∈ WeightedShifting.unitaryCongruenceSubgroup S J := Subgroup.mem_iInf.2 fun u => Subgroup.mem_iInf.2 fun hu => hmem u hu
  let d : ↥(WeightedShifting.unitaryCongruenceSubgroup S J ⊓ siegel F) := ⟨dMat t ht0, hcong, dMat_mem_siegel t ht0⟩
  have hb := norm_inv_mul_star_sub_one_le hy.spl hy.wover hwS he hn1 hn2 hw1 hw2 ho
  have sA : star ((1 - e) * ((t * star t)⁻¹ - 1)) = (1 - e) * ((t * star t)⁻¹ - 1) := by
    rw [star_mul', star_sub, star_sub, star_one, he.2.1, c_star]
  have sB : star (e * ((1 + p : F) * (t * star t)⁻¹ - 1)) = e * ((1 + p : F) * (t * star t)⁻¹ - 1) := by
    rw [star_mul', star_sub, star_mul', star_add, star_one, star_natCast, he.2.1, c_star]
  refine ⟨d, (t * star t)⁻¹, fun γ => ?_, fun γ => ?_, fun Y hY => ?_, fun Y hY => ?_, fun Y hY => ?_, ?_⟩
  · show (UnitaryLift.mat ((dMat t ht0)⁻¹ * γ.1 * dMat t ht0)).toBlocks₁₁ = (UnitaryLift.mat γ.1).toBlocks₁₁
    rw [conj_mat, toBlocks_fromBlocks₁₁]
  · show (UnitaryLift.mat ((dMat t ht0)⁻¹ * γ.1 * dMat t ht0)).toBlocks₁₂ * ((UnitaryLift.mat ((dMat t ht0)⁻¹ * γ.1 * dMat t ht0)).toBlocks₁₁)ᴴ =
      (t * star t)⁻¹ • ((UnitaryLift.mat γ.1).toBlocks₁₂ * ((UnitaryLift.mat γ.1).toBlocks₁₁)ᴴ)
    rw [conj_mat, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₁₁, Matrix.smul_mul]
  · exact NormFunctor.SkewLatticeScalarStability.gSm hy _ (c_star t) (fun u hu => (hb u hu).1.le) Y hY
  · obtain ⟨n, hn, h⟩ := NormFunctor.SkewLatticeScalarStability.gSm hy _ (star_inv_natCast_pow_mul p k _ sA) (fun u hu => norm_toV_inv_prime_pow_mul_le_one u p k _ (hb u hu).2.1) Y hY
    rw [smulSub1]; exact smul_condition_of_coprime_nsmul_mem _ Y n hn h
  · obtain ⟨n, hn, h⟩ := NormFunctor.SkewLatticeScalarStability.gSm hy _ (star_inv_natCast_pow_mul p k _ sB) (fun u hu => norm_toV_inv_prime_pow_mul_le_one u p k _ (hb u hu).2.2) Y hY
    rw [show ((1 + p : F) * (t * star t)⁻¹) • Y - Y = ((1 + p : F) * (t * star t)⁻¹ - 1) • Y by
      rw [sub_smul, one_smul], smul_smul]
    exact smul_condition_of_coprime_nsmul_mem _ Y n hn h
  · refine ⟨toV w t, toV w (star t)⁻¹, fun i j => ?_, fun e' he' => ⟨?_, ?_⟩⟩
    · show (unitaryLocalComponent w (rationalToAdelicUnitary₂ F (dMat t ht0))).val i j = _
      rw [cmpUU_dMat_eq_diagonal, diagonal_apply]; rfl
    · obtain ⟨o, ho'⟩ := cong (pnorm_lt w p hy.wover) e' he' k hw1
      exact ⟨o, by rw [← ho', map_add, map_one, map_natCast]⟩
    · have hz : ‖toV w (star t)⁻¹ - 1‖ ≤ ‖(p : Fv F w)‖ ^ k := by
        rw [map_inv₀, inv_sub (hn2 w hwS)]; exact hw2
      obtain ⟨o, ho'⟩ := cong (pnorm_lt w p hy.wover) e' he' k hz
      exact ⟨o, by rw [← ho', map_one]⟩
end partI
end NormOneElementData
end IntegralDuality
end
end
section
namespace IntegralDuality
theorem tW_of : WeightedShifting.SiegelBlockStatements.CentralElementScaling := NormOneElementData.tW_main
end IntegralDuality
end
section
set_option linter.unusedVariables false
open scoped Classical
open Matrix
noncomputable section
namespace IntegralDuality
namespace ProjectionMatrixOfIdempotent
open WeightedShifting WeightedShifting.SiegelBlockStatements WeightedShifting.CoordinateBasisCancellation WeightedShifting.IntegralCoordinates
variable {Mx : Type} [AddCommGroup Mx] {N : ℕ} (L : AddSubgroup Mx) (b : Module.Basis (Fin N) ℤ L)
theorem proj_of (p k : ℕ) [hp : Fact p.Prime] (hk : 0 < k) (f : Mx →+ Mx) (hS : ∀ Y ∈ L, f Y ∈ L)
    (hI : ∀ Y ∈ L, CoprimeMultipleMemPrimePowLattice L p k (f (f Y) - f Y)) (t : ℕ)
    (hC : Nat.card (Set.range fun Y : L => LatticeCoordinates.integralCoordinatesModPow L b p k (f (Y : Mx))) = (p ^ k) ^ t) :
    ∃ P P' : Matrix (Fin N) (Fin N) (ZMod (p ^ k)), P * P' = 1 ∧ P' * P = 1 ∧
      ∀ Y ∈ L, P *ᵥ LatticeCoordinates.integralCoordinatesModPow L b p k (f Y) =
        fun i => if N - t ≤ i.val then (P *ᵥ LatticeCoordinates.integralCoordinatesModPow L b p k Y) i else 0 := by
  have hf : ∀ Y ∈ L, PI L p (f Y) := fun Y hY => pi_mem (hS Y hY)
  set E := mat b k f with hEdef
  have hl : ∀ Y ∈ L, LatticeCoordinates.integralCoordinatesModPow L b p k (f Y) = E *ᵥ LatticeCoordinates.integralCoordinatesModPow L b p k Y := fun Y hY => crd_map_eq_mat_mulVec b k f hf hY
  have hE : E * E = E := by
    apply Matrix.toLin'.injective
    refine LinearMap.ext fun u => ?_
    obtain ⟨Y, hY, rfl⟩ := crd_surjective (L := L) b k u
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, ← hl Y hY, ← hl _ (hS Y hY)]
    have h0 := crd_eq_zero_of_Pk b k (pi_sub (hf _ (hS Y hY)) (hf Y hY)) (hI Y hY)
    rw [latticeCoord_sub b k (hf _ (hS Y hY)) (hf Y hY)] at h0
    exact sub_eq_zero.mp h0
  have hR : Nat.card (LinearMap.range (Matrix.toLin' E)) = (p ^ k) ^ t := by
    rw [← hC]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
    constructor
    · rintro ⟨u, rfl⟩
      obtain ⟨Y, hY, rfl⟩ := crd_surjective (L := L) b k u
      exact ⟨⟨Y, hY⟩, by rw [Matrix.toLin'_apply, ← hl Y hY]⟩
    · rintro ⟨Y, rfl⟩
      exact ⟨LatticeCoordinates.integralCoordinatesModPow L b p k Y, by rw [Matrix.toLin'_apply, ← hl Y Y.2]⟩
  obtain ⟨P, P', h1, h2, h3⟩ := LocalZModIdempotent.idem_proj p k hk E hE hR
  refine ⟨P, P', h1, h2, fun Y hY => ?_⟩
  rw [hl Y hY, h3]
theorem proj_mat (p k : ℕ) [hp : Fact p.Prime] (hk : 0 < k) (f : Mx →+ Mx) (hS : ∀ Y ∈ L, f Y ∈ L)
    (hI : ∀ Y ∈ L, CoprimeMultipleMemPrimePowLattice L p k (f (f Y) - f Y)) (t : ℕ)
    (hR : Nat.card (LinearMap.range (Matrix.toLin' (mat (p := p) b k f))) = (p ^ k) ^ t) :
    ∃ P P' : Matrix (Fin N) (Fin N) (ZMod (p ^ k)), P * P' = 1 ∧ P' * P = 1 ∧
      ∀ Y ∈ L, P *ᵥ LatticeCoordinates.integralCoordinatesModPow L b p k (f Y) =
        fun i => if N - t ≤ i.val then (P *ᵥ LatticeCoordinates.integralCoordinatesModPow L b p k Y) i else 0 := by
  have hf : ∀ Y ∈ L, PI L p (f Y) := fun Y hY => pi_mem (hS Y hY)
  set E := mat b k f with hEdef
  have hl : ∀ Y ∈ L, LatticeCoordinates.integralCoordinatesModPow L b p k (f Y) = E *ᵥ LatticeCoordinates.integralCoordinatesModPow L b p k Y := fun Y hY => crd_map_eq_mat_mulVec b k f hf hY
  have hE : E * E = E := by
    apply Matrix.toLin'.injective
    refine LinearMap.ext fun u => ?_
    obtain ⟨Y, hY, rfl⟩ := crd_surjective (L := L) b k u
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, ← hl Y hY, ← hl _ (hS Y hY)]
    have h0 := crd_eq_zero_of_Pk b k (pi_sub (hf _ (hS Y hY)) (hf Y hY)) (hI Y hY)
    rw [latticeCoord_sub b k (hf _ (hS Y hY)) (hf Y hY)] at h0
    exact sub_eq_zero.mp h0
  obtain ⟨P, P', h1, h2, h3⟩ := LocalZModIdempotent.idem_proj p k hk E hE hR
  refine ⟨P, P', h1, h2, fun Y hY => ?_⟩
  rw [hl Y hY, h3]
end ProjectionMatrixOfIdempotent
end IntegralDuality
end
end
section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped NumberField Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv toV)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql)
open WeightedShifting (OvA)
noncomputable section
namespace IntegralDuality
namespace LocalTraceCongruence
open WeightedShifting.EmbeddingIdealAboveP WeightedShifting.OtherPlaceAboveP
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime]
theorem val_le1 (v : Pl F) (x : F) (h : ‖toV v x‖ ≤ 1) : v.valuation F x ≤ 1 := by
  have h1 := (SymplecticTransfer.mem_int_iff (toV v x)).2 h
  rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers] at h1
  have e : Valued.v (toV v x) = v.valuation F x := IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v x
  rw [e] at h1; exact h1
theorem loc_of (v : Pl F) (y : F) (h : v.valuation F y ≤ 1) :
    ∃ a s : 𝓞 F, s ∉ v.asIdeal ∧ y = (a : F) / (s : F) := by
  have hx : y ∈ (v.valuation F).valuationSubring := h
  rw [← IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring] at hx
  obtain ⟨a, s, hs, rfl⟩ := hx
  exact ⟨a, s, hs, by simp [div_eq_mul_inv]⟩
theorem emb_le1 (ι : Ql p ≃+* ℂ) (τ : F →+* ℂ) (v : Pl F) (hov : OvA ι τ v) (y : F) (h : ‖toV v y‖ ≤ 1) :
    ‖ι.symm (τ y)‖ ≤ 1 := by
  obtain ⟨a, s, hs, rfl⟩ := loc_of v y (val_le1 v y h)
  rw [map_div₀, map_div₀, norm_div]
  have h1 := norm_emb_le ι τ a
  have h2 : 1 ≤ ‖ι.symm (τ (s : F))‖ := not_lt.1 fun hlt => hs ((hov s).2 hlt)
  exact div_le_one_of_le₀ (h1.trans h2) (norm_nonneg _)
theorem norm_embedding_le_prime_pow (ι : Ql p ≃+* ℂ) (τ : F →+* ℂ) (v : Pl F) (hov : OvA ι τ v) (K : ℕ) (x : F)
    (h : ‖toV v x‖ ≤ ‖(p : Fv F v)‖ ^ K) : ‖ι.symm (τ x)‖ ≤ ‖(p : Ql p)‖ ^ K := by
  have hp0 : (p : F) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hpv : 0 < ‖(p : Fv F v)‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have hy : ‖toV v (((p : F) ^ K)⁻¹ * x)‖ ≤ 1 := by
    rw [map_mul, map_inv₀, map_pow, map_natCast, norm_mul, norm_inv, norm_pow]
    exact (inv_mul_le_one₀ (pow_pos hpv K)).2 h
  have hy2 := emb_le1 ι τ v hov _ hy
  have hx : x = (p : F) ^ K * (((p : F) ^ K)⁻¹ * x) := by field_simp
  rw [hx, map_mul, map_mul, map_pow, map_pow, map_natCast, map_natCast, norm_mul, norm_pow]
  exact mul_le_of_le_one_right (by positivity) hy2
theorem norm_conjPlace_eq_of_star_fixed (u : Pl F) (x : F) (hx : star x = x) : ‖toV (cP u) x‖ = ‖toV u x‖ := by
  rw [← UnitaryLift.norm_cL (rfl : cP u = cP u) (toV u x), UnitaryLift.completionConj_embedding, hx]
theorem tr_cong (ι : Ql p ≃+* ℂ) (K : ℕ) (w : Pl F) (hcw : cP w ≠ w) (e : F) (he : WeightedShifting.SiegelBlockStatements.IsChineseRemainderElement p K w e) (m : ℤ)
    (hm : (m : ℚ) = Algebra.trace ℚ F e) :
    ((p : ℤ) ^ K) ∣ m - 2 * ((Finset.univ.filter fun τ : F →+* ℂ => OvA ι τ w).card : ℤ) := by
  set c := (Finset.univ.filter fun τ : F →+* ℂ => OvA ι τ w).card
  have h1 : (m : ℂ) = ∑ τ : F →+* ℂ, τ e := by
    have := trace_eq_sum_embeddings (K := ℚ) (L := F) (E := ℂ) (x := e)
    rw [← hm] at this
    rw [show (m : ℂ) = algebraMap ℚ ℂ (m : ℚ) by simp, this]
    exact (Fintype.sum_equiv (RingHom.equivRatAlgHom F ℂ) _ _ (fun τ => rfl)).symm
  have h2 : (m : Ql p) = ∑ τ : F →+* ℂ, ι.symm (τ e) := by
    rw [← map_sum, ← h1, map_intCast]
  let ind : (F →+* ℂ) → Ql p := fun τ => if OvA ι τ w ∨ OvA ι τ (cP w) then 1 else 0
  have h3 : ∑ τ, ind τ = ((2 * c : ℕ) : Ql p) := by
    simp only [ind]
    rw [Finset.sum_boole]
    congr 1
    rw [Finset.filter_or, Finset.card_union_of_disjoint, card_c, two_mul]
    exact Finset.disjoint_filter.2 fun τ _ h h' => hcw (place_under_embedding_unique h' h)
  have hs : ∀ τ : F →+* ℂ, ι.symm (τ e) - 1 = ι.symm (τ (e - 1)) := fun τ => by
    rw [map_sub, map_sub, map_one, map_one]
  have h4 : ∀ τ, ‖ι.symm (τ e) - ind τ‖ ≤ ‖(p : Ql p)‖ ^ K := by
    intro τ
    by_cases hw : OvA ι τ w
    · simp only [ind, if_pos (Or.inl hw)]
      rw [hs]
      apply norm_embedding_le_prime_pow ι τ w hw K
      rw [map_sub, map_one]; exact he.2.2.1
    · by_cases hc : OvA ι τ (cP w)
      · simp only [ind, if_pos (Or.inr hc)]
        rw [hs]
        apply norm_embedding_le_prime_pow ι τ (cP w) hc K
        have s1 : ‖toV (cP w) (e - 1)‖ = ‖toV w (e - 1)‖ := norm_conjPlace_eq_of_star_fixed w _ (by rw [star_sub, star_one, he.2.1])
        have s2 : ‖(p : Fv F (cP w))‖ = ‖(p : Fv F w)‖ := by
          have := norm_conjPlace_eq_of_star_fixed w (p : F) (star_natCast p)
          rwa [map_natCast, map_natCast] at this
        rw [s1, s2, map_sub, map_one]; exact he.2.2.1
      · simp only [ind, if_neg (not_or.2 ⟨hw, hc⟩), sub_zero]
        have hv := embedding_over_placeUnderEmbedding ι τ
        apply norm_embedding_le_prime_pow ι τ _ hv K
        refine he.2.2.2 _ (placeUnderEmbedding_mem_placesOver ι τ) ?_ ?_
        · intro h; exact hw (h ▸ hv)
        · intro h; exact hc (h ▸ hv)
  have h5 : ((m - 2 * c : ℤ) : Ql p) = ∑ τ, (ι.symm (τ e) - ind τ) := by
    rw [Finset.sum_sub_distrib, ← h2, h3]; push_cast; ring
  have h6 : ‖((m - 2 * c : ℤ) : Ql p)‖ ≤ ‖(p : Ql p)‖ ^ K := by
    rw [h5]; exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun τ _ => h4 τ
  have hp : ‖(p : Ql p)‖ = (p : ℝ)⁻¹ := by
    rw [← PadicAlgCl.valuation_coe, PadicAlgCl.valuation_p]; simp
  have hz : ‖((m - 2 * c : ℤ) : Ql p)‖ = ‖((m - 2 * c : ℤ) : ℚ_[p])‖ := by
    rw [← PadicAlgCl.norm_extends]; congr 1
  rw [hz, hp] at h6
  exact (Padic.norm_int_le_pow_iff_dvd _ K).1 (by rw [zpow_neg, zpow_natCast, ← inv_pow]; exact h6)
end LocalTraceCongruence
end IntegralDuality
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv toV)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace IntegralDuality
namespace SkewHermitianLocalSpan
open Matrix
section lc
variable [Rank] {F : Fld} [NumberField F] [IsCMField F] {S : Finset (Pl F)}
  {J : ∀ w : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F w))} {prq : siegel F →* GLq F Rank.r}
  {iw : Prop} {p k : ℕ} [Fact p.Prime] {w w₀ : Pl F} {m : Pl F → ℕ} {lam : J w₀ →* Multiplicative (ZMod (p ^ k))}
  {X : AddSubgroup (Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv F w₀))} {pr : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) →* GLa F Rank.r}
theorem smul_mem_skewLattice_of_integral (hy : WeightedShifting.SiegelIwahoriStatements.SiegelIwahoriHypotheses iw F p k S w w₀ m J lam X pr prq) (f : F) (hf : star f = f)
    (hint : ∀ v : Pl F, v.valuation F f ≤ 1) (Y : Matrix (Fin Rank.r) (Fin Rank.r) F)
    (hY : Y ∈ WeightedShifting.SkewLatticeStatements.Lc (S := S) (J := J) hy.isSiegelProjection_rational) : f • Y ∈ WeightedShifting.SkewLatticeStatements.Lc (S := S) (J := J) hy.isSiegelProjection_rational := by
  refine NormFunctor.SkewLatticeScalarStability.smul_mem_lattice_of_integral hy f hf (fun u hu => (WeightedShifting.SkewBlockLattice.norm_iff u f).2 (hint u)) Y hY (fun v hv i j => ?_)
  obtain ⟨a, ha, rfl, hi⟩ := hY
  rw [Matrix.smul_apply, smul_eq_mul, map_mul]
  exact mul_le_one' (hint v) (hi v hv i j)
end lc
section arith
variable [Rank] {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime]
theorem norm_p_one (v : Pl F) (hv : v ∉ UnitaryTraceFormula.ovP F p) : ‖(p : Fv F v)‖ = 1 := by
  have h1 := SymplecticTransfer.norm_toCompletion_integer_le_one (v := v) ((p : ℕ) : 𝓞 F)
  have h2 : ¬ ‖toV v (((p : ℕ) : 𝓞 F) : F)‖ < 1 := fun h => hv ((SymplecticTransfer.norm_toCompletion_lt_one_iff₂ (v := v) _).1 h)
  have e : toV v (((p : ℕ) : 𝓞 F) : F) = (p : Fv F v) := by simp
  rw [e] at h1 h2
  exact le_antisymm h1 (not_lt.1 h2)
theorem int_div (x : F) (hx : ∀ v : Pl F, v.valuation F x ≤ 1) (hx' : star x = x) (K : ℕ) (w : Pl F)
    (hw : ‖toV w x‖ ≤ ‖(p : Fv F w)‖ ^ K)
    (ho : ∀ v ∈ UnitaryTraceFormula.ovP F p, v ≠ w → v ≠ cP w → ‖toV v x‖ ≤ ‖(p : Fv F v)‖ ^ K) (v : Pl F) :
    v.valuation F (((p : F) ^ K)⁻¹ * x) ≤ 1 := by
  apply LocalTraceCongruence.val_le1
  have hpv : 0 < ‖(p : Fv F v)‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  rw [map_mul, map_inv₀, map_pow, map_natCast, norm_mul, norm_inv, norm_pow]
  refine (inv_mul_le_one₀ (pow_pos hpv K)).2 ?_
  by_cases hv : v ∈ UnitaryTraceFormula.ovP F p
  · by_cases h1 : v = w
    · subst h1; exact hw
    by_cases h2 : v = cP w
    · subst h2
      have s2 : ‖(p : Fv F (cP w))‖ = ‖(p : Fv F w)‖ := by
        have := LocalTraceCongruence.norm_conjPlace_eq_of_star_fixed w (p : F) (star_natCast p)
        rwa [map_natCast, map_natCast] at this
      rw [LocalTraceCongruence.norm_conjPlace_eq_of_star_fixed w x hx', s2]; exact hw
    exact ho v hv h1 h2
  · rw [norm_p_one v hv, one_pow]
    exact (WeightedShifting.SkewBlockLattice.norm_iff v x).2 (hx v)
theorem norm_sub_le_max_completion {u : Pl F} (a b : Fv F u) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (by rw [norm_neg])
theorem val_sub_le (v : Pl F) {x y : F} (hx : v.valuation F x ≤ 1) (hy : v.valuation F y ≤ 1) :
    v.valuation F (x - y) ≤ 1 :=
  ((v.valuation F).map_sub x y).trans (max_le hx hy)
theorem nrm_sub1 (v : Pl F) {x : F} (hx : v.valuation F x ≤ 1) : ‖toV v x - 1‖ ≤ 1 := by
  have := (WeightedShifting.SkewBlockLattice.norm_iff v (x - 1)).2 (val_sub_le v hx (by simp))
  rwa [map_sub, map_one] at this
theorem idem_int {K : ℕ} {w : Pl F} {e : F} (he : WeightedShifting.SiegelBlockStatements.IsChineseRemainderElement p K w e) (v : Pl F) :
    v.valuation F (((p : F) ^ K)⁻¹ * (e * e - e)) ≤ 1 := by
  have hn : ∀ u : Pl F, ‖toV u e‖ ≤ 1 := fun u => (WeightedShifting.SkewBlockLattice.norm_iff u e).2 (he.1 u)
  have hpos : ∀ u : Pl F, 0 ≤ ‖(p : Fv F u)‖ ^ K := fun u => by positivity
  refine int_div _ (fun u => ?_) ?_ K w ?_ ?_ v
  · exact val_sub_le u (by rw [map_mul]; exact mul_le_one' (he.1 u) (he.1 u)) (he.1 u)
  · rw [star_sub, star_mul', he.2.1]
  · rw [show e * e - e = e * (e - 1) by ring, map_mul, norm_mul, map_sub, map_one]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hn w)).trans he.2.2.1
  · intro u hu h1 h2
    rw [show e * e - e = e * (e - 1) by ring, map_mul, norm_mul, map_sub, map_one]
    exact (mul_le_of_le_one_right (norm_nonneg _) (nrm_sub1 u (he.1 u))).trans (he.2.2.2 u hu h1 h2)
theorem diff_int {k K : ℕ} (hkK : k ≤ K) {w : Pl F} {e e' : F} (he : WeightedShifting.SiegelBlockStatements.IsChineseRemainderElement p k w e)
    (he' : WeightedShifting.SiegelBlockStatements.IsChineseRemainderElement p K w e') (v : Pl F) : v.valuation F (((p : F) ^ k)⁻¹ * (e' - e)) ≤ 1 := by
  have hle : ∀ u : Pl F, ‖(p : Fv F u)‖ ^ K ≤ ‖(p : Fv F u)‖ ^ k := fun u =>
    pow_le_pow_of_le_one (norm_nonneg _) (by simpa using SymplecticTransfer.norm_toCompletion_integer_le_one (v := u) ((p : ℕ) : 𝓞 F)) hkK
  refine int_div _ (fun u => val_sub_le u (he'.1 u) (he.1 u)) ?_ k w ?_ ?_ v
  · rw [star_sub, he.2.1, he'.2.1]
  · rw [show toV w (e' - e) = (toV w e' - 1) - (toV w e - 1) by rw [map_sub]; ring]
    exact (norm_sub_le_max_completion _ _).trans (max_le (he'.2.2.1.trans (hle w)) he.2.2.1)
  · intro u hu h1 h2
    rw [map_sub]
    exact (norm_sub_le_max_completion _ _).trans (max_le ((he'.2.2.2 u hu h1 h2).trans (hle u)) (he.2.2.2 u hu h1 h2))
theorem ex_delta : ∃ δ : F, star δ = -δ ∧ δ ≠ 0 := by
  by_contra h
  push Not at h
  apply IsCMField.complexConj_ne_one (K := F)
  ext x
  have h1 := h (x - star x) (by rw [star_sub, star_star]; ring)
  have h2 : star x = IsCMField.complexConj F x := rfl
  rw [AlgEquiv.one_apply, ← h2]
  exact congrArg _ (sub_eq_zero.1 h1).symm
theorem tr_int (e : F) (he : ∀ v : Pl F, v.valuation F e ≤ 1) : ∃ m : ℤ, (m : ℚ) = Algebra.trace ℚ F e := by
  obtain ⟨a, ha⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 F) F e he
  have hi : IsIntegral ℤ (Algebra.trace ℚ F e) := by
    rw [← ha]; exact Algebra.isIntegral_trace (RingOfIntegers.isIntegral_coe a)
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi
  exact ⟨m, by simpa using hm⟩
end arith
section lc2
variable [Rank] {F : Fld} [NumberField F] [IsCMField F] {S : Finset (Pl F)}
  {J : ∀ w : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F w))} {prq : siegel F →* GLq F Rank.r}
  {iw : Prop} {p k : ℕ} [Fact p.Prime] {w w₀ : Pl F} {m : Pl F → ℕ} {lam : J w₀ →* Multiplicative (ZMod (p ^ k))}
  {X : AddSubgroup (Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv F w₀))} {pr : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) →* GLa F Rank.r}
theorem projection_idem (hy : WeightedShifting.SiegelIwahoriStatements.SiegelIwahoriHypotheses iw F p k S w w₀ m J lam X pr prq) {K : ℕ} {w' : Pl F} {e : F}
    (he : WeightedShifting.SiegelBlockStatements.IsChineseRemainderElement p K w' e) (Y : Matrix (Fin Rank.r) (Fin Rank.r) F)
    (hY : Y ∈ WeightedShifting.SkewLatticeStatements.Lc (S := S) (J := J) hy.isSiegelProjection_rational) :
    WeightedShifting.SiegelBlockStatements.CoprimeMultipleMemPrimePowLattice (WeightedShifting.SkewLatticeStatements.Lc (S := S) (J := J) hy.isSiegelProjection_rational) p K (e • e • Y - e • Y) := by
  have hp0 : (p : F) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hg : star (((p : F) ^ K)⁻¹ * (e * e - e)) = ((p : F) ^ K)⁻¹ * (e * e - e) := by
    rw [star_mul', star_inv₀, star_pow, star_natCast, star_sub, star_mul', he.2.1]
  refine ⟨1, Nat.coprime_one_left p, _, smul_mem_skewLattice_of_integral hy _ hg (SkewHermitianLocalSpan.idem_int he) Y hY, ?_⟩
  rw [one_smul, ← Nat.cast_smul_eq_nsmul F, smul_smul, smul_smul, ← sub_smul, Nat.cast_pow]
  congr 1
  field_simp
theorem projection_diff (hy : WeightedShifting.SiegelIwahoriStatements.SiegelIwahoriHypotheses iw F p k S w w₀ m J lam X pr prq) {k' K : ℕ} (hkK : k' ≤ K) {w' : Pl F} {e e' : F}
    (he : WeightedShifting.SiegelBlockStatements.IsChineseRemainderElement p k' w' e) (he' : WeightedShifting.SiegelBlockStatements.IsChineseRemainderElement p K w' e') (Y : Matrix (Fin Rank.r) (Fin Rank.r) F)
    (hY : Y ∈ WeightedShifting.SkewLatticeStatements.Lc (S := S) (J := J) hy.isSiegelProjection_rational) :
    WeightedShifting.SiegelBlockStatements.CoprimeMultipleMemPrimePowLattice (WeightedShifting.SkewLatticeStatements.Lc (S := S) (J := J) hy.isSiegelProjection_rational) p k' (e' • Y - e • Y) := by
  have hp0 : (p : F) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hg : star (((p : F) ^ k')⁻¹ * (e' - e)) = ((p : F) ^ k')⁻¹ * (e' - e) := by
    rw [star_mul', star_inv₀, star_pow, star_natCast, star_sub, he.2.1, he'.2.1]
  refine ⟨1, Nat.coprime_one_left p, _, smul_mem_skewLattice_of_integral hy _ hg (SkewHermitianLocalSpan.diff_int hkK he he') Y hY, ?_⟩
  rw [one_smul, ← Nat.cast_smul_eq_nsmul F, smul_smul, ← sub_smul, Nat.cast_pow]
  congr 1
  field_simp
theorem skew_lattice_property_of_ew (hy : WeightedShifting.SiegelIwahoriStatements.SiegelIwahoriHypotheses iw F p k S w w₀ m J lam X pr prq) {K : ℕ} {w' : Pl F} {e : F}
    (he : WeightedShifting.SiegelBlockStatements.IsChineseRemainderElement p K w' e) (Y : Matrix (Fin Rank.r) (Fin Rank.r) F)
    (hY : Y ∈ WeightedShifting.SkewLatticeStatements.Lc (S := S) (J := J) hy.isSiegelProjection_rational) : e • Y ∈ WeightedShifting.SkewLatticeStatements.Lc (S := S) (J := J) hy.isSiegelProjection_rational :=
  smul_mem_skewLattice_of_integral hy e he.2.1 he.1 Y hY
theorem skewLc (hy : WeightedShifting.SiegelIwahoriStatements.SiegelIwahoriHypotheses iw F p k S w w₀ m J lam X pr prq) (Y : Matrix (Fin Rank.r) (Fin Rank.r) F)
    (hY : Y ∈ WeightedShifting.SkewLatticeStatements.Lc (S := S) (J := J) hy.isSiegelProjection_rational) : Y ∈ SplitTraceBijection.skewHermitianSubmodule (F := F) Rank.r :=
  (SplitTraceBijection.mem_skewHermitianSubmodule _).2 (NormFunctor.CongruenceIwahoriSkewLattice.skew_of_mem_skewLattice hy Y hY)
theorem spanLc (hy : WeightedShifting.SiegelIwahoriStatements.SiegelIwahoriHypotheses iw F p k S w w₀ m J lam X pr prq) (Y : Matrix (Fin Rank.r) (Fin Rank.r) F)
    (hY : Y ∈ SplitTraceBijection.skewHermitianSubmodule (F := F) Rank.r) : ∃ n : ℕ, 0 < n ∧ n • Y ∈ WeightedShifting.SkewLatticeStatements.Lc (S := S) (J := J) hy.isSiegelProjection_rational := by
  obtain ⟨d, hd, hv⟩ := WeightedShifting.ClearingDenominators₂.exists_nat_mul_matrix_valuation_le_one Y
  have skewLc' : ((d : F) • Y)ᴴ = -((d : F) • Y) := by
    rw [conjTranspose_smul, star_natCast, (SplitTraceBijection.mem_skewHermitianSubmodule _).1 hY, smul_neg]
  have hint : ∀ i j, IsIntegral ℤ (((d : F) • Y) i j) := fun i j => by
    obtain ⟨a, ha⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 F) F _
      (fun v => hv v i j)
    rw [Matrix.smul_apply, smul_eq_mul, ← ha]
    exact RingOfIntegers.isIntegral_coe a
  obtain ⟨n, hn, hmem⟩ := NormFunctor.SkewLatticeBasis.exists_nsmul_mem_skewLattice hy _ skewLc' hint
  refine ⟨n * d, Nat.mul_pos hn hd, ?_⟩
  rwa [mul_smul, ← Nat.cast_smul_eq_nsmul F d]
end lc2
end SkewHermitianLocalSpan
end IntegralDuality
end
end
section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical
open Matrix
noncomputable section
namespace IntegralDuality
namespace IdempotentMatrixTrace
open WeightedShifting WeightedShifting.SiegelBlockStatements WeightedShifting.CoordinateBasisCancellation WeightedShifting.IntegralCoordinates
variable {Mx : Type} [AddCommGroup Mx] {N : ℕ} {L : AddSubgroup Mx} (b : Module.Basis (Fin N) ℤ L) {p : ℕ}
theorem mat_mem (k : ℕ) (f : Mx →+ Mx) (hS : ∀ Y ∈ L, f Y ∈ L) (i j : Fin N) :
    mat b k f i j = ((b.repr ⟨f (b j : Mx), hS _ (b j).2⟩ i : ℤ) : ZMod (p ^ k)) := by
  rw [mat, Matrix.of_apply, crd_of_mem b k (hS _ (b j).2)]
theorem mat_red (k K : ℕ) (hkK : k ≤ K) (f : Mx →+ Mx) (hS : ∀ Y ∈ L, f Y ∈ L) :
    (mat (p := p) b K f).map (ZMod.castHom (pow_dvd_pow p hkK) (ZMod (p ^ k))) = mat b k f := by
  ext i j
  rw [Matrix.map_apply, mat_mem b K f hS, mat_mem b k f hS, map_intCast]
theorem mat_eq [Fact p.Prime] (k : ℕ) (f f' : Mx →+ Mx) (hS : ∀ Y ∈ L, f Y ∈ L) (hS' : ∀ Y ∈ L, f' Y ∈ L)
    (hP : ∀ Y ∈ L, CoprimeMultipleMemPrimePowLattice L p k (f' Y - f Y)) : mat (p := p) b k f' = mat b k f := by
  ext i j
  simp only [mat, Matrix.of_apply]
  have h := crd_eq_zero_of_Pk b k (pi_sub (pi_mem (hS' _ (b j).2)) (pi_mem (hS _ (b j).2))) (hP _ (b j).2)
  rw [latticeCoord_sub b k (pi_mem (hS' _ (b j).2)) (pi_mem (hS _ (b j).2))] at h
  rw [sub_eq_zero.1 h]
theorem trace_mat (K : ℕ) (f : Mx →+ Mx) (hS : ∀ Y ∈ L, f Y ∈ L) :
    (mat (p := p) b K f).trace = (((∑ i, b.repr ⟨f (b i : Mx), hS _ (b i).2⟩ i : ℤ)) : ZMod (p ^ K)) := by
  rw [Matrix.trace, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, mat_mem b K f hS]
theorem mat_idem [Fact p.Prime] (k : ℕ) (f : Mx →+ Mx) (hS : ∀ Y ∈ L, f Y ∈ L)
    (hI : ∀ Y ∈ L, CoprimeMultipleMemPrimePowLattice L p k (f (f Y) - f Y)) : mat (p := p) b k f * mat b k f = mat b k f := by
  have hf : ∀ Y ∈ L, PI L p (f Y) := fun Y hY => pi_mem (hS Y hY)
  have hl : ∀ Y ∈ L, LatticeCoordinates.integralCoordinatesModPow L b p k (f Y) = mat b k f *ᵥ LatticeCoordinates.integralCoordinatesModPow L b p k Y := fun Y hY => crd_map_eq_mat_mulVec b k f hf hY
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun u => ?_
  obtain ⟨Y, hY, rfl⟩ := crd_surjective (L := L) b k u
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, ← hl Y hY, ← hl _ (hS Y hY)]
  have h0 := crd_eq_zero_of_Pk b k (pi_sub (hf _ (hS Y hY)) (hf Y hY)) (hI Y hY)
  rw [latticeCoord_sub b k (hf _ (hS Y hY)) (hf Y hY)] at h0
  exact sub_eq_zero.mp h0
end IdempotentMatrixTrace
end IntegralDuality
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv toV)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
open WeightedShifting (OvA)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace IntegralDuality
namespace TraceRankEquality
open Matrix
variable [Rank] {F : Fld} [NumberField F] [IsCMField F] {S : Finset (Pl F)}
  {J : ∀ w : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F w))} {prq : siegel F →* GLq F Rank.r}
  {iw : Prop} {p k : ℕ} [Fact p.Prime] {w w₀ : Pl F} {m : Pl F → ℕ} {lam : J w₀ →* Multiplicative (ZMod (p ^ k))}
  {X : AddSubgroup (Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv F w₀))} {pr : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) →* GLa F Rank.r}
def smulHom (x : F) : Matrix (Fin Rank.r) (Fin Rank.r) F →+ Matrix (Fin Rank.r) (Fin Rank.r) F :=
  DistribSMul.toAddMonoidHom _ x
theorem two_tr (hy : WeightedShifting.SiegelIwahoriStatements.SiegelIwahoriHypotheses iw F p k S w w₀ m J lam X pr prq) {N : ℕ}
    (b : Module.Basis (Fin N) ℤ (WeightedShifting.SkewLatticeStatements.Lc (S := S) (J := J) hy.isSiegelProjection_rational)) {c : F} (hc : star c = c)
    (hS : ∀ Y ∈ WeightedShifting.SkewLatticeStatements.Lc (S := S) (J := J) hy.isSiegelProjection_rational, smulHom c Y ∈ WeightedShifting.SkewLatticeStatements.Lc (S := S) (J := J) hy.isSiegelProjection_rational) :
    2 * ((∑ i, b.repr ⟨smulHom c (b i : Matrix (Fin Rank.r) (Fin Rank.r) F), hS _ (b i).2⟩ i : ℤ) : ℚ) =
      (Rank.r : ℚ) ^ 2 * Algebra.trace ℚ F c := by
  obtain ⟨δ, hδ, hδ0⟩ := SkewHermitianLocalSpan.ex_delta (F := F)
  have hn : ∀ j, (1 : ℕ) • (c • ((b j : WeightedShifting.SkewLatticeStatements.Lc (S := S) (J := J) hy.isSiegelProjection_rational) : Matrix (Fin Rank.r) (Fin Rank.r) F)) ∈
      WeightedShifting.SkewLatticeStatements.Lc (S := S) (J := J) hy.isSiegelProjection_rational := fun j => by rw [one_smul]; exact hS _ (b j).2
  have h1 := SkewHermitianTraceBasis.tr_eq _ b (SkewHermitianLocalSpan.skewLc hy) (SkewHermitianLocalSpan.spanLc hy) hc 1 hn
  rw [← SplitTraceBijection.traceSmul, SplitTraceBijection.tr_split Rank.r hc hδ hδ0, ← one_mul (LinearMap.trace ℚ _ _), ← Nat.cast_one (R := ℚ), h1]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 3
  simp [smulHom]
theorem bigPow (p K n : ℕ) (hp : 2 ≤ p) (hK : n + 1 ≤ K) : 2 * n < p ^ K := by
  have h1 : 2 ^ K ≤ p ^ K := Nat.pow_le_pow_left hp K
  have h2 : 2 ^ (n + 1) ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hK
  have h3 : n < 2 ^ n := Nat.lt_two_pow_self
  rw [pow_succ] at h2
  omega
theorem rank_eq (hy : WeightedShifting.SiegelIwahoriStatements.SiegelIwahoriHypotheses iw F p k S w w₀ m J lam X pr prq) (ι : Ql p ≃+* ℂ) (hCrt : WeightedShifting.SiegelBlockStatements.ChineseRemainderElementExists)
    {N : ℕ} (b : Module.Basis (Fin N) ℤ (WeightedShifting.SkewLatticeStatements.Lc (S := S) (J := J) hy.isSiegelProjection_rational)) {e : F} (he : WeightedShifting.SiegelBlockStatements.IsChineseRemainderElement p k w e) :
    Nat.card (LinearMap.range (Matrix.toLin' (WeightedShifting.IntegralCoordinates.mat (p := p) b k (smulHom e)))) =
      (p ^ k) ^ (Rank.r ^ 2 * (Finset.univ.filter fun τ => OvA ι τ w).card) := by
  set c₀ := (Finset.univ.filter fun τ => OvA ι τ w).card
  set t₀ := Rank.r ^ 2 * c₀ with ht₀
  have hk : 0 < k := hy.kpos
  have hw : w ∈ UnitaryTraceFormula.ovP F p := hy.wover
  have hcw : cP w ≠ w := (hy.spl w (hy.ovp hy.wover)).1
  have two : 2 ≤ p ^ k := Nat.one_lt_pow hk.ne' (Fact.out : p.Prime).one_lt
  have hS : ∀ {K : ℕ} {x : F}, WeightedShifting.SiegelBlockStatements.IsChineseRemainderElement p K w x → ∀ Y ∈ WeightedShifting.SkewLatticeStatements.Lc (S := S) (J := J) hy.isSiegelProjection_rational, smulHom x Y ∈ WeightedShifting.SkewLatticeStatements.Lc (S := S) (J := J) hy.isSiegelProjection_rational := fun hx Y hY => SkewHermitianLocalSpan.skew_lattice_property_of_ew hy hx Y hY
  have hI : ∀ {K : ℕ} {x : F}, WeightedShifting.SiegelBlockStatements.IsChineseRemainderElement p K w x → ∀ Y ∈ WeightedShifting.SkewLatticeStatements.Lc (S := S) (J := J) hy.isSiegelProjection_rational, WeightedShifting.SiegelBlockStatements.CoprimeMultipleMemPrimePowLattice (WeightedShifting.SkewLatticeStatements.Lc (S := S) (J := J) hy.isSiegelProjection_rational) p K (smulHom x (smulHom x Y) - smulHom x Y) :=
    fun hx Y hY => SkewHermitianLocalSpan.projection_idem hy hx Y hY
  have hE := IdempotentMatrixTrace.mat_idem b k (smulHom e) (hS he) (hI he)
  obtain ⟨t, htN, hc⟩ := IdempotentRankReduction.idem_rank p k hk _ hE
  set K := k + (N + t₀) + 1 with hKdef
  have hkK : k ≤ K := by omega
  have hK : 0 < K := by omega
  obtain ⟨eK, heK⟩ := hCrt F p K w hw hcw
  have hEK := IdempotentMatrixTrace.mat_idem b K (smulHom eK) (hS heK) (hI heK)
  obtain ⟨tK, htKN, hcK⟩ := IdempotentRankReduction.idem_rank p K hK _ hEK
  have hred := (IdempotentRankReduction.red_rank p k K hk hkK _ hEK hcK htKN).2
  rw [IdempotentMatrixTrace.mat_red b k K hkK (smulHom eK) (hS heK),
    IdempotentMatrixTrace.mat_eq b k (smulHom e) (smulHom eK) (hS he) (hS heK) (fun Y hY => SkewHermitianLocalSpan.projection_diff hy hkK he heK Y hY), hc] at hred
  have htt : t = tK := Nat.pow_right_injective two hred
  have htr := IdempotentRankReduction.trace_idem p K hK _ hEK hcK htKN
  rw [IdempotentMatrixTrace.trace_mat b K (smulHom eK) (hS heK)] at htr
  obtain ⟨mK, hmK⟩ := SkewHermitianLocalSpan.tr_int eK heK.1
  have h2 := two_tr hy b heK.2.1 (hS heK)
  rw [← hmK] at h2
  have h2' : 2 * (∑ i, b.repr ⟨smulHom eK (b i : Matrix (Fin Rank.r) (Fin Rank.r) F), hS heK _ (b i).2⟩ i) =
      (Rank.r : ℤ) ^ 2 * mK := by exact_mod_cast h2
  have d1 : ((p : ℤ) ^ K) ∣ (∑ i, b.repr ⟨smulHom eK (b i : Matrix (Fin Rank.r) (Fin Rank.r) F), hS heK _ (b i).2⟩ i) - (tK : ℤ) := by
    have := (ZMod.intCast_eq_intCast_iff_dvd_sub ((tK : ℤ)) _ (p ^ K)).1 (by rw [htr]; push_cast; rfl)
    simpa using this
  have d2 := LocalTraceCongruence.tr_cong ι K w hcw eK heK mK hmK
  have d3 : ((p : ℤ) ^ K) ∣ 2 * ((t₀ : ℤ) - (tK : ℤ)) := by
    have := dvd_sub (dvd_mul_of_dvd_right d1 2) (dvd_mul_of_dvd_right d2 ((Rank.r : ℤ) ^ 2))
    have ht : (t₀ : ℤ) = (Rank.r : ℤ) ^ 2 * (c₀ : ℤ) := by rw [ht₀]; push_cast; ring
    rw [show 2 * ((t₀ : ℤ) - (tK : ℤ)) = 2 * ((∑ i, b.repr ⟨smulHom eK (b i : Matrix (Fin Rank.r) (Fin Rank.r) F), hS heK _ (b i).2⟩ i) - (tK : ℤ)) -
      (Rank.r : ℤ) ^ 2 * (mK - 2 * (c₀ : ℤ)) by rw [ht]; linear_combination (-1 : ℤ) * h2']
    exact this
  have hb := bigPow p K (N + t₀) (Fact.out : p.Prime).two_le (by omega)
  have hb' : 2 * ((N : ℤ) + (t₀ : ℤ)) < (p : ℤ) ^ K := by exact_mod_cast hb
  have htK' : (tK : ℤ) ≤ N := by exact_mod_cast htKN
  have h0 := Int.eq_zero_of_abs_lt_dvd d3 (by rw [abs_lt]; constructor <;> omega)
  have : t = t₀ := by omega
  rw [← this]; exact hc
end TraceRankEquality
end IntegralDuality
end
end
section
open IwahoriModel (Rank)
noncomputable section
namespace IntegralDuality
theorem rkW_of_chineseRemainderElementExists (hCrt : WeightedShifting.SiegelBlockStatements.ChineseRemainderElementExists) : WeightedShifting.SiegelBlockStatements.RkW := by
  intro _ iw F _ _ p _ ι k S w w₀ m J lam X pr prq hy e he b
  obtain ⟨P, P', h1, h2, h3⟩ := ProjectionMatrixOfIdempotent.proj_mat _ b p k hy.kpos (TraceRankEquality.smulHom e)
    (fun Y hY => SkewHermitianLocalSpan.skew_lattice_property_of_ew hy he Y hY) (fun Y hY => SkewHermitianLocalSpan.projection_idem hy he Y hY) _
    (TraceRankEquality.rank_eq hy ι hCrt b he)
  exact ⟨P, P', h1, h2, fun Y hY => h3 Y hY⟩
theorem rkW_of : WeightedShifting.SiegelBlockStatements.RkW := rkW_of_chineseRemainderElementExists chineseRemainderElementExists_of
end IntegralDuality
end
end
