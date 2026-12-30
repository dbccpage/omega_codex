import Gln.Functoriality.SmallRank.Lattices.AdelicLatticeDegree.PluckerVector
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.Defs
section
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
section gray
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] (D : Submodule K V → ℝ)
def slope (W W' : Submodule K V) : ℝ := (D W' - D W) / ((Module.finrank K W' : ℝ) - Module.finrank K W)
def gray (W : Submodule K V) : ℝ := sInf ((fun U => slope D U W) '' {U | U < W}) - sSup (slope D W '' {U | W < U})
end gray
def GraysonHeightProperties : Prop := ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] (D D' : TwistedTraceFormula.C.DegF K V),
  (∀ W W', W ≠ ⊥ → W ≠ ⊤ → W' ≠ ⊥ → W' ≠ ⊤ → 0 < gray D.deg W → 0 < gray D.deg W' → W ≤ W' ∨ W' ≤ W) ∧
  (∀ (W₁ : Submodule K V) (t : ℝ), 0 ≤ t →
    (∀ U, D.deg U ≤ D'.deg U ∧ D'.deg U ≤ D.deg U + t * min (Module.finrank K U : ℝ) (Module.finrank K W₁)) →
    (∀ U, U ≤ W₁ → D'.deg U = D.deg U + t * Module.finrank K U) → (∀ U, W₁ ≤ U → D'.deg U = D.deg U + t * Module.finrank K W₁) →
    ∀ W, W ≠ ⊥ → W ≠ ⊤ → (W ≤ W₁ ∨ W₁ ≤ W) → gray D.deg W ≤ gray D'.deg W ∧ (W = W₁ → gray D.deg W + t ≤ gray D'.deg W)) ∧
  (∀ c : ℝ, (∀ U, |D'.deg U - D.deg U| ≤ c) → ∀ W, W ≠ ⊥ → W ≠ ⊤ → |gray D'.deg W - gray D.deg W| ≤ 4 * c) ∧
  (∀ c : ℝ, (∀ U, D'.deg U = D.deg U + c * Module.finrank K U) → ∀ W, W ≠ ⊥ → W ≠ ⊤ → gray D'.deg W = gray D.deg W) ∧
  ∀ T : ℝ, 0 ≤ T → (∀ W, W ≠ ⊥ → W ≠ ⊤ → gray D.deg W ≤ T) → ∀ k, 1 ≤ k → k < Module.finrank K V → D.gap k ≤ T
end AutomorphicCohomology
end
end
section
open Module
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace GraysonSlopeFlag
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

lemma degBdd (D : TwistedTraceFormula.C.DegF K V) : ∃ M, ∀ U, D.deg U ≤ M := by
  have hfin : {U : Submodule K V | 0 ≤ D.deg U}.Finite := by
    refine ((Set.finite_Iic (finrank K V)).biUnion (fun k _ => D.fin k 0)).subset ?_
    intro U hU
    exact Set.mem_biUnion (x := finrank K U) (Submodule.finrank_le U) ⟨rfl, hU⟩
  obtain ⟨M, hM⟩ := (hfin.image D.deg).bddAbove
  refine ⟨max M 0, fun U => ?_⟩
  by_cases h : 0 ≤ D.deg U
  · exact le_max_of_le_left (hM ⟨U, h, rfl⟩)
  · exact le_max_of_le_right (by linarith)

lemma den {U W : Submodule K V} (h : U < W) : (1 : ℝ) ≤ (finrank K W : ℝ) - finrank K U := by
  have : finrank K U + 1 ≤ finrank K W := Submodule.finrank_lt_finrank_of_lt h
  have h2 : ((finrank K U : ℝ) + 1) ≤ finrank K W := by exact_mod_cast this
  linarith

lemma bddA (D : TwistedTraceFormula.C.DegF K V) (W : Submodule K V) :
    BddBelow ((fun U => slope D.deg U W) '' {U | U < W}) := by
  obtain ⟨M, hM⟩ := degBdd D
  refine ⟨-|D.deg W - M|, ?_⟩
  rintro _ ⟨U, hU, rfl⟩
  have hd := den hU
  have hc := abs_nonneg (D.deg W - M)
  have h1 := neg_abs_le (D.deg W - M)
  have h2 := hM U
  show _ ≤ slope D.deg U W
  unfold slope
  rw [le_div_iff₀ (by linarith)]
  nlinarith

lemma bddAbove_slope_image (D : TwistedTraceFormula.C.DegF K V) (W : Submodule K V) : BddAbove (slope D.deg W '' {U | W < U}) := by
  obtain ⟨M, hM⟩ := degBdd D
  refine ⟨|M - D.deg W|, ?_⟩
  rintro _ ⟨U, hU, rfl⟩
  have hd := den hU
  have hc := abs_nonneg (M - D.deg W)
  have h1 := le_abs_self (M - D.deg W)
  have h2 := hM U
  unfold slope
  rw [div_le_iff₀ (by linarith)]
  nlinarith

lemma neA {W : Submodule K V} (D : Submodule K V → ℝ) (h : W ≠ ⊥) :
    ((fun U => slope D U W) '' {U | U < W}).Nonempty := ⟨_, ⊥, bot_lt_iff_ne_bot.2 h, rfl⟩

lemma neB {W : Submodule K V} (D : Submodule K V → ℝ) (h : W ≠ ⊤) :
    (slope D W '' {U | W < U}).Nonempty := ⟨_, ⊤, lt_top_iff_ne_top.2 h, rfl⟩

lemma grayson_height_comparison (D D' : TwistedTraceFormula.C.DegF K V) (W : Submodule K V) (h0 : W ≠ ⊥) (h1 : W ≠ ⊤) (p q : ℝ)
    (ha : ∀ U, U < W → slope D.deg U W + p ≤ slope D'.deg U W)
    (hb : ∀ U, W < U → slope D'.deg W U ≤ slope D.deg W U + q) :
    gray D.deg W + p - q ≤ gray D'.deg W := by
  have a : sInf ((fun U => slope D.deg U W) '' {U | U < W}) + p ≤
      sInf ((fun U => slope D'.deg U W) '' {U | U < W}) := by
    refine le_csInf (neA _ h0) ?_
    rintro _ ⟨U, hU, rfl⟩
    have := csInf_le (bddA D W) (Set.mem_image_of_mem (fun U => slope D.deg U W) (show U ∈ {U | U < W} from hU))
    have h2 := ha U hU
    simp only at this ⊢
    linarith
  have b : sSup (slope D'.deg W '' {U | W < U}) ≤ sSup (slope D.deg W '' {U | W < U}) + q := by
    refine csSup_le (neB _ h1) ?_
    rintro _ ⟨U, hU, rfl⟩
    have := le_csSup (bddAbove_slope_image D W) (Set.mem_image_of_mem (slope D.deg W) (show U ∈ {U | W < U} from hU))
    have h2 := hb U hU
    linarith
  unfold gray
  linarith

lemma sl_lo {a b d p : ℝ} (hd : 0 < d) (h : b + p * d ≤ a) : b / d + p ≤ a / d := by
  have : b / d + p = (b + p * d) / d := by field_simp
  rw [this]
  gcongr

lemma sl_hi {a b d q : ℝ} (hd : 0 < d) (h : a ≤ b + q * d) : a / d ≤ b / d + q := by
  have : b / d + q = (b + q * d) / d := by field_simp
  rw [this]
  gcongr

lemma flag (D : TwistedTraceFormula.C.DegF K V) (W W' : Submodule K V) (h : 0 < gray D.deg W) (h' : 0 < gray D.deg W') :
    W ≤ W' ∨ W' ≤ W := by
  by_contra hc
  push Not at hc
  obtain ⟨n1, n2⟩ := hc
  have i1 : W ⊓ W' < W := lt_of_le_of_ne inf_le_left (fun e => n1 (inf_eq_left.1 e))
  have i2 : W ⊓ W' < W' := lt_of_le_of_ne inf_le_right (fun e => n2 (inf_eq_right.1 e))
  have s1 : W < W ⊔ W' := lt_of_le_of_ne le_sup_left (fun e => n2 (sup_eq_left.1 e.symm))
  have s2 : W' < W ⊔ W' := lt_of_le_of_ne le_sup_right (fun e => n1 (sup_eq_right.1 e.symm))
  have key : ∀ X : Submodule K V, ∀ I S : Submodule K V, I < X → X < S → 0 < gray D.deg X →
      slope D.deg X S < slope D.deg I X := by
    intro X I S hI hS hg
    have a := csInf_le (bddA D X) (Set.mem_image_of_mem (fun U => slope D.deg U X) (show I ∈ {U | U < X} from hI))
    have b := le_csSup (bddAbove_slope_image D X) (Set.mem_image_of_mem (slope D.deg X) (show S ∈ {U | X < U} from hS))
    unfold gray at hg
    linarith
  have k1 := key W _ _ i1 s1 h
  have k2 := key W' _ _ i2 s2 h'
  have hr : (finrank K ↥(W ⊔ W') : ℝ) + finrank K ↥(W ⊓ W') = finrank K W + finrank K W' := by
    exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq W W'
  have hsub := D.submod W W'
  have da := den i1
  have db := den i2
  unfold slope at k1 k2
  have e1 : (finrank K ↥(W ⊔ W') : ℝ) - finrank K W = (finrank K W' : ℝ) - finrank K ↥(W ⊓ W') := by linarith
  have e2 : (finrank K ↥(W ⊔ W') : ℝ) - finrank K W' = (finrank K W : ℝ) - finrank K ↥(W ⊓ W') := by linarith
  rw [e1] at k1
  rw [e2] at k2
  set a := (finrank K W : ℝ) - finrank K ↥(W ⊓ W')
  set b := (finrank K W' : ℝ) - finrank K ↥(W ⊓ W')
  have pa : 0 < a := by linarith
  have pb : 0 < b := by linarith
  rw [div_lt_div_iff₀ pb pa] at k1
  rw [div_lt_div_iff₀ pa pb] at k2
  nlinarith

end GraysonSlopeFlag
end AutomorphicCohomology
end
end
section
open Module
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
open GraysonSlopeFlag
namespace GraysonConcavePolygon
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

lemma anti (p : ℕ → ℝ) (n : ℕ) (h : ∀ m, 1 ≤ m → m < n → 0 ≤ 2 * p m - p (m - 1) - p (m + 1)) (a : ℕ) :
    ∀ b, a ≤ b → b + 1 ≤ n → p (b + 1) - p b ≤ p (a + 1) - p a := by
  intro b hab
  induction b, hab using Nat.le_induction with
  | base => intro _; exact le_rfl
  | succ b hb ih =>
    intro hn
    have h1 := ih (by omega)
    have h2 := h (b + 1) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at h2
    linarith

lemma concave_mul_last_diff_le (p : ℕ → ℝ) (n : ℕ) (h : ∀ m, 1 ≤ m → m < n → 0 ≤ 2 * p m - p (m - 1) - p (m + 1)) (j e : ℕ) :
    j + e + 1 ≤ n → ((e : ℝ) + 1) * (p (j + e + 1) - p (j + e)) ≤ p (j + e + 1) - p j := by
  induction e with
  | zero => intro _; simp
  | succ e ih =>
    intro hn
    have h1 := ih (by omega)
    have h2 := anti p n h (j + e) (j + e + 1) (by omega) (by omega)
    have e1 : j + (e + 1) = j + e + 1 := by omega
    rw [e1]
    have h3 : (0 : ℝ) ≤ (e : ℝ) + 1 := by positivity
    have h4 := mul_le_mul_of_nonneg_left h2 h3
    push_cast
    nlinarith

lemma concave_le_mul_first_diff (p : ℕ → ℝ) (n : ℕ) (h : ∀ m, 1 ≤ m → m < n → 0 ≤ 2 * p m - p (m - 1) - p (m + 1)) (k e : ℕ) :
    k + e + 1 ≤ n → p (k + e + 1) - p k ≤ ((e : ℝ) + 1) * (p (k + 1) - p k) := by
  induction e with
  | zero => intro _; simp
  | succ e ih =>
    intro hn
    have h1 := ih (by omega)
    have h2 := anti p n h k (k + e + 1) (by omega) (by omega)
    have e1 : k + (e + 1) = k + e + 1 := by omega
    rw [e1]
    push_cast
    nlinarith

lemma gap_le (D : TwistedTraceFormula.C.DegF K V) (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < finrank K V) (hpos : 0 < D.gap k) :
    ∃ W : Submodule K V, W ≠ ⊥ ∧ W ≠ ⊤ ∧ D.gap k ≤ gray D.deg W := by
  obtain ⟨-, -, hex, hdm, hgap⟩ := TwistedTraceFormula.C.hn1 K V D
  obtain ⟨-, hdp, -, -⟩ := TwistedTraceFormula.C.hn2 K V D
  obtain ⟨W, hWk, hWd⟩ := hex k hkn.le
  have hdk := hdp k hk1 hkn hpos
  have hc : ∀ m, 1 ≤ m → m < finrank K V → 0 ≤ 2 * D.p m - D.p (m - 1) - D.p (m + 1) := hgap
  have h0 : W ≠ ⊥ := by
    rintro rfl
    simp at hWk
    omega
  have h1 : W ≠ ⊤ := by
    rintro rfl
    rw [finrank_top] at hWk
    omega
  refine ⟨W, h0, h1, ?_⟩
  have a : D.p k - D.p (k - 1) ≤ sInf ((fun U => slope D.deg U W) '' {U | U < W}) := by
    refine le_csInf (neA _ h0) ?_
    rintro _ ⟨U, hU, rfl⟩
    have hd := den hU
    have hlt : finrank K U < finrank K W := Submodule.finrank_lt_finrank_of_lt hU
    obtain ⟨e, he⟩ : ∃ e, k = finrank K U + e + 1 := ⟨k - finrank K U - 1, by omega⟩
    have h2 := concave_mul_last_diff_le D.p _ hc (finrank K U) e (by omega)
    have h3 := hdm (finrank K U) (by omega)
    have h4 : D.deg U ≤ D.dm (finrank K U) := by
      obtain ⟨M, hM⟩ := degBdd D
      exact le_csSup ⟨M, by rintro _ ⟨X, -, rfl⟩; exact hM X⟩ ⟨U, rfl, rfl⟩
    have e2 : (finrank K W : ℝ) - finrank K U = (e : ℝ) + 1 := by
      rw [hWk, he]; push_cast; ring
    show _ ≤ slope D.deg U W
    unfold slope
    rw [e2, le_div_iff₀ (by positivity), hWd, hdk, he]
    simp only [Nat.add_sub_cancel]
    rw [hWk, he] at *
    linarith
  have b : sSup (slope D.deg W '' {U | W < U}) ≤ D.p (k + 1) - D.p k := by
    refine csSup_le (neB _ h1) ?_
    rintro _ ⟨U, hU, rfl⟩
    have hd := den hU
    have hlt : finrank K W < finrank K U := Submodule.finrank_lt_finrank_of_lt hU
    have hle : finrank K U ≤ finrank K V := Submodule.finrank_le U
    obtain ⟨e, he⟩ : ∃ e, finrank K U = k + e + 1 := ⟨finrank K U - k - 1, by omega⟩
    have h2 := concave_le_mul_first_diff D.p _ hc k e (by omega)
    have h3 := hdm (finrank K U) hle
    have h4 : D.deg U ≤ D.dm (finrank K U) := by
      obtain ⟨M, hM⟩ := degBdd D
      exact le_csSup ⟨M, by rintro _ ⟨X, -, rfl⟩; exact hM X⟩ ⟨U, rfl, rfl⟩
    have e2 : (finrank K U : ℝ) - finrank K W = (e : ℝ) + 1 := by
      rw [hWk, he]; push_cast; ring
    unfold slope
    rw [e2, div_le_iff₀ (by positivity), hWd, hdk]
    rw [he] at h3 h4
    linarith
  unfold gray TwistedTraceFormula.C.DegF.gap
  linarith

end GraysonConcavePolygon

theorem graysonHeightProperties_holds : GraysonHeightProperties := by
  intro K V _ _ _ _ D D'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro W W' _ _ _ _ h h'
    exact flag D W W' h h'
  · intro W₁ t ht hb hl hr W h0 h1 hc
    have lo : W ≤ W₁ → ∀ U, U < W → slope D.deg U W + t ≤ slope D'.deg U W := by
      intro hW U hU
      have hd := den hU
      unfold slope
      refine sl_lo (by linarith) ?_
      rw [hl W hW, hl U (hU.le.trans hW)]
      linarith
    have lo0 : W₁ ≤ W → ∀ U, U < W → slope D.deg U W + 0 ≤ slope D'.deg U W := by
      intro hW U hU
      have hd := den hU
      unfold slope
      refine sl_lo (by linarith) ?_
      rw [hr W hW]
      have h2 := (hb U).2
      have h3 : t * min (finrank K U : ℝ) (finrank K W₁) ≤ t * finrank K W₁ :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) ht
      linarith
    have hi : W ≤ W₁ → ∀ U, W < U → slope D'.deg W U ≤ slope D.deg W U + t := by
      intro hW U hU
      have hd := den hU
      unfold slope
      refine sl_hi (by linarith) ?_
      rw [hl W hW]
      have h2 := (hb U).2
      have h3 : t * min (finrank K U : ℝ) (finrank K W₁) ≤ t * finrank K U :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) ht
      linarith
    have hi0 : W₁ ≤ W → ∀ U, W < U → slope D'.deg W U ≤ slope D.deg W U + 0 := by
      intro hW U hU
      have hd := den hU
      unfold slope
      refine sl_hi (by linarith) ?_
      rw [hr W hW, hr U (hW.trans hU.le)]
      linarith
    constructor
    · rcases hc with hc | hc
      · have := grayson_height_comparison D D' W h0 h1 t t (lo hc) (hi hc)
        linarith
      · have := grayson_height_comparison D D' W h0 h1 0 0 (lo0 hc) (hi0 hc)
        linarith
    · rintro rfl
      have := grayson_height_comparison D D' W h0 h1 t 0 (lo le_rfl) (hi0 le_rfl)
      linarith
  · intro c hc W h0 h1
    have c0 : 0 ≤ c := (abs_nonneg _).trans (hc ⊥)
    have side : ∀ A B : TwistedTraceFormula.C.DegF K V, (∀ U, |B.deg U - A.deg U| ≤ c) → gray A.deg W - 4 * c ≤ gray B.deg W := by
      intro A B hAB
      have := grayson_height_comparison A B W h0 h1 (-(2 * c)) (2 * c) ?_ ?_
      · linarith
      · intro U hU
        have hd := den hU
        unfold slope
        refine sl_lo (by linarith) ?_
        have h2 := abs_le.1 (hAB U)
        have h3 := abs_le.1 (hAB W)
        nlinarith
      · intro U hU
        have hd := den hU
        unfold slope
        refine sl_hi (by linarith) ?_
        have h2 := abs_le.1 (hAB U)
        have h3 := abs_le.1 (hAB W)
        nlinarith
    have a := side D D' hc
    have b := side D' D (fun U => by rw [abs_sub_comm]; exact hc U)
    rw [abs_le]
    constructor <;> linarith
  · intro c hc W h0 h1
    have side : ∀ (A B : TwistedTraceFormula.C.DegF K V) (c : ℝ), (∀ U, B.deg U = A.deg U + c * finrank K U) → gray A.deg W ≤ gray B.deg W := by
      intro A B c hAB
      have := grayson_height_comparison A B W h0 h1 c c ?_ ?_
      · linarith
      · intro U hU
        have hd := den hU
        unfold slope
        refine sl_lo (by linarith) ?_
        rw [hAB U, hAB W]
        linarith
      · intro U hU
        have hd := den hU
        unfold slope
        refine sl_hi (by linarith) ?_
        rw [hAB U, hAB W]
        linarith
    exact le_antisymm (side D' D (-c) (fun U => by rw [hc U]; ring)) (side D D' c hc)
  · intro T hT hg k hk1 hkn
    by_contra hlt
    push Not at hlt
    obtain ⟨W, h0, h1, h2⟩ := GraysonConcavePolygon.gap_le D k hk1 hkn (by linarith)
    have := hg W h0 h1
    linarith
end AutomorphicCohomology
end
end
section
open Module Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
open GraysonSlopeFlag
namespace GraysonHeightFlow
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem graysonHeight_map (D : Submodule K V → ℝ) (e : V ≃ₗ[K] V) (W : Submodule K V) :
    gray (fun U => D (U.map e.toLinearMap)) W = gray D (W.map e.toLinearMap) := by
  let o : Submodule K V ≃o Submodule K V := Submodule.orderIsoMapComap e
  have oa : ∀ U, o U = U.map e.toLinearMap := fun U => rfl
  have sl : ∀ A B, slope (fun U => D (U.map e.toLinearMap)) A B = slope D (o A) (o B) := by
    intro A B
    have fr : ∀ A, finrank K (o A) = finrank K A := fun A => LinearEquiv.finrank_map_eq e A
    unfold slope
    rw [fr, fr]
    rfl
  unfold gray
  rw [← oa]
  congr 2
  · ext y
    constructor
    · rintro ⟨U, hU, rfl⟩
      exact ⟨o U, o.lt_iff_lt.2 hU, (sl U W).symm⟩
    · rintro ⟨U, hU, rfl⟩
      obtain ⟨U', rfl⟩ := o.surjective U
      exact ⟨U', o.lt_iff_lt.1 hU, sl U' W⟩
  · ext y
    constructor
    · rintro ⟨U, hU, rfl⟩
      exact ⟨o U, o.lt_iff_lt.2 hU, (sl W U).symm⟩
    · rintro ⟨U, hU, rfl⟩
      obtain ⟨U', rfl⟩ := o.surjective U
      exact ⟨U', o.lt_iff_lt.1 hU, sl W U'⟩

theorem cont_sInf {X I : Type} [TopologicalSpace X] (S : Set I) (f : I → X → ℝ) (hf : ∀ i, Continuous (f i))
    (F : Finset I) (hF : F.Nonempty) (hFS : ∀ i ∈ F, i ∈ S) {x₀ : X} {N : Set X} (hN : N ∈ 𝓝 x₀)
    (h : ∀ x ∈ N, ∀ i ∈ S, ∃ i₀ ∈ F, f i₀ x ≤ f i x) :
    ContinuousAt (fun x => sInf ((fun i => f i x) '' S)) x₀ := by
  have g : Continuous (fun x => F.inf' hF (fun i => f i x)) := Continuous.finset_inf'_apply hF fun i _ => hf i
  refine g.continuousAt.congr ?_
  filter_upwards [hN] with x hx
  obtain ⟨a, ha⟩ := hF
  have lb : ∀ b ∈ (fun i => f i x) '' S, F.inf' ⟨a, ha⟩ (fun i => f i x) ≤ b := by
    rintro _ ⟨i, hi, rfl⟩
    obtain ⟨i₀, h₀, hl⟩ := h x hx i hi
    exact (Finset.inf'_le _ h₀).trans hl
  refine le_antisymm (le_csInf ⟨_, a, hFS a ha, rfl⟩ lb) (Finset.le_inf' _ _ fun i hi => ?_)
  exact csInf_le ⟨_, lb⟩ ⟨i, hFS i hi, rfl⟩

theorem cont_sSup {X I : Type} [TopologicalSpace X] (S : Set I) (f : I → X → ℝ) (hf : ∀ i, Continuous (f i))
    (F : Finset I) (hF : F.Nonempty) (hFS : ∀ i ∈ F, i ∈ S) {x₀ : X} {N : Set X} (hN : N ∈ 𝓝 x₀)
    (h : ∀ x ∈ N, ∀ i ∈ S, ∃ i₀ ∈ F, f i x ≤ f i₀ x) :
    ContinuousAt (fun x => sSup ((fun i => f i x) '' S)) x₀ := by
  have g : Continuous (fun x => F.sup' hF (fun i => f i x)) := Continuous.finset_sup'_apply hF fun i _ => hf i
  refine g.continuousAt.congr ?_
  filter_upwards [hN] with x hx
  obtain ⟨a, ha⟩ := hF
  have ub : ∀ b ∈ (fun i => f i x) '' S, b ≤ F.sup' ⟨a, ha⟩ (fun i => f i x) := by
    rintro _ ⟨i, hi, rfl⟩
    obtain ⟨i₀, h₀, hl⟩ := h x hx i hi
    exact hl.trans (Finset.le_sup' (fun i => f i x) h₀)
  refine le_antisymm (Finset.sup'_le _ _ fun i hi => ?_) (csSup_le ⟨_, a, hFS a ha, rfl⟩ ub)
  exact le_csSup ⟨_, ub⟩ ⟨i, hFS i hi, rfl⟩

theorem finAbove (D : TwistedTraceFormula.C.DegF K V) (c : ℝ) : {U : Submodule K V | c ≤ D.deg U}.Finite := by
  refine ((Set.finite_Iic (finrank K V)).biUnion (fun k _ => D.fin k c)).subset ?_
  intro U hU
  exact Set.mem_biUnion (x := finrank K U) (Submodule.finrank_le U) ⟨rfl, hU⟩

theorem continuousAt_grayson_height {X : Type} [TopologicalSpace X] (D : X → TwistedTraceFormula.C.DegF K V)
    (hc : ∀ U, Continuous fun x => (D x).deg U) (x₀ : X) {N : Set X} (hN : N ∈ 𝓝 x₀) (C : ℝ)
    (hC : ∀ x ∈ N, ∀ U, |(D x).deg U - (D x₀).deg U| ≤ C) (W : Submodule K V) (h0 : W ≠ ⊥) (h1 : W ≠ ⊤) :
    ContinuousAt (fun x => gray (D x).deg W) x₀ := by
  classical
  have C0 : 0 ≤ C := (abs_nonneg _).trans (hC x₀ (mem_of_mem_nhds hN) ⊥)
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = -|(D x₀).deg W| - |(D x₀).deg ⊤| - 2 * C := ⟨_, rfl⟩
  have n1 := abs_nonneg ((D x₀).deg W)
  have n2 := abs_nonneg ((D x₀).deg ⊤)
  have fin := finAbove (D x₀) c₀
  have mb : ⊥ ∈ fin.toFinset := by
    rw [Set.Finite.mem_toFinset]
    show c₀ ≤ (D x₀).deg ⊥
    rw [(D x₀).bot]; linarith
  have mt : ⊤ ∈ fin.toFinset := by
    rw [Set.Finite.mem_toFinset]
    show c₀ ≤ (D x₀).deg ⊤
    linarith [neg_abs_le ((D x₀).deg ⊤)]
  have small : ∀ x ∈ N, ∀ U, ¬ c₀ ≤ (D x₀).deg U → (D x).deg U ≤ 0 ∧ (D x).deg U ≤ (D x).deg W ∧ (D x).deg U ≤ (D x).deg ⊤ := by
    intro x hx U hU
    have a := abs_le.1 (hC x hx U)
    have b := abs_le.1 (hC x hx W)
    have c := abs_le.1 (hC x hx ⊤)
    have d := neg_abs_le ((D x₀).deg W)
    have e := neg_abs_le ((D x₀).deg ⊤)
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  have hA : ContinuousAt (fun x => sInf ((fun U => slope (D x).deg U W) '' {U | U < W})) x₀ := by
    refine cont_sInf {U | U < W} (fun U x => slope (D x).deg U W) (fun U => ((hc W).sub (hc U)).div_const _)
      (fin.toFinset.filter (· < W)) ⟨⊥, Finset.mem_filter.2 ⟨mb, bot_lt_iff_ne_bot.2 h0⟩⟩
      (fun U hU => (Finset.mem_filter.1 hU).2) hN fun x hx U hU => ?_
    by_cases e : c₀ ≤ (D x₀).deg U
    · exact ⟨U, Finset.mem_filter.2 ⟨fin.mem_toFinset.2 e, hU⟩, le_rfl⟩
    · refine ⟨⊥, Finset.mem_filter.2 ⟨mb, bot_lt_iff_ne_bot.2 h0⟩, ?_⟩
      obtain ⟨a, b, -⟩ := small x hx U e
      have hd := den hU
      have hd0 := den (bot_lt_iff_ne_bot.2 h0)
      have u0 : (0 : ℝ) ≤ finrank K U := by positivity
      simp only [slope, (D x).bot, finrank_bot, Nat.cast_zero, sub_zero] at hd0 ⊢
      calc (D x).deg W / (finrank K W : ℝ) ≤ ((D x).deg W - (D x).deg U) / (finrank K W : ℝ) := by gcongr; linarith
        _ ≤ _ := div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
  have hB : ContinuousAt (fun x => sSup ((fun U => slope (D x).deg W U) '' {U | W < U})) x₀ := by
    refine cont_sSup {U | W < U} (fun U x => slope (D x).deg W U) (fun U => ((hc U).sub (hc W)).div_const _)
      (fin.toFinset.filter (W < ·)) ⟨⊤, Finset.mem_filter.2 ⟨mt, lt_top_iff_ne_top.2 h1⟩⟩
      (fun U hU => (Finset.mem_filter.1 hU).2) hN fun x hx U hU => ?_
    by_cases e : c₀ ≤ (D x₀).deg U
    · exact ⟨U, Finset.mem_filter.2 ⟨fin.mem_toFinset.2 e, hU⟩, le_rfl⟩
    · refine ⟨⊤, Finset.mem_filter.2 ⟨mt, lt_top_iff_ne_top.2 h1⟩, ?_⟩
      obtain ⟨-, b, c⟩ := small x hx U e
      have hd := den hU
      have hd0 := den (lt_top_iff_ne_top.2 h1)
      have ule : (finrank K U : ℝ) ≤ finrank K (⊤ : Submodule K V) := by
        exact_mod_cast Submodule.finrank_mono le_top
      simp only [slope]
      have p1 : ((D x).deg U - (D x).deg W) / ((finrank K U : ℝ) - finrank K W) ≤
          ((D x).deg U - (D x).deg W) / ((finrank K (⊤ : Submodule K V) : ℝ) - finrank K W) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      refine p1.trans ?_
      gcongr
  exact hA.sub hB

theorem comb {N : ℕ} (τ : Fin N → ℝ) (I S : Finset (Fin N)) (θ c : ℝ) (c0 : 0 ≤ c)
    (hI : ∀ i ∈ I, θ - c ≤ τ i) (hO : ∀ i, i ∉ I → τ i ≤ θ + c) :
    ∑ i ∈ S, τ i - ∑ i ∈ I, τ i ≤ θ * ((S.card : ℝ) - I.card) + N * c := by
  have e := Finset.sum_sdiff_sub_sum_sdiff (s₁ := S) (s₂ := I) (f := fun i => τ i - θ)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at e
  have a : ∑ i ∈ S \ I, (τ i - θ) ≤ ((S \ I).card : ℝ) * c := by
    have := Finset.sum_le_card_nsmul (S \ I) (fun i => τ i - θ) c fun i hi => by
      have := hO i (Finset.mem_sdiff.1 hi).2
      linarith
    simpa using this
  have b : -(∑ i ∈ I \ S, (τ i - θ)) ≤ ((I \ S).card : ℝ) * c := by
    have := Finset.sum_le_card_nsmul (I \ S) (fun i => -(τ i - θ)) c fun i hi => by
      have := hI i (Finset.mem_sdiff.1 hi).1
      linarith
    simpa [Finset.sum_neg_distrib] using this
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at a b
  have d : (S \ I).card + (I \ S).card ≤ N := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun i h h' =>
      (Finset.mem_sdiff.1 h).2 (Finset.mem_sdiff.1 h').1)]
    simpa using Finset.card_le_univ (S \ I ∪ I \ S)
  have d' : ((S \ I).card : ℝ) + (I \ S).card ≤ N := by exact_mod_cast d
  nlinarith

theorem sub_le_grayson_height {D : Submodule K V → ℝ} {W : Submodule K V} (h0 : W ≠ ⊥) (h1 : W ≠ ⊤) (a b : ℝ)
    (ha : ∀ U, U < W → a ≤ slope D U W) (hb : ∀ U, W < U → slope D W U ≤ b) : a - b ≤ gray D W := by
  have x : a ≤ sInf ((fun U => slope D U W) '' {U | U < W}) := le_csInf (neA _ h0) (by
    rintro _ ⟨U, hU, rfl⟩; exact ha U hU)
  have y : sSup (slope D W '' {U | W < U}) ≤ b := csSup_le (neB _ h1) (by
    rintro _ ⟨U, hU, rfl⟩; exact hb U hU)
  unfold gray
  linarith

theorem sdiv {x X d : ℝ} (X0 : 0 ≤ X) (hx : x ≤ X) (d1 : 1 ≤ d) : x / d ≤ X := by
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem grayson_height_le_two_mul (D : TwistedTraceFormula.C.DegF K V) {W : Submodule K V} (h0 : W ≠ ⊥) (h1 : W ≠ ⊤) (ht : D.deg ⊤ = 0)
    {X : ℝ} (X0 : 0 ≤ X) (hX : D.deg W ≤ X) : gray D.deg W ≤ 2 * X := by
  have lb : (⊥ : Submodule K V) < W := bot_lt_iff_ne_bot.2 h0
  have lt : W < ⊤ := lt_top_iff_ne_top.2 h1
  have a := csInf_le (bddA D W) (Set.mem_image_of_mem (fun U => slope D.deg U W) (show ⊥ ∈ {U | U < W} from lb))
  have b := le_csSup (bddAbove_slope_image D W) (Set.mem_image_of_mem (slope D.deg W) (show ⊤ ∈ {U | W < U} from lt))
  have d0 := den lb
  have d1 := den lt
  have e1 : slope D.deg ⊥ W ≤ X := by
    unfold slope
    rw [D.bot, sub_zero]
    exact sdiv X0 hX d0
  have e2 : -X ≤ slope D.deg W ⊤ := by
    unfold slope
    rw [ht, zero_sub, neg_div]
    exact neg_le_neg (sdiv X0 hX d1)
  unfold gray
  linarith

theorem flow (D D' : TwistedTraceFormula.C.DegF K V) {W : Submodule K V} (h0 : W ≠ ⊥) (h1 : W ≠ ⊤) {s k : ℝ} (s0 : 0 ≤ s)
    (hW : D.deg W + s * min (finrank K W : ℝ) k ≤ D'.deg W)
    (hU : ∀ U, D'.deg U ≤ D.deg U + s * min (finrank K U : ℝ) k) :
    ((finrank K W : ℝ) ≤ k → gray D.deg W ≤ gray D'.deg W) ∧ (k ≤ finrank K W → gray D.deg W ≤ gray D'.deg W) ∧
      ((finrank K W : ℝ) = k → gray D.deg W + s ≤ gray D'.deg W) := by
  have u1 : ∀ U, D'.deg U ≤ D.deg U + s * (finrank K U : ℝ) := fun U => by
    have := mul_le_mul_of_nonneg_left (min_le_left (finrank K U : ℝ) k) s0
    linarith [hU U]
  have u2 : ∀ U, D'.deg U ≤ D.deg U + s * k := fun U => by
    have := mul_le_mul_of_nonneg_left (min_le_right (finrank K U : ℝ) k) s0
    linarith [hU U]
  have loS : (finrank K W : ℝ) ≤ k → ∀ U, U < W → slope D.deg U W + s ≤ slope D'.deg U W := by
    intro hk U hV
    have hd := den hV
    rw [min_eq_left hk] at hW
    unfold slope
    refine sl_lo (by linarith) ?_
    have := u1 U
    linarith [mul_sub s (finrank K W : ℝ) (finrank K U : ℝ)]
  have hiS : (finrank K W : ℝ) ≤ k → ∀ U, W < U → slope D'.deg W U ≤ slope D.deg W U + s := by
    intro hk U hV
    have hd := den hV
    rw [min_eq_left hk] at hW
    unfold slope
    refine sl_hi (by linarith) ?_
    have := u1 U
    linarith [mul_sub s (finrank K U : ℝ) (finrank K W : ℝ)]
  have lo0 : k ≤ finrank K W → ∀ U, U < W → slope D.deg U W + 0 ≤ slope D'.deg U W := by
    intro hk U hV
    have hd := den hV
    rw [min_eq_right hk] at hW
    unfold slope
    refine sl_lo (by linarith) ?_
    have := u2 U
    linarith
  have hi0 : k ≤ finrank K W → ∀ U, W < U → slope D'.deg W U ≤ slope D.deg W U + 0 := by
    intro hk U hV
    have hd := den hV
    rw [min_eq_right hk] at hW
    unfold slope
    refine sl_hi (by linarith) ?_
    have := u2 U
    linarith
  refine ⟨fun hk => ?_, fun hk => ?_, fun hk => ?_⟩
  · have := grayson_height_comparison D D' W h0 h1 s s (loS hk) (hiS hk)
    linarith
  · have := grayson_height_comparison D D' W h0 h1 0 0 (lo0 hk) (hi0 hk)
    linarith
  · have := grayson_height_comparison D D' W h0 h1 s 0 (loS hk.le) (hi0 hk.ge)
    linarith
end GraysonHeightFlow
end AutomorphicCohomology
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace GroupProjectionGenerators
open ArithmeticGroupCohomology

structure Prj (𝒢 : Type) [Group 𝒢] where
  ep : 𝒢 →* 𝒢
  idem : ∀ g, ep (ep g) = ep g
  comm : ∀ g h, ep h = 1 → ep g * h = h * ep g

variable {𝒢 : Type} [Group 𝒢] (P : Prj 𝒢)

theorem Prj.inv_comm (g x : 𝒢) (h : P.ep x = 1) : (P.ep g)⁻¹ * x = x * (P.ep g)⁻¹ := by
  rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, P.comm g x h, mul_assoc, mul_inv_cancel, mul_one]

theorem Prj.ep_inv_ep_mul_eq_one (g : 𝒢) : P.ep ((P.ep g)⁻¹ * g) = 1 := by
  rw [map_mul, map_inv, P.idem, inv_mul_cancel]

def Prj.complementaryProjection : 𝒢 →* 𝒢 where
  toFun g := (P.ep g)⁻¹ * g
  map_one' := by simp
  map_mul' g h := by
    have h3 := P.inv_comm h _ (P.ep_inv_ep_mul_eq_one g)
    rw [map_mul, mul_inv_rev]
    calc (P.ep h)⁻¹ * (P.ep g)⁻¹ * (g * h) = ((P.ep h)⁻¹ * ((P.ep g)⁻¹ * g)) * h := by group
      _ = (P.ep g)⁻¹ * g * ((P.ep h)⁻¹ * h) := by rw [h3]; group

theorem Prj.cpl_eq_inv_ep_mul (g : 𝒢) : P.complementaryProjection g = (P.ep g)⁻¹ * g := rfl

theorem Prj.ep_cpl_eq_one (g : 𝒢) : P.ep (P.complementaryProjection g) = 1 := P.ep_inv_ep_mul_eq_one g

theorem Prj.cpl_idempotent (g : 𝒢) : P.complementaryProjection (P.complementaryProjection g) = P.complementaryProjection g := by
  rw [Prj.cpl_eq_inv_ep_mul P (P.complementaryProjection g), P.ep_cpl_eq_one, inv_one, one_mul]

theorem Prj.ep_mul_cpl_eq_self (g : 𝒢) : P.ep g * P.complementaryProjection g = g := by
  rw [Prj.cpl_eq_inv_ep_mul, mul_inv_cancel_left]

theorem Prj.ep_mul_cpl_comm (k g : 𝒢) : P.ep k * P.complementaryProjection g = P.complementaryProjection g * P.ep k := P.comm k _ (P.ep_cpl_eq_one g)

theorem Prj.cpl_mul_ep_eq_self (g : 𝒢) : P.complementaryProjection g * P.ep g = g := by
  rw [← P.ep_mul_cpl_comm, P.ep_mul_cpl_eq_self]

variable (Λ : Type) [CommRing Λ]

abbrev Prj.piA : MonoidAlgebra Λ 𝒢 →ₐ[Λ] MonoidAlgebra Λ 𝒢 := MonoidAlgebra.mapDomainAlgHom Λ Λ P.complementaryProjection

variable {Λ}

theorem Prj.complementaryProjectionAlg_single (g : 𝒢) (c : Λ) : P.piA Λ (MonoidAlgebra.single g c) = MonoidAlgebra.single (P.complementaryProjection g) c := by
  simp [Prj.piA, MonoidAlgebra.mapDomain_single]

theorem triv_gen (K : Subgroup 𝒢) (k : K) :
    MonoidAlgebra.single k.1 (1 : Λ) - MonoidAlgebra.single 1 (((Level.triv Λ K).χ k : Λˣ) : Λ) =
      MonoidAlgebra.single k.1 (1 : Λ) - 1 := by
  simp only [Level.triv, MonoidAlgebra.one_def]; rfl

theorem gen_mem {K : Subgroup 𝒢} {k : 𝒢} (hk : k ∈ K) :
    MonoidAlgebra.single k (1 : Λ) - 1 ∈ (Level.triv Λ K).ideal := by
  rw [← triv_gen K ⟨k, hk⟩]; exact Ideal.subset_span ⟨⟨k, hk⟩, rfl⟩

end GroupProjectionGenerators
end AutomorphicCohomology
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace ProjectionHeckeAction
open ArithmeticGroupCohomology GroupProjectionGenerators

variable {𝒢 Λ : Type} [Group 𝒢] [CommRing Λ] (P : Prj 𝒢) {K' K : Subgroup 𝒢}

theorem map_ideal (hK' : ∀ k ∈ K', P.complementaryProjection k ∈ K) {x : MonoidAlgebra Λ 𝒢} (hx : x ∈ (Level.triv Λ K').ideal) :
    P.piA Λ x ∈ (Level.triv Λ K).ideal := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    have h1 : (((Level.triv Λ K').χ k : Λˣ) : Λ) = 1 := rfl
    simp only [h1, ← MonoidAlgebra.one_def]
    rw [map_sub, map_one, P.complementaryProjectionAlg_single]
    exact gen_mem (hK' k.1 k.2)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hx

theorem single_sub_mem {g : 𝒢} (hg : P.ep g ∈ K) (c : Λ) :
    MonoidAlgebra.single g c - P.piA Λ (MonoidAlgebra.single g c) ∈ (Level.triv Λ K).ideal := by
  have h : MonoidAlgebra.single g c - P.piA Λ (MonoidAlgebra.single g c) =
      MonoidAlgebra.single (P.complementaryProjection g) c * (MonoidAlgebra.single (P.ep g) (1 : Λ) - 1) := by
    rw [P.complementaryProjectionAlg_single, mul_sub, mul_one, MonoidAlgebra.single_mul_single, P.cpl_mul_ep_eq_self, mul_one]
  rw [h]; exact Ideal.mul_mem_left _ _ (gen_mem hg)

theorem sub_map_mem (x : MonoidAlgebra Λ 𝒢) (hx : ∀ g ∈ x.coeff.support, P.ep g ∈ K) :
    x - P.piA Λ x ∈ (Level.triv Λ K).ideal := by
  have h := MonoidAlgebra.sum_coeff_single x
  rw [Finsupp.sum] at h
  rw [← h, map_sum, ← Finset.sum_sub_distrib]
  exact Ideal.sum_mem _ fun g hg => single_sub_mem P (hx g hg) _

theorem single_commute_complementaryProjectionAlg (k : 𝒢) (z : MonoidAlgebra Λ 𝒢) :
    MonoidAlgebra.single (P.ep k) (1 : Λ) * P.piA Λ z = P.piA Λ z * MonoidAlgebra.single (P.ep k) (1 : Λ) := by
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, mul_add, add_mul, hx, hy]
  | single g c => rw [P.complementaryProjectionAlg_single, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, P.ep_mul_cpl_comm,
      one_mul, mul_one]

theorem complementaryProjectionAlg_mem_hecke (hK' : ∀ k ∈ K', P.complementaryProjection k ∈ K) (hK : ∀ k ∈ K, P.complementaryProjection k ∈ K') (heK : ∀ k ∈ K, P.ep k ∈ K)
    {z : MonoidAlgebra Λ 𝒢} (hz : z ∈ (Level.triv Λ K').hecke) : P.piA Λ z ∈ (Level.triv Λ K).hecke := by
  show ∀ x ∈ (Level.triv Λ K).ideal, x * P.piA Λ z ∈ (Level.triv Λ K).ideal
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    have h1 : (((Level.triv Λ K).χ k : Λˣ) : Λ) = 1 := rfl
    simp only [h1, ← MonoidAlgebra.one_def]
    have e1 : (MonoidAlgebra.single k.1 (1 : Λ) - 1) * P.piA Λ z =
        MonoidAlgebra.single (P.ep k.1) 1 * ((MonoidAlgebra.single (P.complementaryProjection k.1) (1 : Λ) - 1) * P.piA Λ z) +
          P.piA Λ z * (MonoidAlgebra.single (P.ep k.1) (1 : Λ) - 1) := by
      have e2 : MonoidAlgebra.single k.1 (1 : Λ) =
          MonoidAlgebra.single (P.ep k.1) 1 * MonoidAlgebra.single (P.complementaryProjection k.1) (1 : Λ) := by
        rw [MonoidAlgebra.single_mul_single, P.ep_mul_cpl_eq_self, mul_one]
      rw [e2]
      have hc := single_commute_complementaryProjectionAlg P k.1 z
      simp only [sub_mul, mul_sub, mul_assoc, mul_one, one_mul, hc]
      abel
    have e3 : (MonoidAlgebra.single (P.complementaryProjection k.1) (1 : Λ) - 1) * P.piA Λ z =
        P.piA Λ ((MonoidAlgebra.single (P.complementaryProjection k.1) (1 : Λ) - 1) * z) := by
      rw [map_mul, map_sub, map_one, P.complementaryProjectionAlg_single, P.cpl_idempotent]
    rw [e1, e3]
    refine add_mem (Ideal.mul_mem_left _ _ (map_ideal P hK' (hz _ (gen_mem (hK k.1 k.2))))) ?_
    exact Ideal.mul_mem_left _ _ (gen_mem (heK k.1 k.2))
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul r x _ hx => rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ _ hx

def act (hK' : ∀ k ∈ K', P.complementaryProjection k ∈ K) (hK : ∀ k ∈ K, P.complementaryProjection k ∈ K') (heK : ∀ k ∈ K, P.ep k ∈ K)
    {T : Type} [CommRing T] [Algebra Λ T] (a : (Level.triv Λ K').Act T) : (Level.triv Λ K).Act T where
  op t := P.piA Λ (a.op t)
  mem t := complementaryProjectionAlg_mem_hecke P hK' hK heK (a.mem t)
  add s t := by rw [← map_add, ← map_sub]; exact map_ideal P hK' (a.add s t)
  mul s t := by rw [← map_mul, ← map_sub]; exact map_ideal P hK' (a.mul s t)
  alg s := by have := map_ideal P hK' (a.alg s); rwa [map_sub, AlgHom.commutes] at this

theorem act_op (hK' : ∀ k ∈ K', P.complementaryProjection k ∈ K) (hK : ∀ k ∈ K, P.complementaryProjection k ∈ K') (heK : ∀ k ∈ K, P.ep k ∈ K)
    {T : Type} [CommRing T] [Algebra Λ T] (a : (Level.triv Λ K').Act T) (t : T) :
    (act P hK' hK heK a).op t = P.piA Λ (a.op t) := rfl

end ProjectionHeckeAction
end AutomorphicCohomology
end
end
section
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace ProjectionIdealSupport
open ArithmeticGroupCohomology GroupProjectionGenerators

variable {𝒢 Λ : Type} [Group 𝒢] [CommRing Λ] (P : Prj 𝒢)

theorem ideal_mono {K' K : Subgroup 𝒢} (h : K' ≤ K) {x : MonoidAlgebra Λ 𝒢} (hx : x ∈ (Level.triv Λ K').ideal) :
    x ∈ (Level.triv Λ K).ideal := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    have h1 : (((Level.triv Λ K').χ k : Λˣ) : Λ) = 1 := rfl
    simp only [h1, ← MonoidAlgebra.one_def]
    exact gen_mem (h k.2)
  | zero => simp
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul r x _ hx => rw [smul_eq_mul]; exact Ideal.mul_mem_left _ _ hx

theorem projection_eq_one_of_mem_support (x : MonoidAlgebra Λ 𝒢) : ∀ g ∈ (P.piA Λ x).coeff.support, P.ep g = 1 := by
  intro g hg
  have : g ∈ x.coeff.support.image P.complementaryProjection := Finsupp.mapDomain_support (f := P.complementaryProjection) (s := x.coeff) hg
  obtain ⟨h, -, rfl⟩ := Finset.mem_image.1 this
  exact P.ep_cpl_eq_one h

end ProjectionIdealSupport
end AutomorphicCohomology
end
end
