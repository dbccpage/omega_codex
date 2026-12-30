import Mathlib
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RegularElements.KroneckerPowers
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RegularElements.LocalMatrixRepresentations
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RegularElements.CyclotomicCharacterOpenImage
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.SphericityStatement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.WittIdempotents
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriCongruence.Statement
section

open Matrix Filter Topology
set_option linter.unusedSectionVars false

namespace EichlerShimuraIwahori.GelfandPowerBound
noncomputable section

theorem entry_le_op {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    ‖A i j‖ ≤ @Norm.norm _ (Matrix.linftyOpNormedRing (α := ℂ) (n := Fin N)).toNorm A := by
  letI : NormedRing (Matrix (Fin N) (Fin N) ℂ) := Matrix.linftyOpNormedRing
  rw [Matrix.linfty_opNorm_def]
  have h1 : ‖A i j‖₊ ≤ ∑ j, ‖A i j‖₊ := Finset.single_le_sum (f := fun j => ‖A i j‖₊) (fun _ _ => by positivity)
    (Finset.mem_univ j)
  have h2 : ∑ j, ‖A i j‖₊ ≤ Finset.univ.sup fun i => ∑ j, ‖A i j‖₊ :=
    Finset.le_sup (f := fun i => ∑ j, ‖A i j‖₊) (Finset.mem_univ i)
  exact_mod_cast h1.trans h2

theorem gelfand_bd {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) {c : ℝ} (hc : 0 < c)
    (h : ∀ x, M.charpoly.IsRoot x → ‖x‖ ≤ c) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ k : ℕ, ∀ i j, ‖(M ^ k) i j‖ ≤ C * (c * Real.exp ε) ^ k := by
  let _ : NormedRing (Matrix (Fin N) (Fin N) ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix (Fin N) (Fin N) ℂ) := Matrix.linftyOpNormedAlgebra
  have hs : spectralRadius ℂ M ≤ ENNReal.ofReal c := by
    refine (spectralRadius_eq_of_unital (𝕜 := ℂ) M).trans_le (iSup₂_le fun x hx => ?_)
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly] at hx
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm]
    exact ENNReal.ofReal_le_ofReal (h x hx)
  have e1 : 1 < Real.exp ε := by have := Real.add_one_lt_exp hε.ne'; linarith
  have hb : c < c * Real.exp ε := lt_mul_right hc e1
  have hl : spectralRadius ℂ M < ENNReal.ofReal (c * Real.exp ε) :=
    hs.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (hc.trans hb)).2 hb)
  have ev := (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius M).eventually (gt_mem_nhds hl)
  obtain ⟨K0, hK0⟩ := eventually_atTop.1 ev
  set b := c * Real.exp ε
  have b0 : 0 < b := hc.trans hb
  have big : ∀ k ≥ max K0 1, ‖M ^ k‖ ≤ b ^ k := fun k hk => by
    have e := hK0 k (le_of_max_le_left hk)
    have k1 : 1 ≤ k := le_of_max_le_right hk
    rw [ENNReal.ofReal_lt_ofReal_iff b0] at e
    have e2 : (‖M ^ k‖ ^ (1 / k : ℝ)) ^ k ≤ b ^ k := pow_le_pow_left₀ (by positivity) e.le k
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel (by positivity),
      Real.rpow_one] at e2
  refine ⟨(Finset.range (max K0 1)).sup' (by simp) (fun k => ‖M ^ k‖ / b ^ k) ⊔ 1, fun k i j => ?_⟩
  refine (entry_le_op _ i j).trans ?_
  by_cases hk : k < max K0 1
  · have := Finset.le_sup' (fun k => ‖M ^ k‖ / b ^ k) (Finset.mem_range.2 hk)
    have h3 : ‖M ^ k‖ / b ^ k ≤ _ ⊔ 1 := this.trans le_sup_left
    rwa [div_le_iff₀ (by positivity)] at h3
  · push Not at hk
    exact (big k hk).trans (le_mul_of_one_le_left (by positivity) le_sup_right)

end
end EichlerShimuraIwahori.GelfandPowerBound
end
section

open Matrix
set_option linter.unusedSectionVars false

namespace EichlerShimuraIwahori.MatrixPowerGrowth
open EichlerShimuraIwahori.TupleKroneckerPowers EichlerShimuraIwahori.GelfandPowerBound
noncomputable section
variable {F : Type} [Field F] (io : F →+* ℂ) {G : Type} [Group G]

def Grz {κ : Type} (f : G → Matrix κ κ F) (g : G) (c : ℝ) : Prop :=
  ∀ ε > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℤ, ∀ i j, ‖io (f (g ^ k) i j)‖ ≤ C * c ^ k * Real.exp (ε * |(k : ℝ)|)

variable {io}

theorem zpowGrowth_congr {κ : Type} {f f' : G → Matrix κ κ F} {g : G} {c : ℝ} (h : Grz io f g c)
    (e : ∀ k : ℤ, f (g ^ k) = f' (g ^ k)) : Grz io f' g c := fun ε hε => by
  obtain ⟨C, C0, hC⟩ := h ε hε
  exact ⟨C, C0, fun k i j => e k ▸ hC k i j⟩

theorem zpowGrowth_kronecker {κ κ' : Type} {f : G → Matrix κ κ F} {f' : G → Matrix κ' κ' F} {g : G} {c c' : ℝ}
    (hc : 0 < c) (hc' : 0 < c') (h : Grz io f g c) (h' : Grz io f' g c') :
    Grz io (fun x => kroneckerMap (· * ·) (f x) (f' x)) g (c * c') := fun ε hε => by
  obtain ⟨C, C0, hC⟩ := h (ε / 2) (by positivity)
  obtain ⟨C', C0', hC'⟩ := h' (ε / 2) (by positivity)
  refine ⟨C * C', mul_nonneg C0 C0', fun k i j => ?_⟩
  dsimp only
  rw [kroneckerMap_apply, map_mul, norm_mul]
  refine (mul_le_mul (hC k i.1 j.1) (hC' k i.2 j.2) (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
  rw [mul_zpow, show ε * |(k : ℝ)| = ε / 2 * |(k : ℝ)| + ε / 2 * |(k : ℝ)| by ring, Real.exp_add]
  ring

theorem grz_kroneckerPow {κ : Type} [Fintype κ] [DecidableEq κ] {f : G → Matrix κ κ F} {g : G} {c : ℝ} (hc : 0 < c)
    (h : Grz io f g c) (d : ℕ) : Grz io (fun x => tupleKroneckerPower d (f x)) g (c ^ d) := fun ε hε => by
  obtain ⟨C, C0, hC⟩ := h (ε / (d + 1)) (by positivity)
  refine ⟨C ^ d, pow_nonneg C0 d, fun k i j => ?_⟩
  dsimp only
  rw [tupleKroneckerPower_apply, map_prod, norm_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun t _ => hC k (i t) (j t)).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have e1 : (c ^ k) ^ d = (c ^ d) ^ k := by
    rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast]
  have e2 : Real.exp (ε / (d + 1) * |(k : ℝ)|) ^ d = Real.exp (d * (ε / (d + 1) * |(k : ℝ)|)) := by
    rw [← Real.exp_nat_mul]
  rw [mul_pow, mul_pow, e1, e2]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have h3 : (d : ℝ) * (ε / (d + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  calc (d : ℝ) * (ε / (d + 1) * |(k : ℝ)|) = ((d : ℝ) * (ε / (d + 1))) * |(k : ℝ)| := by ring
    _ ≤ ε * |(k : ℝ)| := mul_le_mul_of_nonneg_right h3 (abs_nonneg _)

theorem zpowGrowth_inv {κ : Type} {f : G → Matrix κ κ F} {g : G} {c : ℝ} (h : Grz io f g c) :
    Grz io (fun x => f x⁻¹) g c⁻¹ := fun ε hε => by
  obtain ⟨C, C0, hC⟩ := h ε hε
  refine ⟨C, C0, fun k i j => ?_⟩
  dsimp only
  rw [_root_.inv_zpow]
  simpa only [_root_.zpow_neg, Int.cast_neg, abs_neg] using hC (-k) i j

theorem zpowGrowth_transpose {κ : Type} {f : G → Matrix κ κ F} {g : G} {c : ℝ} (h : Grz io f g c) :
    Grz io (fun x => (f x)ᵀ) g c := fun ε hε => by
  obtain ⟨C, C0, hC⟩ := h ε hε
  exact ⟨C, C0, fun k i j => hC k j i⟩

theorem powerGrowth_one {κ : Type} [DecidableEq κ] (g : G) : Grz io (fun _ => (1 : Matrix κ κ F)) g 1 := fun ε hε =>
  ⟨1, zero_le_one, fun k i j => by
    dsimp only
    rw [_root_.one_zpow, mul_one, one_mul, one_apply]
    split_ifs <;> simp [Real.one_le_exp (by positivity : 0 ≤ ε * |(k : ℝ)|), (Real.exp_pos _).le]⟩

theorem zpowGrowth_of_mul_mul {κ κ' : Type} [Fintype κ] [Fintype κ'] {f : G → Matrix κ κ F} {f' : G → Matrix κ' κ' F} {g : G} {c : ℝ}
    (hc : 0 < c) (h : Grz io f g c) (L : Matrix κ' κ F) (R : Matrix κ κ' F) (e : ∀ k : ℤ, f' (g ^ k) = L * f (g ^ k) * R) :
    Grz io f' g c := fun ε hε => by
  obtain ⟨C, C0, hC⟩ := h ε hε
  set S : ℝ := ∑ i, ∑ a, ∑ b, ∑ j, ‖io (L i a)‖ * ‖io (R b j)‖
  have S0 : 0 ≤ S := by positivity
  refine ⟨S * C, mul_nonneg S0 C0, fun k i j => ?_⟩
  rw [e k]
  simp only [mul_apply, Finset.sum_mul, map_sum, map_mul]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun b _ => (norm_sum_le _ _)).trans ?_)
  rw [Finset.sum_comm]
  have hb : ∀ a b, ‖io (L i a) * io (f (g ^ k) a b) * io (R b j)‖ ≤
      ‖io (L i a)‖ * ‖io (R b j)‖ * (C * c ^ k * Real.exp (ε * |(k : ℝ)|)) := fun a b => by
    rw [norm_mul, norm_mul, mul_right_comm]
    exact mul_le_mul_of_nonneg_left (hC k a b) (by positivity)
  refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hb a b).trans ?_
  simp only [← Finset.sum_mul]
  have hS : ∑ a, ∑ b, ‖io (L i a)‖ * ‖io (R b j)‖ ≤ S := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ a, ∑ b, ∑ j, ‖io (L i a)‖ * ‖io (R b j)‖)
      (fun _ _ => by positivity) (Finset.mem_univ i))
    exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
      Finset.single_le_sum (f := fun j => ‖io (L i a)‖ * ‖io (R b j)‖) (fun _ _ => by positivity) (Finset.mem_univ j)
  have hp : 0 ≤ C * c ^ k * Real.exp (ε * |(k : ℝ)|) := by positivity
  calc (∑ a, ∑ b, ‖io (L i a)‖ * ‖io (R b j)‖) * (C * c ^ k * Real.exp (ε * |(k : ℝ)|))
      ≤ S * (C * c ^ k * Real.exp (ε * |(k : ℝ)|)) := mul_le_mul_of_nonneg_right hS hp
    _ = S * C * c ^ k * Real.exp (ε * |(k : ℝ)|) := by ring

end
end EichlerShimuraIwahori.MatrixPowerGrowth
end
section

open Matrix
set_option linter.unusedSectionVars false

namespace EichlerShimuraIwahori.EigenvalueNormOne
open EichlerShimuraIwahori.TupleKroneckerPowers EichlerShimuraIwahori.GelfandPowerBound EichlerShimuraIwahori.MatrixPowerGrowth
noncomputable section

theorem root_iff {K : Type} [Field K] {N : ℕ} (M : Matrix (Fin N) (Fin N) K) (y : K) :
    M.charpoly.IsRoot y ↔ ∃ v ≠ 0, M *ᵥ v = y • v := by
  rw [Polynomial.IsRoot, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun v => and_congr_right fun _ => ?_
  rw [sub_mulVec, sub_eq_zero, scalar_apply, ← smul_one_eq_diagonal, smul_mulVec, one_mulVec, eq_comm]

theorem root_inv {K : Type} [Field K] {N : ℕ} {M M' : Matrix (Fin N) (Fin N) K} (h : M * M' = 1) {y : K}
    (hy : M'.charpoly.IsRoot y) : y ≠ 0 ∧ M.charpoly.IsRoot y⁻¹ := by
  obtain ⟨v, v0, hv⟩ := (root_iff M' y).1 hy
  have e : v = y • (M *ᵥ v) := by
    conv_lhs => rw [← one_mulVec v, ← h, ← mulVec_mulVec, hv, mulVec_smul]
  have y0 : y ≠ 0 := by rintro rfl; rw [zero_smul] at e; exact v0 e
  refine ⟨y0, (root_iff M _).2 ⟨v, v0, ?_⟩⟩
  conv_rhs => rw [e, smul_smul, inv_mul_cancel₀ y0, one_smul]

variable {F : Type} [Field F] {io : F →+* ℂ} {G : Type} [Group G]

theorem zpowGrowth_of_norm_eigenvalues {n : ℕ} (ρ : G → Matrix (Fin n) (Fin n) F) (g : G) {c0 : ℝ} (hc0 : 0 < c0)
    (hpos : ∀ k : ℕ, ρ (g ^ k) = ρ g ^ k) (hneg : ∀ k : ℕ, ρ (g⁻¹ ^ k) = ρ g⁻¹ ^ k) (hi : ρ g * ρ g⁻¹ = 1)
    (hr : ∀ x, ((ρ g).map io).charpoly.IsRoot x → ‖x‖ = c0) : Grz io ρ g c0 := fun ε hε => by
  set M := (ρ g).map io
  set M' := (ρ g⁻¹).map io
  have hM : M * M' = 1 := by rw [← Matrix.map_mul, hi, Matrix.map_one _ (map_zero io) (map_one io)]
  obtain ⟨C1, h1⟩ := gelfand_bd M hc0 (fun x hx => (hr x hx).le) hε
  obtain ⟨C2, h2⟩ := gelfand_bd M' (inv_pos.2 hc0) (fun y hy => by
    obtain ⟨y0, hy'⟩ := root_inv hM hy
    have := hr _ hy'
    rw [norm_inv] at this
    rw [← this, inv_inv]) hε
  refine ⟨max (max C1 C2) 0, le_max_right _ _, fun k i j => ?_⟩
  cases k with
  | ofNat m =>
    have := h1 m i j
    rw [Int.ofNat_eq_natCast, zpow_natCast, hpos m, ← Matrix.map_apply (f := io), Matrix.map_pow] at *
    refine this.trans ?_
    rw [mul_pow, ← Real.exp_nat_mul, ← mul_assoc, zpow_natCast, Int.cast_natCast, abs_of_nonneg (by positivity),
      mul_comm (m : ℝ) ε]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _))
      (by positivity)) (by positivity)
  | negSucc m =>
    have := h2 (m + 1) i j
    rw [zpow_negSucc, ← inv_pow, hneg (m + 1), ← Matrix.map_apply (f := io), Matrix.map_pow]
    refine this.trans ?_
    rw [mul_pow, ← Real.exp_nat_mul, ← mul_assoc, zpow_negSucc, inv_pow, Int.cast_negSucc, abs_neg,
      abs_of_nonneg (by positivity), mul_comm _ ε]
    push_cast
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ((le_max_right C1 C2).trans (le_max_left _ _))
      (by positivity)) (by positivity)

theorem unbdd {s a B ε : ℝ} (hs : 1 < s) (ha : 0 < a) (hε : ε = Real.log s / 2)
    (h : ∀ m : ℕ, s ^ m * a ≤ B * Real.exp (ε * m)) : False := by
  have hl : 0 < Real.log s := Real.log_pos hs
  have e0 : 0 < ε := by rw [hε]; positivity
  have hsm : ∀ m : ℕ, s ^ m = Real.exp (ε * m) * Real.exp (ε * m) := fun m => by
    rw [← Real.exp_add, ← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith), hε]; congr 1; ring
  obtain ⟨m, hm⟩ := exists_nat_gt (B / (a * ε))
  have h1 := h m
  rw [hsm] at h1
  have hE := Real.add_one_le_exp (ε * m)
  have p := Real.exp_pos (ε * m)
  have h2 : Real.exp (ε * m) * a ≤ B := by
    by_contra c
    push Not at c
    have := mul_lt_mul_of_pos_left c p
    nlinarith
  rw [div_lt_iff₀ (by positivity)] at hm
  nlinarith

theorem norm_eig {κ : Type} [Fintype κ] {f : G → Matrix κ κ F} {g : G} (h : Grz io f g 1) {v : κ → F}
    (hv : v ≠ 0) {x : F} (x0 : x ≠ 0) (hx : ∀ k : ℤ, f (g ^ k) *ᵥ v = x ^ k • v) : ‖io x‖ = 1 := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra c; push Not at c; exact hv (funext c)
  set a := ‖io (v i)‖
  have ha : 0 < a := norm_pos_iff.2 ((map_ne_zero io).2 hi)
  set V := ∑ j, ‖io (v j)‖
  have key : ∀ ε > 0, ∃ B, ∀ k : ℤ, ‖io x‖ ^ k * a ≤ B * Real.exp (ε * |(k : ℝ)|) := fun ε hε => by
    obtain ⟨C, C0, hC⟩ := h ε hε
    refine ⟨C * V, fun k => ?_⟩
    have e := congrFun (hx k) i
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at e
    have e2 : ‖io x‖ ^ k * a = ‖io (∑ j, f (g ^ k) i j * v j)‖ := by
      rw [e, map_mul, norm_mul, map_zpow₀, norm_zpow]
    rw [e2, map_sum]
    refine (norm_sum_le _ _).trans ?_
    have : ∀ j, ‖io (f (g ^ k) i j * v j)‖ ≤ C * Real.exp (ε * |(k : ℝ)|) * ‖io (v j)‖ := fun j => by
      rw [map_mul, norm_mul]
      have := hC k i j
      rw [_root_.one_zpow, mul_one] at this
      exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
    refine (Finset.sum_le_sum fun j _ => this j).trans (le_of_eq ?_)
    rw [← Finset.mul_sum]; ring
  set t := ‖io x‖
  have t0 : 0 < t := norm_pos_iff.2 ((map_ne_zero io).2 x0)
  rcases lt_trichotomy t 1 with ht | ht | ht
  · exfalso
    have hs : 1 < t⁻¹ := one_lt_inv₀ t0 |>.2 ht
    obtain ⟨B, hB⟩ := key (Real.log t⁻¹ / 2) (by have := Real.log_pos hs; positivity)
    refine unbdd (B := B) hs ha rfl fun m => ?_
    have := hB (-(m : ℤ))
    rwa [_root_.zpow_neg, zpow_natCast, ← inv_pow, Int.cast_neg, Int.cast_natCast, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg _)] at this
  · exact ht
  · exfalso
    obtain ⟨B, hB⟩ := key (Real.log t / 2) (by have := Real.log_pos ht; positivity)
    refine unbdd (B := B) ht ha rfl fun m => ?_
    have := hB (m : ℤ)
    rwa [zpow_natCast, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)] at this

end
end EichlerShimuraIwahori.EigenvalueNormOne
end
section

open Matrix CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge
set_option linter.unusedSectionVars false

namespace EichlerShimuraIwahori.GrowthRateReindex
open EichlerShimuraIwahori.TupleKroneckerPowers EichlerShimuraIwahori.VectorizedLeftMultiplication EichlerShimuraIwahori.StableSpanScalarAction EichlerShimuraIwahori.KroneckerScalarCriterion EichlerShimuraIwahori.MatrixPowerGrowth EichlerShimuraIwahori.EigenvalueNormOne EichlerShimuraIwahori.NonSeparableElementsSpan EichlerShimuraIwahori.MatrixFunctionToGL EichlerShimuraIwahori.LocalOpenSubgroupContinuity
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k K : Fld} {r : Rep n (Ol p)}

theorem zpowGrowth_reindex {F : Type} [Field F] {io : F →+* ℂ} {G' : Type} [Group G'] {κ κ' : Type} (e : κ ≃ κ')
    {f : G' → Matrix κ κ F} {g : G'} {c : ℝ} (h : Grz io f g c) : Grz io (fun x => reindex e e (f x)) g c := fun ε hε => by
  obtain ⟨C, C0, hC⟩ := h ε hε
  exact ⟨C, C0, fun k i j => hC k (e.symm i) (e.symm j)⟩

theorem zpowGrowth_of_rate_eq {F : Type} [Field F] {io : F →+* ℂ} {G' : Type} [Group G'] {κ : Type}
    {f : G' → Matrix κ κ F} {g : G'} {c c' : ℝ} (h : Grz io f g c) (e : c = c') : Grz io f g c' := e ▸ h

theorem powerGrowth_of_eigenvalue_norm_eq (ι : Ql p ≃+* ℂ) (hr : IsRep (Gal k) r) (hn : n ≠ 0) {φ : G} (hφ : φ ∈ GaloisIntersection k K)
    (hpur : ∀ x y, (rho r φ).charpoly.IsRoot x → (rho r φ).charpoly.IsRoot y → ‖ι x‖ = ‖ι y‖) :
    Grz ι.toRingHom (fun g => reindex (Fintype.equivFin _) (Fintype.equivFin _) (ConjugationKroneckerRep (GaloisIntersection k K) (CyclotomicKernelSubgroup₂ p k K) (Tm r) g)) φ 1 := by
  have hφk : φ ∈ Gal k := hφ.1
  obtain ⟨x0, hx0⟩ := IsAlgClosed.exists_root (rho r φ).charpoly (by
    rw [Matrix.charpoly_degree_eq_dim, Fintype.card_fin]; exact_mod_cast hn)
  have hxZeroNe : x0 ≠ 0 := by
    rintro rfl
    obtain ⟨v, v0, hv⟩ := (root_iff _ _).1 hx0
    apply v0
    rw [zero_smul] at hv
    rw [← one_mulVec v, ← rho_inv' hr hφk, ← mulVec_mulVec, hv, mulVec_zero]
  set c0 := ‖ι x0‖
  have hcZeroPos : 0 < c0 := norm_pos_iff.2 ((map_ne_zero ι).2 hxZeroNe)
  have hroots : ∀ x, ((rho r φ).map ι.toRingHom).charpoly.IsRoot x → ‖x‖ = c0 := fun x hx => by
    rw [Matrix.charpoly_map] at hx
    have h2 : ((rho r φ).charpoly.map ι.toRingHom).eval (ι.toRingHom (ι.symm x)) = 0 := by
      simpa using hx
    rw [Polynomial.eval_map_apply] at h2
    have h3 : (rho r φ).charpoly.IsRoot (ι.symm x) := by
      have := congrArg ι.symm h2; simpa using this
    have := hpur _ _ h3 hx0
    simpa using this
  have base : Grz ι.toRingHom (rho r) φ c0 := zpowGrowth_of_norm_eigenvalues (rho r) φ hcZeroPos
    (fun m => by simp only [rho, hr.1.gen.pow hφk, Units.val_pow_eq_pow_val])
    (fun m => by simp only [rho, hr.1.gen.pow ((Gal k).inv_mem hφk), Units.val_pow_eq_pow_val])
    (rho_inv hr hφk) hroots
  have g1 := zpowGrowth_of_rate_eq (zpowGrowth_kronecker hcZeroPos (inv_pos.2 hcZeroPos) base (zpowGrowth_transpose (zpowGrowth_inv base)))
    (mul_inv_cancel₀ hcZeroPos.ne')
  have g2 := zpowGrowth_of_rate_eq (grz_kroneckerPow one_pos g1 (dd n)) (one_pow _)
  have g3 := zpowGrowth_of_rate_eq (zpowGrowth_kronecker one_pos one_pos g2 (powerGrowth_one (κ := Fin (dd n) → Fin n × Fin n) φ)) (mul_one 1)
  have g4 := zpowGrowth_of_rate_eq (grz_kroneckerPow one_pos g3 (dA (CyclotomicKernelSubgroup₂ p k K) (Tm r))) (one_pow _)
  obtain ⟨L, hL⟩ := exists_left_inverse_basis_matrix (GaloisIntersection k K) (CyclotomicKernelSubgroup₂ p k K) (Tm r)
  have g5 : Grz ι.toRingHom (tau (GaloisIntersection k K) (CyclotomicKernelSubgroup₂ p k K) (Tm r)) φ 1 :=
    zpowGrowth_of_mul_mul one_pos g4 L (BasisColumnMatrix₂ (GaloisIntersection k K) (CyclotomicKernelSubgroup₂ p k K) (Tm r)) fun m => tau_eq hr hL ((GaloisIntersection k K).zpow_mem hφ m)
  have g6 := zpowGrowth_of_rate_eq (zpowGrowth_kronecker one_pos (inv_pos.2 one_pos) g5 (zpowGrowth_transpose (zpowGrowth_inv g5))) (show (1 : ℝ) * 1⁻¹ = 1 by norm_num)
  exact zpowGrowth_reindex _ g6

end
end EichlerShimuraIwahori.GrowthRateReindex
end
section

open Matrix CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge PadicHodge.W PadicHodge.G
set_option linter.unusedSectionVars false

namespace EichlerShimuraIwahori.CyclotomicWeightsZero
open EichlerShimuraIwahori.MatrixPowerGrowth EichlerShimuraIwahori.EigenvalueNormOne EichlerShimuraIwahori.CyclotomicCharacterOpen EichlerShimuraIwahori.FrobeniusElementExistence EichlerShimuraIwahori.NonSeparableElementsSpan EichlerShimuraIwahori.LocalOpenSubgroupContinuity
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem cyclotomic_eq_twistedEmbedding (δ u : Γ p) : eC u = cI δ (epsL u : Qp p) := by
  have : (δ⁻¹ : Γ p) (epsL u : Qp p) = epsL u := by rw [cyclotomicCharacter_val_eq_algebraMap, galois_apply_algebraMap_padicInt]
  simp only [cI, RingHom.comp_apply, AlgEquiv.toRingEquiv_eq_coe, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, AlgEquiv.coe_ringEquiv, this, eC]
  rfl

theorem pow_apply {N : ℕ} {f : G → Matrix (Fin N) (Fin N) (Qp p)} {Gs : Subgroup G}
    (hm : ∀ a ∈ Gs, ∀ b ∈ Gs, f (a * b) = f a * f b) (h1 : f 1 = 1) {φ : G} (hφ : φ ∈ Gs) :
    ∀ m : ℕ, f (φ ^ m) = f φ ^ m
  | 0 => by simp [h1]
  | m + 1 => by rw [pow_succ, hm _ (Gs.pow_mem hφ m) _ hφ, pow_apply hm h1 hφ m, pow_succ]

theorem zpow_eig {N : ℕ} {f : G → Matrix (Fin N) (Fin N) (Qp p)} {Gs : Subgroup G}
    (hm : ∀ a ∈ Gs, ∀ b ∈ Gs, f (a * b) = f a * f b) (h1 : f 1 = 1) {φ : G} (hφ : φ ∈ Gs) {x : Qp p} (x0 : x ≠ 0)
    {v : Fin N → Qp p} (hv : f φ *ᵥ v = x • v) : ∀ m : ℤ, f (φ ^ m) *ᵥ v = x ^ m • v := by
  have hi : f φ⁻¹ *ᵥ v = x⁻¹ • v := by
    have e : f φ⁻¹ * f φ = 1 := by rw [← hm _ (Gs.inv_mem hφ) _ hφ, inv_mul_cancel, h1]
    have := congrArg (f φ⁻¹ *ᵥ ·) hv
    simp only [mulVec_mulVec, e, one_mulVec, mulVec_smul] at this
    conv_rhs => rw [this]
    rw [smul_smul, inv_mul_cancel₀ x0, one_smul]
  have hp : ∀ (y : G) (hy : y ∈ Gs) (c : Qp p), f y *ᵥ v = c • v → ∀ m : ℕ, f (y ^ m) *ᵥ v = c ^ m • v := by
    intro y hy c hc m
    rw [pow_apply hm h1 hy m]
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ← mulVec_mulVec, hc, mulVec_smul, ih, smul_smul, pow_succ, mul_comm]
  intro m
  cases m with
  | ofNat m => simpa using hp φ hφ x hv m
  | negSucc m =>
    rw [zpow_negSucc, zpow_negSucc, ← inv_pow, ← inv_pow]
    exact hp _ (Gs.inv_mem hφ) _ hi (m + 1)

theorem diag_single {N : ℕ} (d : Fin N → ℂ_[p]) (l : Fin N) :
    diagonal d *ᵥ Pi.single l 1 = d l • Pi.single l 1 := by
  ext i
  rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  by_cases h : i = l
  · subst h; simp
  · simp [Pi.single_apply, h]

theorem weights_zero {k K : Fld} [NumberField k] [FiniteDimensional ℚ K] {N : ℕ} (f : G → Matrix (Fin N) (Fin N) (Qp p))
    (hm : ∀ a ∈ GaloisIntersection k K, ∀ b ∈ GaloisIntersection k K, f (a * b) = f a * f b) (h1 : f 1 = 1) (htriv : ∀ h ∈ CyclotomicKernelSubgroup₂ p k K, f h = 1)
    (ι : Ql p ≃+* ℂ) (Bs : Finset ℕ)
    (hgr : ∀ P : Ideal Zb, P.IsMaximal → (∀ q ∈ Bs, q.Prime → (q : Zb) ∉ P) → ∀ φ, IsFrob k P φ → φ ∈ Gal K →
      Grz ι.toRingHom f φ 1)
    (j : Qb →+* Ql p) (δ : Γ p) (U : Subgroup (Γ p)) (hU : IsOpen (U : Set (Γ p))) (B : GL (Fin N) ℂ_[p])
    (w : Fin N → ℤ)
    (heq : ∀ g ∈ U ⊓ LocalPreimageSubgroup p k K j, (f (res j g)).map (cI δ) * B.val * diagonal (fun l => eC g ^ w l) = B.val)
    (l : Fin N) : w l = 0 := by
  obtain ⟨M, hM⟩ := eps_open (U ⊓ LocalPreimageSubgroup p k K j) (hU.inter (isOpen_hl j))
  obtain ⟨P, hP, hPB, hpP, φ, hφ, hφK, hdiv⟩ := frob_exists (p := p) k K M Bs
  obtain ⟨u, hu, hchi⟩ := hM _ hdiv
  set q := Nat.card (NumberField.RingOfIntegers k ⧸ P.under (NumberField.RingOfIntegers k)) with hq
  have hφG : φ ∈ GaloisIntersection k K := ⟨hφ.1, hφK⟩
  have huG : res j u ∈ GaloisIntersection k K := hu.2
  have e1 : eps p φ = q := LocalLiftingRing.B.eps_frob hP hpP hφ
  have e2 : (epsL u : Qp p) = q := by rw [cyclotomicCharacter_val_eq_algebraMap, hchi, map_natCast]
  have e3 : eps p (res j u) = q := by rw [PadicHodge.eps_res, e2]
  have hi : φ⁻¹ * res j u ∈ CyclotomicKernelSubgroup₂ p k K := ⟨(GaloisIntersection k K).mul_mem ((GaloisIntersection k K).inv_mem hφG) huG, by
    have a := LocalLiftingRing.B.eps_mul (l := p) φ⁻¹ φ
    rw [inv_mul_cancel, LocalLiftingRing.B.eps_one] at a
    rw [LocalLiftingRing.B.eps_mul, e3, ← e1, ← a]⟩
  have hfe : f (res j u) = f φ := by
    have := hm _ hφG _ ((GaloisIntersection k K).mul_mem ((GaloisIntersection k K).inv_mem hφG) huG)
    rw [mul_inv_cancel_left, htriv _ hi, Matrix.mul_one] at this
    exact this
  have hq2 : 2 ≤ q := by
    have : P.IsMaximal := hP
    obtain ⟨ℓ, hℓ, hℓP⟩ := exists_prime_under P
    obtain ⟨e, he, hqe⟩ := AutomorphyLiftingStatement.card_pow (k := k) inferInstance hP hℓ hℓP
    rw [hq, hqe]
    calc 2 ≤ ℓ := hℓ.two_le
      _ = ℓ ^ 1 := (pow_one ℓ).symm
      _ ≤ ℓ ^ e := Nat.pow_le_pow_right hℓ.pos he
  set A' := (f φ).map (cI δ)
  set ev : Fin N → ℂ_[p] := B.val *ᵥ Pi.single l 1
  have hev0 : ev ≠ 0 := fun h => by
    have := congrArg (B⁻¹.val *ᵥ ·) h
    simp only [ev, mulVec_mulVec, Units.inv_mul, one_mulVec, mulVec_zero] at this
    have := congrFun this l
    simp at this
  have hE := congrArg (· *ᵥ Pi.single l (1 : ℂ_[p])) (heq u hu)
  simp only [hfe, ← mulVec_mulVec, diag_single, mulVec_smul] at hE
  have hEv : A' *ᵥ ev = (eC u ^ w l)⁻¹ • ev := by
    have hne : eC u ^ w l ≠ 0 := zpow_ne_zero _ (cyclotomicCharacter_padicComplex_ne_zero u)
    have hE' : eC u ^ w l • (A' *ᵥ ev) = ev := hE
    calc A' *ᵥ ev = (eC u ^ w l)⁻¹ • (eC u ^ w l • (A' *ᵥ ev)) := by rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
      _ = (eC u ^ w l)⁻¹ • ev := by rw [hE']
  set x : Qp p := ((q : Qp p) ^ w l)⁻¹
  have hx : cI δ x = (eC u ^ w l)⁻¹ := by rw [cyclotomic_eq_twistedEmbedding δ u, e2, map_inv₀, map_zpow₀]
  have hroot : (f φ).charpoly.IsRoot x := by
    have h2 : ((f φ).map (cI δ)).charpoly.IsRoot (cI δ x) := (root_iff _ _).2 ⟨ev, hev0, by rw [hx]; exact hEv⟩
    rw [Matrix.charpoly_map, Polynomial.IsRoot, Polynomial.eval_map_apply, map_eq_zero_iff _ (cI δ).injective] at h2
    exact h2
  obtain ⟨v, v0, hv⟩ := (root_iff _ _).1 hroot
  have qne : (q : Qp p) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have x0 : x ≠ 0 := inv_ne_zero (zpow_ne_zero _ qne)
  have hn1 := norm_eig (hgr P hP hPB φ hφ hφK) v0 x0 (zpow_eig hm h1 hφG x0 hv)
  simp only [x, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, map_inv₀, map_zpow₀, map_natCast, norm_inv,
    norm_zpow, Complex.norm_natCast, inv_eq_one] at hn1
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq2
  exact zpow_right_injective₀ (by linarith) hq1.ne' (by simpa using hn1)

end
end EichlerShimuraIwahori.CyclotomicWeightsZero
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.RegularElementStatements
open PadicHodge PadicHodge.W
variable (p : ℕ) [Fact p.Prime]
def RegLoc : Prop := ∀ (n : ℕ) (H : Subgroup (Γ p)) (ρ : LRep p n) (δ : Γ p) (a : Fin n → ℤ), IsRepL H ρ → HasWeightEigenbasis₂ ρ δ a →
  Function.Injective a → ∀ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) → ∃ g ∈ U ⊓ H, (ρ g).val.charpoly.Separable
def SubrepHasEigenbasis : Prop := ∀ (n n' : ℕ) (H : Subgroup (Γ p)) (τ : LRep p n) (τ' : LRep p n') (M : Matrix (Fin n) (Fin n') (Qp p))
  (δ : Γ p) (a : Fin n → ℤ), IsRepL H τ → IsRepL H τ' → HasWeightEigenbasis₂ τ δ a → Function.Injective M.mulVec →
  (∀ g ∈ H, (τ g).val * M = M * (τ' g).val) → ∃ a', HasWeightEigenbasis₂ τ' δ a'
def CyclotomicHodgeTateSplitting : Prop := ∀ (n : ℕ) (H : Subgroup (Γ p)) (τ : LRep p n) (δ : Γ p) (a : Fin n → ℤ), IsRepL H τ → HasWeightEigenbasis₂ τ δ a →
  (∀ g ∈ H, epsL g = 1 → τ g = 1) → ∃ (U : Subgroup (Γ p)) (B : GL (Fin n) ℂ_[p]), IsOpen (U : Set (Γ p)) ∧
    ∀ g ∈ U ⊓ H, (τ g).val.map (cI δ) * B.val * Matrix.diagonal (fun l => PadicHodge.G.eC g ^ a l) = B.val
def RegInf : Prop := ∀ (ι : Ql p ≃+* ℂ) (n : ℕ) (k : Fld) [NumberField k] (r : Rep n (Ol p)) (j : Qb →+* Ql p) (δ : Γ p)
  (a : Fin n → ℤ), IsRep (Gal k) r → HasWeightEigenbasis₂ (localPullbackRep j r) δ a → Function.Injective a →
  (∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → (∀ q ∈ B, q.Prime → (q : Zb) ∉ P) → ∀ φ, IsFrob k P φ → ∀ x y,
    (gen r φ).val.charpoly.IsRoot x → (gen r φ).val.charpoly.IsRoot y → ‖ι x‖ = ‖ι y‖) →
  ∀ K : Fld, FiniteDimensional ℚ K → ∃ g ∈ Gal k ⊓ Gal K, eps p g = 1 ∧ (gen r g).val.charpoly.Separable
def RegularInfinityReduction : Prop := RegLoc p → SubrepHasEigenbasis p → CyclotomicHodgeTateSplitting p → RegInf p
end EichlerShimuraIwahori.RegularElementStatements
end
end
section

open Matrix CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge PadicHodge.W
set_option linter.unusedSectionVars false

namespace EichlerShimuraIwahori.LocalPullbackEigenbasis
open EichlerShimuraIwahori.TupleKroneckerPowers EichlerShimuraIwahori.VectorizedLeftMultiplication EichlerShimuraIwahori.StableSpanScalarAction EichlerShimuraIwahori.KroneckerScalarCriterion EichlerShimuraIwahori.WeightEigenbasisDual EichlerShimuraIwahori.NonSeparableElementsSpan EichlerShimuraIwahori.MatrixFunctionToGL EichlerShimuraIwahori.LocalOpenSubgroupContinuity
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_hasWeightEigenbasis_adjoint {κ : Type} [Fintype κ] [DecidableEq κ] {f f' : Γ p → Matrix κ κ (Qp p)} {δ : Γ p} {w : κ → ℤ}
    {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) (hi : ∀ g ∈ H, f g * f' g = 1) (h : HasWeightEigenbasis f δ w) :
    ∃ w', HasWeightEigenbasis (fun g => kroneckerMap (· * ·) (f g) (f' g)ᵀ) δ w' :=
  ⟨_, hasWeightEigenbasis_kronecker h (hasWeightEigenbasis_dual hH hi h)⟩

theorem exists_hbg_kroneckerPow_lm {κ : Type} [Fintype κ] [DecidableEq κ] {f : Γ p → Matrix κ κ (Qp p)} {δ : Γ p} {w : κ → ℤ}
    (h : HasWeightEigenbasis f δ w) (d : ℕ) : ∃ w', HasWeightEigenbasis (fun g => tupleKroneckerPower d (lm (f g))) δ w' :=
  ⟨_, hbg_kroneckerPow (hasWeightEigenbasis_kronecker h (hasEigenbasis_one δ)) d⟩

theorem reindex_mul' {κ : Type} [Fintype κ] {N : ℕ} (e : κ ≃ Fin N) (A B : Matrix κ κ (Qp p)) :
    reindex e e (A * B) = reindex e e A * reindex e e B := by
  simp only [reindex_apply, submatrix_mul_equiv]

theorem reindex_one' {κ : Type} [Fintype κ] [DecidableEq κ] {N : ℕ} (e : κ ≃ Fin N) :
    reindex e e (1 : Matrix κ κ (Qp p)) = 1 := by
  simp only [reindex_apply, submatrix_one_equiv]

def loc {κ : Type} [Fintype κ] (e : κ ≃ Fin (Fintype.card κ)) (S : Subgroup (Γ p)) (j : Qb →+* Ql p)
    (F : G → Matrix κ κ (Qp p)) : LRep p (Fintype.card κ) :=
  toGL S fun u => reindex e e (F (res j u))

variable {κ : Type} [Fintype κ] [DecidableEq κ] {e : κ ≃ Fin (Fintype.card κ)} {S : Subgroup (Γ p)}
  {j : Qb →+* Ql p} {F : G → Matrix κ κ (Qp p)} {Gs : Subgroup G}

theorem loc_val (hS : ∀ u ∈ S, res j u ∈ Gs) (hm : ∀ a ∈ Gs, ∀ b ∈ Gs, F (a * b) = F a * F b) (h1 : F 1 = 1)
    {u : Γ p} (hu : u ∈ S) : (loc e S j F u).val = reindex e e (F (res j u)) :=
  toGL_val (fun a ha b hb => by rw [map_mul, hm _ (hS a ha) _ (hS b hb), reindex_mul'])
    (by rw [map_one, h1, reindex_one']) hu

theorem loc_isRepL (hSo : IsOpen (S : Set (Γ p))) (hS : ∀ u ∈ S, res j u ∈ Gs)
    (hm : ∀ a ∈ Gs, ∀ b ∈ Gs, F (a * b) = F a * F b) (h1 : F 1 = 1) (hc : ContinuousOn (fun u => F (res j u)) S) :
    IsRepL S (loc e S j F) :=
  toGL_isRepL hSo (fun a ha b hb => by rw [map_mul, hm _ (hS a ha) _ (hS b hb), reindex_mul'])
    (by rw [map_one, h1, reindex_one'])
    ((Continuous.matrix_submatrix continuous_id e.symm e.symm).comp_continuousOn hc)

theorem localRep_eigenbasis (hSo : IsOpen (S : Set (Γ p))) (hS : ∀ u ∈ S, res j u ∈ Gs)
    (hm : ∀ a ∈ Gs, ∀ b ∈ Gs, F (a * b) = F a * F b) (h1 : F 1 = 1) {δ : Γ p} {w : κ → ℤ}
    (h : HasWeightEigenbasis (fun u => F (res j u)) δ w) : HasWeightEigenbasis₂ (loc e S j F) δ (w ∘ e.symm) :=
  repEigenbasis_of_hasWeightEigenbasis (hasWeightEigenbasis_congr hSo (fun u hu => (loc_val hS hm h1 hu).symm) (hasWeightEigenbasis_reindex e h))

end
end EichlerShimuraIwahori.LocalPullbackEigenbasis
end
section

open Matrix CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge PadicHodge.W PadicHodge.G
set_option linter.unusedSectionVars false

namespace EichlerShimuraIwahori.LocalCyclotomicFactorization
open EichlerShimuraIwahori.TupleKroneckerPowers EichlerShimuraIwahori.VectorizedLeftMultiplication EichlerShimuraIwahori.StableSpanScalarAction EichlerShimuraIwahori.KroneckerScalarCriterion EichlerShimuraIwahori.WeightEigenbasisDual EichlerShimuraIwahori.NonSeparableElementsSpan EichlerShimuraIwahori.MatrixFunctionToGL EichlerShimuraIwahori.LocalOpenSubgroupContinuity EichlerShimuraIwahori.LocalPullbackEigenbasis
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k K : Fld} [NumberField k] [FiniteDimensional ℚ K] {r : Rep n (Ol p)}

theorem local_cyc (hr : IsRep (Gal k) r) (j : Qb →+* Ql p) {δ : Γ p} {a : Fin n → ℤ} (hb : HasWeightEigenbasis₂ (localPullbackRep j r) δ a)
    (hsub : EichlerShimuraIwahori.RegularElementStatements.SubrepHasEigenbasis p) (hcyc : EichlerShimuraIwahori.RegularElementStatements.CyclotomicHodgeTateSplitting p) :
    ∃ (w : Fin (Fintype.card (Fin (auxSpaceFinrank (GaloisIntersection k K) (CyclotomicKernelSubgroup₂ p k K) (Tm r)) × Fin (auxSpaceFinrank (GaloisIntersection k K) (CyclotomicKernelSubgroup₂ p k K) (Tm r)))) → ℤ)
      (U : Subgroup (Γ p)) (B : GL (Fin (Fintype.card (Fin (auxSpaceFinrank (GaloisIntersection k K) (CyclotomicKernelSubgroup₂ p k K) (Tm r)) ×
        Fin (auxSpaceFinrank (GaloisIntersection k K) (CyclotomicKernelSubgroup₂ p k K) (Tm r))))) ℂ_[p]), IsOpen (U : Set (Γ p)) ∧ ∀ g ∈ U ⊓ LocalPreimageSubgroup p k K j,
      (reindex (Fintype.equivFin _) (Fintype.equivFin _) (ConjugationKroneckerRep (GaloisIntersection k K) (CyclotomicKernelSubgroup₂ p k K) (Tm r) (res j g))).map (cI δ) *
        B.val * diagonal (fun l => eC g ^ w l) = B.val := by
  have hT := repMatrix_mul_galoisIntersection (K := K) hr
  have h1 := repMatrix_one (p := p) (r := r) hr
  have hle := Gi_le (p := p) k K
  have hn := Gi_normal (p := p) k K
  have hHo := isOpen_hl (p := p) (k := k) (K := K) j
  have hS : ∀ u ∈ LocalPreimageSubgroup p k K j, res j u ∈ GaloisIntersection k K := fun u hu => hu
  have h0 : HasWeightEigenbasis (fun u => rho r (res j u)) δ a := hbg_val_of_hb hb
  obtain ⟨w1, hA⟩ := exists_hasWeightEigenbasis_adjoint hHo (fun g hg => rho_inv hr (hS g hg).1) h0
  have hTb := hbg_kroneckerPow hA (dd n)
  obtain ⟨w4, hYb⟩ := exists_hbg_kroneckerPow_lm hTb (dA (CyclotomicKernelSubgroup₂ p k K) (Tm r))
  have hYm : ∀ a ∈ GaloisIntersection k K, ∀ b ∈ GaloisIntersection k K, KroneckerPowerRep (CyclotomicKernelSubgroup₂ p k K) (Tm r) (a * b) = KroneckerPowerRep (CyclotomicKernelSubgroup₂ p k K) (Tm r) a * KroneckerPowerRep (CyclotomicKernelSubgroup₂ p k K) (Tm r) b :=
    fun a ha b hb => yr_map_mul hT ha hb
  have hY1 := yr_map_one (Γi := CyclotomicKernelSubgroup₂ p k K) h1
  let eY := Fintype.equivFin (Fin (dA (CyclotomicKernelSubgroup₂ p k K) (Tm r)) → (Fin (dd n) → Fin n × Fin n) × (Fin (dd n) → Fin n × Fin n))
  have rY := loc_isRepL (e := eY) hHo hS hYm hY1 (cont_Y hr j)
  have bY := localRep_eigenbasis (e := eY) hHo hS hYm hY1 hYb
  have htm : ∀ a ∈ GaloisIntersection k K, ∀ b ∈ GaloisIntersection k K, tau (GaloisIntersection k K) (CyclotomicKernelSubgroup₂ p k K) (Tm r) (a * b) =
      tau (GaloisIntersection k K) (CyclotomicKernelSubgroup₂ p k K) (Tm r) a * tau (GaloisIntersection k K) (CyclotomicKernelSubgroup₂ p k K) (Tm r) b := fun a ha b hb => tau_mul hT ha hb
  have ht1 := tau_one (Γ := GaloisIntersection k K) (Γi := CyclotomicKernelSubgroup₂ p k K) hT h1
  let eT := Fintype.equivFin (Fin (auxSpaceFinrank (GaloisIntersection k K) (CyclotomicKernelSubgroup₂ p k K) (Tm r)))
  have rT := loc_isRepL (e := eT) hHo hS htm ht1 (cont_tau hr j)
  let Mf := (BasisColumnMatrix₂ (GaloisIntersection k K) (CyclotomicKernelSubgroup₂ p k K) (Tm r)).submatrix eY.symm eT.symm
  have hMi : Function.Injective Mf.mulVec := fun v w e => by
    have e2 : (BasisColumnMatrix₂ (GaloisIntersection k K) (CyclotomicKernelSubgroup₂ p k K) (Tm r)) *ᵥ (v ∘ eT) = (BasisColumnMatrix₂ (GaloisIntersection k K) (CyclotomicKernelSubgroup₂ p k K) (Tm r)) *ᵥ (w ∘ eT) := by
      funext s
      have := congrFun e (eY s)
      simpa [Mf, mulVec, dotProduct, ← eT.sum_comp] using this
    have e3 := mm_mulVec_injective e2
    funext i
    simpa using congrFun e3 (eT.symm i)
  have hint : ∀ g ∈ LocalPreimageSubgroup p k K j, (loc eY (LocalPreimageSubgroup p k K j) j (KroneckerPowerRep (CyclotomicKernelSubgroup₂ p k K) (Tm r)) g).val * Mf =
      Mf * (loc eT (LocalPreimageSubgroup p k K j) j (tau (GaloisIntersection k K) (CyclotomicKernelSubgroup₂ p k K) (Tm r)) g).val := fun g hg => by
    rw [loc_val hS hYm hY1 hg, loc_val hS htm ht1 hg]
    simp only [reindex_apply, Mf, submatrix_mul_equiv]
    rw [kroneckerPowerRep_mul_basisColumnMatrix hT (hS g hg)]
  obtain ⟨a', ha'⟩ := hsub _ _ (LocalPreimageSubgroup p k K j) _ _ Mf δ _ rY rT bY hMi hint
  have hτ : HasWeightEigenbasis (fun u => tau (GaloisIntersection k K) (CyclotomicKernelSubgroup₂ p k K) (Tm r) (res j u)) δ (a' ∘ eT) := by
    have := hasWeightEigenbasis_reindex eT.symm (hasWeightEigenbasis_congr hHo (fun u hu => loc_val hS htm ht1 hu) (hbg_val_of_hb ha'))
    refine hasWeightEigenbasis_congr isOpen_univ (H := ⊤) (fun u _ => ?_) this
    simp [reindex_apply]
  obtain ⟨wZ, hZb⟩ := exists_hasWeightEigenbasis_adjoint hHo (fun g hg => by
    rw [← htm _ (hS g hg) _ ((GaloisIntersection k K).inv_mem (hS g hg)), mul_inv_cancel, ht1]) hτ
  have hZm : ∀ a ∈ GaloisIntersection k K, ∀ b ∈ GaloisIntersection k K, ConjugationKroneckerRep (GaloisIntersection k K) (CyclotomicKernelSubgroup₂ p k K) (Tm r) (a * b) =
      ConjugationKroneckerRep (GaloisIntersection k K) (CyclotomicKernelSubgroup₂ p k K) (Tm r) a * ConjugationKroneckerRep (GaloisIntersection k K) (CyclotomicKernelSubgroup₂ p k K) (Tm r) b := fun a ha b hb => zr_map_mul hT ha hb
  have hZ1 : ConjugationKroneckerRep (GaloisIntersection k K) (CyclotomicKernelSubgroup₂ p k K) (Tm r) 1 = 1 := zr_eq_one_of_mem hT hle hn h1 (CyclotomicKernelSubgroup₂ p k K).one_mem
  let eZ := Fintype.equivFin (Fin (auxSpaceFinrank (GaloisIntersection k K) (CyclotomicKernelSubgroup₂ p k K) (Tm r)) × Fin (auxSpaceFinrank (GaloisIntersection k K) (CyclotomicKernelSubgroup₂ p k K) (Tm r)))
  have rZ := loc_isRepL (e := eZ) hHo hS hZm hZ1 (cont_Z hr j)
  have bZ := localRep_eigenbasis (e := eZ) hHo hS hZm hZ1 hZb
  have hker : ∀ g ∈ LocalPreimageSubgroup p k K j, epsL g = 1 → loc eZ (LocalPreimageSubgroup p k K j) j (ConjugationKroneckerRep (GaloisIntersection k K) (CyclotomicKernelSubgroup₂ p k K) (Tm r)) g = 1 :=
    fun g hg he => Units.ext (by
      rw [loc_val hS hZm hZ1 hg, Units.val_one]
      have hi : res j g ∈ CyclotomicKernelSubgroup₂ p k K := ⟨hS g hg, by rw [PadicHodge.eps_res, he, Units.val_one]⟩
      rw [zr_eq_one_of_mem hT hle hn h1 hi, reindex_one'])
  obtain ⟨U, B, hU, hB⟩ := hcyc _ (LocalPreimageSubgroup p k K j) _ δ _ rZ bZ hker
  refine ⟨wZ ∘ eZ.symm, U, B, hU, fun g hg => ?_⟩
  have := hB g hg
  rwa [loc_val hS hZm hZ1 hg.2] at this

end
end EichlerShimuraIwahori.LocalCyclotomicFactorization
end
section

open Matrix CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge PadicHodge.W PadicHodge.G

namespace EichlerShimuraIwahori
open EichlerShimuraIwahori.VectorizedLeftMultiplication EichlerShimuraIwahori.StableSpanScalarAction EichlerShimuraIwahori.KroneckerScalarCriterion EichlerShimuraIwahori.MatrixPowerGrowth EichlerShimuraIwahori.NonSeparableElementsSpan EichlerShimuraIwahori.LocalOpenSubgroupContinuity EichlerShimuraIwahori.LocalPullbackEigenbasis EichlerShimuraIwahori.LocalCyclotomicFactorization EichlerShimuraIwahori.GrowthRateReindex EichlerShimuraIwahori.CyclotomicWeightsZero

theorem regularInfinityReduction_holds (p : ℕ) [Fact p.Prime] : EichlerShimuraIwahori.RegularElementStatements.RegularInfinityReduction p := by
  intro hloc hsub hcyc ι n k _ r j δ a hr hb ha hpur K hK
  obtain ⟨Bs, hpur⟩ := hpur
  by_cases hn : n ≤ 1
  · refine ⟨1, (Gal k ⊓ Gal K).one_mem, LocalLiftingRing.B.eps_one, ?_⟩
    interval_cases n
    · have : (gen r 1).val.charpoly = 1 := by
        rw [Matrix.charpoly, Matrix.det_isEmpty]
      rw [this]; exact Polynomial.separable_one
    · rw [Matrix.charpoly, Matrix.det_fin_one, Matrix.charmatrix_apply_eq]
      exact Polynomial.separable_X_sub_C
  push Not at hn
  have hK' : FiniteDimensional ℚ K := hK
  by_contra hno
  push Not at hno
  have hno' : ∀ h ∈ CyclotomicKernelSubgroup₂ p k K, ¬ (rho r h).charpoly.Separable := fun h hh => hno h hh.1 hh.2
  obtain ⟨w, U, B, hU, hB⟩ := local_cyc (K := K) hr j hb hsub hcyc
  let eZ := Fintype.equivFin (Fin (auxSpaceFinrank (GaloisIntersection k K) (CyclotomicKernelSubgroup₂ p k K) (Tm r)) × Fin (auxSpaceFinrank (GaloisIntersection k K) (CyclotomicKernelSubgroup₂ p k K) (Tm r)))
  let f : G → Matrix _ _ (Qp p) := fun g => reindex eZ eZ (ConjugationKroneckerRep (GaloisIntersection k K) (CyclotomicKernelSubgroup₂ p k K) (Tm r) g)
  have hT := repMatrix_mul_galoisIntersection (K := K) hr
  have h1 := repMatrix_one (p := p) (r := r) hr
  have hle := Gi_le (p := p) k K
  have hnr := Gi_normal (p := p) k K
  have hm : ∀ a ∈ GaloisIntersection k K, ∀ b ∈ GaloisIntersection k K, f (a * b) = f a * f b := fun a ha b hb => by
    simp only [f, zr_map_mul hT ha hb, reindex_mul']
  have htriv : ∀ h ∈ CyclotomicKernelSubgroup₂ p k K, f h = 1 := fun h hh => by
    simp only [f, zr_eq_one_of_mem hT hle hnr h1 hh, reindex_one']
  have hf1 : f 1 = 1 := htriv 1 (CyclotomicKernelSubgroup₂ p k K).one_mem
  have hgr : ∀ P : Ideal Zb, P.IsMaximal → (∀ q ∈ Bs, q.Prime → (q : Zb) ∉ P) → ∀ φ, IsFrob k P φ → φ ∈ Gal K →
      Grz ι.toRingHom f φ 1 := fun P hP hoff φ hφ hφK =>
    powerGrowth_of_eigenvalue_norm_eq ι hr (by omega) ⟨hφ.1, hφK⟩ (hpur P hP hoff φ hφ)
  have hw : ∀ l, w l = 0 := weights_zero f hm hf1 htriv ι Bs hgr j δ U hU B w hB
  have hZ1 : ∀ g ∈ U ⊓ LocalPreimageSubgroup p k K j, ConjugationKroneckerRep (GaloisIntersection k K) (CyclotomicKernelSubgroup₂ p k K) (Tm r) (res j g) = 1 := fun g hg => by
    have e := hB g hg
    simp only [hw, zpow_zero] at e
    rw [show (diagonal fun _ => (1 : ℂ_[p])) = 1 from diagonal_one, Matrix.mul_one] at e
    have e2 : (f (res j g)).map (cI δ) = (1 : Matrix _ _ (Qp p)).map (cI δ) := by
      rw [Matrix.map_one _ (map_zero _) (map_one _)]
      have := congrArg (· * B⁻¹.val) e
      simpa [Matrix.mul_assoc, f, reindex_apply] using this
    have e3 : f (res j g) = 1 := Matrix.map_injective (cI δ).injective e2
    exact (reindex eZ eZ).injective (e3.trans (reindex_one' eZ).symm)
  have hrl : IsRepL (LocalPreimageSubgroup p k K j) (localPullbackRep j r) := by
    refine ⟨isOpen_hl j, fun a ha b hb => ?_, cont_rho hr j⟩
    simp only [localPullbackRep, map_mul]
    exact hr.1.gen _ (res_mem ha).1 _ (res_mem hb).1
  obtain ⟨g, hg, hsep⟩ := hloc n (LocalPreimageSubgroup p k K j) (localPullbackRep j r) δ a hrl hb ha U hU
  exact not_sep_of_mem hr hno' (res_mem hg.2).1 (mem_span_of_conjugationKroneckerRep_eq_one hT hle hnr h1 (res_mem hg.2) (hZ1 g hg)) hsep

end EichlerShimuraIwahori

end
