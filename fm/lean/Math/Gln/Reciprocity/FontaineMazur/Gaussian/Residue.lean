import Gln.Reciprocity.FontaineMazur.Gaussian.Residue.Limit
import Gln.Reciprocity.FontaineMazur.Gaussian.Residue.CongruenceStability
import Gln.Reciprocity.FontaineMazur.WeilPairing.NullDivisors.StepDivisors

noncomputable section

open Filter Topology NumberField Discrete CatZeroCone EuclideanCone ModP DigitProfile FiltrationCone
  LatticeBox HeightUpperBound FontaineMazurTheory.Weil
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Gaussian

open IsDedekindDomain

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F} {D : ℝ → ℝ} {V : Vec} {n a b : ℝ} {p : ℕ}

theorem SharpHeights.heightAtMost_count (sharp : SharpHeights X) (hV : HasSize 1 V) (hD : Fits 1 D) :
    HeightAtMost (zeta X V (count D)) ((1 - deg D) * wt D + Q D) := by
  obtain ⟨hD, nonneg, p, hp, le⟩ := hD
  have side := isSide_pow hp zero_le_one
  obtain ⟨E, hE, near⟩ := hV.exists_box side
  obtain ⟨P, -⟩ := ResiduePoint.exists_p_eq F hp
  rw [near.zeta_eq (under_count hD)]
  refine .of_forall_add fun ε pos => ?_
  obtain ⟨-, -, W, o, -, enlarged, height⟩ := sharp.exists_isDigitEnlargement side hE hD nonneg
    (isFull_of_fold hD nonneg hp le (.of_forall fun i => uniformMod_leastResidue dvd_rfl (hE i))) pos 0 P.ideal
  have := (height 0).coneAdd (side.hasSize hE).heightAtMost_information
  rw [(enlarged.splits (under_count hD)).symm.coneAdd_coneAdd_eq_self enlarged.opposite.symm] at this
  simpa [saving, BusemannPairing.zero_right] using this

theorem HeightAtMost.pair_add_pair_nonpos {ξ η : Cone X} (hξ : HeightAtMost ξ 0) (hη : HeightAtMost η 0)
    (opposite : IsOpposite ξ η) (𝔭 : HeightOneSpectrum (𝓞 F)) (w : Cone X) :
    (pairing 𝔭).pair ξ w + (pairing 𝔭).pair η w ≤ 0 := by
  have := (hξ.coneAdd_sub hη {𝔭} fun _ => w).nonneg
  rw [Finset.sum_singleton, show ξ ∔ η = 0 from opposite, BusemannPairing.zero_left] at this
  exact le_of_mul_le_mul_left (by linarith) 𝔭.normalizedLogNorm_pos

theorem SharpHeights.pair_eq_of_large (sharp : SharpHeights X) (hV : HasSize 1 V) {a a' : ℝ → ℝ → ℝ}
    (ha' : Under D a') (nonneg : 0 ≤ D) (fits : ∀ u, fold 2 D u ≤ 1 / Real.log 2)
    (tight : ∀ ε > 0, ∃ θ, Under θ a ∧ 0 ≤ θ ∧ (∀ u, fold 2 θ u = 1 / Real.log 2) ∧ Q θ ≤ ε)
    (masses : mass a = mass a') (norms : mass (a * a) = mass (a' * a')) {𝔭 : HeightOneSpectrum (𝓞 F)} {c : ℝ≥0}
    {z₀ : ℝ} (large : ∀ z ≥ z₀, ∀ W, HasSize z W →
      ∀ v, (pairing 𝔭).pair v (c • zeta X W a) = (pairing 𝔭).pair v (c • zeta X W a')) (v : Cone X) :
    (pairing 𝔭).pair v (c • zeta X V a) = (pairing 𝔭).pair v (c • zeta X V a') := by
  have side := isSide_pow Nat.prime_two zero_le_one
  obtain ⟨E, hE, near⟩ := hV.exists_box side
  replace hV := side.hasSize hE
  have good {θ a} (ha : Under θ a) (nonneg : 0 ≤ θ) (le : ∀ u, fold 2 θ u ≤ 1 / Real.log 2) :
      Fits 1 θ ∧ IsFull X θ (box E) := ⟨⟨ha.isStep, nonneg, 2, Nat.prime_two, le⟩,
    isFull_of_fold ha.isStep nonneg Nat.prime_two le (.of_forall fun i => uniformMod_leastResidue dvd_rfl (hE i))⟩
  obtain ⟨fits', full'⟩ := good ha' nonneg fits
  obtain ⟨θ₀, ha₀, nonneg₀, fold₀, -⟩ := tight 1 one_pos
  obtain ⟨ϱ, le, le'⟩ : ∃ ϱ : ℝ≥0, (∀ N > 0, atDigits N a ≤ ϱ • 1) ∧ ∀ N > 0, atDigits N a' ≤ ϱ • 1 := by
    obtain ⟨C, le⟩ := ha₀.exists_le_smul_one
    obtain ⟨C', le'⟩ := ha'.exists_le_smul_one
    exact ⟨C + C', fun N pos => (le N pos).trans (smul_le_smul_of_nonneg_right le_self_add zero_le),
      fun N pos => (le' N pos).trans (smul_le_smul_of_nonneg_right le_add_self zero_le)⟩
  replace norms : ‖c • zeta X (box E) a‖ ^ 2 = ‖c • zeta X (box E) a'‖ ^ 2 := by
    simp only [← inner_self, inner_smul_smul, full'.inner_zeta ha' ha',
      (good ha₀ nonneg₀ fun u => (fold₀ u).le).2.inner_zeta ha₀ ha₀, norms]
  rw [near.zeta_eq ha₀, near.zeta_eq ha']
  refine ((pairing 𝔭).pair_eq_of_defect_nonpos v ?_).symm
  rw [BusemannPairing.defect, norms, add_self_div_two, one_mul, sub_nonpos]
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨δ, hδ, small⟩ :=
    exists_pos_mul_lt hη (1 + (‖c • zeta X (box E) a'‖ + ‖(c * ϱ) • information X (box E)‖) ^ 2)
  obtain ⟨ε, hε, smaller⟩ := exists_pos_mul_lt (pow_pos hδ 4) (2 * (c * ϱ))
  have pos := mul_pos 𝔭.normalizedLogNorm_pos hε
  obtain ⟨θ, ha, nonneg, constant, null⟩ := tight _ pos
  obtain ⟨fits, full⟩ := good ha nonneg fun u => (constant u).le
  obtain ⟨z, hz, W, o, hW, enlarged, height⟩ := sharp.exists_isDigitEnlargement side hE ha.isStep nonneg full pos z₀ 𝔭
  have contact : (pairing 𝔭).pair o (c • zeta X W a) ≤ 2 * ε - c * mass a := by
    have one : deg θ = 1 := (deg_eq_of_fold_eq ha.isStep.regular le_rfl constant).trans
      (one_div_mul_cancel (Real.log_pos one_lt_two).ne')
    have h₁ := (height (c • zeta X W a)).nonneg
    have h₂ := (pairing 𝔭).inner_le (zeta X W (count θ)) (c • zeta X W a)
    rw [saving, enlarged.count_eq ha.isStep full, hV.zeta_eq_information fits one,
      show _ ∔ o = 0 from enlarged.opposite, BusemannPairing.zero_left, one] at h₁
    rw [EuclideanCone.inner_smul_right, inner_comm, (enlarged.isFull full).inner_zeta ha (under_count ha.isStep),
      ha.mass_mul_count] at h₂
    refine le_of_mul_le_mul_left ?_ 𝔭.normalizedLogNorm_pos
    linarith [mul_le_mul_of_nonneg_left h₂ 𝔭.normalizedLogNorm_pos.le]
  refine (norm_sq_le_pair_add (pairing 𝔭) (enlarged.opposite.smul (c * ϱ))
    (HeightAtMost.pair_add_pair_nonpos (by simpa using hV.heightAtMost_information.smul (c * ϱ))
      (by simpa using enlarged.height.smul (c * ϱ)) (enlarged.opposite.smul _) 𝔭)
    (((enlarged.splits ha).smul c).smul_pair _) (((enlarged.splits ha').smul c).smul_pair _) norms
    ?_ ?_ ?_ (large z hz W hW) hδ ?_).trans (by linarith)
  · rw [inner_smul_smul, inner_smul_smul, hV.inner_zeta_information fits ha,
      hV.inner_zeta_information fits' ha', masses]
  · simp only [mul_smul, ← smul_coneAdd, enlarged.eq full ha le]
  · simp only [mul_smul, ← smul_coneAdd, enlarged.eq full' ha' le']
  · grw [BusemannPairing.smul_left, contact, inner_smul_smul, inner_comm, (enlarged.splits ha).inner_eq_neg,
      hV.inner_zeta_information fits ha, NNReal.coe_mul]
    linarith

theorem fold_short_block_le (hp : 2 ≤ p) (nonneg : 0 ≤ n) (short : b - a ≤ Real.log p) (u : ℝ) :
    fold p (n • block a b) u ≤ n := by
  rw [fold_smul]
  exact mul_le_of_le_one_right nonneg (mod_cast fold_block_le (n := 1) hp (by simpa using short) u)

theorem HasSize.congruent_stairs {z : ℝ} (hV : HasSize z V) (hp : p.Prime) (nonneg : 0 ≤ n)
    (large : 2 * n * Real.log p ≤ z) (le : a ≤ b) (short : b - a ≤ Real.log p) {s : ℝ≥0} (hs : s ≤ Real.exp a) :
    Congruent p (s • zeta X V (stairs n a b)) (s • zeta X V (stairs n (a + Real.log p) (b + Real.log p))) := by
  obtain ⟨E, hE, near⟩ := hV.exists_box (isSide_pow hp hV.nonneg)
  rw [← le_div_iff₀ (Real.log_pos (mod_cast hp.one_lt))] at large
  have uniform (i : Index) : UniformMod (Pi.basisFun ℤ _) (p ^ (⌊n * i.N⌋₊ + ⌊n * i.N⌋₊)) (box E i) := by
    refine uniformMod_leastResidue (pow_dvd_pow _ (Nat.le_floor ?_)) (hE i)
    grw [Nat.cast_add, Nat.floor_le (by positivity), ← large]
    linarith
  have full {a b} (short : b - a ≤ Real.log p) : IsFull X (n • block a b) (box E) :=
    isFull_of_fold ((IsStep.block a b).smul n) (smul_nonneg nonneg (block_nonneg a b)) hp
      (fold_short_block_le hp.two_le nonneg short)
      (.of_forall fun i => (uniform i).mono (pow_dvd_pow _ le_self_add) .rfl)
  have shift (u) : Real.exp (u + Real.log p) = p * Real.exp u := by
    rw [Real.exp_add, Real.exp_log (mod_cast hp.pos), mul_comm]
  rw [near.zeta_eq (under_stairs ..), near.zeta_eq (under_stairs ..)]
  refine ((full short).rep_stair s).congruent ((full (by linarith)).rep_stair s) ?_
  rintro P rfl
  refine .of_forall fun i y => ?_
  simp only [smul_inv_smul₀ (Nat.cast_ne_zero (R := ℝ≥0).2 i.N_pos.ne'), shift]
  exact fermat P (Int.toNat_of_nonneg (zero_le_one.trans (one_le_ord P))) (Real.exp_pos a) hs
    (Real.exp_le_exp.2 le) (shift a ▸ Real.exp_le_exp.2 (by linarith)) (uniform i) y

theorem SharpHeights.congruent_stairs (sharp : SharpHeights X) (hV : HasSize 1 V) (hp : p.Prime)
    (pos : 0 < n) (low : n < 1 / Real.log 2) (lt : a < b) (short : b - a < Real.log 2) {s : ℝ≥0}
    (hs : s ≤ Real.exp a) : Congruent p (s • zeta X V (stairs n a b))
      (s • zeta X V (stairs n (a + Real.log p) (b + Real.log p))) := by
  have shift (f : ℝ → ℝ) : mass (fun j u => f (stairs n a b j u)) =
      mass fun j u => f (stairs n (a + Real.log p) (b + Real.log p) j u) := by
    refine MeasureTheory.integral_congr_ae (.of_forall fun j => ?_)
    dsimp only
    rw [← MeasureTheory.integral_sub_right_eq_self _ (Real.log p)]
    simp only [stairs, ← translate_block, translate_apply]
  intro P eq
  simp only [smul_smul]
  refine sharp.pair_eq_of_large hV (a := stairs n a b) (under_stairs ..) (smul_nonneg pos.le (block_nonneg _ _))
    (fun u => (fold_short_block_le le_rfl pos.le (by simpa using short.le) u).trans low.le) (fun ε hε => ?_)
    (shift id) (shift fun x => x * x) (z₀ := 2 * n * Real.log p) fun z hz W hW => ?_
  · obtain ⟨θ, hθ, nonneg, constant, le, null⟩ := exists_step_ge_on short (pos.trans low) low hε
    refine ⟨θ, (under_stairs ..).mono hθ fun u => ?_, nonneg, constant, null⟩
    rw [Pi.smul_apply, block_apply]
    split_ifs with mem
    exacts [by simpa using le u ⟨mem.1.le, mem.2⟩, by simpa using nonneg u]
  · simpa only [smul_smul] using hW.congruent_stairs (X := X) hp pos.le hz lt.le
      (short.le.trans (Real.log_le_log two_pos (mod_cast hp.two_le))) hs P eq

end FontaineMazurTheory.Gaussian
