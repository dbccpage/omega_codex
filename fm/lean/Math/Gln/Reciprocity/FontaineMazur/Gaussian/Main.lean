import Gln.Reciprocity.FontaineMazur.Gaussian.Ground.LimitsExist
import Gln.Reciprocity.FontaineMazur.Gaussian.ThinStairsOpposite
import Gln.Reciprocity.FontaineMazur.Gaussian.Period
import Gln.Reciprocity.FontaineMazur.Heights.Main
import Gln.Reciprocity.FontaineMazur.BaseCurve.GaussianStairs.Defs
import Gln.Reciprocity.FontaineMazur.Model.CentredPointBundle

noncomputable section

open Filter NumberField CatZeroCone EuclideanCone FontaineMazurTheory.Weil
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Gaussian

variable {Λ : DepthSpace} {P : PrimeDepths Λ} {F : Type} [Field F] [NumberField F] {X : FiltrationCone F}
  {E : Bundle Λ} {W : FieldDepths P F} {p : ℕ}

theorem half_lt_log_prime (hp : p.Prime) : 1 / 2 < Real.log p :=
  lt_of_lt_of_le (by linarith [Real.log_two_gt_d9]) (Real.log_le_log two_pos (mod_cast hp.two_le))

theorem Realises.congruentMod_smul (R : Realises E W X) {ξ η : Cone X} (hξ : HasHeight ξ) (hη : HasHeight η)
    (hp : p.Prime) {t : ℝ} (ht : 0 ≤ t) (same : ∀ s : ℝ≥0, s ≤ t → Congruent p (s • ξ) (s • η)) :
    CongruentMod (t • P p) (R.point ξ) (R.point η) := by
  lift t to ℝ≥0 using ht
  rw [← CongruentMod.smul_iff (P.nonneg p), ← R.map_smul hξ, ← R.map_smul hη]
  exact R.congruentMod (hξ.smul t) (hη.smul t) hp (same t le_rfl)

theorem Realises.nonempty_stairs (R : Realises E W X) (sharp : SharpHeights X) :
    Nonempty (FirstCurve.Stairs E P) := by
  obtain ⟨V, hV⟩ := exists_hasSize zero_le_one
  have ex (n a b : ℝ) : ∃ x ∈ R.cone,
      HasHeight (zeta X V (stairs n a b)) → x = R.point (zeta X V (stairs n a b)) := by
    by_cases h : HasHeight (zeta X V (stairs n a b))
    exacts [⟨_, R.mem_cone h, fun _ => rfl⟩, ⟨_, R.mem_cone .zero, fun k => (h k).elim⟩]
  choose S mem eq using ex
  have under {θ n a b} (fits : Fits 1 θ) (pos : 0 < n) (le : n • block a b ≤ θ) :
      HasHeight (zeta X V (stairs n a b)) :=
    ⟨_, sharp.heightAtMost_stairs hV pos.le (fits.mono ((IsStep.block ..).smul n) (smul_block_nonneg pos.le) le)⟩
  have period {p : ℕ} {n a b} (hp : p.Prime) (pos : 0 < n) (low : n ≤ 1 / Real.log p) (short : b ≤ a + Real.log p) :
      HasHeight (zeta X V (stairs n a b)) := under (fits_of_period hp pos.le low short) pos le_rfl
  have two : 1 < 2 * Real.log (2 : ℕ) := by push_cast; linarith [Real.log_two_gt_d9]
  have half : (1 / 2 : ℝ) ≤ 1 / Real.log (2 : ℕ) :=
    one_div_le_one_div_of_le (by linarith) (Real.log_le_self two_pos.le)
  refine ⟨{
    cone := R.cone
    isSubcone := R.isSubcone
    isGaussian := R.isGaussian_of_mem
    stairs := S
    stairs_mem := mem
    inner_stairs := ?_
    exists_opposite := ?_
    stepHeightLE_stairs := ?_
    congruentMod_stairs := ?_
    pairing_stairs := ?_
    exists_vertical := ?_ }⟩
  · intro p θ n a b n' a' b' hp step fold pos le _ _ first second
    have fits : Fits 1 θ := ⟨step, (smul_block_nonneg pos.le).trans first, p, hp, fold⟩
    have h := under fits pos first
    have k := under fits (pos.trans_le le) second
    rw [eq _ _ _ h, eq _ _ _ k, R.inner_eq h k, hV.inner_zeta fits ((under_stairs ..).mono step first)
      ((under_stairs ..).mono step second), mass_stairs_mul_stairs pos.le le]
  · intro ι H θ pos small step nonneg fold lt
    obtain ⟨u, o, opposite, ho, acute⟩ :=
      (sharp.exists_opposite (H := H) hV pos small step nonneg fold (by linarith [Q_nonneg θ])).exists
    have h := period (a := u) (b := u + ι) Nat.prime_two pos (small.trans half) (by linarith)
    refine ⟨u, _, R.mem_cone ho.hasHeight, eq _ _ _ h ▸ R.isOpposite h ho.hasHeight opposite, R.stepHtLE ho,
      fun n a b hn _ le => ?_⟩
    have k := under ⟨step, nonneg, 2, Nat.prime_two, fun u => (fold u).trans_le (sub_le_self _ pos.le)⟩ hn le
    rw [eq _ _ _ k, R.inner_eq ho.hasHeight k]
    exact acute n a b le
  · intro n a b pos small _ short
    have h := sharp.heightAtMost_stairs hV pos.le
      (fits_of_period (a := a) (b := b) Nat.prime_two pos.le (small.trans half) (by linarith))
    rw [eq _ _ _ h.hasHeight]
    exact R.stepHtLE (h.mono (by linarith [mul_nonneg (pow_pos pos 3).le (Q_nonneg (block a b))]))
  · intro p n a b hp pos low lt short
    have h := period (a := a) (b := b) Nat.prime_two pos low.le (by linarith)
    have k := period (a := a + Real.log p) (b := b + Real.log p) Nat.prime_two pos low.le (by linarith)
    rw [eq _ _ _ h, eq _ _ _ k]
    exact R.congruentMod_smul h k hp (Real.exp_pos a).le fun s hs =>
      sharp.congruent_stairs hV hp pos low lt (by linarith [Real.log_two_gt_d9]) hs
  · intro p n a b hp pos low lt short
    have h := period hp pos low.le short.le
    have k := period hp pos low.le (add_le_add_left lt.le _)
    rw [eq _ _ _ h, eq _ _ _ k]
    refine (R.pairing_le h k hp (hV.apart_stairs X hp pos.le low.le lt.le short.le)).trans ?_
    rw [R.inner_eq h k, hV.inner_stairs_period X hp pos.le low.le lt.le short.le, mul_zero]
  · intro p n hp pos low
    obtain ⟨v, v', hv, hv', opposite, same, inner⟩ := hV.exists_vertical X hp pos.le low.le
    refine ⟨_, R.mem_cone hv.hasHeight, _, R.mem_cone hv'.hasHeight,
      R.isOpposite hv.hasHeight hv'.hasHeight opposite, R.stepHtLE hv, fun a => ?_, fun m a b hm room lt short => ?_⟩
    · have h := period (a := a) hp pos low.le le_rfl
      rw [eq _ _ _ h]
      exact R.congruentMod_smul h hv.hasHeight hp (Real.exp_pos a).le (same a)
    · replace short : b ≤ a + Real.log p := by linarith [half_lt_log_prime hp]
      have h := period hp hm (by linarith) short
      rw [eq _ _ _ h, R.inner_eq h hv.hasHeight, R.inner_eq h hv'.hasHeight, ← mass_stairs_eq hm.le lt.le]
      exact inner m a b hm.le room.le short

theorem exists_stairs_of_receives {G : Ground Λ} (R : Receives G.toBundle W X) {I : 𝓞 F} (sq : (I : F) ^ 2 = -1) :
    ∃ (Λ' : DepthSpace) (G' : Ground Λ') (φ : DepthHom Λ Λ'), G.IsIteratedLimit G' φ ∧
      Nonempty (FirstCurve.Stairs G'.toBundle (P.map φ)) := by
  obtain ⟨Λ', G', φ, later, ⟨R'⟩⟩ := exists_realises R
  exact ⟨Λ', G', φ, later, R'.nonempty_stairs (Heights.sharpHeights X sq)⟩

theorem exists_stairs {G : Ground Λ} {V : Places Λ} (h : G.ReceivesAll V) :
    ∃ (Λ' : DepthSpace) (G' : Ground Λ') (φ : DepthHom Λ Λ'), G.IsIteratedLimit G' φ ∧
      Nonempty (FirstCurve.Stairs G'.toBundle (V.primes.map φ)) := by
  obtain ⟨ζ, hζ⟩ : ∃ ζ : CyclotomicField 4 ℚ, IsPrimitiveRoot ζ 4 :=
    (CyclotomicField.isCyclotomicExtension 4 ℚ).1 rfl (by norm_num)
  obtain ⟨X, ⟨R⟩⟩ := h (CyclotomicField 4 ℚ) (Classical.arbitrary _)
  exact exists_stairs_of_receives R (I := ⟨ζ, hζ.isIntegral (by norm_num)⟩)
    (hζ.pow (a := 2) (b := 2) (by norm_num) rfl).eq_neg_one_of_two_right

end FontaineMazurTheory.Gaussian
