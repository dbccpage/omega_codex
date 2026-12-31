import Gln.Reciprocity.FontaineMazur.DeRham.Algebraic.Roots.DegreeOnePrimes
import Gln.Reciprocity.FontaineMazur.DeRham.Algebraic.Roots.ResultantBounds
import Gln.ForMathlib.Height.Discriminant
import Gln.ForMathlib.Height.Roots

open Polynomial Finset Real NumberField Module

namespace FontaineMazurTheory.DeRham.Algebraic.Roots

variable {f : ℤ[X]} {D H j l : ℕ}

theorem log_le_of_abs_le {M : ℤ} (le : |M| ≤ 2 ^ H) : log M ≤ H := by
  obtain rfl | ne := eq_or_ne M 0
  · simp
  rw [← log_abs]
  refine (log_le_log (y := 2 ^ H) (by positivity) (mod_cast le)).trans ?_
  rw [log_pow]; exact mul_le_of_le_one_right (by positivity) (by linarith [log_two_lt_d9])

theorem exists_field (h : Irreducible f) (pos : 0 < f.natDegree) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (α : F), aeval α f = 0 ∧ finrank ℚ F ≤ f.natDegree ∧
      IntermediateField.adjoin ℚ {α} = ⊤ := by
  have irreducible := Fact.mk (irreducible_map h pos)
  refine ⟨AdjoinRoot (f.map (algebraMap ℤ ℚ)), inferInstance, inferInstance, .root _, ?_, ?_, ?_⟩
  · rw [← AdjoinRoot.eval₂_root (f.map (algebraMap ℤ ℚ)), eval₂_map, aeval_def]; congr 1
  · convert (AdjoinRoot.powerBasis irreducible.1.ne_zero).finrank.trans_le natDegree_map_le
  · convert! IntermediateField.adjoin_root_eq_top (f.map (algebraMap ℤ ℚ))

variable {F : Type} [Field F] [NumberField F] {α : F}

theorem height_le (ne : f ≠ 0) (h : f ∈ polyBox D H) (root : aeval α f = 0) : absLogHeight₁ α ≤ D * H + D := by
  refine (absLogHeight₁_le_of_isRoot (P := f.map (algebraMap ℤ F))
    ((Polynomial.map_ne_zero_iff (RingHom.injective_int _)).2 ne) (by rwa [IsRoot, eval_map_algebraMap])).trans
    (add_le_add ?_ ((log_le_self (by positivity)).trans (mod_cast natDegree_map_le.trans h.1.le)))
  refine (absLogHeight_le_affineLogHeight _).trans ((affineLogHeight_le_sum _).trans
    ((sum_le_card_nsmul _ _ (H : ℝ) fun i _ => ?_).trans ?_))
  · rw [coeff_map, eq_intCast, absLogHeight₁_intCast]; exact log_le_of_abs_le (h.2 _)
  · rw [card_univ, Fintype.card_fin, nsmul_eq_mul]; gcongr; exact natDegree_map_le.trans_lt h.1

theorem exists_root [Fact l.Prime] (root : aeval α f = 0) (φ : 𝓞 F →+* ZMod l) (ne : (f.leadingCoeff : ZMod l) ≠ 0) :
    ∃ r : ZMod l, aeval r f = 0 := by
  let a : 𝓞 F := ⟨_, isIntegral_leadingCoeff_smul f α root⟩
  have ha : aeval a (f.scaleRoots f.leadingCoeff) = 0 := RingOfIntegers.coe_injective <| by
    rw [← aeval_algebraMap_apply, map_zero, ← scaleRoots_aeval_eq_zero (r := f.leadingCoeff) root, ← Algebra.smul_def]; rfl
  have key := scaleRoots_eval₂_mul (p := f) (algebraMap ℤ (ZMod l)) (φ a / f.leadingCoeff) f.leadingCoeff
  rw [eq_intCast, mul_div_cancel₀ _ ne, ← aeval_def, ← aeval_def, ← φ.toIntAlgHom_apply, aeval_algHom_apply, ha,
    map_zero] at key
  exact ⟨_, (mul_eq_zero.1 key.symm).resolve_left (pow_ne_zero _ ne)⟩

open Classical in
theorem exists_common_prime {t : Finset ℤ[X]} {P : ℕ → Prop} (large : 100 ≤ j) (pos : 0 < D)
    (size : 2 * D ^ 2 * (D * H + D + 1) ≤ 2 ^ j) (degree : 1000 * D * j ≤ 2 ^ j) (card : #t = 20 * D ^ 2)
    (h : ∀ f ∈ t, Irreducible f ∧ 0 < f.natDegree ∧ f ∈ polyBox D H) (few : OutsideFewPrimes (2 ^ j) P)
    (lead : ∀ l, P l → ∀ f ∈ t, (f.leadingCoeff : ZMod l) ≠ 0) :
    ∃ l ≤ 2 ^ (18 * j), l.Prime ∧ P l ∧ D ≤ #{f ∈ t | ∃ r : ZMod l, aeval r f = 0} := by
  by_contra! not
  set A := {l ∈ Iic (2 ^ (18 * j)) | l.Prime ∧ P l} with hA
  have each : ∀ f ∈ t, 1 / 10 ≤ D * ∑ l ∈ A, if ∃ r : ZMod l, aeval r f = 0 then share j l else 0 := fun f hf => by
    obtain ⟨irreducible, pos, box⟩ := h f hf
    obtain ⟨F, _, _, α, root, le, top⟩ := exists_field irreducible pos
    replace le := le.trans box.1.le
    rw [← sum_filter]
    refine (le_sum_share (F := F) large ?_ (by grw [le, degree]) few fun l hl prime hP ⟨φ⟩ => ?_).trans
      (mul_le_mul_of_nonneg_right (mod_cast le) (sum_nonneg fun _ _ => share_nonneg ..))
    · refine (log_abs_discr_le_of_generators_height_le top (H := D * H + D) (by positivity)
        (by simpa using height_le irreducible.ne_zero box root)).trans ?_
      grw [le]; exact_mod_cast size
    · have := Fact.mk prime
      exact mem_filter.2 ⟨mem_filter.2 ⟨mem_Iic.2 hl, prime, hP⟩, exists_root root φ (lead l hP f hf)⟩
  have total := card_nsmul_le_sum _ _ _ each
  rw [← mul_sum, sum_comm, card, nsmul_eq_mul] at total
  have hD : (1 : ℝ) ≤ D := mod_cast pos
  have : ∀ l ∈ A, (∑ f ∈ t, if ∃ r : ZMod l, aeval r f = 0 then share j l else 0) ≤ (D - 1) * share j l := fun l hl => by
    simp only [hA, mem_filter, mem_Iic] at hl
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (le_sub_iff_add_le.2 (mod_cast not l hl.1 hl.2.1 hl.2.2)) (share_nonneg ..)
  have nonneg := sub_nonneg.2 hD
  grw [sum_le_sum this, ← mul_sum, sum_share_le large] at total
  push_cast at total
  linarith

theorem outsideFewPrimes_cast {M : ℤ} {B : ℕ} (ne : M ≠ 0) (le : |M| ≤ 2 ^ B) :
    OutsideFewPrimes B fun l => (M : ZMod l) ≠ 0 := by
  refine ⟨M.natAbs, by omega, ?_, fun l _ h => by dsimp only; rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd]⟩
  simpa using log_le_of_abs_le le

theorem exists_residues {t : Finset ℤ[X]} (large : 10 ^ 5 ≤ H) (pos : 0 < D) (le : D ≤ H) (card : #t = 20 * D ^ 2)
    (h : ∀ f ∈ t, Irreducible f ∧ 0 < f.natDegree ∧ f ∈ polyBox D H) (distinct : ∀ f ∈ t, ∀ g ∈ t, f ∣ g → f = g) :
    ∃ l ≤ H ^ 252, l.Prime ∧ ∃ s : Finset (ZMod l), D ≤ #s ∧
      ∀ r ∈ s, ∃ f ∈ t, aeval r f = 0 ∧ aeval r (derivative f) ≠ 0 := by
  classical
  obtain ⟨i, lower, upper, self⟩ : ∃ i, H ≤ 2 ^ i ∧ 2 ^ i ≤ H ^ 2 ∧ i ≤ H :=
    ⟨Nat.log 2 H + 1, (Nat.lt_pow_succ_log_self one_lt_two H).le,
      by have := Nat.pow_log_le_self 2 (x := H) (by omega); rw [pow_succ]; nlinarith, Nat.log_lt_self 2 (by omega)⟩
  have one : 1 ≤ H := by omega
  have room {k} (hk : k ≤ 6) : 10 ^ 5 * H ^ k ≤ 2 ^ (7 * i) := by
    rw [pow_mul']; grw [large, hk, ← lower, ← pow_succ']
  let other (f g : ℤ[X]) := if f = g then derivative f else g
  have few (x : t × t) : OutsideFewPrimes (H + (6 * (H + H) ^ 2 : ℕ)) fun l =>
      (x.1.1.leadingCoeff : ZMod l) ≠ 0 ∧ ((x.1.1.resultant (other x.1 x.2) : ℤ) : ZMod l) ≠ 0 := by
    obtain ⟨⟨f, hf⟩, g, hg⟩ := x
    obtain ⟨irreducible, pos, box⟩ := h f hf
    refine (outsideFewPrimes_cast (leadingCoeff_ne_zero.2 irreducible.ne_zero) (box.2 _)).and
      (outsideFewPrimes_cast (resultant_ne_zero irreducible pos ?_)
        (abs_resultant_le (polyBox_mono box (by omega)) ?_ (by omega))) <;> dsimp only [other] <;> split_ifs with eq
    · simpa using pos.ne'
    · exact mt (distinct f hf g hg) eq
    · exact polyBox_mono (derivative_mem_polyBox box) (by omega)
    · exact polyBox_mono (h g hg).2.2 (by omega)
  have sq : H ≤ H ^ 2 := Nat.le_self_pow two_ne_zero _
  obtain ⟨l, hl, prime, good, many⟩ := exists_common_prime (j := 7 * i)
    (by have := (Nat.pow_le_pow_iff_right one_lt_two (n := 15) (m := i)).1 (by omega); omega) pos
    (le_trans (b := 2 * H ^ 2 * (3 * H ^ 2)) (by gcongr; nlinarith) (by linarith [room (k := 4) (by omega), (H ^ 4).zero_le]))
    (by grw [← room (k := 2) (by omega), le, self]; linarith) card h
    ((OutsideFewPrimes.forall few).mono (by
      rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_coe, card, nsmul_eq_mul]; norm_cast
      exact le_trans (b := 20 * H ^ 2 * (20 * H ^ 2) * (25 * H ^ 2)) (by gcongr; linarith)
        (by linarith [room le_rfl, (H ^ 6).zero_le])) fun _ => id)
    fun l hl f hf => (hl (⟨f, hf⟩, ⟨f, hf⟩)).1
  have apart {f g} (hf : f ∈ t) (hg : g ∈ t) {r : ZMod l} (root : aeval r f = 0) : aeval r (other f g) ≠ 0 :=
    mt (cast_resultant_eq_zero (h f hf).2.1 root) (good (⟨f, hf⟩, ⟨g, hg⟩)).2
  have : ∀ f ∈ {f ∈ t | ∃ r : ZMod l, aeval r f = 0}, ∃ r : ZMod l, f ∈ t ∧ aeval r f = 0 := by simp
  choose! r mem root using this
  refine ⟨l, hl.trans ?_, prime, _, many.trans (card_image_of_injOn (f := r) fun f hf g hg eq => ?_).ge, ?_⟩
  · rw [← mul_assoc, pow_mul']; grw [upper, ← pow_mul]; norm_num
  · by_contra ne
    exact apart (mem f hf) (mem g hg) (root f hf) (by simpa only [other, if_neg ne, eq] using root g hg)
  · refine forall_mem_image.2 fun f hf => ⟨f, mem f hf, root f hf, ?_⟩
    simpa only [other, if_pos] using apart (mem f hf) (mem f hf) (root f hf)

theorem exists_lift [Fact l.Prime] {r : ZMod l} (root : aeval r f = 0) (simple : aeval r (derivative f) ≠ 0) (k : ℕ) :
    ∃ (z : ℤ_[l]) (y : ℤ), aeval z f = 0 ∧ (l : ℤ_[l]) ^ k ∣ z - y ∧ (y : ZMod l) = r := by
  have small (x : ℤ_[l]) : ‖x‖ < 1 ↔ PadicInt.toZMod x = 0 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]
  obtain ⟨a, rfl⟩ := ZMod.ringHom_surjective (PadicInt.toZMod (p := l)) r
  rw [← RingHom.toIntAlgHom_apply, aeval_algHom_apply] at root simple
  have unit := (PadicInt.norm_le_one _).eq_of_not_lt ((small _).not.2 simple)
  obtain ⟨z, hz, near, -⟩ := hensels_lemma (F := f) (a := a) (by rwa [unit, one_pow, small])
  have close := Ideal.mem_span_singleton.1 (z.appr_spec (k + 1))
  rw [unit, small, map_sub, sub_eq_zero] at near
  refine ⟨z, z.appr (k + 1), hz, by simpa using (pow_dvd_pow _ k.le_succ).trans close, .symm ?_⟩
  simpa [near, sub_eq_zero] using _root_.map_dvd PadicInt.toZMod close

end FontaineMazurTheory.DeRham.Algebraic.Roots
