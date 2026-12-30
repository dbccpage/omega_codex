import Gln.GaussianModel.SteinbergForms.Leaf.FarguesFontaineCurve.Tilt
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.WittVector.Compare
import Mathlib.RingTheory.Valuation.ExtendToLocalization

noncomputable section
namespace SteinbergForms.Leaf
open SteinbergRankThree.Datum (ℓ)
open Filter
open scoped NNReal Topology
namespace Curve
variable [SteinbergRankThree.Datum] {ρ : ℝ}

abbrev Formal := MonoidAlgebra ℚ_[ℓ] Tilted
def sym : Tilted →* Formal := MonoidAlgebra.of _ _

structure Fit (ρ : ℝ) (v : Valuation Formal ℝ≥0) : Prop where
  pos : 0 < ρ
  scalar (c : ℚ_[ℓ]) : v (algebraMap _ _ c) = ‖c‖₊ ^ ρ
  val (a) : v (sym a) = ‖a‖₊
  add (a b) : v (sym (a + b) - (sym a + sym b)) ≤ pw ρ * max ‖a‖₊ ‖b‖₊

theorem exists_small : ∃ a : Tilted, ‖a‖₊ = pw 1 :=
  (untilt_surjective ℓ).imp fun a h => by rw [← nnnorm_untilt, h, nnnorm_ell']

namespace Witt
open WittVector (teichmuller)

def O : Subring Tilted := NormedField.valuation.integer
instance : PerfectRing O ℓ := .ofSurjective _ _ fun a =>
  have ⟨b, h⟩ := a.1.exists_root
  ⟨⟨b, (pow_le_one_iff (x := ‖b‖₊) prime.ne_zero).1 (by rw [← nnnorm_pow, h]; exact a.2)⟩, Subtype.ext h⟩
abbrev W := WittVector ℓ O

theorem exists_tail (x : W) : ∃ y, x = teichmuller ℓ (x.coeff 0) + ℓ * y := by
  simp only [← sub_eq_iff_eq_add']
  refine Ideal.mem_span_singleton.1 ?_
  rw [← WittVector.ker_constantCoeff, RingHom.mem_ker, map_sub]; exact sub_self _
theorem split (x : W) : ∃ (a : O) (y : W), x = teichmuller ℓ a + ℓ * y := ⟨_, exists_tail x⟩
def tail (x : W) : W := (exists_tail x).choose
theorem head_eq (a : O) (y : W) : (teichmuller ℓ a + ℓ * y : W).coeff 0 = a := by
  rw [WittVector.add_coeff_zero, mul_comm, WittVector.mul_charP_coeff_zero, add_zero]; rfl
theorem tail_eq (a : O) (y : W) : tail (teichmuller ℓ a + ℓ * y) = y := by
  have := (exists_tail (teichmuller ℓ a + ℓ * y)).choose_spec.symm
  rwa [← tail, head_eq, add_right_inj, mul_right_inj' (WittVector.p_nonzero ℓ O)] at this

def N (π : ℝ≥0) (x : W) : ℝ≥0 := ⨆ n, π ^ n * ‖((tail^[n] x).coeff 0).1‖₊
variable {π : ℝ≥0} (h : π < 1) (a b : O) (x y : W)
include h

theorem N_le : N π x ≤ 1 := ciSup_le fun _ => mul_le_one' (pow_le_one' h.le _) (Subtype.prop (p := (· ∈ O)) _)
theorem N_eq : N π (teichmuller ℓ a + ℓ * y) = max ‖a.1‖₊ (π * N π y) := by
  have l (x n) : π ^ n * ‖((tail^[n] x).coeff 0).1‖₊ ≤ N π x := le_ciSup (f := fun n => π ^ n * ‖((tail^[n] x).coeff 0).1‖₊)
    ⟨1, Set.forall_mem_range.2 fun _ => mul_le_one' (pow_le_one' h.le _) (Subtype.prop (p := (· ∈ O)) _)⟩ n
  refine le_antisymm (ciSup_le ?_) (max_le ?_ ?_)
  · rintro (_ | n)
    · rw [Function.iterate_zero_apply, head_eq]; simp
    · grw [Function.iterate_succ_apply, tail_eq, pow_succ', mul_assoc, l]; simp
  · grw [← l _ 0, Function.iterate_zero_apply, head_eq]; simp
  · rw [N, NNReal.mul_iSup]; refine ciSup_le fun n => ?_
    grw [← l _ (n + 1), Function.iterate_succ_apply, tail_eq, pow_succ', mul_assoc]
theorem N_ell : N π (ℓ * y) = π * N π y := by simpa using N_eq h 0 y
theorem N_zero : N π 0 = 0 := eq_zero_of_mul_eq_self_left h.ne (by simpa using (N_ell h 0).symm)
theorem N_teich : N π (teichmuller ℓ a * x) ≤ ‖a.1‖₊ * N π x := le_of_pow h fun n => by
  induction n generalizing x with
  | zero => simp [N_le h]
  | succ n i =>
    obtain ⟨b, x, rfl⟩ := split x
    grw [mul_add, ← map_mul, mul_left_comm, N_eq h, N_eq h, i]
    simp only [mul_max, pow_succ', Subring.coe_mul, nnnorm_mul, max_assoc, mul_left_comm π, le_rfl]
theorem carry : ∃ w, teichmuller ℓ a + teichmuller ℓ b = teichmuller ℓ (a + b) + ℓ * w ∧ N π w ≤ max ‖a.1‖₊ ‖b.1‖₊ := by
  wlog l : ‖b.1‖₊ ≤ ‖a.1‖₊ generalizing a b
  · rw [add_comm, add_comm a, max_comm]; exact this b a (le_of_not_ge l)
  obtain ⟨c, rfl⟩ : a ∣ b := (Valuation.integer.integers NormedField.valuation).dvd_of_le l
  obtain ⟨w, e⟩ := exists_tail (1 + teichmuller ℓ c)
  rw [show (1 + teichmuller ℓ c).coeff 0 = 1 + c by simp [WittVector.add_coeff_zero]] at e
  refine ⟨teichmuller ℓ a * w, ?_, by grw [N_teich h, N_le h]; simp⟩
  rw [← mul_one_add a, map_mul, map_mul]; linear_combination teichmuller ℓ a * e
theorem N_add : N π (x + y) ≤ max (N π x) (N π y) := le_of_pow h fun n => by
  induction n generalizing x y with
  | zero => simp [N_le h]
  | succ n i =>
    obtain ⟨a, x, rfl⟩ := split x
    obtain ⟨b, y, rfl⟩ := split y
    obtain ⟨w, e, l⟩ := carry h a b
    grw [add_add_add_comm, e, add_assoc, ← mul_add, ← mul_add, N_eq h, N_eq h, N_eq h, i, i]
    simp only [mul_max, pow_succ']
    have := mul_le_of_le_one_of_le h.le l
    have : ‖(a + b).1‖₊ ≤ _ := IsUltrametricDist.nnnorm_add_le_max a.1 b.1
    order
theorem N_mul_le : N π (x * y) ≤ N π x * N π y := le_of_pow h fun n => by
  induction n generalizing x with
  | zero => simp [N_le h]
  | succ n i =>
    obtain ⟨a, x, rfl⟩ := split x
    grw [N_eq h, add_mul, N_add h, N_teich h, mul_assoc, N_ell h, i]
    simp only [mul_max, max_mul, pow_succ', max_assoc, mul_assoc, le_rfl]
theorem N_mul : N π (x * y) = N π x * N π y := (N_mul_le h x y).antisymm <| le_of_pow h fun n => by
  induction n generalizing x y with
  | zero => simp [mul_le_one' (N_le h x) (N_le h y)]
  | succ n i =>
    have k (a : O) (x y) (l : ‖a.1‖₊ < π * N π x) :
        N π (teichmuller ℓ a + ℓ * x) * N π y ≤ max (N π ((teichmuller ℓ a + ℓ * x) * y)) (π ^ (n + 1)) := by
      rcases eq_zero_or_pos (N π y) with o | o
      · simp [o]
      have s := N_add h ((teichmuller ℓ a + ℓ * x) * y) (-1 * (teichmuller ℓ a * y))
      grw [N_mul_le h (-1), N_le h (-1), N_teich h, one_mul, show _ * y + _ = ℓ * (x * y) by ring, N_ell h] at s
      have t := mul_le_mul' (le_refl π) (i x y)
      rw [mul_max, ← pow_succ', ← mul_assoc] at t
      have := mul_lt_mul_of_pos_right l o
      rw [N_eq h, max_eq_right l.le]; order
    obtain ⟨a, x, rfl⟩ := split x
    obtain ⟨b, y, rfl⟩ := split y
    rcases lt_or_ge ‖a.1‖₊ (π * N π x) with p | p
    · exact k _ _ _ p
    rcases lt_or_ge ‖b.1‖₊ (π * N π y) with q | q
    · rw [mul_comm, mul_comm (_ + _)]; exact k _ _ _ q
    rw [show (_ + _) * (_ + _) = teichmuller ℓ (a * b) + ℓ * (teichmuller ℓ a * y + x * (teichmuller ℓ b + ℓ * y)) by rw [map_mul]; ring]
    rw [N_eq h, N_eq h, N_eq h]; simp [p, q]

def val : Valuation W ℝ≥0 := ⟨⟨⟨N π, N_zero h⟩, by simpa [N_zero h] using N_eq h 1 0, N_mul h⟩, N_add h⟩
theorem val_teich : val h (teichmuller ℓ a) = ‖a.1‖₊ := show N π _ = _ by simpa [N_zero h] using N_eq h a 0
theorem val_ell : val h ℓ = π := by simpa using show val h (ℓ * 1) = π * val h 1 from N_ell h 1
end Witt

open SteinbergForms.Leaf.Curve.Witt in
theorem exists_gaussNorm_nnnorm_digit_le (p : 0 < ρ) : ∃ v, Fit ρ v ∧ ∀ a, ∀ x ∈ AddSubmonoid.closure (Set.range sym), ‖a‖₊ ≤ v (sym a + ℓ * x) := by
  have h := powNeg_lt_one_iff.2 p
  obtain ⟨L, _, j, w, e, u⟩ : ∃ (L : Type) (_ : CommRing L) (j : W →+* L) (w : Valuation L ℝ≥0), (∀ x, w (j x) = val h x) ∧ ∀ x, val h x ≠ 0 → IsUnit (j x) :=
    ⟨Localization (val h).supp.primeCompl, inferInstance, algebraMap _ _, (val h).extendToLocalization le_rfl _, by simp,
      fun x o => IsLocalization.map_units _ (⟨x, o⟩ : (val h).supp.primeCompl)⟩
  have i : ℤ_[ℓ] →+* W := (WittVector.map (ZMod.castHom dvd_rfl O)).comp (WittVector.fromPadicInt ℓ)
  have vi (c) : val h (i c) = ‖(c : ℚ_[ℓ])‖₊ ^ ρ := by
    rcases eq_or_ne c 0 with rfl | o
    · simp [p.ne']
    have a (u : ℤ_[ℓ]ˣ) : val h (i u) = 1 := eq_one_of_one_le_mul_left (b := val h (i ↑u⁻¹)) (N_le h _) (N_le h _) (by simp [← map_mul])
    have b (u : ℤ_[ℓ]ˣ) : ‖(u : ℚ_[ℓ])‖₊ = 1 := NNReal.eq (PadicInt.norm_units u)
    rw [PadicInt.unitCoeff_spec o]; simp only [map_mul, map_pow, map_natCast, PadicInt.coe_mul, nnnorm_mul, a, b]
    simp [val_ell, nnnorm_ell, negPower_pow, negPower_rpow, mul_comm]
  obtain ⟨q, qi⟩ : ∃ q : ℚ_[ℓ] →+* L, ∀ c : ℤ_[ℓ], q c = j (i c) := ⟨_, IsLocalization.lift_eq (M := nonZeroDivisors ℤ_[ℓ]) (S := ℚ_[ℓ]) (g := j.comp i)
    fun c => u _ (by simp [vi])⟩
  obtain ⟨T, t⟩ : ∃ T : Tilted →* L, ∀ a : O, T a = j (WittVector.teichmuller ℓ a) := by
    have : IsFractionRing O Tilted := (Valuation.integer.integers NormedField.valuation).isFractionRing
    exact ⟨_, (IsLocalization.toLocalizationMap (nonZeroDivisors O) Tilted).lift_eq (g := j.toMonoidHom.comp (WittVector.teichmuller ℓ))
      fun c => u _ (by simp [val_teich])⟩
  obtain ⟨Φ, s, c⟩ : ∃ Φ : Formal →+* L, (∀ a, Φ (sym a) = T a) ∧ ∀ c, Φ (algebraMap _ _ c) = q c :=
    let := q.toAlgebra; ⟨(MonoidAlgebra.lift ℚ_[ℓ] _ _ T).toRingHom, MonoidAlgebra.lift_of T, AlgHom.commutes _⟩
  have ev (a : Tilted) : ∀ᶠ d in 𝓝 0, d * a ∈ O := ((continuous_mul_const a).nnnorm.tendsto' 0 0 (by simp)).eventually_le_const one_pos
  have ex {P : Tilted → Prop} (k : ∀ᶠ d in 𝓝 0, P d) : ∃ d, 0 < ‖d‖₊ ∧ P d := by
    obtain ⟨a, e⟩ := exists_small
    obtain ⟨n, k⟩ := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (show ‖a‖₊ < 1 by simp [e])).eventually k).exists
    exact ⟨_, by simp [e], k⟩
  have wt (a) : w (T a) = ‖a‖₊ := by
    obtain ⟨d, o, m, n⟩ := ex ((ev 1).and (ev a))
    have k (a : O) : w (T a) = ‖a.1‖₊ := by rw [t, e, val_teich]
    simpa [k ⟨d, by simpa using m⟩, nnnorm_pos.1 o] using k ⟨_, n⟩
  refine ⟨w.comap Φ, ⟨p, fun x => ?_, by simp [s, wt], fun a b => ?_⟩, fun a x m => ?_⟩
  · obtain ⟨a, b, m, rfl⟩ := IsFractionRing.div_surjective ℤ_[ℓ] x
    rw [Valuation.comap_apply, c, ← w.comap_apply q, Valuation.map_div]; simp [qi, e, vi, NNReal.div_rpow]
  · obtain ⟨d, o, m, n⟩ := ex ((ev a).and (ev b))
    obtain ⟨z, k, l⟩ := carry h ⟨_, m⟩ ⟨_, n⟩
    have k := congr(j $k)
    simp only [map_add, ← t, Subring.coe_add, ← mul_add, map_mul] at k
    refine le_of_mul_le_mul_left ?_ o
    rw [mul_left_comm, mul_max, ← nnnorm_mul, ← nnnorm_mul, ← wt d, Valuation.comap_apply, ← map_mul,
      show T d * Φ _ = -(j ℓ * j z) by simp only [map_sub, map_add, s]; linear_combination -k, Valuation.map_neg, map_mul, e, e, val_ell]
    exact mul_le_mul' le_rfl l
  · have : ∀ᶠ d in 𝓝 0, T d * Φ x ∈ j.range := by
      induction m using AddSubmonoid.closure_induction with
      | mem x m => obtain ⟨a, rfl⟩ := m; exact (ev a).mono fun d m => ⟨_, (t ⟨_, m⟩).symm.trans (by simp [s])⟩
      | zero => simp only [map_zero, mul_zero, zero_mem, eventually_true]
      | add x y _ _ a b => filter_upwards [a, b] with d a b; rw [map_add, mul_add]; exact add_mem a b
    obtain ⟨d, o, m, z, k⟩ := ex ((ev a).and this)
    refine le_of_mul_le_mul_left ?_ o
    rw [← nnnorm_mul, ← wt d, Valuation.comap_apply, ← map_mul, show T d * Φ _ = j (WittVector.teichmuller ℓ (⟨_, m⟩ : O) + ℓ * z) by
      simp only [map_add, map_mul, ← t, s, k, map_natCast]; ring, e]
    exact (le_max_left ..).trans (N_eq h ⟨_, m⟩ z).ge

end Curve
end SteinbergForms.Leaf
