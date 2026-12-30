import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.CanonicalLifts.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.CanonicalLifts.HeisenbergLevelThree

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.CanonicalLifts₂
open Matrix
open ShtukaTheory.Abelian (Same HomologyBasisIndex intMat Family)
open ComplexMultiplication (Mx Tor cls act point Induces)
open SiegelFamily (Pts Frames)
open HeisFrame
open scoped Real

namespace FHeisAux
variable {g : ℕ}

theorem cls_add (a b : HomologyBasisIndex g → ℚ) : cls (a + b) = cls a + cls b := funext fun _ => by simp [cls]

theorem cls_neg (a : HomologyBasisIndex g → ℚ) : cls (-a) = -cls a := funext fun _ => by simp [cls]

theorem cls_zero : cls (0 : HomologyBasisIndex g → ℚ) = 0 := funext fun _ => by simp [cls]

def tc (b : HomologyBasisIndex g → ℤ) : Tor g := cls fun i => b i / 3

theorem integerVectorMap_add (b b' : HomologyBasisIndex g → ℤ) : tc (b + b') = tc b + tc b' := by
  rw [tc, tc, tc, ← cls_add]; congr 1; funext i; simp [add_div]

theorem tc_eq_zero_of_three_dvd {b : HomologyBasisIndex g → ℤ} (h : ∀ i, 3 ∣ b i) : tc b = 0 := funext fun i => by
  obtain ⟨k, hk⟩ := h i
  exact (AddCircle.coe_eq_zero_iff _).2 ⟨k, by simp [hk]⟩

theorem three_smul_tc (b : HomologyBasisIndex g → ℤ) : 3 • tc b = 0 := by
  rw [three_nsmul, ← integerVectorMap_add, ← integerVectorMap_add]
  exact tc_eq_zero_of_three_dvd fun i => ⟨b i, by simp only [Pi.add_apply]; ring⟩

theorem exists_tc_of_three_smul_eq_zero {c : Tor g} (h : 3 • c = 0) : ∃ b, tc b = c := by
  have : ∀ i, ∃ k : ℤ, (((k : ℚ) / 3 : ℚ) : AddCircle (1 : ℚ)) = c i := fun i => by
    have hi : 3 • c i = 0 := congrFun h i
    obtain ⟨q, hq⟩ := QuotientAddGroup.mk_surjective (c i)
    rw [← hq, ← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at hi
    obtain ⟨k, hk⟩ := hi
    refine ⟨k, hq ▸ congrArg _ ?_⟩
    simp only [zsmul_eq_mul, nsmul_eq_mul, mul_one, Nat.cast_ofNat] at hk
    rw [hk]; ring
  choose b hb using this
  exact ⟨b, funext hb⟩

theorem act_one (t : Tor g) : act 1 t = t := funext fun i => by simp [act, one_apply]

theorem act_neg_one (t : Tor g) : act (-1) t = -t := funext fun i => by simp [act, one_apply]

theorem intMat_one (a : HomologyBasisIndex g → ℝ) : intMat ℝ (1 : Mx g ℤ) *ᵥ a = a := by
  rw [intMat, Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec]

theorem intMat_neg_one (a : HomologyBasisIndex g → ℝ) : intMat ℝ (-1 : Mx g ℤ) *ᵥ a = -a := by
  rw [intMat, Matrix.map_neg _ Int.cast_neg, neg_mulVec, intMat_one]

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Family ℓ g} (Φ : Frames X 3) (z : Pts X)

theorem isPt_iff {t P} : IsPt X z t P ↔
    ∃ a, cls a = t ∧ ∃ s : ℂ, s ≠ 0 ∧ P = s • (Φ.fr z).θ ((Φ.fr z).Ω fun i => a i) := by
  refine exists_congr fun a => and_congr_right fun _ => ?_
  obtain ⟨ne, u, hu⟩ := Φ.theta z (X.period z fun i => a i)
  have u0 : u ≠ 0 := fun h => ne (by rw [hu, h, zero_smul])
  rw [Φ.period, point, hu]
  constructor
  · rintro ⟨h, s, rfl⟩
    exact ⟨s * u, fun e => h (by rw [smul_smul, e, zero_smul]), smul_smul _ _ _⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨smul_ne_zero hs ((Φ.fr z).ne _), s * u⁻¹, by rw [smul_smul, inv_mul_cancel_right₀ u0]⟩

theorem isPt_theta (a : HomologyBasisIndex g → ℚ) : IsPt X z (cls a) ((Φ.fr z).θ ((Φ.fr z).Ω fun i => a i)) :=
  (isPt_iff Φ z).2 ⟨a, rfl, 1, one_ne_zero, (one_smul _ _).symm⟩

theorem isPt_zero : IsPt X z 0 ((Φ.fr z).θ 0) := by
  have := isPt_theta Φ z 0
  rwa [cls_zero, show (fun i => (((0 : HomologyBasisIndex g → ℚ) i : ℚ) : ℝ)) = 0 from funext fun _ => Rat.cast_zero, map_zero] at this

variable {z} {ι : HomogeneousSquareMatrix X.n ℂ} {T : Tor g → HomogeneousSquareMatrix X.n ℂ}

theorem inv_of (c : Calc X) (m : FMoves) (h : Heis X z ι T) : Inv (Φ.fr z) ι := by
  have u : IsUnit ι := by
    have := h.symm 0 (smul_zero _)
    rw [mul_assoc, mul_assoc] at this
    exact IsUnit.of_mul_eq_one _ this
  have mv := (c.moves (s := -1) (L := -LinearMap.id) 0 z.2 z.2 isUnit_one.neg u fun a => by simp [intMat_neg_one]).2
    fun t P hP => by
      rw [cls_zero, add_zero] at hP
      rw [act_neg_one]
      exact h.neg t P hP
  rw [show (fun i => (((0 : HomologyBasisIndex g → ℚ) i : ℚ) : ℝ)) = 0 from funext fun _ => Rat.cast_zero] at mv
  obtain ⟨-, -, C, -, hC⟩ := m ℓ g X Φ z z _ _ _ mv
  simp only [intMat_neg_one, map_neg, map_zero, inner_zero_left, mul_zero, neg_zero, Complex.exp_zero, mul_one, add_zero] at hC
  have h0 := hC 0
  rw [map_zero, neg_zero, h.fix _ (isPt_zero Φ z)] at h0
  have e : C = 1 := smul_left_injective ℂ ((Φ.fr z).ne 0) (h0.symm.trans (one_smul _ _).symm)
  intro w
  obtain ⟨a, rfl⟩ := (X.period z).surjective w
  rw [hC, e, one_smul]

theorem transl_of (c : Calc X) (m : FMoves) (h : Heis X z ι T) (b) :
    (Φ.fr z).χ b ^ 2 = 1 ∧ Transl (Φ.fr z) (T (tc b)) (third (Φ.fr z) b) ((Φ.fr z).χ b) := by
  have h3 := h.cube _ (three_smul_tc b)
  have mv := (c.moves (s := 1) (L := LinearMap.id) (-fun i => (b i : ℚ) / 3) z.2 z.2 isUnit_one
    (IsUnit.of_pow_eq_one h3 (by norm_num)) fun a => by simp).2 fun t P hP => by
      have := h.add _ _ P (three_smul_tc b) hP
      rwa [cls_neg, tc, neg_add_cancel_right, ← act_one t] at this
  rw [show (fun i => (((-fun i => (b i : ℚ) / 3 : HomologyBasisIndex g → ℚ) i : ℚ) : ℝ)) = -fun i => (b i : ℝ) / 3 from funext fun _ => by simp] at mv
  obtain ⟨-, -, C, C0, hC⟩ := m ℓ g X Φ z z _ _ _ mv
  simp only [intMat_one, map_neg, map_add, ← Φ.period] at hC
  have t : Transl (Φ.fr z) (T (tc b)) (third (Φ.fr z) b)
      (C⁻¹ * Complex.exp (-(3 * π / 2 * inner ℂ (third (Φ.fr z) b) (third (Φ.fr z) b)))) := fun w => by
    obtain ⟨a, ha⟩ := (Φ.fr z).Ω.surjective (w + third (Φ.fr z) b)
    have := hC a
    rw [ha] at this
    change _ = (C * Complex.exp (-(3 * π * inner ℂ (-third (Φ.fr z) b) _))) • T (tc b) *ᵥ (Φ.fr z).θ (_ + -third (Φ.fr z) b) at this
    rw [add_neg_cancel_right] at this
    rw [this, smul_smul, mul_assoc C⁻¹, mul_mul_mul_comm, inv_mul_cancel₀ C0, mult, ← Complex.exp_add, ← Complex.exp_add,
      inner_neg_left, inner_add_right]
    ring_nf
    simp
  obtain ⟨s, e⟩ := t.normal (inv_of Φ c m h) h3 (h.symm _ (three_smul_tc b))
  exact ⟨s, e ▸ t⟩

include Φ in
theorem rules_of (c : Calc X) (m : FMoves) (h : Heis X z ι T) : Rules T := by
  have s := fun b => (transl_of Φ c m h b).1
  have t := fun b => (transl_of Φ c m h b).2
  refine ⟨?_, fun x x' hx hx' => ?_, fun x hx x0 => ?_⟩
  · have := t 0
    rw [tc_eq_zero_of_three_dvd (b := 0) fun i => dvd_zero 3, third_zero, chi_zero] at this
    exact this.unique (transl_one _)
  · obtain ⟨b, rfl⟩ := exists_tc_of_three_smul_eq_zero hx
    obtain ⟨b', rfl⟩ := exists_tc_of_three_smul_eq_zero hx'
    refine ⟨(Φ.fr z).χ b * (Φ.fr z).χ b' * phase (third (Φ.fr z) b) (third (Φ.fr z) b') * (Φ.fr z).χ (b + b'), ?_, ?_⟩
    · have six : ∀ a, (Φ.fr z).χ a ^ 6 = 1 := fun a => by rw [show 6 = 2 * 3 from rfl, pow_mul, s, one_pow]
      simp only [mul_pow, six, phase_pow, mul_one]
    · have := (t (b + b')).smul
        ((Φ.fr z).χ b * (Φ.fr z).χ b' * phase (third (Φ.fr z) b) (third (Φ.fr z) b') * (Φ.fr z).χ (b + b'))
      rw [mul_assoc _ ((Φ.fr z).χ (b + b')) ((Φ.fr z).χ (b + b')), ← pow_two, s, mul_one, integerVectorMap_add, third_add] at this
      exact ((t b).mul (t b')).unique this
  · obtain ⟨b, rfl⟩ := exists_tc_of_three_smul_eq_zero hx
    obtain ⟨i, hi⟩ := not_forall.1 fun hb => x0 (tc_eq_zero_of_three_dvd hb)
    obtain ⟨b', ω, hω, e⟩ := phase_comm (F := Φ.fr z) b i hi
    refine ⟨tc b', ω, three_smul_tc b', hω, ((t b).mul (t b')).unique ?_⟩
    have := ((t b').mul (t b)).smul ω
    rw [add_comm (third (Φ.fr z) b')] at this
    convert this using 1
    rw [e]; ring

theorem exists_heis (c : Calc X) (hc : AppellHumbert₂.StCount) (s : ∀ a, (Φ.fr z).χ a ^ 2 = 1) : ∃ ι T, Heis X z ι T := by
  obtain ⟨ι, i⟩ := exists_inv (Φ.fr z) hc Φ.card s
  have : ∀ x : Tor g, ∃ M : HomogeneousSquareMatrix X.n ℂ, 3 • x = 0 → ∃ b, tc b = x ∧ Transl (Φ.fr z) M (third (Φ.fr z) b) ((Φ.fr z).χ b) := fun x => by
    by_cases hx : 3 • x = 0
    · obtain ⟨b, hb⟩ := exists_tc_of_three_smul_eq_zero hx
      obtain ⟨M, hM⟩ := exists_transl (Φ.fr z) hc Φ.card b ((Φ.fr z).χ b)
      exact ⟨M, fun _ => ⟨b, hb, hM⟩⟩
    · exact ⟨1, fun h => absurd h hx⟩
  choose T hT using this
  refine ⟨ι, T, fun t P hP => ?_, fun P hP => ?_, fun x t P hx hP => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨a, rfl, u, hu, rfl⟩ := (isPt_iff Φ z).1 hP
    refine (isPt_iff Φ z).2 ⟨-a, cls_neg a, u, hu, ?_⟩
    rw [mulVec_smul, i, ← map_neg]
    congr 3
    funext k
    simp
  · obtain ⟨-, u, rfl⟩ := (c.same z.2 hP (isPt_zero Φ z)).2 rfl
    rw [mulVec_smul, i, neg_zero]
  · obtain ⟨b, hb, t⟩ := hT x hx
    obtain ⟨a, rfl, u, hu, rfl⟩ := (isPt_iff Φ z).1 hP
    refine (isPt_iff Φ z).2 ⟨a + fun k => (b k : ℚ) / 3, hb ▸ cls_add a _,
      u * ((Φ.fr z).χ b * mult (third (Φ.fr z) b) ((Φ.fr z).Ω fun k => a k)),
      mul_ne_zero hu (mul_ne_zero (chi_ne _ b) (Complex.exp_ne_zero _)), ?_⟩
    rw [mulVec_smul, t, smul_smul, third, ← map_add]
    congr 3
    funext k
    simp
  · obtain ⟨b, -, t⟩ := hT x hx
    rw [t.cube, ← pow_succ, show 3 + 1 = 2 * 2 from rfl, pow_mul, s, one_pow, one_smul]
  · obtain ⟨b, -, t⟩ := hT x hx
    rw [t.symm i, s, one_smul]

end FHeisAux

open FHeisAux in
theorem fHeis (hcalc : TorsionPointCalculus) (m : FMoves) (hc : AppellHumbert₂.StCount) : SymmetricBundleHeisenbergGroup := by
  intro ℓ _ g X Φ z
  have c : Calc X := hcalc ℓ g X Φ
  refine ⟨fun s => ?_, fun ι T h => ⟨fun b => (transl_of Φ c m h b).1, rules_of Φ c m h, fun a P hP => ?_,
    fun ι' T' h' => ⟨(inv_of Φ c m h').unique (inv_of Φ c m h), fun x hx => ?_⟩⟩⟩
  · obtain ⟨ι, T, h⟩ := exists_heis Φ c hc s
    exact ⟨ι, T, h, rules_of Φ c m h⟩
  · obtain ⟨-, u, rfl⟩ := (c.same z.2 hP (isPt_theta Φ z _)).2 rfl
    rw [show (fun i => (((a i : ℚ) / 2 : ℚ) : ℝ)) = fun i => (a i : ℝ) / 2 from funext fun _ => by simp, mulVec_smul,
      (inv_of Φ c m h).half a (transl_of Φ c m h a).1, smul_comm]
  · obtain ⟨b, rfl⟩ := exists_tc_of_three_smul_eq_zero hx
    exact (transl_of Φ c m h' b).2.unique (transl_of Φ c m h b).2

end AbelianMotives.ClassicalResults₂.CanonicalLifts₂
