import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableLattices.IdempotentComponents

open scoped Matrix
open PadicHodge PadicHodge.Z BreuilKisin SemistableCompatibility.IdempotentSumCyclicRecursion SemistableCompatibility.SmoothElementsIdempotents SemistableCompatibility.CyclicConjugationIterate SemistableCompatibility.RootsScalingFieldAdjunction SemistableCompatibility.ScalarFamilyRecursion SemistableCompatibility.MatrixLiftToSubfield SemistableCompatibility.GeneralLinearOfMatrix SemistableCompatibility.ScalarFamilyAtPoints SemistableCompatibility.ParameterCommutingUnits SemistableCompatibility.ComponentDataExistence
  SemistableCompatibility.ParameterPointValues SemistableCompatibility.FrobeniusTypeParts

namespace SemistableCompatibility.CurveStartParameters
noncomputable section
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

def sig (Xn : ℕ → Qp p) (l : ℕ) : Qp p := ∏ j ∈ Finset.range l, Xn j

theorem map_alF_eq_pow_mul_prod {A K : Type} [CommRing A] [CommRing K] (f : A →+* K) (P : A) (g k : ℕ) (ν : ℕ → A) (ν'' : A)
    (Xn : ℕ → K) (l : ℕ) (hl : l ≤ m) (hk : l * k ≤ g) (h : ∀ j < m, f (ν j * ν'') = f P ^ k * Xn j) :
    f (alF P g k ν ν'' l) = f P ^ g * ∏ j ∈ Finset.range l, Xn j := by
  unfold alF
  rw [map_mul, map_pow, map_prod, Finset.prod_congr rfl fun j hj => h j (by simp at hj; omega),
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← pow_mul, ← mul_assoc, ← pow_add]
  congr 2; rw [mul_comm k l]; omega

theorem exists_factorisation_parameters (L : PadicCoeffField p) (Xn : ℕ → Qp p) (iX : ∀ j, Xn j ∈ L) (X0 : ∀ j, Xn j ≠ 0) (hX1 : sig Xn m = 1) :
    ∃ M : ℕ, ∀ g, M < g → ∃ αh βh : ℕ → OE L, (∀ l ≤ m, (αh l : Qp p) = (p : Qp p) ^ g * sig Xn l) ∧
      (∀ l ≤ m, αh l * βh l = (p : OE L) ^ (2 * g) ∧ (p : OE L) ∣ αh l ∧ (p : OE L) ∣ βh l) ∧
      βh 0 = (p : OE L) ^ g ∧ αh m = (p : OE L) ^ g := by
  have s0 : ∀ l, sig Xn l ≠ 0 := fun l => Finset.prod_ne_zero_iff.2 fun j _ => X0 j
  have sL : ∀ l, sig Xn l ∈ L := fun l => prod_mem fun j _ => iX j
  obtain ⟨M, hM⟩ := ex_scale_fin (fun l : Fin (m + 1) => sig Xn l)
  obtain ⟨M', hM'⟩ := ex_scale_fin (fun l : Fin (m + 1) => (sig Xn l)⁻¹)
  refine ⟨M + M', fun g hg => ?_⟩
  have pL := p_mem L
  let a0 : ℕ → OE L := fun l => if h : l ≤ m then liftToRingOfIntegers L _ (mul_mem (pow_mem pL M) (sL l)) (hM ⟨l, by omega⟩) else 0
  let b0 : ℕ → OE L := fun l => if h : l ≤ m then liftToRingOfIntegers L _ (mul_mem (pow_mem pL M') (inv_mem (sL l)))
    (hM' ⟨l, by omega⟩) else 0
  have ha0 : ∀ l ≤ m, (a0 l : Qp p) = (p : Qp p) ^ M * sig Xn l := fun l hl => by simp [a0, hl, liftToRingOfIntegers]
  have hb0 : ∀ l ≤ m, (b0 l : Qp p) = (p : Qp p) ^ M' * (sig Xn l)⁻¹ := fun l hl => by simp [b0, hl, liftToRingOfIntegers]
  have pne := p_ne (p := p)
  refine ⟨fun l => (p : OE L) ^ (g - M) * a0 l, fun l => (p : OE L) ^ (g - M') * b0 l, fun l hl => ?_,
    fun l hl => ⟨Subtype.ext ?_, dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _,
      dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _⟩, Subtype.ext ?_, Subtype.ext ?_⟩
  · push_cast; rw [ha0 l hl, ← mul_assoc, ← pow_add]; congr 2; omega
  · push_cast; rw [ha0 l hl, hb0 l hl]
    calc (p : Qp p) ^ (g - M) * ((p : Qp p) ^ M * sig Xn l) * ((p : Qp p) ^ (g - M') * ((p : Qp p) ^ M' * (sig Xn l)⁻¹))
        = ((p : Qp p) ^ (g - M) * (p : Qp p) ^ M) * ((p : Qp p) ^ (g - M') * (p : Qp p) ^ M') *
          (sig Xn l * (sig Xn l)⁻¹) := by ring
      _ = _ := by
        rw [mul_inv_cancel₀ (s0 l), ← pow_add, ← pow_add, ← pow_add, mul_one]
        congr 1; omega
  · push_cast; rw [hb0 0 (Nat.zero_le _)]; simp [sig, ← pow_add]; congr 1; omega
  · push_cast; rw [ha0 m le_rfl, hX1, mul_one, ← pow_add]; congr 1; omega

section
variable {E₂ : PadicCoeffField p} [FiniteDimensional ℚ_[p] E₂] {F : ℕ} {N₀ : Matrix (Fin m) (Fin m) ℤ} (d : Par E₂ m F N₀)
  {A : Type} [CommRing A] [Algebra ℤ_[p] A] (S₂ : Dom E₂ A) (Nc : ℕ) (q : SwissCheeseData d S₂ Nc)

def xn (j : ℕ) : Qp p := if h : j < m then d.x ⟨j, h⟩ / d.u else 1

theorem xn_sig : sig (xn d) m = 1 := by
  unfold sig xn
  rw [← Fin.prod_univ_eq_prod_range (fun j => if h : j < m then d.x ⟨j, h⟩ / d.u else 1)]
  simp only [Fin.is_lt, dite_true, Fin.eta, Finset.prod_div_distrib, d.hu, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  exact div_self (pow_ne_zero _ d.u0)

theorem xn_ne (j : ℕ) : xn d j ≠ 0 := by
  unfold xn; split_ifs
  · exact div_ne_zero (d.x0 _) d.u0
  · exact one_ne_zero

theorem xn_mem (j : ℕ) : xn d j ∈ E₂ := by
  unfold xn; split_ifs
  · exact div_mem (d.ix _) d.iu
  · exact one_mem _

variable (g : ℕ) (hg : m * (auxNatConstant d S₂ Nc q + kQ' d S₂ Nc q) < g) (x : S₂.X) (hs : S₂.pt x S₂.s = 0)
include hg hs

theorem point_alphaSequence_eq (l : ℕ) (hl : l ≤ m) :
    ((S₂.pt x (alphaSequence d S₂ Nc q g l) : OE (S₂.fld x)) : Qp p) = (p : Qp p) ^ g * sig (xn d) l := by
  have hs' : ((S₂.pt x S₂.s : OE (S₂.fld x)) : Qp p) = 0 := by rw [hs]; rfl
  have hm1 : 1 ≤ m ∨ l = 0 := by omega
  have hk : l * auxNatConstant d S₂ Nc q ≤ g := by
    have : l * auxNatConstant d S₂ Nc q ≤ m * (auxNatConstant d S₂ Nc q + kQ' d S₂ Nc q) :=
      (Nat.mul_le_mul_right _ hl).trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
    omega
  have := map_alF_eq_pow_mul_prod ((algebraMap (S₂.fld x) (Qp p)).comp ((integersToField₃ _).comp (S₂.pt x).toRingHom)) (p : A) g
    (auxNatConstant d S₂ Nc q) (nuQ d S₂ Nc q) (nu2 q.W) (xn d) l hl hk (fun j hj => by
      have hv := nu_val S₂ x 0 hs' q.M Nc q.hh (q.hh + q.hh₂) d.y d.x d.u d.y1 d.u0 (fun _ => by simp) q.zl q.hzl
        q.κ q.hκ q.W q.hW ⟨j, hj⟩
      simp only [zero_mul, add_zero, one_pow, Finset.prod_const_one, mul_one] at hv
      simp only [RingHom.comp_apply, map_natCast, xn, hj, dite_true]
      refine hv.trans ?_
      simp only [auxNatConstant])
  simpa [coe_jL_apply, alphaSequence, sig] using this
end
end
end SemistableCompatibility.CurveStartParameters
