import Gln.Reciprocity.RegularWeight.HeckeAlgebras.OrdinaryCount.LeviReduction
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.OrdinaryCount.StandardFlag
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.ReductionSystems
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.SubspaceProjections
section
set_option linter.unusedSectionVars false
open NumberField
open scoped Classical
noncomputable section
namespace UnitaryVanishing

open IwahoriModel (Rank) in
variable [Rank] in
open OrdinaryParameterMatrix FirstIndexBijection in
theorem cntO' (h : LevelDoubleCosetDecomposition) (hJ : JumpNormalFormRotation) (hO : CellRepresentativeInParabolic) : OrdinaryLocusCount := by
  intro E _ _ u l hl hd τ i hi1 hi hB _ A _ F hF hK g hg
  have eR : stU u l hl τ (i - 1) (stU u l hl τ (i + 1) F) g =
      ∑ q ∈ iR τ i, F (g * upR u l hl (i - 1) q.1 * upR u l hl (i + 1) q.2) := by
    simp only [stU, iR]; rw [Finset.sum_product]
  refine ⟨?_, ?_⟩
  · have eL : stU u l hl τ i (stS u l hl τ i F) g =
        ∑ p ∈ iU τ i ×ˢ iS τ i, F (g * upR u l hl i p.1 * (localPermutationMatrix₂ u (adjacentTransposition i) * upR u l hl i p.2 * localPermutationMatrix₂ u (adjacentTransposition i))) := by
      simp only [stU, stS, iU, iS]; rw [Finset.sum_product]
    rw [eL, eR]
    exact fiber_sum _ _ (fun p => thA hl i hi p.1 p.2) (firstIndexInverse hl i hi)
      (fun p hp => firstIndexMap_mem hl hi1 hi τ hB p.1 p.2 (Finset.mem_product.1 hp).2)
      (fun p hp => firstIndexInverse_mem hl hi1 hi τ hB p hp) (fun p _ => firstIndexInverse_firstIndexMap hl hi1 hi p.1 p.2)
      (fun p hp => firstIndexMap_firstIndexInverse hl hi1 hi τ p hp) _ _
      (fun ν q hq => FirstCasePointwise.ptA hl h hJ hO hd τ i hi1 hi hB F hF hK g hg ν q hq)
  · have eL : stS u l hl τ i (stU u l hl τ i F) g =
        ∑ p ∈ iS τ i ×ˢ iU τ i, F (g * (localPermutationMatrix₂ u (adjacentTransposition i) * upR u l hl i p.1 * localPermutationMatrix₂ u (adjacentTransposition i)) * upR u l hl i p.2) := by
      simp only [stU, stS, iU, iS]; rw [Finset.sum_product]
    obtain ⟨b1, b2, b3, b4⟩ := SecondIndexBijection.bijB hl τ i hi1 hi hB
    rw [eL, eR]
    exact fiber_sum _ _ (fun p => thB hl i hi p.1 p.2) (thBi hl i hi) b1 b2 b3 b4 _ _
      (fun ν q hq => SecondCasePointwise.ptB hl h hJ hO hd τ i hi1 hi hB F hF hK g hg ν q hq)

end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain IsLocalRing
open scoped Matrix Classical
noncomputable section
namespace UnitaryVanishing
namespace OrdinaryLimitValuation
open IwahoriModel (Rank VLf DegOne IsIntegralLocalVector)
open IwahoriModel.DegreeOnePlaceValuation (primeUniformiser lam_irr lam_coe approx l_ne v_pow_l clear_one v_le_one_nat)
variable [Rank] {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ}

theorem v_dvd (hd : DegOne u l) {x w : DefiniteUnitaryGroup.Ew E u} (hw : Valued.v w ≤ 1) (h : x = (l : DefiniteUnitaryGroup.Ew E u) * w) :
    Valued.v x ≤ WithZero.exp (-1 : ℤ) := by
  rw [h, map_mul, hd.2]
  calc WithZero.exp (-1 : ℤ) * Valued.v w ≤ WithZero.exp (-1 : ℤ) * 1 := by gcongr
    _ = _ := mul_one _

theorem l_prime (hd : DegOne u l) : l.Prime := by
  have := DefiniteUnitaryGroup.res_fin u
  letI : Fintype (ResidueField (u.adicCompletionIntegers E)) := Fintype.ofFinite _
  have hc : Nat.card (ResidueField (u.adicCompletionIntegers E)) = l := by
    rw [AutomorphyLiftingStatement.card_res u, ← hd.1, UnitarySimilitudeShimura.qw, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  obtain ⟨f, hp, hcard⟩ := FiniteField.card (ResidueField (u.adicCompletionIntegers E))
    (ringChar (ResidueField (u.adicCompletionIntegers E)))
  set p := ringChar (ResidueField (u.adicCompletionIntegers E))
  rw [← Nat.card_eq_fintype_card, hc] at hcard
  have h0 : residue (u.adicCompletionIntegers E) (p : u.adicCompletionIntegers E) = 0 := by
    rw [map_natCast]; exact ringChar.Nat.cast_ringChar
  rw [residue_eq_zero_iff, (lam_irr hd).maximalIdeal_eq, Ideal.mem_span_singleton] at h0
  obtain ⟨w, hw⟩ := h0
  have hv : Valued.v (p : DefiniteUnitaryGroup.Ew E u) ≤ WithZero.exp (-1 : ℤ) := by
    refine v_dvd hd w.2 ?_
    have := congrArg (fun x : u.adicCompletionIntegers E => (x : DefiniteUnitaryGroup.Ew E u)) hw
    simpa [primeUniformiser] using this
  have h2 : WithZero.exp (-1 : ℤ) ≤ WithZero.exp (-(f : ℕ) : ℤ) := by
    rw [← hd.2, hcard, Nat.cast_pow, map_pow]
    calc Valued.v (p : DefiniteUnitaryGroup.Ew E u) ^ (f : ℕ) ≤ WithZero.exp (-1 : ℤ) ^ (f : ℕ) := pow_le_pow_left₀ zero_le' hv _
      _ = _ := by rw [← WithZero.exp_nsmul]; congr 1; simp
  have h3 := WithZero.exp_le_exp.1 h2
  have h4 : ((f : ℕ) : ℤ) ≤ 1 := by linarith
  have hf1 : (f : ℕ) = 1 := by have := f.pos; omega
  rw [hcard, hf1, pow_one]; exact hp

theorem lim_F (hd : DegOne u l) (d : ℕ → DefiniteUnitaryGroup.Ew E u) (hi : ∀ N, Valued.v (d N) ≤ 1)
    (h : ∀ N, ∃ w : DefiniteUnitaryGroup.Ew E u, Valued.v w ≤ 1 ∧ d (N + 1) - d N = (l : DefiniteUnitaryGroup.Ew E u) ^ N * w) :
    ∃ c : DefiniteUnitaryGroup.Ew E u, Valued.v c ≤ 1 ∧
      ∀ N, ∃ w : DefiniteUnitaryGroup.Ew E u, Valued.v w ≤ 1 ∧ c - d N = (l : DefiniteUnitaryGroup.Ew E u) ^ N * w := by
  have := HeightOneSpectrum.isAdicComplete_adicCompletionIntegers (R := 𝓞 E) E u
  let e : ℕ → u.adicCompletionIntegers E := fun N => ⟨d N, hi N⟩
  have hm : maximalIdeal (u.adicCompletionIntegers E) = Ideal.span {(l : u.adicCompletionIntegers E)} :=
    (lam_irr hd).maximalIdeal_eq
  have step : ∀ N, (l : u.adicCompletionIntegers E) ^ N ∣ e (N + 1) - e N := fun N => by
    obtain ⟨w, hw, h'⟩ := h N
    exact ⟨⟨w, hw⟩, Subtype.ext (by simpa [e] using h')⟩
  have tel : ∀ m n, m ≤ n → (l : u.adicCompletionIntegers E) ^ m ∣ e n - e m := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
      have : e (n + 1) - e m = (e (n + 1) - e n) + (e n - e m) := by ring
      rw [this]; exact dvd_add ((pow_dvd_pow _ hmn).trans (step n)) ih
  have key : ∀ N (x : u.adicCompletionIntegers E), x ∈ (maximalIdeal (u.adicCompletionIntegers E)) ^ N • ⊤ ↔
      (l : u.adicCompletionIntegers E) ^ N ∣ x := fun N x => by
    rw [Ideal.smul_eq_mul, Ideal.mul_top, hm, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  obtain ⟨L, hL⟩ := IsPrecomplete.prec (inferInstance : IsPrecomplete (maximalIdeal (u.adicCompletionIntegers E))
    (u.adicCompletionIntegers E)) (f := e) (fun {m n} hmn => by
      rw [SModEq.sub_mem, key, ← neg_sub]; exact (dvd_neg).2 (tel m n hmn))
  refine ⟨L, L.2, fun N => ?_⟩
  have := hL N
  rw [SModEq.sub_mem, key] at this
  obtain ⟨w, hw⟩ := this
  refine ⟨-(w : DefiniteUnitaryGroup.Ew E u), by rw [Valuation.map_neg]; exact w.2, ?_⟩
  have h' := congrArg (fun x : u.adicCompletionIntegers E => (x : DefiniteUnitaryGroup.Ew E u)) hw
  simp only [e] at h'
  push_cast at h'
  linear_combination -h'

theorem v_zero (hd : DegOne u l) {m : DefiniteUnitaryGroup.Ew E u} (h : ∀ x : DefiniteUnitaryGroup.Ew E u, Valued.v (m * x) ≤ 1) : m = 0 := by
  by_contra hm
  have h1 := h ((l : DefiniteUnitaryGroup.Ew E u)⁻¹ * m⁻¹)
  rw [show m * ((l : DefiniteUnitaryGroup.Ew E u)⁻¹ * m⁻¹) = (l : DefiniteUnitaryGroup.Ew E u)⁻¹ by field_simp, map_inv₀, hd.2,
    ← WithZero.exp_neg, neg_neg, ← WithZero.exp_zero] at h1
  have := WithZero.exp_le_exp.1 h1
  omega

end OrdinaryLimitValuation
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain IsLocalRing
open scoped Matrix Classical
noncomputable section
namespace UnitaryVanishing
namespace OrdinaryKernelComparison
open IwahoriModel (Rank VLf DegOne IsIntegralLocalVector)
open IwahoriModel.DegreeOnePlaceValuation (primeUniformiser lam_irr lam_coe approx l_ne v_pow_l clear_one v_le_one_nat)
open OrdinaryLimitValuation (l_prime lim_F v_zero)
variable [Rank] {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ} {A : Type} [AddCommGroup A]

def KernelIsIntegralOnCoordinates (P : Ixh → Prop) (s : VLf u →+ A) : Prop := ∀ y, s y = 0 ↔ ∀ a, P a → Valued.v (y a) ≤ 1

theorem valued_add_le_one {x y : DefiniteUnitaryGroup.Ew E u} (hx : Valued.v x ≤ 1) (hy : Valued.v y ≤ 1) : Valued.v (x + y) ≤ 1 :=
  Valuation.map_add_le _ hx hy

theorem valued_mul_le_one₂ {x y : DefiniteUnitaryGroup.Ew E u} (hx : Valued.v x ≤ 1) (hy : Valued.v y ≤ 1) : Valued.v (x * y) ≤ 1 := by
  rw [map_mul]; exact mul_le_one' hx hy

theorem col (hd : DegOne u l) {P : Ixh → Prop} {s : VLf u →+ A} (hs : KernelIsIntegralOnCoordinates P s) (f : DefiniteUnitaryGroup.Ew E u →+ A)
    (hf : ∀ x, Valued.v x ≤ 1 → f x = 0) (hr : ∀ x, ∃ y, s y = f x) :
    ∃ c : VLf u, IsIntegralLocalVector c ∧ (∀ a, ¬ P a → c a = 0) ∧ ∀ x, f x = s (x • c) := by
  have hp := l_prime hd
  have l0 : (l : DefiniteUnitaryGroup.Ew E u) ≠ 0 := l_ne hd
  choose y hy using fun N : ℕ => hr (((l : DefiniteUnitaryGroup.Ew E u) ^ N)⁻¹)
  have hd1 : ∀ N a, P a → Valued.v ((l : DefiniteUnitaryGroup.Ew E u) ^ N * y N a) ≤ 1 := by
    intro N a ha
    have h0 : s ((l ^ N : ℕ) • y N) = 0 := by
      rw [map_nsmul, hy, ← map_nsmul]; apply hf
      rw [nsmul_eq_mul]; push_cast; rw [mul_inv_cancel₀ (pow_ne_zero _ l0)]; simp
    have := (hs _).1 h0 a ha
    simpa [nsmul_eq_mul] using this
  have hd2 : ∀ N a, P a → ∃ w : DefiniteUnitaryGroup.Ew E u, Valued.v w ≤ 1 ∧
      (l : DefiniteUnitaryGroup.Ew E u) ^ (N + 1) * y (N + 1) a - (l : DefiniteUnitaryGroup.Ew E u) ^ N * y N a = (l : DefiniteUnitaryGroup.Ew E u) ^ N * w := by
    intro N a ha
    have h0 : s (l • y (N + 1) - y N) = 0 := by
      rw [map_sub, map_nsmul, hy, hy, ← map_nsmul, ← map_sub]; apply hf
      rw [nsmul_eq_mul, pow_succ, mul_inv, ← mul_assoc, mul_comm (l : DefiniteUnitaryGroup.Ew E u), mul_assoc,
        mul_inv_cancel₀ l0, mul_one, sub_self]; simp
    refine ⟨(l • y (N + 1) - y N) a, (hs _).1 h0 a ha, ?_⟩
    rw [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul]; ring
  have hc : ∀ a, ∃ ca : DefiniteUnitaryGroup.Ew E u, (P a → Valued.v ca ≤ 1 ∧ ∀ N, ∃ w : DefiniteUnitaryGroup.Ew E u, Valued.v w ≤ 1 ∧
      ca - (l : DefiniteUnitaryGroup.Ew E u) ^ N * y N a = (l : DefiniteUnitaryGroup.Ew E u) ^ N * w) ∧ (¬ P a → ca = 0) := by
    intro a
    by_cases ha : P a
    · obtain ⟨c, h1, h2⟩ := lim_F hd (fun N => (l : DefiniteUnitaryGroup.Ew E u) ^ N * y N a) (fun N => hd1 N a ha)
        (fun N => hd2 N a ha)
      exact ⟨c, fun _ => ⟨h1, h2⟩, fun h => absurd ha h⟩
    · exact ⟨0, fun h => absurd h ha, fun _ => rfl⟩
  choose c hc using hc
  refine ⟨c, fun a => ?_, fun a ha => (hc a).2 ha, fun x => ?_⟩
  · by_cases ha : P a
    · exact ((hc a).1 ha).1
    · rw [(hc a).2 ha, map_zero]; exact zero_le
  obtain ⟨N, hN⟩ := clear_one hd x
  obtain ⟨n, c', hm⟩ := approx hd hp ⟨(l ^ N : ℕ) • x, hN⟩ N
  have hm' := congrArg (fun z : u.adicCompletionIntegers E => (z : DefiniteUnitaryGroup.Ew E u)) hm
  simp only [nsmul_eq_mul] at hm'
  push_cast at hm'
  have hx : x = n * ((l : DefiniteUnitaryGroup.Ew E u) ^ N)⁻¹ + c' := by
    have hlN : (l : DefiniteUnitaryGroup.Ew E u) ^ N ≠ 0 := pow_ne_zero _ l0
    field_simp
    linear_combination hm'
  have e1 : f x = s (n • y N) := by
    rw [hx, map_add, hf (c' : DefiniteUnitaryGroup.Ew E u) c'.2, add_zero, ← nsmul_eq_mul, map_nsmul, map_nsmul, hy]
  rw [e1, eq_comm, ← sub_eq_zero, ← map_sub, hs]
  intro a ha
  obtain ⟨-, h2⟩ := (hc a).1 ha
  obtain ⟨w, hw, hw'⟩ := h2 N
  have : (x • c - n • y N) a = n * w + c' * c a := by
    rw [Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, hx]
    have hlN : (l : DefiniteUnitaryGroup.Ew E u) ^ N ≠ 0 := pow_ne_zero _ l0
    field_simp
    linear_combination (n : DefiniteUnitaryGroup.Ew E u) * hw'
  rw [this]
  exact valued_add_le_one (valued_mul_le_one₂ (v_le_one_nat _) hw) (valued_mul_le_one₂ c'.2 ((hc a).1 ha).1)

theorem single_ker {P : Ixh → Prop} {s : VLf u →+ A} (hs : KernelIsIntegralOnCoordinates P s) (b : Ixh) (x : DefiniteUnitaryGroup.Ew E u)
    (h : P b → Valued.v x ≤ 1) : s (Pi.single b x) = 0 :=
  (hs _).2 fun a ha => by
    by_cases hab : a = b
    · subst hab; simpa using h ha
    · simp [hab]

theorem cmp (hd : DegOne u l) {P P' : Ixh → Prop} {s s' : VLf u →+ A} (hs : KernelIsIntegralOnCoordinates P s) (hs' : KernelIsIntegralOnCoordinates P' s')
    (hr : ∀ y, ∃ z, s z = s' y) :
    ∃ K : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u), (∀ a b, Valued.v (K a b) ≤ 1) ∧ (∀ a b, ¬ P a → K a b = 0) ∧
      (∀ a b, ¬ P' b → K a b = 0) ∧ ∀ y, s' y = s (K *ᵥ y) := by
  have hcol : ∀ b, ∃ c : VLf u, IsIntegralLocalVector c ∧ (∀ a, ¬ P a → c a = 0) ∧ ∀ x, s' (Pi.single b x) = s (x • c) := fun b =>
    col hd hs (s'.comp (AddMonoidHom.single (fun _ : Ixh => DefiniteUnitaryGroup.Ew E u) b)) (fun x hx => single_ker hs' b x fun _ => hx) (fun x => hr _)
  choose c hc using hcol
  refine ⟨Matrix.of fun a b => if P' b then c b a else 0, fun a b => ?_, fun a b ha => ?_, fun a b hb => ?_, fun y => ?_⟩
  · simp only [Matrix.of_apply]; split_ifs
    · exact (hc b).1 a
    · simp
  · simp [(hc b).2.1 a ha]
  · simp [hb]
  · have hy : y = ∑ b, Pi.single b (y b) := (Finset.univ_sum_single y).symm
    have hM : (Matrix.of fun a b => if P' b then c b a else 0) *ᵥ y = ∑ b, if P' b then y b • c b else 0 := by
      funext a
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs <;> simp [mul_comm]
    conv_lhs => rw [hy]
    rw [map_sum, hM, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs with hb
    · exact (hc b).2.2 _
    · rw [map_zero]; exact single_ker hs' b _ fun h => absurd h hb

theorem cmp_inv (hd : DegOne u l) {P : Ixh → Prop} {s : VLf u →+ A} (hs : KernelIsIntegralOnCoordinates P s) (M : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u))
    (hM : ∀ a b, ¬ P a → M a b = 0) (h : ∀ y, s y = s (M *ᵥ y)) :
    M = Matrix.diagonal fun a => if P a then 1 else 0 := by
  refine Matrix.ext fun a b => ?_
  by_cases ha : P a
  · have key : ∀ x : DefiniteUnitaryGroup.Ew E u, Valued.v (((if a = b then 1 else 0) - M a b) * x) ≤ 1 := fun x => by
      have h0 : s (Pi.single b x - M *ᵥ Pi.single b x) = 0 := by rw [map_sub, ← h, sub_self]
      have := (hs _).1 h0 a ha
      convert this using 2
      simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      split_ifs <;> ring
    have := v_zero hd key
    rw [Matrix.diagonal_apply, if_pos ha]
    split_ifs at this ⊢ with hab
    · linear_combination -this
    · linear_combination -this
  · rw [hM a b ha, Matrix.diagonal_apply]; simp [ha]

end OrdinaryKernelComparison
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain IsLocalRing
open scoped Matrix Classical
noncomputable section
namespace UnitaryVanishing
namespace OrdinaryRowComparison
open IwahoriModel (Rank VLf DegOne IsIntegralLocalVector)
open OrdinaryKernelComparison (KernelIsIntegralOnCoordinates cmp cmp_inv)
variable [Rank] {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ} {A : Type} [AddCommGroup A]

def dP (P : Ixh → Prop) : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u) := Matrix.diagonal fun a => if P a then 1 else 0

structure Cmp (P P' : Ixh → Prop) (t t' : VLf u →+ A) (K K' : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)) : Prop where
  iK : ∀ a c, Valued.v (K a c) ≤ 1
  iK' : ∀ a c, Valued.v (K' a c) ≤ 1
  rK : ∀ a c, ¬ P a → K a c = 0
  cK : ∀ a c, ¬ P' c → K a c = 0
  rK' : ∀ a c, ¬ P' a → K' a c = 0
  cK' : ∀ a c, ¬ P c → K' a c = 0
  hK : ∀ y, t' y = t (K *ᵥ y)
  hK' : ∀ y, t y = t' (K' *ᵥ y)
  m1 : K * K' = dP P
  m2 : K' * K = dP P'

theorem row_mul {P : Ixh → Prop} {K K' : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)} (h : ∀ a c, ¬ P a → K a c = 0) :
    ∀ a c, ¬ P a → (K * K') a c = 0 := fun a c ha => by
  rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun b _ => by rw [h a b ha, zero_mul]

theorem exists_cmp_of_kernel_integral_of_range_eq (hd : DegOne u l) {P P' : Ixh → Prop} {t t' : VLf u →+ A} (hs : KernelIsIntegralOnCoordinates P t) (hs' : KernelIsIntegralOnCoordinates P' t')
    (hr : ∀ y, ∃ z, t z = t' y) (hr' : ∀ y, ∃ z, t' z = t y) : ∃ K K', Cmp P P' t t' K K' := by
  obtain ⟨K, i1, r1, c1, h1⟩ := cmp hd hs hs' hr
  obtain ⟨K', i2, r2, c2, h2⟩ := cmp hd hs' hs hr'
  refine ⟨K, K', ⟨i1, i2, r1, c1, r2, c2, h1, h2, ?_, ?_⟩⟩
  · exact cmp_inv hd hs _ (row_mul r1) fun y => by rw [h2, h1, Matrix.mulVec_mulVec]
  · exact cmp_inv hd hs' _ (row_mul r2) fun y => by rw [h1, h2, Matrix.mulVec_mulVec]

end OrdinaryRowComparison
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain IsLocalRing
open scoped Matrix Classical
noncomputable section
namespace UnitaryVanishing
namespace CoordinateSubspaceOrthogonal
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne IsIntegralLocalVector)
open OrdinaryKernelComparison (KernelIsIntegralOnCoordinates)
open OrdinaryRowComparison (Cmp)
variable [Rank] {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ} {A : Type} [AddCommGroup A]

def cm (s : VLf u →+ A) (g : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)) : VLf u →+ A := s.comp (Matrix.mulVecLin g).toAddMonoidHom

theorem cm_apply (s : VLf u →+ A) (g : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)) (y : VLf u) : cm s g y = s (g *ᵥ y) := rfl

variable (l) in
def FirstFlagInclusion (hl : l ≠ 0) (b : ℕ) (s s' : VLf u →+ A) : Prop :=
  (fun y => s ((l : DefiniteUnitaryGroup.Ew E u)⁻¹ • y)) '' UnitarySimilitudeShimura.lat u _ (dlt u l hl b) ⊆
    (fun y => s' ((l : DefiniteUnitaryGroup.Ew E u)⁻¹ • y)) '' UnitarySimilitudeShimura.lat u _ (dlt u l hl b)

variable (l) in
def SecondFlagInclusion (hl : l ≠ 0) (b : ℕ) (s s' : VLf u →+ A) : Prop :=
  (fun y => s (((dlt u l hl b)⁻¹.val)ᵀ *ᵥ y)) '' {y | IsIntegralLocalVector y} ⊆ (fun y => s' (((dlt u l hl b)⁻¹.val)ᵀ *ᵥ y)) '' {y | IsIntegralLocalVector y}

def Lo (S : Set ℕ) (K : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)) : Prop :=
  ∀ b ∈ S, ∀ a c : Ixh, c.val < b → b ≤ a.val → Valued.v (K a c) < 1
def Up (S : Set ℕ) (K : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)) : Prop :=
  ∀ b ∈ S, ∀ a c : Ixh, a.val < b → b ≤ c.val → Valued.v (K a c) < 1

theorem integral_mulVec₂ {m : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)} (hm : ∀ i j, Valued.v (m i j) ≤ 1) {y : VLf u} (hy : IsIntegralLocalVector y) :
    IsIntegralLocalVector (m *ᵥ y) := IwahoriModel.AdaptedIntegralMatrices.int_mulVec hm hy

theorem kl_int {k : LocalGL₃ u} (hk : k ∈ KLf u) : (∀ i j, Valued.v (k.val i j) ≤ 1) ∧ ∀ i j, Valued.v (k⁻¹.val i j) ≤ 1 :=
  ⟨fun i j => (UnitarySimilitudeShimura.CC.mem_integralGL_iff.1 hk).1 i j, fun i j => (UnitarySimilitudeShimura.CC.mem_integralGL_iff.1 hk).2 i j⟩

theorem jump_mono₂ {W₁ W₂ : Subs u} (h : W₁ ≤ W₂) {b : Ixh} (hj : Jmp W₁ b) : Jmp W₂ b := by
  obtain ⟨y, hy, r⟩ := hj; exact ⟨y, h hy, r⟩

theorem nf (hJ : JumpNormalFormRotation) (hd : DegOne u l) (hl : l ≠ 0) (W₁ W₂ : Subs u) (h : W₁ ≤ W₂) :
    ∃ τ : Ixh → Fin 3, ∃ k ∈ ParahoricSubgroup u l hl sAll, mvW k W₁ = coordinateSubspace₃ u τ 0 ∧ mvW k W₂ = coordinateSubspace₃ u τ 1 := by
  obtain ⟨-, -, -, -, -, -, h7, -⟩ := hJ E u l hl hd
  refine ⟨_, h7 (fun b => if Jmp W₁ b then 0 else if Jmp W₂ b then 1 else 2) W₁ W₂ h (fun b _ => ⟨?_, ?_⟩)⟩
  · by_cases h1 : Jmp W₁ b
    · simp [h1]
    · by_cases h2 : Jmp W₂ b <;> simp [h1, h2]
  · by_cases h1 : Jmp W₁ b
    · simp [h1, jump_mono₂ h h1]
    · by_cases h2 : Jmp W₂ b <;> simp [h1, h2]

theorem fin3 (x : Fin 3) : 1 < x ↔ x = 2 := by fin_cases x <;> decide

theorem mem_crd_one_iff (τ : Ixh → Fin 3) (z : VLf u) : z ∈ coordinateSubspace₃ u τ 1 ↔ ∀ c, τ c = 2 → z c = 0 := by
  show (∀ c, 1 < τ c → z c = 0) ↔ _
  simp only [fin3]

theorem kernelIsIntegralOnCoordinates_cm {s : VLf u →+ A} {W : Subs u} {B : AddSubgroup A} (p : IsPar s W B) (g g' : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u))
    (m1 : g * g' = 1) (m2 : g' * g = 1) (i1 : ∀ i j, Valued.v (g i j) ≤ 1) (i2 : ∀ i j, Valued.v (g' i j) ≤ 1)
    (Q : Ixh → Prop) (mW : ∀ z, g *ᵥ z ∈ W ↔ ∀ c, Q c → z c = 0) : KernelIsIntegralOnCoordinates Q (cm s g) := by
  intro y
  rw [cm_apply, p.ker]
  constructor
  · rintro ⟨a, ha, hi⟩ c hc
    have hz : g *ᵥ (g' *ᵥ a) = a := by rw [Matrix.mulVec_mulVec, m1, Matrix.one_mulVec]
    have h0 := (mW (g' *ᵥ a)).1 (hz.symm ▸ ha) c hc
    have h1 := integral_mulVec₂ i2 hi c
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, m2, Matrix.one_mulVec, Pi.sub_apply, h0, sub_zero] at h1
    exact h1
  · intro hy
    refine ⟨g *ᵥ (fun c => if Q c then 0 else y c), (mW _).2 fun c hc => by simp [hc], ?_⟩
    rw [← Matrix.mulVec_sub]
    refine integral_mulVec₂ i1 fun c => ?_
    by_cases hc : Q c
    · simpa [hc] using hy c hc
    · simp [hc]

theorem kernelIsIntegralOnCoordinates_cm_of_crd_one {s : VLf u →+ A} {W : Subs u} {B : AddSubgroup A} (p : IsPar s W B) (k : LocalGL₃ u) (hk : k ∈ KLf u)
    (τ : Ixh → Fin 3) (hW : mvW k W = coordinateSubspace₃ u τ 1) : KernelIsIntegralOnCoordinates (fun a => τ a = 2) (cm s k.val) :=
  kernelIsIntegralOnCoordinates_cm p k.val k⁻¹.val k.mul_inv k.inv_mul (kl_int hk).1 (kl_int hk).2 _ fun z => by
    rw [← mem_crd_one_iff, ← hW]; rfl

theorem mem_perp_crd_zero_iff (τ : Ixh → Fin 3) (z : VLf u) : z ∈ IwahoriModel.perp (coordinateSubspace₃ u τ 0) ↔ ∀ c, τ c = 0 → z c = 0 := by
  constructor
  · intro hz c hc
    have hm : Pi.single c (1 : DefiniteUnitaryGroup.Ew E u) ∈ coordinateSubspace₃ u τ 0 := fun b hb => by
      have : b ≠ c := fun e => by subst e; rw [hc] at hb; exact absurd hb (by decide)
      simp [this]
    have := hz _ hm
    simpa [dotProduct, Pi.single_apply] using this
  · intro hz w hw
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : τ b = 0
    · rw [hz b hb, zero_mul]
    · have : (0 : Fin 3) < τ b := by
        rcases Fin.pos_iff_ne_zero.2 hb with h; exact h
      rw [hw b this, mul_zero]

theorem kernelIsIntegralOnCoordinates_cm_inv_transpose {s : VLf u →+ A} {U : Subs u} {B : AddSubgroup A} (p : IsPar s U B) (k : LocalGL₃ u) (hk : k ∈ KLf u)
    (τ : Ixh → Fin 3) (hW : mvW k (IwahoriModel.perp U) = coordinateSubspace₃ u τ 0) : KernelIsIntegralOnCoordinates (fun a => τ a = 0) (cm s (k⁻¹.val)ᵀ) := by
  have t1 : (k⁻¹.val)ᵀ * k.valᵀ = 1 := by rw [← Matrix.transpose_mul, k.mul_inv, Matrix.transpose_one]
  have t2 : k.valᵀ * (k⁻¹.val)ᵀ = 1 := by rw [← Matrix.transpose_mul, k.inv_mul, Matrix.transpose_one]
  refine kernelIsIntegralOnCoordinates_cm p _ _ t1 t2 (fun i j => (kl_int hk).2 j i) (fun i j => (kl_int hk).1 j i) _ fun z => ?_
  have hP : IwahoriModel.perp (U.comap (Matrix.mulVecLin (k⁻¹.val)ᵀ)) = coordinateSubspace₃ u τ 0 := by
    rw [← hW]
    ext x
    show (∀ z ∈ U.comap (Matrix.mulVecLin (k⁻¹.val)ᵀ), x ⬝ᵥ z = 0) ↔ ∀ w ∈ U, (k.val *ᵥ x) ⬝ᵥ w = 0
    constructor
    · intro h w hw
      have h1 := h (k.valᵀ *ᵥ w) (by
        show (k⁻¹.val)ᵀ *ᵥ (k.valᵀ *ᵥ w) ∈ U
        rwa [Matrix.mulVec_mulVec, t1, Matrix.one_mulVec])
      rwa [IwahoriModel.AdaptedIntegralMatrices.dot_mulVec, Matrix.transpose_transpose] at h1
    · intro h z hz
      have h1 := h _ hz
      rw [Matrix.mulVecLin_apply] at h1
      rwa [IwahoriModel.AdaptedIntegralMatrices.dot_mulVec, Matrix.transpose_transpose, Matrix.mulVec_mulVec, k.inv_mul, Matrix.one_mulVec] at h1
  rw [← mem_perp_crd_zero_iff, ← hP, IwahoriModel.AdaptedIntegralMatrices.perp_perp]; rfl

end CoordinateSubspaceOrthogonal
end UnitaryVanishing
end
end
section
open NumberField IsDedekindDomain IsLocalRing
open scoped Matrix Classical
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryVanishing
namespace ParahoricFlagConditionImages
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne IsIntegralLocalVector)
open CoordinateSubspaceOrthogonal (cm cm_apply FirstFlagInclusion SecondFlagInclusion kl_int integral_mulVec₂)
set_option linter.unusedSectionVars false
variable [Rank] {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ} {A : Type} [AddCommGroup A]

theorem tr2 (k : LocalGL₃ u) : (k⁻¹.val)ᵀ * k.valᵀ = 1 := by
  rw [← Matrix.transpose_mul, k.mul_inv, Matrix.transpose_one]

theorem exists_eq_dlt_conj_of_mem_parahoricSubgroup {hl : l ≠ 0} {S : Set ℕ} {k : LocalGL₃ u} (hk : k ∈ ParahoricSubgroup u l hl S) {b : ℕ} (hb : b ∈ S) :
    ∃ m ∈ KLf u, k = dlt u l hl b * m * (dlt u l hl b)⁻¹ := by
  have := Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 (Subgroup.mem_inf.1 hk).2 b) hb
  obtain ⟨m, hm, e⟩ := Subgroup.mem_map.1 this
  exact ⟨m, hm, e.symm⟩

theorem lat_mem {hl : l ≠ 0} {S : Set ℕ} {k : LocalGL₃ u} (hk : k ∈ ParahoricSubgroup u l hl S) {b : ℕ} (hb : b ∈ S) {y : VLf u}
    (hy : y ∈ UnitarySimilitudeShimura.lat u _ (dlt u l hl b)) : k.val *ᵥ y ∈ UnitarySimilitudeShimura.lat u _ (dlt u l hl b) := by
  obtain ⟨m, hm, rfl⟩ := exists_eq_dlt_conj_of_mem_parahoricSubgroup hk hb
  obtain ⟨w, hw, rfl⟩ := hy
  refine ⟨m.val *ᵥ w, integral_mulVec₂ (kl_int hm).1 hw, ?_⟩
  simp only [Units.val_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]

theorem img1 (h : LevelDoubleCosetDecomposition) (hd : DegOne u l) {hl : l ≠ 0} {S : Set ℕ} {k : LocalGL₃ u} (hk : k ∈ ParahoricSubgroup u l hl S) {b : ℕ}
    (hb : b ∈ S) (s : VLf u →+ A) : FirstFlagInclusion l hl b (cm s k.val) s ∧ FirstFlagInclusion l hl b s (cm s k.val) := by
  constructor
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨k.val *ᵥ y, lat_mem hk hb hy, by simp only [cm_apply, Matrix.mulVec_smul]⟩
  · rintro _ ⟨y, hy, rfl⟩
    refine ⟨k⁻¹.val *ᵥ y, lat_mem (inv_mem hk) hb hy, ?_⟩
    simp only [cm_apply, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]

theorem img2 (h : LevelDoubleCosetDecomposition) (hd : DegOne u l) {hl : l ≠ 0} {S : Set ℕ} {k : LocalGL₃ u} (hk : k ∈ ParahoricSubgroup u l hl S) {b : ℕ}
    (hb : b ∈ S) (s : VLf u →+ A) : SecondFlagInclusion l hl b (cm s (k⁻¹.val)ᵀ) s ∧ SecondFlagInclusion l hl b s (cm s (k⁻¹.val)ᵀ) := by
  obtain ⟨m, hm, rfl⟩ := exists_eq_dlt_conj_of_mem_parahoricSubgroup hk hb
  have e : ∀ y : VLf u, (((dlt u l hl b * m * (dlt u l hl b)⁻¹)⁻¹.val)ᵀ *ᵥ (((dlt u l hl b)⁻¹.val)ᵀ *ᵥ y)) =
      ((dlt u l hl b)⁻¹.val)ᵀ *ᵥ ((m⁻¹.val)ᵀ *ᵥ y) := fun y => by
    simp only [mul_inv_rev, inv_inv, Units.val_mul, Matrix.transpose_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one, Matrix.mul_one]
  constructor
  · rintro _ ⟨y, hy, rfl⟩
    refine ⟨(m⁻¹.val)ᵀ *ᵥ y, integral_mulVec₂ (fun i j => (kl_int hm).2 j i) hy, ?_⟩
    simp only [cm_apply, e]
  · rintro _ ⟨y, hy, rfl⟩
    refine ⟨m.valᵀ *ᵥ y, integral_mulVec₂ (fun i j => (kl_int hm).1 j i) hy, ?_⟩
    change s (((dlt u l hl b * m * (dlt u l hl b)⁻¹)⁻¹.val)ᵀ *ᵥ (((dlt u l hl b)⁻¹.val)ᵀ *ᵥ (m.valᵀ *ᵥ y))) = _
    rw [e]; congr 2
    rw [Matrix.mulVec_mulVec, tr2, Matrix.one_mulVec]

end ParahoricFlagConditionImages
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain IsLocalRing
open scoped Matrix Classical
noncomputable section
namespace UnitaryVanishing
namespace OrdinaryLocusRankCount
open IwahoriModel (Rank VLf DegOne)
open OrdinaryRowComparison (Cmp dP)
variable [Rank] {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ} {A : Type} [AddCommGroup A]

theorem rank_dP (P : Ixh → Prop) : (dP (u := u) P).rank = (Finset.univ.filter P).card := by
  unfold dP; rw [Matrix.rank_diagonal, Fintype.card_subtype]
  congr 1; ext a; by_cases h : P a <;> simp [h]

theorem dP_mul (P Q : Ixh → Prop) : dP (u := u) P * dP Q = dP fun a => P a ∧ Q a := by
  unfold dP; rw [Matrix.diagonal_mul_diagonal]
  congr 1; funext a; by_cases h1 : P a <;> by_cases h2 : Q a <;> simp [h1, h2]

theorem det_ne (N : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)) (hN : ∀ a c, Valued.v (N a c) < 1) : (1 - N).det ≠ 0 := by
  intro h0
  obtain ⟨x, hx, hx0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  obtain ⟨j0, hj0⟩ := Function.ne_iff.1 hx
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j => Valued.v (x j)) ⟨j0, Finset.mem_univ _⟩
  have hxi : x i ≠ 0 := by
    intro h
    have := hi j0 (Finset.mem_univ j0); rw [h, map_zero] at this
    exact hj0 ((Valuation.zero_iff _).1 (le_antisymm this zero_le))
  have e : x i = (N *ᵥ x) i := by
    have := congrFun hx0 i
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at this
    exact this
  have hpos : Valued.v (x i) ≠ 0 := (Valuation.ne_zero_iff _).2 hxi
  have hlt : Valued.v ((N *ᵥ x) i) < Valued.v (x i) := by
    simp only [Matrix.mulVec, dotProduct]
    apply Valuation.map_sum_lt _ hpos
    intro j _
    rw [map_mul]
    calc Valued.v (N i j) * Valued.v (x j) ≤ Valued.v (N i j) * Valued.v (x i) :=
          by gcongr; exact hi j (Finset.mem_univ j)
      _ < 1 * Valued.v (x i) := mul_lt_mul_of_pos_right (hN i j) (zero_lt_iff.2 hpos)
      _ = Valued.v (x i) := one_mul _
  rw [← e] at hlt
  exact lt_irrefl _ hlt

theorem dP_mul_apply (P : Ixh → Prop) (X : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)) (a c : Ixh) :
    (dP P * X : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)) a c = (if P a then 1 else 0) * X a c := by
  unfold dP; rw [Matrix.diagonal_mul]

theorem mul_dP_apply (P : Ixh → Prop) (X : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)) (a c : Ixh) :
    (X * dP P : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)) a c = X a c * (if P c then 1 else 0) := by
  unfold dP; rw [Matrix.mul_diagonal]

theorem entry {P' C : Ixh → Prop} {K K' : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)} (iK : ∀ a c, Valued.v (K a c) ≤ 1)
    (cK : ∀ a c, ¬ P' c → K a c = 0) (e : ∀ a c, ¬ C a → C c → Valued.v (K' a c) < 1) (a c : Ixh) (hc : C c) :
    Valued.v ((K * K' - K * dP (fun b => P' b ∧ C b) * K' : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)) a c) < 1 := by
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
  apply Valuation.map_sum_lt _ one_ne_zero
  intro b _
  rw [mul_dP_apply]
  by_cases hb : P' b ∧ C b
  · simp [hb]
  rw [if_neg hb, mul_zero, zero_mul, sub_zero, map_mul]
  by_cases hP : P' b
  · have hC : ¬ C b := fun h => hb ⟨hP, h⟩
    calc Valued.v (K a b) * Valued.v (K' b c) ≤ 1 * Valued.v (K' b c) := by gcongr; exact iK a b
      _ = Valued.v (K' b c) := one_mul _
      _ < 1 := e b c hC hc
  · rw [cK a b hP, map_zero, zero_mul]; exact zero_lt_one

theorem le (P P' C : Ixh → Prop) (K K' : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)) (iK : ∀ a c, Valued.v (K a c) ≤ 1)
    (cK : ∀ a c, ¬ P' c → K a c = 0) (m : K * K' = dP P) (e : ∀ a c, ¬ C a → C c → Valued.v (K' a c) < 1) :
    (Finset.univ.filter fun a => P a ∧ C a).card ≤ (Finset.univ.filter fun a => P' a ∧ C a).card := by
  have hN : ∀ a c, Valued.v ((dP (u := u) (fun b => P b ∧ C b) * (K * K' - K * dP (fun b => P' b ∧ C b) * K') *
      dP (fun b => P b ∧ C b) : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)) a c) < 1 := by
    intro a c
    by_cases hc : P c ∧ C c
    · rw [mul_dP_apply, dP_mul_apply, if_pos hc, mul_one, map_mul]
      calc _ ≤ 1 * Valued.v ((K * K' - K * dP (fun b => P' b ∧ C b) * K' : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)) a c) := by
            gcongr; split_ifs <;> simp
        _ < 1 := by rw [one_mul]; exact entry iK cK e a c hc.2
    · rw [mul_dP_apply, if_neg hc, mul_zero, map_zero]; exact zero_lt_one
  have hDD : dP (u := u) (fun b => P b ∧ C b) * dP (fun b => P b ∧ C b) = dP (fun b => P b ∧ C b) := by
    rw [dP_mul]; congr 1; funext b; exact propext and_self_iff
  have hDP : dP (u := u) (fun b => P b ∧ C b) * dP P * dP (fun b => P b ∧ C b) = dP (fun b => P b ∧ C b) := by
    rw [dP_mul, dP_mul]; congr 1; funext b; exact propext ⟨fun h => h.1.1, fun h => ⟨⟨h, h.1⟩, h⟩⟩
  have h2 := Matrix.rank_mul_eq_left_of_isUnit_det _ (dP (u := u) (fun b => P b ∧ C b)) (isUnit_iff_ne_zero.2 (det_ne _ hN))
  suffices key : (dP (u := u) (fun b => P b ∧ C b)).rank ≤ (dP (u := u) (fun b => P' b ∧ C b)).rank by
    rw [rank_dP, rank_dP] at key; convert key using 2 <;> (ext x; simp)
  rw [← h2]
  have hKK : dP (u := u) (fun b => P b ∧ C b) * (K * K') * dP (fun b => P b ∧ C b) = dP (fun b => P b ∧ C b) := by
    rw [m, hDP]
  have h1 : dP (u := u) (fun b => P b ∧ C b) * (1 - dP (fun b => P b ∧ C b) * (K * K' - K * dP (fun b => P' b ∧ C b) * K') *
      dP (fun b => P b ∧ C b)) = dP (fun b => P b ∧ C b) * K * dP (fun b => P' b ∧ C b) * K' * dP (fun b => P b ∧ C b) := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hDD, Matrix.mul_sub, Matrix.sub_mul,
      hKK, sub_sub_cancel]
    simp only [Matrix.mul_assoc]
  rw [h1]
  exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _))

theorem count (hd : DegOne u l) {P P' : Ixh → Prop} {t t' : VLf u →+ A} {K K' : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)}
    (c : Cmp P P' t t' K K') (C : Ixh → Prop) (e1 : ∀ a c, ¬ C a → C c → Valued.v (K a c) < 1)
    (e2 : ∀ a c, ¬ C a → C c → Valued.v (K' a c) < 1) :
    (Finset.univ.filter fun a => P a ∧ C a).card = (Finset.univ.filter fun a => P' a ∧ C a).card :=
  le_antisymm (le P P' C K K' c.iK c.cK c.m1 e2) (le P' P C K' K c.iK' c.cK' c.m2 e1)

end OrdinaryLocusRankCount
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField
open scoped Matrix
noncomputable section
namespace UnitaryVanishing
namespace StepCountBelowAbove
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne)
variable [Rank] {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ}

def countStepsBelow (P : Ixh → Prop) [DecidablePred P] (b : ℕ) : ℕ :=
  (Finset.univ.filter fun a : Ixh => P a ∧ a.val < b).card
def cntG (P : Ixh → Prop) [DecidablePred P] (b : ℕ) : ℕ :=
  (Finset.univ.filter fun a : Ixh => P a ∧ b ≤ a.val).card

theorem sum_single (P : Ixh → Prop) [DecidablePred P] (c : Ixh) :
    (∑ a : Ixh, if a = c then (if P c then 1 else 0 : ℕ) else 0) = if P c then 1 else 0 := by
  rw [Finset.sum_ite_eq']; simp

theorem countStepsBelow_succ (P : Ixh → Prop) [DecidablePred P] (c : Ixh) :
    countStepsBelow P (c.val + 1) = countStepsBelow P c.val + if P c then 1 else 0 := by
  unfold countStepsBelow
  rw [Finset.card_filter, Finset.card_filter, ← sum_single P c, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hp : P a
  · by_cases h : a = c
    · subst h; simp [hp]
    · have : a.val ≠ c.val := fun e => h (Fin.ext e)
      simp only [hp, true_and, h, if_false, add_zero]
      split_ifs <;> omega
  · have : ¬ P c ∨ a ≠ c := by
      by_cases h : a = c
      · subst h; exact Or.inl hp
      · exact Or.inr h
    rcases this with h | h <;> simp [hp, h]

theorem cntG_eq_succ_add_ite (P : Ixh → Prop) [DecidablePred P] (c : Ixh) :
    cntG P c.val = cntG P (c.val + 1) + if P c then 1 else 0 := by
  unfold cntG
  rw [Finset.card_filter, Finset.card_filter, ← sum_single P c, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hp : P a
  · by_cases h : a = c
    · subst h; simp [hp]
    · have : a.val ≠ c.val := fun e => h (Fin.ext e)
      simp only [hp, true_and, h, if_false, add_zero]
      split_ifs <;> omega
  · have : ¬ P c ∨ a ≠ c := by
      by_cases h : a = c
      · subst h; exact Or.inl hp
      · exact Or.inr h
    rcases this with h | h <;> simp [hp, h]

theorem blockL (P : Ixh → Prop) [DecidablePred P] (a0 a1 : Ixh) (h : a1.val = a0.val + 1) :
    countStepsBelow P (a1.val + 1) = countStepsBelow P a0.val + ((if P a0 then 1 else 0) + if P a1 then 1 else 0) := by
  rw [countStepsBelow_succ P a1, h, countStepsBelow_succ P a0]; omega

theorem blockG (P : Ixh → Prop) [DecidablePred P] (a0 a1 : Ixh) (h : a1.val = a0.val + 1) :
    cntG P a0.val = cntG P (a1.val + 1) + ((if P a0 then 1 else 0) + if P a1 then 1 else 0) := by
  rw [cntG_eq_succ_add_ite P a0, ← h, cntG_eq_succ_add_ite P a1]; omega

theorem fin_three_eq_of_indicators_eq : ∀ x y : Fin 3, (if x = 2 then 1 else 0 : ℕ) = (if y = 2 then 1 else 0) →
    (if x = 0 then 1 else 0 : ℕ) = (if y = 0 then 1 else 0) → x = y := by decide

theorem fin_three_pair_eq_or_swap_of_indicator_sums_eq : ∀ x y x' y' : Fin 3,
    ((if x = 2 then 1 else 0 : ℕ) + if y = 2 then 1 else 0) = ((if x' = 2 then 1 else 0) + if y' = 2 then 1 else 0) →
    ((if x = 0 then 1 else 0 : ℕ) + if y = 0 then 1 else 0) = ((if x' = 0 then 1 else 0) + if y' = 0 then 1 else 0) →
    (x = x' ∧ y = y') ∨ (x = y' ∧ y = x') := by decide


theorem vtx_indicesExcept {i b : ℕ} (hb : b ≤ 2 * Rank.r) (hi : b ≠ i) : IsLevelVertex (indicesExcept i) b := by
  rcases Nat.eq_zero_or_pos b with h | h
  · exact Or.inl h
  · rcases Nat.lt_or_ge b (2 * Rank.r) with h' | h'
    · exact Or.inr (Or.inr ⟨⟨h, h', hi⟩, h'⟩)
    · exact Or.inr (Or.inl (by omega))

theorem isLevelVertex_sAll {b : ℕ} (hb : b ≤ 2 * Rank.r) : IsLevelVertex sAll b := by
  rcases Nat.eq_zero_or_pos b with h | h
  · exact Or.inl h
  · rcases Nat.lt_or_ge b (2 * Rank.r) with h' | h'
    · exact Or.inr (Or.inr ⟨⟨h, h'⟩, h'⟩)
    · exact Or.inr (Or.inl (by omega))

theorem localPermutationMatrix_one₂ : localPermutationMatrix₂ u 1 = 1 := Units.ext (by simp [localPermutationMatrix₂])

section main
variable {S : Set ℕ} {τ τ' : Ixh → Fin 3}
  (h2 : ∀ b, IsLevelVertex S b → countStepsBelow (fun a => τ a = 2) b = countStepsBelow (fun a => τ' a = 2) b)
  (h0 : ∀ b, IsLevelVertex S b → cntG (fun a => τ a = 0) b = cntG (fun a => τ' a = 0) b)
include h2 h0

theorem eqAt (b : Ixh) (v1 : IsLevelVertex S b.val) (v2 : IsLevelVertex S (b.val + 1)) : τ b = τ' b := by
  have e2 := h2 _ v2
  have e0 := h0 _ v1
  rw [countStepsBelow_succ, countStepsBelow_succ, h2 _ v1] at e2
  rw [cntG_eq_succ_add_ite, cntG_eq_succ_add_ite (fun a => τ' a = 0), h0 _ v2] at e0
  exact fin_three_eq_of_indicators_eq _ _ (by omega) (by omega)

theorem eqBlk (a0 a1 : Ixh) (h : a1.val = a0.val + 1) (v1 : IsLevelVertex S a0.val) (v2 : IsLevelVertex S (a1.val + 1)) :
    (τ a0 = τ' a0 ∧ τ a1 = τ' a1) ∨ (τ a0 = τ' a1 ∧ τ a1 = τ' a0) := by
  have e2 := h2 _ v2
  have e0 := h0 _ v1
  rw [blockL _ a0 a1 h, blockL _ a0 a1 h, h2 _ v1] at e2
  rw [blockG _ a0 a1 h, blockG (fun a => τ' a = 0) a0 a1 h, h0 _ v2] at e0
  exact fin_three_pair_eq_or_swap_of_indicator_sums_eq _ _ _ _ (by omega) (by omega)

end main


open scoped Classical in
theorem typ (hJ : JumpNormalFormRotation) (hd : DegOne u l) {hl : l ≠ 0} {S : Set ℕ}
    (hS : S = sAll ∨ ∃ i, 1 ≤ i ∧ i < 2 * Rank.r ∧ S = indicesExcept i) {τ τ' : Ixh → Fin 3}
    (h2 : ∀ b, IsLevelVertex S b → (Finset.univ.filter fun a : Ixh => τ a = 2 ∧ a.val < b).card =
      (Finset.univ.filter fun a : Ixh => τ' a = 2 ∧ a.val < b).card)
    (h0 : ∀ b, IsLevelVertex S b → (Finset.univ.filter fun a : Ixh => τ a = 0 ∧ b ≤ a.val).card =
      (Finset.univ.filter fun a : Ixh => τ' a = 0 ∧ b ≤ a.val).card) :
    ∃ σ : Equiv.Perm Ixh, localPermutationMatrix₂ u σ ∈ ParahoricSubgroup u l hl S ∧ τ' ∘ σ = τ := by
  have h2' : ∀ b, IsLevelVertex S b → countStepsBelow (fun a => τ a = 2) b = countStepsBelow (fun a => τ' a = 2) b := h2
  have h0' : ∀ b, IsLevelVertex S b → cntG (fun a => τ a = 0) b = cntG (fun a => τ' a = 0) b := h0
  rcases hS with rfl | ⟨i, hi1, hi2, rfl⟩
  · refine ⟨1, by rw [localPermutationMatrix_one₂]; exact one_mem _, funext fun b => ?_⟩
    have := b.isLt
    exact (eqAt h2' h0' b (isLevelVertex_sAll (by omega)) (isLevelVertex_sAll (by omega))).symm
  · obtain ⟨a0, ha0⟩ : ∃ a : Ixh, a.val = i - 1 := ⟨⟨i - 1, by omega⟩, rfl⟩
    obtain ⟨a1, ha1⟩ : ∃ a : Ixh, a.val = i := ⟨⟨i, hi2⟩, rfl⟩
    have out : ∀ b : Ixh, b ≠ a0 → b ≠ a1 → τ b = τ' b := fun b n0 n1 => by
      have := b.isLt
      have m0 : b.val ≠ i - 1 := fun e => n0 (Fin.ext (by omega))
      have m1 : b.val ≠ i := fun e => n1 (Fin.ext (by omega))
      exact eqAt h2' h0' b (vtx_indicesExcept (by omega) m1) (vtx_indicesExcept (by omega) (by omega))
    rcases eqBlk h2' h0' a0 a1 (by omega) (vtx_indicesExcept (by omega) (by omega))
      (vtx_indicesExcept (by omega) (by omega)) with ⟨p0, p1⟩ | ⟨p0, p1⟩
    · refine ⟨1, by rw [localPermutationMatrix_one₂]; exact one_mem _, funext fun b => ?_⟩
      show τ' b = τ b
      by_cases n0 : b = a0
      · subst n0; exact p0.symm
      by_cases n1 : b = a1
      · subst n1; exact p1.symm
      exact (out b n0 n1).symm
    · refine ⟨adjacentTransposition i, (hJ E u l hl hd).2.2.2.2.2.2.2.1 i, funext fun b => ?_⟩
      have hs : adjacentTransposition i = Equiv.swap a0 a1 := by
        rw [adjacentTransposition, dif_pos ⟨hi1, hi2⟩]
        congr 1 <;> exact Fin.ext (by simp [ha0, ha1])
      show τ' (adjacentTransposition i b) = τ b
      rw [hs]
      by_cases n0 : b = a0
      · subst n0; rw [Equiv.swap_apply_left]; exact p0.symm
      by_cases n1 : b = a1
      · subst n1; rw [Equiv.swap_apply_right]; exact p1.symm
      rw [Equiv.swap_apply_of_ne_of_ne n0 n1]; exact (out b n0 n1).symm

end StepCountBelowAbove
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain IsLocalRing
open scoped Matrix Classical
noncomputable section
namespace UnitaryVanishing
namespace OrdinaryLocusParahoricBlocks
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne IsIntegralLocalVector)
open OrdinaryKernelComparison (KernelIsIntegralOnCoordinates)
open OrdinaryRowComparison (Cmp exists_cmp_of_kernel_integral_of_range_eq dP)
open CoordinateSubspaceOrthogonal (cm cm_apply FirstFlagInclusion SecondFlagInclusion Lo Up nf kernelIsIntegralOnCoordinates_cm_of_crd_one kernelIsIntegralOnCoordinates_cm_inv_transpose kl_int)
variable [Rank] {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ} {A : Type} [AddCommGroup A]

theorem parahoricSubgroup_K {hl : l ≠ 0} {S : Set ℕ} {k : LocalGL₃ u} (hk : k ∈ ParahoricSubgroup u l hl S) : k ∈ KLf u := (Subgroup.mem_inf.1 hk).1

theorem parahoricSubgroup_mono₂ {hl : l ≠ 0} {S S' : Set ℕ} (h : S ⊆ S') : ParahoricSubgroup u l hl S' ≤ ParahoricSubgroup u l hl S := fun k hk => by
  obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 hk
  exact Subgroup.mem_inf.2 ⟨h1, Subgroup.mem_iInf.2 fun b => Subgroup.mem_iInf.2 fun hb =>
    Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 h2 b) (h hb)⟩

theorem tr1 (k : LocalGL₃ u) : (k⁻¹.val)ᵀ * k.valᵀ = 1 := by
  rw [← Matrix.transpose_mul, k.mul_inv, Matrix.transpose_one]

theorem exists_cm_eq_of_isPar {s s' : VLf u →+ A} {W W' : Subs u} {B : AddSubgroup A} (p : IsPar s W B) (p' : IsPar s' W' B)
    (g g' : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)) (m : g * g' = 1) (y : VLf u) : ∃ z, cm s g z = s' y := by
  have : s' y ∈ s.range := by rw [p.range, ← p'.range]; exact ⟨y, rfl⟩
  obtain ⟨x, hx⟩ := this
  exact ⟨g' *ᵥ x, by rw [cm_apply, Matrix.mulVec_mulVec, m, Matrix.one_mulVec, hx]⟩

theorem mvW_mul (g g' : LocalGL₃ u) (W : Subs u) : mvW (g * g') W = mvW g' (mvW g W) := by
  ext y
  simp only [Submodule.mem_comap, Matrix.mulVecLin_apply, Units.val_mul, Matrix.mulVec_mulVec]

theorem dlt_val_eq_diagonal (hl : l ≠ 0) (b : ℕ) : (dlt u l hl b).val =
    Matrix.diagonal fun i : Ixh => (l : DefiniteUnitaryGroup.Ew E u) ^ (if i.val < b then (0 : ℤ) else 1) := rfl

theorem dlt_inv_transpose_eq_diagonal (hl : l ≠ 0) (b : ℕ) : ((dlt u l hl b)⁻¹.val)ᵀ =
    Matrix.diagonal fun i : Ixh => (l : DefiniteUnitaryGroup.Ew E u) ^ (-(if i.val < b then (0 : ℤ) else 1)) := by
  rw [← Matrix.diagonal_transpose]; rfl

theorem small (hd : DegOne u l) {x w : DefiniteUnitaryGroup.Ew E u} (hw : Valued.v w ≤ 1) (h : Valued.v ((l : DefiniteUnitaryGroup.Ew E u)⁻¹ * x - w) ≤ 1) :
    Valued.v x < 1 := by
  have l0 := IwahoriModel.DegreeOnePlaceValuation.l_ne hd
  have h1 : Valued.v ((l : DefiniteUnitaryGroup.Ew E u)⁻¹ * x) ≤ 1 := by
    have := OrdinaryKernelComparison.valued_add_le_one h hw; rwa [sub_add_cancel] at this
  have h2 : x = (l : DefiniteUnitaryGroup.Ew E u) * ((l : DefiniteUnitaryGroup.Ew E u)⁻¹ * x) := by field_simp
  rw [h2, map_mul, hd.2]
  calc WithZero.exp (-1 : ℤ) * Valued.v ((l : DefiniteUnitaryGroup.Ew E u)⁻¹ * x) ≤ WithZero.exp (-1 : ℤ) * 1 := by gcongr
    _ < 1 := by rw [mul_one, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega

theorem single_int (c : Ixh) : IsIntegralLocalVector (Pi.single c (1 : DefiniteUnitaryGroup.Ew E u)) := fun i => by
  by_cases h : i = c
  · subst h; simp
  · simp [h]

theorem valued_lower_block_lt_one (hd : DegOne u l) {hl : l ≠ 0} {P : Ixh → Prop} {s s' : VLf u →+ A} (hs : KernelIsIntegralOnCoordinates P s)
    (K : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)) (hr : ∀ a c, ¬ P a → K a c = 0) (hK : ∀ y, s' y = s (K *ᵥ y)) {b : ℕ}
    (hf : FirstFlagInclusion l hl b s' s) : ∀ a c : Ixh, c.val < b → b ≤ a.val → Valued.v (K a c) < 1 := by
  intro a c hc ha
  by_cases hPa : P a
  swap
  · rw [hr a c hPa, map_zero]; exact zero_lt_one
  have l0 := IwahoriModel.DegreeOnePlaceValuation.l_ne hd
  have hmem : Pi.single c (1 : DefiniteUnitaryGroup.Ew E u) ∈ UnitarySimilitudeShimura.lat u _ (dlt u l hl b) := ⟨Pi.single c 1, single_int c, by
    funext x; rw [dlt_val_eq_diagonal, Matrix.mulVec_diagonal]
    by_cases h : x = c
    · subst h; simp [hc]
    · simp [h]⟩
  obtain ⟨z, ⟨w, hw, rfl⟩, hz⟩ := hf ⟨_, hmem, rfl⟩
  simp only [hK] at hz
  have h0 : s (K *ᵥ ((l : DefiniteUnitaryGroup.Ew E u)⁻¹ • Pi.single c 1) - (l : DefiniteUnitaryGroup.Ew E u)⁻¹ • ((dlt u l hl b).val *ᵥ w)) = 0 := by
    rw [map_sub, hz, sub_self]
  have h1 := (hs _).1 h0 a hPa
  have e : (K *ᵥ ((l : DefiniteUnitaryGroup.Ew E u)⁻¹ • Pi.single c 1) - (l : DefiniteUnitaryGroup.Ew E u)⁻¹ • ((dlt u l hl b).val *ᵥ w)) a =
      (l : DefiniteUnitaryGroup.Ew E u)⁻¹ * K a c - w a := by
    rw [Pi.sub_apply, Matrix.mulVec_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, dlt_val_eq_diagonal,
      Matrix.mulVec_diagonal, if_neg (not_lt.2 ha), zpow_one]
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    field_simp
  rw [e] at h1
  exact small hd (hw a) h1

theorem valued_upper_block_lt_one (hd : DegOne u l) {hl : l ≠ 0} {P : Ixh → Prop} {s s' : VLf u →+ A} (hs : KernelIsIntegralOnCoordinates P s)
    (M : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)) (hr : ∀ a c, ¬ P a → M a c = 0) (hM : ∀ y, s' y = s (M *ᵥ y)) {b : ℕ}
    (hf : SecondFlagInclusion l hl b s' s) : ∀ a c : Ixh, a.val < b → b ≤ c.val → Valued.v (M a c) < 1 := by
  intro a c ha hc
  by_cases hPa : P a
  swap
  · rw [hr a c hPa, map_zero]; exact zero_lt_one
  have l0 := IwahoriModel.DegreeOnePlaceValuation.l_ne hd
  obtain ⟨w, hw, hz⟩ := hf ⟨Pi.single c 1, single_int c, rfl⟩
  simp only [hM] at hz
  have h0 : s (M *ᵥ (((dlt u l hl b)⁻¹.val)ᵀ *ᵥ Pi.single c 1) - ((dlt u l hl b)⁻¹.val)ᵀ *ᵥ w) = 0 := by
    rw [map_sub, hz, sub_self]
  have h1 := (hs _).1 h0 a hPa
  have e : (M *ᵥ (((dlt u l hl b)⁻¹.val)ᵀ *ᵥ Pi.single c 1) - ((dlt u l hl b)⁻¹.val)ᵀ *ᵥ w) a =
      (l : DefiniteUnitaryGroup.Ew E u)⁻¹ * M a c - w a := by
    rw [Pi.sub_apply, dlt_inv_transpose_eq_diagonal, Matrix.mulVec_diagonal, if_pos ha]
    have : (Matrix.diagonal fun i : Ixh => (l : DefiniteUnitaryGroup.Ew E u) ^ (-(if i.val < b then (0 : ℤ) else 1))) *ᵥ
        Pi.single c 1 = Pi.single c ((l : DefiniteUnitaryGroup.Ew E u)⁻¹) := by
      funext x; rw [Matrix.mulVec_diagonal]
      by_cases h : x = c
      · subst h; simp [not_lt.2 hc]
      · simp [h]
    rw [this]
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    simp [mul_comm]
  rw [e] at h1
  exact small hd (hw a) h1

theorem count (hd : DegOne u l) {P P' : Ixh → Prop} {t t' : VLf u →+ A} {K K' : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)}
    (c : Cmp P P' t t' K K') (C : Ixh → Prop) (e1 : ∀ a c, ¬ C a → C c → Valued.v (K a c) < 1)
    (e2 : ∀ a c, ¬ C a → C c → Valued.v (K' a c) < 1) :
    (Finset.univ.filter fun a => P a ∧ C a).card = (Finset.univ.filter fun a => P' a ∧ C a).card :=
  OrdinaryLocusRankCount.count hd c C e1 e2

theorem typ (hJ : JumpNormalFormRotation) (hd : DegOne u l) {hl : l ≠ 0} {S : Set ℕ}
    (hS : S = sAll ∨ ∃ i, 1 ≤ i ∧ i < 2 * Rank.r ∧ S = indicesExcept i) {τ τ' : Ixh → Fin 3}
    (h2 : ∀ b, IsLevelVertex S b → (Finset.univ.filter fun a : Ixh => τ a = 2 ∧ a.val < b).card =
      (Finset.univ.filter fun a : Ixh => τ' a = 2 ∧ a.val < b).card)
    (h0 : ∀ b, IsLevelVertex S b → (Finset.univ.filter fun a : Ixh => τ a = 0 ∧ b ≤ a.val).card =
      (Finset.univ.filter fun a : Ixh => τ' a = 0 ∧ b ≤ a.val).card) :
    ∃ σ : Equiv.Perm Ixh, localPermutationMatrix₂ u σ ∈ ParahoricSubgroup u l hl S ∧ τ' ∘ σ = τ :=
  StepCountBelowAbove.typ hJ hd hS h2 h0

theorem mul_disj {X Y : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)} {Q Q' : Ixh → Prop} (hX : ∀ a b, ¬ Q b → X a b = 0)
    (hY : ∀ b c, ¬ Q' b → Y b c = 0) (hQ : ∀ b, Q b → Q' b → False) : X * Y = 0 := by
  refine Matrix.ext fun a c => ?_
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases h : Q b
  · rw [hY b c fun h' => hQ b h h', mul_zero]
  · rw [hX a b h, zero_mul]

theorem dP_sum (τ : Ixh → Fin 3) :
    dP (u := u) (fun a => τ a = 2) + dP (fun a => τ a = 0) + dP (fun a => τ a = 1) = 1 := by
  refine Matrix.ext fun a c => ?_
  simp only [dP, Matrix.add_apply, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases h : a = c
  · subst h
    rcases (show ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 by decide) (τ a) with h | h | h <;> simp [h]
  · simp [h]

theorem dP_mul (P : Ixh → Prop) : dP (u := u) P * dP P = dP P := by
  simp only [dP, Matrix.diagonal_mul_diagonal]; congr 1; funext a; split_ifs <;> simp

theorem vlt_add {x y : DefiniteUnitaryGroup.Ew E u} (hx : Valued.v x < 1) (hy : Valued.v y < 1) : Valued.v (x + y) < 1 :=
  Valuation.map_add_lt _ hx hy

theorem blk (h : LevelDoubleCosetDecomposition) (hd : DegOne u l) {hl : l ≠ 0} {S : Set ℕ} (τ : Ixh → Fin 3) {t₁ t₁' t₂ t₂' : VLf u →+ A}
    (k1 : KernelIsIntegralOnCoordinates (fun a => τ a = 2) t₁) (k2 : KernelIsIntegralOnCoordinates (fun a => τ a = 0) t₂) {K K' M M' : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)}
    (c1 : Cmp (fun a => τ a = 2) (fun a => τ a = 2) t₁ t₁' K K') (l1 : Lo S K) (l1' : Lo S K')
    (c2 : Cmp (fun a => τ a = 0) (fun a => τ a = 0) t₂ t₂' M M') (u2 : Up S M) (u2' : Up S M') :
    ∃ k ∈ ParahoricSubgroup u l hl S, (∀ y, t₁ (k.val *ᵥ y) = t₁' y) ∧ ∀ y, t₂ ((k⁻¹.val)ᵀ *ᵥ y) = t₂' y := by
  have f20 : ∀ b, τ b = 2 → τ b = 0 → False := fun b h1 h2 => by rw [h1] at h2; exact absurd h2 (by decide)
  have f21 : ∀ b, τ b = 2 → τ b = 1 → False := fun b h1 h2 => by rw [h1] at h2; exact absurd h2 (by decide)
  have f01 : ∀ b, τ b = 0 → τ b = 1 → False := fun b h1 h2 => by rw [h1] at h2; exact absurd h2 (by decide)
  have dR : ∀ q : Fin 3, ∀ a c, ¬ τ a = q → dP (u := u) (fun a => τ a = q) a c = 0 := fun q a c ha => by
    simp [dP, Matrix.diagonal_apply, ha]
  have dC : ∀ q : Fin 3, ∀ a c, ¬ τ c = q → dP (u := u) (fun a => τ a = q) a c = 0 := fun q a c hc => by
    simp only [dP, Matrix.diagonal_apply]
    by_cases h' : a = c
    · subst h'; simp [hc]
    · simp [h']
  let kv := K + M'ᵀ + dP (fun a => τ a = 1)
  let ki := K' + Mᵀ + dP (fun a => τ a = 1)
  have tM1 : M'ᵀ * Mᵀ = dP (u := u) (fun a => τ a = 0) := by
    rw [← Matrix.transpose_mul, c2.m1]; simp [dP]
  have tM2 : Mᵀ * M'ᵀ = dP (u := u) (fun a => τ a = 0) := by
    rw [← Matrix.transpose_mul, c2.m2]; simp [dP]
  have z1 : K * Mᵀ = 0 := mul_disj (fun a b hb => c1.cK a b hb) (fun b c hb => by simp [c2.cK c b hb]) f20
  have z2 : K * dP (fun a => τ a = 1) = 0 := mul_disj (fun a b hb => c1.cK a b hb) (fun b c hb => dR 1 b c hb) f21
  have z3 : M'ᵀ * K' = 0 := mul_disj (fun a b hb => by simp [c2.rK' b a hb]) (fun b c hb => c1.rK' b c hb)
    (fun b h1 h2 => f20 b h2 h1)
  have z4 : M'ᵀ * dP (fun a => τ a = 1) = 0 := mul_disj (fun a b hb => by simp [c2.rK' b a hb])
    (fun b c hb => dR 1 b c hb) f01
  have z5 : dP (fun a => τ a = 1) * K' = 0 := mul_disj (fun a b hb => dC 1 a b hb) (fun b c hb => c1.rK' b c hb)
    (fun b h1 h2 => f21 b h2 h1)
  have z6 : dP (fun a => τ a = 1) * Mᵀ = 0 := mul_disj (fun a b hb => dC 1 a b hb)
    (fun b c hb => by simp [c2.cK c b hb]) (fun b h1 h2 => f01 b h2 h1)
  have w1 : K' * M'ᵀ = 0 := mul_disj (fun a b hb => c1.cK' a b hb) (fun b c hb => by simp [c2.cK' c b hb]) f20
  have w2 : K' * dP (fun a => τ a = 1) = 0 := mul_disj (fun a b hb => c1.cK' a b hb) (fun b c hb => dR 1 b c hb) f21
  have w3 : Mᵀ * K = 0 := mul_disj (fun a b hb => by simp [c2.rK b a hb]) (fun b c hb => c1.rK b c hb)
    (fun b h1 h2 => f20 b h2 h1)
  have w4 : Mᵀ * dP (fun a => τ a = 1) = 0 := mul_disj (fun a b hb => by simp [c2.rK b a hb])
    (fun b c hb => dR 1 b c hb) f01
  have w5 : dP (fun a => τ a = 1) * K = 0 := mul_disj (fun a b hb => dC 1 a b hb) (fun b c hb => c1.rK b c hb)
    (fun b h1 h2 => f21 b h2 h1)
  have w6 : dP (fun a => τ a = 1) * M'ᵀ = 0 := mul_disj (fun a b hb => dC 1 a b hb)
    (fun b c hb => by simp [c2.cK' c b hb]) (fun b h1 h2 => f01 b h2 h1)
  have p1 : kv * ki = 1 := by
    simp only [kv, ki, Matrix.add_mul, Matrix.mul_add]
    rw [c1.m1, tM1, dP_mul, z1, z2, z3, z4, z5, z6]
    simp only [add_zero, zero_add]; exact dP_sum τ
  have p2 : ki * kv = 1 := by
    simp only [kv, ki, Matrix.add_mul, Matrix.mul_add]
    rw [c1.m2, tM2, dP_mul, w1, w2, w3, w4, w5, w6]
    simp only [add_zero, zero_add]; exact dP_sum τ
  have iD : ∀ i j, Valued.v (dP (u := u) (fun a => τ a = 1) i j) ≤ 1 := fun i j => by
    simp only [dP, Matrix.diagonal_apply]; split_ifs <;> simp
  refine ⟨⟨kv, ki, p1, p2⟩, ((h E u l hl hd S).1 _).2 ⟨UnitarySimilitudeShimura.CC.mem_integralGL_iff.2 ⟨fun i j => ?_, fun i j => ?_⟩,
    fun b hb x y hy hx => ?_⟩, fun y => ?_, fun y => ?_⟩
  · show Valued.v (kv i j) ≤ 1
    simp only [kv, Matrix.add_apply, Matrix.transpose_apply]
    exact OrdinaryKernelComparison.valued_add_le_one (OrdinaryKernelComparison.valued_add_le_one (c1.iK i j) (c2.iK' j i)) (iD i j)
  · show Valued.v (ki i j) ≤ 1
    simp only [ki, Matrix.add_apply, Matrix.transpose_apply]
    exact OrdinaryKernelComparison.valued_add_le_one (OrdinaryKernelComparison.valued_add_le_one (c1.iK' i j) (c2.iK j i)) (iD i j)
  · show Valued.v (kv x y) < 1
    have hxy : x ≠ y := fun e => by subst e; omega
    simp only [kv, Matrix.add_apply, Matrix.transpose_apply]
    rw [show dP (u := u) (fun a => τ a = 1) x y = 0 by simp [dP, Matrix.diagonal_apply, hxy], add_zero]
    exact vlt_add (l1 b hb x y hy hx) (u2' b hb y x hy hx)
  · show t₁ (kv *ᵥ y) = t₁' y
    have hz : t₁ ((M'ᵀ + dP (u := u) (fun a => τ a = 1)) *ᵥ y) = 0 := (k1 _).2 fun a ha => by
      have : ((M'ᵀ + dP (u := u) (fun a => τ a = 1)) *ᵥ y) a = 0 := by
        simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.transpose_apply]
        exact Finset.sum_eq_zero fun c _ => by
          rw [c2.cK' c a (fun h' => f20 a ha h'), dR 1 a c (fun h' => f21 a ha h'), add_zero, zero_mul]
      rw [this, map_zero]; exact zero_le
    rw [c1.hK y, show kv = K + (M'ᵀ + dP (fun a => τ a = 1)) by simp only [kv, add_assoc], Matrix.add_mulVec,
      map_add, hz, add_zero]
  · show t₂ (kiᵀ *ᵥ y) = t₂' y
    have hz : t₂ ((K'ᵀ + (dP (u := u) (fun a => τ a = 1))ᵀ) *ᵥ y) = 0 := (k2 _).2 fun a ha => by
      have : ((K'ᵀ + (dP (u := u) (fun a => τ a = 1))ᵀ) *ᵥ y) a = 0 := by
        simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.transpose_apply]
        exact Finset.sum_eq_zero fun c _ => by
          rw [c1.cK' c a (fun h' => f20 a h' ha), dC 1 c a (fun h' => f01 a ha h'), add_zero, zero_mul]
      rw [this, map_zero]; exact zero_le
    have e : kiᵀ = M + (K'ᵀ + (dP (u := u) (fun a => τ a = 1))ᵀ) := by
      simp only [ki, Matrix.transpose_add, Matrix.transpose_transpose]; abel
    rw [c2.hK y, e, Matrix.add_mulVec, map_add, hz, add_zero]

end OrdinaryLocusParahoricBlocks
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open NumberField
open scoped Matrix Classical
noncomputable section
namespace UnitaryVanishing
namespace OrdinaryLocusVertexBounds
open IwahoriModel (Rank LocalGL₃ KLf VLf DegOne IsIntegralLocalVector)
open OrdinaryKernelComparison (KernelIsIntegralOnCoordinates)
open OrdinaryRowComparison (Cmp exists_cmp_of_kernel_integral_of_range_eq)
open CoordinateSubspaceOrthogonal (cm cm_apply FirstFlagInclusion SecondFlagInclusion Lo Up nf kernelIsIntegralOnCoordinates_cm_of_crd_one kernelIsIntegralOnCoordinates_cm_inv_transpose)
open OrdinaryLocusParahoricBlocks (parahoricSubgroup_K parahoricSubgroup_mono₂ tr1 exists_cm_eq_of_isPar mvW_mul valued_lower_block_lt_one valued_upper_block_lt_one count typ blk)
open ParahoricFlagConditionImages (img1 img2)
variable [Rank] {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E} {l : ℕ}

theorem valued_lt_one_of_lo_of_vtx {S : Set ℕ} {K : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)} (h : Lo S K) {b : ℕ} (hb : IsLevelVertex S b) :
    ∀ a c : Ixh, ¬ a.val < b → c.val < b → Valued.v (K a c) < 1 := fun a c ha hc => by
  rcases hb with rfl | rfl | ⟨hb, -⟩
  · omega
  · exact absurd a.2 ha
  · exact h b hb a c hc (not_lt.1 ha)

theorem valued_lt_one_of_up_of_vtx {S : Set ℕ} {K : Matrix Ixh Ixh (DefiniteUnitaryGroup.Ew E u)} (h : Up S K) {b : ℕ} (hb : IsLevelVertex S b) :
    ∀ a c : Ixh, ¬ b ≤ a.val → b ≤ c.val → Valued.v (K a c) < 1 := fun a c ha hc => by
  rcases hb with rfl | rfl | ⟨hb, -⟩
  · omega
  · exact absurd c.2 (not_lt.2 hc)
  · exact h b hb a c (not_le.1 ha) hc

end OrdinaryLocusVertexBounds

variable [IwahoriModel.Rank]

open OrdinaryLocusVertexBounds in
open OrdinaryKernelComparison (KernelIsIntegralOnCoordinates) in
open OrdinaryRowComparison (Cmp exists_cmp_of_kernel_integral_of_range_eq) in
open CoordinateSubspaceOrthogonal (cm cm_apply FirstFlagInclusion SecondFlagInclusion Lo Up nf kernelIsIntegralOnCoordinates_cm_of_crd_one kernelIsIntegralOnCoordinates_cm_inv_transpose) in
open OrdinaryLocusParahoricBlocks (parahoricSubgroup_K parahoricSubgroup_mono₂ tr1 exists_cm_eq_of_isPar mvW_mul valued_lower_block_lt_one valued_upper_block_lt_one count typ blk) in
open ParahoricFlagConditionImages (img1 img2) in
theorem liftK (h : LevelDoubleCosetDecomposition) (hJ : JumpNormalFormRotation) : SameFlagsDifferByLevel := by
  intro E _ _ u l hl hd S hS A _ s₁ s₂ s₁' s₂' W₂ U W₂' U' B₁ B₂ p₁ p₁' p₂ p₂' hU hU' hfl
  have mono : ParahoricSubgroup u l hl sAll ≤ ParahoricSubgroup u l hl S := by
    rcases hS with rfl | ⟨i, -, -, rfl⟩
    · exact le_rfl
    · exact parahoricSubgroup_mono₂ fun b hb => ⟨hb.1, hb.2.1⟩
  obtain ⟨τ, k, hk, e0, e1⟩ := nf hJ hd hl (IwahoriModel.perp U) W₂ hU
  obtain ⟨τ₀, k₀, hk₀, e0₀, e1₀⟩ := nf hJ hd hl (IwahoriModel.perp U') W₂' hU'
  have side : ∀ (τ' : Ixh → Fin 3) (k' : IwahoriModel.LocalGL₃ u), k' ∈ ParahoricSubgroup u l hl S → mvW k' (IwahoriModel.perp U') = coordinateSubspace₃ u τ' 0 →
      mvW k' W₂' = coordinateSubspace₃ u τ' 1 → ∃ K K' M M', Cmp (fun a => τ a = 2) (fun a => τ' a = 2) (cm s₁ k.val)
        (cm s₁' k'.val) K K' ∧ Lo S K ∧ Lo S K' ∧ Cmp (fun a => τ a = 0) (fun a => τ' a = 0)
        (cm s₂ (k⁻¹.val)ᵀ) (cm s₂' (k'⁻¹.val)ᵀ) M M' ∧ Up S M ∧ Up S M' := by
    intro τ' k' hk' f0 f1
    have q1 := kernelIsIntegralOnCoordinates_cm_of_crd_one p₁ k (parahoricSubgroup_K (mono hk)) τ e1
    have q1' := kernelIsIntegralOnCoordinates_cm_of_crd_one p₁' k' (parahoricSubgroup_K hk') τ' f1
    have q2 := kernelIsIntegralOnCoordinates_cm_inv_transpose p₂ k (parahoricSubgroup_K (mono hk)) τ e0
    have q2' := kernelIsIntegralOnCoordinates_cm_inv_transpose p₂' k' (parahoricSubgroup_K hk') τ' f0
    obtain ⟨K, K', c1⟩ := exists_cmp_of_kernel_integral_of_range_eq hd q1 q1' (fun y => exists_cm_eq_of_isPar p₁ p₁' _ _ k.mul_inv (k'.val *ᵥ y))
      (fun y => exists_cm_eq_of_isPar p₁' p₁ _ _ k'.mul_inv (k.val *ᵥ y))
    obtain ⟨M, M', c2⟩ := exists_cmp_of_kernel_integral_of_range_eq hd q2 q2' (fun y => exists_cm_eq_of_isPar p₂ p₂' _ _ (tr1 k) ((k'⁻¹.val)ᵀ *ᵥ y))
      (fun y => exists_cm_eq_of_isPar p₂' p₂ _ _ (tr1 k') ((k⁻¹.val)ᵀ *ᵥ y))
    refine ⟨K, K', M, M', c1, fun b hb => ?_, fun b hb => ?_, c2, fun b hb => ?_, fun b hb => ?_⟩
    · exact valued_lower_block_lt_one hd q1 K c1.rK c1.hK (Set.Subset.trans (Set.Subset.trans (img1 h hd hk' hb s₁').1
        (hfl b hb).1.symm.subset) (img1 h hd (mono hk) hb s₁).2)
    · exact valued_lower_block_lt_one hd q1' K' c1.rK' c1.hK' (Set.Subset.trans (Set.Subset.trans (img1 h hd (mono hk) hb s₁).1
        (hfl b hb).1.subset) (img1 h hd hk' hb s₁').2)
    · exact valued_upper_block_lt_one hd q2 M c2.rK c2.hK (Set.Subset.trans (Set.Subset.trans (img2 h hd hk' hb s₂').1
        (hfl b hb).2.symm.subset) (img2 h hd (mono hk) hb s₂).2)
    · exact valued_upper_block_lt_one hd q2' M' c2.rK' c2.hK' (Set.Subset.trans (Set.Subset.trans (img2 h hd (mono hk) hb s₂).1
        (hfl b hb).2.subset) (img2 h hd hk' hb s₂').2)
  obtain ⟨K, K', M, M', c1, l1, l1', c2, u2, u2'⟩ := side τ₀ k₀ (mono hk₀) e0₀ e1₀
  obtain ⟨σ, hσ, hτ⟩ := typ hJ hd (hl := hl) (τ := τ) (τ' := τ₀) hS
    (fun b hb => by convert count hd c1 (fun a => a.val < b) (valued_lt_one_of_lo_of_vtx l1 hb) (valued_lt_one_of_lo_of_vtx l1' hb))
    (fun b hb => by convert count hd c2 (fun a => b ≤ a.val) (valued_lt_one_of_up_of_vtx u2 hb) (valued_lt_one_of_up_of_vtx u2' hb))
  obtain ⟨-, -, -, -, -, h6, -⟩ := hJ E u l hl hd
  have hk' : k₀ * localPermutationMatrix₂ u σ ∈ ParahoricSubgroup u l hl S := mul_mem (mono hk₀) hσ
  have f0 : mvW (k₀ * localPermutationMatrix₂ u σ) (IwahoriModel.perp U') = coordinateSubspace₃ u τ 0 := by rw [mvW_mul, e0₀, h6, hτ]
  have f1 : mvW (k₀ * localPermutationMatrix₂ u σ) W₂' = coordinateSubspace₃ u τ 1 := by rw [mvW_mul, e1₀, h6, hτ]
  obtain ⟨K, K', M, M', c1, l1, l1', c2, u2, u2'⟩ := side τ _ hk' f0 f1
  obtain ⟨kb, hkb, r1, r2⟩ := blk h hd (hl := hl) τ (kernelIsIntegralOnCoordinates_cm_of_crd_one p₁ k (parahoricSubgroup_K (mono hk)) τ e1)
    (kernelIsIntegralOnCoordinates_cm_inv_transpose p₂ k (parahoricSubgroup_K (mono hk)) τ e0) c1 l1 l1' c2 u2 u2'
  refine ⟨k * kb * (k₀ * localPermutationMatrix₂ u σ)⁻¹, mul_mem (mul_mem (mono hk) hkb) (inv_mem hk'), fun y => ?_, fun y => ?_⟩
  · have := r1 ((k₀ * localPermutationMatrix₂ u σ)⁻¹.val *ᵥ y)
    simp only [cm_apply, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec] at this
    rw [Units.val_mul, Units.val_mul, Matrix.mul_assoc]; exact this
  · have := r2 ((k₀ * localPermutationMatrix₂ u σ).valᵀ *ᵥ y)
    simp only [cm_apply, Matrix.mulVec_mulVec, tr1, Matrix.one_mulVec] at this
    rw [← this]; congr 2
    simp only [mul_inv_rev, inv_inv, Units.val_mul, Matrix.transpose_mul, Matrix.mul_assoc]

end UnitaryVanishing
end
end
