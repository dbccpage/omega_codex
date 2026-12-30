import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.Defs
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Defs
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.MaxToDeRham
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.FrobeniusMaxToCrystalline
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.LiftingRingStatements
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Freeness
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.PeriodRingTensorProducts
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.SwissCheeseGaussNorms
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedDescent
import Mathlib.FieldTheory.Finite.Basic
section

open scoped TensorProduct Matrix
open PadicHodge

namespace PeriodModule
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {A : Type} [CommRing A] [Algebra ℤ_[p] A]
def IsRationalOverField (K : PadicCoeffField p) (z : BdRPlusWithCoefficients p A) : Prop := ∃ (d c : ℕ) (κ : Fin d → Qp p) (a : Fin d → A), (∀ l, κ l ∈ K) ∧
  (p : BdRPlusWithCoefficients p A) ^ c * z = ∑ l, jD p A (G.fD p (κ l)) * coeffAinfToBdRPlus p A (aR p A (a l))
def IsRationalSeriesInT (K : PadicCoeffField p) (z : BdRPlusWithCoefficients p A) : Prop := ∀ N : ℕ, ∃ w : ℕ → BdRPlusWithCoefficients p A, (∀ j, IsRationalOverField K (w j)) ∧
  xiD p A ^ N ∣ z - ∑ j ∈ Finset.range N, w j * jD p A (PadicHodge.W.tD p) ^ j
def chD (A : Type) [CommRing A] [Algebra ℤ_[p] A] (h : Γ p) : BdRPlusWithCoefficients p A := coeffAinfToBdRPlus p A (aR p A (algebraMap ℤ_[p] A (chi h)))
end

variable (p)
def RationalDecompletionOverCoefficients : Prop := ∀ (A : Type) [CommRing A] [Algebra ℤ_[p] A] (ι : Type) [Fintype ι] [DecidableEq ι]
  (H : Subgroup (Γ p)) (V : Γ p → Matrix ι ι A) (c : ℕ), Coef p A → Rp H V →
  ∃ (K : PadicCoeffField p) (H' : Subgroup (Γ p)) (M : GL ι (BdRPlusWithCoefficients p A)) (U : Γ p → Matrix ι ι (BdRPlusWithCoefficients p A)),
    FiniteDimensional ℚ_[p] K ∧ IsOpen (H' : Set (Γ p)) ∧ H' ≤ H ∧ (∀ g ∈ H', ∀ a ∈ K, g a = a) ∧
    (∀ g ∈ H', (V g).map ((coeffAinfToBdRPlus p A).comp (aR p A)) * M.val.map (gD A g) = M.val * U g) ∧
    (∀ g ∈ H', ∀ i j, IsRationalSeriesInT K (U g i j)) ∧ (∀ g ∈ H', chi g = 1 → U g = 1) ∧
    ∀ g ∈ H', ∀ i j, IsSmallInDeRham p A 1 c ((U g - 1) i j)

def ApproximateInvariantsRational : Prop := ∃ c₀ : ℕ, ∀ (K : PadicCoeffField p) (H : Subgroup (Γ p)), FiniteDimensional ℚ_[p] K →
  IsOpen (H : Set (Γ p)) → (∀ g ∈ H, ∀ a ∈ K, g a = a) → ∃ K' : PadicCoeffField p, FiniteDimensional ℚ_[p] K' ∧ K ≤ K' ∧
  ∀ (C : Type) [CommRing C] [Algebra ℤ_[p] C] (ι : Type) [Fintype ι] [DecidableEq ι]
    (U : Γ p → Matrix ι ι (BdRPlusWithCoefficients p C)) (g N : ℕ) (z : ι → BdRPlusWithCoefficients p C), BreuilKisin.FF p C →
    (∀ a ∈ H, ∀ b ∈ H, U (a * b) = U a * (U b).map (gD C a)) →
    (∀ h ∈ H, ∀ i j, IsRationalSeriesInT K (U h i j)) → (∀ h ∈ H, chi h = 1 → U h = 1) →
    (∀ h ∈ H, ∀ i j, IsSmallInDeRham p C 1 c₀ ((U h - 1) i j)) →
    (∀ h ∈ H, ∀ i, xiD p C ^ N ∣ (U h *ᵥ fun l => gD C h (z l)) i - chD C h ^ g * z i) →
    ∃ (c : ℕ) (w : ι → ℕ → BdRPlusWithCoefficients p C), (∀ i j, IsRationalOverField K' (w i j)) ∧
      ∀ i, xiD p C ^ N ∣ (p : BdRPlusWithCoefficients p C) ^ c * z i - ∑ j ∈ Finset.range N, w i j * jD p C (PadicHodge.W.tD p) ^ j

def XiDivisibilityByLinearForms : Prop := ∀ (A : Type) [CommRing A] [Algebra ℤ_[p] A] (κ r : ℕ) (z : Fin r → BdRPlusWithCoefficients p A), Coef p A →
  ∃ (J : Type) (a : J → Fin r → A), ∀ (C : Type) [CommRing C] [Algebra ℤ_[p] C] (y : A →ₐ[ℤ_[p]] C)
    (v : Fin r → C), BreuilKisin.FF p C →
    (xiD p C ^ κ ∣ ∑ l, coeffAinfToBdRPlus p C (aR p C (v l)) * xD y (z l) ↔ ∀ j, ∑ l, v l * y (a j l) = 0)

def ClPer : Prop := ∀ (A : Type) [CommRing A] [Algebra ℤ_[p] A] (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E]
  (o : OE E →ₐ[ℤ_[p]] A) (ι : Type) [Fintype ι] [DecidableEq ι] (H : Subgroup (Γ p))
  (V : Γ p → Matrix ι ι A) (g : ℕ) (k : Sg E → ℕ), Coef p A → Big H E → Rp H V →
  ∃ (r : ℕ) (x : Fin r → ι → BmaxPlusWithCoefficients p A) (J : Type) (a : J → Fin r → A),
    ∀ (C : Type) [CommRing C] [Algebra ℤ_[p] C] (y : A →ₐ[ℤ_[p]] C), BreuilKisin.FF p C →
      (∀ v : Fin r → C, lc y x v = 0 → v = 0) ∧
      (∀ v : Fin r → C, Per H (bcR y V) (y.comp o) g k (lc y x v) ↔ ∀ j, ∑ l, v l * y (a j l) = 0) ∧
      ∀ z, Per H (bcR y V) (y.comp o) g k z → ∃ (c : ℕ) (v : Fin r → C), (p : BmaxPlusWithCoefficients p C) ^ c • z = lc y x v

def PerCl : Prop := ∀ (A : Type) [CommRing A] [Algebra ℤ_[p] A] (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E]
  (o : OE E →ₐ[ℤ_[p]] A) (ι : Type) [Fintype ι] [DecidableEq ι] (H : Subgroup (Γ p))
  (V : Γ p → Matrix ι ι A) (g : ℕ) (k : Sg E → ℕ), Coef p A → Big H E → Rp H V →
  ∃ S : Set A,
    (∀ (E' : PadicCoeffField p) (h : E ≤ E') (x : A →ₐ[ℤ_[p]] OE E'), FiniteDimensional ℚ_[p] E' → x.comp o = inc h →
      (HasPer H (bcR x V) (inc h) g k ↔ ∀ s ∈ S, x s = 0)) ∧
    ∀ (C : Type) [CommRing C] [Algebra ℤ_[p] C] (y : A →ₐ[ℤ_[p]] C) (E' : PadicCoeffField p) (h : E ≤ E')
      (π : C →ₐ[ℤ_[p]] OE E'), BreuilKisin.FF p C → FiniteDimensional ℚ_[p] E' → (π.comp y).comp o = inc h →
      (∀ c, π c = 0 → IsNilpotent c) → (∀ s ∈ S, y s = 0) →
      HasPer H (bcR (π.comp y) V) (inc h) g k →
      (∀ x x', Per H (bcR (π.comp y) V) (inc h) g k x → Per H (bcR (π.comp y) V) (inc h) g k x' →
        ∃ a b : OE E', (a ≠ 0 ∨ b ≠ 0) ∧ (fun i => BreuilKisin.aB _ a * x i) = fun i => BreuilKisin.aB _ b * x' i) →
      ∃ z, Per H (bcR y V) (y.comp o) g k z ∧ baseChangePeriodVector π z ≠ 0

structure CompoundMatrixLaws : Prop where
  mul : ∀ (R : Type) [CommRing R] (m i : ℕ) (M N : Matrix (Fin m) (Fin m) R), cmp i (M * N) = cmp i M * cmp i N
  one : ∀ (R : Type) [CommRing R] (m i : ℕ), cmp i (1 : Matrix (Fin m) (Fin m) R) = 1
  map : ∀ (R S : Type) [CommRing R] [CommRing S] (f : R →+* S) (m i : ℕ) (M : Matrix (Fin m) (Fin m) R),
    cmp i (M.map f) = (cmp i M).map f
  tri : ∀ (R : Type) [CommRing R] (m i : ℕ) (M : Matrix (Fin m) (Fin m) R) (s u : Sub m i),
    M.BlockTriangular id → (∀ a ∈ u.1, ∀ b, b.val < a.val → b ∈ u.1) →
    cmp i M s u = if s = u then ∏ a ∈ u.1, M a a else 0
  diag : ∀ (R : Type) [CommRing R] (m i : ℕ) (d : Fin m → R),
    cmp i (Matrix.diagonal d) = Matrix.diagonal fun s : Sub m i => ∏ a ∈ s.1, d a
  smul : ∀ (R : Type) [CommRing R] (m i : ℕ) (c : R) (M : Matrix (Fin m) (Fin m) R), cmp i (c • M) = c ^ i • cmp i M
  top : ∀ (R : Type) [CommRing R] (m : ℕ) (M : Matrix (Fin m) (Fin m) R) (s u : Sub m m), cmp m M s u = M.det

def PerOp : Prop := ∀ (A : Type) [CommRing A] [Algebra ℤ_[p] A] (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E]
  (o : OE E →ₐ[ℤ_[p]] A) (ι : Type) [Fintype ι] [DecidableEq ι] (H : Subgroup (Γ p))
  (V : Γ p → Matrix ι ι A) (g : ℕ) (k : Sg E → ℕ) (E₀ : PadicCoeffField p) (h₀ : E ≤ E₀) (x₀ : A →ₐ[ℤ_[p]] OE E₀),
  Coef p A → Big H E → Rp H V → FiniteDimensional ℚ_[p] E₀ → x₀.comp o = inc h₀ →
  ¬ HasPer H (bcR x₀ V) (inc h₀) g k → ∃ s : A, x₀ s ≠ 0 ∧
    ∀ (E' : PadicCoeffField p) (h : E ≤ E') (x : A →ₐ[ℤ_[p]] OE E'), FiniteDimensional ℚ_[p] E' → x.comp o = inc h →
      x s ≠ 0 → ¬ HasPer H (bcR x V) (inc h) g k

end
end PeriodModule
end
section

open scoped TensorProduct Matrix
open PadicHodge

namespace PeriodModule.PeriodModuleCoordinates
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {A C : Type} [CommRing A] [Algebra ℤ_[p] A] [CommRing C] [Algebra ℤ_[p] C] {ι : Type} {r : ℕ}

theorem lc_zero (y : A →ₐ[ℤ_[p]] C) (x : Fin r → ι → BmaxPlusWithCoefficients p A) : lc y x (0 : Fin r → C) = 0 := by
  funext i; simp [lc]

theorem lc_comb (y : A →ₐ[ℤ_[p]] C) (x : Fin r → ι → BmaxPlusWithCoefficients p A) (v w : Fin r → C) (a b : C) :
    lc y x (fun l => a * v l - b * w l) = fun i => BreuilKisin.aB C a * lc y x v i - BreuilKisin.aB C b * lc y x w i := by
  funext i
  simp only [lc, map_sub, map_mul, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]

theorem baseChangePeriodVector_linearCombination {D : Type} [CommRing D] [Algebra ℤ_[p] D] (y : A →ₐ[ℤ_[p]] C) (π : C →ₐ[ℤ_[p]] D)
    (x : Fin r → ι → BmaxPlusWithCoefficients p A) (v : Fin r → C) :
    baseChangePeriodVector π (lc y x v) = lc (π.comp y) x fun l => π (v l) := by
  funext i
  simp only [baseChangePeriodVector, lc, map_sum, map_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1
  · simp [BreuilKisin.aB, Mor.morphism_map_toBmax, Mor.morphism_map_coeff, mx]
  · exact Mor.B_comp (mx y) (mx π) (mx (π.comp y)) (fun _ => rfl) (fun _ => rfl) _
end

theorem iota_pow {A : Type} [CommRing A] [Algebra ℤ_[p] A] (c : ℕ) (b : BmaxPlusWithCoefficients p A) :
    iota p A ((p : BmaxPlusWithCoefficients p A) ^ c * b) = (p : BdRPlusWithCoefficients p A) ^ c * iota p A b := by
  unfold iota
  split_ifs with h
  · simp [map_mul, map_pow, map_natCast]
  · simp

section
variable {A : Type} [CommRing A] [Algebra ℤ_[p] A] {ι : Type} [Fintype ι] [DecidableEq ι]
  {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]

omit [DecidableEq ι] in
theorem per_smul {H : Subgroup (Γ p)} {V : Γ p → Matrix ι ι A} {o : OE E →ₐ[ℤ_[p]] A} {g : ℕ}
    {k : Sg E → ℕ} {z : ι → BmaxPlusWithCoefficients p A} (hz : Per H V o g k z) (c : ℕ) :
    Per H V o g k ((p : BmaxPlusWithCoefficients p A) ^ c • z) := by
  obtain ⟨h1, h2, h3⟩ := hz
  refine ⟨fun i => ?_, fun h hh => ?_, fun σ i => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_pow, map_natCast, h1 i]
    ring
  · have e : (fun i => BreuilKisin.gB A h (((p : BmaxPlusWithCoefficients p A) ^ c • z) i)) =
        (p : BmaxPlusWithCoefficients p A) ^ c • fun i => BreuilKisin.gB A h (z i) := by
      funext i
      simp [map_mul, map_pow, map_natCast]
    rw [e, Matrix.mulVec_smul, h2 h hh, smul_comm]
  · simp only [Pi.smul_apply, smul_eq_mul, iota_pow]
    exact (h3 σ i).trans ⟨(p : BdRPlusWithCoefficients p A) ^ c, by ring⟩

omit [DecidableEq ι] in
theorem has_iff {C : Type} [CommRing C] [Algebra ℤ_[p] C] {H : Subgroup (Γ p)} {V : Γ p → Matrix ι ι A}
    {o : OE E →ₐ[ℤ_[p]] A} {g : ℕ} {k : Sg E → ℕ} {r : ℕ} {x : Fin r → ι → BmaxPlusWithCoefficients p A} {J : Type}
    {a : J → Fin r → A} {y : A →ₐ[ℤ_[p]] C} (h1 : ∀ v : Fin r → C, lc y x v = 0 → v = 0)
    (h2 : ∀ v : Fin r → C, Per H (bcR y V) (y.comp o) g k (lc y x v) ↔ ∀ j, ∑ l, v l * y (a j l) = 0)
    (h3 : ∀ z, Per H (bcR y V) (y.comp o) g k z →
      ∃ (c : ℕ) (v : Fin r → C), (p : BmaxPlusWithCoefficients p C) ^ c • z = lc y x v) :
    HasPer H (bcR y V) (y.comp o) g k ↔ ∃ v : Fin r → C, v ≠ 0 ∧ ∀ j, ∑ l, v l * y (a j l) = 0 := by
  constructor
  · rintro ⟨z, hz, hz0⟩
    obtain ⟨c, v, hcv⟩ := h3 z hz
    refine ⟨v, fun hv => hz0 ?_, (h2 v).1 (hcv ▸ per_smul hz c)⟩
    rw [hv, lc_zero] at hcv
    funext i
    have := congrFun hcv i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    exact ((PadicHodge.isUnit_p_bmaxPlus (p := p) (A := C)).pow c).mul_right_eq_zero.1 this
  · rintro ⟨v, hv, hk⟩
    exact ⟨lc y x v, (h2 v).2 hk, fun h0 => hv (h1 v h0)⟩
end

end
end PeriodModule.PeriodModuleCoordinates
end
section

open scoped Matrix
open PadicHodge

namespace PeriodModule
namespace VandermondePeriodIndependence
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A]

theorem frobenius_padicInt_eq (a : ℤ_[p]) : BreuilKisin.fB A (W.zB p A a) = W.zB p A a := by
  simp only [BreuilKisin.fB, W.zB, RingHom.comp_apply, Mor.morphism_map_toBmax, Mor.morphism_map_ainf]
  congr 2
  exact AlgHom.commutes _ a

theorem zB_natCast_prime : W.zB p A (p : ℤ_[p]) = (p : BmaxPlusWithCoefficients p A) := map_natCast _ _

theorem pows {N : ℕ} {ι : Type} (e : Fin N → ℕ) (u : Fin N → ι → BmaxPlusWithCoefficients p A)
    (hu : ∀ l i, BreuilKisin.fB A (u l i) = (p : BmaxPlusWithCoefficients p A) ^ e l * u l i) (c : Fin N → ℤ_[p])
    (hs : ∀ i, ∑ l, W.zB p A (c l) * u l i = 0) (k : ℕ) (i : ι) :
    ∑ l, W.zB p A (c l) * ((p : BmaxPlusWithCoefficients p A) ^ e l) ^ k * u l i = 0 := by
  induction k with
  | zero => simpa using hs i
  | succ k ih =>
    have := congrArg (BreuilKisin.fB A) ih
    rw [map_sum, map_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, map_mul, frobenius_padicInt_eq, map_pow, map_pow, map_natCast, hu]
    ring

theorem vandermonde_frobenius_eigenvectors_independent {N : ℕ} {ι : Type} (e : Fin N → ℕ) (he : Function.Injective e) (u : Fin N → ι → BmaxPlusWithCoefficients p A)
    (hu : ∀ l i, BreuilKisin.fB A (u l i) = (p : BmaxPlusWithCoefficients p A) ^ e l * u l i) (c : Fin N → ℤ_[p])
    (hs : ∀ i, ∑ l, W.zB p A (c l) * u l i = 0) (l : Fin N) : c l = 0 ∨ u l = 0 := by
  classical
  set V : Matrix (Fin N) (Fin N) ℤ_[p] := Matrix.vandermonde fun l => (p : ℤ_[p]) ^ e l with hV
  have hdet : V.det ≠ 0 := by
    rw [hV, Matrix.det_vandermonde_ne_zero_iff]
    intro a b h
    have h1 : ((p ^ e a : ℕ) : ℤ_[p]) = ((p ^ e b : ℕ) : ℤ_[p]) := by simpa using h
    have h2 : p ^ e a = p ^ e b := Nat.cast_injective h1
    exact he (Nat.pow_right_injective (Fact.out : p.Prime).two_le h2)
  by_cases hc : c l = 0
  · exact Or.inl hc
  right
  funext i
  show u l i = 0
  set w : Fin N → BmaxPlusWithCoefficients p A := fun l => W.zB p A (c l) * u l i
  have h1 : Matrix.vecMul w (V.map (W.zB p A)) = 0 := by
    funext k
    have := pows e u hu c hs k i
    rw [Pi.zero_apply, ← this]
    simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, hV, Matrix.vandermonde_apply, w]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_pow, map_pow, zB_natCast_prime]; ring
  have h2 : Matrix.vecMul w ((V.map (W.zB p A)) * (V.map (W.zB p A)).adjugate) = 0 := by
    rw [← Matrix.vecMul_vecMul, h1, Matrix.zero_vecMul]
  rw [Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one,
    show (V.map (W.zB p A)).det = W.zB p A V.det by rw [RingHom.map_det]; rfl] at h2
  have h3 := congrFun h2 l
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, w] at h3
  rw [← mul_assoc, ← map_mul] at h3
  exact (isUnit_bmaxPlus_padicInt_of_ne_zero (mul_ne_zero hdet hc)).mul_left_cancel (h3.trans (mul_zero _).symm)

end
end VandermondePeriodIndependence
end PeriodModule
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z

namespace PeriodModule
namespace PeriodRingRankBound
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A]

abbrev periodRingBaseChange : B0 p →+* BmaxPlusWithCoefficients p A := (mx (Algebra.ofId ℤ_[p] A)).B

theorem galois_periodRingBaseChange (h : Γ p) (b : B0 p) : BreuilKisin.gB A h (periodRingBaseChange b) = periodRingBaseChange (BreuilKisin.gB ℤ_[p] h b) :=
  (Mor.sq (mx (Algebra.ofId ℤ_[p] A)) (mσ A h) (mσ ℤ_[p] h) (mx (Algebra.ofId ℤ_[p] A))
    (fun _ => rfl) (fun _ => rfl)).2.2.1 b

theorem frobenius_periodRingBaseChange (b : B0 p) : BreuilKisin.fB A (periodRingBaseChange b) = periodRingBaseChange (BreuilKisin.fB ℤ_[p] b) :=
  (Mor.sq (mx (Algebra.ofId ℤ_[p] A)) (mφ p A) (mφ p ℤ_[p]) (mx (Algebra.ofId ℤ_[p] A))
    (fun _ => rfl) (fun _ => rfl)).2.2.1 b

theorem g_aB (h : Γ p) (a : A) : BreuilKisin.gB A h (BreuilKisin.aB (p := p) A a) = BreuilKisin.aB A a := W.σ_a h a

theorem f_aB (a : A) : BreuilKisin.fB (p := p) A (BreuilKisin.aB A a) = BreuilKisin.aB A a := by
  simp only [BreuilKisin.fB, BreuilKisin.aB, RingHom.comp_apply, Mor.morphism_map_toBmax, Mor.morphism_map_coeff]; rfl

theorem periodRingBaseChange_padicInt (a : ℤ_[p]) : periodRingBaseChange (W.zB p ℤ_[p] a) = W.zB p A a := by
  simp only [periodRingBaseChange, W.zB, RingHom.comp_apply, Mor.morphism_map_toBmax, Mor.morphism_map_ainf]; rfl

section
variable {n d : ℕ} (e : Module.Basis (Fin d) ℤ_[p] A) (c : (Fin (n * d) → B0 p) ≃+ (Fin n → BmaxPlusWithCoefficients p A))
  (hc : ∀ y i, c y i = ∑ k, BreuilKisin.aB A (e k) * periodRingBaseChange (y (finProdFinEquiv (i, k))))
include hc

theorem c_g (h : Γ p) (y : Fin (n * d) → B0 p) :
    c (fun k => BreuilKisin.gB ℤ_[p] h (y k)) = fun i => BreuilKisin.gB A h (c y i) := by
  funext i
  rw [hc, hc, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, g_aB, galois_periodRingBaseChange]

theorem c_f (y : Fin (n * d) → B0 p) :
    c (fun k => BreuilKisin.fB ℤ_[p] (y k)) = fun i => BreuilKisin.fB A (c y i) := by
  funext i
  rw [hc, hc, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, f_aB, frobenius_periodRingBaseChange]

theorem c_smul (b : B0 p) (y : Fin (n * d) → B0 p) : c (b • y) = periodRingBaseChange (A := A) b • c y := by
  funext i
  rw [hc, Pi.smul_apply, hc, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, map_mul]; ring
end

theorem toDeRham_padicInt (a : ℤ_[p]) : ιp (W.zB p ℤ_[p] a) = G.qD p (a : ℚ_[p]) := by
  rw [ιp_z, G.algClosureToBdRPlus_padicInt, G.qD_eq_aD_algebraMap]

theorem rank_bd2 (F K : Type) {Λ Gp : Type} [Field F] [Field K] [CommRing Λ] [IsDomain Λ] [Algebra F K]
    [Algebra K Λ] [Algebra F Λ] [IsScalarTower F K Λ] [Module.Finite F K] {N : ℕ} (σ : Gp → Λ →+* Λ)
    (ρ : Gp → Matrix (Fin N) (Fin N) Λ)
    (hK : ∀ a b : Λ, b ≠ 0 → (∀ g, σ g a * b = a * σ g b) → ∃ κ : K, a = κ • b)
    (hf : ∀ g (z : K), σ g (algebraMap K Λ z) = algebraMap K Λ z) (d : ℕ) (v : Fin d → Fin N → Λ)
    (h1 : ∀ g i, ρ g *ᵥ (σ g ∘ v i) = v i) (h2 : LinearIndependent F v) : d ≤ N * Module.finrank F K := by
  let τ : Gp → (Fin N → Λ) →+ (Fin N → Λ) := fun g =>
    ((ρ g).mulVecLin.toAddMonoidHom).comp ((σ g).toAddMonoidHom.compLeft _)
  have τe : ∀ g v, τ g v = ρ g *ᵥ (σ g ∘ v) := fun _ _ => rfl
  have hτ : ∀ g (c : Λ) v, τ g (c • v) = σ g c • τ g v := fun g c v => by
    rw [τe, τe, ← Matrix.mulVec_smul]; congr 1; ext; simp
  let L' : Submodule K (Fin N → Λ) :=
    { carrier := {x | ∀ g, τ g x = x}
      zero_mem' := fun g => map_zero _
      add_mem' := fun {x y} a b g => by rw [map_add, a, b]
      smul_mem' := fun z x a g => by rw [← algebraMap_smul Λ, hτ, a, hf] }
  have fin : Module.rank K L' ≤ N := rank_le (n := N) fun s hs => by
    have := BreuilKisin.LimitsOfData.indep σ τ hτ hK _ (fun g (l : s) => l.1.2 g) (hs.map' L'.subtype L'.ker_subtype)
    simpa using this.fintype_card_le_finrank
  have : Module.Finite K L' := Module.rank_lt_aleph0_iff.1 (fin.trans_lt Cardinal.natCast_lt_aleph0)
  have : Module.Finite F L' := Module.Finite.trans K L'
  have hfr : Module.finrank K L' ≤ N := Module.finrank_le_of_rank_le fin
  have : LinearIndependent F fun i => (⟨v i, fun g => h1 g i⟩ : L') :=
    LinearIndependent.of_comp (L'.subtype.restrictScalars F) h2
  have h3 := this.fintype_card_le_finrank
  rw [Fintype.card_fin, ← Module.finrank_mul_finrank F K L'] at h3
  calc d ≤ _ := h3
    _ ≤ Module.finrank F K * N := Nat.mul_le_mul_left _ hfr
    _ = _ := Nat.mul_comm _ _

theorem fin_eig (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (H : Subgroup (Γ p)) (hH : IsOpen (H : Set (Γ p)))
    (n : ℕ) (V : Γ p → Matrix (Fin n) (Fin n) (OE E)) :
    ∃ r : ℕ, ∀ (g N : ℕ) (e : Fin N → ℕ), Function.Injective e → ∀ u : Fin N → Fin n → BmaxPlusWithCoefficients p (OE E),
      (∀ l, u l ≠ 0) → (∀ l i, BreuilKisin.fB (OE E) (u l i) = (p : BmaxPlusWithCoefficients p (OE E)) ^ e l * u l i) →
      (∀ l, ∀ h ∈ H, (V h).map (BreuilKisin.aB (OE E)) *ᵥ (fun i => BreuilKisin.gB (OE E) h (u l i)) =
        W.zB p (OE E) (chi h) ^ g • u l) →
      N ≤ r := by
  classical
  obtain ⟨K, hK, hKH, -⟩ := BreuilKisin.ART.ex_N hH
  set bs := Module.finBasis ℤ_[p] (OE E)
  set d := Module.finrank ℤ_[p] (OE E)
  obtain ⟨r, r₀, c, hc, hmul, haB, -, -, -⟩ := (BreuilKisin.ops p).res (OE E) n d bs
  let _ : Algebra K (BdRPlus p) := ((G.fD p).comp (algebraMap K (Qp p))).toAlgebra
  have : IsScalarTower ℚ_[p] K (BdRPlus p) := .of_algebraMap_eq fun q => (G.algClosureToBdRPlus_padic q).symm
  refine ⟨n * d * Module.finrank ℚ_[p] K, fun g N e he u hu0 hf hg => ?_⟩
  set ρ : Γ p → Matrix (Fin (n * d)) (Fin (n * d)) ℤ_[p] := fun h =>
    ((((cyclotomicCharacter (Qp p) p h.toRingEquiv)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ^ g) • r₀ (V h) with hρ
  set y : Fin N → Fin (n * d) → B0 p := fun l => c.symm (u l) with hy
  have cy : ∀ l, c (y l) = u l := fun l => c.apply_symm_apply _
  have yf : ∀ l k, BreuilKisin.fB ℤ_[p] (y l k) = (p : B0 p) ^ e l * y l k := by
    intro l k
    have h1 : c (fun k => BreuilKisin.fB ℤ_[p] (y l k)) = c (((p : B0 p) ^ e l) • y l) := by
      rw [c_f bs c hc, c_smul bs c hc, cy]
      funext i
      rw [hf, Pi.smul_apply, smul_eq_mul, map_pow, map_natCast]
    exact congrFun (c.injective h1) k
  have yg : ∀ l, ∀ h ∈ K.fixingSubgroup,
      (ρ h).map (BreuilKisin.aB ℤ_[p]) *ᵥ (fun k => BreuilKisin.gB ℤ_[p] h (y l k)) = y l := by
    intro l h hh
    have h1 : c ((r₀ (V h)).map (BreuilKisin.aB ℤ_[p]) *ᵥ (fun k => BreuilKisin.gB ℤ_[p] h (y l k))) =
        c (W.zB p ℤ_[p] (chi h) ^ g • y l) := by
      rw [← haB, hmul, c_g bs c hc, cy, hg l h (hKH hh), c_smul bs c hc, cy, map_pow, periodRingBaseChange_padicInt]
    have h2 := c.injective h1
    funext k
    have h3 := congrFun h2 k
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at h3 ⊢
    simp only [hρ, Matrix.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum, h3]
    rw [← mul_assoc, BreuilKisin.LimitsOfData.aB_z, ← map_pow, ← map_mul, chi, ← Units.val_pow_eq_pow_val,
      ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← mul_pow, inv_mul_cancel, one_pow, Units.val_one,
      map_one, one_mul]
  have vinv : ∀ (h : K.fixingSubgroup) l, (ρ h).map (ιp.comp (BreuilKisin.aB ℤ_[p])) *ᵥ
      (σDp (h : Γ p) ∘ (ιp ∘ y l)) = ιp ∘ y l := by
    intro h l
    funext k
    have h1 := congrArg ιp (congrFun (yg l h h.2) k)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul] at h1
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Function.comp_apply, RingHom.comp_apply]
    rw [← h1]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← ιp_σ]; rfl
  have hli : LinearIndependent ℚ_[p] fun l => ιp ∘ y l := by
    rw [Fintype.linearIndependent_iff]
    intro a ha l
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ_[p]) a
    choose z hz using hb
    have hz' : ∀ i, (z i : ℚ_[p]) = (b : ℤ_[p]) * a i := hz
    have hsum : ∀ k, ∑ l, W.zB p ℤ_[p] (z l) * y l k = 0 := by
      intro k
      apply ιp_inj
      have h1 := congrArg (G.qD p (b : ℤ_[p]) * ·) (congrFun ha k)
      simp only [Finset.sum_apply, Algebra.smul_def, Pi.zero_apply, mul_zero, Finset.mul_sum] at h1
      rw [map_sum, map_zero, ← h1]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [map_mul, toDeRham_padicInt, hz', map_mul, mul_assoc]
      rfl
    rcases VandermondePeriodIndependence.vandermonde_frobenius_eigenvectors_independent e he y yf z hsum l with h | h
    · have h2 := hz' l
      rw [h, PadicInt.coe_zero] at h2
      exact (mul_eq_zero.1 h2.symm).resolve_left (by simp)
    · exact absurd (by rw [← cy, h, map_zero]) (hu0 l)
  exact rank_bd2 ℚ_[p] K (fun h : K.fixingSubgroup => σDp (h : Γ p))
    (fun h => (ρ h).map (ιp.comp (BreuilKisin.aB ℤ_[p])))
    (fun a b hb h => by
      obtain ⟨κ, h1, h2⟩ := BreuilKisin.LimitsOfData.ratio (K := K) a b hb fun g hg => h ⟨g, hg⟩
      exact ⟨⟨κ, h1⟩, h2⟩)
    (fun g z => (G.galois_algClosureToBdRPlus _ _).trans (congrArg _ ((IntermediateField.mem_fixingSubgroup_iff _ _).1 g.2 _ z.2)))
    N _ vinv hli

end
end PeriodRingRankBound
end PeriodModule
end
section

open PadicHodge PadicHodge.V

namespace PeriodModule
namespace AdditiveHomProportionality
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable (p) in
def Kq (f : ℕ) : Subring (Fl p) where
  carrier := {x | x ^ p ^ f.factorial = x}
  zero_mem' := by simp [(Fact.out : p.Prime).ne_zero]
  one_mem' := by simp
  add_mem' {a b} ha hb := by simp only [Set.mem_ofPred_eq] at *; rw [add_pow_char_pow, ha, hb]
  mul_mem' {a b} ha hb := by simp only [Set.mem_ofPred_eq] at *; rw [mul_pow, ha, hb]
  neg_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at *
    rw [neg_pow, ha, neg_one_pow_char_pow, neg_one_mul]

theorem galois_mem_Kq (f : ℕ) (g : Γ p) : ∀ x ∈ Kq p f, σF g x ∈ Kq p f := fun x hx => by
  change σF g x ^ _ = _
  rw [← map_pow]; exact congrArg _ hx

instance (f : ℕ) : Finite (Kq p f) := (O.fin_fix (R := Fl p) (q_gt (p := p) f)).to_subtype

def σK (f : ℕ) (g : Γ p) : Kq p f →+* Kq p f := (σF g).restrict _ _ (galois_mem_Kq f g)

theorem σK_mul (f : ℕ) (g h : Γ p) (x) : σK f (g * h) x = σK f g (σK f h x) :=
  Subtype.ext (σF_mul g h x.1)
theorem σK_one (f : ℕ) (x) : σK f (1 : Γ p) x = x := Subtype.ext (σF_one x.1)

end
end AdditiveHomProportionality
end PeriodModule

namespace PeriodModule
namespace AdditiveHomProportionality
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem cyc (f : ℕ) (H : Subgroup (Γ p)) : ∃ h₁ ∈ H, ∀ g ∈ H, ∃ n : ℤ, (h₁ ^ n)⁻¹ * g ∈ FiniteFieldFixingSubgroup p f := by
  classical
  let _ : Fintype (Kq p f) := Fintype.ofFinite _
  let _ : Field (Kq p f) := Fintype.fieldOfDomain _
  let _ : Algebra (ZMod p) (Kq p f) := ZMod.algebra _ p
  let e : Γ p → (Kq p f ≃+* Kq p f) := fun g => RingEquiv.ofRingHom (σK f g) (σK f g⁻¹)
    (RingHom.ext fun x => by rw [RingHom.comp_apply, ← σK_mul, mul_inv_cancel, σK_one]; rfl)
    (RingHom.ext fun x => by rw [RingHom.comp_apply, ← σK_mul, inv_mul_cancel, σK_one]; rfl)
  let ψ : Γ p →* (Kq p f ≃ₐ[ZMod p] Kq p f) :=
    { toFun := fun g => AlgEquiv.ofRingEquiv (f := e g) fun x =>
        RingHom.congr_fun (RingHom.ext_zmod (((e g) : Kq p f →+* Kq p f).comp (algebraMap _ _))
          (algebraMap (ZMod p) (Kq p f))) x
      map_one' := AlgEquiv.ext fun x => σK_one f x
      map_mul' := fun g h => AlgEquiv.ext fun x => σK_mul f g h x }
  obtain ⟨γ, hγ⟩ := IsCyclic.exists_generator (α := H.map ψ)
  obtain ⟨h₁, h₁H, e₁⟩ := Subgroup.mem_map.1 γ.2
  refine ⟨h₁, h₁H, fun g hg => ?_⟩
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (hγ ⟨ψ g, Subgroup.mem_map_of_mem ψ hg⟩)
  have h2 : ψ (h₁ ^ n) = ψ g := by
    rw [map_zpow, e₁]; exact congrArg Subtype.val hn
  have h3 : ψ ((h₁ ^ n)⁻¹ * g) = 1 := by rw [map_mul, map_inv, h2, inv_mul_cancel]
  refine ⟨n, fun β hβ => ?_⟩
  have := congrArg (fun a => (a ⟨β, hβ⟩ : Kq p f).1) h3
  exact this

end
end AdditiveHomProportionality
end PeriodModule

namespace PeriodModule
namespace AdditiveHomProportionality
noncomputable section
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O]

def IsAdditiveOnSubgroup (H : Subgroup (Γ p)) (b : Γ p → O) : Prop := ∀ x ∈ H, ∀ y ∈ H, b (x * y) = b x + b y

section
variable {H : Subgroup (Γ p)} {b : Γ p → O} (hb : IsAdditiveOnSubgroup H b)
include hb
theorem b_one : b 1 = 0 := by
  have := hb 1 H.one_mem 1 H.one_mem
  rw [mul_one] at this
  linear_combination -this
theorem b_inv {x : Γ p} (hx : x ∈ H) : b x⁻¹ = -b x := by
  have := hb x hx x⁻¹ (H.inv_mem hx)
  rw [mul_inv_cancel, b_one hb] at this
  linear_combination -this
theorem b_zpow {x : Γ p} (hx : x ∈ H) (n : ℤ) : b (x ^ n) = (n : O) * b x := by
  induction n using Int.induction_on with
  | zero => simp [b_one hb]
  | succ n ih =>
    rw [zpow_add_one, hb _ (zpow_mem hx _) _ hx, ih]; push_cast; ring
  | pred n ih =>
    rw [zpow_sub_one, hb _ (zpow_mem hx _) _ (H.inv_mem hx), ih, b_inv hb hx]; push_cast; ring
end

def CommonVanishingSubgroup (H : Subgroup (Γ p)) (b c : Γ p → O) (hb : IsAdditiveOnSubgroup H b) (hc : IsAdditiveOnSubgroup H c) (k : ℕ) : Subgroup (Γ p) where
  carrier := {x | x ∈ H ∧ (p : O) ^ k ∣ b x ∧ (p : O) ^ k ∣ c x}
  one_mem' := ⟨H.one_mem, by rw [b_one hb]; exact dvd_zero _, by rw [b_one hc]; exact dvd_zero _⟩
  mul_mem' {x y} hx hy := ⟨H.mul_mem hx.1 hy.1, by rw [hb x hx.1 y hy.1]; exact dvd_add hx.2.1 hy.2.1,
    by rw [hc x hx.1 y hy.1]; exact dvd_add hx.2.2 hy.2.2⟩
  inv_mem' {x} hx := ⟨H.inv_mem hx.1, by rw [b_inv hb hx.1]; exact (dvd_neg).2 hx.2.1,
    by rw [b_inv hc hx.1]; exact (dvd_neg).2 hx.2.2⟩

theorem prop (hsep : ∀ x : O, (∀ k, (p : O) ^ k ∣ x) → x = 0)
    {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) (b c : Γ p → O) (hb : IsAdditiveOnSubgroup H b) (hc : IsAdditiveOnSubgroup H c)
    (ib : ∀ x ∈ H, Deg x 0 0 → b x = 0) (ic : ∀ x ∈ H, Deg x 0 0 → c x = 0)
    (cb : ∀ k, ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ x ∈ U, x ∈ H → (p : O) ^ k ∣ b x)
    (cc : ∀ k, ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ x ∈ U, x ∈ H → (p : O) ^ k ∣ c x) :
    ∀ x ∈ H, ∀ y ∈ H, b x * c y = b y * c x := by
  intro x hx y hy
  refine sub_eq_zero.1 (hsep _ fun k => ?_)
  obtain ⟨U1, o1, h1⟩ := cb k
  obtain ⟨U2, o2, h2⟩ := cc k
  have oV : IsOpen (CommonVanishingSubgroup H b c hb hc k : Set (Γ p)) := Subgroup.isOpen_mono (H₁ := H ⊓ U1 ⊓ U2)
    (fun g hg => ⟨hg.1.1, h1 g hg.1.2 hg.1.1, h2 g hg.2 hg.1.1⟩) ((hH.inter o1).inter o2)
  obtain ⟨f, hf⟩ := exists_Zf_inter_subset_of_isOpen hH oV fun g hg d =>
    ⟨hg, by rw [ib g hg d]; exact dvd_zero _, by rw [ic g hg d]; exact dvd_zero _⟩
  obtain ⟨h₁, h₁H, hcyc⟩ := cyc f H
  obtain ⟨n, hn⟩ := hcyc x hx
  obtain ⟨m, hm⟩ := hcyc y hy
  have hv := hf _ (H.mul_mem (H.inv_mem (zpow_mem h₁H n)) hx) hn
  have hw := hf _ (H.mul_mem (H.inv_mem (zpow_mem h₁H m)) hy) hm
  obtain ⟨β1, e1⟩ := hv.2.1
  obtain ⟨γ1, f1⟩ := hv.2.2
  obtain ⟨β2, e2⟩ := hw.2.1
  obtain ⟨γ2, f2⟩ := hw.2.2
  have ex : x = h₁ ^ n * ((h₁ ^ n)⁻¹ * x) := (mul_inv_cancel_left _ _).symm
  have ey : y = h₁ ^ m * ((h₁ ^ m)⁻¹ * y) := (mul_inv_cancel_left _ _).symm
  have bx : b x = (n : O) * b h₁ + (p : O) ^ k * β1 := by
    rw [ex, hb _ (zpow_mem h₁H n) _ hv.1, b_zpow hb h₁H, e1]
  have cx : c x = (n : O) * c h₁ + (p : O) ^ k * γ1 := by
    rw [ex, hc _ (zpow_mem h₁H n) _ hv.1, b_zpow hc h₁H, f1]
  have b_y : b y = (m : O) * b h₁ + (p : O) ^ k * β2 := by
    rw [ey, hb _ (zpow_mem h₁H m) _ hw.1, b_zpow hb h₁H, e2]
  have cy : c y = (m : O) * c h₁ + (p : O) ^ k * γ2 := by
    rw [ey, hc _ (zpow_mem h₁H m) _ hw.1, b_zpow hc h₁H, f2]
  rw [bx, cx, b_y, cy]
  exact ⟨n * b h₁ * γ2 + β1 * m * c h₁ + (p : O) ^ k * β1 * γ2 - m * b h₁ * γ1 - β2 * n * c h₁ -
    (p : O) ^ k * β2 * γ1, by ring⟩

end
end AdditiveHomProportionality
end PeriodModule
end
