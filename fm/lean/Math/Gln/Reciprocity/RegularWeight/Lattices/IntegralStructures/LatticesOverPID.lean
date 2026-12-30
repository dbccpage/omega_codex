import Mathlib.LinearAlgebra.FreeModule.PID
import Gln.ForMathlib.Compatibility.Statements
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Filtration
import Mathlib
import Gln.Functoriality.SmallRank.GaloisCohomology.GreenbergWiles.PermutationModules
section
open scoped Matrix
open Matrix
namespace FramedDeformation.CrystallineBox.LatticeBasisArtinRees
variable {R : Type} [CommRing R]

theorem cols {a b c : Type} [Fintype b] (T : Matrix a b R) (F : c → a → R)
    (h : ∀ j, ∃ v, F j = T *ᵥ v) : ∃ Z : Matrix b c R, ∀ i j, (T * Z) i j = F j i := by
  choose v hv using h
  refine ⟨Matrix.of fun i j => v j i, fun i j => ?_⟩
  rw [hv j]; rfl

theorem col_eq {a b : Type} [Fintype b] [DecidableEq b] (T : Matrix a b R) (j : b) (i : a) :
    (T *ᵥ Pi.single j 1) i = T i j := by
  simp

section dom
variable [IsDomain R] {n : ℕ} {X Y : Matrix (Fin n) (Fin n) R}

theorem det_ne {c : R} (hc : c ≠ 0) (h : X * Y = c • (1 : Matrix _ _ R)) : X.det ≠ 0 := by
  intro e
  have := congrArg Matrix.det h
  rw [Matrix.det_mul, e, zero_mul, Matrix.det_smul, Matrix.det_one, mul_one] at this
  exact pow_ne_zero _ hc this.symm

theorem cancel {a : Type} [Fintype a] {A B : Matrix (Fin n) a R} (hd : X.det ≠ 0) (h : X * A = X * B) : A = B := by
  have h2 := congrArg (fun Z => X.adjugate * Z) h
  simp only [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul] at h2
  exact smul_right_injective _ hd h2

theorem swap {c : R} (hc : c ≠ 0) (h : X * Y = c • (1 : Matrix _ _ R)) : Y * X = c • (1 : Matrix _ _ R) := by
  refine cancel (det_ne hc h) ?_
  rw [← Matrix.mul_assoc, h]; simp

theorem stab {L : Submodule R (Fin n → R)} (hL : ∀ x, x ∈ L ↔ ∃ a, x = X *ᵥ a)
    (M : Matrix (Fin n) (Fin n) R) (hM : ∀ x ∈ L, M *ᵥ x ∈ L) : ∃ M', M * X = X * M' := by
  obtain ⟨Z, hZ⟩ := cols X (fun j i => (M * X) i j) fun j => by
    have := (hL _).1 (hM _ ((hL (X *ᵥ Pi.single j 1)).2 ⟨_, rfl⟩))
    obtain ⟨v, hv⟩ := this
    refine ⟨v, ?_⟩
    rw [← hv, Matrix.mulVec_mulVec]
    ext i; simp
  exact ⟨Z, by ext i j; rw [hZ]⟩

theorem stab_gl {L : Submodule R (Fin n → R)} (hd : X.det ≠ 0) (hL : ∀ x, x ∈ L ↔ ∃ a, x = X *ᵥ a)
    {M N : Matrix (Fin n) (Fin n) R} (h1 : M * N = 1) (h2 : N * M = 1)
    (hM : ∀ x ∈ L, M *ᵥ x ∈ L) (hN : ∀ x ∈ L, N *ᵥ x ∈ L) :
    ∃ M' N', M * X = X * M' ∧ M' * N' = 1 ∧ N' * M' = 1 := by
  obtain ⟨M', e1⟩ := stab hL M hM
  obtain ⟨N', e2⟩ := stab hL N hN
  refine ⟨M', N', e1, cancel hd ?_, cancel hd ?_⟩
  · rw [← Matrix.mul_assoc, ← e1, Matrix.mul_assoc, ← e2, ← Matrix.mul_assoc, h1]; simp
  · rw [← Matrix.mul_assoc, ← e2, Matrix.mul_assoc, ← e1, ← Matrix.mul_assoc, h2]; simp

theorem lat_basis [IsPrincipalIdealRing R] {c : R} (hc : c ≠ 0) (L : Submodule R (Fin n → R))
    (hL : ∀ x : Fin n → R, c • x ∈ L) :
    ∃ X Y : Matrix (Fin n) (Fin n) R, X * Y = c • (1 : Matrix _ _ R) ∧ Y * X = c • (1 : Matrix _ _ R) ∧
      ∀ x, x ∈ L ↔ ∃ a, x = X *ᵥ a := by
  obtain ⟨m, b⟩ := Submodule.basisOfPid (Pi.basisFun R (Fin n)) L
  have e0 : Module.finrank R L = m := by simpa using Module.finrank_eq_card_basis b
  have h1 : m ≤ n := by
    have := Submodule.finrank_le L
    simpa [e0] using this
  have h2 : n ≤ m := by
    let f : (Fin n → R) →ₗ[R] L := (c • (LinearMap.id : (Fin n → R) →ₗ[R] _)).codRestrict L fun x => hL x
    have hf : Function.Injective f := by
      intro x y e
      have := congrArg Subtype.val e
      exact smul_right_injective _ hc this
    have := LinearMap.finrank_le_finrank_of_injective hf
    simpa [e0] using this
  obtain rfl : m = n := le_antisymm h1 h2
  let X : Matrix (Fin m) (Fin m) R := Matrix.of fun i j => (b j : Fin m → R) i
  have hX : ∀ a, X *ᵥ a = ((∑ j, a j • b j : L) : Fin m → R) := fun a => by
    ext i
    simp [X, Matrix.mulVec, dotProduct, mul_comm]
  let Y : Matrix (Fin m) (Fin m) R := Matrix.of fun j i => b.repr ⟨c • Pi.single i 1, hL _⟩ j
  have hXY : X * Y = c • (1 : Matrix _ _ R) := by
    ext i k
    have : (X * Y) i k = (X *ᵥ fun j => Y j k) i := rfl
    rw [this, hX]
    simp only [Y, Matrix.of_apply, b.sum_repr]
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  refine ⟨X, Y, hXY, swap hc hXY, fun x => ⟨fun hx => ⟨b.repr ⟨x, hx⟩, ?_⟩, ?_⟩⟩
  · rw [hX, b.sum_repr]
  · rintro ⟨a, rfl⟩
    rw [hX]; exact Subtype.property _
end dom

theorem artin_rees_principal [IsNoetherianRing R] {s : ℕ} (A : Submodule R (Fin s → R)) (π : R) (m : ℕ) :
    ∃ M : ℕ, ∀ a ∈ A, ∀ w : Fin s → R, a = π ^ M • w → ∃ a' ∈ A, a = π ^ m • a' := by
  obtain ⟨k, hk⟩ := Ideal.exists_pow_inf_eq_pow_smul (Ideal.span {π}) A
  refine ⟨k + m, fun a ha w e => ?_⟩
  have h1 : a ∈ (Ideal.span {π} ^ (k + m) • ⊤ : Submodule R (Fin s → R)) ⊓ A := by
    refine ⟨?_, ha⟩
    rw [e, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
    exact Submodule.smul_mem_pointwise_smul _ _ _ trivial
  rw [hk _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left, Ideal.span_singleton_pow,
    Submodule.ideal_span_singleton_smul] at h1
  obtain ⟨y, hy, e2⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 h1
  exact ⟨y, hy.2, e2.symm⟩
end FramedDeformation.CrystallineBox.LatticeBasisArtinRees
end
section
open scoped Matrix
open Matrix
namespace FramedDeformation.CrystallineBox.MatrixDivisibilityLattice
open FramedDeformation.CrystallineBox.LatticeBasisArtinRees
section
variable {R : Type} [CommRing R] {s N : ℕ} {C : Type} [AddCommGroup C] [Module R C]

def Lam (F : Submodule R C) (Φ : C →ₗ[R] (Fin s → R)) (Ψ : C →ₗ[R] (Fin N → R)) (a b : R) :
    Submodule R ((Fin s → R) × (Fin N → R)) where
  carrier := {z | ∃ c ∈ F, ∃ w y, z.1 = Φ c + a • w ∧ z.2 = Ψ c + b • y}
  add_mem' := by
    rintro x y ⟨c, hc, w, u, e1, e2⟩ ⟨c', hc', w', u', e3, e4⟩
    refine ⟨c + c', F.add_mem hc hc', w + w', u + u', ?_, ?_⟩
    · rw [Prod.fst_add, e1, e3, map_add, smul_add]; abel
    · rw [Prod.snd_add, e2, e4, map_add, smul_add]; abel
  zero_mem' := ⟨0, F.zero_mem, 0, 0, by simp, by simp⟩
  smul_mem' := by
    rintro r x ⟨c, hc, w, u, e1, e2⟩
    refine ⟨r • c, F.smul_mem r hc, r • w, r • u, ?_, ?_⟩
    · rw [Prod.smul_fst, e1, map_smul, smul_add, smul_comm a]
    · rw [Prod.smul_snd, e2, map_smul, smul_add, smul_comm b]

variable {F : Submodule R C} {Φ : C →ₗ[R] (Fin s → R)} {Ψ : C →ₗ[R] (Fin N → R)} {a b : R}

theorem gen_mem {c : C} (hc : c ∈ F) : (Φ c, Ψ c) ∈ Lam F Φ Ψ a b :=
  ⟨c, hc, 0, 0, by simp, by simp⟩
theorem left_mem (w) : (a • w, 0) ∈ Lam F Φ Ψ a b :=
  ⟨0, F.zero_mem, w, 0, by simp, by simp⟩
theorem right_mem (y) : (0, b • y) ∈ Lam F Φ Ψ a b :=
  ⟨0, F.zero_mem, 0, y, by simp, by simp⟩

theorem lam_zero (hrel : ∀ c ∈ F, Φ c = 0 → ∃ v, Ψ c = b • v)
    (hAR : ∀ c ∈ F, ∀ w, Φ c = a • w → ∃ c' ∈ F, Φ c = b • Φ c')
    {y} (h : (0, y) ∈ Lam F Φ Ψ a b) : ∃ v, y = b • v := by
  obtain ⟨c, hc, w, u, e1, e2⟩ := h
  obtain ⟨c', hc', e3⟩ := hAR c hc (-w) (by
    rw [smul_neg]; exact eq_neg_of_add_eq_zero_left e1.symm)
  obtain ⟨v, hv⟩ := hrel (c - b • c') (F.sub_mem hc (F.smul_mem b hc')) (by
    rw [map_sub, map_smul, e3, sub_self])
  refine ⟨Ψ c' + v + u, ?_⟩
  rw [map_sub, map_smul, sub_eq_iff_eq_add] at hv
  simp only at e2
  rw [e2, hv, smul_add, smul_add]; abel

theorem lam_stable (T : (Fin s → R) →ₗ[R] (Fin s → R)) (S : (Fin N → R) →ₗ[R] (Fin N → R))
    (h : ∀ c ∈ F, (T (Φ c), S (Ψ c)) ∈ Lam F Φ Ψ a b) {z} (hz : z ∈ Lam F Φ Ψ a b) :
    (T z.1, S z.2) ∈ Lam F Φ Ψ a b := by
  obtain ⟨c, hc, w, u, e1, e2⟩ := hz
  have : (T z.1, S z.2) = (T (Φ c), S (Ψ c)) + (a • T w, 0) + (0, b • S u) := by
    rw [e1, e2]; simp
  rw [this]
  exact Submodule.add_mem _ (Submodule.add_mem _ (h c hc) (left_mem _)) (right_mem _)
end

section
variable {R : Type} [CommRing R] {s N : ℕ} {Λ : Submodule R ((Fin s → R) × (Fin N → R))}
  {X : Matrix (Fin s) (Fin s) R}

theorem exists_G (hX : ∀ a, ∃ y, (X *ᵥ a, y) ∈ Λ) :
    ∃ G : Matrix (Fin N) (Fin s) R, ∀ a, (X *ᵥ a, G *ᵥ a) ∈ Λ := by
  classical
  choose y hy using fun i : Fin s => hX (Pi.single i 1)
  refine ⟨Matrix.of fun k i => y i k, fun a => ?_⟩
  have : (X *ᵥ a, (Matrix.of fun k i => y i k) *ᵥ a) = ∑ i, a i • (X *ᵥ Pi.single i 1, y i) := by
    refine Prod.ext ?_ ?_
    · ext k
      simp [Prod.fst_sum, Finset.sum_apply, Matrix.mulVec, dotProduct, mul_comm]
    · ext k
      simp [Prod.snd_sum, Finset.sum_apply, Matrix.mulVec, dotProduct, mul_comm]
  rw [this]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hy i)

theorem dvd_entry_of_columns_smul {a d : Type} [Fintype d] [DecidableEq d] {b : R} (Z : Matrix a d R)
    (h : ∀ j, ∃ v, Z *ᵥ Pi.single j 1 = b • v) (i : a) (j : d) : b ∣ Z i j := by
  obtain ⟨v, hv⟩ := h j
  refine ⟨v i, ?_⟩
  have := congrFun hv i
  simpa using this

variable {b : R} {G : Matrix (Fin N) (Fin s) R}

theorem dvd_intertwine_sub_of_stable (hz : ∀ y, (0, y) ∈ Λ → ∃ v, y = b • v) (hG : ∀ a, (X *ᵥ a, G *ᵥ a) ∈ Λ)
    {T T' : Matrix (Fin s) (Fin s) R} {S : Matrix (Fin N) (Fin N) R} (hT : T * X = X * T')
    (hst : ∀ z ∈ Λ, (T *ᵥ z.1, S *ᵥ z.2) ∈ Λ) (i j) : b ∣ (S * G - G * T') i j := by
  classical
  refine dvd_entry_of_columns_smul _ (fun j => hz _ ?_) i j
  have h1 := hst _ (hG (Pi.single j 1))
  have h2 := hG (T' *ᵥ Pi.single j 1)
  have := Λ.sub_mem h1 h2
  simp only [Matrix.mulVec_mulVec, hT] at this
  have e : ((X * T') *ᵥ Pi.single j 1, (S * G) *ᵥ Pi.single j 1) - ((X * T') *ᵥ Pi.single j 1, (G * T') *ᵥ Pi.single j 1) =
      (0, (S * G - G * T') *ᵥ Pi.single j 1) := by
    rw [Prod.mk_sub_mk, sub_self, Matrix.sub_mulVec]
  rwa [e] at this

theorem dvd_mul_sub_one_of_mem_lattice (hz : ∀ y, (0, y) ∈ Λ → ∃ v, y = b • v) (hG : ∀ a, (X *ᵥ a, G *ᵥ a) ∈ Λ)
    {U : Matrix (Fin s) (Fin N) R} {V : Matrix (Fin s) (Fin N) R} (hU : ∀ x, (U *ᵥ x, x) ∈ Λ) (e : U = X * V)
    (i j) : b ∣ (G * V - (1 : Matrix (Fin N) (Fin N) R)) i j := by
  classical
  refine dvd_entry_of_columns_smul _ (fun j => hz _ ?_) i j
  have h1 := hG (V *ᵥ Pi.single j 1)
  have h2 := hU (Pi.single j 1)
  have := Λ.sub_mem h1 h2
  simp only [Matrix.mulVec_mulVec, ← e] at this
  have e2 : (U *ᵥ Pi.single j 1, (G * V) *ᵥ Pi.single j 1) - (U *ᵥ Pi.single j 1, (Pi.single j 1 : Fin N → R)) =
      (0, (G * V - (1 : Matrix (Fin N) (Fin N) R)) *ᵥ Pi.single j 1) := by
    rw [Prod.mk_sub_mk, sub_self, Matrix.sub_mulVec, Matrix.one_mulVec]
  rwa [e2] at this
end
end FramedDeformation.CrystallineBox.MatrixDivisibilityLattice
end
section

open MvPolynomial IsLocalRing

namespace FramedDeformation.KeyAevalLemmas

theorem aeval_scale {K C : Type} [CommRing K] [CommRing C] [Algebra K C] {D d : ℕ}
    {G : MvPolynomial (Fin D) K} (hG : G.IsHomogeneous d) (c : C) (y : Fin D → C) :
    aeval (fun i => c * y i) G = c ^ d * aeval y G := by
  simp only [aeval_def, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun β hβ => ?_
  have hdeg : ∑ i, β i = d := by
    have h := hG (mem_support_iff.mp hβ)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at h
    simpa using h
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  ring

theorem aeval_prop {K C : Type} [CommRing K] [CommRing C] [Algebra K C] {D d : ℕ}
    {G : MvPolynomial (Fin D) K} (hG : G.IsHomogeneous d) (lam : Fin D → K) (y : Fin D → C)
    (k : Fin D) (h : ∀ i, algebraMap K C (lam k) * y i = algebraMap K C (lam i) * y k) :
    algebraMap K C (lam k) ^ d * aeval y G = algebraMap K C (eval lam G) * y k ^ d := by
  rw [← aeval_scale hG]
  have h1 : (fun i => algebraMap K C (lam k) * y i) = fun i => y k * algebraMap K C (lam i) := by
    funext i; rw [h i, mul_comm]
  rw [h1, aeval_scale hG, mul_comm]
  congr 1
  have h2 : aeval (fun i => algebraMap K C (lam i)) G = algebraMap K C (aeval lam G) :=
    aeval_algebraMap_apply C lam G
  rw [h2]
  simp [aeval_eq_eval]

theorem aeval_mem_pow {K B : Type} [CommRing K] [CommRing B] [Algebra K B] (J : Ideal B) {D n : ℕ}
    (y : Fin D → B) (F : MvPolynomial (Fin D) K) (hy : ∀ i, y i ∈ J)
    (hF : ∀ d < n, homogeneousComponent d F = 0) : aeval y F ∈ J ^ n := by
  rw [aeval_def, CompatibilityTheory.MvPolynomial.eval₂_eq']
  refine Ideal.sum_mem _ fun β hβ => Ideal.mul_mem_left _ _ ?_
  have hn : n ≤ ∑ i, β i := by
    by_contra hlt
    have h0 := hF _ (not_le.mp hlt)
    have h1 := congrArg (coeff β) h0
    rw [CompatibilityTheory.MvPolynomial.coeff_homogeneousComponent, if_pos (by rw [Finsupp.degree_eq_sum])] at h1
    exact (CompatibilityTheory.MvPolynomial.mem_support_iff.mp hβ) (by simpa using h1)
  refine Ideal.pow_le_pow_right hn ?_
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Ideal.prod_mem_prod fun i _ => Ideal.pow_mem_pow (hy i) _

theorem loc_pow {A : Type} [CommRing A] [IsNoetherianRing A] (P I : Ideal A) [hP : P.IsPrime] (hI : I ≤ P)
    (h : ∀ p ∈ P, ∃ s, s ∉ P ∧ s * p ∈ I ⊔ P ^ 2) (m : ℕ) (y : A) (hy : y ∈ P ^ m) :
    ∃ u, u ∉ P ∧ u * y ∈ I ^ m := by
  let B := Localization.AtPrime P
  have hmax : P.map (algebraMap A B) = maximalIdeal B :=
    Localization.AtPrime.map_eq_maximalIdeal
  have hle : maximalIdeal B ≤ I.map (algebraMap A B) := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := maximalIdeal B)
      (IsNoetherian.noetherian _) (maximalIdeal_le_jacobson _) ?_
    rw [← hmax, Ideal.map_le_iff_le_comap]
    intro p hp
    obtain ⟨s, hs, hsp⟩ := h p hp
    have h1 : algebraMap A B (s * p) ∈ I.map (algebraMap A B) ⊔ (P.map (algebraMap A B)) ^ 2 := by
      have := Ideal.mem_map_of_mem (algebraMap A B) hsp
      rwa [Ideal.map_sup, Ideal.map_pow] at this
    have hu : IsUnit (algebraMap A B s) :=
      IsLocalization.map_units B (⟨s, hs⟩ : P.primeCompl)
    rw [map_mul] at h1
    rw [Ideal.mem_comap]
    rw [smul_eq_mul, ← pow_two]
    exact (Ideal.unit_mul_mem_iff_mem _ hu).mp h1
  have heq : P.map (algebraMap A B) = I.map (algebraMap A B) :=
    le_antisymm (hmax ▸ hle) (Ideal.map_mono hI)
  have hy' : algebraMap A B y ∈ (I ^ m).map (algebraMap A B) := by
    have := Ideal.mem_map_of_mem (algebraMap A B) hy
    rwa [Ideal.map_pow, heq, ← Ideal.map_pow] at this
  obtain ⟨⟨a, t⟩, hat⟩ := (IsLocalization.mem_map_algebraMap_iff P.primeCompl B).mp hy'
  rw [← map_mul] at hat
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists P.primeCompl B).mp hat
  refine ⟨c * t, fun hct => ?_, ?_⟩
  · rcases hP.mem_or_mem hct with h1 | h1
    · exact c.2 h1
    · exact t.2 h1
  · have h2 : (c : A) * t * y = c * (y * t) := by ring
    rw [h2, hc]
    exact Ideal.mul_mem_left _ _ a.2

theorem pow_prop {C : Type} [CommRing C] {D : ℕ} (y : Fin D → C) (c e : C)
    (h : ∀ i, c * y i ∈ Ideal.span {e}) (m : ℕ) (z : C)
    (hz : z ∈ Ideal.span (Set.range y) ^ m) : c ^ m * z ∈ Ideal.span {e ^ m} := by
  have h1 : Ideal.span {c} * Ideal.span (Set.range y) ≤ Ideal.span {e} := by
    rw [Ideal.span_mul_span']
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨a, ha, b, ⟨i, rfl⟩, rfl⟩
    rw [Set.mem_singleton_iff.mp ha]
    exact h i
  have h2 := Ideal.pow_right_mono h1 m
  rw [mul_pow, Ideal.span_singleton_pow, Ideal.span_singleton_pow] at h2
  exact h2 (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hz)

theorem core {K A : Type} [CommRing K] [CommRing A] [IsNoetherianRing A] [Algebra K A]
    (P : Ideal A) [hP : P.IsPrime] {D d : ℕ} (x : Fin D → A)
    (hK : ∀ c : K, c ≠ 0 → algebraMap K A c ∉ P) (hD : (D : ℕ∞) ≤ P.height) (hx : ∀ i, x i ∈ P)
    (hloc : ∀ p ∈ P, ∃ u, u ∉ P ∧ u * p ∈ Ideal.span (Set.range x))
    {G : MvPolynomial (Fin D) K} (hG : G.IsHomogeneous d) (lam : Fin D → K)
    (hne : eval lam G ≠ 0) (k : Fin D) (hk : lam k ≠ 0) (S : A) (hS : S ∉ P)
    (hSG : S * aeval x G ∈ Ideal.span (Set.range x) ^ (d + 1)) : False := by
  classical
  let a : Fin D → A := fun i => algebraMap K A (lam i)
  let g : Fin D → A := fun i => a k * x i - a i * x k
  let s : Finset A := (Finset.univ.erase k).image g
  let J : Ideal A := Ideal.span (s : Set A)
  have hgJ : ∀ i, g i ∈ J := by
    intro i
    by_cases hik : i = k
    · have : g i = 0 := by simp only [g, hik]; ring
      rw [this]; exact J.zero_mem
    · exact Ideal.subset_span (by simpa [s] using ⟨i, hik, rfl⟩)
  have hJP : J ≤ P := by
    refine Ideal.span_le.mpr fun z hz => ?_
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
    exact P.sub_mem (P.mul_mem_left _ (hx i)) (P.mul_mem_left _ (hx k))
  let mk := Ideal.Quotient.mk J
  have hmk : ∀ i, mk (a k) * mk (x i) = mk (a i) * mk (x k) := by
    intro i
    rw [← map_mul, ← map_mul]
    exact Ideal.Quotient.eq.mpr (hgJ i)
  have h2 : mk (a k) ^ d * mk (aeval x G) = mk (algebraMap K A (eval lam G)) * mk (x k) ^ d := by
    have hq := aeval_prop (C := A ⧸ J) hG lam (fun i => mk (x i)) k hmk
    have hq2 : aeval (fun i => mk (x i)) G = mk (aeval x G) :=
      (MvPolynomial.comp_aeval_apply (Ideal.Quotient.mkₐ K J) G (f := x)).symm
    rw [hq2] at hq
    exact hq
  have h3 : mk (a k) ^ (d + 1) * mk (S * aeval x G) ∈ Ideal.span {mk (x k) ^ (d + 1)} := by
    refine pow_prop (fun i => mk (x i)) _ _ (fun i => ?_) _ _ ?_
    · rw [hmk i]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    · have := Ideal.mem_map_of_mem mk hSG
      rw [Ideal.map_pow, Ideal.map_span, ← Set.range_comp] at this
      exact this
  obtain ⟨r', hr'⟩ := Ideal.mem_span_singleton'.mp h3
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r'
  let f : A := algebraMap K A (eval lam G)
  let W : A := a k * S * f - r * x k
  have hW : x k ^ d * W ∈ J := by
    refine Ideal.Quotient.eq_zero_iff_mem.mp ?_
    have e1 : mk (x k ^ d * W) =
        mk (a k) * mk S * (mk f * mk (x k) ^ d) - mk r * mk (x k) ^ (d + 1) := by
      simp only [W, map_mul, map_sub, map_pow]; ring
    have e2 : mk r * mk (x k) ^ (d + 1) = mk (a k) ^ (d + 1) * (mk S * mk (aeval x G)) := by
      rw [← map_mul mk S]; exact hr'
    change mk (x k ^ d * W) = 0
    rw [e1, ← h2, e2]; ring
  have hWP : W ∉ P := by
    intro hw
    have h4 : a k * S * f ∈ P := by
      have := P.add_mem hw (P.mul_mem_left r (hx k))
      simpa [W] using this
    rcases hP.mem_or_mem h4 with h5 | h5
    · rcases hP.mem_or_mem h5 with h6 | h6
      · exact hK _ hk h6
      · exact hS h6
    · exact hK _ hne h5
  have hmin : P ∈ J.minimalPrimes := by
    refine ⟨⟨hP, hJP⟩, ?_⟩
    rintro Q ⟨hQ, hJQ⟩ hQP p hp
    have hxk : x k ∈ Q := by
      rcases hQ.mem_or_mem (hJQ hW) with h5 | h5
      · exact hQ.mem_of_pow_mem _ h5
      · exact absurd (hQP h5) hWP
    have hxi : ∀ i, x i ∈ Q := by
      intro i
      have h5 : a k * x i ∈ Q := by
        have := Q.add_mem (hJQ (hgJ i)) (Q.mul_mem_left (a i) hxk)
        simpa [g] using this
      rcases hQ.mem_or_mem h5 with h6 | h6
      · exact absurd (hQP h6) (hK _ hk)
      · exact h6
    obtain ⟨u, hu, hup⟩ := hloc p hp
    have h5 : u * p ∈ Q := by
      refine (Ideal.span_le.mpr ?_) hup
      rintro _ ⟨i, rfl⟩
      exact hxi i
    rcases hQ.mem_or_mem h5 with h6 | h6
    · exact absurd (hQP h6) hu
    · exact h6
  have hcard : s.card + 1 ≤ D := by
    have h5 : s.card ≤ (Finset.univ.erase k).card := Finset.card_image_le
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin] at h5
    have : 0 < D := k.pos
    omega
  have h6 := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmin
  have h7 : ((s.card + 1 : ℕ) : ℕ∞) ≤ (s.card : ℕ∞) :=
    ((Nat.cast_le.mpr hcard).trans hD).trans h6
  have h8 := Nat.cast_le.mp h7
  omega

end FramedDeformation.KeyAevalLemmas
end
section

open scoped Classical
open PolarisedDeformation.GreenbergWilesCohomology PolarisedDeformation.GreenbergWilesCohomology.AbstractTraceModEll
noncomputable section
namespace FramedDeformation.GreenbergWiles₄.KernelFactorizationRelation
variable {Γ : Type} [Group Γ] [Fintype Γ] {𝔅 Cb Kx : Type} [AddCommGroup 𝔅]
  [Module (IntegralGroupRing₂ Γ) 𝔅] [AddCommGroup Cb] [Module (IntegralGroupRing₂ Γ) Cb] [AddCommGroup Kx] [Module (IntegralGroupRing₂ Γ) Kx]
  {l l' : ℕ} {C : Submodule (IntegralGroupRing₂ Γ) Cb} {d : Cb →ₗ[IntegralGroupRing₂ Γ] 𝔅} {ι : Kx →ₗ[IntegralGroupRing₂ Γ] Cb} {m n : ℕ} {A : Type}
  [AddCommGroup A] [Module (IntegralGroupRing₂ Γ) A] {φ₀ : (Fin m → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] 𝔅} {c : A →ₗ[IntegralGroupRing₂ Γ] C}
  {φ : A →ₗ[IntegralGroupRing₂ Γ] (Fin m → IntegralGroupRing₂ Γ)} {π : (Fin n → IntegralGroupRing₂ Γ) →ₗ[IntegralGroupRing₂ Γ] A}
  {M G : Type} [AddCommGroup M] [Module (IntegralGroupRing₂ Γ) M] [AddCommGroup G] [Module (IntegralGroupRing₂ Γ) G]
  {H Ω : Type} [Group H] [AddCommGroup Ω] [DistribMulAction H Ω] {p : H →* Γ} {κ : Kx →+ Ω}
  {ε : G →ₗ[IntegralGroupRing₂ Γ] M} {z : M →ₗ[IntegralGroupRing₂ Γ] Q Γ l (Fin n → IntegralGroupRing₂ Γ)} {Φ : H → M →+ Ω}

structure TateDataModulo (L : ℕ) (C : Submodule (IntegralGroupRing₂ Γ) Cb) (d : Cb →ₗ[IntegralGroupRing₂ Γ] 𝔅) (ι : Kx →ₗ[IntegralGroupRing₂ Γ] Cb) : Prop where
  ne : L ≠ 0
  tfB : ∀ b, L • b ∈ LinearMap.range d → b ∈ LinearMap.range d
  tfC : ∀ c, L • c ∈ C → c ∈ C
  inj : Function.Injective ι
  ker : ∀ a, d (ι a) = 0
  div : ∀ c, d c = 0 → ∃ a c', d c' = 0 ∧ c = ι a + L • c'
  tf : ∀ c a, d c = 0 → L • c = ι a → c ∈ LinearMap.range ι

theorem tateDataModulo_of_tate (hT : Tate l Γ C d ι) (N : ℕ) : TateDataModulo (l ^ N) C d ι := by
  induction N with
  | zero =>
    refine ⟨by simp, fun b h => by simpa using h, fun b h => by simpa using h, hT.inj, hT.ker,
      fun c _ => ⟨0, c, by assumption, by simp⟩, fun c a _ h => ⟨a, by simpa using h.symm⟩⟩
  | succ N ih =>
    refine ⟨pow_ne_zero _ hT.prime.ne_zero, fun b h => ?_, fun b h => ?_, hT.inj, hT.ker,
      fun x hx => ?_, fun x a hx h => ?_⟩
    · rw [pow_succ', mul_smul] at h
      exact ih.tfB _ (hT.tfB _ h)
    · rw [pow_succ', mul_smul] at h
      exact ih.tfC _ (hT.tfC _ h)
    · obtain ⟨a, c', h1, h2⟩ := ih.div x hx
      obtain ⟨a', c'', h3, h4⟩ := hT.div c' h1
      refine ⟨a + l ^ N • a', c'', h3, ?_⟩
      rw [h2, h4, pow_succ, mul_smul, map_add, map_nsmul, smul_add, add_assoc]
    · rw [pow_succ', mul_smul] at h
      obtain ⟨a', ha⟩ := hT.tf (l ^ N • x) a (by rw [map_nsmul, hx, smul_zero]) h
      exact ih.tf x a' hx ha.symm

theorem baer (hdiv : ∀ n : ℕ, n ≠ 0 → ∀ x : Ω, ∃ y : Ω, n • y = x) : Module.Baer ℤ Ω := by
  let i : DivisibleBy Ω ℕ :=
    { div := fun a n => if h : n = 0 then 0 else (hdiv n h a).choose
      div_zero := fun a => by simp
      div_cancel := fun {n} a hn => by simpa [hn] using (hdiv n hn a).choose_spec }
  let j : DivisibleBy Ω ℤ := AddGroup.divisibleByIntOfDivisibleByNat Ω
  exact Module.Baer.of_divisible Ω

theorem rel_zero (hT : TateDataModulo l C d ι) (hR : Res l' C d φ₀ c φ π) (hM : ∀ x : M, l • x = 0)
    (hε : Function.Surjective ε) (hp : Function.Surjective p) (hκ : Function.Injective κ)
    (hκe : ∀ g a, κ (o (p g) • a) = g • κ a)
    (hfix : ∀ ω : Ω, (∀ g, p g = 1 → g • ω = ω) → ω ∈ κ.range)
    (h : Rel d ι φ₀ c φ π p κ ε z 0) : z ∈ (post M (q1 l π)).range := by
  have hl := hT.ne
  obtain ⟨zt, f, y, lam, a1, a2, a3, a4, a5⟩ := h
  obtain ⟨b, hb⟩ := exists_linear_of_equivariant hp hκ hκe hfix lam fun h g => sub_eq_zero.1 (a5 h g).symm
  have k1 : ∀ g, ε g = 0 → ∃ q, zt g = l • q ∧ y g + ι (b g) = c (π q) := fun g hg => by
    obtain ⟨q, b', e1, e2, e3⟩ := a4 g hg
    exact ⟨q, e1, by rw [hκ ((hb g).trans e3), e2]; abel⟩
  have k2 : ∀ g, l • (y g + ι (b g)) = c (π (zt g)) := fun g => by
    obtain ⟨q, e1, e2⟩ := k1 (l • g) (by rw [map_nsmul, hM])
    rw [map_nsmul] at e1
    rw [pi_groupRing_nsmul_cancel hl e1, ← e2]; simp
  obtain ⟨w, hw⟩ := hR.exists_lift_of_compatible_pair (y + ι ∘ₗ b) f
    (fun g => hT.tfC _ ((k2 g).symm ▸ (c _).2)) fun g => by simp [hT.ker, a3]
  obtain ⟨t, ht⟩ := desc ε hε (m1 l π ∘ₗ (zt.prod w).codRestrict (S1 l π) fun g => mem_S1.2
    (hR.ext ((k2 g).symm.trans (by simp [hw])) (by simp [hw, ← a2]))) fun g hg => by
      obtain ⟨q, e1, e2⟩ := k1 g hg
      refine m1_zero.2 ⟨q, e1.symm, hR.ext (e2.symm.trans (hw g).1.symm) ?_⟩
      exact (pi_groupRing_nsmul_cancel hl (by rw [a2, e1, map_nsmul, map_nsmul])).trans (hw g).2.symm
  refine ⟨t, LinearMap.ext fun x => ?_⟩
  obtain ⟨x, rfl⟩ := hε x
  exact (congrArg (q1 l π) (ht x)).trans (a1 x)


theorem rel_ex' [Module.Projective (IntegralGroupRing₂ Γ) G] (hT : TateDataModulo l C d ι) (hR : Res l' C d φ₀ c φ π)
    (hε : Function.Surjective ε)
    (hκe : ∀ g a, κ (o (p g) • a) = g • κ a) (hdiv : ∀ n : ℕ, n ≠ 0 → ∀ x : Ω, ∃ y : Ω, n • y = x)
    (hz : ∀ x, qm l (φ ∘ₗ π) (z x) = 0) : ∃ Φ, Rel d ι φ₀ c φ π p κ ε z Φ := by
  have hl := hT.ne
  obtain ⟨zt, a1⟩ := lift (mq Γ l _) (z ∘ₗ ε) fun g => mq_surjective _
  obtain ⟨f, a2⟩ := lift (l • LinearMap.id) (φ ∘ₗ π ∘ₗ zt) fun g =>
    mq_eq_zero_iff.1 ((quotientMapModEll_mk (φ ∘ₗ π) (zt g)).symm.trans (by rw [a1]; exact hz _))
  replace a2 : ∀ g, l • f g = φ (π (zt g)) := a2
  obtain ⟨y₀, b1⟩ := lift d (φ₀ ∘ₗ f) fun g => hT.tfB _ ⟨c (π (zt g)), by
    rw [hR.sq, ← a2, map_nsmul]; rfl⟩
  replace b1 : ∀ g, d (y₀ g) = φ₀ (f g) := b1
  obtain ⟨s, hs⟩ := lift (ι.coprod (l • (LinearMap.ker d).subtype))
    (C.subtype ∘ₗ c ∘ₗ π ∘ₗ zt - l • y₀) fun g => by
      obtain ⟨a, c', h1, h2⟩ := hT.div (c (π (zt g)) - l • y₀ g) (by
        rw [map_sub, map_nsmul, b1, hR.sq, ← a2, map_nsmul, sub_self])
      exact ⟨(a, ⟨c', h1⟩), h2.symm⟩
  replace hs : ∀ g, ι (s g).1 + l • ((s g).2 : Cb) = c (π (zt g)) - l • y₀ g := hs
  let y := y₀ + (LinearMap.ker d).subtype ∘ₗ LinearMap.snd _ _ _ ∘ₗ s
  have hy : ∀ g, y g = y₀ g + (s g).2 := fun g => rfl
  have a3 : ∀ g, d (y g) = φ₀ (f g) := fun g => by rw [hy, map_add, b1, (s g).2.2, add_zero]
  obtain ⟨q, hq⟩ := fac (l • LinearMap.id) (fun a b e => pi_groupRing_nsmul_cancel hl e)
    (zt ∘ₗ (LinearMap.ker ε).subtype) fun g => mq_eq_zero_iff.1 ((a1 _).trans (by
      have : ε g = 0 := g.2
      simp [this]))
  replace hq : ∀ g, l • q g = zt g := hq
  obtain ⟨b, hb⟩ := fac ι hT.inj (C.subtype ∘ₗ c ∘ₗ π ∘ₗ q - y ∘ₗ (LinearMap.ker ε).subtype)
    fun g => by
      refine hT.tf (c (π (q g)) - y g) (s g).1 ?_ ?_
      · rw [map_sub, a3, hR.sq, sub_eq_zero]
        exact congrArg _ (pi_groupRing_nsmul_cancel hl (by rw [a2, ← hq, map_nsmul, map_nsmul]))
      · rw [eq_sub_of_add_eq (hs g), ← hq, hy]; simp [smul_sub, sub_sub, -nsmul_eq_mul]
  replace hb : ∀ g, ι (b g) = c (π (q g)) - y g := hb
  obtain ⟨lam, hlam⟩ := (baer hdiv).extension_property_addMonoidHom
    (LinearMap.ker ε).subtype.toAddMonoidHom Subtype.val_injective (κ.comp (AddMonoidHom.mk'
      (fun g => b ⟨g.1, g.2⟩) fun x y => (map_add b _ _)))
  replace hlam : ∀ g : LinearMap.ker ε, lam g = κ (b g) := fun g => DFunLike.congr_fun hlam g
  choose Φ hΦ using fun h : H => exists_addMonoidHom_factor_of_surjective ε.toAddMonoidHom hε (cob G Ω p lam h) fun g hg => by
    have e1 := hlam ⟨g, hg⟩
    have e2 := hlam (o (p h)⁻¹ • ⟨g, hg⟩)
    rw [map_smul] at e2
    rw [cob_apply, sub_eq_zero]
    exact (congrArg (h • ·) e2).trans (by rw [← hκe, oi, e1])
  exact ⟨Φ, zt, f, y, lam, a1, a2, a3,
    fun g hg => ⟨q ⟨g, hg⟩, b ⟨g, hg⟩, (hq ⟨g, hg⟩).symm, hb _, hlam ⟨g, hg⟩⟩, hΦ⟩

theorem ker_fac (hT : TateDataModulo l C d ι) (h : Res l' C d φ₀ c φ π) (t : M →ₗ[IntegralGroupRing₂ Γ] P1 l π)
    (ht : ∀ x, q1 l π (t x) = 0) : ∃ u : M →ₗ[IntegralGroupRing₂ Γ] Kx, ∀ x, u x = 0 → t x = 0 := by
  have hl := hT.ne
  let K := LinearMap.ker (l • (LinearMap.id : Kx →ₗ[IntegralGroupRing₂ Γ] Kx))
  have hK : ∀ k : K, l • (k : Kx) = 0 := fun k => k.2
  obtain ⟨w, hw⟩ := h.exists_lift_of_compatible_pair (ι ∘ₗ K.subtype) 0
    (fun k => hT.tfC _ (by simp [← map_nsmul, hK])) (fun k => by simp [hT.ker])
  let e : K →ₗ[IntegralGroupRing₂ Γ] P1 l π := m1 l π ∘ₗ LinearMap.codRestrict (S1 l π)
    ((0 : K →ₗ[IntegralGroupRing₂ Γ] _).prod w) fun k => mem_S1.2 (by
      have : l • k = 0 := Subtype.ext (hK k)
      simp [← map_nsmul, this])
  have ei : Function.Injective e := (injective_iff_map_eq_zero e).2 fun k hk => by
    obtain ⟨p, h1, h2⟩ := m1_zero.1 hk
    obtain rfl : p = 0 := pi_groupRing_nsmul_cancel hl (h1.trans (smul_zero _).symm)
    have h3 : w k = 0 := h2.symm.trans (map_zero _)
    have := (hw k).1
    rw [h3] at this
    exact Subtype.ext (hT.inj (by simpa using this.symm))
  have es : ∀ x, q1 l π x = 0 → ∃ k, e k = x := fun x hx => by
    obtain ⟨x, rfl⟩ := m1_surj x
    obtain ⟨p, hp⟩ : ∃ p, l • p = x.1.1 := mq_eq_zero_iff.1 hx
    have h0 : l • (x.1.2 - π p) = 0 := by rw [smul_sub, ← mem_S1.1 x.2, ← hp, map_nsmul, sub_self]
    have h1 : φ (x.1.2 - π p) = 0 := pi_groupRing_nsmul_cancel hl (by rw [← map_nsmul, h0, map_zero, smul_zero])
    have h2 : l • (c (x.1.2 - π p) : Cb) = ι 0 := by
      rw [map_zero, ← Submodule.coe_smul_of_tower, ← map_nsmul, h0, map_zero]; rfl
    obtain ⟨k, hk⟩ := hT.tf _ 0 (by rw [h.sq, h1, map_zero]) h2
    have h3 : k ∈ K := hT.inj (by simpa [hk] using h2)
    refine ⟨⟨k, h3⟩, ?_⟩
    symm; rw [← sub_eq_zero]
    refine (map_sub _ _ _).symm.trans (m1_zero.2 ⟨p, by simpa using hp, ?_⟩)
    have : w ⟨k, h3⟩ = x.1.2 - π p := h.ext ((hw _).1.trans hk) ((hw _).2.trans h1.symm)
    simp [this]
  obtain ⟨v, hv⟩ := fac e ei t fun y => es _ (ht y)
  refine ⟨K.subtype ∘ₗ v, fun x hx => ?_⟩
  have : v x = 0 := Subtype.ext hx
  rw [← hv, this, map_zero]

end FramedDeformation.GreenbergWiles₄.KernelFactorizationRelation
end
end
