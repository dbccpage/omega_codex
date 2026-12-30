import Gln.Motives.Shtukas.AbelianVarieties.Statement.HodgeStructures

noncomputable section
namespace ShtukaTheory.Abelian
open Matrix Polynomial

variable {ι κ ν R R' : Type} [Fintype ι] [Fintype κ] [Fintype ν] [DecidableEq κ] [DecidableEq ν] [CommRing R] [CommRing R']

namespace Summand
variable {A A' : Matrix ι ι R} {B B' : Matrix κ κ R} {i : Matrix ι κ R} {q : Matrix κ ι R}

theorem eq (h : Summand A B i q) : q * A * i = B := by rw [h.proj, Matrix.mul_assoc, h.one, Matrix.mul_one]

theorem commute (h : Summand A B i q) : Commute A (i * q) := by
  rw [commute_iff_eq, ← Matrix.mul_assoc, h.incl, Matrix.mul_assoc, Matrix.mul_assoc, h.proj]

theorem of_commute (e : q * i = 1) (h : Commute A (i * q)) : Summand A (q * A * i) i q where
  one := e
  incl := by
    have := congrArg (· * i) h.eq
    simpa only [Matrix.mul_assoc, e, Matrix.mul_one] using this
  proj := by
    have := congrArg (q * ·) h.eq.symm
    simpa only [← Matrix.mul_assoc, e, Matrix.one_mul] using this

theorem map (h : Summand A B i q) (f : R →+* R') : Summand (A.map f) (B.map f) (i.map f) (q.map f) := by
  constructor <;> simp only [← Matrix.map_mul, h.one, h.incl, h.proj, Matrix.map_one _ f.map_zero f.map_one]

theorem trans {C : Matrix ν ν R} {i' q'} (h : Summand A B i q) (k : Summand B C i' q') : Summand A C (i * i') (q' * q) where
  one := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc q, h.one, Matrix.one_mul, k.one]
  incl := by rw [← Matrix.mul_assoc, h.incl, Matrix.mul_assoc, k.incl, Matrix.mul_assoc]
  proj := by rw [Matrix.mul_assoc, h.proj, ← Matrix.mul_assoc, k.proj, Matrix.mul_assoc]

theorem mul (h : Summand A B i q) (k : Summand A' B' i q) : Summand (A * A') (B * B') i q where
  one := h.one
  incl := by rw [Matrix.mul_assoc, k.incl, ← Matrix.mul_assoc, h.incl, Matrix.mul_assoc]
  proj := by rw [← Matrix.mul_assoc, h.proj, Matrix.mul_assoc, k.proj, Matrix.mul_assoc]

theorem add (h : Summand A B i q) (k : Summand A' B' i q) : Summand (A + A') (B + B') i q := by
  constructor <;> simp only [Matrix.add_mul, Matrix.mul_add, h.one, h.incl, h.proj, k.incl, k.proj]

theorem smul (h : Summand A B i q) (c : R) : Summand (c • A) (c • B) i q := by
  constructor <;> simp only [Matrix.smul_mul, Matrix.mul_smul, h.one, h.incl, h.proj]

theorem zero (e : q * i = 1) : Summand 0 0 i q := ⟨e, by simp, by simp⟩

theorem sum {α : Type} (e : q * i = 1) (s : Finset α) {A : α → Matrix ι ι R} {B : α → Matrix κ κ R}
    (h : ∀ a, Summand (A a) (B a) i q) : Summand (∑ a ∈ s, A a) (∑ a ∈ s, B a) i q := by
  constructor <;> simp only [Matrix.sum_mul, Matrix.mul_sum, e, (h _).incl, (h _).proj]

variable [DecidableEq ι]

theorem id (e : q * i = 1) : Summand 1 1 i q := ⟨e, by simp, by simp⟩

theorem aeval (h : Summand A B i q) (P : ℤ[X]) : Summand (aeval A P) (aeval B P) i q := by
  induction P using Polynomial.induction_on with
  | C a => simpa only [aeval_C, Algebra.algebraMap_eq_smul_one, Int.cast_smul_eq_zsmul] using (id h.one).smul (a : R)
  | add P Q a b => simpa only [map_add] using a.add b
  | monomial n a k => simpa only [pow_succ, ← mul_assoc, map_mul, aeval_X] using k.mul h

end Summand

namespace Twist
variable [DecidableEq ι]

def IsWeil (D : ℕ) (q : ℝ) (A : Matrix ι ι R) : Prop :=
  ∃ P : ℤ[X], P.Monic ∧ P.natDegree ≤ D ∧ aeval A P = 0 ∧ ∀ z : ℂ, aeval z P = 0 → ‖z‖ ^ 2 = q

variable {D : ℕ} {r : ℝ} {A : Matrix ι ι R}

theorem IsWeil.map (h : IsWeil D r A) (f : R →+* R') : IsWeil D r (A.map f) := by
  obtain ⟨P, a, b, c, d⟩ := h
  exact ⟨P, a, b, (aeval_algHom_apply (f.toIntAlgHom.mapMatrix (m := ι)) A P).trans (by rw [c, map_zero]), d⟩

theorem IsWeil.summand (h : IsWeil D r A) {B : Matrix κ κ R} {i q} (k : Summand A B i q) : IsWeil D r B := by
  obtain ⟨P, a, b, c, d⟩ := h
  exact ⟨P, a, b, by simp [← (k.aeval P).eq, c], d⟩

theorem aeval_root {K : Type} [Field K] {A : Matrix ι ι K} {P : ℤ[X]} (h : aeval A P = 0) {z : K}
    (hz : z ∈ A.charpoly.roots) : aeval z P = 0 := by
  have := spectrum.subset_polynomial_aeval A (P.map (algebraMap ℤ K))
    ⟨z, Matrix.mem_spectrum_iff_isRoot_charpoly.2 (isRoot_of_mem_roots hz), rfl⟩
  simp only [aeval_map_algebraMap, h, spectrum.mem_iff, sub_zero, eval_map_algebraMap] at this
  by_contra n
  exact this ((Ne.isUnit n).map _)

variable {ℓ : ℕ} [Fact ℓ.Prime]

structure IsRep (H : Subgroup GalQ) (S : Finset ℕ) (T : GalQ → Matrix ι ι ℚ_[ℓ]) : Prop where
  isOpen : IsOpen (H : Set GalQ)
  one : T 1 = 1
  mul {σ τ} : σ ∈ H → τ ∈ H → T (σ * τ) = T σ * T τ
  continuous : ContinuousOn T H
  unramified {p v σ} : IsPrimeOver p v → p ∉ S → σ ∈ H → IsFrob v 1 σ → T σ = 1
  weil {p v f σ} : IsPrimeOver p v → p ∉ S → σ ∈ H → IsFrob v (p ^ f) σ →
    ∃ P : ℤ[X], (T σ).charpoly = P.map (Int.castRingHom _) ∧ ∀ z : ℂ, aeval z P = 0 → ‖z‖ ^ 2 = p ^ f

namespace IsRep
variable {H H' : Subgroup GalQ} {S S' : Finset ℕ} {T : GalQ → Matrix ι ι ℚ_[ℓ]} (h : IsRep H S T)
include h

theorem mono (o : IsOpen (H' : Set GalQ)) (le : H' ≤ H) (s : S ⊆ S') : IsRep H' S' T :=
  ⟨o, h.one, fun a b => h.mul (le a) (le b), h.continuous.mono le,
    fun a b c => h.unramified a (mt (@s _) b) (le c), fun a b c => h.weil a (mt (@s _) b) (le c)⟩

@[simps] def hom : H →* Matrix ι ι ℚ_[ℓ] := ⟨⟨fun σ => T σ, h.one⟩, fun σ τ => h.mul σ.2 τ.2⟩

theorem continuous_hom : Continuous h.hom := h.continuous.domRestrict

theorem isWeil {p v σ} (hv : IsPrimeOver p v) (hp : p ∉ S) (m : σ ∈ H) (f : IsFrob v p σ) :
    IsWeil (Fintype.card ι) p (T σ) := by
  obtain ⟨P, e, k⟩ := h.weil (f := 1) hv hp m (by rwa [pow_one])
  have inj : Function.Injective (Int.castRingHom ℚ_[ℓ]) := Int.cast_injective
  refine ⟨P, monic_of_injective inj (e ▸ charpoly_monic _), ?_, ?_, by simpa using k⟩
  · rw [← natDegree_map_eq_of_injective inj, ← e, charpoly_natDegree_eq_dim]
  · rw [← aeval_map_algebraMap ℚ_[ℓ], algebraMap_int_eq, ← e, aeval_self_charpoly]

end IsRep
end Twist
end ShtukaTheory.Abelian
