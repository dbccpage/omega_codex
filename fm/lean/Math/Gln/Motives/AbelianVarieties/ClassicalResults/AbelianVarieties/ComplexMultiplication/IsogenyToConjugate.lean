import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ComplexMultiplication.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.Properties.Basic

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.ComplexMultiplication
open Matrix Polynomial
open ShtukaTheory.Abelian (HomologyBasisIndex Qbar GalQ intMat Family DeligneModule intMat_mul)
open VersalFamily (E)

namespace Isog
variable {g : ℕ}

theorem aeval_int (k : Type) {A : Type} [CommRing k] [Ring A] [Algebra ℤ A] [Algebra k A] (x : A) (P : ℤ[X]) :
    aeval x (P.map (Int.castRingHom k)) = aeval x P := by
  rw [aeval_def, aeval_def, eval₂_map]
  congr 1
  exact RingHom.ext_int _ _

theorem mul_aeval {k A : Type} [CommRing k] [Ring A] [Algebra k A] {u a b : A} (h : u * a = b * u) (q : k[X]) :
    u * aeval a q = aeval b q * u := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, mul_add, add_mul, hp, hq]
  | monomial n c =>
    rw [aeval_monomial, aeval_monomial, ← Algebra.smul_def, ← Algebra.smul_def, mul_smul_comm, smul_mul_assoc,
      (SemiconjBy.pow_right h n).eq]

theorem intMat_aeval (k : Type) [CommRing k] (F : Mx g ℤ) (P : ℤ[X]) :
    aeval (intMat k F) (P.map (Int.castRingHom k)) = intMat k (aeval F P) := by
  rw [aeval_int]
  exact aeval_algHom_apply (Int.castRingHom k).mapMatrix.toIntAlgHom F P

theorem intMat_injective (k : Type) [Ring k] [CharZero k] {A B : Mx g ℤ} (h : intMat k A = intMat k B) : A = B :=
  Matrix.map_injective Int.cast_injective h

theorem isUnit_intMat (k : Type) [Field k] [CharZero k] {u : Mx g ℤ} (h : u.det ≠ 0) : IsUnit (intMat k u) := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  have := (Int.castRingHom k).map_det u
  exact fun z => h (Int.cast_injective (α := k) ((this.trans z).trans Int.cast_zero.symm))

theorem cast_eq (k : Type) [Ring k] {A B C D : Mx g ℤ} (h : A * B = C * D) :
    intMat k A * intMat k B = intMat k C * intMat k D := by
  rw [← intMat_mul, h, intMat_mul]

def IsComplexLinear₂ (π : (HomologyBasisIndex g → ℝ) ≃ₗ[ℝ] E g) (f J : Mx g ℝ) : Prop := ∀ a, π (f *ᵥ J *ᵥ a) = Complex.I • π (f *ᵥ a)

variable {π π' : (HomologyBasisIndex g → ℝ) ≃ₗ[ℝ] E g} {f J c A : Mx g ℝ}

theorem IsComplexLinear₂.mul (h : IsComplexLinear₂ π f J) (hc : c * J = J * c) : IsComplexLinear₂ π (f * c) J := fun a => by
  rw [← mulVec_mulVec, mulVec_mulVec a c, hc, ← mulVec_mulVec, h, mulVec_mulVec]

theorem exists_eq (π : (HomologyBasisIndex g → ℝ) ≃ₗ[ℝ] E g) (hf : IsUnit f) (v : E g) : ∃ a, π (f *ᵥ a) = v :=
  (π.surjective.comp (mulVec_surjective_iff_isUnit.2 hf)) v

theorem IsComplexLinear₂.exists_linear (hf : IsUnit f) (h : IsComplexLinear₂ π f J) (h' : IsComplexLinear₂ π' (A * f) J) :
    ∃ L : E g →ₗ[ℂ] E g, ∀ a, L (π a) = π' (A *ᵥ a) := by
  let T : E g →ₗ[ℝ] E g := π'.toLinearMap ∘ₗ A.mulVecLin ∘ₗ π.symm.toLinearMap
  have hT (a) : T (π a) = π' (A *ᵥ a) := by simp [T]
  have hI (v) : T (Complex.I • v) = Complex.I • T v := by
    obtain ⟨a, rfl⟩ := exists_eq π hf v
    rw [← h, hT, hT, mulVec_mulVec _ A, h', mulVec_mulVec]
  have split (z : ℂ) (v : E g) : z • v = z.re • v + z.im • Complex.I • v := by
    conv_lhs => rw [← Complex.re_add_im z]
    rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
  refine ⟨⟨T.toAddHom, fun z v => ?_⟩, hT⟩
  change T (z • v) = z • T v
  rw [split, split z (T v), map_add, map_smul, map_smul, hI]

theorem aeval_apply {L : E g →ₗ[ℂ] E g} (h : ∀ a, L (π a) = π (A *ᵥ a)) (q : ℝ[X]) (a) :
    aeval L (q.map (algebraMap ℝ ℂ)) (π a) = π (aeval A q *ᵥ a) := by
  have pow (n : ℕ) (a) : (L ^ n) (π a) = π ((A ^ n) *ᵥ a) := by
    induction n generalizing a with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_succ, Module.End.mul_apply, h, ih, mulVec_mulVec]
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.map_add, map_add, map_add, LinearMap.add_apply, hp, hq, add_mulVec, map_add]
  | monomial n c =>
    rw [map_monomial, aeval_monomial, aeval_monomial, ← Algebra.smul_def, ← Algebra.smul_def, LinearMap.smul_apply, pow,
      smul_mulVec, map_smul, algebraMap_smul]

theorem aeval_eq_zero {L : E g →ₗ[ℂ] E g} (h : ∀ a, L (π a) = π (A *ᵥ a)) {F : Mx g ℤ} {P : ℤ[X]} (hf : IsUnit f)
    (e : f * intMat ℝ F = A * f) (hP : aeval F P = 0) : aeval L P = 0 := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨a, rfl⟩ := exists_eq π hf v
  have : P.map (Int.castRingHom ℂ) = (P.map (Int.castRingHom ℝ)).map (algebraMap ℝ ℂ) := by
    rw [Polynomial.map_map]; congr 1
  rw [← aeval_int ℂ, this, aeval_apply h, mulVec_mulVec, ← mul_aeval e, intMat_aeval, hP]
  simp

theorem exists_root (e : Qbar →+* ℂ) {P : ℤ[X]} (hP : Sep P) {z : ℂ} (hz : aeval z P = 0) :
    ∃ a : Qbar, e a = z ∧ aeval a P = 0 := by
  have n : P.map (Int.castRingHom Qbar) ≠ 0 := by
    rw [Polynomial.map_ne_zero_iff Int.cast_injective]
    rintro rfl
    exact hP.ne_zero (Polynomial.map_zero _)
  obtain ⟨a, rfl⟩ := (IsAlgClosed.splits _).mem_range_of_isRoot n (i := e) (x := z) (by
    rw [Polynomial.map_map, IsRoot.def, eval_map, RingHom.ext_int (e.comp _) (algebraMap ℤ ℂ)]
    exact hz)
  exact ⟨a, rfl, e.injective (((aeval_algHom_apply e.toIntAlgHom a P).symm.trans hz).trans e.map_zero.symm)⟩

theorem isCoprime_det {N : ℕ} {G : Mx g ℤ} (w : Mx g ℤ) (h : IsCoprime G.det N) : IsCoprime (G + N • w).det N := by
  rw [isCoprime_comm, ← ZMod.coe_int_isUnit_iff_isCoprime] at h ⊢
  have e (B : Mx g ℤ) : (B.det : ZMod N) = ((Int.castRingHom (ZMod N)).mapMatrix B).det := (Int.castRingHom (ZMod N)).map_det B
  rw [e] at h ⊢
  rwa [map_add, map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod N), ZMod.natCast_self, zero_smul, add_zero]

theorem isUnit_move {ℓ : ℕ} [Fact ℓ.Prime] {X : Family ℓ g} (B : Basic' X) {x e σ S} (hx : X.IsPointOfBase x)
    (h : IsMove X x e σ S) : IsUnit S := by
  have : IsUnit (X.betti (σ ∘ x) e * S) := h ▸ (B.isUnit_gal hx σ).mul (B.isUnit_betti hx e)
  exact (B.isUnit_betti (hx.gal σ) e).mul_left_iff.1 this

end Isog
open Isog

theorem fIsogeny (ℓ : ℕ) [Fact ℓ.Prime] (hK : AKernel) (hC : ACentre) (hT : CMTypeOfTangentCharpoly) : FIsogeny ℓ := by
  intro g p X P j D e x f σ S N B T hP ⟨hx, hf, sim⟩ keep mv hN
  have hS := isUnit_move B hx mv
  obtain ⟨r, c, hc, cen⟩ := hC g D.F P hP D.root
  obtain ⟨f', hf'⟩ := hf.exists_left_inv
  have fR : IsUnit (intMat ℝ f) := hf.map (Int.castRingHom ℝ).mapMatrix
  have cx : IsComplexLinear₂ (X.period (e ∘ x)) (intMat ℝ f) (aeval (intMat ℝ D.F) j) := sim.complex
  let d : Fin (r + 1) → Mx g ℤ := Fin.cons D.F c
  have hd (i) : d i * D.F = D.F * d i := by
    refine Fin.cases rfl (fun i => hc i) i
  have df (i) : f * d i * f' * f = f * d i := by rw [mul_assoc, hf', mul_one]
  have lin (i) : ∃ L, Induces X (e ∘ x) (e ∘ x) (f * d i * f') L := by
    refine IsComplexLinear₂.exists_linear fR cx ?_
    rw [cast_eq ℝ (df i)]
    exact cx.mul (mul_aeval (cast_eq ℝ (hd i)) j)
  choose L hL using lin
  obtain ⟨G₁, τ, -, hτ, h₁⟩ := T x e σ S 1 hx mv one_pos
  choose c' L' hL' hc' _ ch using fun i => h₁ _ _ (hL i)
  obtain ⟨M, hM, dvd, ker⟩ := hK g (r + 1) (2 * N) d c' (by omega)
  obtain ⟨G, τ₂, cop, -, h₂⟩ := T x e σ S M hx mv hM
  obtain ⟨u, w, hu, int⟩ := ker (G * f) fun i => by
    obtain ⟨c'', L'', -, k, ⟨w, hw⟩, -⟩ := h₂ _ _ (hL i)
    obtain rfl : c'' = c' i := intMat_injective ℤ_[ℓ] (hS.mul_right_cancel (k.symm.trans (hc' i)))
    refine ⟨w * f, ?_⟩
    rw [← smul_mul_assoc, ← hw, sub_mul, mul_assoc G (f * d i * f'), df, mul_assoc, mul_assoc]
  have co : IsCoprime u.det ((2 * N : ℕ) : ℤ) := by
    rw [hu]
    refine isCoprime_det w ?_
    rw [det_mul]
    exact (cop.of_isCoprime_of_dvd_right (Int.natCast_dvd_natCast.2 dvd)).mul_left
      (isCoprime_one_left.of_isCoprime_of_dvd_left ((isUnit_iff_isUnit_det _).1 hf).dvd)
  have ne : u.det ≠ 0 := fun z => by
    rw [z, isCoprime_zero_left, Int.isUnit_iff] at co
    omega
  have uF : intMat ℝ u * intMat ℝ D.F = intMat ℝ (c' 0) * intMat ℝ u := cast_eq ℝ (int 0)
  have fF : intMat ℝ f * intMat ℝ D.F = intMat ℝ (f * d 0 * f') * intMat ℝ f := cast_eq ℝ (df 0).symm
  have ty := hT g P j (L 0) (L' 0) τ hP (aeval_eq_zero (hL 0) fR fF D.root)
    (aeval_eq_zero (hL' 0) (isUnit_intMat ℝ ne) uF D.root) (ch 0)
    (fun z hz h => by
      obtain ⟨a, rfl, ha⟩ := exists_root e hP hz
      rw [hτ]
      exact keep a ha h)
    (LinearMap.ext fun v => by
      obtain ⟨a, rfl⟩ := exists_eq (X.period (e ∘ x)) fR v
      rw [aeval_apply (hL 0), mulVec_mulVec, ← mul_aeval fF, ← mulVec_mulVec, cx]
      rfl)
  obtain ⟨U, hU⟩ := isUnit_intMat ℚ_[ℓ] ne
  obtain ⟨s, hs⟩ := Algebra.adjoin_mem_exists_aeval _ _ <|
    cen ℚ_[ℓ] ((U⁻¹ : (Mx g ℚ_[ℓ])ˣ) * (S * intMat ℤ_[ℓ] f).map ((↑) : ℤ_[ℓ] → ℚ_[ℓ])) fun i => by
      have k₁ : S * intMat ℤ_[ℓ] f * intMat ℤ_[ℓ] (c i) = intMat ℤ_[ℓ] (c' i.succ) * (S * intMat ℤ_[ℓ] f) := by
        rw [← mul_assoc, ← hc', mul_assoc, mul_assoc, cast_eq ℤ_[ℓ] (df i.succ)]
        rfl
      have k₂ : (S * intMat ℤ_[ℓ] f).map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) * intMat ℚ_[ℓ] (c i) =
          intMat ℚ_[ℓ] (c' i.succ) * (S * intMat ℤ_[ℓ] f).map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) :=
        ((ShtukaTheory.Abelian.coe_mul _ (intMat ℤ_[ℓ] (c i))).symm.trans
          (congrArg (fun A : Mx g ℤ_[ℓ] => A.map ((↑) : ℤ_[ℓ] → ℚ_[ℓ])) k₁)).trans (ShtukaTheory.Abelian.coe_mul _ _)
      have k₃ : U * intMat ℚ_[ℓ] (c i) = intMat ℚ_[ℓ] (c' i.succ) * U := by
        rw [hU]; exact cast_eq ℚ_[ℓ] (int i.succ)
      rw [mul_assoc, k₂, Units.inv_mul_eq_iff_eq_mul, ← mul_assoc, k₃, mul_assoc, Units.mul_inv_cancel_left]
  refine ⟨u, s, ne, co.of_isCoprime_of_dvd_right (Int.natCast_dvd_natCast.2 (Dvd.intro_left 2 rfl)), fun a => ?_, ?_⟩
  · rw [mulVec_mulVec, mul_aeval uF, ← mulVec_mulVec, ← aeval_apply (hL' 0), ty]
    rfl
  · rw [hs, ← hU, Units.mul_inv_cancel_left]

end AbelianMotives.ClassicalResults₂.ComplexMultiplication
