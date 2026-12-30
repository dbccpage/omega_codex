import Gln.PCurvature.GrothendieckKatz.Galois.Scalar
import Gln.PCurvature.GrothendieckKatz.Galois.Extension
import Gln.PCurvature.GrothendieckKatz.Galois.Chevalley
import Gln.PCurvature.GrothendieckKatz.Basic.Frobenius

noncomputable section

open scoped Matrix Kronecker

namespace GrothendieckKatz

namespace Minimal

open Matrix

section LinearAlgebra

variable {k S ι κ μ : Type} [CommRing k] [CommRing S] [Algebra k S] [Fintype ι] {r : ℕ}

theorem derivation_mulVec (δ : Derivation k S S) (P : Matrix κ ι S) (u : ι → S) :
    δ ∘ (P *ᵥ u) = P.map δ *ᵥ u + P *ᵥ (δ ∘ u) := by
  ext i
  simp [mulVec, dotProduct, Finset.sum_add_distrib, mul_comm, add_comm]

theorem derivation_mul (δ : Derivation k S S) (P : Matrix κ ι S) (Φ : Matrix ι μ S) :
    (P * Φ).map δ = P.map δ * Φ + P * Φ.map δ :=
  Matrix.ext fun i j => congrFun (derivation_mulVec δ P (Φ.col j)) i

theorem exists_mulVec_eq_smul [Fintype κ] {X : Matrix κ κ S} {P : Matrix κ ι S} {Y : Matrix ι ι S}
    (h : ∀ Φ : Matrix ι ι S, X * (P * Φ) = P * Φ * Y) (u : ι → S) :
    ∃ a : S, X *ᵥ (P *ᵥ u) = a • (P *ᵥ u) := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨j⟩⟩
  · exact ⟨0, by rw [Subsingleton.elim u 0, mulVec_zero, mulVec_zero, smul_zero]⟩
  · have hu := h (vecMulVec u 1)
    rw [mul_vecMulVec, mul_vecMulVec, vecMulVec_mul] at hu
    exact ⟨(1 ᵥ* Y) j, funext fun i =>
      (mul_one _).symm.trans ((congrFun₂ hu i j).trans (mul_comm _ _))⟩

abbrev endomorphisms : Construction := .tensor .self (.dual .self)

theorem lieAct_endomorphisms (N : Matrix (Fin r) (Fin r) S) :
    endomorphisms.lieAct N =
      N ⊗ₖ (1 : Matrix (Fin r) (Fin r) S) + (1 : Matrix (Fin r) (Fin r) S) ⊗ₖ (-Nᵀ) := by
  simp only [Construction.lieAct]
  congr!

theorem vec_vecMul_lieAct (Φ N : Matrix (Fin r) (Fin r) S) :
    vec Φ ᵥ* endomorphisms.lieAct N = vec (Φ * N - N * Φ) := by
  rw [lieAct_endomorphisms, vecMul_add, vec_vecMul_kronecker, vec_vecMul_kronecker]
  simp [sub_eq_add_neg]

theorem lieAct_endomorphisms_smul_one (a : S) :
    endomorphisms.lieAct (a • (1 : Matrix (Fin r) (Fin r) S)) = 0 := by
  rw [lieAct_endomorphisms, transpose_smul, transpose_one, ← neg_smul, smul_kronecker,
    kronecker_smul, neg_smul, add_neg_cancel]

end LinearAlgebra

section Morphisms

variable {k L M ι κ μ : Type} [Field k] [Field L] [Algebra k L] [Field M] [Algebra k M]
  [Algebra L M] [Fintype ι] [Fintype κ] [Fintype μ]

def IsMorphism (A' : Derivation k L L → Matrix ι ι L) (B : Derivation k L L → Matrix κ κ L)
    (P : Matrix κ ι M) : Prop :=
  ∀ (δ : Derivation k L L) (δ' : Derivation k M M), Extends δ δ' →
    P.map δ' + (B δ).map (algebraMap L M) * P = P * (A' δ).map (algebraMap L M)

variable {A' : Derivation k L L → Matrix ι ι L} {B : Derivation k L L → Matrix κ κ L}
  {C : Derivation k L L → Matrix μ μ L}

variable (M) in
theorem isMorphism_map {P : Matrix κ ι L}
    (hP : ∀ δ : Derivation k L L, P.map δ + B δ * P = P * A' δ) :
    IsMorphism A' B (P.map (algebraMap L M)) := by
  intro δ δ' hδ
  rw [← Matrix.map_mul, ← Matrix.map_mul, ← hP]
  ext i j
  simp only [Matrix.add_apply, Matrix.map_apply, hδ (P i j), _root_.map_add]

theorem IsMorphism.mul {P : Matrix μ κ M} {Φ : Matrix κ ι M} (hP : IsMorphism B C P)
    (hΦ : IsMorphism A' B Φ) : IsMorphism A' C (P * Φ) := by
  intro δ δ' hδ
  rw [derivation_mul, add_right_comm, ← Matrix.mul_assoc, ← Matrix.add_mul, hP δ δ' hδ,
    Matrix.mul_assoc, ← Matrix.mul_add, add_comm, hΦ δ δ' hδ, Matrix.mul_assoc]

theorem IsMorphism.fromRows {P : Matrix κ ι M} {P' : Matrix μ ι M} (hP : IsMorphism A' B P)
    (hP' : IsMorphism A' C P') :
    IsMorphism A' (fun δ => fromBlocks (B δ) 0 0 (C δ)) (Matrix.fromRows P P') := by
  intro δ δ' hδ
  rw [fromRows_mul, ← hP δ δ' hδ, ← hP' δ δ' hδ, fromBlocks_map, fromBlocks_mul_fromRows]
  ext (i | i) j <;> simp

theorem IsMorphism.range_horizontal {P : Matrix κ ι M} (hP : IsMorphism A' B P)
    {δ : Derivation k L L} {δ' : Derivation k M M} (hδ : Extends δ δ') :
    ∀ w ∈ LinearMap.range P.mulVecLin,
      δ' ∘ w + (B δ).map (algebraMap L M) *ᵥ w ∈ LinearMap.range P.mulVecLin := by
  rintro _ ⟨u, rfl⟩
  refine ⟨(A' δ).map (algebraMap L M) *ᵥ u + δ' ∘ u, ?_⟩
  rw [mulVecLin_apply, mulVecLin_apply, derivation_mulVec, mulVec_add, mulVec_mulVec,
    mulVec_mulVec, ← hP δ δ' hδ, add_mulVec, add_right_comm]

variable [CharZero k] [IsScalarTower k L M] [Algebra.IsAlgebraic L M] [DecidableEq ι] {n : ℕ}
  {A : Derivation k L L → Matrix (Fin n) (Fin n) L} {N : Matrix (Fin n) (Fin n) L}

theorem exists_lieAct_mul_eq (hN : N ∈ galoisLie A) (c : Construction) {P : Matrix (c.Index n) ι M}
    (hP : IsMorphism A' (fun δ => c.lieAct (A δ)) P) :
    ∃ Y : Matrix ι ι M, c.lieAct (N.map (algebraMap L M)) * P = P * Y := by
  have hW := galoisLie_stabilises hN c (LinearMap.range P.mulVecLin) fun δ δ' hδ => by
    rw [c.lieAct_map]
    exact hP.range_horizontal hδ
  choose y hy using fun j =>
    LinearMap.mem_range.1 (hW (P.col j) ⟨Pi.single j 1, mulVec_single_one P j⟩)
  exact ⟨(Matrix.of y)ᵀ, Matrix.ext fun i j => (congrFun (hy j) i).symm⟩

theorem lieAct_mul_morphism (hN : N ∈ galoisLie A) {c : Construction}
    {P P' : Matrix (c.Index n) ι M} {Q : Matrix ι (c.Index n) M} (hQ : Q * P = 1)
    (hP : IsMorphism A' (fun δ => c.lieAct (A δ)) P)
    (hP' : IsMorphism A' (fun δ => c.lieAct (A δ)) P') :
    c.lieAct (N.map (algebraMap L M)) * P' =
      P' * (Q * (c.lieAct (N.map (algebraMap L M)) * P)) := by
  obtain ⟨Y, hY⟩ : ∃ Y : Matrix ι ι M,
      fromBlocks (c.lieAct (N.map (algebraMap L M))) 0 0 (c.lieAct (N.map (algebraMap L M))) *
        fromRows P P' = fromRows P P' * Y :=
    exists_lieAct_mul_eq hN (c.sum c) (hP.fromRows hP')
  simp only [fromBlocks_mul_fromRows, fromRows_mul, fromRows_ext_iff, Matrix.zero_mul, add_zero,
    zero_add] at hY
  rw [hY.1, hY.2, ← Matrix.mul_assoc Q, hQ, Matrix.one_mul]

theorem lieAct_mul_endomorphism (hN : N ∈ galoisLie A) {c : Construction}
    {P : Matrix (c.Index n) ι L} {Q : Matrix ι (c.Index n) L} (hQ : Q * P = 1)
    (hP : ∀ δ : Derivation k L L, P.map δ + c.lieAct (A δ) * P = P * A' δ)
    (hspan : Submodule.span M {Ψ : Matrix ι ι M | IsMorphism A' A' Ψ} = ⊤) (Φ : Matrix ι ι L) :
    c.lieAct N * (P * Φ) = P * Φ * (Q * (c.lieAct N * P)) := by
  have hPM := isMorphism_map M hP
  have hQM : Q.map (algebraMap L M) * P.map (algebraMap L M) = 1 := by
    rw [← Matrix.map_mul, hQ, Matrix.map_one _ (_root_.map_zero _) (_root_.map_one _)]
  apply Matrix.map_injective (algebraMap L M).injective
  simp only [Matrix.map_mul, ← c.lieAct_map (algebraMap L M) N]
  generalize Φ.map (algebraMap L M) = Ψ
  have hΨ := Submodule.eq_top_iff'.1 hspan Ψ
  induction hΨ using Submodule.span_induction with
  | mem Ψ hΨ => exact lieAct_mul_morphism hN hQM hPM (hPM.mul hΨ)
  | zero => simp only [Matrix.mul_zero, Matrix.zero_mul]
  | add Ψ Ψ' _ _ h h' => simp only [Matrix.mul_add, Matrix.add_mul, h, h']
  | smul a Ψ _ h => simp only [Matrix.mul_smul, Matrix.smul_mul, h]

end Morphisms

variable {k L : Type} [Field k] [CharZero k] [Field L] [Algebra k L] [Algebra.EssFiniteType k L]
  {r d : ℕ} {x : Fin d → L} {D : Fin d → Derivation k L L}
  {A : Derivation k L L → Matrix (Fin r) (Fin r) L}

theorem span_horizontal_forms (hG : CoordinateForm) (hx : IsTranscendenceBasis k x)
    (hD : IsDual x D) (hA : IsConnection A) {𝔥 : Set (Matrix (Fin r) (Fin r) L)}
    (h : ∀ i, PowersIn (D i) (A (D i)) 𝔥) (c : Construction) (hc : ∀ N ∈ 𝔥, c.lieAct N = 0) :
    Submodule.span (AlgebraicClosure L) {z : c.Index r → AlgebraicClosure L |
      ∀ (δ : Derivation k L L) (δ' : Derivation k (AlgebraicClosure L) (AlgebraicClosure L)),
        Extends δ δ' →
          δ' ∘ z = z ᵥ* c.lieAct ((A δ).map (algebraMap L (AlgebraicClosure L)))} = ⊤ := by
  obtain ⟨Z, hdet, hZ⟩ := hG k L (c.Index r) d x D _ hx hD (hA.lieAct c) fun i a b =>
    (h i).lieAct c (𝔥' := {0}) hc (entryLinearMap L L a b) (by simp)
  have hrows : Submodule.span (AlgebraicClosure L) (Set.range Z.row) = ⊤ := by
    rw [← range_vecMulLinear, LinearMap.range_eq_top]
    exact vecMul_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det Z).2 hdet)
  refine eq_top_mono (Submodule.span_mono ?_) hrows
  rintro _ ⟨s, rfl⟩ δ δ' hδ
  rw [c.lieAct_map]
  exact congrFun (hZ δ δ' hδ) s

theorem span_horizontal_endomorphisms (hG : CoordinateForm) (hx : IsTranscendenceBasis k x)
    (hD : IsDual x D) (hA : IsConnection A)
    (h : ∀ i, PowersIn (D i) (A (D i)) {N | ∃ a : L, N = a • 1}) :
    Submodule.span (AlgebraicClosure L)
      {Φ : Matrix (Fin r) (Fin r) (AlgebraicClosure L) | IsMorphism A A Φ} = ⊤ := by
  have hspan := span_horizontal_forms hG hx hD hA h endomorphisms
    (by rintro _ ⟨a, rfl⟩; exact lieAct_endomorphisms_smul_one a)
  let f : (Fin r × Fin r → AlgebraicClosure L) →ₗ[AlgebraicClosure L]
      Matrix (Fin r) (Fin r) (AlgebraicClosure L) :=
    { toFun := fun z => Matrix.of fun i j => z (j, i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine Submodule.eq_top_iff'.2 fun Φ => Submodule.span_mono ?_
    (Submodule.apply_mem_span_image_of_mem_span f (Submodule.eq_top_iff'.1 hspan (vec Φ)))
  rintro _ ⟨z, hz, rfl⟩ δ δ' hδ
  rw [← eq_sub_iff_add_eq, ← vec_inj, ← vec_vecMul_lieAct]
  exact hz δ δ' hδ

end Minimal

variable {k L : Type} [Field k] [CharZero k] [Field L] [Algebra k L] [Algebra.EssFiniteType k L]
  {n d : ℕ} {x : Fin d → L} {D : Fin d → Derivation k L L}

theorem galoisLie_subset (hG : CoordinateForm) (hx : IsTranscendenceBasis k x) (hD : IsDual x D)
    {A : Derivation k L L → Matrix (Fin n) (Fin n) L} (hA : IsConnection A) (H : AlgebraicGroup L n)
    (h : ∀ i, PowersIn (D i) (A (D i)) H.lieAlgebra) : galoisLie A ⊆ H.lieAlgebra := by
  obtain ⟨c₀, W, hW⟩ := H.exists_subspace
  obtain ⟨c, v, hv, -, hline⟩ := Construction.exists_line k c₀ W
  rw [hW] at h ⊢
  obtain ⟨r, P, Q, A', hQ, ⟨u, rfl⟩, hA', hP, hscalar⟩ :=
    exists_scalar_subconnection hx hD (hA.lieAct c) hv fun i =>
      (h i).lieAct c fun N => (hline N).1
  have hspan := Minimal.span_horizontal_endomorphisms hG hx hD hA' hscalar
  exact fun N hN => (hline N).2
    (Minimal.exists_mulVec_eq_smul (Minimal.lieAct_mul_endomorphism hN hQ hP hspan) u)

end GrothendieckKatz
