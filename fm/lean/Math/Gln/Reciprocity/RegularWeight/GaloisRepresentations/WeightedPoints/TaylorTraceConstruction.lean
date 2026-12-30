import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.SchurDensity
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriLevel.GaloisStatements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TraceLimits.MatricesFromTraces
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.RayClassCharacters.FiniteFieldPowerResidues
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.SmallIwahoriLevels
import Mathlib.Data.Nat.Choose.Factorization
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.AllWeights.PowerSumLimit
section
open MvPolynomial Finset Matrix UnitarySimilitudeShimura.IdempotentLifting₂
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace TaylorPseudorepresentation
theorem core {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {Γ : Type} [Monoid Γ] {N : ℕ} (T : Γ → K)
    (ce : ∀ x y, lin K T (x * y) = lin K T (y * x)) (h1 : lin K T 1 = N)
    (gr : ∀ x y : Fin (N * N + 1) → MonoidAlgebra K Γ, (of fun i j => lin K T (x i * y j)).det = 0)
    (nw : ∀ x, eval (fun k => lin K T (x ^ k)) (E K (N + 1)) = 0) :
    ∃ ρ : Γ →* Matrix (Fin N) (Fin N) K, (∀ g, (ρ g).trace = T g) ∧
      (∀ V : Submodule K (Fin N → K), (∀ g, ∀ v ∈ V, ρ g *ᵥ v ∈ V) →
        ∃ V' : Submodule K (Fin N → K), (∀ g, ∀ v ∈ V', ρ g *ᵥ v ∈ V') ∧ IsCompl V V') ∧
      ∃ (s : Type) (_ : Fintype s) (g : s → Γ) (C : s → Matrix (Fin N) (Fin N) K),
        ∀ x, ρ x = ∑ i, T (x * g i) • C i := by
  set t := lin K T with ht
  let I : Ideal (MonoidAlgebra K Γ) :=
    { carrier := {x | ∀ y, t (y * x) = 0}
      add_mem' := fun a b y => by rw [mul_add, map_add, a, b, add_zero]
      zero_mem' := fun y => by simp
      smul_mem' := fun c x a y => by rw [smul_eq_mul, ← mul_assoc, a] }
  have : I.IsTwoSided := ⟨fun b a y => by rw [← mul_assoc, ce, ← mul_assoc, a]⟩
  let π := Ideal.Quotient.mkₐ K I
  have sj : Function.Surjective π := Ideal.Quotient.mkₐ_surjective K I
  have ex : ∃ τ : (MonoidAlgebra K Γ ⧸ I) →ₗ[K] K, ∀ x, τ (π x) = t x := by
    obtain ⟨σ, hσ⟩ := π.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 sj)
    refine ⟨t ∘ₗ σ, fun x => ?_⟩
    have : σ (π x) - x ∈ I := Ideal.Quotient.eq.1 (LinearMap.congr_fun hσ (π x))
    simpa [sub_eq_zero] using this 1
  obtain ⟨τ, hτ⟩ := ex
  have nd : ∀ x, (∀ y, τ (y * x) = 0) → x = 0 := sj.forall.2 fun x h =>
    Ideal.Quotient.eq_zero_iff_mem.2 fun y => by rw [← hτ, map_mul, h]
  have ce' : ∀ x y, τ (x * y) = τ (y * x) := sj.forall₂.2 fun x y => by
    rw [← map_mul, ← map_mul, hτ, hτ, ce]
  have nd' : ∀ x, (∀ y, τ (x * y) = 0) → x = 0 := fun x h => nd x fun y => by rw [ce', h]
  have nw' : ∀ x, eval (fun k => τ (x ^ k)) (E K (N + 1)) = 0 := sj.forall.2 fun x => by
    simp only [← map_pow, hτ, nw]
  have := fd_of_gram τ nd' (n := N * N + 1) fun x y => by
    choose a ha using fun i => sj (x i)
    choose b hb using fun i => sj (y i)
    simp only [← ha, ← hb, ← map_mul, hτ, gr]
  have := isSemisimpleRing_of_nondegenerate_trace τ nd nw'
  obtain ⟨φ, hφ⟩ := rep_of τ ce' (by rw [← map_one π, hτ, h1]) nw'
  have sp : Submodule.span K (Set.range fun g => π (MonoidAlgebra.of K Γ g)) = ⊤ := by
    have := congrArg (Submodule.map π.toLinearMap) (span_of (R := K) (Γ := Γ))
    rwa [Submodule.map_span, ← Set.range_comp, Submodule.map_top, LinearMap.range_eq_top.2 sj] at this
  obtain ⟨s, _, g, C, hC⟩ := coord τ nd' _ sp
  refine ⟨((φ.comp π : _ →ₐ[K] _) : _ →* _).comp (MonoidAlgebra.of K Γ), fun g => ?_, fun V hV => ?_,
    s, inferInstance, g, fun i => φ (C i), fun x => ?_⟩
  · exact (hφ _).trans ((hτ _).trans (lin_of _ _))
  · letI : Module (MonoidAlgebra K Γ ⧸ I) (Fin N → K) := Module.compHom _ φ.toRingHom
    have sm : ∀ (b : MonoidAlgebra K Γ ⧸ I) (v : Fin N → K), b • v = φ b *ᵥ v := fun _ _ => rfl
    let W : Submodule (MonoidAlgebra K Γ ⧸ I) (Fin N → K) :=
      { V.toAddSubmonoid with
        smul_mem' := fun b v hv => by
          rw [sm]
          have : b ∈ Submodule.span K (Set.range fun g => π (MonoidAlgebra.of K Γ g)) := sp ▸ trivial
          induction this using Submodule.span_induction with
          | mem x h => obtain ⟨g, rfl⟩ := h; exact hV g v hv
          | zero => simp
          | add x y _ _ a b => rw [map_add, add_mulVec]; exact V.add_mem a b
          | smul c x _ a => rw [map_smul, smul_mulVec]; exact V.smul_mem c a }
    obtain ⟨W', hW⟩ := exists_isCompl W
    refine ⟨{ W'.toAddSubmonoid with
      smul_mem' := fun c v hv => by
        have := W'.smul_mem (algebraMap K _ c) hv
        rw [sm, φ.commutes, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec] at this
        exact this }, fun g v hv => W'.smul_mem (π (MonoidAlgebra.of K Γ g)) hv, ?_, ?_⟩
    · exact Submodule.disjoint_def.2 fun v a b => Submodule.disjoint_def.1 hW.1 v a b
    · refine codisjoint_iff.2 (eq_top_iff.2 fun v _ => ?_)
      obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.1 (hW.2.eq_top ▸ Submodule.mem_top : v ∈ W ⊔ W')
      exact Submodule.mem_sup.2 ⟨a, ha, b, hb, e⟩
  · have := congrArg φ (hC (π (MonoidAlgebra.of K Γ x)))
    simp only [map_sum, map_smul, ← map_mul, hτ, t, lin_of] at this
    exact this
end TaylorPseudorepresentation
end WeightedShifting
end
end
section
open MvPolynomial Finset UnitarySimilitudeShimura.IdempotentLifting₂
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace LinearExtensionMatrices
lemma E_map {K L : Type} [Field K] [Field L] (f : K →+* L) (n : ℕ) : (E K n).map f = E L n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · simp [E]
    · rw [E, E, map_mul, map_C, map_inv₀, map_add, map_natCast, map_one, map_sum]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [map_mul, map_mul, ih i i.2]
      simp
lemma eval_trace_pow_eq_zero {L : Type} [Field L] [CharZero L] {N : ℕ} (M : Matrix (Fin N) (Fin N) L) :
    eval (fun k => (M ^ k).trace) (E L (N + 1)) = 0 := by
  let f := algebraMap L (AlgebraicClosure L)
  have e : (fun k => ((M.map f) ^ k).trace) = f ∘ fun k => (M ^ k).trace := funext fun k => by
    simp [← Matrix.map_pow, Matrix.trace, Matrix.diag, map_sum]
  have h := E_mat (M.map f) (N := N)
  rw [e, ← E_map f, eval_map] at h
  have h2 := eval₂_comp_left f (RingHom.id L) (fun k => (M ^ k).trace) (E L (N + 1))
  rw [RingHom.comp_id] at h2
  apply f.injective
  rw [map_zero, ← h, ← h2]
  rfl
lemma den {Γ : Type} (Q : MvPolynomial Γ ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∃ Q' : MvPolynomial Γ ℤ, Q'.map (Int.castRingHom ℚ) = (d : MvPolynomial Γ ℚ) * Q := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a.den, a.den_pos, C a.num, ?_⟩
    rw [map_C, ← map_natCast (C : ℚ →+* MvPolynomial Γ ℚ), ← C_mul, eq_intCast, Rat.den_mul_eq_num]
  | add p q hp hq =>
    obtain ⟨a, ha, P, hP⟩ := hp
    obtain ⟨b, hb, R, hR⟩ := hq
    refine ⟨a * b, Nat.mul_pos ha hb, (b : MvPolynomial Γ ℤ) * P + (a : MvPolynomial Γ ℤ) * R, ?_⟩
    rw [map_add, map_mul, map_mul, map_natCast, map_natCast, hP, hR]
    push_cast
    ring
  | mul_X p n hp =>
    obtain ⟨d, hd, P, hP⟩ := hp
    exact ⟨d, hd, P * X n, by rw [map_mul, hP, map_X, mul_assoc]⟩
def SatisfiesTraceIdentities {K Γ : Type} [Field K] [Monoid Γ] (N : ℕ) (T : Γ → K) : Prop :=
  ∀ Q : MvPolynomial Γ ℤ, (∀ (L : Type) [Field L] [CharZero L] (ρ : Γ →* Matrix (Fin N) (Fin N) L),
    MvPolynomial.eval (fun g => (ρ g).trace) (Q.map (Int.castRingHom L)) = 0) →
    MvPolynomial.eval T (Q.map (Int.castRingHom K)) = 0
lemma key {Γ L : Type} [Field L] [CharZero L] (x : Γ → L) (Q' : MvPolynomial Γ ℤ) :
    aeval x (Q'.map (Int.castRingHom ℚ)) = eval x (Q'.map (Int.castRingHom L)) := by
  rw [aeval_def, eval₂_map, eval_map, RingHom.ext_int ((algebraMap ℚ L).comp _) (Int.castRingHom L)]
lemma hq {K Γ : Type} [Field K] [CharZero K] [Monoid Γ] {N : ℕ} {T : Γ → K} (H : SatisfiesTraceIdentities N T) (Q : MvPolynomial Γ ℚ)
    (hQ : ∀ (L : Type) [Field L] [CharZero L] (ρ : Γ →* Matrix (Fin N) (Fin N) L),
      aeval (fun g => (ρ g).trace) Q = 0) : aeval T Q = 0 := by
  obtain ⟨d, hd, Q', e⟩ := den Q
  have k2 : ∀ (L : Type) [Field L] [CharZero L] (x : Γ → L),
      eval x (Q'.map (Int.castRingHom L)) = d * aeval x Q := fun L _ _ x => by
    rw [← key, e, map_mul, map_natCast]
  have := H Q' fun L _ _ ρ => by rw [k2, hQ, mul_zero]
  rw [k2] at this
  exact (mul_eq_zero.1 this).resolve_left (by exact_mod_cast hd.ne')
lemma gen {K Γ : Type} [Field K] [CharZero K] [Monoid Γ] {N : ℕ} {T : Γ → K} (H : SatisfiesTraceIdentities N T) {S : Type}
    (Φ : MvPolynomial S (MvPolynomial Γ ℚ))
    (h : ∀ (L : Type) [Field L] [CharZero L] (ρ : Γ →* Matrix (Fin N) (Fin N) L) (c : S → L),
      eval₂ (aeval fun g => (ρ g).trace).toRingHom c Φ = 0) (c : S → K) :
    eval₂ (aeval T).toRingHom c Φ = 0 := by
  have : Φ.map (aeval T).toRingHom = 0 := by
    ext m
    (first | (unfold MvPolynomial.coeff at *; (rw [coeff_map, coeff_zero])) | ((repeat rewrite [← MvPolynomial.coeff]); (rw [coeff_map, coeff_zero])) | ((first | rewrite [coeff_map] | (unfold MvPolynomial.coeff; rewrite [coeff_map]) | ((repeat rewrite [← MvPolynomial.coeff]); rewrite [coeff_map]) | (have hh_ := coeff_map; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | (have hh_ := @coeff_map; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | erw [coeff_map] | simp only [coeff_map] | skip); (first | rewrite [coeff_zero] | (unfold MvPolynomial.coeff; rewrite [coeff_zero]) | ((repeat rewrite [← MvPolynomial.coeff]); rewrite [coeff_zero]) | (have hh_ := coeff_zero; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | (have hh_ := @coeff_zero; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff); rewrite [hh_]; clear hh_) | erw [coeff_zero] | simp only [coeff_zero] | skip); (try with_reducible rfl)))
    refine hq H _ fun L _ _ ρ => ?_
    haveI := CharZero.infinite L
    have : Φ.map (aeval fun g => (ρ g).trace).toRingHom = 0 :=
      MvPolynomial.funext fun x => by rw [eval_map, h, map_zero]
    simpa [coeff_map] using congrArg (coeff m) this
  rw [← eval_map, this, map_zero]
end LinearExtensionMatrices
end WeightedShifting
end
end
section
open MvPolynomial Finset UnitarySimilitudeShimura.IdempotentLifting₂
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace GenericCoefficientTrace
variable {Γ : Type} [Monoid Γ]
abbrev GenericCoefficientRing (S Γ : Type) := MvPolynomial S (MvPolynomial Γ ℚ)
def tg (S Γ : Type) [Monoid Γ] : MonoidAlgebra (GenericCoefficientRing S Γ) Γ →ₗ[GenericCoefficientRing S Γ] GenericCoefficientRing S Γ := lin (GenericCoefficientRing S Γ) (fun g => C (X g))
lemma single_eq {R : Type} [CommRing R] (g : Γ) (r : R) : MonoidAlgebra.single g r = r • MonoidAlgebra.of R Γ g := by
  rw [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single', mul_one]
lemma spec {S L : Type} [Field L] (φ : MvPolynomial Γ ℚ →+* L) (c : S → L) (y : MonoidAlgebra (GenericCoefficientRing S Γ) Γ) :
    eval₂Hom φ c (tg S Γ y) = lin L (fun g => φ (X g)) (MonoidAlgebra.mapRingHom Γ (eval₂Hom φ c) y) := by
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y a b => simp only [map_add, a, b]
  | single g r =>
    rw [MonoidAlgebra.mapRingHom_single, single_eq (R := GenericCoefficientRing S Γ), single_eq (R := L), map_smul, smul_eq_mul, map_mul,
      map_smul, smul_eq_mul, tg, lin_of, lin_of, eval₂Hom_C]
lemma spA {S L : Type} [Field L] [CharZero L] (tv : Γ → L) (c : S → L) (y : MonoidAlgebra (GenericCoefficientRing S Γ) Γ) :
    eval₂Hom (aeval (R := ℚ) tv).toRingHom c (tg S Γ y) =
      lin L tv (MonoidAlgebra.mapRingHom Γ (eval₂Hom (aeval (R := ℚ) tv).toRingHom c) y) := by
  have : (fun g => (aeval (R := ℚ) tv).toRingHom (X g)) = tv := funext fun g => aeval_X (R := ℚ) tv g
  rw [spec, this]
lemma hE {A L : Type} [CommRing A] [Algebra ℚ A] [Field L] [CharZero L] (ψ : A →+* L) (f : ℕ → A) (n : ℕ) :
    ψ (aeval f (E ℚ n)) = eval (ψ ∘ f) (E L n) := by
  have : ψ.comp (algebraMap ℚ A) = algebraMap ℚ L := RingHom.ext_rat _ _
  rw [aeval_def, eval₂_comp_left, this, ← LinearExtensionMatrices.E_map (algebraMap ℚ L), eval_map]
lemma rep {R : Type} [CommRing R] (x : MonoidAlgebra R Γ) :
    ∃ P : Multiset (Γ × R), x = (P.map fun p => MonoidAlgebra.single p.1 p.2).sum := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add x y a b =>
    obtain ⟨P, rfl⟩ := a
    obtain ⟨Q, rfl⟩ := b
    exact ⟨P + Q, by simp⟩
  | single g r => exact ⟨{(g, r)}, by simp⟩
lemma gl_map {S L R : Type} [Field L] [CharZero L] (tv : Γ → L) (c : S → L) (v : Γ × R → S) (P : Multiset (Γ × R)) :
    MonoidAlgebra.mapRingHom Γ (eval₂Hom (aeval (R := ℚ) tv).toRingHom c) ((P.map fun p => MonoidAlgebra.single p.1 (X (v p))).sum) =
      (P.map fun p => MonoidAlgebra.single p.1 (c (v p))).sum := by
  simp [map_multiset_sum, Multiset.map_map]
end GenericCoefficientTrace
end WeightedShifting
end
end
section
open MvPolynomial Finset UnitarySimilitudeShimura.IdempotentLifting₂ WeightedShifting.GenericCoefficientTrace
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace TracePropertyIdentities
variable {Γ : Type} [Monoid Γ] {K : Type} [Field K] [CharZero K] {N : ℕ} {T : Γ → K}
lemma nwZ (H : LinearExtensionMatrices.SatisfiesTraceIdentities N T) (x : MonoidAlgebra K Γ) : eval (fun k => lin K T (x ^ k)) (E K (N + 1)) = 0 := by
  obtain ⟨P, rfl⟩ := rep x
  let xg : MonoidAlgebra (GenericCoefficientRing (Γ × K) Γ) Γ := (P.map fun p => MonoidAlgebra.single p.1 (X p)).sum
  have sp : ∀ (L : Type) [Field L] [CharZero L] (tv : Γ → L) (c : Γ × K → L),
      eval₂ (aeval (R := ℚ) tv).toRingHom c (aeval (fun k => tg (Γ × K) Γ (xg ^ k)) (E ℚ (N + 1))) =
      eval (fun k => lin L tv ((P.map fun p => MonoidAlgebra.single p.1 (c p)).sum ^ k)) (E L (N + 1)) := by
    intro L _ _ tv c
    rw [← coe_eval₂Hom, hE]
    refine congrArg (fun f => eval f (E L (N + 1))) (funext fun k => ?_)
    rw [Function.comp_apply, spA, map_pow]
    exact congrArg (fun a => lin L tv (a ^ k)) (gl_map tv c (fun p => p) P)
  have := LinearExtensionMatrices.gen H _ (fun L _ _ ρ c => by
    rw [sp]
    simp only [lin_tr, map_pow]
    exact LinearExtensionMatrices.eval_trace_pow_eq_zero _) (fun p : Γ × K => p.2)
  rw [sp] at this
  exact this
lemma grZ (H : LinearExtensionMatrices.SatisfiesTraceIdentities N T) (x y : Fin (N * N + 1) → MonoidAlgebra K Γ) :
    (Matrix.of fun i j => lin K T (x i * y j)).det = 0 := by
  choose P hP using fun i => rep (x i)
  choose Q hQ using fun i => rep (y i)
  let xg : Fin (N * N + 1) → MonoidAlgebra (GenericCoefficientRing (Fin (N * N + 1) × Bool × (Γ × K)) Γ) Γ := fun i =>
    ((P i).map fun p => MonoidAlgebra.single p.1 (X (i, false, p))).sum
  let yg : Fin (N * N + 1) → MonoidAlgebra (GenericCoefficientRing (Fin (N * N + 1) × Bool × (Γ × K)) Γ) Γ := fun i =>
    ((Q i).map fun p => MonoidAlgebra.single p.1 (X (i, true, p))).sum
  have sp : ∀ (L : Type) [Field L] [CharZero L] (tv : Γ → L) (c : Fin (N * N + 1) × Bool × (Γ × K) → L),
      eval₂ (aeval (R := ℚ) tv).toRingHom c (Matrix.of fun i j => tg _ Γ (xg i * yg j)).det =
      (Matrix.of fun i j => lin L tv (((P i).map fun p => MonoidAlgebra.single p.1 (c (i, false, p))).sum *
        ((Q j).map fun p => MonoidAlgebra.single p.1 (c (j, true, p))).sum)).det := by
    intro L _ _ tv c
    rw [← coe_eval₂Hom, RingHom.map_det]
    congr 1
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.of_apply, spA, map_mul]
    exact congrArg₂ (fun a b => lin L tv (a * b)) (gl_map tv c (fun p => (i, false, p)) (P i))
      (gl_map tv c (fun p => (j, true, p)) (Q j))
  have := LinearExtensionMatrices.gen H _ (fun L _ _ ρ c => by
    rw [sp]
    simp only [lin_tr, map_mul]
    exact gram_zero _ _) (fun s : Fin (N * N + 1) × Bool × (Γ × K) => s.2.2.2)
  rw [sp] at this
  simp only [hP, hQ]
  exact this
lemma ceZ (H : LinearExtensionMatrices.SatisfiesTraceIdentities N T) (x y : MonoidAlgebra K Γ) : lin K T (x * y) = lin K T (y * x) := by
  obtain ⟨P, rfl⟩ := rep x
  obtain ⟨Q, rfl⟩ := rep y
  let xg : MonoidAlgebra (GenericCoefficientRing (Bool × (Γ × K)) Γ) Γ := (P.map fun p => MonoidAlgebra.single p.1 (X (false, p))).sum
  let yg : MonoidAlgebra (GenericCoefficientRing (Bool × (Γ × K)) Γ) Γ := (Q.map fun p => MonoidAlgebra.single p.1 (X (true, p))).sum
  have sp : ∀ (L : Type) [Field L] [CharZero L] (tv : Γ → L) (c : Bool × (Γ × K) → L),
      eval₂ (aeval (R := ℚ) tv).toRingHom c (tg _ Γ (xg * yg) - tg _ Γ (yg * xg)) =
      lin L tv ((P.map fun p => MonoidAlgebra.single p.1 (c (false, p))).sum *
        (Q.map fun p => MonoidAlgebra.single p.1 (c (true, p))).sum) -
      lin L tv ((Q.map fun p => MonoidAlgebra.single p.1 (c (true, p))).sum *
        (P.map fun p => MonoidAlgebra.single p.1 (c (false, p))).sum) := by
    intro L _ _ tv c
    rw [← coe_eval₂Hom, map_sub, spA, spA]
    simp only [map_mul (MonoidAlgebra.mapRingHom Γ (eval₂Hom (aeval (R := ℚ) tv).toRingHom c))]
    exact congrArg₂ (fun a b => lin L tv (a * b) - lin L tv (b * a)) (gl_map tv c (fun p => (false, p)) P)
      (gl_map tv c (fun p => (true, p)) Q)
  have := LinearExtensionMatrices.gen H _ (fun L _ _ ρ c => by
    rw [sp]
    simp only [lin_tr, map_mul]
    rw [Matrix.trace_mul_comm, sub_self]) (fun s : Bool × (Γ × K) => s.2.2)
  rw [sp] at this
  exact sub_eq_zero.1 this
lemma h1Z (H : LinearExtensionMatrices.SatisfiesTraceIdentities N T) : lin K T 1 = N := by
  have sp : ∀ (L : Type) [Field L] [CharZero L] (tv : Γ → L) (c : Unit → L),
      eval₂ (aeval (R := ℚ) tv).toRingHom c (tg Unit Γ 1 - (N : GenericCoefficientRing Unit Γ)) = lin L tv 1 - N := by
    intro L _ _ tv c
    rw [← coe_eval₂Hom, map_sub, spA, map_one, map_natCast]
  have := LinearExtensionMatrices.gen H _ (fun L _ _ ρ c => by
    rw [sp, lin_tr, map_one, Matrix.trace_one, Fintype.card_fin, sub_self]) (fun _ : Unit => (0 : K))
  rw [sp] at this
  exact sub_eq_zero.1 this
end TracePropertyIdentities
end WeightedShifting
end
end
section
noncomputable section
namespace WeightedShifting
theorem taylorZ_holds : TaylorZ := by
  intro K Γ _ _ _ _ N T H
  obtain ⟨ρ, h1, h2, -⟩ := TaylorPseudorepresentation.core T (TracePropertyIdentities.ceZ H) (TracePropertyIdentities.h1Z H) (TracePropertyIdentities.grZ H) (TracePropertyIdentities.nwZ H)
  exact ⟨ρ, h1, h2⟩
end WeightedShifting
end
end
section
open AutomorphyLiftingStatement hiding Pl
noncomputable section
namespace WeightedShifting
namespace NullSequencePrimeIdeal
variable (p : ℕ) [Fact p.Prime]

theorem norm_coe_integers_le_one₃ (x : Ol p) : ‖(x : Ql p)‖ ≤ 1 := by
  have h := (Valuation.mem_valuationSubring_iff _ _).1 x.2
  rw [← PadicAlgCl.valuation_coe]
  exact_mod_cast h

theorem norm_prime_eq_inv₃ : ‖(p : Ql p)‖ = (p : ℝ)⁻¹ := by
  have h : algebraMap ℚ_[p] (PadicAlgCl p) (p : ℚ_[p]) = (p : Ql p) := map_natCast _ _
  rw [← h, PadicAlgCl.norm_extends, Padic.norm_p]

theorem norm_prime_pos₅ : 0 < ‖(p : Ql p)‖ := by
  rw [norm_prime_eq_inv₃]; exact inv_pos.2 (by exact_mod_cast (Fact.out : p.Prime).pos)

theorem norm_prime_lt_one₆ : ‖(p : Ql p)‖ < 1 := by
  rw [norm_prime_eq_inv₃]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

def nullSequenceIdeal₂ (U : Ultrafilter ℕ) : Ideal (ℕ → Ol p) where
  carrier := ultrafilterNullSequences p U
  add_mem' := by
    intro f g hf hg k
    filter_upwards [hf k, hg k] with n h1 h2
    show ‖((f n : Ql p) + (g n : Ql p))‖ ≤ _
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)
  zero_mem' := by
    intro k
    filter_upwards with n
    show ‖((0 : Ol p) : Ql p)‖ ≤ _
    simp only [ZeroMemClass.coe_zero, norm_zero]
    exact pow_nonneg (norm_nonneg _) _
  smul_mem' := by
    intro c f hf k
    filter_upwards [hf k] with n h1
    show ‖((c n : Ql p) * (f n : Ql p))‖ ≤ _
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_coe_integers_le_one₃ p _)).trans h1

theorem span_eq (U : Ultrafilter ℕ) : ultrafilterNullIdeal p U = nullSequenceIdeal₂ p U := Ideal.span_eq (nullSequenceIdeal₂ p U)

theorem prime (U : Ultrafilter ℕ) : (nullSequenceIdeal₂ p U).IsPrime := by
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : (1 : ℕ → Ol p) ∈ nullSequenceIdeal₂ p U := htop ▸ Submodule.mem_top
    obtain ⟨n, hn⟩ := (h1 1).exists
    have hn' : ‖((1 : Ol p) : Ql p)‖ ≤ ‖(p : Ql p)‖ ^ 1 := hn
    simp only [OneMemClass.coe_one, norm_one, pow_one] at hn'
    exact absurd hn' (not_le.2 (norm_prime_lt_one₆ p))
  · intro f g hfg
    by_contra hc
    push Not at hc
    obtain ⟨hf, hg⟩ := hc
    have hf' : ∃ k, ¬ ∀ᶠ n in (U : Filter ℕ), ‖((f n : Ol p) : Ql p)‖ ≤ ‖(p : Ql p)‖ ^ k := by
      by_contra h; push Not at h; exact hf h
    have hg' : ∃ k, ¬ ∀ᶠ n in (U : Filter ℕ), ‖((g n : Ol p) : Ql p)‖ ≤ ‖(p : Ql p)‖ ^ k := by
      by_contra h; push Not at h; exact hg h
    obtain ⟨k1, hk1⟩ := hf'
    obtain ⟨k2, hk2⟩ := hg'
    rw [← Ultrafilter.eventually_not] at hk1 hk2
    obtain ⟨n, h1, h2, h3⟩ := (hk1.and (hk2.and (hfg (k1 + k2)))).exists
    have h3' : ‖((f n : Ql p) * (g n : Ql p))‖ ≤ ‖(p : Ql p)‖ ^ (k1 + k2) := h3
    rw [norm_mul, pow_add] at h3'
    push Not at h1 h2
    have := mul_lt_mul'' h1 h2 (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _)
    exact absurd h3' (not_le.2 this)

theorem const_zero (U : Ultrafilter ℕ) (z : ℤ) (hz : (fun _ => (z : Ol p)) ∈ nullSequenceIdeal₂ p U) : z = 0 := by
  by_contra h0
  have hpos : 0 < ‖(z : Ql p)‖ := norm_pos_iff.2 (Int.cast_ne_zero.2 h0)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hpos (norm_prime_lt_one₆ p)
  obtain ⟨n, hn⟩ := (hz k).exists
  have hn' : ‖(((z : Ol p)) : Ql p)‖ ≤ ‖(p : Ql p)‖ ^ k := hn
  have hc : (((z : Ol p)) : Ql p) = (z : Ql p) := by push_cast; rfl
  rw [hc] at hn'
  exact absurd hn' (not_le.2 hk)

end NullSequencePrimeIdeal
end WeightedShifting
end
end
section
namespace WeightedShifting

theorem ultraO_holds : UltraO := by
  intro p _ U _
  have hI := NullSequencePrimeIdeal.span_eq p U
  refine ⟨by rw [hI]; rfl, by rw [hI]; exact NullSequencePrimeIdeal.prime p U, ?_⟩
  intro z hz
  rw [hI] at hz
  exact NullSequencePrimeIdeal.const_zero p U z hz

end WeightedShifting

end
section
open NumberField Polynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace HeckeVariableEvaluation

theorem cop_norm {F : Fld} [NumberField F] (p : ℕ) [hp : Fact p.Prime] (w : Pl F) (hw : w ∉ UnitaryTraceFormula.ovP F p) :
    p.Coprime (Ideal.absNorm w.asIdeal) := by
  rw [Nat.Prime.coprime_iff_not_dvd hp.out]
  intro hd
  have hc : Nat.card (𝓞 F ⧸ w.asIdeal) = Ideal.absNorm w.asIdeal := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have hne : Nat.card (𝓞 F ⧸ w.asIdeal) ≠ 0 := by
    rw [hc]; intro h; apply SymplecticTransfer.residueCard_ne_zero₄ w; unfold SymplecticTransfer.qv; rw [h]; simp
  have : Finite (𝓞 F ⧸ w.asIdeal) := Nat.finite_of_card_ne_zero hne
  let _ : Fintype (𝓞 F ⧸ w.asIdeal) := Fintype.ofFinite _
  have : w.asIdeal.IsMaximal := w.isMaximal
  let _ : Field (𝓞 F ⧸ w.asIdeal) := Ideal.Quotient.field _
  rw [← hc, Nat.card_eq_fintype_card] at hd
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card p hd
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [addOrderOf_zero] at hx
    exact hp.out.one_lt.ne hx
  have h1 : (p : 𝓞 F ⧸ w.asIdeal) * x = 0 := by
    rw [← nsmul_eq_mul, ← hx, addOrderOf_nsmul_eq_zero]
  have h2 : (p : 𝓞 F ⧸ w.asIdeal) = 0 := by
    rcases mul_eq_zero.1 h1 with h | h
    · exact h
    · exact absurd h hx0
  apply hw
  show (p : 𝓞 F) ∈ w.asIdeal
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
  exact h2

theorem isUnit_natCast_truncation_of_coprime {l : ℕ} [Fact l.Prime] (E' : Cf l) (K N : ℕ) (h : l.Coprime N) : IsUnit ((N : ℕ) : FramedDeformation.Trc E' K) := by
  have hc : Nat.Coprime N (l ^ K) := (Nat.Coprime.pow_left K h).symm
  have e := Nat.gcd_eq_gcd_ab N (l ^ K)
  rw [hc.gcd_eq_one] at e
  have hz : ((l : FramedDeformation.Trc E' K)) ^ K = 0 := by
    have : ((l : FramedDeformation.Trc E' K)) ^ K = NormFunctor.mkT E' K ((l : OE E') ^ K) := by rw [map_pow, map_natCast]
    rw [this]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  refine IsUnit.of_mul_eq_one ((N.gcdA (l ^ K) : ℤ) : FramedDeformation.Trc E' K) ?_
  have := congrArg (Int.cast : ℤ → FramedDeformation.Trc E' K) e
  push_cast at this
  rw [hz, zero_mul, add_zero] at this
  exact this.symm

theorem hp_coeff {R : Type} [CommRing R] (N q : ℕ) (t : ℕ → R) : (UnitarySimilitudeShimura.hpoly N q t).coeff N = t 0 := by
  rw [UnitarySimilitudeShimura.hpoly, finsetSum_coeff, Finset.sum_eq_single 0]
  · simp
  · intro j hj hj0
    rw [coeff_monomial, if_neg]
    have := Finset.mem_range.1 hj
    omega
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

theorem hp_deg {R : Type} [CommRing R] (N q : ℕ) (t : ℕ → R) : (UnitarySimilitudeShimura.hpoly N q t).natDegree ≤ N :=
  natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_monomial_le _).trans (Nat.sub_le _ _)

theorem hp_monic {R : Type} [CommRing R] [Nontrivial R] (N q : ℕ) (t : ℕ → R) (h0 : t 0 = 1) :
    (UnitarySimilitudeShimura.hpoly N q t).Monic ∧ (UnitarySimilitudeShimura.hpoly N q t).natDegree = N :=
  ⟨monic_of_natDegree_le_of_coeff_eq_one N (hp_deg N q t) (by rw [hp_coeff, h0]),
    natDegree_eq_of_le_of_coeff_ne_zero (hp_deg N q t) (by rw [hp_coeff, h0]; exact one_ne_zero)⟩

theorem hp_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (N q : ℕ) (t : ℕ → R) :
    (UnitarySimilitudeShimura.hpoly N q t).map f = UnitarySimilitudeShimura.hpoly N q (f ∘ t) := by
  simp [UnitarySimilitudeShimura.hpoly, Polynomial.map_sum, Polynomial.map_monomial]

section
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime]
theorem heckeValue_comp₂ {m K K' : ℕ} {S : Finset (Pl F)} {E E' : Cf p} (f : FramedDeformation.Trc E' K →+* FramedDeformation.Trc E' K')
    (x : MvPolynomial (IxG m S) (OE E) →+* FramedDeformation.Trc E' K) (w : Pl F) (b : Bool) (i : ℕ) :
    xv (f.comp x) w b i = f (xv x w b i) := by
  unfold xv
  split_ifs <;> simp

theorem heckePointValue_zero_eq_one {m K : ℕ} {S : Finset (Pl F)} {E E' : Cf p} (x : MvPolynomial (IxG m S) (OE E) →+* FramedDeformation.Trc E' K)
    (w : Pl F) (b : Bool) : xv x w b 0 = 1 := if_pos rfl
end

end HeckeVariableEvaluation
end WeightedShifting
end
end
section
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace CoprimeUnitDecomposition
open TruncationTraceMap

theorem unit_of_coprime {R : Type} [CommRing R] {p N u : ℕ} (hpN : (p : R) ^ N = 0) (hc : Nat.Coprime p u) :
    IsUnit (u : R) := by
  have hc2 : Nat.Coprime (p ^ N) u := Nat.Coprime.pow_left N hc
  have hz := Nat.gcd_eq_gcd_ab (p ^ N) u
  rw [hc2, Nat.cast_one] at hz
  have hR := congrArg (fun z : ℤ => (z : R)) hz
  simp only [Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_pow, Int.cast_pow, hpN, zero_mul, zero_add] at hR
  exact isUnit_iff_exists_inv.2 ⟨_, hR.symm⟩

theorem decomp (m p : ℕ) (hp : p.Prime) :
    ∃ v u : ℕ, m.factorial ^ m = p ^ v * u ∧ Nat.Coprime p u ∧ v ≤ m * m := by
  refine ⟨(m.factorial ^ m).factorization p, m.factorial ^ m / p ^ (m.factorial ^ m).factorization p,
    (Nat.ordProj_mul_ordCompl_eq_self _ p).symm, Nat.coprime_ordCompl hp (pow_ne_zero _ (Nat.factorial_ne_zero m)), ?_⟩
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  exact Nat.mul_le_mul_left m ((Nat.factorization_factorial_le_div_pred hp m).trans (Nat.div_le_self _ _))

theorem p_pow_zero {p : ℕ} [Fact p.Prime] (E' : Cf p) (N : ℕ) : ((p : FramedDeformation.Trc E' N)) ^ N = 0 := by
  have h1 : ((p : FramedDeformation.Trc E' N)) ^ N = NormFunctor.mkT E' N ((p : OE E') ^ N) := by
    simp [NormFunctor.mkT, map_pow, map_natCast]
  rw [h1]
  simp only [NormFunctor.mkT, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_span_singleton_self _

end CoprimeUnitDecomposition
end WeightedShifting
end
end
section
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace CharpolyEquality
open TruncationTraceMap CoprimeUnitDecomposition
variable {p : ℕ} [Fact p.Prime] (E' : Cf p)

theorem charpoly_eq2 (hN : NewtonPowerSumsCharpolyWithLoss) {m a₀ K K' : ℕ} (F : Fld) (ρ ρθ : G → Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K))
    (θ : G → (FramedDeformation.Trc E' K)ˣ) (h : K' ≤ K) (hv : K' + m * m + a₀ ≤ K)
    (hρ : IsHom (Gal F) ρ) (hρθ : IsHom (Gal F) ρθ) (hθ : IsHom (Gal F) θ)
    (htr : ∀ g ∈ Gal F, truncationReduction₂ E' (Nat.sub_le K a₀) (ρθ g).trace = truncationReduction₂ E' (Nat.sub_le K a₀) ((θ g : FramedDeformation.Trc E' K) * (ρ g).trace))
    (g : G) (hg : g ∈ Gal F) :
    ((θ g : FramedDeformation.Trc E' K) • ρ g).charpoly.map (truncationReduction₂ E' h) = (ρθ g).charpoly.map (truncationReduction₂ E' h) := by
  have hpow : ∀ k, 1 ≤ k → ((((θ g : FramedDeformation.Trc E' K) • ρ g).map (truncationReduction₂ E' (Nat.sub_le K a₀))) ^ k).trace =
      (((ρθ g).map (truncationReduction₂ E' (Nat.sub_le K a₀))) ^ k).trace := by
    intro k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [map_pow', map_pow', trace_map, trace_map, smul_pow, Matrix.trace_smul, smul_eq_mul, ← hom_pow hρ hg,
      ← hom_pow hρθ hg, ← Units.val_pow_eq_pow_val, ← hom_pow hθ hg, htr _ (pow_mem hg _)]
  have hc := hN _ m _ _ (fun k hk _ => hpow k hk)
  obtain ⟨j, u, hju, hcop, hjle⟩ := decomp m p (Fact.out : p.Prime)
  have hU : IsUnit (u : FramedDeformation.Trc E' (K - a₀)) := unit_of_coprime (p_pow_zero E' (K - a₀)) hcop
  have hcast : ((m.factorial : FramedDeformation.Trc E' (K - a₀)) ^ m) = (p : FramedDeformation.Trc E' (K - a₀)) ^ j * (u : FramedDeformation.Trc E' (K - a₀)) := by
    rw [← Nat.cast_pow, hju, Nat.cast_mul, Nat.cast_pow]
  ext i
  simp only [Polynomial.coeff_map]
  have hi := hc i
  rw [Matrix.charpoly_map, Matrix.charpoly_map, Polynomial.coeff_map, Polynomial.coeff_map, hcast, ← map_sub] at hi
  rw [← sub_eq_zero, ← map_sub]
  have h3 : truncationReduction₂ E' (Nat.sub_le K a₀) ((p : FramedDeformation.Trc E' K) ^ j *
      ((((θ g : FramedDeformation.Trc E' K) • ρ g).charpoly.coeff i) - (ρθ g).charpoly.coeff i)) = 0 := by
    rw [map_mul, map_pow, map_natCast]
    refine (hU.mul_left_eq_zero).1 ?_
    rw [← hi]
    ring
  exact kill E' (Nat.sub_le K a₀) (by omega : j + K' ≤ K - a₀) _ h3

end CharpolyEquality
end WeightedShifting
end
end
