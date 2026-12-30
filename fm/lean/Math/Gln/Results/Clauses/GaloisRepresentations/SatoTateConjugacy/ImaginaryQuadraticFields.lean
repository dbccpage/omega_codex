import Gln.Results.Clauses.GaloisRepresentations.SatoTateConjugacy.Steps
import Mathlib.FieldTheory.Galois.Profinite

set_option autoImplicit false

noncomputable section

namespace MainClauses.ArithmeticGeometry.Name
open LocalLanglandsTheory

namespace Induce

theorem not_isSquare {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q) : ¬IsSquare ((p * q : ℕ) : ℚ) := fun h => by
  obtain ⟨x, e⟩ := Rat.isSquare_natCast_iff.1 h
  have u := (Nat.squarefree_mul ((Nat.coprime_primes hp hq).2 ne)).2 ⟨hp.squarefree, hq.squarefree⟩ x e.symm.dvd
  rw [Nat.isUnit_iff.1 u] at e
  exact hp.ne_one (Nat.eq_one_of_mul_eq_one_right e)

theorem sign {a : Qb} {p : ℕ} (h : a * a = -p) (σ : GQ) : σ a = a ∨ σ a = -a :=
  mul_self_eq_mul_self_iff.1 (by rw [← map_mul, h, map_neg, map_natCast])

theorem isImaginary (D : Datum) {a : Qb} {p : ℕ} (hp : 0 < p) (h : a * a = -p) : IsImaginary D (MulAction.stabilizer GQ a) := by
  have moved : D.gal D.j a ≠ a := fun e => by
    have c := D.j_gal a
    rw [e] at c
    obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.1 c.symm
    have s := congrArg D.e h
    rw [map_mul, hr, map_neg, map_natCast] at s
    have s' : r * r = -p := by exact_mod_cast s
    have : (0 : ℝ) < p := Nat.cast_pos.2 hp
    nlinarith [mul_self_nonneg r]
  have neg := (sign h _).resolve_left moved
  rw [neg] at moved
  refine ⟨stabilizer_isOpen_of_isIntegral a, Subgroup.index_eq_two_iff.2 ⟨D.gal D.j, fun b => ?_⟩, fun e => moved (neg.symm.trans e)⟩
  have e : (b * D.gal D.j) a = -b a := by rw [AlgEquiv.mul_apply, neg, map_neg]
  rcases sign h b with c | c
  · exact .inr ⟨c, fun k => moved ((congrArg Neg.neg c).symm.trans (e.symm.trans k))⟩
  · exact .inl ⟨e.trans (neg_eq_iff_eq_neg.2 c), fun k => moved (c.symm.trans k)⟩

end Induce

open Induce in
theorem s_quadratic : St_quadratic := by
  intro D H op
  have : Finite (GQ ⧸ H) := H.quotient_finite_of_isOpen op
  choose a ha using fun p : Nat.Primes => IsAlgClosed.exists_eq_mul_self (-(p : ℕ) : Qb)
  by_contra no
  have fix (p) (g : H) : g.val (a p) = a p := by_contra fun k => no ⟨_, isImaginary D p.2.pos (ha p).symm, fun le => k (le g.2)⟩
  obtain ⟨p, q, ne, e⟩ := Finite.exists_ne_map_eq_of_infinite fun (p : Nat.Primes) (c : GQ ⧸ H) => c.out (a p) = a p
  have same (σ : GQ) : σ (a p) = a p ↔ σ (a q) = a q := by
    obtain ⟨g, hg⟩ := QuotientGroup.mk_out_eq_mul H σ
    have := (congrFun e σ).to_iff
    rwa [hg, AlgEquiv.mul_apply, AlgEquiv.mul_apply, fix, fix] at this
  obtain ⟨r, hr⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) (a p * a q)).2 fun σ => by
    by_cases c : σ (a p) = a p
    · rw [map_mul, c, (same σ).1 c]
    · rw [map_mul, (sign (ha p).symm σ).resolve_left c, (sign (ha q).symm σ).resolve_left (mt (same σ).2 c), neg_mul_neg]
  refine not_isSquare p.2 q.2 (fun k => ne (Subtype.ext k)) ⟨r, (algebraMap ℚ Qb).injective ?_⟩
  rw [map_natCast, map_mul, hr, mul_mul_mul_comm, ← ha, ← ha, neg_mul_neg, Nat.cast_mul]

end MainClauses.ArithmeticGeometry.Name
