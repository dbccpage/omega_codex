import Gln.Motives.AbelianVarieties.Shtukas.Abelian.ReferenceVariety.Approximation.Bertini
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.ReferenceVariety.Approximation.Defs

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Abelian.Reference.Approx
open Polynomial Filter Topology Bertini

namespace Specialise
variable {σ : Type}

abbrev at_ (t : σ → ℤ) : MvPolynomial σ Qbar →+* Qbar := MvPolynomial.eval fun i => t i

theorem classes_of_near {P : (σ → ℤ) → Prop}
    (h : ∃ᶠ v in large, ∃ a : σ → ℤ, ∀ t : σ → ℤ, Near v.abs (fun i => (t i : Qbar)) (fun i => a i) → P t) : ∀ᶠ t in classes σ, P t := by
  refine classes_iff.2 fun n pos => ?_
  obtain ⟨v, ⟨a, h⟩, p, l⟩ := (h.and_eventually (large_prime.and (large_le (n + 1)))).exists
  refine ⟨v.p, a, p.pos, p.coprime_iff_not_dvd.2 (Nat.not_dvd_of_pos_of_lt pos l), fun t m => h t fun i => ⟨AlgebraicPrime.abs_intCast_le p _, ?_⟩⟩
  simpa using (AlgebraicPrime.abs_intCast_lt_iff p _).2 (m i).symm.dvd

theorem classes_no_root (E : EmptyFibre) {g : (MvPolynomial σ Qbar)[X]} (mo : g.Monic) (ir : Irreducible g) (two : 2 ≤ g.natDegree)
    {N : Subgroup GalQ} (o : IsOpen (N : Set GalQ)) : ∀ᶠ t in classes σ, ∀ z, (∀ τ ∈ N, τ z = z) → g.eval₂ (at_ t) z ≠ 0 := by
  obtain ⟨a, b, h⟩ := exists_line mo ir
  refine classes_of_near ((E _ (mo.map _) h (by rwa [mo.natDegree_map]) N o).mp ?_)
  filter_upwards [large_prime, (Finset.range (g.natDegree + 1)).eventually_all.2 fun i _ => large_aeval (g.coeff i)] with v p co ⟨s, hs⟩
  refine ⟨fun i => a i + s * b i, fun t n z fix e => ?_⟩
  have co (i) (m) : v.abs (at_ t (g.coeff i)) ≤ 1 ∧ v.abs (at_ t (g.coeff i) - at_ (fun i => a i + s * b i) (g.coeff i)) < 1 := co i m _ _ n
  have sum {r : ℝ} (pos : 0 < r) {s : Finset ℕ} {f : ℕ → Qbar} (h : ∀ i ∈ s, v.abs (f i) < r) : v.abs (∑ i ∈ s, f i) < r :=
    Finset.sum_induction f (v.abs · < r) (fun _ _ x y => (AlgebraicPrime.isNonarchimedean p _ _).trans_lt (max_lt x y)) (by simpa) h
  have le : v.abs z ≤ 1 := by
    by_contra! l
    rw [eval₂_eq_sum_range, Finset.sum_range_succ, mo.coeff_natDegree, map_one, one_mul, add_eq_zero_iff_eq_neg] at e
    refine (sum (pow_pos (one_pos.trans l) g.natDegree) fun i m => ?_).ne ((congrArg v.abs e).trans (by simp))
    rw [Finset.mem_range] at m
    rw [map_mul, map_pow]
    exact (mul_le_of_le_one_left (by positivity) (co i (Finset.mem_range.2 (by omega))).1).trans_lt (pow_lt_pow_right₀ l m)
  refine (hs z fix le).not_gt ?_
  have : (g.map (line a b)).evalEval (s : Qbar) z = g.eval₂ (at_ fun i => a i + s * b i) z := by
    rw [← eval₂_evalRingHom, eval₂_map]
    congr 1
    exact MvPolynomial.ringHom_ext (by simp [line]) (by simp [line])
  rw [this, ← v.abs.map_neg, ← zero_sub, ← e, eval₂_eq_sum_range, eval₂_eq_sum_range, ← Finset.sum_sub_distrib]
  refine sum one_pos fun i m => ?_
  rw [← sub_mul, map_mul, map_pow]
  exact (mul_le_of_le_one_right (v.abs.nonneg _) (pow_le_one₀ (v.abs.nonneg _) le)).trans_lt (co i m).2

theorem eventually_fixed (P : (MvPolynomial σ Qbar)[X]) :
    ∀ᶠ τ : GalQ in 𝓝 1, ∀ t, (P.map (at_ t)).map (τ : Qbar →+* Qbar) = P.map (at_ t) := by
  have (c : MvPolynomial σ Qbar) : ∀ᶠ τ : GalQ in 𝓝 1, ∀ t, τ (at_ t c) = at_ t c := by
    induction c using MvPolynomial.induction_on with
    | C a => filter_upwards [(stabilizer_isOpen_of_isIntegral (K := ℚ) a).mem_nhds (one_mem _)] with τ h t using by simpa using h
    | add f g a b => filter_upwards [a, b] with τ a b t using by simp only [map_add, a, b]
    | mul_X f i a => filter_upwards [a] with τ a t using by simp [a]
  induction P using Polynomial.induction_on' with
  | add f g a b => filter_upwards [a, b] with τ a b t using by simp only [Polynomial.map_add, a, b]
  | monomial n c => filter_upwards [this c] with τ a t using by simp [a]

theorem classes_transitive (E : EmptyFibre) {P : (MvPolynomial σ Qbar)[X]} (mo : P.Monic) (ir : Irreducible P)
    {N : Subgroup GalQ} (o : IsOpen (N : Set GalQ)) :
    ∀ᶠ t in classes σ, ∀ a b, P.eval₂ (at_ t) a = 0 → P.eval₂ (at_ t) b = 0 → ∃ τ ∈ N, τ a = b := by
  classical
  obtain ⟨K, _, hK⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 (inter_mem (o.mem_nhds N.one_mem) (eventually_fixed P))
  obtain ⟨G, hG, res⟩ := exists_resolvents mo ir
  filter_upwards [G.eventually_all.2 fun g m => classes_no_root E (hG g m).1 (hG g m).2.1 (hG g m).2.2 K.fixingSubgroup_isOpen]
    with t no a b ha hb
  have mem {z} (h : P.eval₂ (at_ t) z = 0) : z ∈ (P.map (at_ t)).roots := (mem_roots (mo.map _).ne_zero).2 ((eval_map _ _).trans h)
  by_contra n
  let s := (P.map (at_ t)).roots.filter fun z => ∃ τ ∈ K.fixingSubgroup, τ a = z
  have lt : s < (P.map (at_ t)).roots := (Multiset.filter_le _ _).lt_of_ne fun e =>
    let ⟨τ, m, e⟩ := Multiset.filter_eq_self.1 e b (mem hb); n ⟨τ, (hK m).1, e⟩
  obtain ⟨g, m, i, h⟩ := res _ (at_ t) _ (monic_multisetProd_X_sub_C s) ((s.prod_X_sub_C_dvd_iff_le_roots (mo.map _).ne_zero).2 lt.le)
    (by rw [natDegree_multiset_prod_X_sub_C_eq_card]
        exact Multiset.card_pos_iff_exists_mem.2 ⟨a, Multiset.mem_filter.2 ⟨mem ha, 1, one_mem _, rfl⟩⟩)
    (by rw [natDegree_multiset_prod_X_sub_C_eq_card]
        exact (Multiset.card_lt_card lt).trans_le ((card_roots' _).trans natDegree_map_le))
  refine no g m _ (fun τ m => ?_) h
  have r := (IsAlgClosed.splits (P.map (at_ t))).roots_map (τ : Qbar →+* Qbar)
  rw [(hK m).2 t] at r
  have e : s = s.map τ := by
    refine (congrArg (Multiset.filter _) r).trans ((Multiset.filter_map _ _ _).trans (congrArg _ (Multiset.filter_congr fun z _ => ?_)))
    exact ⟨fun ⟨κ, k, e⟩ => ⟨τ⁻¹ * κ, mul_mem (inv_mem m) k, τ.symm_apply_eq.2 e⟩, fun ⟨κ, k, e⟩ => ⟨τ * κ, mul_mem m k, congrArg τ e⟩⟩
  refine (coeff_map (τ : Qbar →+* Qbar) i).symm.trans ?_
  conv_rhs => rw [e]
  simp [Polynomial.map_multiset_prod]

end Specialise

open Specialise in
theorem hilbert_of (E : EmptyFibre) : Hilbert := by
  classical
  intro σ ι B _ _ _ _ _ u x int N o
  have := Fintype.ofFinite ι
  let F : MvPolynomial (ι ⊕ σ) Qbar →+* MvPolynomial ι B :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap Qbar B)) (Sum.elim .X fun i => .C (u i))
  let _ := F.toAlgebra
  let θ : MvPolynomial ι B := ∑ k, .X k * .C (x k)
  have hθ : IsIntegral (MvPolynomial (ι ⊕ σ) Qbar) θ := by
    refine IsIntegral.sum _ fun k _ => .mul ?_ ?_
    · simpa [F] using show IsIntegral (MvPolynomial (ι ⊕ σ) Qbar) (F (.X (.inl k))) from isIntegral_algebraMap
    · obtain ⟨P, m, h⟩ := int k
      have e : F.comp (MvPolynomial.rename (R := Qbar) Sum.inr).toRingHom = MvPolynomial.C.comp (MvPolynomial.aeval (R := Qbar) u).toRingHom :=
        MvPolynomial.ringHom_ext (by simp [F]) (by simp [F])
      refine ⟨_, m.map (MvPolynomial.rename (R := Qbar) Sum.inr).toRingHom, ?_⟩
      rw [eval₂_map, RingHom.algebraMap_toAlgebra, e, ← hom_eval₂, h, map_zero]
  refine classes_iff.2 fun n pos => ?_
  obtain ⟨q, a, q0, qn, H⟩ := classes_iff.1 (classes_transitive E (minpoly.monic hθ) (minpoly.irreducible hθ) o) n pos
  refine ⟨q, a ∘ .inr, q0, qn, fun t ht φ ψ hφ hψ => ?_⟩
  let T := {y : ι → Qbar | ∀ k, y k ∈ (minpoly ℚ (φ (x k))).rootSet Qbar} \ {fun k => ψ (x k)}
  have : Finite T := ((Set.Finite.pi' fun _ => rootSet_finite _ _).subset fun _ h => h.1 : T.Finite).to_subtype
  obtain ⟨l, hl, sep⟩ := exists_eval_ne (c := fun y : T => (∑ k, .X k * .C (y.1 k - ψ (x k)) : MvPolynomial ι Qbar))
    (fun y e => y.2.2 (_root_.funext fun k => by
      simpa [Pi.single_apply, sub_eq_zero] using congrArg (MvPolynomial.eval (Pi.single k 1)) e))
    (a ∘ .inl) (q := q) (by positivity)
  have root {φ : B →ₐ[Qbar] Qbar} (h : ∀ i, φ (u i) = t i) :
      (minpoly (MvPolynomial (ι ⊕ σ) Qbar) θ).eval₂ (at_ (Sum.elim l t)) (∑ k, l k * φ (x k)) = 0 := by
    let f := MvPolynomial.eval₂Hom (φ : B →+* Qbar) fun k => (l k : Qbar)
    have e : at_ (Sum.elim l t) = f.comp F := MvPolynomial.ringHom_ext (by simp [F, f]) (by simp [F, f, h])
    have e' : ∑ k, l k * φ (x k) = f θ := by simp [f, θ]
    rw [e, e', ← hom_eval₂]
    exact (congrArg f (minpoly.aeval _ θ)).trans f.map_zero
  obtain ⟨τ, m, e⟩ := H (Sum.elim l t) (Sum.forall.2 ⟨hl, ht⟩) _ _ (root hφ) (root hψ)
  refine ⟨τ, m, funext_iff.1 (by_contra fun ne => sep ⟨fun k => τ (φ (x k)), fun k => ?_, ne⟩ ?_)⟩
  · exact mem_rootSet.2 ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral _), by rw [aeval_algHom_apply, minpoly.aeval, map_zero]⟩
  · simpa [mul_sub, sub_eq_zero] using e

end ShtukaTheory.Abelian.Reference.Approx
