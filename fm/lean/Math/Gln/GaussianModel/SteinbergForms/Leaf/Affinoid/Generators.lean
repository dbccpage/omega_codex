import Gln.GaussianModel.SteinbergForms.Leaf.Affinoid.AlgebraicLevels
import Gln.GaussianModel.SteinbergForms.Leaf.Affinoid.MaximumPrinciple

noncomputable section

namespace SteinbergForms.Leaf

open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl Coef)
open Filter
open scoped NNReal Topology
open MvPolynomial (aeval)
open Rigid

attribute [local irreducible] spectralNorm

variable [SteinbergRankThree.Datum] {n : ℕ} {s : Stage} {Y V : Set (Pt n)} {ι κ : Type} {f : Pt n → Cl} {g : ι → Pt n → Cl} {t : κ → Pt n → Cl} {c : ℝ≥0}
  {A : Subalgebra s.1.int (Pt n → Cl)}

variable (s Y t) in
structure Stage.Spans : Prop where
  analytic (j) : s.Analytic Y (t j)
  le (j) : ∀ z ∈ Y, ‖t j z‖₊ ≤ 1
  dense : ∃ c > (0 : ℝ≥0), ∀ f, s.Analytic Y f → (∀ z ∈ Y, ‖f z‖₊ ≤ c) → ∀ ε > (0 : ℝ≥0), ∃ F : MvPolynomial κ s.1.int, ∀ z ∈ Y, ‖f z - aeval (t · z) F‖₊ ≤ ε

namespace Stage

theorem Analytic.near_iff (a : s.Analytic Y f) : f ∈ near Y (Algebra.adjoin s.1.int (.range t)) ↔
    ∀ ε > (0 : ℝ≥0), ∃ F : MvPolynomial κ s.1.int, ∀ z ∈ Y, ‖f z - aeval (t · z) F‖₊ ≤ ε :=
  (and_iff_right a.mem.1).trans (by simp only [mem_adjoin_range, exists_exists_eq_and])

theorem Model.spans (h : s.Model Y (Algebra.adjoin _ (.range t))) : s.Spans Y t :=
  ⟨fun j => mem_ring.1 (h.le_ring (Algebra.subset_adjoin ⟨j, rfl⟩)), fun j => h.le (Algebra.subset_adjoin ⟨j, rfl⟩),
    h.dense.imp fun _ => .imp_right fun k f a l => a.near_iff.1 (k f (h.mem.2 a) l)⟩

namespace Spans

theorem sep_of_model [Finite ι] (k : s.Spans Y t) (h : s.Model Y A) (a : s.Analytic Y f) (b : ∀ i, s.Analytic Y (g i)) (p : 0 < c)
    (l : ∀ z ∈ Y, c ≤ ‖f z‖₊ ∨ ∃ i, c ≤ ‖g i z‖₊) (v : V = {z ∈ Y | ∀ i, ‖g i z‖₊ ≤ ‖f z‖₊}) : s.Spans V (Sum.elim (g · / f) t) := by
  obtain ⟨B, M, r, L⟩ := h.sep a b p l v
  have u : V ⊆ Y := fun _ m => (v.le m).1
  obtain ⟨⟨c, p, x⟩, d, q, y⟩ := And.intro k.dense M.dense
  obtain ⟨N, o⟩ := NNReal.exists_pow_lt_of_lt_one p inv_ell_lt
  let C := near V (Algebra.adjoin s.1.int (.range (Sum.elim (g · / f) t)))
  have H : (join A (.range (g · / f))).toSubmodule ≤ C.toSubmodule.comap (.mulLeft _ (ℓ ^ N : Pt n → Cl)) := by
    rw [Rigid.join, ← Subalgebra.mul_toSubmodule]; refine Submodule.mul_le.2 fun a i b j => ?_
    have e := mem_ring.1 (mul_mem (ell_pow_mem N) (h.le_ring i))
    refine (mul_assoc ..).subst (motive := (· ∈ C)) (C.mul_mem (near_subset u (near_mono (Algebra.adjoin_mono (by simp)) (e.near_iff.2 (x _ e fun z m => ?_)))) ?_)
    · simpa using mul_le_mul' o.le (h.le i z m)
    · exact Algebra.adjoin_le (S := C) (Set.range_subset_iff.2 fun i => mem_near (Algebra.subset_adjoin ⟨.inl i, rfl⟩) (r i).mem.1) j
  refine ⟨Sum.rec r fun j => (k.1 j).subset u, Sum.rec (fun i z m => (nnnorm_div ..).trans_le (div_le_one_of_le₀ ((v.le m).2 i) zero_le)) fun j z m => k.2 j z (u m),
    _, mul_pos (pow_pos inv_ell_pos N) q, fun e a l => a.near_iff.1 (of_near fun ε p => ?_)⟩
  obtain ⟨b, i, l⟩ := (near_le L (y _ (mul_mem (pow_mem (const_hull (c := (ℓ : Cl)⁻¹) (by simp)) N) (M.mem.2 a)) fun z m => by
    simpa [le_inv_mul_iff₀ (pow_pos ell_pos N)] using l z m)).2 ε p
  refine ⟨ℓ ^ N * b, H i, fun z m => ?_⟩
  simpa [mul_sub] using nnnorm_mul_le_of_le (a₁ := (ℓ ^ N : Cl)) (by simpa using pow_le_one' inv_ell_lt.le N : _ ≤ (1 : ℝ≥0)) (l z m)

def hom (k : s.Spans Y t) : MvPolynomial κ s.1.int →+* ball (𝓟 Y) :=
  (aeval t).toRingHom.codRestrict _ fun F => Algebra.adjoin_le (S := integralFunctions₃ s.1 Y) (Set.range_subset_iff.2 k.le) ((Algebra.adjoin_range_eq_range_aeval ..).ge ⟨F, rfl⟩)

theorem integral [Finite κ] (k : s.Spans Y t) (a : s.Analytic Y f) (l : ∀ z ∈ Y, ‖f z‖₊ ≤ 1) : ((red _).comp k.hom).IsIntegralElem (red _ ⟨f, l⟩) := by
  obtain ⟨c, p, d⟩ := k.dense
  obtain ⟨N, o⟩ := NNReal.exists_pow_lt_of_lt_one p inv_ell_lt
  have p := pow_pos inv_ell_pos N
  choose F e using fun j => d _ (mem_ring.1 (mul_mem (ell_pow_mem N) (a.pow j).mem)) (fun z m => by simpa using mul_le_mul' o.le (pow_le_one' (l z m) j)) _ (half_pos p)
  obtain ⟨T, H⟩ := SteinbergRankThree.Half.Rees.exists_finset inferInstance fun j (_ : Unit) => F j
  obtain ⟨j, J⟩ := T.exists_nat_subset_range
  obtain ⟨G, E⟩ := H j
  refine ⟨Polynomial.X ^ j - ∑ i ∈ T, Polynomial.C (G i) * Polynomial.X ^ i, Polynomial.monic_X_pow_sub (Polynomial.mem_degreeLT.1 (sum_mem fun i m => Polynomial.mem_degreeLT.2 <|
    (Polynomial.degree_C_mul_X_pow_le ..).trans_lt (by simpa using J m))), (red_eval₂ ..).2 fun z m => ?_⟩
  refine (mul_lt_iff_lt_one_right p).1 (lt_of_le_of_lt ?_ (half_lt_self p))
  convert sub_le (e j z m) (IsUltrametricDist.nnnorm_sum_le_of_forall_le (s := T) fun i _ => (nnnorm_mul_le_of_le ((k.hom (G i)).2 m) (e i z m)).trans_eq (one_mul _)) using 1
  rw [← SteinbergRankThree.Half.nnnorm_ell, ← nnnorm_pow, ← nnnorm_mul]; congr 1
  have this (F) : (k.hom F).1 z = aeval (t · z) F := aeval_apply ..
  simp [E (), this, Polynomial.eval₂_finsetSum, mul_sub, Finset.mul_sum, mul_left_comm]

theorem isOver [Finite κ] (k : s.Spans Y t) (a : s.Analytic Y f) (l : ∀ z ∈ Y, ‖f z‖₊ ≤ 1) : Over Y (.range t) f :=
  .of_integral (integral_trans (k.integral a l) fun F => Over.integral <| Algebra.adjoin_le (S := Over.alg Y (.range t) s.1)
    (Set.range_subset_iff.2 fun j => Over.of_mem ⟨j, rfl⟩ (k.le j)) ((Algebra.adjoin_range_eq_range_aeval ..).ge ⟨F, rfl⟩))

end Spans

end Stage

variable [NeZero n]

theorem Bounded.exists_spans (h : Bounded Y) : ∃ W, Affinoid W ∧ Y ⊆ W ∧
    ∀ᶠ s : Stage in atTop, ∃ (κ : Type) (_ : Finite κ) (t : κ → _), s.Spans W t ∧ ∀ j, ∀ z ∈ Y, ‖t j z‖₊ < 1 := by
  obtain ⟨s, d, a, T, b, B, l⟩ := h.exists_strict
  have u (z m) := And.intro (l z m).1.le fun g i => ((l z m).2 g i).le
  refine ⟨_, ⟨B, s, d, a, T, b, rfl⟩, u, (eventually_ge_atTop s).mono fun s o => ?_⟩
  obtain ⟨W, w, κ, _, t, M, k⟩ := B.inside.exists_model s
  refine ⟨_, inferInstance, _, M.spans.sep_of_model M (g := fun i : Option T => i.elim 1 (↑)) (.mono (.of_polys a) o)
    (Option.rec (.const (one_mem _)) fun i => .mono (.of_polys (b _ i.2)) o) one_pos (fun _ _ => .inr ⟨none, by simp⟩)
    (Set.ext fun z => (and_iff_right_of_imp (@w z)).symm.trans (and_congr_right' (by simp [Option.forall]))), Sum.rec (fun i z m => ?_) fun j z m => (k j).2 z (u z m)⟩
  refine (nnnorm_div ..).trans_lt ((div_lt_one (one_pos.trans (l z m).1)).2 ?_)
  cases i; exacts [by simpa using (l z m).1, (l z m).2 _ (Subtype.prop _)]

theorem Stage.Spans.sep [Finite ι] (k : s.Spans Y t) (h : s.Affinoid Y) (a : s.Analytic Y f) (b : ∀ i, s.Analytic Y (g i)) (p : 0 < c)
    (l : ∀ z ∈ Y, c ≤ ‖f z‖₊ ∨ ∃ i, c ≤ ‖g i z‖₊) : s.Spans {z ∈ Y | ∀ i, ‖g i z‖₊ ≤ ‖f z‖₊} (Sum.elim (g · / f) t) :=
  let ⟨_, M⟩ := h.exists_model; k.sep_of_model M a b p l rfl

namespace Stage.Affinoid

variable (h : s.Affinoid Y)
include h

theorem exists_spans : ∃ (κ : Type) (_ : Finite κ) (t : κ → _), s.Spans Y t := by
  obtain ⟨A, M⟩ := h.exists_model
  obtain ⟨t, rfl⟩ := M.fg
  exact ⟨t, inferInstance, (↑), Model.spans (by simpa using M)⟩

theorem exists_normal : ∃ A, s.Model Y A ∧ ∀ f ∈ s.sec Y 1, f ∈ near Y A :=
  let ⟨_, M⟩ := h.exists_model
  M.exists_normal.imp fun _ ⟨k, a, b, d⟩ => ⟨M.of_le k le_rfl a (b.trans (M.frac_le.trans (hull_le M.le_ring))), fun f m => d f (M.mem.2 m.1) m.2⟩

theorem exists_point [Finite κ] (k : s.Spans Y t) {𝔪 : Ideal (MvPolynomial κ s.1.int)} (m : 𝔪.IsMaximal) (l : ∀ F, (∀ z ∈ Y, ‖aeval (t · z) F‖₊ < 1) → F ∈ 𝔪) :
    ∃ z ∈ Y, ∀ F ∈ 𝔪, ‖aeval (t · z) F‖₊ < 1 := by
  obtain ⟨A, M, d⟩ := h.exists_normal
  let := ((red _).comp k.hom).toAlgebra
  let C := integralClosure (MvPolynomial κ s.1.int) (Res (𝓟 Y))
  have E (F z) : (k.hom F).1 z = aeval (t · z) F := aeval_apply ..
  obtain ⟨Q, q, rfl⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := C) 𝔪 fun F e => l F fun z m => E F z ▸ (red_eq_zero (f := k.hom F)).1 (congrArg Subtype.val e) m
  let φ : A →+* C := (M.res (mem_principal_self Y)).codRestrict _ fun a => k.integral (mem_ring.1 (M.le_ring a.2)) (M.le a.2)
  refine (M.exists_point (J := Q.comap φ) (fun a e => Ideal.ker_le_comap _ (Subtype.ext e)) (Q.comap_ne_top φ q.ne_top)).imp fun z ⟨m, H⟩ => ⟨m, fun F i => ?_⟩
  obtain ⟨a, j, b⟩ := (d (k.hom F).1 ⟨mem_ring.1 (Algebra.adjoin_le (Set.range_subset_iff.2 fun j => (k.1 j).mem)
    ((Algebra.adjoin_range_eq_range_aeval ..).ge ⟨F, rfl⟩)), (k.hom F).2⟩).2 _ inv_ell_pos
  have b (z m) := (b z m).trans_lt inv_ell_lt
  have e : algebraMap _ C F = φ ⟨a, j⟩ := Subtype.ext (red_eq.2 b)
  exact E F z ▸ (lt_iff (b z m)).2 (H ⟨a, j⟩ (Ideal.mem_comap.2 (e ▸ i)))

theorem exists_max (k : s.Analytic Y f) (p : Y.Nonempty) : ∃ y ∈ Y, ∀ z ∈ Y, ‖f z‖₊ ≤ ‖f y‖₊ := let ⟨_, M⟩ := h.exists_model; M.exists_max (M.mem.2 k) p

theorem exists_one [Fintype ι] (k : ∀ i, s.Analytic Y (g i)) (p : 0 < c) (l : ∀ z ∈ Y, ∃ i, c ≤ ‖g i z‖₊) :
    ∃ u : ι → Pt n → Cl, (∀ i, s.Analytic Y (u i)) ∧ ∀ z ∈ Y, ∑ i, u i z * g i z = 1 := by
  obtain ⟨_, M⟩ := h.exists_model
  simpa only [M.mem] using M.exists_one (fun i => M.mem.2 (k i)) p l

end Stage.Affinoid

theorem Affinoid.exists_max (h : Affinoid Y) (k : Analytic Y f) (p : Y.Nonempty) : ∃ y ∈ Y, ∀ z ∈ Y, ‖f z‖₊ ≤ ‖f y‖₊ :=
  let ⟨_, h, a⟩ := (h.eventually.and k.eventually).exists; h.exists_max a p

theorem Affinoid.exists_lt (h : Affinoid Y) (k : Analytic Y f) (l : ∀ z ∈ Y, ‖f z‖₊ < 1) : ∃ q < 1, ∀ z ∈ Y, ‖f z‖₊ ≤ q :=
  Y.eq_empty_or_nonempty.elim (fun e => ⟨0, by simp [e]⟩) fun p => let ⟨y, m, b⟩ := h.exists_max k p; ⟨_, l y m, b⟩

end SteinbergForms.Leaf
