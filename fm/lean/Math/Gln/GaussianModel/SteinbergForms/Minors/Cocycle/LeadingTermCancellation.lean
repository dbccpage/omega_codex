import Gln.GaussianModel.SteinbergForms.Minors.Cocycle.DividedDifference

noncomputable section
namespace SteinbergForms.Minors
open Finset Polynomial Mesh
open ExteriorAlgebra (ι)

variable {J T I N E : Type} [Fintype T] [AddCommGroup E] [Module ℝ E]

namespace Node
variable (M : Mesh J T) (o : Pos J T) (u : I → Bool → Pos J T → ℝ) (du : I → Bool → E) (Q : I → Pos J T → ℝ[X])

abbrev family (p : Pos J T) (c : I) : Node E := ⟨(u c · p), du c, Q c p⟩

def Weight (a : ℤ) (q : Pos J T → ℝ[X]) : Prop :=
  ∀ s (l : List I), (fun p => value (q p) s (l.map (family u du Q p))) ∈ M.polyAt _ o (a + 1 - s.toNat - l.length)

variable {M o u du Q} {a b : ℤ} {q r : Pos J T → ℝ[X]} {f : Pos J T → ℝ} {L K : N → Pos J T → ℝ}

theorem const_mul_mem (ω : ExteriorAlgebra ℝ E) {f} (h : f ∈ M.polyAt _ o a) : (fun p => ω * f p) ∈ M.polyAt _ o a := by
  simpa using polyAt_map₂ (.mul ℝ _) (poly_le (const_mem ω)) h

theorem Weight.smul (h : Weight M o u du Q a q) (k : f ∈ M.polyAt ℝ o 0) : Weight M o u du Q a fun p => f p • q p := fun s l => by
  simpa using polyAt_map₂ (.lsmul ℝ _) k (h s l)

variable (lin : ∀ c s, u c s ∈ M.linear)
include lin

theorem Weight.mul (h : Weight M o u du Q a q) (k : f ∈ M.linear) : Weight M o u du Q (a + 1) fun p => (X - C (f p)) * q p := by
  rintro s (_ | ⟨c, l⟩)
  · simp [← Pi.zero_def]
  simp only [value_cons]
  refine add_mem (add_mem (polyAt_mono (polyAt_map₂ (.lsmul ℝ _) (poly_le (linear_mem (sub_mem (lin c s) k))) (h s (c :: l))))
    (polyAt_mono (const_mul_mem _ (h s l)) (by simp; omega))) (Submodule.smul_mem _ _ (polyAt_mono (h false (c :: l)) (by cases s <;> simp)))

theorem weight_prod (h : ∀ i, L i ∈ M.linear) (S : Finset N) : Weight M o u du Q #S fun p => ∏ i ∈ S, (X - C (L i p)) := by
  induction S using Finset.cons_induction with
  | empty =>
    intro s l; simp only [prod_empty, value_one, List.length_map]; split
    exacts [polyAt_mono (poly_le (const_mem _)) (by simp [*]), zero_mem _]
  | cons i S _ k => simpa using k.mul lin (h i)

theorem weight_sub (h : ∀ i, L i ∈ M.linear) (k : ∀ i, K i ∈ M.linear) (e : ∀ i, K i - L i ∈ M.polyAt ℝ o 0) (S : Finset N) :
    Weight M o u du Q (#S - 1) fun p => ∏ i ∈ S, (X - C (L i p)) - ∏ i ∈ S, (X - C (K i p)) := by
  induction S using Finset.cons_induction with
  | empty => simp [Weight, ← Pi.zero_def]
  | cons i S _ w =>
    have w := w.mul lin (h i)
    rw [sub_add_cancel] at w
    intro s l
    convert add_mem (w s l) ((weight_prod (Q := Q) lin k S).smul (e i) s l) using 2 with p
    · simp
    · refine .trans ?_ congr($(map_add value ..) s _)
      refine congrArg (value · s _) ?_
      simp [smul_eq_C_mul]; ring

theorem far_mem (h : ∀ i, L i ∈ M.linear) {one : E} {root : I → Bool → N} (near : ∀ c s, u c s - L (root c s) ∈ M.polyAt ℝ o 0)
    (same : ∀ c d s, root d s = root c s → ∃ r : ℝ, du d s - du c s = r • one) (apart : ∀ c d, root d false ≠ root c true)
    (s) (S : Finset N) (all : ∀ c, ∀ t ≤ s, root c t ∈ S) {ω} (z : ω * ι ℝ one = 0) (l : List I) :
    (fun p => ω * value (∏ i ∈ S, (X - C (L i p))) s (l.map (family u du Q p))) ∈ M.polyAt _ o (#S - s.toNat - l.length) := by
  classical
  induction s using WellFoundedLT.induction generalizing S ω l with | _ s low => ?_
  obtain _ | ⟨c, l⟩ := l
  · simp [← Pi.zero_def]
  have a := all c s le_rfl
  have b : ∀ d ∈ l, root d s ∉ S → ω * ι ℝ (du d s - du c s) = 0 := by simp [all]
  replace all (c t) (l : t < s) := all c t l.le
  generalize e : l.length = n
  induction n using Nat.strong_induction_on generalizing l c S ω with | _ n ih => ?_
  have card := card_erase_add_one a
  replace all (d t) (l : t < s) : root d t ∈ S.erase (root c s) := mem_erase.2 ⟨by obtain ⟨rfl, rfl⟩ := Bool.lt_iff.1 l; apply apart, all d t l⟩
  replace b (d) (m : d ∈ l) (n : root d s ∉ S.erase (root c s)) : ω * ι ℝ (du d s - du c s) = 0 := by
    by_cases e : root d s = root c s
    · obtain ⟨r, e⟩ := same c d s e; simp [e, z]
    · exact b d m (by simpa [e] using n)
  simp only [← mul_prod_erase S _ a, value_cons, mul_add, mul_smul_comm, ← mul_assoc]
  refine add_mem (add_mem (polyAt_mono (polyAt_map₂ (.lsmul ℝ _) (near c s) (const_mul_mem ω (weight_prod lin h (S.erase (root c s)) s (c :: l))))) ?_) ?_
  · obtain _ | ⟨d, l⟩ := l
    · simp [← Pi.zero_def]
    by_cases m : root d s ∈ S.erase (root c s)
    swap; · simp only [List.headD_cons, b d (by simp) m, zero_mul]; exact zero_mem _
    have anti (x y : E) (h : ω * ι ℝ y = 0) : ω * ι ℝ x * ι ℝ y = 0 := by
      rw [mul_assoc, eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap x y), mul_neg, ← mul_assoc, h]; simp
    refine polyAt_mono (ih l.length (by simp [← e]) _ (anti _ _ z) d l m (fun f k n => ?_) all rfl) (by simp only [List.length_cons]; omega)
    rw [← sub_sub_sub_cancel_right (du f s) _ (du c s), map_sub _ (_ - _), mul_sub, anti _ _ (b f (by simp [k]) n)]
    simp [mul_assoc, -map_sub]
  · cases s
    · simp [← Pi.zero_def]
    exact Submodule.smul_mem _ _ (polyAt_mono (low false (by simp) _ (fun c t l => all c t (l.trans_lt (by simp))) z (c :: l)) (by simp; omega))

end Node

variable (J T) in
@[simps] def affineOne : affine J T := ⟨1, Submodule.subset_span ⟨none, by ext; simp [Pos.cone]⟩⟩

open Node in
theorem formula_poly [Finite I] [Fintype N] {M : Mesh J T} {u : I → Bool → Pos J T → ℝ} {du : I → Bool → affine J T} {L : I → N → Pos J T → ℝ}
    {f : I → ℝ} (lin : ∀ c s, u c s ∈ M.linear) (h : ∀ c i, L c i ∈ M.linear) (diff : ∀ c d s, u d s - u c s = (du d s - du c s).1)
    (same : ∀ c d p, ∃ π : Equiv.Perm N, ∀ i, ∃ n : ℤ, n = L c i p - L d (π i) p)
    (far : (∀ c, f c = 1) ∨ (∀ c d s p, ∃ i, ∃ n : ℤ, n = u c s p - L d i p) ∧
      ∀ c d, u c true - u d false ∈ affine J T ∧ ∃ p, ∀ n : ℤ, n ≠ u c true p - u d false p) (l : List I) :
    (fun p => formula (affineOne J T) (l.map (family u du (fun c p => f c • ∏ i, (X - C (L c i p))) p))) ∈ M.poly _ (Fintype.card N - l.length) := by
  obtain _ | ⟨c, l⟩ := l
  · exact zero_mem _
  refine poly_of_local fun p => ?_
  let φ : I × Bool ⊕ I × N → _ := Sum.elim u.uncurry L.uncurry
  have mem : ∀ x, φ x ∈ M.linear := by simp [φ, lin, h]
  obtain ⟨o, near, gen⟩ := exists_generic (M := M) (Set.finite_range fun x : _ × _ => φ x.1 - φ x.2) (Set.range_subset_iff.2 fun _ => sub_mem (mem _) (mem _)) p
  replace gen (x y) := gen (φ x - φ y) ⟨(x, y), rfl⟩
  have const (x y) (n : ∃ n : ℤ, n = φ x o - φ y o) : φ x - φ y ∈ M.polyAt ℝ o 0 := ⟨_, const_mem _, fun q k => gen x y n q (.inl k)⟩
  refine Exists.imp (fun _ => .imp_right fun e q n => e q (near.trans n)) (?_ : _ ∈ M.polyAt _ o _)
  let Q (c p) : ℝ[X] := f c • ∏ i, (X - C (L c i p))
  simp only [formula_cons]
  refine add_mem (polyAt_mono ((weight_prod (Q := Q) lin (h c) univ).smul (poly_le (const_mem (f c))) true (c :: l)) (by simp)) ?_
  generalize l.headD c = d
  obtain e | ⟨root, apart⟩ := far
  · obtain ⟨π, k⟩ := same c d o
    refine const_mul_mem _ ?_
    convert polyAt_mono (weight_sub (du := du) (Q := Q) lin (fun i => h d (π i)) (h c) (fun i => const (.inr (c, i)) (.inr (d, π i)) (k i)) univ true l) ?_ using 3 with p
    · beta_reduce; rw [e, e, one_smul, one_smul, Equiv.prod_comp π fun i => X - C (L d i p)]
    · simp; omega
  have k (d) : (fun p => ι ℝ (affineOne J T) * value (∏ i, (X - C (L d i p))) true (l.map (family u du Q p))) ∈
      M.polyAt _ o (Fintype.card N - (c :: l).length) := by
    choose i n e using fun c s => root c d s o
    have k {a b s t} (q : i a s = i b t) : ∃ n : ℤ, n = u a s o - u b t o := ⟨n a s - n b t, by simp [e, q]⟩
    refine polyAt_mono (far_mem lin (h d) (root := i) (fun c s => const (.inl (c, s)) (.inr (d, _)) ⟨_, e c s⟩) (fun a b s q => ?_) (fun a b q => ?_)
      true univ (by simp) (ExteriorAlgebra.ι_sq_zero _) l) (by simp; omega)
    · refine ⟨u b s o - u a s o, Subtype.ext (funext fun p => ?_)⟩
      rw [← diff]; exact (gen (.inl (b, s)) (.inl (a, s)) (k q) p (.inr (by simp [φ, diff, sub_mem]))).trans (mul_one _).symm
    · obtain ⟨m, p, n⟩ := apart a b
      obtain ⟨z, e⟩ := k q.symm
      exact n z (e.trans (gen (.inl (a, true)) (.inl (b, false)) ⟨z, e⟩ p (.inr m)).symm)
  simpa [mul_sub] using! sub_mem (Submodule.smul_mem _ (f d) (k d)) (Submodule.smul_mem _ (f c) (k c))

end SteinbergForms.Minors
