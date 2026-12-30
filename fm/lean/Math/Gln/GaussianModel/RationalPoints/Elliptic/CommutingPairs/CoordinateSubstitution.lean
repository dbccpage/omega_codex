import Gln.GaussianModel.RationalPoints.Elliptic.Algebra.Forms

noncomputable section
namespace GaussianFoundations.Points
open Variety Filter Function

structure Coords (σ A : Type) [CommRing A] where
  (s t y : σ → A)
  eq (j) : y j ^ 2 = s j * t j ^ 3 - s j ^ 3 * t j
  coprime (j) : IsCoprime (s j) (t j)

namespace Coords
variable {k : Type} [Field k] [Ground k] {σ X A : Type} [Variety k X] [CommRing A] [Algebra k A]

private def Cone (z : Fin 3 → A) : Prop := z 2 ^ 2 = z 0 * z 1 ^ 3 - z 0 ^ 3 * z 1

section
open Polynomial hiding X

private theorem zero_of_roots {p : A[X]} (h : ∀ᶠ a : k in cofinite, p.eval (algebraMap k A a) = 0) : p = 0 := by
  ext n
  refine (Module.forall_dual_apply_eq_zero_iff k _).1 fun g => ?_
  have : p.sum (fun n a => monomial n (g a)) = 0 := eq_zero_of_infinite_isRoot _ <| frequently_cofinite_iff_infinite.1 <| h.frequently.mono fun a e => by
    rw [IsRoot, ← g.map_zero, ← e, eval_eq_sum (p := p)]
    simp only [Polynomial.sum, eval_finsetSum, eval_monomial, map_sum, ← map_pow, mul_comm (p.coeff _), ← Algebra.smul_def, map_smul]
    simp [mul_comm]
  by_cases z : p.coeff n = 0
  · simp [z]
  · simpa [Polynomial.sum, coeff_monomial, z] using congr(coeff $this n)

private theorem zero_of_roots₂ {P : A[X][X]} (h : ∀ s t : k, s * t ^ 3 - s ^ 3 * t ≠ 0 → P.evalEval (algebraMap k A s) (algebraMap k A t) = 0) : P = 0 := by
  refine Polynomial.ext fun n => zero_of_roots (k := k) ((eventually_cofinite_ne 0).mono fun s z => ?_)
  have : P.map (evalRingHom (algebraMap k A s)) = 0 := zero_of_roots (k := k) <| by
    filter_upwards [eventually_cofinite_ne 0, eventually_cofinite_ne s, eventually_cofinite_ne (-s)] with t a b c
    rw [map_evalRingHom_eval, h]; grind
  simpa using congr(coeff $this n)

private theorem zero_on_cone (F : MvPolynomial (Fin 3) A) (h : ∀ z : Fin 3 → k, Cone z → z 0 ≠ 0 → F.eval (algebraMap k A ∘ z) = 0)
    {z : Fin 3 → A} (c : Cone z) : F.eval z = 0 := by
  obtain ⟨P, Q, e⟩ : ∃ P Q : A[X][X], ∀ z, Cone z → F.eval z = P.evalEval (z 0) (z 1) + z 2 * Q.evalEval (z 0) (z 1) := by
    clear h
    induction F using MvPolynomial.induction_on with
    | C a => exact ⟨C (C a), 0, by simp⟩
    | add F G h h' =>
      obtain ⟨⟨P, Q, e⟩, P', Q', e'⟩ := And.intro h h'
      exact ⟨P + P', Q + Q', fun z c => by simp [e z c, e' z c]; ring⟩
    | mul_X F a h =>
      obtain ⟨P, Q, e⟩ := h
      fin_cases a
      · exact ⟨P * C .X, Q * C .X, fun z c => by simp [e z c, evalEval]; ring⟩
      · exact ⟨P * .X, Q * .X, fun z c => by simp [e z c, evalEval]; ring⟩
      · exact ⟨Q * (C .X * .X ^ 3 - C .X ^ 3 * .X), P, fun z c => by simp [e z c, evalEval]; grind [Cone]⟩
  have key (s t : k) (n : s * t ^ 3 - s ^ 3 * t ≠ 0) :
      P.evalEval (algebraMap k A s) (algebraMap k A t) = 0 ∧ Q.evalEval (algebraMap k A s) (algebraMap k A t) = 0 := by
    obtain ⟨y, r⟩ := IsAlgClosed.exists_pow_nat_eq (s * t ^ 3 - s ^ 3 * t) two_pos
    have v (y) (r : y ^ 2 = s * t ^ 3 - s ^ 3 * t) :
        P.evalEval (algebraMap k A s) (algebraMap k A t) + y • Q.evalEval (algebraMap k A s) (algebraMap k A t) = 0 := by
      rw [← h ![s, t, y] r (by simp; grind), e _ (by simpa [Cone] using congr(algebraMap k A $r)), Algebra.smul_def]; rfl
    have q : (2 * y) • Q.evalEval (algebraMap k A s) (algebraMap k A t) = 0 := by
      linear_combination (norm := module) v y r - v (-y) (by simpa using r)
    have q := (smul_eq_zero.1 q).resolve_left (mul_ne_zero Ground.two_ne (by grind))
    exact ⟨by simpa [q] using v y r, q⟩
  simp [e z c, zero_of_roots₂ fun s t n => (key s t n).1, zero_of_roots₂ fun s t n => (key s t n).2]

end

open MvPolynomial (aeval)

private theorem zero_on_cones [Finite σ] (F : MvPolynomial (σ × Fin 3) k) (h : ∀ z : σ → Fin 3 → k, (∀ j, Cone (z j) ∧ z j 0 ≠ 0) → aeval (uncurry z) F = 0)
    (z : σ → Fin 3 → A) (c : ∀ j, Cone (z j)) : aeval (uncurry z) F = 0 := by
  classical
  have := Fintype.ofFinite σ
  suffices ∀ T : Finset σ, (∀ j ∉ T, ∃ w : Fin 3 → k, (Cone w ∧ w 0 ≠ 0) ∧ z j = algebraMap k A ∘ w) → aeval (uncurry z) F = 0 from this .univ (by simp)
  intro T
  induction T using Finset.induction generalizing z with
  | empty =>
    intro o
    choose w a b using fun j => o j (by simp)
    rw [show uncurry z = algebraMap k A ∘ uncurry w from funext fun i => congrFun (b i.1) i.2, MvPolynomial.aeval_algebraMap_apply, h w a, map_zero]
  | insert j T _ ih =>
    intro o
    let G : MvPolynomial (Fin 3) A := aeval (fun i : σ × Fin 3 => if i.1 = j then .X i.2 else .C (z i.1 i.2)) F
    have e w : G.eval w = aeval (uncurry (update z j w)) F := by
      refine (MvPolynomial.comp_aeval_apply (φ := (aeval w).restrictScalars k) _ F).trans ?_
      congr 2; ext ⟨l, a⟩; by_cases e : l = j <;> simp [e]
    rw [← update_eq_self j z, ← e]
    refine zero_on_cone (k := k) G (fun w a b => (e _).trans (ih _ (fun l => ?_) fun l m => ?_)) (c j) <;> obtain rfl | n := eq_or_ne l j
    · simpa [Cone] using congr(algebraMap k A $a)
    · simp [n, c]
    · exact ⟨w, ⟨a, b⟩, by simp⟩
    · simpa [n] using o l (by simp [n, m])

variable (c : Coords (Idx X) A) {d e : Idx X →₀ ℕ} {f g : X → k}

def st (j : Idx X) : Fin 2 → A := ![c.s j, c.t j]

theorem exists_ev : ∃ ev : (Idx X →₀ ℕ) → (X → k) →ₗ[k] A, (∀ a, ev 0 (fun _ => a) = algebraMap k A a) ∧
    (∀ j a, ev (.single j 1) (fun p => pen (proj p j) a) = c.st j a) ∧ (∀ j, ev (.single j 2) (fun p => coord (proj p j) 3) = c.y j) ∧
    ∀ {d e f g}, IsForm d f → IsForm e g → ev (d + e) (fun p => f p * g p) = ev d f * ev e g := by
  let R (d : Idx X →₀ ℕ) : Submodule k ((X → k) × A) :=
    { carrier := {f | ∃ F : MvPolynomial (Idx X × Fin 3) k, aeval (uncurry fun j => ![c.s j, c.t j, c.y j]) F = f.2 ∧ ∀ (p : X) (l : Idx X → k),
        aeval (uncurry fun j => ![l j * pen (proj p j) 0, l j * pen (proj p j) 1, l j ^ 2 * coord (proj p j) 3]) F = d.prod (l · ^ ·) * f.1 p}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun ⟨F, a, b⟩ ⟨G, a', b'⟩ => ⟨F + G, by simp [a, a'], fun p l => by simp only [map_add, b, b']; simp [mul_add]⟩
      smul_mem' := fun r _ ⟨F, a, b⟩ => ⟨r • F, by simp [a], fun p l => by simp only [map_smul, b]; simp [mul_left_comm]⟩ }
  have fn d (f) (h : f ∈ R d) (z : f.1 = 0) : f.2 = 0 := by
    obtain ⟨F, a, b⟩ := h
    refine a ▸ zero_on_cones F (fun w h => ?_) _ c.eq
    have q j : (w j 2 / w j 0 ^ 2) ^ 2 = (w j 1 / w j 0) ^ 3 - w j 1 / w j 0 := by
      obtain ⟨e : _ = _, n⟩ := h j
      field_simp; linear_combination e
    convert b (proj.symm fun j => .mk _ _ (q j)) (w · 0) using 4
    · ext j a
      have := (h j).2
      rw [Equiv.apply_symm_apply]
      fin_cases a <;> simp [M.mk, pen, coord] <;> field_simp
    · simp [z]
  choose ev h using fun d => (R d).toLinearPMap.toFun.exists_extend
  have val {d f a} (m : (f, a) ∈ R d) : ev d f = a := by
    rw [← (R d).toLinearPMap_graph_eq (fn d), LinearPMap.mem_graph_iff] at m
    obtain ⟨f, rfl, rfl⟩ := m
    exact congr($(h d) f)
  have const a : (fun _ => a, algebraMap k A a) ∈ R 0 := ⟨.C a, by simp⟩
  have st j a : (fun p => pen (proj p j) a, c.st j a) ∈ R (.single j 1) := ⟨.X (j, a.castSucc), by fin_cases a <;> simp [st]⟩
  have y j : (fun p => coord (proj p j) 3, c.y j) ∈ R (.single j 2) := ⟨.X (j, 2), by simp⟩
  have mul {d e f g a b} : (f, a) ∈ R d → (g, b) ∈ R e → (fun p => f p * g p, a * b) ∈ R (d + e) := fun ⟨F, a, b⟩ ⟨G, a', b'⟩ =>
    ⟨F * G, by simp [a, a'], fun p l => by rw [map_mul, b, b', Finsupp.prod_add_index' (by simp) (by simp [pow_add])]; ring⟩
  have all {d f} (h : IsForm d f) : (f, ev d f) ∈ R d := by
    induction h with
    | const a => exact val (const a) ▸ const a
    | zero d => exact val (zero_mem (R d)) ▸ zero_mem (R d)
    | pen j a => exact val (st j a) ▸ st j a
    | y j => exact val (y j) ▸ y j
    | add _ _ a b => exact val (add_mem a b) ▸ add_mem a b
    | mul _ _ a b => exact val (mul a b) ▸ mul a b
  exact ⟨ev, fun a => val (const a), fun j a => val (st j a), fun j => val (y j), fun a b => val (mul (all a) (all b))⟩

def ev : (Idx X →₀ ℕ) → (X → k) →ₗ[k] A := c.exists_ev.choose

@[simp] theorem ev_const (a : k) : c.ev 0 (fun _ => a) = algebraMap k A a := c.exists_ev.choose_spec.1 a
@[simp] theorem eval_pencil_proj (j a) : c.ev (.single j 1) (fun p => pen (proj p j) a) = c.st j a := c.exists_ev.choose_spec.2.1 j a
theorem ev_mul (h : IsForm d f) (h' : IsForm e g) : c.ev (d + e) (fun p => f p * g p) = c.ev d f * c.ev e g := c.exists_ev.choose_spec.2.2.2 h h'

theorem ev_coord (j a) : c.ev (.single j 2) (fun p => coord (proj p j) a) = ![c.s j ^ 2, c.s j * c.t j, c.t j ^ 2, c.y j] a := by
  have m a b := c.ev_mul (.pen j a) (.pen j b)
  simp only [← Finsupp.single_add, eval_pencil_proj] at m
  fin_cases a
  any_goals simp [coord_eq_pencil_mul, sq, m, st]
  exact c.exists_ev.choose_spec.2.2.1 j

theorem ev_pow (h : IsForm d f) (n : ℕ) : c.ev (n • d) (fun p => f p ^ n) = c.ev d f ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp only [succ_nsmul, pow_succ, c.ev_mul (h.pow n) h, ih]

theorem ev_prod (s : Finset σ) {d : σ → Idx X →₀ ℕ} {f : σ → X → k} (h : ∀ b, IsForm (d b) (f b)) :
    c.ev (∑ b ∈ s, d b) (fun p => ∏ b ∈ s, f b p) = ∏ b ∈ s, c.ev (d b) (f b) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons b s _ ih => simp only [Finset.sum_cons, Finset.prod_cons, c.ev_mul (h b) (.prod fun b _ => h b), ih]

theorem one_mem_of_monomials [Fintype (Idx X)] {I : Ideal A} (h : ∀ a : Idx X → Fin 2, IsForm d (fun p => ∏ j, pen (proj p j) (a j) ^ d j) →
    c.ev d (fun p => ∏ j, pen (proj p j) (a j) ^ d j) ∈ I) : 1 ∈ I := by
  by_contra n
  obtain ⟨J, m, l⟩ := I.exists_le_maximal (I.ne_top_iff_one.2 n)
  have o j : ∃ a, c.st j a ∉ J := by
    obtain ⟨a, b, e⟩ := c.coprime j
    by_contra! h
    exact m.isPrime.one_notMem (e ▸ add_mem (J.mul_mem_left a (h 0)) (J.mul_mem_left b (h 1)))
  choose a n using o
  have f j := (IsForm.pen (X := X) j (a j)).pow (d j)
  have e := c.ev_prod .univ f
  simp only [c.ev_pow (.pen ..), eval_pencil_proj] at e
  simp only [Finsupp.smul_single_one, Finsupp.univ_sum_single] at e
  obtain ⟨j, -, o⟩ := Ideal.IsPrime.prod_mem_iff.1 (e ▸ l (h a (by simpa using IsForm.prod (s := .univ) fun j _ => f j)))
  exact n j (m.isPrime.mem_of_pow_mem _ o)

theorem one_mem {I : Ideal A} (h : ∀ f, IsForm d f → c.ev d f ∈ I) : 1 ∈ I :=
  have := Fintype.ofFinite (Idx X); c.one_mem_of_monomials fun _ => h _

theorem one_mem_of_charts {I : Ideal A} {N} (h : ∀ a, c.ev (uniform X N) (fun p => chart a p ^ N) ∈ I) : 1 ∈ I :=
  have := Fintype.ofFinite (Idx X); c.one_mem_of_monomials (d := uniform X N) fun a _ => by simpa [chart_eq, Finset.prod_pow] using h a

end Coords
end GaussianFoundations.Points
