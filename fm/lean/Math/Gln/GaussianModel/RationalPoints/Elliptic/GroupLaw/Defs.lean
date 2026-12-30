import Gln.GaussianModel.RationalPoints.Elliptic.Subbundles
import Gln.GaussianModel.RationalPoints.Elliptic.Algebra.Irreducibility
import Gln.GaussianModel.RationalPoints.Elliptic.GroupLaw.AdditionLaws

noncomputable section
namespace GaussianFoundations.Points

theorem exists_addLaws : ∃ A : Fin 2 → Mat ((Fin 4 × Fin 4) × Fin 4 × Fin 4) (Fin 4), ∀ (k : Type) [Field k] [Ground k] (p q : M k),
    line (p + q) = .span k (.range fun b => (A b).app fun m => coord p m.1.1 * coord p m.1.2 * (coord q m.2.1 * coord q m.2.2)) := by
  refine ⟨M.addLaw, fun k _ _ p q => ?_⟩
  obtain ⟨c, n, h⟩ := M.addLaw_eq p q
  obtain ⟨b, o⟩ := exists_pencil_eq_one (p - q)
  simp only [h, line]
  refine le_antisymm ?_ (Submodule.span_le.2 <| Set.range_subset_iff.2 fun _ => Submodule.mem_span_singleton.2 ⟨_, rfl⟩)
  rw [Submodule.span_singleton_le_iff_mem, ← Submodule.smul_mem_iff _ (pow_ne_zero 2 n)]
  exact Submodule.subset_span ⟨b, by simp [o]⟩

variable {k : Type} [Field k] [Ground k] {α β X : Type} [Variety k X] {φ ψ : X → M k}

namespace Morphism

@[fun_prop] protected theorem add (h : Morphism φ) (h' : Morphism ψ) : Morphism fun p => φ p + ψ p := by
  refine Morphism.comp (ψ := fun p : M k × M k => p.1 + p.2) (.of_line ?_) (h.prodMk h')
  obtain ⟨A, e⟩ := exists_addLaws
  refine .of_span (fun b => ?_) (fun p => e k p.1 p.2) fun _ _ => by rw [line, line, finrank_span_singleton, finrank_span_singleton] <;> simp
  have c := IsForm.coord (X := M k × M k)
  simp only [← act_toK (k := k)]
  exact .act ⟨_, fun m => ((c (Sum.inl ()) _).mul (c (Sum.inl ()) _)).mul ((c (Sum.inr ()) _).mul (c (Sum.inr ()) _))⟩ _

@[fun_prop] protected theorem turn (h : Morphism φ) : Morphism fun p => M.turn (φ p) := by
  refine Morphism.comp (ψ := M.turn) (.of_line (.span ?_ (by simp))) h
  convert (Homog.coord (X := M k) ()).act (.diagonal ![1, -1, 1, Ground.i]) using 2
  simp [M.coord_turn, funext_iff, Fin.forall_fin_succ]

@[fun_prop] protected theorem neg (h : Morphism φ) : Morphism fun p => -φ p := by simpa using h.turn.turn
@[fun_prop] protected theorem sub (h : Morphism φ) (h' : Morphism ψ) : Morphism fun p => φ p - ψ p := by simpa [sub_eq_add_neg] using h.add h'.neg

@[fun_prop] protected theorem sum (s : Finset β) {φ : β → X → M k} (h : ∀ b ∈ s, Morphism (φ b)) : Morphism fun p => ∑ b ∈ s, φ b p := by
  simpa [Finset.sum_fn] using s.sum_induction φ Morphism (fun _ _ => .add) (.const 0) h

@[fun_prop] protected theorem nsmul (h : Morphism φ) (n : ℕ) : Morphism fun p => n • φ p := by simpa using Morphism.sum (.range n) fun _ _ => h
@[fun_prop] protected theorem zsmul (h : Morphism φ) (n : ℤ) : Morphism fun p => n • φ p := by cases n <;> simp <;> fun_prop
@[fun_prop] protected theorem smul (h : Morphism φ) (a : GaussianInt) : Morphism fun p => a • φ p := (h.zsmul _).add (h.turn.zsmul _)

@[fun_prop] protected theorem row [Fintype α] (a : α → GaussianInt) : Morphism fun p : α → M k => M.row a p := by unfold M.row; fun_prop
@[fun_prop] protected theorem rows [Fintype α] [Finite β] (A : Matrix β α GaussianInt) : Morphism fun p : α → M k => M.rows A p := .pi fun _ => .row _

end Morphism

theorem Morphism.exists_chart_forms {Y : Type} [Variety k Y] {φ : X → Y} (h : Morphism φ) (p : X) :
    ∃ (a : X → k) (d : _), a p ≠ 0 ∧ ∀ c, IsForm d fun q => a q * chart c (φ q) := by
  have n (q : Y) : (chart · q) ≠ 0 := let ⟨c, e⟩ := exists_chart q; fun z => by simpa [e] using congrFun z c
  obtain ⟨N, m, u, hu, e⟩ := (h.pull (.span ⟨_, IsForm.chart⟩ n)).exists_span.exists
  choose a ha using fun b q => Submodule.mem_span_singleton.1 ((e q).ge (Submodule.subset_span ⟨b, rfl⟩))
  beta_reduce at ha
  obtain ⟨b, hb⟩ : ∃ b, a b p ≠ 0 := by
    by_contra! z
    exact n (φ p) (Submodule.span_singleton_eq_bot.1 ((e p).trans (by simp [← ha, z])))
  exact ⟨a b, _, hb, fun c => by simpa [← ha] using hu b c⟩

private def seg {n} (p : Fin n → M k) (c : Fin n → Fin 2) : k := chart c p

omit [Ground k] in
private theorem act_chart {n} (f : Matrix α (Fin n → Fin 2) k) (p : Fin n → M k) (a) : act f (seg p) a = ∑ c, f a c * ∏ j, pen (p j) (c j) := by
  rw [act_apply]; exact Finset.sum_congr rfl fun c _ => congrArg _ (finprod_eq_prod_of_fintype (α := Fin n) _)

omit [Ground k] in
private theorem sum_vec {n} (F : (Fin (n + 1) → Fin 2) → k) : ∑ c, F c = ∑ a, ∑ c, F (Matrix.vecCons a c) := by
  rw [← (Fin.consEquiv _).sum_comp, Fintype.sum_prod_type]; rfl

variable (k)

theorem parallelogram : ∃ (f : Matrix (Fin 3) (Fin 2 → Fin 2) k) (g : Matrix (Fin 3) (Fin 4 → Fin 2) k), ∀ p q : M k,
    act f (chart · ![p + q, p - q]) ≠ 0 ∧ k ∙ act f (chart · ![p + q, p - q]) = k ∙ act g (chart · ![p, p, q, q]) := by
  let f : Matrix (Fin 3) (Fin 2 → Fin 2) k := .of fun a c => M.branch a.succ (c 0) * M.branch a.succ (c 1)
  let g : Matrix (Fin 3) (Fin 4 → Fin 2) k := .of fun a c => M.graph a.succ (c 0) (c 2) * M.graph a.succ (c 1) (c 3)
  have hf (p q : M k) a : act f (seg ![p, q]) a = p.branchAt a.succ * q.branchAt a.succ := by simp [act_chart, sum_vec, f, M.branchAt]; ring
  have hg (p q : M k) a : act g (seg ![p, p, q, q]) a = p.graphAt q a.succ ^ 2 := by
    simp [act_chart, sum_vec, g, M.graphAt, Fin.prod_univ_four]; ring
  refine ⟨f, g, fun p q => ⟨fun z : act f (seg _) = 0 => ?_, (?_ : k ∙ act f (seg _) = k ∙ act g (seg _))⟩⟩
  · obtain ⟨a, h⟩ := M.exists_branchAt 0 (p + q) (p - q)
    cases a using Fin.cases with
    | zero => simp [M.branchAt, M.branch] at h
    | succ a => simpa [hf, h] using congrFun z a
  · obtain ⟨c, n, h⟩ := M.graphAt_sq p q
    exact Submodule.span_singleton_eq_span_singleton.2 ⟨.mk0 c n, by ext; simp [hf, hg, h]⟩

theorem cube : ∃ (f : Matrix (Fin 4) (Fin 3 → Fin 2) k) (g : Matrix (Fin 4) (Fin 4 → Fin 2) k), ∀ p q r : M k,
    act f (chart · ![p + q, p + r, q + r]) ≠ 0 ∧ k ∙ act f (chart · ![p + q, p + r, q + r]) = k ∙ act g (chart · ![p, q, r, p + q + r]) := by
  let f (ε : Fin 4 → Bool) : Matrix (Fin 4) (Fin 3 → Fin 2) k := .of fun a c => (bif ε a then 1 else -1) * M.branch a (c 0) * M.graph a (c 1) (c 2)
  let g : Matrix (Fin 4) (Fin 4 → Fin 2) k := .of fun a c => M.graph a (c 0) (c 1) * M.graph a (c 2) (c 3)
  have hf ε (p q r : M k) a : act (f ε) (seg ![p, q, r]) a = (bif ε a then 1 else -1) * (p.branchAt a * q.graphAt r a) := by
    simp [act_chart, sum_vec, f, M.branchAt, M.graphAt, Fin.prod_univ_three]; ring_nf
  have hg (p q r s : M k) a : act g (seg ![p, q, r, s]) a = p.graphAt q a * r.graphAt s a := by
    simp [act_chart, sum_vec, g, M.graphAt, Fin.prod_univ_four]; ring
  clear_value f g
  let φ (p : Fin 3 → M k) : Fin 3 → M k := ![p 0 + p 1, p 0 + p 2, p 1 + p 2]
  let ψ (p : Fin 3 → M k) : Fin 4 → M k := ![p 0, p 1, p 2, p 0 + p 1 + p 2]
  have mφ : Morphism φ := .pi fun a => by fin_cases a <;> simp [φ] <;> fun_prop
  have mψ : Morphism ψ := .pi fun a => by fin_cases a <;> simp [ψ] <;> fun_prop
  obtain ⟨ε, h⟩ : ∃ ε, ∀ p a b, act (f ε) (seg (φ p)) a * act g (seg (ψ p)) b - act (f ε) (seg (φ p)) b * act g (seg (ψ p)) a = 0 := by
    by_contra! h
    choose p a b h using h
    choose u d nu hu using fun ε => mφ.exists_chart_forms (p ε)
    choose v e nv hv using fun ε => mψ.exists_chart_forms (p ε)
    have hu ε a := (IsForm.const_act (hu ε) (f ε) a).congr fun q => congrFun (act_smul _ (seg (φ q)) (u ε q)) a
    have hv ε a := (IsForm.const_act (hv ε) g a).congr fun q => congrFun (act_smul _ (seg (ψ q)) (v ε q)) a
    obtain ⟨q, hq⟩ := IsForm.exists_forall_ne_zero (fun ε => ⟨_, ((hu ε (a ε)).mul (hv ε (b ε))).sub ((hu ε (b ε)).mul (hv ε (a ε)))⟩)
      fun ε => ⟨p ε, by convert mul_ne_zero (mul_ne_zero (nu ε) (nv ε)) (h ε) using 1; simp only [Pi.smul_apply, smul_eq_mul]; ring⟩
    obtain ⟨-, c, -, s⟩ := M.cube_sq (q 0) (q 1) (q 2)
    have sg {x y : k} (h : x ^ 2 = y ^ 2) : ∃ t : Bool, x = (bif t then 1 else -1) * y := by simpa [sq_eq_sq_iff_eq_or_eq_neg, or_comm] using h
    choose ε s using fun a => sg (s a)
    exact hq ε (by simp only [Pi.smul_apply, smul_eq_mul, φ, ψ, hf, hg, s]; ring)
  refine ⟨f ε, g, fun p q r => (?_ : act (f ε) (seg _) ≠ 0 ∧ k ∙ act (f ε) (seg _) = k ∙ act g (seg _))⟩
  obtain ⟨⟨a, n⟩, c, nc, s⟩ := M.cube_sq p q r
  have nf : act (f ε) (seg ![p + q, p + r, q + r]) a ≠ 0 := by rw [hf]; exact mul_ne_zero (by cases ε a <;> simp) n
  have ng : act g (seg ![p, q, r, p + q + r]) a ≠ 0 := ne_zero_pow two_ne_zero (by rw [hg, s]; exact pow_ne_zero _ (mul_ne_zero nc n))
  refine ⟨fun z => nf (congrFun z a), Submodule.span_singleton_eq_span_singleton.2 ⟨.mk0 _ (div_ne_zero ng nf), funext fun b => ?_⟩⟩
  have := h ![p, q, r] a b
  simp [φ, ψ] at this ⊢
  rw [div_mul_eq_mul_div, div_eq_iff nf]; linear_combination -this

end GaussianFoundations.Points
