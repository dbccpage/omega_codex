import Gln.GaussianModel.QuaternionForms.Threefold.Algebra.Symbols

noncomputable section
namespace QuaternionForms.Walls.Circles
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

variable {B κ : Type} [NRing B] [Fintype κ] {y : Pt B} [y.IsAnchored] {V W P : Var y} {c : Multiset (Form V.X)} {φ f g η θ : V.X → ℝ}

theorem Symbol.circ_eq_zero (a : Symbol y) (n : a.c.card + 1 ≠ a.V.dim) : a.circ = 0 := by
  have key (a b : Symbol y) (n : a.V.dim < a.c.card + 1) : (a * b).Γ = 0 := by
    obtain ⟨P, p, q, h, -⟩ := exists_pair a.V b.V
    rw [Γ_mul a b h]
    exact p.legs {(a.g, b.f ∘ q), (a.f, b.g ∘ q)} (b.c.map (.comap q)) (tmul (p.left a.right) (q.right b.left)
      (tmul (p.left a.left) (q.right b.right) (h.tests_mul_comp a.testsSymbol b.testsSymbol))) a.testsSymbol p.mem_left (by simp [a.left, a.right]) (by simp) (by simp; omega)
  ext b
  by_cases! i : a.V.dim < a.c.card + 1
  · exact key a b i
  by_cases! j : b.V.dim < b.c.card + 1
  · exact (a.Γ_comm b).trans (key b a j)
  exact Var.card _ (by simp; omega)

section
variable (t : Tests V.H φ c)
include t

theorem circ_sum {f : κ → V.X → ℝ} (r : κ → ℝ) (a : ∀ i, SmoothOn V.H (f i) (tsupport φ)) (b : SmoothOn V.H g (tsupport φ)) :
    circ V c φ (∑ i, r i • f i) g = ∑ i, r i • circ V c φ (f i) g := by
  ext u
  have k := tmul ((fst _ _).left b) ((snd _ _).right u.left) ((isPair V u.V).tests_mul_comp t u.testsSymbol)
  have C := (V.prod u.V).rules.toIsCurrent
  rw [circ, show (∑ i, r i • f i) ∘ fst V u.V = ∑ i, r i • f i ∘ fst V u.V by ext; simp, Finset.sum_apply,
    C.mul_sum k (f := fun i => r i • f i ∘ fst V u.V) (fun i _ x m => smoothAt_const.mul ((fst _ _).left (a i) x m)) ((snd _ _).right u.right)]
  exact Finset.sum_congr rfl fun i _ => C.mul_smul k ((fst _ _).left (a i)) ((snd _ _).right u.right)

theorem circ_chain [DecidableEq κ] {h : κ → V.X → ℝ} {Φ} (a : ∀ i, SmoothOn V.H (h i) (tsupport φ)) (d : ContDiff ℝ ∞ Φ)
    (e : ∀ x ∈ tsupport φ, f =ᶠ[boxes V.H x] fun y => Φ (h · y)) (b : SmoothOn V.H g (tsupport φ)) :
    circ V c φ f g = ∑ i, circ V c (fun x => φ x * pd i Φ (h · x)) (h i) g := by
  ext u
  rw [Finset.sum_apply]
  refine .trans (((V.prod u.V).rules.chain (f := f ∘ fst _ _) (h := fun i => h i ∘ fst _ _)
    (tmul ((fst _ _).left b) ((snd _ _).right u.left) ((isPair V u.V).tests_mul_comp t u.testsSymbol)) (fun i => (fst _ _).left (a i)) d
    fun x m => (e _ ((fst _ _).mem_left m)).comp_tendsto ((fst _ _).pulls.tendsto x)).1 _ ((snd _ _).right u.right)) ?_
  exact Finset.sum_congr rfl fun i _ => by unfold circ; congr 1; ext x; exact mul_right_comm (φ _) (u.φ _) _

variable (a : SmoothOn V.H f (tsupport φ)) (b : SmoothOn V.H g (tsupport φ)) (e : SmoothOn V.H η (tsupport φ))
include a b e

theorem circ_sq_sub (k : SmoothOn V.H θ (tsupport φ)) : circ V (.sq (η - θ) ::ₘ c) φ f g =
    circ V (.sq η ::ₘ c) φ f g - (2 : ℝ) • circ V (.mul η θ ::ₘ c) φ f g + circ V (.sq θ ::ₘ c) φ f g := by
  obtain ⟨χ, h, -, -, -, C⟩ := exists_current t.1 a b
  ext u
  simpa [h] using (C u).sq_sub t e k

theorem circ_sq_comm (k : SmoothOn V.H θ (tsupport φ)) : circ V (.sq (η - θ) ::ₘ c) φ f g = circ V (.sq (θ - η) ::ₘ c) φ f g := by
  obtain ⟨χ, h, -, -, -, C⟩ := exists_current t.1 a b
  ext u
  have := (C u).mul_comm (tmul e k t)
  simp [circ_sq_sub t a b e k, circ_sq_sub t a b k e, h] at this ⊢
  linarith

theorem circ_sq : circ V (.sq η ::ₘ c) φ f g = (-2 : ℝ) • circ V (.mul g η ::ₘ c) φ f η := by
  ext u
  have k := tmul ((fst _ _).left a) ((snd _ _).right u.right) ((isPair V u.V).tests_mul_comp t u.testsSymbol)
  have := (V.prod u.V).rules.binor_identity (tmul ((fst _ _).left e) ((fst _ _).left e) (tmul ((fst _ _).left b) ((snd _ _).right u.left) k))
  rw [(V.prod u.V).rules.mul_comm (tmul ((fst _ _).left e) ((fst _ _).left b) (tmul ((fst _ _).left e) ((snd _ _).right u.left) k)),
    Multiset.cons_swap (Form.mul (η ∘ _) (u.f ∘ _))] at this
  simp only [circ, Pi.smul_apply, smul_eq_mul, Multiset.map_cons, Form.comap]
  have s {α : Type} (a b c : α) (l) : a ::ₘ b ::ₘ c ::ₘ l = c ::ₘ b ::ₘ a ::ₘ l := by simp only [Multiset.cons_swap]
  rw [Multiset.cons_add, Multiset.cons_add, s (Form.mul (f ∘ _) _), s (Form.mul (f ∘ _) _)]
  linarith

end

variable {D : Type*} [Ring D] [Algebra ℝ D] [StarRing D] [Traced D]

structure IsValue (Λ : (Symbol y → ℝ) →ₗ[ℝ] D) : Prop where
  mul (a b : Symbol y) : Λ (a * b).circ = (-1 / 2 : ℝ) • (Λ a.circ * Λ b.circ)
  star (a : Symbol y) : star (Λ a.circ) = Λ (star a).circ
  trace (a : Symbol y) : τ (Λ a.circ) = a.Γ

namespace IsValue
variable {Λ : (Symbol y → ℝ) →ₗ[ℝ] D} (v : IsValue Λ) {p : Map V P} {q : Map W P} (h : IsPair p q) {c' : Multiset (Form W.X)} {φ' f' g' η' : W.X → ℝ}
  (t : Tests V.H φ c) (t' : Tests W.H φ' c') (e : SmoothOn V.H η (tsupport φ)) (e' : SmoothOn W.H η' (tsupport φ'))
include v h t t' e e'

theorem join (a : SmoothOn V.H f (tsupport φ)) (b : SmoothOn W.H g' (tsupport φ')) :
    Λ (circ P (.mul (η ∘ p) (η' ∘ q) ::ₘ (c.map (.comap p) + c'.map (.comap q))) (φ ∘ p * φ' ∘ q) (f ∘ p) (g' ∘ q)) =
      (-1 / 2 : ℝ) • (Λ (circ V c φ f η) * Λ (circ W c' φ' η' g')) :=
  (congrArg Λ (Symbol.le_join (a := ⟨V, c, φ, f, η, t, a, e⟩) (b := ⟨W, c', φ', η', g', t', e', b⟩) h).circ_eq).trans (v.mul _ _)

theorem left (n : c.card + 1 = V.dim) (a : SmoothOn V.H f (tsupport φ)) (b : SmoothOn V.H g (tsupport φ)) :
    Λ (circ P (.sq (η ∘ p - η' ∘ q) ::ₘ (c.map (.comap p) + c'.map (.comap q))) (φ ∘ p * φ' ∘ q) (f ∘ p) (g ∘ p)) =
      τ (Λ (circ W c' φ' η' η')) • Λ (circ V c φ f g) := by
  have z {G} (s : SmoothOn P.H G (tsupport (φ ∘ p * φ' ∘ q))) :
      circ P (.mul (η ∘ p) G ::ₘ (c.map (.comap p) + c'.map (.comap q))) (φ ∘ p * φ' ∘ q) (f ∘ p) (g ∘ p) = 0 := funext fun u =>
    (p.trans (fst P u.V)).legs {(f, u.g ∘ snd P u.V), (g, u.f ∘ snd P u.V), (η, G ∘ fst P u.V)}
      ((c'.map (.comap q)).map (.comap (fst P u.V)) + u.c.map (.comap (snd P u.V)))
      (tmul ((fst _ _).left (p.left a)) ((snd _ _).right u.right) (tmul ((fst _ _).left (p.left b)) ((snd _ _).right u.left)
        ((isPair P u.V).tests_mul_comp (tmul (p.left e) s (h.tests_mul_comp t t')) u.testsSymbol))) t (fun m => p.mem_left ((fst _ _).mem_left m)) (by simp [a, b, e])
      (by simp [MapOver.coe_trans, comp_assoc, -Multiset.map_map, map_comap, add_assoc]) (by simp; omega)
  rw [circ_sq_sub (h.tests_mul_comp t t') (p.left a) (p.left b) (p.left e) (q.right e'), z (p.left e), z (q.right e'),
    circ_sq (h.tests_mul_comp t t') (p.left a) (p.left b) (q.right e'), map_add, map_smul _ (-2 : ℝ), v.join h t t' b e' a e']
  nth_rw 1 [eq_real (a := Λ (circ W c' φ' η' η')) (v.star ⟨W, c', φ', η', η', t', e', e'⟩)]
  simp only [smul_zero, sub_zero, map_zero, mul_smul_comm, mul_one]
  module

theorem right (n : c'.card + 1 = W.dim) (a : SmoothOn W.H f' (tsupport φ')) (b : SmoothOn W.H g' (tsupport φ')) :
    Λ (circ P (.sq (η ∘ p - η' ∘ q) ::ₘ (c.map (.comap p) + c'.map (.comap q))) (φ ∘ p * φ' ∘ q) (f' ∘ q) (g' ∘ q)) =
      τ (Λ (circ V c φ η η)) • Λ (circ W c' φ' f' g') := by
  rw [circ_sq_comm (h.tests_mul_comp t t') (q.right a) (q.right b) (p.left e) (q.right e'), add_comm, mul_comm, v.left h.symm t' t e' e n a b]

theorem mixed (n : c.card + 1 = V.dim) (n' : c'.card + 1 = W.dim) (a : SmoothOn V.H f (tsupport φ)) (b : SmoothOn W.H g' (tsupport φ')) :
    Λ (circ P (.sq (η ∘ p - η' ∘ q) ::ₘ (c.map (.comap p) + c'.map (.comap q))) (φ ∘ p * φ' ∘ q) (f ∘ p) (g' ∘ q)) =
      Λ (circ V c φ f η) * Λ (circ W c' φ' η' g') := by
  have z {V W : Var y} {p : Map V P} {q : Map W P} (h : IsPair p q) {φ c φ' c' f η G} (t : Tests V.H φ c) (t' : Tests W.H φ' c') (n : c.card + 1 = V.dim)
      (a : SmoothOn V.H f (tsupport φ)) (e : SmoothOn V.H η (tsupport φ)) (b : SmoothOn W.H G (tsupport φ')) :
      circ P (.sq (η ∘ p) ::ₘ (c.map (.comap p) + c'.map (.comap q))) (φ ∘ p * φ' ∘ q) (f ∘ p) (G ∘ q) = 0 := funext fun u =>
    (p.trans (fst P u.V)).legs {(f, u.g ∘ snd P u.V)} (.mul ((G ∘ q) ∘ fst P u.V) (u.f ∘ snd P u.V) ::ₘ
        ((c'.map (.comap q)).map (.comap (fst P u.V)) + u.c.map (.comap (snd P u.V))))
      (tmul ((fst _ _).left (p.left a)) ((snd _ _).right u.right) (tmul ((fst _ _).left (q.right b)) ((snd _ _).right u.left)
        ((isPair P u.V).tests_mul_comp (tmul (p.left e) (p.left e) (h.tests_mul_comp t t')) u.testsSymbol))) (tmul e e t) (fun m => p.mem_left ((fst _ _).mem_left m))
      (by simp [a]) (by
        simp only [MapOver.coe_trans, Multiset.map_cons, Multiset.map_add, Multiset.map_singleton, map_comap, Form.comap, comp_assoc]
        simp only [← Multiset.singleton_add]
        abel) (by simp; omega)
  have s := v.star ⟨P, _, _, _, _, tmul (q.left e') (q.left e') (h.symm.tests_mul_comp t' t), q.left b, p.right a⟩
  change Star.star (Λ (circ P (_ ::ₘ (_ + _)) (_ * _) (g' ∘ q) (f ∘ p))) = Λ (circ P (_ ::ₘ (_ + _)) (_ * _) (f ∘ p) (g' ∘ q)) at s
  rw [z h.symm t' t n' b e' a, add_comm, mul_comm] at s
  rw [circ_sq_sub (h.tests_mul_comp t t') (p.left a) (q.right b) (p.left e) (q.right e'), z h t t' n a e b, map_add, ← s, map_sub, map_smul, v.join h t t' e e' a b]
  simp only [map_zero, star_zero]
  module

theorem mixed' (n : c.card + 1 = V.dim) (n' : c'.card + 1 = W.dim) (a : SmoothOn W.H f' (tsupport φ')) (b : SmoothOn V.H g (tsupport φ)) :
    Λ (circ P (.sq (η ∘ p - η' ∘ q) ::ₘ (c.map (.comap p) + c'.map (.comap q))) (φ ∘ p * φ' ∘ q) (f' ∘ q) (g ∘ p)) =
      Λ (circ W c' φ' f' η') * Λ (circ V c φ η g) := by
  rw [circ_sq_comm (h.tests_mul_comp t t') (q.right a) (p.left b) (p.left e) (q.right e'), add_comm, mul_comm, v.mixed h.symm t' t e' e n' n a b]

end IsValue

theorem IsPair.hess {p : Map V P} {q : Map W P} (h : IsPair p q) {c' φ' η'} (t : Tests V.H φ c) (t' : Tests W.H φ' c')
    (e : SmoothOn V.H η (tsupport φ)) (e' : SmoothOn W.H η' (tsupport φ')) (n : c.card + 1 = V.dim) (a : SmoothOn V.H f (tsupport φ)) :
    P.I (φ ∘ p * φ' ∘ q) (.hess (f ∘ p) ::ₘ .sq (η ∘ p - η' ∘ q) ::ₘ (c.map (.comap p) + c'.map (.comap q))) =
      W.I φ' (.sq η' ::ₘ c') * V.I φ (.hess f ::ₘ c) := by
  have k := tests_hessian_cons (p.left a) (h.tests_mul_comp t t')
  have z {G} (s : SmoothOn P.H G (tsupport (φ ∘ p * φ' ∘ q))) := p.legs {(η, G)} (c'.map (.comap q)) (tmul (p.left e) s k) (tests_hessian_cons a t) p.mem_left
    (by simp [e]) (by simp [-Multiset.add_cons]) (by simp; omega)
  rw [Multiset.cons_swap, P.rules.sq_sub k (p.left e) (q.right e'), z (p.left e), z (q.right e'), mul_comm (W.I _ _), ← h.inter (tests_hessian_cons a t) (tmul e' e' t')]
  simp

theorem IsPair.hess' {p : Map V P} {q : Map W P} (h : IsPair p q) {c' φ' η' f} (t : Tests V.H φ c) (t' : Tests W.H φ' c')
    (e : SmoothOn V.H η (tsupport φ)) (e' : SmoothOn W.H η' (tsupport φ')) (n : c'.card + 1 = W.dim) (a : SmoothOn W.H f (tsupport φ')) :
    P.I (φ ∘ p * φ' ∘ q) (.hess (f ∘ q) ::ₘ .sq (η ∘ p - η' ∘ q) ::ₘ (c.map (.comap p) + c'.map (.comap q))) =
      V.I φ (.sq η ::ₘ c) * W.I φ' (.hess f ::ₘ c') := by
  have k := tests_hessian_cons (q.right a) (h.tests_mul_comp t t')
  rw [← h.symm.hess t' t e' e n a, mul_comm (φ' ∘ q), add_comm (c'.map _), Multiset.cons_swap (Form.hess _), Multiset.cons_swap (Form.hess _),
    P.rules.sq_sub k (p.left e) (q.right e'), P.rules.sq_sub k (q.right e') (p.left e), P.rules.mul_comm (tmul (p.left e) (q.right e') k)]
  ring

end QuaternionForms.Walls.Circles
