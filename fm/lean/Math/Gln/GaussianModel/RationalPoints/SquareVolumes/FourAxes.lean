import Gln.GaussianModel.RationalPoints.SquareVolumes.DeterminantalPolynomial
import Gln.GaussianModel.RationalPoints.SquareVolumes.QuadraticForm

noncomputable section
namespace GaussianFoundations.Points.Square
open Filter Herm Sum
variable {k : Type} [Field k] [Ground k] {I σ τ σ' τ' : Type} [Fintype σ] [Fintype τ] [Fintype σ'] [Fintype τ'] {l : Filter I} {L : Lin} [World L]
  [Module k L.M] [Scalars k L]

scoped instance instIsScalarTowerComplexGerm : IsScalarTower ℂ (Germ l ℂ) (Germ l ℂ) := ⟨fun a x y => Germ.inductionOn₂ x y fun x y => congrArg Germ.ofFun (smul_assoc a x y)⟩

def complex : Germ l ℝ →+* Germ l ℂ where
  toFun := .map Complex.ofReal
  map_one' := rfl
  map_zero' := rfl
  map_mul' x y := Germ.inductionOn₂ x y fun _ _ => congrArg Germ.ofFun (funext fun _ => Complex.ofReal_mul ..)
  map_add' x y := Germ.inductionOn₂ x y fun _ _ => congrArg Germ.ofFun (funext fun _ => Complex.ofReal_add ..)

variable (k) in
def scaled (w : Germ l ℝ) (A : σ → I → L.Sub (Fin 4)) (B : τ → I → L.Sub (Fin 4)) (N : Herm (σ ⊕ τ)) : Germ l ℂ := complex (w * poly k l (Sum.elim A B) N)

variable {A : σ → I → L.Sub (Fin 4)} {B : τ → I → L.Sub (Fin 4)} {w : Germ l ℝ} {χ χ' : Herm (σ ⊕ τ) → ℝ}

variable (k w A B χ) in
def Meets : Prop := ∀ j m, Herm.deriv (inl j) (inr m) (scaled k w A B) = fun N => .const (Herm.deriv (inl j) (inr m) (fun N => (χ N : ℂ)) N)

theorem deriv_const (j m : σ) (f : Herm σ → ℂ) : Herm.deriv j m (fun N => (.const (f N) : Germ l ℂ)) = fun N => .const (Herm.deriv j m f N) :=
  deriv_map (⟨⟨Germ.const, fun _ _ => rfl⟩, fun _ _ => rfl⟩ : ℂ →ₗ[ℂ] Germ l ℂ) j m f

theorem meets_of (r : Herm σ → Herm τ → Germ l ℝ) (h : ∀ N, w * poly k l (Sum.elim A B) N = r (block inl N) (block inr N) + .const (χ N)) :
    Meets k A B w χ := fun j m => by
  classical
  have e : scaled k w A B = (fun N => complex (r (block inl N) (block inr N))) + fun N => .const (χ N : ℂ) := funext fun N => by rw [scaled, h, map_add]; rfl
  rw [e, map_add, deriv_const, add_eq_right]
  have p (u) : block inl (square (Pi.single (inl j) 1 + Pi.single (inr m) u)) = square (Pi.single j 1) := ext' (by simp [Pi.single_apply])
  have q (n : ℕ) : block inr (square (Pi.single (inl j) 1 + Pi.single (inr m) (⟨0, 1⟩ ^ n))) = square (Pi.single m 1) :=
    ext' (by simp [Pi.single_apply, apply_ite star, ← mul_pow, show (⟨0, -1⟩ * ⟨0, 1⟩ : GaussianInt) = 1 from rfl])
  ext N
  simp only [Herm.deriv_apply, map_add, p, q, ← Finset.sum_smul, Fin.sum_univ_four]
  exact smul_eq_zero_of_left (by have := Complex.I_sq; norm_num; grind) _

theorem meets_both (p : Lined k l (Sum.elim A B)) (r : Herm σ → Herm τ → Germ l ℝ)
    (h : ∀ N, w * poly k l (Sum.elim A B) N = r (block inl N) (block inr N) + .const (χ N)) : Meets k A B w χ ∧ Meets k B A w fun N => χ (push swap N) :=
  ⟨meets_of r h, meets_of (flip r) fun N => by rw [← elim_swap, p.poly_comp, h, push_swap]; rfl⟩

namespace Meets
variable (h : Meets k A B w χ)
include h

theorem first_eq (j m) : first (scaled k w A B) j m = .const (first (fun N => (χ N : ℂ)) j m) := congrFun (h j m) 0

theorem second_eq (i j m n) : second (scaled k w A B) i j m n = .const (second (fun N => (χ N : ℂ)) i j m n) := by
  rw [second, h, first, deriv_const]; rfl

theorem comp [l.NeBot] {e : σ' → σ} {e' : τ' → τ} {χ'} (p : Lined k l (Sum.elim A B)) (h' : Meets k (A ∘ e) (B ∘ e') w χ') :
    (∀ j m, first (fun N => (χ' N : ℂ)) j m = first (fun N => (χ N : ℂ)) (e j) (e' m)) ∧
      ∀ i j m n, second (fun N => (χ' N : ℂ)) i j m n = second (fun N => (χ N : ℂ)) (e i) (e j) (e' m) (e' n) := by
  have q : scaled k w (A ∘ e) (B ∘ e') = fun N => scaled k w A B (push (Sum.map e e') N) := by unfold scaled; rw [← elim_comp_map, p.poly_comp]
  refine ⟨fun j m => (Germ.const_inj (l := l)).1 ?_, fun i j m n => (Germ.const_inj (l := l)).1 ?_⟩
  · rw [← h.first_eq, ← h'.first_eq, q]; simp [first, deriv_push]
  · rw [← h.second_eq, ← h'.second_eq, q]; simp [second, first, deriv_push]

end Meets

theorem four [l.NeBot] {A : Fin 4 → σ → I → L.Sub (Fin 4)} (p : ∀ a, Lined k l (A a)) (i : Pairwise fun a b => Far (A a) (A b)) {w₀ w₁ w₂ w₃ : Germ l ℝ} {χ₁ χ₂ χ₃ χ₄}
    (h₁ : Meets k (A 0) (A 1) (w₀ * w₁) χ₁) (h₂ : Meets k (A 2) (A 3) (w₂ * w₃) χ₂) (h₃ : Meets k (A 0) (A 3) (w₀ * w₃) χ₃) (h₄ : Meets k (A 2) (A 1) (w₂ * w₁) χ₄) (j m) :
    let q (χ : Herm (σ ⊕ σ) → ℝ) := first (fun N => (χ N : ℂ)) j m
    let ω (χ : Herm (σ ⊕ σ) → ℝ) := second (fun N => (χ N : ℂ)) j m j m
    q χ₁ * q χ₂ = -(q χ₃ * q χ₄) ∧ ω χ₁ * ω χ₂ = ω χ₃ * ω χ₄ := by
  have f {a b c d} (h : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d) : Far (Sum.elim (A a) (A b)) (Sum.elim (A c) (A d)) := by
    rintro (_ | _) (_ | _); exacts [i h.1 _ _, i h.2.1 _ _, i h.2.2.1 _ _, i h.2.2.2 _ _]
  have t := ((p 0).sum (p 1) (i (by decide))).sum ((p 2).sum (p 3) (i (by decide))) (f (by decide))
  let X := scaled k (w₀ * w₁ * (w₂ * w₃)) (Sum.elim (A 0) (A 1)) (Sum.elim (A 2) (A 3))
  have d : Determinantal X := (determinantal_poly k l _).map (complex.toAddMonoidHom.comp (.mulLeft _))
  have split {a b c d e e' u v} (x : Sum.elim (Sum.elim (A 0) (A 1)) (Sum.elim (A 2) (A 3)) ∘ e = Sum.elim (A a) (A b))
      (y : Sum.elim (Sum.elim (A 0) (A 1)) (Sum.elim (A 2) (A 3)) ∘ e' = Sum.elim (A c) (A d)) (h : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d)
      (w : w₀ * w₁ * (w₂ * w₃) = u * v) : Splits X e e' (scaled k u (A a) (A b)) (scaled k v (A c) (A d)) := fun N N' => by
    simp only [X, scaled, ← map_mul]; rw [t.poly_add (x ▸ y ▸ f h), x, y, w, mul_mul_mul_comm]
  have s := split (e := inl) (e' := inr) rfl rfl (by decide) rfl
  have s' := split (a := 0) (b := 3) (c := 2) (d := 1) (e := Sum.map inl inr) (e' := Sum.elim (inr ∘ inl) (inl ∘ inr)) (u := w₀ * w₃) (v := w₂ * w₁)
    (by ext (_ | _) : 1 <;> rfl) (by ext (_ | _) : 1 <;> rfl) (by decide) (by ring)
  constructor <;> refine (Germ.const_inj (l := l)).1 ?_
  · have a := ((s.right (inl j) (inr m)).left (inl j) (inr m)).zero.trans (congrArg₂ _ (h₁.first_eq j m) (h₂.first_eq j m))
    have b := ((s'.right (inl j) (inr m)).left (inl j) (inr m)).zero.trans (congrArg₂ _ (h₃.first_eq j m) (h₄.first_eq j m))
    rw [d.deriv_swap] at a
    exact a.symm.trans (congrArg Neg.neg b)
  · have a := ((((s.right (inl m) (inr m)).right (inl j) (inr j)).left (inl m) (inr m)).left (inl j) (inr j)).zero.trans
      (congrArg₂ _ (h₁.second_eq j m j m) (h₂.second_eq j m j m))
    have b := ((((s'.right (inl m) (inr m)).right (inl j) (inr j)).left (inl m) (inr m)).left (inl j) (inr j)).zero.trans
      (congrArg₂ _ (h₃.second_eq j m j m) (h₄.second_eq j m j m))
    refine a.symm.trans (.trans ?_ b)
    simp only [map_inl, map_inr, elim_inl, elim_inr, Function.comp_apply]
    rw [deriv_comm (inl (inl m)), deriv_comm (inl (inl m)) _ (inr (inl j)), ((d.deriv _ _).deriv _ _).deriv_swap, d.deriv_swap]
    simp only [map_neg, neg_neg]

end GaussianFoundations.Points.Square
