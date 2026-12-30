import Gln.GaussianModel.Varieties.WeilCohomology.SegreEquations
import Gln.GaussianModel.Varieties.Statement.WeilCohomology

noncomputable section
namespace GaussianVarieties.Weil
open MvPolynomial Statement

variable {P Q T : Factor} {x y : P.points Qbar} {v w : P.Var → Qbar}

def LiesOnLine₂ (v : P.Var → Qbar) (x : P.points Qbar) : Prop := ∃ c, ∀ j, v j = c * x.1.rep j

theorem on_rep (x : P.points Qbar) : LiesOnLine₂ x.1.rep x := ⟨1, by simp⟩
theorem exists_rep (x : P.points Qbar) : ∃ j, x.1.rep j ≠ 0 := Function.ne_iff.1 x.1.rep_nonzero
theorem LiesOnLine₂.mul (h : LiesOnLine₂ v x) (c) (e : ∀ j, w j = c * v j) : LiesOnLine₂ w x := have ⟨a, h⟩ := h; ⟨c * a, by simp [e, h, mul_assoc]⟩
theorem LiesOnLine₂.minor (a : LiesOnLine₂ v x) (b : LiesOnLine₂ w x) (i j) : v i * w j = v j * w i := by obtain ⟨⟨_, a⟩, _, b⟩ := And.intro a b; simp only [a, b]; ring
theorem LiesOnLine₂.eqs (h : LiesOnLine₂ v x) {f} (m : f ∈ P.eqs) : aeval v f = 0 := by obtain ⟨c, h⟩ := h; exact funext h ▸ aeval_mul_eq_zero_of_mem_eqs m (x.2 f m) c

theorem LiesOnLine₂.rep (h : LiesOnLine₂ v x) (n : ∃ j, v j ≠ 0) : ∃ c, ∀ j, x.1.rep j = c * v j := by
  obtain ⟨⟨c, h⟩, j, n⟩ := And.intro h n
  exact ⟨c⁻¹, by simp [h, left_ne_zero_of_mul (h j ▸ n)]⟩

theorem LiesOnLine₂.unique (a : LiesOnLine₂ v x) (b : LiesOnLine₂ v y) (n : ∃ j, v j ≠ 0) : x = y := by
  obtain ⟨c, h⟩ := b.mul _ (a.rep n).choose_spec
  exact Subtype.ext (by rw [← x.1.mk_rep, ← y.1.mk_rep, Projectivization.mk_eq_mk_iff']; exact ⟨c, (funext h).symm⟩)

theorem exists_on (n : ∃ j, v j ≠ 0) (z : ∀ f ∈ P.eqs, aeval v f = 0) : ∃ x, LiesOnLine₂ v x := by
  obtain ⟨c, h⟩ := Projectivization.exists_smul_eq_mk_rep Qbar v (Function.ne_iff.2 n)
  exact ⟨⟨.mk Qbar v (Function.ne_iff.2 n), fun f m => h ▸ aeval_mul_eq_zero_of_mem_eqs m (z f m) c.1⟩, c.1⁻¹, by simp [← h, Units.smul_def]⟩

theorem LiesOnLine₂.map (h : LiesOnLine₂ v x) {f : Q.Var → MvPolynomial _ ℚ} {n y} (d : ∀ j, (f j).IsHomogeneous n) (o : LiesOnLine₂ (aeval x.1.rep <| f ·) y) : LiesOnLine₂ (aeval v <| f ·) y :=
  have ⟨c, e⟩ := h; o.mul (c ^ n) fun j => by rw [funext e, aeval_smul (d j)]

theorem LiesOnLine₂.ne_zero (h : LiesOnLine₂ v x) (z : ∃ j, v j ≠ 0) {f : MvPolynomial _ ℚ} {n} (d : f.IsHomogeneous n) (o : aeval x.1.rep f ≠ 0) : aeval v f ≠ 0 := by
  obtain ⟨c, e⟩ := h.rep z
  rw [funext e, aeval_smul d] at o; exact right_ne_zero_of_mul o

def ident (P : Factor) : Morphism P P := ⟨id, fun x => ⟨1, X, isHomogeneous_X _, by simpa using exists_rep x, fun _ => ⟨1, by simp⟩⟩⟩

def comp (g : Morphism Q T) (f : Morphism P Q) : Morphism P T := ⟨g.toFun ∘ f.toFun, fun x => by
  obtain ⟨n, a, ha, z, p⟩ := f.regular x
  obtain ⟨m, b, hb, o, q⟩ := g.regular (f.toFun x)
  refine ⟨_, fun j => aeval a (b j), fun j => (hb j).aeval a ha, ?_⟩
  simp only [comp_aeval_apply]
  exact ⟨o.imp fun j => LiesOnLine₂.ne_zero (p x) z (hb j), fun y => LiesOnLine₂.map (p y) hb (q _)⟩⟩

theorem exists_pair (x : P.points Qbar) (y : Q.points Qbar) : ∃ (z : (segre P Q).points Qbar), ∃ c ≠ 0, ∀ i j, z.1.rep (cell (i, j)) = c * (x.1.rep i * y.1.rep j) := by
  obtain ⟨⟨i, a⟩, j, b⟩ := And.intro (exists_rep x) (exists_rep y)
  have n : ∃ k, x.1.rep (cell.symm k).1 * y.1.rep (cell.symm k).2 ≠ 0 := ⟨cell (i, j), by simp [a, b]⟩
  obtain ⟨z, h⟩ := exists_on (P := segre P Q) n ((segre_equations_vanish_iff_isSegre n).2 (by simpa using isSegre_mul x.2 y.2))
  obtain ⟨c, e⟩ := h.rep n
  exact ⟨z, c, fun o => by simpa [e, o] using exists_rep z, by simp [e]⟩

theorem exists_equiv (P Q : Factor) : ∃ e : P.points Qbar × Q.points Qbar ≃ (segre P Q).points Qbar,
    ∀ x y, ∃ c ≠ 0, ∀ i j, (e (x, y)).1.rep (cell (i, j)) = c * (x.1.rep i * y.1.rep j) := by
  choose e c n h using @exists_pair P Q
  refine ⟨.ofBijective (fun p => e p.1 p.2) ⟨fun (x, y) (a, b) k => ?_, fun z => ?_⟩, fun x y => ⟨_, n x y, h x y⟩⟩
  · change e x y = e a b at k
    obtain ⟨⟨i, j⟩, o⟩ := cell.surjective.exists.1 (exists_rep (e x y))
    have p (x y) : LiesOnLine₂ (fun i => (e x y).1.rep (cell (i, j))) x := ⟨c x y * y.1.rep j, fun _ => by simp only [h]; ring⟩
    have q (x y) : LiesOnLine₂ (fun j => (e x y).1.rep (cell (i, j))) y := ⟨c x y * x.1.rep i, fun _ => by simp only [h]; ring⟩
    rw [(p x y).unique (k ▸ p a b) ⟨i, o⟩, (q x y).unique (k ▸ q a b) ⟨j, o⟩]
  obtain ⟨⟨k, l⟩, o⟩ := cell.surjective.exists.1 (exists_rep z)
  have s := (segre_equations_vanish_iff_isSegre (exists_rep z)).1 z.2
  obtain ⟨x, a, p⟩ := exists_on (v := fun i => z.1.rep (cell (i, l))) ⟨k, o⟩ (s.col l)
  obtain ⟨y, b, q⟩ := exists_on (v := fun j => z.1.rep (cell (k, j))) ⟨l, o⟩ (s.row k)
  refine ⟨(x, y), LiesOnLine₂.unique ⟨a * b / c x y / z.1.rep (cell (k, l)), cell.surjective.forall.2 fun (i, j) => ?_⟩ (on_rep z) (exists_rep z)⟩
  rw [h]; field_simp [n x y]; linear_combination s.minor i j k l + congr($(p i) * $(q j))

def pointsEquiv (P Q : Factor) := (exists_equiv P Q).choose

theorem rep_pair (x : P.points Qbar) (y : Q.points Qbar) : ∃ c ≠ 0, ∀ i j, (pointsEquiv P Q (x, y)).1.rep (cell (i, j)) = c * (x.1.rep i * y.1.rep j) :=
  (exists_equiv P Q).choose_spec x y

attribute [irreducible] pointsEquiv

theorem LiesOnLine₂.parts {v z} (h : LiesOnLine₂ (P := segre P Q) v z) : (∀ j, LiesOnLine₂ (fun i => v (cell (i, j))) ((pointsEquiv P Q).symm z).1) ∧
    ∀ i, LiesOnLine₂ (fun j => v (cell (i, j))) ((pointsEquiv P Q).symm z).2 := by
  obtain ⟨⟨x, y⟩, rfl⟩ := (pointsEquiv P Q).surjective z
  obtain ⟨⟨a, h⟩, c, -, e⟩ := And.intro h (rep_pair x y)
  simp only [h, e, Equiv.symm_apply_apply]
  exact ⟨fun j => ⟨a * c * y.1.rep j, fun _ => by ring⟩, fun i => ⟨a * c * x.1.rep i, fun _ => by ring⟩⟩

def left (P Q : Factor) : Morphism (segre P Q) P := ⟨fun z => ((pointsEquiv P Q).symm z).1, fun z =>
  have ⟨(i, j), o⟩ := cell.surjective.exists.1 (exists_rep z)
  ⟨1, fun i => X (cell (i, j)), fun _ => isHomogeneous_X .., ⟨i, by simpa⟩, fun y => by simpa [LiesOnLine₂] using (on_rep y).parts.1 j⟩⟩

def right (P Q : Factor) : Morphism (segre P Q) Q := ⟨fun z => ((pointsEquiv P Q).symm z).2, fun z =>
  have ⟨(i, j), o⟩ := cell.surjective.exists.1 (exists_rep z)
  ⟨1, fun j => X (cell (i, j)), fun _ => isHomogeneous_X .., ⟨j, by simpa⟩, fun y => by simpa [LiesOnLine₂] using (on_rep y).parts.2 i⟩⟩

@[simp] theorem comp_apply (g : Morphism Q T) (f : Morphism P Q) (x) : comp g f x = g (f x) := rfl
@[simp] theorem left_pair (p) : left P Q (pointsEquiv P Q p) = p.1 := by simp [left]
@[simp] theorem right_pair (p) : right P Q (pointsEquiv P Q p) = p.2 := by simp [right]

theorem isProduct_segre (P Q : Factor) : IsProduct (left P Q) (right P Q) := fun T f g => by
  refine ⟨⟨fun t => pointsEquiv P Q (f t, g t), fun t => ?_⟩, by simp [left, right], fun h e => Morphism.ext (funext fun t => by simp [← (e t).1, ← (e t).2, left, right])⟩
  obtain ⟨n, a, ha, ⟨i, z⟩, p⟩ := f.regular t
  obtain ⟨m, b, hb, ⟨j, o⟩, q⟩ := g.regular t
  refine ⟨n + m, fun k => a (cell.symm k).1 * b (cell.symm k).2, fun _ => (ha _).mul (hb _), ⟨cell (i, j), by simp [z, o]⟩, fun t => ?_⟩
  obtain ⟨⟨a, p⟩, ⟨b, q⟩, c, n, e⟩ := And.intro (p t) (And.intro (q t) (rep_pair (f t) (g t)))
  exact ⟨a * b / c, cell.surjective.forall.2 fun (i, j) => by simp [p, q, e]; field_simp⟩

end GaussianVarieties.Weil
