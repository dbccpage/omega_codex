import Gln.GaussianModel.TensorProducts.LocalCalculus.Presentations

noncomputable section
namespace GaussianTensorProducts
open Grand.Limit Finset

section
variable {P P' : Type} {W U : P → ℝ} {w : P → ℂ} {X Y : Loc P} {k : ℕ}

@[elab_as_elim] theorem Step.terms {M : Loc P → Prop} (h : Step X) (base : ∀ w η, M (GaussianTensorProducts.lab w * GaussianTensorProducts.poly η))
    (step : ∀ U w η, M (GaussianTensorProducts.cut U * (GaussianTensorProducts.lab w * GaussianTensorProducts.poly η))) (add : ∀ X Y, M X → M Y → M (X + Y)) : M X := by
  induction h generalizing M with
  | lab w => simpa using base w 1
  | cut U => simpa using step U (fun _ => 1) 1
  | poly η => simpa using base (fun _ => 1) η
  | add _ _ a b => exact add _ _ (a base step add) (b base step add)
  | @mul X Y _ _ a b =>
    have mul (w w' η ζ) : (GaussianTensorProducts.lab w * GaussianTensorProducts.poly η) * (GaussianTensorProducts.lab w' * GaussianTensorProducts.poly ζ) = (GaussianTensorProducts.lab (fun p => w p * w' p) * GaussianTensorProducts.poly (η * ζ) : Loc P) := by
      rw [label_mul₃, map_mul]; ring
    have right (Z X Y : Loc P) (x : M (Z * X)) (y : M (Z * Y)) : M (Z * (X + Y)) := mul_add Z X Y ▸ add _ _ x y
    refine a (M := fun X => M (X * Y)) (fun w η => b (M := fun Y => M (_ * Y)) (fun w' ζ => ?_) (fun V w' ζ => ?_) (right _))
      (fun U w η => b (M := fun Y => M (_ * Y)) (fun w' ζ => ?_) (fun V w' ζ => ?_) (right _)) fun X Z x y => add_mul X Z Y ▸ add _ _ x y
    · rw [mul]; exact base ..
    · rw [mul_left_comm, mul]; exact step ..
    · rw [mul_assoc, mul]; exact step ..
    rw [mul_mul_mul_comm, mul, ← cut_min]; exact step ..

def Poly.spread : Poly P →ₐ[ℂ] Polynomial (Poly P) := Poly.lift ((Polynomial.monomial 1).restrictScalars ℂ ∘ₗ Poly.of)

@[simp] theorem Poly.spread_of : Poly.spread (Poly.of w) = .monomial 1 (Poly.of w) := Poly.lift_of ..

def Loc.part (k : ℕ) : Loc P →+ Loc P := .mk' (fun X p s => (Poly.spread (X p s)).coeff k) fun _ _ => by ext; simp

namespace Loc
theorem part_apply (p s) : part k X p s = (Poly.spread (X p s)).coeff k := rfl
theorem part_mul : part k (X * Y) = ∑ a ∈ antidiagonal k, part a.1 X * part a.2 Y := by ext; simp [part_apply, Polynomial.coeff_mul]

theorem pull_part (f : P' → P) : pull f (part k X) = part k (pull f X) := by
  ext p s
  rw [pull_apply, part_apply, part_apply, pull_apply, ← AlgHom.coe_toRingHom, ← Polynomial.coeff_map]
  congr 1
  induction X (f p) s using Poly.induction <;> simp_all
end Loc

theorem Homog.part (h : Homog k X) (j) : Loc.part j X = if k = j then X else 0 := by
  have key {η : Poly P} (m : η ∈ LinearMap.range (Poly.of (P := P)) ^ k) : Poly.spread η = .monomial k η := by
    clear h
    induction m using Submodule.pow_induction_on_right' with
    | algebraMap => simp
    | add _ _ _ _ _ a b => simp [a, b]
    | mul_mem _ _ _ e _ m => obtain ⟨w, rfl⟩ := m; simp [e, Polynomial.monomial_mul_monomial]
  ext p s
  rw [Loc.part_apply, key (h p s), Polynomial.coeff_monomial]; split_ifs <;> rfl

theorem Step.part (h : Step X) (k) : Step (Loc.part k X) := by
  induction h generalizing k with
  | lab w => rw [(Homog.lab w).part]; split_ifs; exacts [.lab w, .zero]
  | cut U => rw [(Homog.cut U).part]; split_ifs; exacts [.cut U, .zero]
  | poly η => exact .poly ((Poly.spread η).coeff k)
  | add _ _ a b => rw [map_add]; exact (a k).add (b k)
  | mul _ _ a b => rw [Loc.part_mul]; exact .sum fun _ _ => (a _).mul (b _)

variable [Divisors P]

theorem eval_apply : eval W X = Poly.lift complexFunctionClass (Loc.total (cut W * X)) := rfl

theorem eval_cut_mul : eval W (cut U * X) = eval (fun p => min (W p) (U p)) X := by rw [eval_apply, eval_apply, cut_min, mul_assoc]

theorem eval_mul_poly (h : Step X) (η) : eval W (X * poly η) = eval W X * Poly.lift complexFunctionClass η := by
  rw [eval_apply, ← mul_assoc, ((Step.cut W).mul h).total_mul, map_mul, eval_apply]

theorem eval_mul_divisor (h : Step X) : eval W (X * dv U) = eval W X * cl U := by rw [dv, divisorCondition, eval_mul_poly h, Poly.lift_of, complexClass_ofReal]
theorem eval_label_eq_posPart : eval W (lab w) = complexFunctionClass fun p => w p * max (W p) 0 := by rw [eval_apply, Loc.total_cut_mul_label, Poly.lift_of]
theorem eval_term (η) : eval W (lab w * poly η) = complexFunctionClass (fun p => w p * max (W p) 0) * Poly.lift complexFunctionClass η := by rw [eval_mul_poly (.lab w), eval_label_eq_posPart]
theorem eval_one' : eval W 1 = cl fun p => max (W p) 0 := by simpa using eval_label_eq_posPart (W := W) (w := fun _ => 1)
theorem eval_one (z : 0 ≤ W) : eval W 1 = cl W := eval_one'.trans (cl_congr fun p => max_eq_left (z p))
@[simp] theorem eval_zero : eval (fun _ => 0) X = 0 := by simp [eval_apply]

theorem eval_posPart : eval (fun p => max (W p) 0) X = eval W X := by
  rw [eval_apply, eval_apply]; congr 3; ext p s; simp [cut, s.2.not_gt]

end

namespace Theory
variable {I P : Type} {n : I → ℕ} [Fintype I] [Setting I n P] {ι κ J : Type} {R : ι → ℝ} {𝒯 𝒮 : Theory R P} {X Y : ι → Loc P} {c : ι → ℂ}

namespace Solid

theorem tame (h : 𝒯.Solid X) : 𝒯.Tame X := by
  induction h with
  | const b => exact .const b
  | dv a => exact .dv a.good
  | cut a v z => exact .cut ⟨a.good, v, fun i p _ => z i p⟩
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b
  | sum_finset b _ a => exact .sum_finset b a

theorem step (h : 𝒯.Solid X) (i) : Step (X i) := h.tame.step i

theorem le (h : 𝒯.Solid X) (l : 𝒯.TheoryLe 𝒮) : 𝒮.Solid X := by
  induction h with
  | const b => exact .const b
  | dv a => exact .dv (a.le l)
  | cut a v z => exact .cut (a.le l) (l.vertical v) z
  | add _ _ a b => exact (a l).add (b l)
  | mul _ _ a b => exact (a l).mul (b l)
  | sum_finset b _ a => exact .sum_finset b (a (l.comp _))

protected theorem full (h : 𝒯.Solid X) : 𝒮.full.Solid X := by
  induction h with
  | const b => exact .const b
  | dv a => exact .dv a.full
  | cut a v z => exact .cut a.full (.of_size a.size) z
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b
  | sum_finset b _ a => exact .sum_finset b (a (𝒮 := 𝒮.terms _))

protected theorem comp (h : 𝒯.Solid X) (e : κ → ι) : (𝒯.comp e).Solid fun k => X (e k) := by
  induction h generalizing κ with
  | const b => exact .const (b.comp e)
  | dv a => exact .dv (a.comp e)
  | cut a v z => exact .cut (a.comp e) (v.comp e) fun _ => z _
  | add _ _ a b => exact (a e).add (b e)
  | mul _ _ a b => exact (a e).mul (b e)
  | @sum_finset _ _ _ _ s X b _ a => exact .sum_finset (s := fun k => s (e k)) (X := fun k => X (e k)) (b.comp e) (a fun x : Σ k, s (e k) => ⟨e x.1, x.2⟩)

protected theorem congr (h : 𝒯.Solid X) (e : ∀ i, X i = Y i) : 𝒯.Solid Y := funext e ▸ h
protected theorem smul (h : 𝒯.Solid X) (b : Bounded R c) : 𝒯.Solid fun i => c i • X i := ((Solid.const b).mul h).congr fun _ => (Algebra.smul_def ..).symm
protected theorem zero : 𝒯.Solid fun _ => 0 := (Solid.const (.const 0)).congr fun _ => map_zero _
protected theorem one : 𝒯.Solid fun _ => 1 := (Solid.const (.const 1)).congr fun _ => map_one _
protected theorem sub (a : 𝒯.Solid X) (b : 𝒯.Solid Y) : 𝒯.Solid fun i => X i - Y i := (a.add (b.smul (.const (-1)))).congr fun _ => by module

protected theorem sum {s : Finset J} {X : J → ι → Loc P} (h : ∀ j ∈ s, 𝒯.Solid (X j)) : 𝒯.Solid fun i => ∑ j ∈ s, X j i :=
  sum_fn s X ▸ sum_induction X _ (fun _ _ => .add) .zero h

theorem mem_grade (h : 𝒯.Solid X) {k i} (g : Homog k (X i)) {W : P → ℝ} (d : IsDivisor W) : eval W (X i) ∈ grade P (k + 1) := by
  let T (j : ℕ) : Submodule ℂ (Loc P) := (steps P).toSubmodule ⊓ ⨅ (W) (_ : IsDivisor W), (grade P (j + 1)).comap (eval W)
  have mem {j Z} : Z ∈ T j ↔ Step Z ∧ ∀ W, IsDivisor W → eval W Z ∈ grade P (j + 1) := by simp only [T, Submodule.mem_inf, Submodule.mem_iInf]; rfl
  suffices ∀ k j, ∀ Z ∈ T j, Z * Loc.part k (X i) ∈ T (j + k) by
    simpa [g.part] using (mem.1 (this k 0 1 (mem.2 ⟨.one, fun W d => eval_one' (W := W) ▸ cl_mem_grade (d.max .zero)⟩))).2 W d
  have base {l Y} (g : Homog l Y) (h : ∀ j, ∀ Z ∈ T j, Z * Y ∈ T (j + l)) (k j Z) (m : Z ∈ T j) : Z * Loc.part k Y ∈ T (j + k) := by
    rw [g.part]; split_ifs with e
    exacts [e ▸ h j Z m, by simp]
  clear g
  induction h with
  | const b => exact base (.lab _) fun j Z m => by beta_reduce; rw [mul_comm, ← Algebra.smul_def]; exact Submodule.smul_mem _ _ m
  | dv a =>
    refine base (.dv _) fun j Z m => mem.2 ⟨(mem.1 m).1.mul (.dv _), fun W d => ?_⟩
    rw [eval_mul_divisor (mem.1 m).1]; exact mul_mem_grade ((mem.1 m).2 W d) (cl_mem_grade (a.divisor i))
  | cut a =>
    refine base (.cut _) fun j Z m => mem.2 ⟨(mem.1 m).1.mul (.cut _), fun W d => ?_⟩
    rw [mul_comm, eval_cut_mul]; exact (mem.1 m).2 _ (d.min (a.divisor i))
  | add _ _ a b => intro k j Z m; rw [map_add, mul_add]; exact add_mem (a k j Z m) (b k j Z m)
  | mul _ _ a b =>
    intro k j Z m
    rw [Loc.part_mul, mul_sum]
    exact sum_mem fun x e => by rw [← mem_antidiagonal.1 e, ← add_assoc, ← mul_assoc]; exact b _ _ _ (a _ j Z m)
  | sum_finset _ _ a => intro k j Z m; rw [map_sum, mul_sum]; exact sum_mem fun x e => a (i := ⟨i, x, e⟩) k j Z m

end Solid

theorem Tame.exists_part (h : 𝒯.Tame X) (k) : ∃ Y, 𝒯.Solid Y ∧ (𝒯.Null fun i => Loc.part k (X i) - Y i) ∧ ∀ i, Homog k (Y i) := by
  have base {ι} {R : ι → ℝ} {𝒯 : Theory R P} {X Y : ι → Loc P} {l} (x : ∀ i, Homog l (X i)) (y : ∀ i, Homog l (Y i)) (s : 𝒯.Solid Y)
      (e : 𝒯.Null fun i => X i - Y i) (k) : ∃ Y, 𝒯.Solid Y ∧ (𝒯.Null fun i => Loc.part k (X i) - Y i) ∧ ∀ i, Homog k (Y i) := by
    simp only [(x _).part]; split_ifs with h
    exacts [⟨Y, s, e, h ▸ y⟩, ⟨_, .zero, Null.zero.congr (by simp), fun _ => .zero⟩]
  induction h generalizing k with
  | const b => exact base (fun _ => .lab _) (fun _ => .lab _) (.const b) (Null.zero.congr fun _ => (sub_self _).symm) k
  | dv g => obtain ⟨v, a, e⟩ := g; exact base (fun _ => .dv _) (fun _ => .dv _) (.dv a) (.near e) k
  | cut g =>
    obtain ⟨v, a, e, z⟩ := g.good.exists_nonneg g.nonneg
    exact base (fun _ => .cut _) (fun _ => .cut _) (.cut a (g.vertical.near e.symm) z) (.layer g ⟨a.good, g.vertical.near e.symm, fun i p _ => z i p⟩ e) k
  | faint f => exact base (fun _ => .lab _) (fun _ => .zero) .zero ((Null.faint f).congr (by simp)) k
  | dead s d => exact ⟨_, .zero, .of_lives (.dead (fun i => ((s i).part k).sub .zero) fun i => by simp only [sub_zero, Loc.pull_part, d i, map_zero]), fun _ => .zero⟩
  | add _ _ a b =>
    obtain ⟨⟨Y, s, e, g⟩, Y', s', e', g'⟩ := And.intro (a k) (b k)
    exact ⟨_, s.add s', (e.add e').congr fun i => by rw [map_add]; ring, fun i => (g i).add (g' i)⟩
  | mul _ _ a b =>
    choose Y s e g using a
    choose Y' s' e' g' using b
    refine ⟨_, .sum (s := antidiagonal k) fun x _ => (s x.1).mul (s' x.2), ?_, fun i => .sum fun x m => ((g _ i).mul (g' _ i)).cast (mem_antidiagonal.1 m)⟩
    refine (Null.sum (s := antidiagonal k) fun x _ => ((e x.1).mul ((e' x.2).tame.add (s' x.2).tame)).add ((e' x.2).mul (s x.1).tame)).congr fun i => ?_
    rw [Loc.part_mul, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
  | @sum_finset _ _ _ _ t X b _ a =>
    obtain ⟨Y, s, e, g⟩ := a k
    have b' := b.congr (f' := fun i => (#(t i).attach : ℝ)) (by simp)
    refine ⟨_, .sum_finset (X := fun i a => Y ⟨i, a⟩) b' (s.comp fun x : Σ i, (t i).attach => ⟨x.1, x.2⟩), ?_, fun i => .sum fun _ _ => g _⟩
    refine (Null.sum_finset (X := fun i (a : t i) => Loc.part k (X i a) - Y ⟨i, a⟩) b' (e.comp fun x : Σ i, (t i).attach => ⟨x.1, x.2⟩)).congr fun i => ?_
    rw [sum_sub_distrib, map_sum, ← sum_attach (t i)]

theorem Tame.exists_whole (h : 𝒯.Tame X) : ∃ Y, 𝒯.Solid Y ∧ 𝒯.Null fun i => X i - Y i := by
  induction h with
  | const b => exact ⟨_, .const b, Null.zero.congr fun _ => (sub_self _).symm⟩
  | dv g => obtain ⟨v, a, e⟩ := g; exact ⟨_, .dv a, .near e⟩
  | cut g =>
    obtain ⟨v, a, e, z⟩ := g.good.exists_nonneg g.nonneg
    exact ⟨_, .cut a (g.vertical.near e.symm) z, .layer g ⟨a.good, g.vertical.near e.symm, fun i p _ => z i p⟩ e⟩
  | faint f => exact ⟨_, .zero, (Null.faint f).congr (by simp)⟩
  | dead s d => exact ⟨_, .zero, (Null.of_lives (.dead s d)).congr (by simp)⟩
  | add _ _ a b => obtain ⟨⟨Y, s, e⟩, Y', s', e'⟩ := And.intro a b; exact ⟨_, s.add s', (e.add e').congr fun i => by ring⟩
  | mul _ t a b => obtain ⟨⟨Y, s, e⟩, Y', s', e'⟩ := And.intro a b; exact ⟨_, s.mul s', ((e.mul t).add (e'.mul s.tame)).congr fun i => by ring⟩
  | @sum_finset _ _ _ _ t X b _ a =>
    obtain ⟨Y, s, e⟩ := a
    have b' := b.congr (f' := fun i => (#(t i).attach : ℝ)) (by simp)
    refine ⟨_, .sum_finset (X := fun i a => Y ⟨i, a⟩) b' (s.comp fun x : Σ i, (t i).attach => ⟨x.1, x.2⟩), ?_⟩
    refine (Null.sum_finset (X := fun i (a : t i) => X i a - Y ⟨i, a⟩) b' (e.comp fun x : Σ i, (t i).attach => ⟨x.1, x.2⟩)).congr fun i => ?_
    rw [sum_sub_distrib, sum_attach]

theorem Tame.exists_solid (h : 𝒯.Tame X) :
    ∃ Y, 𝒯.Solid Y ∧ (𝒯.Null fun i => X i - Y i) ∧ ∀ k, (∀ i, Homog k (X i)) → ∀ i, Homog k (Y i) := by
  by_cases z : ∀ i, X i = 0
  · exact ⟨_, .zero, Null.zero.congr (by simp [z]), fun _ _ _ => .zero⟩
  by_cases g : ∃ k, ∀ i, Homog k (X i)
  · obtain ⟨k, g⟩ := g
    obtain ⟨Y, s, e, y⟩ := h.exists_part k
    refine ⟨Y, s, e.congr fun i => by simp [(g i).part], fun j f => ?_⟩
    rwa [show j = k from by_contra fun no => z fun i => by simpa [(g i).part, no] using (f i).part k]
  exact h.exists_whole.imp fun _ h => ⟨h.1, h.2, fun k f => (g ⟨k, f⟩).elim⟩

end Theory
end GaussianTensorProducts
