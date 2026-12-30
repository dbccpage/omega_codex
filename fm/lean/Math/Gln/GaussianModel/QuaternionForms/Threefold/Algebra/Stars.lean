import Gln.GaussianModel.QuaternionForms.Threefold.Algebra.Form
import Gln.GaussianModel.QuaternionForms.Threefold.Algebra.ProductOfCuts

noncomputable section
namespace QuaternionForms
open Walls Circles Set Function Filter Topology MeasureTheory
open scoped ENNReal NNReal Quaternion

variable {B B' B'' R R' R'' ι ι' ι'' : Type} [NRing B] [NRing R] [Fintype ι] [NRing B'] [NRing R'] [Fintype ι'] [NRing B''] [NRing R''] [Fintype ι'']

variable {y : Pt B} [y.IsAnchored]

namespace Walls.Circles
variable {J : Type} [DecidableEq J] {F : Family J y} {m : J} {η : J → (F.V m).X → ℝ} {η' : ∀ j, (F.V j).X → ℝ}

def Family.Ω (F : Family J y) (j) (f g : (F.V j).X → ℝ) : ℍ := value y (circ (F.V j) (F.c j) (F.φ j) f g)

variable (η η') in
def rays {X : Type} (p : ∀ j, X → (F.V j).X) (s : Finset J) : Multiset (Form X) := s.val.map fun j => .sq (η j ∘ p m - η' j ∘ p j)

variable (η η') in
def starFormThroughIndex (f g : ∀ j, (F.V j).X → ℝ) (j k : J) : ℍ :=
  if j = m then if k = m then F.Ω m (f m) (g m) else F.Ω m (f m) (η k) * F.Ω k (η' k) (g k)
  else if k = m then F.Ω j (f j) (η' j) * F.Ω m (η j) (g m)
  else if j = k then (F.Ω m (η j) (η j)).re • F.Ω j (f j) (g j)
  else F.Ω j (f j) (η' j) * F.Ω m (η j) (η k) * F.Ω k (η' k) (g k)

theorem exists_star (n : ∀ j, (F.c j).card + 1 = (F.V j).dim) (a : ∀ j ≠ m, F.Smooth m (η j) ∧ F.Smooth j (η' j)) (s : Finset J) (z : m ∉ s) :
    ∃ P p Φ C, Part F (insert m s) P p Φ C ∧
    (rays η η' p s + C).card + 1 = P.dim ∧ Tests P.H Φ (rays η η' p s + C) ∧ ∀ j ∈ insert m s, ∀ f : ∀ j, (F.V j).X → ℝ, F.Smooth j (f j) →
      (∀ k ∈ insert m s, ∀ g : ∀ j, (F.V j).X → ℝ, F.Smooth k (g k) → value y (circ P (rays η η' p s + C) Φ (f j ∘ p j) (g k ∘ p k)) =
        (∏ i ∈ s \ {j, k}, (F.Ω i (η' i) (η' i)).re) • starFormThroughIndex η η' f g j k) ∧
      P.I Φ (.hess (f j ∘ p j) ::ₘ (rays η η' p s + C)) = (∏ i ∈ s \ {j}, (F.Ω i (η' i) (η' i)).re) * (if j = m then 1 else (F.Ω m (η j) (η j)).re) *
        (F.V j).I (F.φ j) (.hess (f j) ::ₘ F.c j) := by
  induction s using Finset.induction with
  | empty =>
    obtain ⟨p, h, e⟩ := Part.single F m
    exact ⟨_, p, _, _, h, by simpa [rays] using n m, by simpa [rays] using F.testsFamily m, by simp [rays, e, starFormThroughIndex, Family.Ω]⟩
  | insert l s ls i => ?_
  obtain ⟨ml, ms⟩ := not_or.1 (mt Finset.mem_insert.2 z)
  have lm := Ne.symm ml
  obtain ⟨P, p, Φ, C, h, d, t, i⟩ := i ms
  obtain ⟨p', h', e⟩ := Part.single F l
  obtain ⟨Q, u, u', k, -⟩ := exists_pair P (F.V l)
  obtain ⟨q, H, old, new⟩ := h.union h' (by simp [lm, ls]) k
  simp only [Finset.mem_singleton, forall_eq, e, id_comp] at new
  have mm := s.mem_insert_self m
  obtain ⟨α, β⟩ := a l lm
  have γ := h.smooth mm α
  have E : rays η η' q (insert l s) + (C.map (.comap u) + (F.c l).map (.comap u')) =
      .sq ((η l ∘ p m) ∘ u - η' l ∘ u') ::ₘ ((rays η η' p s + C).map (.comap u) + (F.c l).map (.comap u')) := by
    simp only [rays, Finset.insert_val_of_notMem ls, Multiset.map_cons, Multiset.cons_add, old m mm, new, Multiset.map_add, Multiset.map_map, add_assoc]
    congr 2
    exact Multiset.map_congr rfl fun j i => by rw [old j (Finset.mem_insert_of_mem i)]; rfl
  have δ : SmoothOn Q.H ((η l ∘ p m) ∘ u - η' l ∘ u') (tsupport (Φ ∘ u * F.φ l ∘ u')) := fun x i => (u.left γ x i).sub (u'.right β x i)
  refine ⟨Q, q, _, _, (by ext; simp : insert m s ∪ {l} = insert m (insert l s)) ▸ H, ?_⟩
  rw [E]
  refine ⟨by simp only [Multiset.card_cons, Multiset.card_map, Multiset.card_add, k.dim, ← d, ← n l]; ring, tmul δ δ (k.tests_mul_comp t (F.testsFamily l)), ?_⟩
  obtain ⟨θ, o⟩ : ∃ θ : ∀ j, (F.V j).X → ℝ, θ m = η l := ⟨update 0 m (η l), update_self ..⟩
  have c := (i m mm θ (o ▸ α)).1
  have cc := c m mm θ (o ▸ α)
  rw [o] at c cc
  have ne {j} (h : j ∈ insert m s) : j ≠ l ∧ l ≠ j := by constructor <;> rintro rfl <;> simp [lm, ls] at h
  have s₁ (j) : s \ {j, m} = s \ {j} := by rw [Finset.pair_comm, Finset.sdiff_insert_of_notMem ms]
  have s₂ (j) : s \ {j, l} = s \ {j} := by rw [Finset.pair_comm, Finset.sdiff_insert_of_notMem ls]
  have s₃ : s \ {l} = s \ {m} := by simp [Finset.sdiff_singleton_eq_erase, ls, ms]
  simp only [Finset.insert_comm m l, Finset.forall_mem_insert l]
  refine ⟨fun f x => ⟨⟨fun g w => ?_, fun j r g w => ?_⟩, ?_⟩, fun j r f x => ⟨⟨fun g w => ?_, fun j' r' g w => ?_⟩, ?_⟩⟩
  · rw [new, isValue.right k t (F.testsFamily l) γ β (n l) x w, cc]
    simp [starFormThroughIndex, lm, Finset.insert_sdiff_of_mem, s₃, mul_smul, Family.Ω, o]
  · rw [new, old j r, ← comp_assoc (g j), isValue.mixed' k t (F.testsFamily l) γ β d (n l) x (h.smooth r w), c j r g w]
    simp [starFormThroughIndex, lm, ne r, Finset.insert_sdiff_of_mem, Finset.sdiff_insert_of_notMem, ls, ms, o, Family.Ω, mul_assoc]
  · rw [new, k.hess' t (F.testsFamily l) γ β (n l) x, show P.I Φ _ = _ from (isValue.trace ⟨P, _, Φ, _, _, t, γ, γ⟩).symm, Symbol.circ, cc]
    simp [starFormThroughIndex, lm, Finset.insert_sdiff_of_mem, s₃, o]
  · rw [new, old j r, ← comp_assoc (f j), isValue.mixed k t (F.testsFamily l) γ β d (n l) (h.smooth r x) w, ← o, (i j r f x).1 m mm θ (o ▸ α)]
    simp [starFormThroughIndex, lm, ne r, Finset.insert_sdiff_of_mem, s₁, s₂, o, Family.Ω]
  · rw [old j r, old j' r', ← comp_assoc (f j), ← comp_assoc (g j'), isValue.left k t (F.testsFamily l) γ β d (h.smooth r x) (h.smooth r' w),
      (i j r f x).1 j' r' g w]
    simp [Finset.insert_sdiff_of_notMem, ne r, ne r', ls, mul_smul, Family.Ω]
  · rw [old j r, ← comp_assoc (f j), k.hess t (F.testsFamily l) γ β d (h.smooth r x), (i j r f x).2,
      show (F.V l).I _ _ = _ from (isValue.trace ⟨_, _, _, _, _, F.testsFamily l, β, β⟩).symm]
    simp [Finset.insert_sdiff_of_notMem, ne r, ls, Symbol.circ, Family.Ω, mul_assoc]

theorem Part.star [HasConst B] [Fintype J] {P p Φ C} (h : Part F .univ P p Φ C) (n : ∀ j, (F.c j).card + 1 = (F.V j).dim)
    (a : ∀ j ≠ m, F.Smooth m (η j) ∧ F.Smooth j (η' j)) (f : ∀ j, (F.V j).X → ℝ) {j} (x : F.Smooth j (f j)) :
    (∀ k (g : ∀ j, (F.V j).X → ℝ), F.Smooth k (g k) →
      value y (circ P (rays η η' p {m}ᶜ + C) Φ (f j ∘ p j) (g k ∘ p k)) = starForm F.Ω m η η' f g j k) ∧
    P.I Φ (.hess (f j ∘ p j) ::ₘ (rays η η' p {m}ᶜ + C)) = (∏ i ∈ {m, j}ᶜ, (F.Ω i (η' i) (η' i)).re) * (if j = m then 1 else (F.Ω m (η j) (η j)).re) *
      (F.V j).I (F.φ j) (.hess (f j) ::ₘ F.c j) := by
  obtain ⟨Q, r, Ψ, E, q, U⟩ := Part.universal F
  have sm {j f} := q.smooth (f := f) (Finset.mem_univ j)
  have t : Tests Q.H Ψ (rays η η' r {m}ᶜ + E) := tests_add_iff.2 ⟨⟨q.testsPart.1, Multiset.forall_mem_map_iff.2 fun j i x k =>
    have a := a j (by simpa using i)
    have s := (sm a.1 x k).sub (sm a.2 x k)
    ⟨s, s⟩⟩, q.testsPart⟩
  have key {P p Φ C} (h : Part F .univ P p Φ C) : (∀ k g, F.Smooth k g →
      circ P (rays η η' p {m}ᶜ + C) Φ (f j ∘ p j) (g ∘ p k) = circ Q (rays η η' r {m}ᶜ + E) Ψ (f j ∘ r j) (g ∘ r k)) ∧
      P.I Φ (.hess (f j ∘ p j) ::ₘ (rays η η' p {m}ᶜ + C)) = Q.I Ψ (.hess (f j ∘ r j) ::ₘ (rays η η' r {m}ᶜ + E)) := by
    obtain ⟨u, d, rfl, rfl, rfl⟩ := U h
    rw [show rays η η' (r · ∘ u) {m}ᶜ = (rays η η' r {m}ᶜ).map (.comap u) from (Multiset.map_map (Form.comap u) _ _).symm ▸ rfl, ← Multiset.map_add]
    refine ⟨fun k g w => Symbol.SymbolExtends.circ_eq (a := ⟨Q, _, Ψ, _, _, t, sm x, sm w⟩) ⟨P, u, d, rfl⟩, ?_⟩
    rw [← u.inter d (tests_hessian_cons (sm x) t), Multiset.map_cons]
    rfl
  obtain ⟨P', p', Φ', C', h', -, -, i⟩ := exists_star n a {m}ᶜ (by simp)
  rw [Finset.insert_compl_self] at h'
  have s (t : Finset J) : {m}ᶜ \ t = (insert m t)ᶜ := by ext; simp
  replace i := i j (by simp) f x
  refine ⟨fun k g w => ?_, by rw [(key h).2, ← (key h').2, i.2, s]⟩
  rw [(key h).1 k _ w, ← (key h').1 k _ w, i.1 k (by simp) g w, s]
  rfl

end Walls.Circles

namespace Variety
variable {P : Variety B R' ι'}

namespace Hom.Indep
variable {Z : Variety B R ι} {Y : Variety B R'' ι''} {π : Z.Hom P} {σ : Y.Hom P} (h : π.Indep σ) (s : ∀ l, l ∈ range π.line ∨ l ∈ range σ.line)
  (b : π.base = .id B) (b' : σ.base = .id B) (e : y.comap π.base = y) (e' : y.comap σ.base = y) {c : Multiset (Form (Z.space y))}
  {c' : Multiset (Form (Y.space y))}
include h s b b'

theorem inter_circle {φ φ' f g f' g'} (t : Tests (Z.coords y) φ (.mul f g ::ₘ c)) (t' : Tests (Y.coords y) φ' (.mul f' g' ::ₘ c')) :
    P.inter y (φ ∘ π.map e * φ' ∘ σ.map e') (.mul (g ∘ π.map e) (f' ∘ σ.map e') ::ₘ .mul (f ∘ π.map e) (g' ∘ σ.map e') ::ₘ
      (c.map (.comap (π.map e)) + c'.map (.comap (σ.map e')))) = -(Z.Ω y c φ f g * Y.Ω y c' φ' f' g').re / 2 := by
  have k : IsPair (V := ⟨Z⟩) (W := ⟨Y⟩) (P := ⟨P⟩) ⟨π, b, e⟩ ⟨σ, b', e'⟩ := .of_cover h s
  refine ((symbol Z t).Γ_mul (symbol Y t') k).symm.trans ?_
  rw [← isValue.trace, isValue.mul, map_smul, Ω_eq, Ω_eq]
  exact (by intro x; simp; ring : ∀ x : ℝ, (-1 / 2 : ℝ) • x = -x / 2) _

theorem isFibreProduct {U U' U'' c'' η η'} (n : c.card + 1 = Fintype.card ι) (o : IsRegion (Z.coords y) U) (p : IsCut (Z.coords y) c U)
    (o' : IsRegion (Y.coords y) U')
    (p' : IsCut (Y.coords y) c' U') (o'' : IsRegion (P.coords y) U'') (p'' : IsCut (P.coords y) c'' U'') (a : SmoothOn (Z.coords y) η U)
    (a' : SmoothOn (Y.coords y) η' U') (k : c'' = .sq (η ∘ π.map e - η' ∘ σ.map e') ::ₘ (c.map (.comap (π.map e)) + c'.map (.comap (σ.map e'))))
    (l : π.map e ⁻¹' U ∩ σ.map e' ⁻¹' U' ⊆ U'') : (P.cut o'' p'').IsFibreProduct (Z.cut o p) (Y.cut o' p') (π.map e) (σ.map e') η η' := by
  subst k
  have k : IsPair (V := ⟨Z⟩) (W := ⟨Y⟩) (P := ⟨P⟩) ⟨π, b, e⟩ ⟨σ, b', e'⟩ := .of_cover h s
  refine ⟨π.pulls e, σ.pulls e', k.isProperMap, l, a, a', ?_, ?_, ?_⟩
  all_goals
    intro φ φ' f g t t' x w
    have α : SmoothOn (Z.coords y) η (tsupport φ) := fun x m => a x (t.2 m)
    have β : SmoothOn (Y.coords y) η' (tsupport φ') := fun x m => a' x (t'.2 m)
    replace t := tests_of_isCut_of_testOn p t
    replace t' := tests_of_isCut_of_testOn p' t'
    let u : Map (y := y) ⟨Z⟩ ⟨P⟩ := ⟨π, b, e⟩
    let u' : Map (y := y) ⟨Y⟩ ⟨P⟩ := ⟨σ, b', e'⟩
    have δ : SmoothOn (P.coords y) (η ∘ u - η' ∘ u') (tsupport (φ ∘ u * φ' ∘ u')) := fun x i => (u.left α x i).sub (u'.right β x i)
    have T := tmul δ δ (k.tests_mul_comp t t')
    have d : Fintype.card ι' = Fintype.card ι + Fintype.card ι'' := k.dim
    simp only [cut_Ω, cut_Δ]
  · exact ⟨by simp only [Ω_eq]; exact isValue.left k t t' α β n x w, Y.re_Ω (tmul β β t') ▸ k.hess t t' α β n x⟩
  all_goals by_cases n' : c'.card + 1 = Fintype.card ι''
  · exact ⟨by simp only [Ω_eq]; exact isValue.right k t t' α β n' x w, Z.re_Ω (tmul α α t) ▸ k.hess' t t' α β n' x⟩
  · rw [Y.Ω_of_card (tmul x w t') n', (Y.isInter y).card (by simpa), smul_zero, mul_zero]
    exact ⟨P.Ω_of_card (tmul (u'.right x) (u'.right w) T) (by simp; omega), (P.isInter y).card (by simp; omega)⟩
  · simp only [Ω_eq]
    exact isValue.mixed k t t' α β n n' x w
  · rw [Y.Ω_of_card (tmul β w t') n', mul_zero]
    exact P.Ω_of_card (tmul (u.left x) (u'.right w) T) (by simp; omega)

end Hom.Indep

namespace IsProduct
variable {J : Type} [Fintype J] [DecidableEq J] {S I : J → Type} [∀ j, NRing (S j)] [∀ j, Fintype (I j)] {Z : ∀ j, Variety B (S j) (I j)}
  {π : ∀ j, (Z j).Hom P} (h : IsProduct π) (b : ∀ j, (π j).base = .id B) (e : ∀ j, y.comap (π j).base = y) {c : ∀ j, Multiset (Form ((Z j).space y))}
include h b

theorem isStar {V : ∀ j, Set ((Z j).space y)} {U c'} {m : J} {η : J → (Z m).space y → ℝ} {η' : ∀ j, (Z j).space y → ℝ}
    (n : ∀ j, (c j).card + 1 = Fintype.card (I j)) (o : ∀ j, IsRegion ((Z j).coords y) (V j)) (p : ∀ j, IsCut ((Z j).coords y) (c j) (V j))
    (o' : IsRegion (P.coords y) U) (p' : IsCut (P.coords y) c' U)
    (a : ∀ j ≠ m, SmoothOn ((Z m).coords y) (η j) (V m) ∧ SmoothOn ((Z j).coords y) (η' j) (V j))
    (k : c' = ({m}ᶜ : Finset J).val.map (fun j => .sq (η j ∘ (π m).map (e m) - η' j ∘ (π j).map (e j))) + ∑ j, (c j).map (.comap ((π j).map (e j))))
    (l : ∀ x, (∀ j, (π j).map (e j) x ∈ V j) → x ∈ U) :
    (P.cut o' p').IsStar (fun j => (Z j).cut (o j) (p j)) (fun j => (π j).map (e j)) m η η' := by
  subst k
  have := P.hasConst_base
  have key {φ : ∀ j, (Z j).space y → ℝ} (t : ∀ j, TestOn (φ j) (V j)) (f j) :=
    (Part.of_isProduct (P := ⟨P⟩) ⟨fun j => ⟨Z j⟩, c, φ, fun j => tests_of_isCut_of_testOn (p j) (t j)⟩ (fun j => ⟨π j, b j, e j⟩) h).star (m := m) (η := η) (η' := η')
      (j := j) n (fun j z => ⟨fun x i => (a j z).1 x ((t m).2 i), fun x i => (a j z).2 x ((t j).2 i)⟩) f
  have E (j φ) : (Z j).Ω y (c j) φ = fun f g => value y (circ ⟨Z j⟩ (c j) φ f g) := funext₂ (Ω_eq _ _ _)
  refine ⟨fun j => (π j).pulls _, h.isProperMap e, l _, a _, fun {φ f g} j k t x w => ?_, fun {φ j f} t x => ?_⟩ <;> simp only [cut_Ω, cut_Δ, E, Ω_eq]
  · exact (key t f j x).1 k g w
  · obtain ⟨f, rfl⟩ : ∃ θ : ∀ j, (Z j).space y → ℝ, θ j = f := ⟨update 0 j f, update_self ..⟩
    exact (key t f j x).2

end IsProduct
end Variety
end QuaternionForms
