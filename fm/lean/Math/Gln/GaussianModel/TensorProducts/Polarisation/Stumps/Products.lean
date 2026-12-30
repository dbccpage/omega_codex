import Gln.GaussianModel.TensorProducts.Polarisation.DominatedProducts
import Gln.GaussianModel.TensorProducts.LocalCalculus.Uniform

noncomputable section
namespace GaussianTensorProducts.Polar
open Grand.Limit Finset

theorem Sums.mul_sums {M : Type*} [CommRing M] [Algebra ℂ M] {S T U : Set M} {k l : ℝ} {x y : M} (a : Sums S k x) (b : Sums T l y)
    (h : ∀ x ∈ S, ∀ y ∈ T, x * y ∈ U) : Sums U (k * l) (x * y) :=
  a.map (.mulRight ℂ y) b.nonneg fun x m => (b.mul_right fun y n => mul_comm x y ▸ h x m y n).congr (mul_comm ..)

theorem Sums.image {M N : Type*} [CommRing M] [Algebra ℂ M] [CommRing N] [Algebra ℂ N] {S : Set M} {T : Set N} {k : ℝ} {x : M} (h : Sums S k x)
    (f : M →ₗ[ℂ] N) (m : ∀ x ∈ S, f x ∈ T) : Sums T k (f x) := by
  induction h with
  | zero => simpa using .zero
  | of d k => simpa using .of d (m _ k)
  | add _ _ a b => simpa using a.add b
  | le _ e a => exact a.le e

namespace StumpDivisorAction
section
variable {P : Type} [Divisors P] {K K' B H W : P → ℝ} {Q Q' : ℝ} {X Y : Loc P} {s t : Finset (P → ℝ)}

def factors (K : P → ℝ) : Submonoid (Loc P) := .closure (dv '' {u | Dominates K u})
def cutProducts (K : P → ℝ) (s : Finset (P → ℝ)) : Set (Loc P) := {X | ∃ U ∈ s, ∃ η ∈ factors K, X = cut U * η}

def Expands (K B : P → ℝ) (Q : ℝ) (X : Loc P) : Prop :=
  ∃ s : Finset (P → ℝ), #s ≤ Q ∧ (∀ U ∈ s, 0 ≤ U ∧ U ≤ B ∧ IsConvex fun p => K p - U p) ∧ Sums (cutProducts K s) Q (cut B * X)

namespace Expands

theorem mono (k : IsConvex fun p => K' p - K p) : Expands K B Q X → Expands K' B Q X
  | ⟨s, c, h, x⟩ => ⟨s, c, fun U m => ⟨(h U m).1, (h U m).2.1, (k.add (h U m).2.2).congr (by simp)⟩,
    x.mono fun _ ⟨U, m, η, f, e⟩ => ⟨U, m, η, Submonoid.closure_mono (Set.image_mono fun _ d => Dominates.mono d k) f, e⟩⟩

theorem le (l : Q ≤ Q') : Expands K B Q X → Expands K B Q' X | ⟨s, c, h, x⟩ => ⟨s, c.trans l, h, x.le l⟩

theorem single {U η} (c : ℂ) (z : 0 ≤ U) (l : U ≤ B) (k : IsConvex fun p => K p - U p) (m : η ∈ factors K) (e : cut B * X = c • (cut U * η)) :
    Expands K B (max 1 ‖c‖) X := ⟨{U}, by simp, by simpa using ⟨z, l, k⟩, e ▸ .of c ⟨U, mem_singleton_self _, η, m, rfl⟩⟩

open Classical in
theorem add : Expands K B Q X → Expands K B Q' Y → Expands K B (Q + Q') (X + Y)
  | ⟨s, c, h, x⟩, ⟨t, d, k, y⟩ => ⟨s ∪ t, by grw [card_union_le, Nat.cast_add, c, d], forall_mem_union.2 ⟨h, k⟩,
    ((x.mono (T := cutProducts K (s ∪ t)) fun _ ⟨U, m, e⟩ => ⟨U, mem_union_left _ m, e⟩).add (y.mono fun _ ⟨U, m, e⟩ => ⟨U, mem_union_right _ m, e⟩)).congr (mul_add ..).symm⟩

open Classical in
theorem mul : Expands K B Q X → Expands K B Q' Y → Expands K B (Q * Q') (X * Y)
  | ⟨s, c, h, x⟩, ⟨t, d, k, y⟩ => by
    have := x.nonneg
    refine ⟨image₂ (· ⊓ ·) s t, by grw [card_image₂_le, Nat.cast_mul, c, d], forall_mem_image₂.2 fun U m V n => ⟨le_inf (h U m).1 (k V n).1,
      inf_le_left.trans (h U m).2.1, ((h U m).2.2.max (k V n).2.2).congr fun _ => max_sub_sub_left ..⟩, (x.mul_sums y ?_).congr ?_⟩
    · rintro _ ⟨U, m, η, f, rfl⟩ _ ⟨V, n, ζ, g, rfl⟩
      exact ⟨_, mem_image₂_of_mem m n, _, mul_mem f g, by rw [mul_mul_mul_comm, ← cut_min]; rfl⟩
    · rw [mul_mul_mul_comm, cut_mul_self]

theorem sum {A : Type} {s : Finset A} {X : A → Loc P} (h : ∀ a ∈ s, Expands K B Q (X a)) : Expands K B (#s * Q) (∑ a ∈ s, X a) := by
  induction s using cons_induction with
  | empty => exact ⟨∅, by simp, by simp, by simpa using .zero⟩
  | cons a s _ ih => rw [forall_mem_cons] at h; rw [sum_cons, card_cons]; exact (h.1.add (ih h.2)).le (by push_cast; linarith)

end Expands

end

section
variable {I P : Type} {n : I → ℕ} [Fintype I] [Setting I n P] {K H W : P → ℝ}

theorem eval_brick {S : Set P} {U η} (z : 0 ≤ W) (o : 0 ≤ U) (m : η ∈ factors K) (h : ∀ u, Dominates K u → Beside H S u) :
    ∃ x ∈ monomials H S, eval W (cut U * η) = cl (fun p => min (W p) (U p)) * x := by
  rw [eval_cut_mul]
  suffices Step η ∧ _ from this.2
  induction m using Submonoid.closure_induction_right with
  | one => exact ⟨.one, 1, one_mem _, (eval_one (le_inf z o)).trans (mul_one _).symm⟩
  | mul_right η _ _ m ih =>
    obtain ⟨⟨u, d, rfl⟩, s, x, k, e⟩ := And.intro m ih
    exact ⟨s.mul (.dv u), _, mul_mem k (h u d).mem, by rw [eval_mul_divisor s, e, mul_assoc]⟩

end

variable {I P ι : Type} {n : I → ℕ} [Fintype I] [Setting I n P] {R : ι → ℝ} {𝒯 : Theory R P} {B : ι → P → ℝ} {X : ι → Loc P}

theorem exists_standard {A : ι → Type} {s : ∀ i, Finset (A i)} {K} (b : Bounded R fun i => (#(s i) : ℝ)) (h : (𝒯.terms s).Standard K) :
    ∃ H, 𝒯.Standard H ∧ ∀ x, IsConvex fun p => H x.1 p - K x p := by
  classical
  refine ⟨_, .sum_finset (s := fun i => (univ : Finset (s i))) (u := fun i a => K ⟨i, a⟩) (by simpa using b) (h.comp fun x : Σ i, (univ : Finset (s i)) => ⟨x.1, x.2.1⟩), fun x => ?_⟩
  exact (IsConvex.sum (s := univ.erase x.2) fun a _ => h.convex ⟨x.1, a⟩).congr fun p => sum_erase_eq_sub (mem_univ _)

theorem exists_expands (h : 𝒯.Solid X) (b : 𝒯.Actual B) (z : ∀ i p, 0 ≤ B i p) :
    ∃ (K : _) (Q : ι → ℝ), 𝒯.Standard K ∧ Bounded R Q ∧ ∀ i, Expands (K i) (B i) (Q i) (X i) := by
  induction h with
  | const c =>
    obtain ⟨K, k, d⟩ := b.dominated
    exact ⟨K, _, k, (Bounded.const 1).max c.norm, fun i => .single _ (z i) le_rfl (d i).2 (one_mem _) (by rw [mul_one, Algebra.smul_def, mul_comm])⟩
  | @dv _ _ _ u a =>
    obtain ⟨⟨K, k, d⟩, K', k', d'⟩ := And.intro b.dominated a.dominated
    exact ⟨_, _, k.add k', .const _, fun i => .single 1 (z i) le_rfl ((d i).add_convex (k'.convex i)).2
      (Submonoid.subset_closure ⟨u i, (k.convex i).add_dominates (d' i), rfl⟩) (one_smul ..).symm⟩
  | @cut _ _ _ U a _ o =>
    obtain ⟨⟨K, k, d⟩, K', k', d'⟩ := And.intro b.dominated a.dominated
    exact ⟨_, _, k.add k', .const _, fun i => .single (U := fun p => min (B i p) (U i p)) 1 (fun p => le_min (z i p) (o i p)) (fun _ => min_le_left ..)
      ((((d i).add_convex (k'.convex i)).2.max ((k.convex i).add_dominates (d' i)).2).congr fun _ => max_sub_sub_left ..) (one_mem _) (by simp [cut_min])⟩
  | add _ _ x y =>
    obtain ⟨⟨K, Q, k, q, x⟩, K', Q', k', q', y⟩ := And.intro (x b z) (y b z)
    exact ⟨_, _, k.add k', q.add q', fun i => ((x i).mono (by simpa using k'.convex i)).add ((y i).mono (by simpa using k.convex i))⟩
  | mul _ _ x y =>
    obtain ⟨⟨K, Q, k, q, x⟩, K', Q', k', q', y⟩ := And.intro (x b z) (y b z)
    exact ⟨_, _, k.add k', q.mul q', fun i => ((x i).mono (by simpa using k'.convex i)).mul ((y i).mono (by simpa using k.convex i))⟩
  | @sum_finset _ R _ _ s _ c _ x =>
    obtain ⟨K, Q, k, q, x⟩ := x (b.comp Sigma.fst) fun _ => z _
    obtain ⟨⟨H, h, l⟩, M, m, -, le⟩ := And.intro (exists_standard c k) (q.exists_uniform (R := R) Sigma.fst)
    exact ⟨H, _, h, c.mul m, fun i => .sum fun a m => ((x ⟨i, a, m⟩).mono (l ⟨i, a, m⟩)).le (le_of_abs_le (le ⟨i, a, m⟩))⟩

end StumpDivisorAction

variable {I P ι : Type} {n : I → ℕ} [Fintype I] [Setting I n P] {R : ι → ℝ} {𝒯 : Theory R P} {B : ι → P → ℝ} {X : ι → Loc P} {s : ι → Finset (P → ℝ)}

theorem StumpDivisorAction.exists_dominates {u : (Σ i, s i) → P → ℝ} (b : Bounded R fun i => (#(s i) : ℝ)) (h : (𝒯.terms s).Actual u) :
    ∃ K, 𝒯.Standard K ∧ ∀ x, Dominates (K x.1) (u x) :=
  let ⟨_, k, d⟩ := h.dominated; (exists_standard b k).imp fun _ => .imp_right fun l x => (d x).mono (l x)

open StumpDivisorAction in
theorem _root_.GaussianTensorProducts.Theory.Solid.exists_products (h : 𝒯.Solid X) (b : 𝒯.Actual B) (v : 𝒯.Vertical B) (z : ∀ i p, 0 ≤ B i p) :
    ∃ (K : _) (Q : ι → ℝ) (s : ι → Finset (P → ℝ)), 𝒯.Standard K ∧ Bounded R Q ∧ ∀ i, #(s i) ≤ Q i ∧ (∀ U ∈ s i, 0 ≤ U ∧ U ≤ B i ∧ Dominates (K i) U) ∧
      ∀ H W : P → ℝ, 0 ≤ W → W ≤ B i → (∀ u, Dominates (K i) u → Beside H W.support u) → (∀ U ∈ s i, Dominates H fun p => min (W p) (U p)) →
        Sums (products H W) (Q i) (eval W (X i)) := by
  obtain ⟨K, Q, k, q, x⟩ := exists_expands h b z
  choose s card cuts x using x
  have le (x : Σ i, s i) (p) : |x.2.1 p| ≤ B x.1 p := (abs_of_nonneg ((cuts _ _ x.2.2).1 p)).trans_le ((cuts _ _ x.2.2).2.1 p)
  have size : BoundedSize (fun x : Σ i, s i => R x.1) (·.2.1) := (b.size.comp _).of_le fun x p => (le x p).trans (le_abs_self _)
  have rest : (𝒯.terms s).Standard fun x p => K x.1 p - x.2.1 p := ⟨fun x => (cuts _ _ x.2.2).2.2, (k.size.comp _).sub size,
    let ⟨c, o, w⟩ := k.vertical; ⟨_, o.comp _, ((w.comp Sigma.fst).sub ((v.comp _).of_le fun x p _ => le x p)).congr fun _ _ _ => sub_right_comm ..⟩⟩
  obtain ⟨K', k', d⟩ := exists_dominates (q.of_nonneg (fun _ => Nat.cast_nonneg _) card) (((k.comp _).actual.sub rest.actual).congr fun _ _ => sub_sub_cancel ..)
  refine ⟨_, Q, s, k.add k', q, fun i => ⟨card i, fun U m => ⟨(cuts i U m).1, (cuts i U m).2.1, (k.convex i).add_dominates (d ⟨i, U, m⟩)⟩, fun H W o l near dom => ?_⟩⟩
  refine ((x i).image (eval W) ?_).congr (by simp only [eval_cut_mul, min_eq_left (l _)])
  rintro _ ⟨U, m, η, f, rfl⟩
  have pos := (cuts i U m).1
  obtain ⟨y, mem, e⟩ := eval_brick o pos f fun u d => near u (d.add_convex (k'.convex i))
  exact ⟨_, y, ⟨fun p => le_min (o p) (pos p), dom U m, monomials_anti (Function.support_subset_iff'.2 fun p e => by simpa [Function.notMem_support.1 e] using pos p) mem⟩, fun _ => min_le_left .., e⟩

end GaussianTensorProducts.Polar
