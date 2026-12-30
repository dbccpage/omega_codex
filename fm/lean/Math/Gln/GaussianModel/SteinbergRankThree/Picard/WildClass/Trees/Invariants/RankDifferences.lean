import Gln.GaussianModel.SteinbergRankThree.LineBundles.IntersectionForm.Quotient.TreeTopForm
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LeadingTerm.Kunneth
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Signs.Main
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.TestIdeals.Numbers.WideSheafNumbers

noncomputable section

namespace SteinbergRankThree.Bundles

open GaussianFoundations Maass RankTwoForms Half Lam Curves Function Finset Matrix
open scoped FinsetFamily

variable [Datum] [TatePeriod] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {A I J κ : Type} [Fintype A] [DecidableEq A] [Fintype I]
  [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype κ] [DecidableEq κ] {D : ThickGraphForest σ A κ} {w : A → ℝ} {τ : Twist K} [τ.Sound] {Z : τ.Stage I}
  {Z' : τ.Stage J}

variable (D) in
def ThickGraphForest.corank (L : Label K (A → Hs) (A → Γ) (A → G)) (w : A → ℝ) : ℝ := realModuleDim₂ (D.ideals L w {∅}) - realModuleDim₂ (D.ideals L w (univ.image ({·})))

variable (D) in
def ThickGraphForest.Quadratic (L : Label K (A → Hs) (A → Γ) (A → G)) (w : A → ℝ) (l : ℝ) (a : A → ℝ) : Prop :=
  ∃ c, ∀ v ≥ w, D.corank L v = l * ((∑ b, v b) ^ 2 + ∑ b, a b * v b + c)

omit [Fintype κ] [DecidableEq κ] in
theorem ThickGraphForest.Wide.offset (h : D.Wide w) (f : RealForm) (a S) : D.Wide (w + Pi.single a (f.offset S)) := fun F => (h F).offset f a S

namespace Twist.Stage.Row

variable (R : Z.Row A) (f : RealForm) (ε : I → ℤˣ) (h : D.Wide w)

def value (𝔉 : Finset (Finset κ)) : ℝ := (R.sum h 𝔉).rank (f.state K ε univ.toList)

def euler : ℝ := R.value f ε h {∅} - R.value f ε h (univ.image ({·}))

@[simp] theorem value_empty : R.value f ε h ∅ = 0 := R.rank_empty ..

theorem value_singleton (F) : R.value f ε h {F} = R.number f ε (h F) := by rw [value, sum_singleton]; rfl

theorem value_union (𝔉 𝔊) : R.value f ε h (𝔉 ∪ 𝔊) = R.value f ε h 𝔉 + R.value f ε h 𝔊 - R.value f ε h (𝔉 ⊻ 𝔊) :=
  eq_sub_of_add_eq (R.rank_union ..)

theorem euler_eq : R.euler f ε h = f.number ε (R.tree univ h) :=
  sub_eq_of_eq_add' ((R.saturates h _).size_add _ (constant_nonneg 1) (zero_sub_negConstWeight 1))

theorem value_copy (R' : Z'.Row A) (ε : J → ℤˣ) (u : I ≃ J) (l : R'.label = R.label) (e : ∀ a, R'.active (u a) = R.active a) (𝔉) :
    R'.value f ε h 𝔉 = R.value f (ε ∘ u) h 𝔉 := by
  induction 𝔉 using sums_induction with
  | empty => simp
  | single F => simp only [value_singleton]; exact R.number_copy f R' ε u (g := 1) (fun _ => by rw [l]; exact .refl _) e _ _ rfl
  | union => simp only [value_union, *]

theorem value_of_isEmpty [IsEmpty I] (𝔉) : R.value f ε h 𝔉 = realModuleDim₂ (D.ideals (.pi _ R.apart) w 𝔉) := by
  have c : (Leading.toriSetup R).count ((toriPolar _).cocycle 1) 0 = 1 := by
    have k (j) : realModuleDim₂ ((Leading.tori R).sections j) = 1 := by
      rw [show j = .pi isEmptyElim by ext γ; simp [Subsingleton.eq_one γ, Cocycle.one]]
      exact (Apart.realModuleDim_sections_pi (L := Z.torus) _ _).trans (Fintype.prod_empty _)
    simp [Setup.count, Setup.solutions, k]
  have e := Leading.rlen_eq_sum_span_halfLat_mul_count R h 𝔉 0 0
  simp only [map_zero, add_zero, c, mul_one, Label.span_lat] at e
  rw [value, univ_eq_empty, toList_empty]
  refine (Pieces.start_quot (constant_nonneg 1) (zero_sub_negConstWeight 1)).trans ?_
  rw [← add_zero (uniformizerPowWeight I 1), ← (R.lattices h 𝔉).deep, Nat.cast_one, e]; simp [ThickGraphForest.ideals]

theorem hasDim {l a} (q : D.Quadratic (.pi _ R.apart) w l a) : (R.tree univ h).HasDim (2 + 2 * Fintype.card I) := by
  obtain ⟨c, e⟩ := q
  let v b : ℝ := 2 * #{i | R.active i = b}
  obtain ⟨x, y, z, e⟩ : ∃ x y z : ℝ, ∀ k : ℕ, D.corank (.pi _ R.apart) (R.widen w k) = x * k ^ 2 + y * k + z :=
    ⟨l * (∑ b, v b) ^ 2, l * (2 * (∑ b, w b) * ∑ b, v b + ∑ b, a b * v b), l * ((∑ b, w b) ^ 2 + ∑ b, a b * w b + c), fun k => by
      have this (b) : R.widen w k b = w b + v b * k := by simp [widen, v]
      rw [e (R.widen w k) fun b => le_add_of_nonneg_right (Nat.cast_nonneg _)]
      simp only [this, mul_add (a _), ← mul_assoc, sum_add_distrib, ← sum_mul]; ring⟩
  apply R.hasDim_of_le h (C := x + |y| + |z|)
  refine (tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 : ℝ)).mono fun k o => (e k).trans_le ?_
  linear_combination (k : ℝ) * le_abs_self y + le_abs_self z + (k * |y| + (k + 1) * |z|) * o

variable {n : ℕ} {Z : τ.Stage (Fin (n + 1))} (R : Z.Row A)

@[reducible] def tail : (Z.part (Fin.succEmb n)).Row A := R.part _ (.refl A) (R.active ·.succ)

theorem sum_euler (ε : Fin n → ℤˣ) :
    ∑ s, R.euler f (vecCons s ε) h = ∑ S, f.share τ S * R.tail.euler f ε (h.offset f (R.active 0) S) := by
  suffices ∀ 𝔉, ∑ s, R.value f (vecCons s ε) h 𝔉 = ∑ S, f.share τ S * R.tail.value f ε (h.offset f (R.active 0) S) 𝔉 by
    simp only [euler, mul_sub, sum_sub_distrib, this]
  intro 𝔉
  induction 𝔉 using sums_induction with
  | empty => simp
  | union => simp only [value_union, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, *]
  | single F =>
    let u : Fin n ⊕ Unit ≃ Fin (n + 1) := ⟨Sum.elim Fin.succ 0, Fin.cases (.inr ()) .inl, by rintro (_ | _) <;> rfl, Fin.cases rfl fun _ => rfl⟩
    obtain ⟨v, l, p⟩ := h F
    have := Drops.sum_number (R := R) (R₁ := R.tail) (u := u) ⟨fun _ => rfl, fun _ => rfl, rfl⟩ f (Fin.cons 1 ε) (h F) ((p.nonneg _).trans (l _).le)
    simp only [show u (.inr ()) = 0 from rfl, Fin.update_cons_zero] at this
    simp only [value_singleton]; exact this

variable {l : ℝ} {a : A → ℝ}

theorem sum_one {Z : τ.Stage (Fin 1)} (R : Z.Row A) (d : τ.HasDegree) (q : D.Quadratic (.pi _ R.apart) w l a) :
    ∑ s, R.euler f ![s] h = l * ((2 * ∑ b, w b + a (R.active 0)) * ∑ S, f.share τ S * f.offset S + ∑ S, f.share τ S * f.offset S ^ 2) := by
  obtain ⟨c, e⟩ := q
  have this (S) := e (w + Pi.single (R.active 0) (f.offset S)) (by simp [f.offset_nonneg])
  rw [sum_euler]
  simp only [euler, value_of_isEmpty]
  refine (sum_congr rfl fun S _ => congrArg _ (this S)).trans ?_
  trans ∑ S, (l * ((∑ b, w b) ^ 2 + ∑ b, a b * w b + c) * f.share τ S +
    l * ((2 * ∑ b, w b + a (R.active 0)) * (f.share τ S * f.offset S) + f.share τ S * f.offset S ^ 2))
  · congr! 1; simp [mul_add (a _), sum_add_distrib, Pi.single_apply]; ring
  · simp only [sum_add_distrib, ← mul_sum, (f.moments d).1, mul_zero, zero_add]

theorem sum_two {Z : τ.Stage (Fin 2)} (R : Z.Row A) (d : τ.HasDegree) (q : D.Quadratic (.pi _ R.apart) w l a) :
    ∑ s, ∑ s', R.euler f ![s, s'] h = 2 * l * (∑ S, f.share τ S * f.offset S) ^ 2 := by
  have this (S) := R.tail.sum_one f (h.offset f (R.active 0) S) d (q.imp fun _ e v k => e v (le_trans (by simp [f.offset_nonneg]) k))
  rw [sum_comm]; simp only [R.sum_euler]; rw [sum_comm]; simp only [← mul_sum, this]
  generalize m : ∑ S, f.share τ S * f.offset S = x
  generalize ∑ S, f.share τ S * f.offset S ^ 2 = y
  trans ∑ S, (l * ((2 * ∑ b, w b + a (R.active 1)) * x + y) * f.share τ S + 2 * l * x * (f.share τ S * f.offset S))
  · congr! 1; simp [sum_add_distrib]; ring
  · simp only [sum_add_distrib, ← mul_sum, (f.moments d).1, m]; ring

end SteinbergRankThree.Bundles.Twist.Stage.Row
