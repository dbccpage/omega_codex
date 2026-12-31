import Gln.GaussianModel.TensorProducts.LocalCalculus.Scalars

noncomputable section
namespace GaussianTensorProducts.Calculus
open Grand.Limit Finset Theory MeasureTheory

variable {I P : Type} {n : I → ℕ} [Fintype I] [Setting I n P] {ι κ : Type} {R : ι → ℝ}

abbrev gen (u : P → ℝ) : Poly P := Poly.of fun p => (u p : ℂ)

inductive Mono (𝒯 : Theory R P) (m : ι → P → ℝ) : (ι → Set P) → (ι → Poly P) → Prop
  | one : Mono 𝒯 m (fun _ => .univ) fun _ => 1
  | good {S η u} : Mono 𝒯 m S η → 𝒯.Good u → Mono 𝒯 m S fun i => η i * gen (u i)
  | pos {S η u} : Mono 𝒯 m S η → 𝒯.Good u → (∀ i, ∀ p ∈ 𝒯.good i, 0 ≤ u i p) → Mono 𝒯 m (fun i => S i ∩ {p | |m i p| < u i p}) fun i => η i * gen (u i)
  | mono {S T : ι → Set P} {η} : Mono 𝒯 m S η → (∀ i, S i ⊆ T i) → Mono 𝒯 m T η

inductive Term (𝒯 : Theory R P) (ϑ m : ι → P → ℝ) (S : ι → Set P) : (ι → Loc P) → Prop
  | dead {X : ι → Loc P} : (∀ i, Step (X i)) → 𝒯.VanishesOnGoodPlaces X → Term 𝒯 ϑ m S X
  | mk {f η T} {Q : ι → ℝ} : Scal 𝒯 f → Mono 𝒯 m T η → Bounded R Q →
    (∀ i, ∀ p ∈ 𝒯.good i, p ∈ T i → p ∉ S i → ∫ t in 0..max (ϑ i p) 0, ‖f i p t‖ ≤ Q i * |m i p|) → Term 𝒯 ϑ m S fun i => scal (f i) * poly (η i)

abbrev Terms (𝒯 : Theory R P) (ϑ : ι → P → ℝ) (S : ι → Set P) : Pred ι (Loc P) := fun _ e => Term (𝒯.comp e) (fun k => ϑ (e k)) (fun _ _ => 0) fun k => S (e k)

def Kill (𝒯 : Theory R P) (m : ι → P → ℝ) (e : ι → Poly P) : Prop := 𝒯.IsNegligibleAtGoodPlaces m ∧ e = 1 ∨ ∃ y, 𝒯.Flat m y ∧ e = fun i => gen (y i)

def NullTerm (𝒯 : Theory R P) (ϑ : ι → P → ℝ) (X : ι → Loc P) : Prop :=
  ∃ m e Y, Kill 𝒯 m e ∧ Term 𝒯 ϑ m (fun _ => ∅) Y ∧ ∀ i, X i = Y i * poly (e i)

abbrev NullTerms (𝒯 : Theory R P) (ϑ : ι → P → ℝ) : Pred ι (Loc P) := fun _ e => NullTerm (𝒯.comp e) fun k => ϑ (e k)

variable {𝒯 : Theory R P} {ϑ m u : ι → P → ℝ} {S T : ι → Set P} {η ζ e : ι → Poly P} {X Y : ι → Loc P} {f : ι → P → ℝ → ℂ}

namespace Mono

theorem comp (h : Mono 𝒯 m S η) (e : κ → ι) : Mono (𝒯.comp e) (fun k => m (e k)) (fun k => S (e k)) fun k => η (e k) := by
  induction h with
  | one => exact .one
  | good _ g a => exact a.good (g.comp e)
  | pos _ g z a => exact a.pos (g.comp e) fun _ => z _
  | mono _ l a => exact a.mono fun _ => l _

theorem mul (h : Mono 𝒯 m S η) (k : Mono 𝒯 (fun _ _ => 0) T ζ) : Mono 𝒯 m (fun i => S i ∩ T i) fun i => η i * ζ i := by
  induction k with
  | one => simpa using h
  | good _ g a => simpa only [mul_assoc] using a.good g
  | pos _ g z a => simp only [← mul_assoc]; exact (a.pos g z).mono fun _ _ h => ⟨h.1.1, h.1.2, by simpa using (abs_nonneg _).trans_lt h.2⟩
  | mono _ l a => exact a.mono fun i => Set.inter_subset_inter_right _ (l i)

end Mono

theorem Scal.integral_le (h : Scal 𝒯 f) {i p Q} (l : ∀ t, ‖f i p t‖ ≤ Q) {s} (z : 0 ≤ s) : ∫ t in 0..s, ‖f i p t‖ ≤ Q * s := by
  simpa [mul_comm] using intervalIntegral.integral_mono z (h.integrable ..).norm intervalIntegrable_const l

theorem Scal.norm_integral_le (h : Scal 𝒯 f) (i p) {s u} (m : s ∈ Set.Icc 0 u) : ‖∫ t in 0..s, f i p t‖ ≤ ∫ t in 0..u, ‖f i p t‖ :=
  (intervalIntegral.norm_integral_le_integral_norm m.1).trans
    (intervalIntegral.integral_mono_interval le_rfl m.1 m.2 (.of_forall fun _ => norm_nonneg _) (h.integrable ..).norm)

namespace Term

theorem congr (h : Term 𝒯 ϑ m S X) (e : ∀ i, X i = Y i) : Term 𝒯 ϑ m S Y := funext e ▸ h

theorem step : Term 𝒯 ϑ m S X → ∀ i, Step (X i) | dead s _ => s | mk s .. => fun i => (s.step i).mul (.poly _)

theorem comp (e : κ → ι) : Term 𝒯 ϑ m S X → Term (𝒯.comp e) (fun k => ϑ (e k)) (fun k => m (e k)) (fun k => S (e k)) fun k => X (e k)
  | dead s d => .dead (fun _ => s _) fun _ => d _
  | mk s a b l => .mk (s.comp e) (a.comp e) (b.comp e) fun _ => l _

theorem mono (k : ∀ i, ∀ p ∈ 𝒯.good i, p ∈ S i → p ∈ T i) : Term 𝒯 ϑ m S X → Term 𝒯 ϑ m T X
  | dead s d => .dead s d
  | mk s a b l => .mk s a b fun i p g t h => l i p g t (mt (k i p g) h)

theorem mul (h : Term 𝒯 ϑ m S X) (k : Term 𝒯 ϑ (fun _ _ => 0) T Y) : Term 𝒯 ϑ m (fun i => S i ∩ T i) fun i => X i * Y i := by
  have st (i) := (h.step i).mul (k.step i)
  obtain ⟨-, d⟩ | @⟨f, η, _, Q, s, a, q, l⟩ := h
  · exact .dead st fun i => by rw [map_mul, d i, zero_mul]
  obtain ⟨-, d⟩ | @⟨g, ζ, _, _, s', a', -, l'⟩ := k
  · exact .dead st fun i => by rw [map_mul, d i, mul_zero]
  obtain ⟨⟨C, -, x⟩, D, d, y⟩ := And.intro s.bounded s'.bounded
  refine (mk (s.mul s') (a.mul a') (q.abs.mul d) fun i p m t h => ?_).congr fun i => by simp only [map_mul]; ring
  have d0 := (norm_nonneg _).trans (y i p m 0)
  have key {F} := intervalIntegral.integral_mono (g := F) (le_max_right (ϑ i p) 0) ((s.mul s').integrable i p ..).norm
  obtain h | h := not_and_or.1 h
  · refine (key ((s.integrable i p ..).norm.mul_const (D i)) fun t => norm_mul_le_of_le le_rfl (y i p m t)).trans ?_
    grw [intervalIntegral.integral_mul_const, l i p m t.1 h, mul_right_comm, ← le_abs_self (Q i)]
  refine (key ((s'.integrable i p ..).norm.const_mul (C i)) fun t => norm_mul_le_of_le (x i p m t) le_rfl).trans ?_
  rw [intervalIntegral.integral_const_mul]
  exact (mul_nonpos_of_nonneg_of_nonpos ((norm_nonneg _).trans (x i p m 0)) (by simpa using l' i p m t.2 h)).trans (by positivity)

theorem scalar (h : Scal 𝒯 f) (l : ∀ i, ∀ p ∈ 𝒯.good i, p ∉ S i → ∫ t in 0..max (ϑ i p) 0, ‖f i p t‖ ≤ |m i p|) : Term 𝒯 ϑ m S fun i => scal (f i) :=
  (mk h .one (.const 1) fun i p g _ h => by simpa using l i p g h).congr (by simp)

theorem pos (c : ℂ) (g : 𝒯.Good u) (z : ∀ i, ∀ p ∈ 𝒯.good i, 0 ≤ u i p) (l : ∀ i p, |m i p| < u i p → p ∈ S i) : Term 𝒯 ϑ m S fun i => c • dv (u i) :=
  (mk (.const (.const c)) (Mono.one.pos g z) (.const 0) fun i p _ t h => (h (l i p t.2)).elim).congr fun _ => by rw [one_mul, Algebra.smul_def]; rfl

end Term

theorem stable_terms : Stable (Terms 𝒯 ϑ S) := fun _ _ _ _ g h => h.comp g

theorem stable_nullTerms : Stable (NullTerms 𝒯 ϑ) := fun _ _ _ _ g ⟨_, e, _, k, t, eq⟩ => ⟨_, fun k => e (g k), _,
  Or.imp (fun ⟨a, b⟩ => ⟨IsNegligibleAtGoodPlaces.comp a g, b ▸ rfl⟩) (fun ⟨_, a, b⟩ => ⟨_, a.comp g, b ▸ rfl⟩) k, t.comp g, fun _ => eq _⟩

theorem Hull.imp {M} [AddCommGroup M] {B C : Pred ι M} {e : κ → ι} {y} (h : Hull R B e y) (l : ∀ ⦃κ⦄ (e : κ → ι) y, B e y → C e y) : Hull R C e y :=
  h _ closed fun _ _ _ b => base (l _ _ b)

theorem terms_mul {U : ι → Set P} (a : Hull R (Terms 𝒯 ϑ S) (fun i => i) X) (b : Hull R (Terms 𝒯 ϑ T) (fun i => i) Y) (l : ∀ i, S i ∩ T i ⊆ U i) :
    Hull R (Terms 𝒯 ϑ U) (fun i => i) fun i => X i * Y i :=
  a.mul b .mul stable_terms stable_terms fun _ _ _ _ a b => (a.mul b).mono fun _ _ _ h => l _ h

theorem terms_of_tame (h : 𝒯.Tame X) (ϑ) : Hull R (Terms 𝒯 ϑ fun _ => .univ) (fun i => i) X := by
  induction h with
  | const b => exact .base (Term.scalar (.const b) (by simp))
  | dv g => exact .base ((Term.mk (.const (.const 1)) (Mono.one.good g) (.const 0) (by simp)).congr fun _ => by ext; simp)
  | cut u => exact .base ((Term.scalar (.cut u) (by simp)).congr fun _ => (cut_eq _).symm)
  | faint w => exact .base (Term.scalar (.faint w) (by simp))
  | dead s d => exact .base (Term.dead s d)
  | add _ _ a b => exact Hull.closed.add (a ϑ) (b ϑ)
  | mul _ _ a b => exact terms_mul (a ϑ) (b ϑ) (by simp)
  | sum_finset b _ a => exact Hull.closed.sum _ b (Hull.anchor (a := Sigma.fst) (a fun x => ϑ x.1))

variable (𝒯) in
def Pairs : Pred ι ((P → ℝ → ℂ) × Poly P) := fun _ e y => Scal (𝒯.comp e) (y · |>.1) ∧ (𝒯.comp e).Tame fun k => poly (y k).2

theorem stable_pairs : Stable (Pairs 𝒯) := fun _ _ _ _ g h => ⟨h.1.comp g, h.2.comp g⟩

theorem closed_pairs : Closed R (Pairs 𝒯) := ⟨fun a b => ⟨a.1.add b.1, a.2.add b.2⟩, fun y b a =>
  ⟨by simpa only [Prod.fst_sum] using Scal.sum (y · · |>.1) b a.1, (Tame.sum_finset (X := fun k a => poly (y k a).2) b a.2).congr (by simp [Prod.snd_sum])⟩⟩

theorem Mono.tame (h : Mono 𝒯 m S η) : 𝒯.Tame fun i => poly (η i) := by
  induction h with
  | one => exact .one
  | good _ g a | pos _ g _ a => exact a.mul (.dv g)
  | mono _ _ a => exact a

theorem exists_pairs (h : 𝒯.Tame X) : ∃ (A : ι → Type) (_ : ∀ i, Fintype (A i)) (y : Sigma A → _), Bounded R (fun i => (Fintype.card (A i) : ℝ)) ∧
    Pairs 𝒯 Sigma.fst y ∧ 𝒯.VanishesOnGoodPlaces fun i => X i - ∑ a, scal (y ⟨i, a⟩).1 * poly (y ⟨i, a⟩).2 := by
  refine terms_of_tame h 0 (fun κ e X => ∃ (A : κ → Type) (_ : ∀ i, Fintype (A i)) (y : Sigma A → _), Bounded (fun k => R (e k)) (fun i => (Fintype.card (A i) : ℝ)) ∧
    Pairs 𝒯 (fun x => e x.1) y ∧ (𝒯.comp e).VanishesOnGoodPlaces fun i => X i - ∑ a, scal (y ⟨i, a⟩).1 * poly (y ⟨i, a⟩).2) ⟨?_, ?_⟩ ?_
  · rintro κ e X Y ⟨A, _, y, a, p, d⟩ ⟨B, _, y', b, p', d'⟩
    refine ⟨fun k => A k ⊕ B k, inferInstance, fun x => x.2.elim (y ⟨x.1, ·⟩) (y' ⟨x.1, ·⟩), by simpa using a.add b, closed_pairs.ite stable_pairs (·.2.isLeft) ?_ ?_, fun k => ?_⟩
    · convert stable_pairs (fun x : {x : Σ k, A k ⊕ B k // x.2.isLeft} => ⟨x.1.1, x.1.2.getLeft x.2⟩) p with ⟨⟨_, _ | _⟩, _⟩ <;> trivial
    convert stable_pairs (fun x : {x : Σ k, A k ⊕ B k // ¬x.2.isLeft} => ⟨x.1.1, x.1.2.getRight (Sum.not_isLeft.1 x.2)⟩) p' with ⟨⟨_, _ | _⟩, _⟩ <;> trivial
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, add_sub_add_comm, map_add, d k, d' k, add_zero]
  · rintro κ e A s X b ⟨B, _, y, a, p, d⟩
    refine ⟨fun k => Σ a : s k, B ⟨k, a⟩, inferInstance, fun x => y ⟨⟨x.1, x.2.1⟩, x.2.2⟩, ?_, stable_pairs (fun x : Σ k, Σ a : s k, B ⟨k, a⟩ => ⟨⟨x.1, x.2.1⟩, x.2.2⟩) p, fun k => ?_⟩
    · simpa using Bounded.sum_many (A := fun k => s k) (f := fun k a => (Fintype.card (B ⟨k, a⟩) : ℝ)) (by simpa using b) a
    beta_reduce
    rw [Fintype.sum_sigma, ← sum_coe_sort (s k), ← sum_sub_distrib, map_sum]
    exact sum_eq_zero fun a _ => d ⟨k, a⟩
  rintro κ e X (⟨-, d⟩ | @⟨f, η, _, _, s, a, -, -⟩)
  · exact ⟨fun _ => Unit, inferInstance, fun _ => (0, 0), .of_le_const 1 (by simp), ⟨.const (.const 0), .zero⟩, by simpa using d⟩
  exact ⟨fun _ => Unit, inferInstance, fun x => (f x.1, η x.1), .of_le_const 1 (by simp), ⟨s.comp _, a.tame.comp _⟩, by simp [VanishesOnGoodPlaces]⟩

theorem terms_of_zero (h : 𝒯.Tame X) (z : ∀ i, ∀ p ∈ 𝒯.good i, p ∉ S i → ∀ s, X i p s = 0) (ϑ) : Hull R (Terms 𝒯 ϑ S) (fun i => i) X := by
  obtain ⟨A, _, y, b, ⟨sc, t⟩, d⟩ := exists_pairs h
  let r (i) := Poly.lift (Poly.of ∘ₗ LinearMap.funLeft ℂ ℂ (Subtype.val : 𝒯.good i → P))
  have val (i p) (m : p ∈ 𝒯.good i) (s) : r i (X i p s) = ∑ a, (y ⟨i, a⟩).1 p s • r i (y ⟨i, a⟩).2 := by
    simpa [Loc.pull_apply, sub_eq_zero, Algebra.smul_def] using congrFun₂ (d i) ⟨p, m⟩ s
  choose c le eq using fun i => exists_coords fun a => r i (y ⟨i, a⟩).2
  let g (i l) := ∑ a, c i l (r i (y ⟨i, a⟩).2) • (y ⟨i, a⟩).1
  have eg (i l p) (m : p ∈ 𝒯.good i) (s : NNReal) : g i l p s = c i l (r i (X i p s)) := by simp [g, val i p m, mul_comm]
  have sg : Scal (𝒯.terms fun i => univ (α := A i)) fun x => g x.1 x.2 := .sum _ (b.comp _)
    ((Scal.const (.of_le_const 1 fun _ => le ..)).mul (sc.comp fun x : Σ x : Σ i, univ (α := A i), univ (α := A x.1) => ⟨x.1.1, x.2⟩))
  have sum := (Hull.closed (R := R) (B := Terms 𝒯 ϑ S)).sum (e := fun i => i) (s := fun _ => univ) (fun i l => scal (g i l) * poly (y ⟨i, l⟩).2) b <| Hull.anchor (a := Sigma.fst) <|
    terms_mul (𝒯 := 𝒯.terms fun i => univ (α := A i)) (ϑ := fun x => ϑ x.1) (S := fun x => S x.1) (.base (Term.scalar sg fun x p m h => by
      rw [intervalIntegral.integral_congr (g := 0) fun s k => ?_]; simp
      simpa [z _ p m h, (le_min le_rfl (le_max_right ..)).trans k.1] using eg x.1 x.2 p m s.toNNReal))
      (terms_of_tame (t.comp fun x : Σ i, univ (α := A i) => ⟨x.1, x.2⟩) _) fun _ => Set.inter_subset_left
  refine (Hull.closed.add (.base (Term.dead (X := fun i => X i - _) (fun i => (h.step i).sub (.sum fun l m => (sg.step ⟨i, l, m⟩).mul (.poly _))) fun i => ?_)) sum).congr
    fun _ => sub_add_cancel ..
  change Loc.pull (Subtype.val : 𝒯.good i → P) _ = 0
  ext ⟨p, m⟩ s
  suffices r i (X i p s) = ∑ l, g i l p s • r i (y ⟨i, l⟩).2 by simpa [Loc.pull_apply, sub_eq_zero, Algebra.smul_def] using this
  simp only [val i p m, g, Finset.sum_apply, Pi.smul_apply, sum_smul, smul_eq_mul, mul_comm (c _ _ _), mul_smul]
  rw [sum_comm]; simp only [← smul_sum, eq]

theorem terms_of_lives (h : 𝒯.Lives S X) (ϑ) : Hull R (Terms 𝒯 ϑ S) (fun i => i) X := by
  induction h with
  | dead s d => exact .base (Term.dead s d)
  | of_tame h z => exact terms_of_zero h z ϑ
  | dv g z => exact .base ((Term.pos 1 g z fun _ _ h => ((abs_nonneg _).trans_lt h).ne').congr (by simp))
  | mono _ l a => exact (a ϑ).imp fun _ _ _ => Term.mono fun _ => l _
  | add _ _ a b => exact Hull.closed.add (a ϑ) (b ϑ)
  | mul _ _ a b => exact terms_mul (a ϑ) (b ϑ) fun _ => le_rfl
  | sum_finset b _ a => exact Hull.closed.sum _ b (Hull.anchor (a := Sigma.fst) (a fun x => ϑ x.1))

theorem integral_layer_le (U V : P → ℝ) (p s) : ∫ t in 0..max s 0, ‖ind U p t - ind V p t‖ ≤ |U p - V p| := by
  have i := (integrableOn_const (C := (1 : ℝ)) (μ := volume) (s := Set.uIcc (V p) (U p)) (by simp)).integrable_indicator measurableSet_uIcc
  rw [intervalIntegral.integral_of_le (le_max_right ..)]
  refine (integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) i.integrableOn (.of_forall fun t => ?_)).trans
    ((setIntegral_le_integral i (.of_forall (Set.indicator_nonneg (by simp)))).trans (by simp [integral_indicator measurableSet_uIcc]))
  simp only [ind, Set.indicator, Set.mem_uIcc]; split_ifs <;> simp <;> grind

theorem Term.layer {U V : ι → P → ℝ} (u : 𝒯.Slim U) (v : 𝒯.Slim V) : Term 𝒯 ϑ (fun i p => U i p - V i p) S fun i => cut (U i) - cut (V i) := by
  refine (scalar ((Scal.cut u).add ((Scal.const (.const (-1))).mul (.cut v))) fun i p _ _ => ?_).congr fun _ => ?_
  · simpa [← sub_eq_add_neg] using integral_layer_le _ _ p (ϑ i p)
  ext; simp [cut, ind, sub_eq_add_neg]; split_ifs <;> simp

theorem terms_of_null (h : 𝒯.Null X) (b : 𝒯.Slim ϑ) : Hull R (NullTerms 𝒯 ϑ) (fun i => i) X := by
  induction h with
  | of_lives h => exact (terms_of_lives h ϑ).imp fun _ _ _ t => ⟨_, _, _, .inl ⟨.zero, rfl⟩, t, by simp⟩
  | faint w =>
    obtain ⟨⟨δ, d, x⟩, Q, q, y⟩ := And.intro w (exists_size b)
    refine .base ⟨fun i p => δ i * ϑ i p, _, _, .inl ⟨⟨_, d.abs.mul_bounded q, fun i p m => ?_⟩, rfl⟩, .scalar (.faint w) fun i p m _ => ?_, fun _ => (mul_one _).symm⟩
    · simpa [abs_of_nonneg (b.nonneg i p m), mul_assoc] using mul_le_mul_of_nonneg_left (y i p m) (abs_nonneg (δ i))
    rw [max_eq_left (b.nonneg i p m)]
    exact ((Scal.faint w).integral_le (fun _ => x i p m) (b.nonneg i p m)).trans (le_abs_self _)
  | @idle _ R 𝒯 u h =>
    have key (c : ℂ) {u} (h : 𝒯.IsNegligibleAtGoodPlaces u) (z : ∀ i p, 0 ≤ u i p) : Hull R (NullTerms 𝒯 ϑ) (fun i => i) fun i => c • dv (u i) :=
      .base ⟨u, _, _, .inl ⟨h, rfl⟩, .pos c (.good_of_isNegligibleAtGoodPlaces h) (fun i p _ => z i p) fun _ _ => (le_abs_self _).not_gt, by simp⟩
    exact (Hull.closed.add (key 1 (h.add h.abs) fun _ _ => add_abs_nonneg _) (key (-1) h.abs fun _ _ => abs_nonneg _)).congr (by simp [divisor_add₂])
  | layer u v e => exact .base ⟨_, _, _, .inl ⟨e, rfl⟩, .layer u v, by simp⟩
  | @unit _ _ 𝒯 u m s =>
    have : 𝒯.IsFlat ϑ u := ⟨.unit m s, fun i => .of_unit (m i), _, .zero, fun i => by simp [cl_unit (m i)]⟩
    exact .base ⟨ϑ, _, _, .inr ⟨u, this.flat, rfl⟩, .scalar (.const (.const 1)) (by simp [le_abs_self]), fun _ => by ext; simp⟩
  | flat_layer u v f => exact .base ⟨_, _, _, .inr ⟨_, f, rfl⟩, .layer u v, fun _ => rfl⟩
  | flat_dv g z f => exact .base ⟨_, _, _, .inr ⟨_, f, rfl⟩, .pos 1 g z fun _ _ => (le_abs_self _).not_gt, fun _ => by rw [one_smul]; rfl⟩
  | add _ _ x y => exact Hull.closed.add (x b) (y b)
  | mul _ t x =>
    exact (x b).mul (terms_of_tame t ϑ) .mul stable_nullTerms stable_terms fun _ _ _ _ ⟨m, e, Y, k, a, eq⟩ c =>
      ⟨m, e, _, k, (a.mul c).mono fun _ _ _ => And.left, fun i => by simp [eq, mul_right_comm]⟩
  | sum_finset c _ a => exact Hull.closed.sum _ c (Hull.anchor (a := Sigma.fst) (a (b.comp _)))

end GaussianTensorProducts.Calculus
