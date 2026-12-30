import Gln.GaussianModel.TensorProducts.LocalCalculus.TwoHeights

noncomputable section
namespace GaussianTensorProducts.Theory
open Grand.Limit Finset

variable {I P : Type} {n : I → ℕ} [Fintype I] [Setting I n P] {ι κ J : Type} {R : ι → ℝ} {𝒯 𝒮 : Theory R P} {A : ι → Type} {s : ∀ i, Finset (A i)}
  {u v U V E ϑ : ι → P → ℝ} {w w' : ι → P → ℂ} {c : ι → ℂ} {t : ι → ℝ} {X Y : ι → Loc P} {S : ι → Set P}

theorem Slim.exists_partition {U : ∀ i, A i → P → ℝ} (b : Bounded R fun i => (#(s i) : ℝ)) (h : (𝒯.terms s).Slim fun x => U x.1 x.2) :
    ∃ (M : ι → P → ℝ) (χ : ∀ i, A i → Loc P), 𝒯.Slim M ∧ (∀ i, ∀ a ∈ s i, ∀ p, U i a p ≤ M i p) ∧ (𝒯.terms s).Tame (fun x => χ x.1 x.2) ∧
      ∀ i, cut (M i) = ∑ a ∈ s i, cut (U i a) * χ i a := by
  classical
  let _ (i) : LinearOrder (A i) := linearOrderOfSTO WellOrderingRel
  let M (i) (t : Finset (A i)) (p) : ℝ := -t.insertNone.inf' insertNone_nonempty fun a => -a.elim 0 (U i · p)
  have lt (i t p r) : r < M i t p ↔ r < 0 ∨ ∃ a ∈ t, r < U i a p := by simp only [M]; rw [lt_neg, inf'_lt_iff]; simp [Option.exists]
  have le (i t p r) : M i t p ≤ r ↔ 0 ≤ r ∧ ∀ a ∈ t, U i a p ≤ r := by simpa using (lt i t p r).not
  have eq (i t) : ∏ a ∈ t, (1 - cut (U i a)) = 1 - cut (M i t) := by
    ext p r
    have (q : Prop) [Decidable q] : 1 - (if q then 1 else 0 : Poly P) = if ¬q then 1 else 0 := by split_ifs <;> simp
    simp [cut, this, lt, prod_boole]
  have slim {κ : Type} (e : κ → ι) (t : ∀ k, Finset (A (e k))) (sub : ∀ k, t k ⊆ s (e k)) : (𝒯.comp e).Slim fun k => M (e k) (t k) := by
    have c : Bounded (fun k => R (e k)) fun k => (#(t k) : ℝ) := (b.comp e).mono fun k => by simpa using card_le_card (sub k)
    have z (k p) := ((le (e k) (t k) p _).1 le_rfl).1
    have v : (𝒯.comp e).Vertical fun k => M (e k) (t k) := ((Slim.sum_finset b h).vertical.comp e).of_le fun k p m => by
      have pos (a) (o : a ∈ s (e k)) : 0 ≤ U (e k) a p := h.nonneg ⟨_, a, o⟩ p m
      rw [abs_of_nonneg (z k p), le]
      exact ⟨sum_nonneg pos, fun a o => single_le_sum pos (sub k o)⟩
    refine ⟨.neg (.inf_finset (u := fun k (a : Option _) p => -a.elim 0 (U (e k) · p)) _ (by simpa using c.add (.const 1)) (.neg ?_) (v.neg.congr fun _ _ _ => neg_neg _)),
      v, fun k p _ => z k p⟩
    refine .by_cases (·.2.1.isSome) ((h.good.comp fun x : {x : Σ k, (t k).insertNone // x.2.1.isSome} =>
      ⟨e x.1.1, x.1.2.1.get x.2, sub _ (mem_insertNone.1 x.1.2.2 _ (Option.get_mem _))⟩).congr ?_) (Good.zero.congr ?_)
    all_goals rintro ⟨⟨k, _ | a, m⟩, o⟩ <;> simp at o ⊢
  refine ⟨fun i => M i (s i), fun i a => 1 - cut (M i {c ∈ s i | c < a}), slim id s fun _ => le_rfl, fun i a m p => ((le ..).1 le_rfl).2 a m,
    Tame.one.sub (.cut (slim _ _ fun _ => filter_subset ..)), fun i => ?_⟩
  simpa only [eq, sub_right_inj] using prod_one_sub_ordered (s i) fun a => cut (U i a)

namespace IsTest
protected theorem congr (a : 𝒯.IsTest ϑ X) (e : ∀ i, X i = Y i) : 𝒯.IsTest ϑ Y := funext e ▸ a
theorem of_null (h : 𝒯.Slim ϑ) (a : 𝒯.Null fun i => cut (ϑ i) * X i) (st : ∀ i, Step (X i) := by tame) : 𝒯.IsTest ϑ X :=
  ⟨h, st, a.tame, (Null₂.left a (.cut h)).sub (.right (.cut h) a)⟩
theorem congr_null (a : 𝒯.IsTest ϑ X) (e : 𝒯.Null fun i => cut (ϑ i) * (X i - Y i)) (st : ∀ i, Step (Y i) := by tame) : 𝒯.IsTest ϑ Y :=
  ⟨a.slim, st, (a.tame.sub e.tame).congr fun _ => by ring,
    (a.hidden.sub (of_null a.slim e fun i => (a.step i).sub (st i)).hidden).congr fun _ => by simp only [Loc.tensor_eq, map_mul, map_sub]; ring⟩
protected theorem poly {η : ι → Poly P} (h : 𝒯.Slim ϑ) (a : 𝒯.Tame fun i => poly (η i)) : 𝒯.IsTest ϑ fun i => poly (η i) :=
  ⟨h, a.step, (Tame.cut h).mul a, (Null₂.left .zero .zero).congr fun _ => by simp only [Loc.tensor_eq, map_mul, map_zero, Loc.inl_poly]; ring⟩
protected theorem const (h : 𝒯.Slim ϑ) (b : Bounded R c) : 𝒯.IsTest ϑ fun i => algebraMap ℂ _ (c i) := IsTest.poly (η := fun i => algebraMap ℂ _ (c i)) h (.const b)
protected theorem dv (h : 𝒯.Slim ϑ) (a : 𝒯.Good u) : 𝒯.IsTest ϑ fun i => dv (u i) := .poly h (.dv a)
protected theorem divisorCondition (h : 𝒯.Slim ϑ) (a : 𝒯.GoodComplex w) : 𝒯.IsTest ϑ fun i => divisorCondition (w i) := .poly h (.divisorCondition a)
protected theorem zero (h : 𝒯.Slim ϑ) : 𝒯.IsTest ϑ fun _ => 0 := IsTest.poly (η := 0) h .zero
protected theorem one (h : 𝒯.Slim ϑ) : 𝒯.IsTest ϑ fun _ => 1 := IsTest.poly (η := 1) h .one
protected theorem natCast (h : 𝒯.Slim ϑ) (k : ℕ) : 𝒯.IsTest ϑ fun _ => k := IsTest.poly (η := k) h (.natCast k)
protected theorem ofNat (h : 𝒯.Slim ϑ) (k : ℕ) [k.AtLeastTwo] : 𝒯.IsTest ϑ fun _ => ofNat(k) := .natCast h k
protected theorem add (a : 𝒯.IsTest ϑ X) (b : 𝒯.IsTest ϑ Y) : 𝒯.IsTest ϑ fun i => X i + Y i :=
  ⟨a.slim, fun i => (a.step i).add (b.step i), (a.tame.add b.tame).congr fun _ => by ring,
    (a.hidden.add b.hidden).congr fun _ => by simp only [Loc.tensor_eq, map_mul, map_add]; ring⟩
protected theorem mul (a : 𝒯.IsTest ϑ X) (b : 𝒯.IsTest ϑ Y) : 𝒯.IsTest ϑ fun i => X i * Y i := by
  have c := Tame.cut a.slim
  have e (i) : cut (ϑ i) = cut (ϑ i) * cut (ϑ i) := by simp
  refine ⟨a.slim, fun i => (a.step i).mul (b.step i), (a.tame.mul b.tame).congr fun i => ?_, ((a.hidden.mul b.tame c).add (b.hidden.mul c a.tame)).congr fun i => ?_⟩
  all_goals conv_rhs => rw [e]
  · ring
  simp only [Loc.tensor_eq, map_mul]; ring
protected theorem smul (a : 𝒯.IsTest ϑ X) (b : Bounded R c) : 𝒯.IsTest ϑ fun i => c i • X i :=
  ((IsTest.const a.slim b).mul a).congr fun _ => (Algebra.smul_def ..).symm
protected theorem neg (a : 𝒯.IsTest ϑ X) : 𝒯.IsTest ϑ fun i => -X i := (a.smul (.const (-1))).congr fun _ => neg_one_smul ..
protected theorem sub (a : 𝒯.IsTest ϑ X) (b : 𝒯.IsTest ϑ Y) : 𝒯.IsTest ϑ fun i => X i - Y i := (a.add b.neg).congr fun _ => (sub_eq_add_neg ..).symm
protected theorem pow (a : 𝒯.IsTest ϑ X) (k : ℕ) : 𝒯.IsTest ϑ fun i => X i ^ k := by
  induction k with
  | zero => simpa using IsTest.one a.slim
  | succ k h => exact (h.mul a).congr fun _ => (pow_succ ..).symm
protected theorem sum {s : Finset J} {X : J → ι → Loc P} (h : 𝒯.Slim ϑ) (a : ∀ j ∈ s, 𝒯.IsTest ϑ (X j)) : 𝒯.IsTest ϑ fun i => ∑ j ∈ s, X j i :=
  (sum_induction X (𝒯.IsTest ϑ) (fun _ _ => .add) (.zero h) a).congr fun _ => Finset.sum_apply ..
protected theorem prod {s : Finset J} {X : J → ι → Loc P} (h : 𝒯.Slim ϑ) (a : ∀ j ∈ s, 𝒯.IsTest ϑ (X j)) : 𝒯.IsTest ϑ fun i => ∏ j ∈ s, X j i :=
  (prod_induction X (𝒯.IsTest ϑ) (fun _ _ => .mul) (.one h) a).congr fun _ => Finset.prod_apply ..
theorem sum_finset {X : ∀ i, A i → Loc P} (h : 𝒯.Slim ϑ) (b : Bounded R fun i => (#(s i) : ℝ))
    (a : (𝒯.terms s).IsTest (fun x => ϑ x.1) fun x => X x.1 x.2) : 𝒯.IsTest ϑ fun i => ∑ a ∈ s i, X i a := by
  refine ⟨h, fun i => .sum fun x m => a.step ⟨i, x, m⟩, ?_, ?_⟩ <;> simp only [Loc.tensor_eq, mul_sum, map_sum, sum_mul, ← sum_sub_distrib]
  exacts [.sum_finset b a.tame, .sum_finset b a.hidden]
theorem extend (a : 𝒯.IsTest ϑ X) (h : 𝒯.Slim U) (x : 𝒯.Lives S fun i => cut (ϑ i) * X i) (e : ∀ i, ∀ p ∈ 𝒯.good i, p ∈ S i → U i p = ϑ i p)
    (y : 𝒯.Null fun i => (cut (U i) - cut (ϑ i)) * X i) : 𝒯.IsTest U X := by
  have l : 𝒯.Lives (fun i => (S i)ᶜ) _ := (Lives.layer h a.slim).mono fun i p m => mt (e i p m)
  refine ⟨h, a.step, (a.tame.add y.tame).congr fun _ => by ring, (((a.hidden.add (.left y (.cut h))).sub (.right (.cut h) y)).add
    ((Null₂.apart x l).sub (.apart l (x.mono (by simp))))).congr fun _ => ?_⟩
  simp only [Loc.tensor_eq, map_mul, map_sub]; ring
theorem mono (a : 𝒯.IsTest ϑ X) (h : 𝒯.Slim U) (st : ∀ i, Step (X i)) (l : ∀ i, ∀ p ∈ 𝒯.good i, U i p ≤ ϑ i p) : 𝒯.IsTest U X := by
  have m : 𝒯.IsTest (fun i p => min (U i p) (ϑ i p)) X := ⟨h.min a.slim, st, ((Tame.cut h).mul a.tame).congr fun _ => by rw [cut_min, mul_assoc],
    (a.hidden.mul (.cut h) (.cut h)).congr fun _ => by simp only [cut_min, Loc.tensor_eq, map_mul]; ring⟩
  exact m.extend h (.of_tame (S := fun _ => .univ) m.tame (by simp)) (by grind)
    (.of_zero (fun i => ((Step.cut _).sub (.cut _)).mul (st i)) fun i p m s => by simp [cut, l i p m])
theorem of_lives (a : 𝒯.IsTest ϑ X) (h : 𝒯.Slim U) (b : 𝒯.Lives S X) (l : ∀ i, ∀ p ∈ 𝒯.good i, p ∈ S i → U i p ≤ ϑ i p) : 𝒯.IsTest U X :=
  have m := h.min a.slim
  (a.mono m a.step (by simp)).extend h (b.mul_left (.cut m)) (by grind) (((Lives.layer h m).mul b).null (by grind))
theorem jump (h : 𝒯.Slim ϑ) (e : 𝒯.Slim E) (a : 𝒯.IsTest (fun i p => min (E i p) (ϑ i p)) Y)
    (b : 𝒯.Null fun i => cut (fun p => min (E i p) (max (2 * ϑ i p - E i p) 0)) * Y i) : 𝒯.IsTest ϑ fun i => cut (E i) * Y i := by
  have w : 𝒯.Slim fun i p => min (E i p) (max (2 * ϑ i p - E i p) 0) :=
    e.min (.posPart ((h.good.const_mul (.const 2)).sub e.good) ((h.vertical.const_mul (.const 2)).sub e.vertical))
  have l := Lives.layer h a.slim
  have x : 𝒯.Lives (fun i => {p | ϑ i p ≠ min (E i p) (ϑ i p)}ᶜ) _ := .of_tame ((Tame.one.sub (.cut w)).mul a.tame) fun i p _ o s => by
    have : E i p < ϑ i p := by simpa using o
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.one_apply, cut]; split_ifs <;> grind
  have y := b.mul (.cut a.slim)
  have eq (i) : cut (ϑ i) * (cut (E i) * Y i) = cut (fun p => min (E i p) (ϑ i p)) * Y i := by rw [cut_min]; ring
  refine ⟨h, fun i => (Step.cut _).mul (a.step i), by simpa only [eq] using a.tame, (((a.hidden.add (.left y l.tame)).sub (.right l.tame y)).add
    ((Null₂.apart x (l.mono (by simp))).sub (.apart l x))).congr fun _ => ?_⟩
  simp only [eq, Loc.tensor_eq, map_mul, map_sub, map_one]; ring
protected theorem comp (a : 𝒯.IsTest ϑ X) (e : κ → ι) : (𝒯.comp e).IsTest (fun k => ϑ (e k)) fun k => X (e k) :=
  ⟨a.slim.comp e, fun _ => a.step _, a.tame.comp e, a.hidden.comp e⟩
protected theorem full (a : 𝒯.IsTest ϑ X) : 𝒯.full.IsTest ϑ X := (a.carry carries_full :)
theorem le (a : 𝒯.IsTest ϑ X) (l : 𝒯.TheoryLe 𝒮) : 𝒮.IsTest ϑ X := (a.carry l.carries :)
protected theorem flow (b : Bounded R fun i => Real.exp |t i|) (a : 𝒯.IsTest ϑ X) :
    (𝒯.flow t).IsTest (fun i p => ϑ i (GaussianTensorProducts.flow (t i) p)) fun i => Loc.pull (GaussianTensorProducts.flow (t i)) (X i) := (a.carry (carries_flow b) :)
protected theorem conj (a : 𝒯.IsTest ϑ X) : 𝒯.IsTest ϑ fun i => Loc.conj (X i) := (a.carry carries_conj :)

theorem symm (a : 𝒯.IsTest ϑ X) (h : 𝒯.Slim U) (st : ∀ i, Step (X i)) (l : ∀ i, ∀ p ∈ 𝒯.good i, U i p ≤ ϑ i p) :
    𝒯.Null fun i => cut (ϑ i) * (integ (cut (U i) * X i) - dv (U i) * X i) := by
  have x := a.hidden.contract (fun i => (integ ∘ₗ LinearMap.mulLeft ℂ (cut (U i))).toAddMonoidHom)
    (fun i X η s => (congrArg integ (mul_assoc ..).symm).trans (integ_mul_poly _ η ((Step.cut _).mul s)))
    (fun e _ _ x => (x.mul_left (.cut (h.comp e))).integ (h.comp e)) fun e _ x => (x.mul_left (.cut (h.comp e))).integ (h.comp e)
  replace x : 𝒯.Null fun i => integ (cut (U i) * (cut (ϑ i) * X i)) * cut (ϑ i) - integ (cut (U i) * cut (ϑ i)) * (cut (ϑ i) * X i) := x.congr fun i => by
    ext p s
    change Loc.total (cut (U i) * (cut (ϑ i) * X i * GaussianTensorProducts.poly (cut (ϑ i) p s) - cut (ϑ i) * GaussianTensorProducts.poly ((cut (ϑ i) * X i) p s))) = _
    rw [mul_sub, map_sub, ← mul_assoc, ((Step.cut _).mul (a.tame.step i)).total_mul, ← mul_assoc _ _ (GaussianTensorProducts.poly _), ((Step.cut _).mul (.cut _)).total_mul]; rfl
  have y := Null.integ (X := fun i => X i - cut (ϑ i) * X i) (.of_zero (fun i => (Step.cut _).mul ((st i).sub (a.tame.step i))) fun i p m s => by
    simp only [Pi.mul_apply, Pi.sub_apply, cut]; split_ifs <;> grind) h
  have z := Null.near (𝒯 := 𝒯) (u := fun i p => max (min (U i p) (ϑ i p)) 0) (v := U) (.of_eq fun i p m => by simp [l i p m, h.nonneg i p m])
  refine ((x.add (y.mul (.cut a.slim))).add (z.mul a.tame)).congr fun i => ?_
  rw [← cut_min, integ_cut, mul_sub, map_sub]; ring
end IsTest

namespace Label
theorem isTest (a : 𝒯.Label U w) : 𝒯.IsTest U fun i => lab (w i) := a
theorem mono (a : 𝒯.Label U w) (h : 𝒯.Slim V) {Q : ι → ℝ} (b : Bounded R Q) (l : ∀ i, ∀ p ∈ 𝒯.good i, V i p ≤ Q i * U i p) : 𝒯.Label V w := by
  have x := a.isTest.carry (carries_scale b)
  exact x.mono h x.step fun i p m => (l i p m).trans (mul_le_mul_of_nonneg_right (le_big _) (a.slim.nonneg i p m))
theorem near (a : 𝒯.Label U w) {δ : ι → ℝ} (b : Negligible R δ) (l : ∀ i, ∀ p ∈ 𝒯.good i, 0 < U i p → ‖w i p - w' i p‖ ≤ δ i) : 𝒯.Label U w' := by
  refine a.isTest.congr_null (((Null.faint (w := fun i p => if 0 < U i p then w i p - w' i p else 0) ⟨_, b.abs, fun i p m => ?_⟩).mul (.cut a.slim)).congr fun i => ?_)
    fun _ => .lab _
  · beta_reduce; split_ifs with z; exacts [(l i p m z).trans (le_abs_self _), by simp]
  ext p s
  by_cases z : s < U i p
  · simp [cut, z, s.coe_nonneg.trans_lt z]
  simp [cut, z]
protected theorem congr (a : 𝒯.Label U w) (e : ∀ i, ∀ p ∈ 𝒯.good i, 0 < U i p → w i p = w' i p) : 𝒯.Label U w' :=
  a.near .zero fun i p m z => by simp [e i p m z]
protected theorem const (h : 𝒯.Slim U) (b : Bounded R c) : 𝒯.Label U fun i _ => c i := IsTest.const h b
protected theorem add (a : 𝒯.Label U w) (b : 𝒯.Label U w') : 𝒯.Label U fun i p => w i p + w' i p := (a.isTest.add b).congr fun _ => (label_add₂ ..).symm
protected theorem sub (a : 𝒯.Label U w) (b : 𝒯.Label U w') : 𝒯.Label U fun i p => w i p - w' i p := (a.isTest.sub b).congr fun _ => (label_sub₂ ..).symm
protected theorem neg (a : 𝒯.Label U w) : 𝒯.Label U fun i p => -w i p := a.isTest.neg.congr fun _ => (label_neg₂ ..).symm
protected theorem mul (a : 𝒯.Label U w) (b : 𝒯.Label U w') : 𝒯.Label U fun i p => w i p * w' i p := (a.isTest.mul b).congr fun _ => (label_mul₃ ..).symm
protected theorem sum {s : Finset J} {w : J → ι → P → ℂ} (h : 𝒯.Slim U) (a : ∀ j ∈ s, 𝒯.Label U (w j)) : 𝒯.Label U fun i p => ∑ j ∈ s, w j i p :=
  (IsTest.sum h a).congr fun _ => (label_sum ..).symm
protected theorem prod {s : Finset J} {w : J → ι → P → ℂ} (h : 𝒯.Slim U) (a : ∀ j ∈ s, 𝒯.Label U (w j)) : 𝒯.Label U fun i p => ∏ j ∈ s, w j i p :=
  (IsTest.prod h a).congr fun _ => (label_prod ..).symm
theorem sum_finset {w : ∀ i, A i → P → ℂ} (h : 𝒯.Slim U) (b : Bounded R fun i => (#(s i) : ℝ))
    (a : (𝒯.terms s).Label (fun x => U x.1) fun x => w x.1 x.2) : 𝒯.Label U fun i p => ∑ a ∈ s i, w i a p :=
  (IsTest.sum_finset (X := fun i a => lab (w i a)) h b a).congr fun _ => (label_sum ..).symm
theorem indicator (h : 𝒯.Slim U) (g : 𝒯.Good V) (e : ∀ i, ∀ p ∈ 𝒯.good i, 0 < U i p → w i p = 1 ∧ V i p = U i p ∨ w i p = 0 ∧ V i p = 0)
    (z : ∀ i, ∀ p ∈ 𝒯.good i, 0 ≤ V i p) : 𝒯.Label U w := by
  have k := (h.min_good g z).const_mul (.const 2) (by simp)
  refine (IsTest.jump h k (.one (k.min h)) (.of_zero (fun _ => (Step.cut _).mul .one) fun i p m s => ?_)).congr_null
    (.of_zero (fun _ => (Step.cut _).mul (((Step.cut _).mul .one).sub (.lab _))) fun i p m s => ?_) fun _ => .lab _
  all_goals have := s.coe_nonneg; have e := e i p m; rw [mul_one]
  · exact ite_eq_right (by grind)
  by_cases l : s < U i p
  · obtain ⟨x, y⟩ | ⟨x, y⟩ := e (this.trans_lt l) <;> simp [cut, l, x, y] <;> grind
  simp [cut, l]
theorem piece {θ : ι → Loc P} (a : 𝒯.Label U w) (h : 𝒯.Slim V) (t : 𝒯.Tame θ) (z : ∀ i p (s : NNReal), θ i p s ≠ 0 → s < V i p ∧ V i p ≤ U i p) :
    𝒯.Tame (fun i => θ i * lab (w i)) ∧ ((𝒯.Tame fun i => cut (V i) * lab (w i)) →
      𝒯.Null₂ fun i => (θ i * lab (w i)).tensor (cut (V i)) - (θ i).tensor (cut (V i) * lab (w i))) := by
  have e (i) : θ i * cut (U i) = θ i := by ext p s; simp only [Pi.mul_apply, cut]; split_ifs <;> grind
  have x : 𝒯.Lives (fun i => {p | V i p ≤ U i p}) θ := .of_tame t (by grind)
  have c := Tame.one.sub (.cut a.slim)
  have y {X : ι → Loc P} (t : 𝒯.Tame fun i => cut (V i) * X i) : 𝒯.Lives (fun i => {p | V i p ≤ U i p}ᶜ) _ := .of_tame (c.mul t) fun i p _ o s => by
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.one_apply, cut]; split_ifs <;> grind
  refine ⟨(t.mul a.tame).congr fun i => by rw [← mul_assoc, e], fun k => (((a.hidden.mul t (.cut h)).add
    (.apart (x.mul_right a.tame) (y ((Tame.cut h).mul .one)))).sub (.apart (x.mul_right (.cut a.slim)) (y k))).congr fun i => ?_⟩
  conv_rhs => rw [← e]
  simp only [Loc.tensor_eq, map_mul, map_sub, map_one]; ring
theorem union {U : ∀ i, A i → P → ℝ} (b : Bounded R fun i => (#(s i) : ℝ)) (a : (𝒯.terms s).Label (fun x => U x.1 x.2) fun x => w x.1) :
    𝒯.Label (fun i p => ∑ a ∈ s i, U i a p) w := by
  have t := Slim.sum_finset b a.slim
  have c : Bounded (fun x : Σ i, s i => R x.1) fun x => 2 * (#(s x.1) : ℝ) := ((Bounded.const 2).mul b).comp _
  have k := a.slim.const_mul c fun _ => by positivity
  have k' := Slim.posPart (k.good.sub (t.good.comp Sigma.fst)) (k.vertical.sub (t.vertical.comp Sigma.fst))
  obtain ⟨M, χ, -, le, x, e⟩ := Slim.exists_partition (U := fun i a p => max (2 * #(s i) * U i a p - ∑ a ∈ s i, U i a p) 0) b k'
  obtain ⟨y, z⟩ := (a.mono k c fun _ _ _ => le_rfl).piece (t.comp Sigma.fst) ((Tame.cut (t.comp Sigma.fst)).mul ((Tame.cut k').mul x)) fun x p r => by
    have := r.coe_nonneg
    simp only [Pi.mul_apply, cut]; split_ifs <;> grind
  have eq (i) : cut (fun p => ∑ a ∈ s i, U i a p) * cut (M i) = cut fun p => ∑ a ∈ s i, U i a p := by
    obtain z | ne := (s i).eq_empty_or_nonempty
    · simp [z]
    refine cut_mul_of_le fun p => ?_
    obtain ⟨j, m, l⟩ := exists_max_image _ (U i · p) ne
    have := (sum_le_card_nsmul _ _ _ l).trans_eq (nsmul_eq_mul ..)
    linarith [le_of_max_le_left (le i j m p)]
  simp only [e, mul_sum] at eq
  replace y : 𝒯.Tame fun i => cut (fun p => ∑ a ∈ s i, U i a p) * lab (w i) :=
    Tame.congr (Tame.sum_finset b (by exact y)) fun i => (sum_mul ..).symm.trans (congrArg (· * _) (eq i))
  refine ⟨t, fun _ => .lab _, y, ?_⟩
  have lin {B : Type} {s : Finset B} {θ : B → Loc P} {C} (h : ∑ a ∈ s, θ a = C) (X Y Z : Loc P) :
      ∑ a ∈ s, ((θ a * X).tensor Y - (θ a).tensor Z) = (C * X).tensor Y - C.tensor Z := by
    simp only [← h, Loc.tensor_eq, sum_mul, map_sum, sum_sub_distrib]
  exact Null₂.congr (Null₂.sum_finset b (by exact z (y.comp Sigma.fst))) fun i => lin (eq i) ..
theorem union₂ (a : 𝒯.Label U w) (b : 𝒯.Label V w) : 𝒯.Label (fun i p => U i p + V i p) w := by
  have t := a.slim.add b.slim
  have four {U} (a : 𝒯.Label U w) := a.mono (a.slim.const_mul (.const 4) (by simp)) (.const 4) fun _ _ _ => le_rfl
  have c := Tame.cut (.posPart ((four a).slim.good.sub t.good) ((four a).slim.vertical.sub t.vertical))
  obtain ⟨x, y⟩ := (four a).piece t ((Tame.cut t).mul c) fun i p s => by
    have := s.coe_nonneg; simp only [Pi.mul_apply, cut]; split_ifs <;> grind
  obtain ⟨x', y'⟩ := (four b).piece t ((Tame.cut t).mul (Tame.one.sub c)) fun i p s => by
    have := s.coe_nonneg; simp only [Pi.mul_apply, Pi.sub_apply, Pi.one_apply, cut]; split_ifs <;> grind
  have k : 𝒯.Tame fun i => cut (fun p => U i p + V i p) * lab (w i) := (x.add x').congr fun _ => by ring
  exact ⟨t, fun _ => .lab _, k, ((y k).add (y' k)).congr fun _ => by simp only [Loc.tensor_eq, map_mul, map_sub, map_one]; ring⟩
protected theorem comp (a : 𝒯.Label U w) (e : κ → ι) : (𝒯.comp e).Label (fun k => U (e k)) fun k => w (e k) := a.isTest.comp e
protected theorem full (a : 𝒯.Label U w) : 𝒯.full.Label U w := a.isTest.full
theorem le (a : 𝒯.Label U w) (l : 𝒯.TheoryLe 𝒮) : 𝒮.Label U w := a.isTest.le l
protected theorem flow (b : Bounded R fun i => Real.exp |t i|) (a : 𝒯.Label U w) :
    (𝒯.flow t).Label (fun i p => U i (GaussianTensorProducts.flow (t i) p)) fun i p => w i (GaussianTensorProducts.flow (t i) p) := (a.isTest.flow b).congr fun _ => Loc.pull_label₂ _
protected theorem conj (a : 𝒯.Label U w) : 𝒯.Label U fun i p => starRingEnd ℂ (w i p) := a.isTest.conj.congr fun _ => Loc.conj_label
theorem bounded (a : 𝒯.Label U w) : ∃ Q : ι → ℝ, Bounded R Q ∧ ∀ i, ∀ p ∈ 𝒯.good i, 0 < U i p → ‖w i p‖ ≤ Q i := a.tame.bounded

variable {Q : ι → ℝ} (a : 𝒯.Label U w) (g : 𝒯.Good u) (b : Bounded R Q) (l : ∀ i, ∀ p ∈ 𝒯.good i, |u i p| ≤ Q i * U i p)
include a g b l
theorem good : 𝒯.GoodComplex fun i p => w i p * u i p := by
  have v := (Below.of_le_mul b l).trans a.slim.vertical
  have x := a.mono (.posPart g v) b fun i p m => by have := l i p m; grind
  have y := a.mono (.posPart g.neg v.neg) b fun i p m => by have := l i p m; grind
  exact ((x.tame.goodComplex_mul_of_tame x.slim).sub (y.tame.goodComplex_mul_of_tame y.slim)).congr fun i p _ => by rw [← mul_sub, ← Complex.ofReal_sub, max_zero_sub_max_neg_zero_eq_self]
theorem exchange : 𝒯.Null fun i => cut (U i) * (lab (w i) * dv (u i) - divisorCondition fun p => w i p * u i p) := by
  have v := (Below.of_le_mul b l).trans a.slim.vertical
  have key {V : ι → P → ℝ} (h : 𝒯.Slim fun i p => max (V i p) 0) (l : ∀ i, ∀ p ∈ 𝒯.good i, |V i p| ≤ Q i * U i p) :
      𝒯.Null fun i => cut (U i) * ((divisorCondition fun p => w i p * max (V i p) 0) - dv (fun p => max (V i p) 0) * lab (w i)) := by
    have x := (a.union₂ (a.mono h b fun i p m => by have := l i p m; grind)).isTest.symm h (fun _ => .lab _) fun i p m => le_add_of_nonneg_left (a.slim.nonneg i p m)
    simp only [integral_cut_mul_label, max_assoc, max_self] at x
    exact x.lower a.slim (fun _ => (Step.divisorCondition _).sub ((Step.dv _).mul (.lab _))) (by simp)
  refine ((key (.posPart g.neg v.neg) (by simpa)).sub (key (.posPart g v) l)).congr fun i => ?_
  conv_rhs => rw [show u i = _ from funext fun p => (max_zero_sub_max_neg_zero_eq_self (u i p)).symm]
  simp only [Complex.ofReal_sub, mul_sub, divisor_sub₂, complexDivisor_sub]; ring
end Label

end GaussianTensorProducts.Theory
