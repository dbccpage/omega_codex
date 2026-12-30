import Gln.GaussianModel.TensorProducts.LocalCalculus.TestsAndLabels

noncomputable section
namespace GaussianTensorProducts.Theory
open Grand.Limit Finset

variable {I P : Type} {n : I → ℕ} [Fintype I] [Setting I n P] {ι κ J : Type} {R : ι → ℝ} {𝒯 𝒮 : Theory R P} {A : ι → Type} {s : ∀ i, Finset (A i)}
  {u U V ϑ : ι → P → ℝ} {c : ι → ℂ} {t : ι → ℝ} {X Y : ι → Loc P} {S T : ι → Set P}

variable (𝒯) in
def NullOff (S : ι → Set P) (X : ι → Loc P) : Prop := ∃ Y, 𝒯.Lives S Y ∧ 𝒯.Null fun i => X i - Y i

theorem Null.off (a : 𝒯.Null X) : 𝒯.NullOff S X := ⟨_, .zero, by simpa⟩
theorem Lives.off (a : 𝒯.Lives S X) : 𝒯.NullOff S X := ⟨_, a, by simpa using Null.zero⟩

namespace NullOff
theorem null (a : 𝒯.NullOff S X) (h : ∀ i, ∀ p ∈ 𝒯.good i, p ∉ S i) : 𝒯.Null X := let ⟨_, l, e⟩ := a; by simpa using e.add (l.null h)
theorem tame (a : 𝒯.NullOff S X) : 𝒯.Tame X := let ⟨_, l, e⟩ := a; by simpa using e.tame.add l.tame
theorem mono (a : 𝒯.NullOff S X) (l : ∀ i, ∀ p ∈ 𝒯.good i, p ∈ S i → p ∈ T i) : 𝒯.NullOff T X := a.imp fun _ => .imp_left (·.mono l)
protected theorem congr (a : 𝒯.NullOff S X) (e : ∀ i, X i = Y i) : 𝒯.NullOff S Y := funext e ▸ a
theorem congr_null (a : 𝒯.NullOff S X) (e : 𝒯.Null fun i => X i - Y i) : 𝒯.NullOff S Y := a.imp fun _ => .imp_right e.symm.trans
theorem congr_good (a : 𝒯.NullOff S X) (h : ∀ i, Step (Y i)) (e : ∀ i, ∀ p ∈ 𝒯.good i, ∀ s, X i p s = Y i p s) : 𝒯.NullOff S Y :=
  a.congr_null (.of_zero (fun i => (a.tame.step i).sub (h i)) fun i p m s => sub_eq_zero.2 (e i p m s))
protected theorem zero : 𝒯.NullOff S fun _ => 0 := Null.zero.off
protected theorem add (a : 𝒯.NullOff S X) (b : 𝒯.NullOff S Y) : 𝒯.NullOff S fun i => X i + Y i :=
  let ⟨_, l, e⟩ := a; let ⟨_, k, f⟩ := b; ⟨_, l.add k, (e.add f).congr fun _ => by ring⟩
protected theorem mul (a : 𝒯.NullOff S X) (b : 𝒯.Tame Y) : 𝒯.NullOff S fun i => X i * Y i :=
  let ⟨_, l, e⟩ := a; ⟨_, l.mul_right b, (e.mul b).congr fun _ => sub_mul ..⟩
theorem mul_left (a : 𝒯.NullOff S X) (b : 𝒯.Tame Y) : 𝒯.NullOff S fun i => Y i * X i := (a.mul b).congr fun _ => mul_comm ..
theorem mul_lives (a : 𝒯.NullOff S X) (b : 𝒯.Lives T Y) : 𝒯.NullOff (fun i => S i ∩ T i) fun i => X i * Y i :=
  let ⟨_, l, e⟩ := a; ⟨_, l.mul b, (e.mul b.tame).congr fun _ => sub_mul ..⟩
protected theorem smul (a : 𝒯.NullOff S X) (b : Bounded R c) : 𝒯.NullOff S fun i => c i • X i := (a.mul_left (.const b)).congr fun _ => (Algebra.smul_def ..).symm
protected theorem neg (a : 𝒯.NullOff S X) : 𝒯.NullOff S fun i => -X i := (a.smul (.const (-1))).congr fun _ => neg_one_smul ..
protected theorem sub (a : 𝒯.NullOff S X) (b : 𝒯.NullOff S Y) : 𝒯.NullOff S fun i => X i - Y i := (a.add b.neg).congr fun _ => (sub_eq_add_neg ..).symm
protected theorem sum {s : Finset J} {X : J → ι → Loc P} (h : ∀ j ∈ s, 𝒯.NullOff S (X j)) : 𝒯.NullOff S fun i => ∑ j ∈ s, X j i :=
  (sum_induction X (𝒯.NullOff S) (fun _ _ => .add) .zero h).congr fun _ => Finset.sum_apply ..
theorem sum_finset {X : ∀ i, A i → Loc P} (b : Bounded R fun i => (#(s i) : ℝ)) (h : (𝒯.terms s).NullOff (fun x => S x.1) fun x => X x.1 x.2) :
    𝒯.NullOff S fun i => ∑ a ∈ s i, X i a := by
  obtain ⟨Y, l, e⟩ := h
  refine ⟨_, Lives.sum_finset (X := fun i => Function.extend Subtype.val (fun a : s i => Y ⟨i, a⟩) 0) b (by simpa), ?_⟩
  simp only [← sum_sub_distrib]; exact .sum_finset b (by simpa)
theorem lower (a : 𝒯.NullOff S fun i => cut (U i) * X i) (b : 𝒯.Slim V) (h : ∀ i, Step (X i)) (l : ∀ i, ∀ p ∈ 𝒯.good i, V i p ≤ U i p) :
    𝒯.NullOff S fun i => cut (V i) * X i :=
  (a.mul_left (.cut b)).congr_good (fun i => (Step.cut _).mul (h i)) fun i p m s => by rw [← mul_assoc, ← cut_min]; simp [cut, l i p m]
protected theorem comp (a : 𝒯.NullOff S X) (e : κ → ι) : (𝒯.comp e).NullOff (fun k => S (e k)) fun k => X (e k) :=
  let ⟨_, l, h⟩ := a; ⟨_, l.comp e, h.comp e⟩
theorem le (a : 𝒯.NullOff S X) (l : 𝒯.TheoryLe 𝒮) : 𝒮.NullOff S X := a.imp fun _ => .imp (·.le l) (·.le l)
protected theorem full (a : 𝒯.NullOff S X) : 𝒯.full.NullOff S X := a.imp fun _ => .imp (·.full) (·.full)
theorem carry {Φ : ι → Change P} (a : 𝒯.NullOff S X) (k : 𝒯.Carries 𝒮 Φ) : 𝒮.NullOff (fun i => (Φ i).place ⁻¹' S i) fun i => (Φ i).loc (X i) :=
  let ⟨_, l, h⟩ := a; ⟨_, l.carry k, (h.carry k).congr fun _ => map_sub ..⟩
protected theorem flow (b : Bounded R fun i => Real.exp |t i|) (a : 𝒯.NullOff S X) :
    (𝒯.flow t).NullOff (fun i => GaussianTensorProducts.flow (t i) ⁻¹' S i) fun i => Loc.pull (GaussianTensorProducts.flow (t i)) (X i) := (a.carry (carries_flow b) :)
protected theorem conj (a : 𝒯.NullOff S X) : 𝒯.NullOff S fun i => Loc.conj (X i) := (a.carry carries_conj :)
protected theorem integ (a : 𝒯.NullOff S fun i => cut (U i) * X i) (b : 𝒯.Slim U) : 𝒯.NullOff S fun i => integ (cut (U i) * X i) :=
  let ⟨_, l, h⟩ := a; ⟨_, (l.mul_left (.cut b)).integ b, ((h.mul_left (.cut b)).integ b).congr fun _ => by rw [mul_sub, map_sub, ← mul_assoc, cut_mul_self]⟩
end NullOff

namespace IsTest
theorem off (a : 𝒯.IsTest ϑ X) (h : 𝒯.Slim U) (b : 𝒯.NullOff S fun i => cut (U i) * X i) (l : 𝒯.Below ϑ U) : 𝒯.NullOff S fun i => cut (ϑ i) * X i := by
  obtain ⟨Q, δ, q, d, l⟩ := l
  have k := h.const_mul q.big fun _ => (big_pos _).le
  have x : 𝒯.Null fun i => cut (fun p => big (Q i) * ϑ i p) * cut (ϑ i) * ((Change.scale (Q i)).loc (X i) - X i) :=
    (a.move (carries_scale q)).congr fun _ => by rw [(Change.scale _).loc_cut' _]; rfl
  have y : 𝒯.NullOff S fun i => cut (fun p => big (Q i) * U i p) * (Change.scale (Q i)).loc (X i) :=
    (b.carry (carries_scale q)).congr fun _ => by rw [map_mul, (Change.scale _).loc_cut' _]; rfl
  have z := Null.layer a.slim (k.min a.slim) ⟨_, d.abs, fun i p m => by
    have := l i p m
    have := mul_le_mul_of_nonneg_right (le_big (Q i)) (h.nonneg i p m)
    have := abs_mul (δ i) (majorant p)
    rw [abs_of_nonneg (h.nonneg i p m), abs_of_pos (majorant_pos p), Real.norm_eq_abs] at *; grind⟩
  refine (((y.mul (.cut a.slim)).sub (x.mul (.cut k)).off).add (z.mul a.tame).off).congr fun i => ?_
  have e : cut (fun p => big (Q i) * ϑ i p) * cut (ϑ i) = cut (ϑ i) := by
    ext p s
    by_cases o : s < ϑ i p
    · simp [cut, o, o.trans_le (le_mul_of_one_le_left (s.2.trans o.le) (one_le_big (Q i)))]
    simp [cut, o]
  rw [e, cut_min]
  linear_combination (1 - cut fun p => big (Q i) * U i p) * X i * cut_mul_self (ϑ i)
theorem off_add (a : 𝒯.IsTest ϑ X) (h : 𝒯.Slim U) (k : 𝒯.Slim V) (b : 𝒯.NullOff S fun i => cut (U i) * X i) (b' : 𝒯.NullOff S fun i => cut (V i) * X i)
    (l : 𝒯.Below ϑ fun i p => U i p + V i p) : 𝒯.NullOff S fun i => cut (ϑ i) * X i := by
  refine a.off (h.max k) (((b.add b').sub (b.mul (.cut k))).congr fun i => ?_) (l.trans (.of_le_mul (.const 2) fun i p m => ?_))
  · ext p s; simp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply, cut]; split_ifs <;> grind
  have := h.nonneg i p m; have := k.nonneg i p m; grind
theorem off_sum {U : ∀ i, A i → P → ℝ} (a : 𝒯.IsTest ϑ X) (c : Bounded R fun i => (#(s i) : ℝ)) (h : (𝒯.terms s).Slim fun x => U x.1 x.2)
    (b : (𝒯.terms s).NullOff (fun x => S x.1) fun x => cut (U x.1 x.2) * X x.1) (l : 𝒯.Below ϑ fun i p => ∑ a ∈ s i, U i a p) :
    𝒯.NullOff S fun i => cut (ϑ i) * X i := by
  obtain ⟨M, χ, k, le, x, e⟩ := h.exists_partition c
  refine a.off k ?_ (l.trans (.sum_finset c (Below.refl.of_le fun x p m => (abs_of_nonneg (h.nonneg x p m)).trans_le (le _ _ x.2.2 p))))
  simp only [e, sum_mul]; exact .sum_finset c ((b.mul x).congr fun _ => mul_right_comm ..)
theorem off_mul (a : 𝒯.IsTest ϑ X) (g : 𝒯.Good u) (z : ∀ i, ∀ p ∈ 𝒯.good i, 0 ≤ u i p) (b : 𝒯.NullOff S fun i => cut (fun p => min (ϑ i p) (u i p)) * X i) :
    𝒯.NullOff S fun i => cut (ϑ i) * (dv (u i) * X i) := by
  have k := a.slim.min_good g z
  have d := Lives.dv (g.sub k.good) (by simp)
  have x := ((d.mul (.layer a.slim k)).null (by grind)).mul a.tame
  refine ((((b.integ k).mul (.cut a.slim)).add (b.mul d.tame)).add (x.sub (a.symm k a.step (by simp))).off).congr fun i => ?_
  simp only [divisor_sub₂, cut_min]
  linear_combination (dv (u i) - dv fun p => min (ϑ i p) (u i p)) * (1 - cut (u i)) * X i * cut_mul_self (ϑ i)
theorem off_layer (a : 𝒯.IsTest V X) (h : 𝒯.Slim U) (l : ∀ i, ∀ p ∈ 𝒯.good i, U i p ≤ V i p) (b : 𝒯.NullOff S fun i => cut (fun p => V i p - U i p) * X i) :
    𝒯.NullOff S fun i => (cut (V i) - cut (U i)) * X i := by
  have t := (Tame.cut a.slim).sub (.cut h)
  have y : 𝒯.NullOff S _ := b.carry h.carries
  refine ((y.sub (a.move h.carries).off).mul t).congr_good (fun i => (t.step i).mul (a.step i)) fun i p m s => ?_
  have := l i p m; have := h.nonneg i p m
  simp only [map_mul, Change.loc_cut]
  generalize (Change.lift (U i)).loc (X i) = Y
  simp only [Change.lift, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply, cut]; grind
theorem null_layer (a : 𝒯.IsTest V X) (h : 𝒯.Slim U) (l : ∀ i, ∀ p ∈ 𝒯.good i, U i p ≤ V i p) (b : 𝒯.Null fun i => cut (fun p => V i p - U i p) * X i) :
    𝒯.Null fun i => (cut (V i) - cut (U i)) * X i := (a.off_layer (S := fun _ => ∅) h l b.off).null (by simp)

theorem null (a : 𝒯.IsTest ϑ X) (h : 𝒯.Slim U) (b : 𝒯.Null fun i => cut (U i) * X i) (l : 𝒯.Below ϑ U) : 𝒯.Null fun i => cut (ϑ i) * X i :=
  (a.off (S := fun _ => ∅) h b.off l).null (by simp)
theorem null_add (a : 𝒯.IsTest ϑ X) (h : 𝒯.Slim U) (k : 𝒯.Slim V) (b : 𝒯.Null fun i => cut (U i) * X i) (b' : 𝒯.Null fun i => cut (V i) * X i)
    (l : 𝒯.Below ϑ fun i p => U i p + V i p) : 𝒯.Null fun i => cut (ϑ i) * X i := (a.off_add (S := fun _ => ∅) h k b.off b'.off l).null (by simp)
theorem null_sum {U : ∀ i, A i → P → ℝ} (a : 𝒯.IsTest ϑ X) (c : Bounded R fun i => (#(s i) : ℝ)) (h : (𝒯.terms s).Slim fun x => U x.1 x.2)
    (b : (𝒯.terms s).Null fun x => cut (U x.1 x.2) * X x.1) (l : 𝒯.Below ϑ fun i p => ∑ a ∈ s i, U i a p) : 𝒯.Null fun i => cut (ϑ i) * X i :=
  (a.off_sum (S := fun _ => ∅) c h b.off l).null (by simp)
theorem null_mul (a : 𝒯.IsTest ϑ X) (g : 𝒯.Good u) (z : ∀ i, ∀ p ∈ 𝒯.good i, 0 ≤ u i p) (b : 𝒯.Null fun i => cut (fun p => min (ϑ i p) (u i p)) * X i) :
    𝒯.Null fun i => cut (ϑ i) * (dv (u i) * X i) := (a.off_mul (S := fun _ => ∅) g z b.off).null (by simp)
end IsTest

end GaussianTensorProducts.Theory
