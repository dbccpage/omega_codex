import Gln.GaussianModel.TensorProducts.LocalCalculus.NullClasses
import Gln.GaussianModel.TensorProducts.LocalCalculus.BoundedSums

noncomputable section
namespace GaussianTensorProducts.Calculus
open Grand.Limit Finset Theory MeasureTheory

variable {I P : Type} {n : I → ℕ} [Fintype I] [Setting I n P]

def ind (U : P → ℝ) (p : P) (s : ℝ) : ℂ := if s < U p then 1 else 0

inductive Scal : ∀ {ι : Type} {R : ι → ℝ}, Theory R P → (ι → P → ℝ → ℂ) → Prop
  | const {ι} {R : ι → ℝ} {𝒯 : Theory R P} {c : ι → ℂ} : Bounded R c → Scal 𝒯 fun i _ _ => c i
  | cut {ι} {R : ι → ℝ} {𝒯 : Theory R P} {U} : 𝒯.Slim U → Scal 𝒯 fun i => ind (U i)
  | faint {ι} {R : ι → ℝ} {𝒯 : Theory R P} {w} : 𝒯.Faint w → Scal 𝒯 fun i p _ => w i p
  | add {ι} {R : ι → ℝ} {𝒯 : Theory R P} {f g} : Scal 𝒯 f → Scal 𝒯 g → Scal 𝒯 fun i => f i + g i
  | mul {ι} {R : ι → ℝ} {𝒯 : Theory R P} {f g} : Scal 𝒯 f → Scal 𝒯 g → Scal 𝒯 fun i => f i * g i
  | sum {ι} {R : ι → ℝ} {𝒯 : Theory R P} {A : ι → Type} {s : ∀ i, Finset (A i)} (f : ∀ i, A i → P → ℝ → ℂ) :
    Bounded R (fun i => (#(s i) : ℝ)) → Scal (𝒯.terms s) (fun x => f x.1 x.2) → Scal 𝒯 fun i => ∑ a ∈ s i, f i a

variable {ι κ : Type} {R : ι → ℝ} {𝒯 : Theory R P} {f g : ι → P → ℝ → ℂ} {U ϑ : ι → P → ℝ}

namespace Scal

theorem comp (h : Scal 𝒯 f) (e : κ → ι) : Scal (𝒯.comp e) fun k => f (e k) := by
  induction h generalizing κ with
  | const b => exact .const (b.comp e)
  | cut a => exact .cut (a.comp e)
  | faint a => obtain ⟨δ, a, b⟩ := a; exact .faint ⟨_, a.comp e, fun _ => b _⟩
  | add _ _ a b => exact (a e).add (b e)
  | mul _ _ a b => exact (a e).mul (b e)
  | @sum _ _ _ _ s f b _ a => exact .sum (fun k => f (e k)) (b.comp e) (a fun x : Σ k, s (e k) => ⟨e x.1, x.2⟩)

theorem step (h : Scal 𝒯 f) (i) : Step (scal (f i)) := by
  induction h with
  | const _ | faint _ => exact .lab _
  | cut _ => exact cut_eq (P := P) _ ▸ Step.cut _
  | add _ _ a b => rw [map_add]; exact (a i).add (b i)
  | mul _ _ a b => rw [map_mul]; exact (a i).mul (b i)
  | sum f _ _ a => rw [map_sum]; exact .sum fun x m => a ⟨i, x, m⟩

theorem memLp (h : Scal 𝒯 f) (i p) : MemLp (f i p) ⊤ := by
  induction h with
  | const _ | faint _ => exact memLp_top_const _
  | cut _ => exact (memLp_top_const (1 : ℂ)).indicator measurableSet_Iio |>.ae_eq (.of_forall fun s => Set.indicator_apply ..)
  | add _ _ a b => exact (a i).add (b i)
  | mul _ _ a b => exact MemLp.mul (r := ⊤) (a i) (b i)
  | sum f _ _ a => beta_reduce; rw [Finset.sum_apply]; exact memLp_finsetSum' _ fun x m => a ⟨i, x, m⟩

theorem integrable (h : Scal 𝒯 f) (i p a b) : IntervalIntegrable (f i p) volume a b :=
  (((h.memLp i p).locallyIntegrable le_top).integrableOn_isCompact isCompact_uIcc).intervalIntegrable

theorem bounded (h : Scal 𝒯 f) : ∃ Q : ι → ℝ, Bounded R Q ∧ ∀ i, ∀ p ∈ 𝒯.good i, ∀ s, ‖f i p s‖ ≤ Q i := by
  induction h with
  | const b => exact ⟨_, b.norm, fun _ _ _ _ => le_rfl⟩
  | cut _ => exact ⟨_, .const 1, fun _ _ _ _ => by simp only [ind]; split_ifs <;> simp⟩
  | faint a => obtain ⟨δ, a, b⟩ := a; exact ⟨_, a.bounded, fun i p m _ => b i p m⟩
  | add _ _ a b => obtain ⟨⟨_, a, x⟩, _, b, y⟩ := And.intro a b; exact ⟨_, a.add b, fun i p m s => norm_add_le_of_le (x i p m s) (y i p m s)⟩
  | mul _ _ a b => obtain ⟨⟨_, a, x⟩, _, b, y⟩ := And.intro a b; exact ⟨_, a.mul b, fun i p m s => norm_mul_le_of_le (x i p m s) (y i p m s)⟩
  | @sum _ _ _ _ t f b _ a =>
    obtain ⟨_, a, x⟩ := a
    obtain ⟨Q, q, -, l⟩ := Bounded.exists_uniform Sigma.fst a
    exact ⟨_, b.mul q, fun i p m s => by simpa using norm_sum_le_of_le (t i) (n := fun _ => Q i) fun a h => (x ⟨i, a, h⟩ p m s).trans ((le_abs_self _).trans (l _))⟩

end Scal

theorem integral_ind_mul (g : ℝ → ℂ) {u s : ℝ} (a : 0 ≤ u) (b : 0 ≤ s) : ∫ t in 0..s, (if t < u then 1 else 0) * g t = ∫ t in 0..min s u, g t := by
  rw [intervalIntegral.integral_of_le b, intervalIntegral.integral_of_le (le_min b a), integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
    ← Set.Ioo_inter_Iio, ← setIntegral_indicator measurableSet_Iio]
  simp [Set.indicator]

inductive IsBoundedMinCombination : ∀ {ι : Type} {R : ι → ℝ}, Theory R P → (ι → P → ℝ → ℂ) → Prop
  | id {ι : Type} {R : ι → ℝ} {𝒯 : Theory R P} : IsBoundedMinCombination 𝒯 fun _ _ s => s
  | min {ι : Type} {R : ι → ℝ} {𝒯 : Theory R P} {U : ι → P → ℝ} : 𝒯.Actual U → 𝒯.Vertical U → (∀ i p, 0 ≤ U i p) → IsBoundedMinCombination 𝒯 fun i p s => (min s (U i p) : ℝ)
  | add {ι : Type} {R : ι → ℝ} {𝒯 : Theory R P} {f g : _} : IsBoundedMinCombination 𝒯 f → IsBoundedMinCombination 𝒯 g → IsBoundedMinCombination 𝒯 fun i => f i + g i
  | smul {ι : Type} {R : ι → ℝ} {𝒯 : Theory R P} {f : _} {c : ι → ℂ} : IsBoundedMinCombination 𝒯 f → Bounded R c → IsBoundedMinCombination 𝒯 fun i => c i • f i
  | sum {ι : Type} {R : ι → ℝ} {𝒯 : Theory R P} {A : ι → Type} {s : ∀ i, Finset (A i)} (f : ∀ i, A i → P → ℝ → ℂ) :
    Bounded R (fun i => (#(s i) : ℝ)) → IsBoundedMinCombination (𝒯.terms s) (fun x => f x.1 x.2) → IsBoundedMinCombination 𝒯 fun i => ∑ a ∈ s i, f i a

namespace IsBoundedMinCombination

theorem comp (h : IsBoundedMinCombination 𝒯 f) (e : κ → ι) : IsBoundedMinCombination (𝒯.comp e) fun k => f (e k) := by
  induction h generalizing κ with
  | id => exact .id
  | min a v z => exact .min (a.comp e) (v.comp e) fun _ => z _
  | add _ _ a b => exact (a e).add (b e)
  | smul _ b a => exact (a e).smul (b.comp e)
  | @sum _ _ _ _ s f b _ a => exact .sum (fun k => f (e k)) (b.comp e) (a fun x : Σ k, s (e k) => ⟨e x.1, x.2⟩)

theorem zero : IsBoundedMinCombination 𝒯 fun _ => 0 := by simpa using (IsBoundedMinCombination.id (𝒯 := 𝒯)).smul (.const 0)

theorem stop (h : IsBoundedMinCombination 𝒯 f) (a : 𝒯.Actual U) (v : 𝒯.Vertical U) (z : ∀ i p, 0 ≤ U i p) : IsBoundedMinCombination 𝒯 fun i p s => f i p (Min.min s (U i p)) := by
  induction h with
  | id => exact .min a v z
  | min a' v' z' => simpa only [min_assoc] using IsBoundedMinCombination.min (a.min a' (v.min v')) (v.min v') fun i p => le_min (z i p) (z' i p)
  | add _ _ x y => exact (x a v z).add (y a v z)
  | smul _ b x => exact (x a v z).smul b
  | sum f b _ x => convert IsBoundedMinCombination.sum (fun i a p s => f i a p (Min.min s (U i p))) b (x (a.comp _) (v.comp _) fun _ => z _); simp

theorem good (h : IsBoundedMinCombination 𝒯 f) (u : 𝒯.Slim U) : 𝒯.GoodComplex fun i p => f i p (U i p) := by
  induction h with
  | id => exact .ofReal u.good
  | min a v z => exact .ofReal (u.good.min a.good (u.vertical.min v))
  | add _ _ x y => exact (x u).add (y u)
  | smul _ b x => exact (x u).const_mul b
  | sum f b _ x => simpa using GoodComplex.sum_finset (w := fun i a p => f i a p (U i p)) b (x (u.comp _))

end IsBoundedMinCombination

variable (𝒯) in
structure Prim (f φ : ι → P → ℝ → ℂ) : Prop where
  isBoundedMinCombination₂ : IsBoundedMinCombination 𝒯 φ
  scal : Scal 𝒯 f
  near : ∃ δ : ι → ℝ, Negligible R δ ∧ ∀ i, ∀ p ∈ 𝒯.good i, ∀ s ≥ 0, ‖(∫ t in 0..s, f i p t) - φ i p s‖ ≤ δ i * (majorant p + s)

namespace Prim
variable {φ ψ : ι → P → ℝ → ℂ}

theorem comp (h : Prim 𝒯 f φ) (e : κ → ι) : Prim (𝒯.comp e) (fun k => f (e k)) fun k => φ (e k) :=
  let ⟨_, a, b⟩ := h.near; ⟨h.1.comp e, h.2.comp e, _, a.comp e, fun _ => b _⟩

theorem one : Prim 𝒯 (fun _ => 1) fun _ _ s => s := ⟨.id, .const (.const 1), _, .zero, by simp⟩

theorem add (h : Prim 𝒯 f φ) (k : Prim 𝒯 g ψ) : Prim 𝒯 (fun i => f i + g i) fun i => φ i + ψ i := by
  obtain ⟨⟨_, a, x⟩, _, b, y⟩ := And.intro h.near k.near
  refine ⟨h.1.add k.1, h.2.add k.2, _, a.add b, fun i p m s z => ?_⟩
  simp only [Pi.add_apply, intervalIntegral.integral_add (h.2.integrable ..) (k.2.integrable ..), add_sub_add_comm, add_mul]
  exact norm_add_le_of_le (x i p m s z) (y i p m s z)

theorem smul {c : ι → ℂ} (h : Prim 𝒯 f φ) (b : Bounded R c) : Prim 𝒯 (fun i => c i • f i) fun i => c i • φ i := by
  obtain ⟨_, a, x⟩ := h.near
  refine ⟨h.1.smul b, (Scal.const b).mul h.2, _, b.norm.mul_negligible a, fun i p m s z => ?_⟩
  simpa [← mul_sub, mul_assoc] using mul_le_mul_of_nonneg_left (x i p m s z) (norm_nonneg (c i))

theorem sum {A : ι → Type} {t : ∀ i, Finset (A i)} (f φ : ∀ i, A i → P → ℝ → ℂ) (b : Bounded R fun i => (#(t i) : ℝ))
    (h : Prim (𝒯.terms t) (fun x => f x.1 x.2) fun x => φ x.1 x.2) : Prim 𝒯 (fun i => ∑ a ∈ t i, f i a) fun i => ∑ a ∈ t i, φ i a := by
  obtain ⟨_, a, x⟩ := h.near
  obtain ⟨δ, d, -, l⟩ := Negligible.exists_uniform Sigma.fst a
  refine ⟨.sum _ b h.1, .sum _ b h.2, _, b.mul_negligible d, fun i p m s z => ?_⟩
  simp only [Finset.sum_apply]
  rw [intervalIntegral.integral_finsetSum fun a k => h.2.integrable ⟨i, a, k⟩ .., ← sum_sub_distrib]
  refine (norm_sum_le_of_le (t i) (n := fun _ => δ i * (majorant p + s)) fun a k => ?_).trans (by simp [mul_assoc])
  exact (x ⟨i, a, k⟩ p m s z).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (l _)) (add_nonneg (majorant_pos p).le z))

theorem stop {V : ι → P → ℝ} (h : Prim 𝒯 f φ) (u : 𝒯.Slim U) (a : 𝒯.Actual V) (e : 𝒯.Near U V) (z : ∀ i p, 0 ≤ V i p) :
    Prim 𝒯 (fun i => ind (U i) * f i) fun i p s => φ i p (min s (V i p)) := by
  refine ⟨h.1.stop a (u.vertical.near e.symm) z, (Scal.cut u).mul h.2, ?_⟩
  obtain ⟨⟨δ, d, x⟩, ⟨Q, q, y⟩, ε, k, pos, l⟩ := And.intro h.near (And.intro h.2.bounded (NegligibleOn.exists_pos e))
  refine ⟨_, (q.mul_negligible k).add d, fun i p m s o => ?_⟩
  simp only [Pi.mul_apply, ind, integral_ind_mul _ (u.nonneg i p m) o]
  have h0 := majorant_pos p
  have q0 := (norm_nonneg _).trans (y i p m 0)
  have d0 := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (x i p m s o)) (by positivity)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∫ t in 0..min s (V i p), f i p t) _).trans ?_
  rw [intervalIntegral.integral_interval_sub_left (h.2.integrable ..) (h.2.integrable ..), add_mul, mul_assoc]
  grw [x i p m _ (le_min o (z i p)), intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => y i p m t]
  gcongr
  · exact (abs_min_sub_min_le_max ..).trans (max_le (by simpa using mul_nonneg (pos i).le (by positivity)) ((l i p m).trans (by nlinarith [pos i])))
  exact min_le_left ..

end Prim

theorem Scal.prim (h : Scal 𝒯 f) : ∃ φ, Prim 𝒯 f φ := by
  suffices ∀ g φ, Prim 𝒯 g φ → ∃ ψ, Prim 𝒯 (fun i => f i * g i) ψ by simpa using this _ _ .one
  intro g φ k
  induction h with
  | const b => exact ⟨_, k.smul b⟩
  | cut u => obtain ⟨V, a, e, z⟩ := u.good.exists_nonneg u.nonneg; exact ⟨_, k.stop u a e z⟩
  | faint w =>
    refine ⟨_, .zero, (Scal.faint w).mul k.2, ?_⟩
    obtain ⟨⟨δ, d, x⟩, Q, q, y⟩ := And.intro w k.2.bounded
    refine ⟨_, d.mul_bounded q, fun i p m s o => ?_⟩
    have l (t) := norm_mul_le_of_le (x i p m) (y i p m t)
    simp only [Pi.zero_apply, sub_zero]
    exact (intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => l t).trans
      (mul_le_mul_of_nonneg_left (by simp [abs_of_nonneg o, (majorant_pos p).le]) ((norm_nonneg _).trans (l 0)))
  | add _ _ a b => obtain ⟨⟨_, a⟩, _, b⟩ := And.intro (a g φ k) (b g φ k); simp only [add_mul]; exact ⟨_, a.add b⟩
  | mul _ _ a b => obtain ⟨_, b⟩ := b g φ k; simpa only [mul_assoc] using a _ _ b
  | @sum _ _ _ _ t f b _ a =>
    classical
    obtain ⟨ψ, a⟩ := a _ _ (k.comp Sigma.fst)
    simp only [sum_mul]
    exact ⟨_, .sum _ (fun i a => if h : a ∈ t i then ψ ⟨i, a, h⟩ else 0) b (by simpa using a)⟩

theorem exists_size (u : 𝒯.Slim U) : ∃ Q : ι → ℝ, Bounded R Q ∧ ∀ i, ∀ p ∈ 𝒯.good i, U i p ≤ Q i * majorant p :=
  let ⟨_, _, q, d, l⟩ := u.good.size
  ⟨_, q.add d.bounded, fun i p m => (le_abs_self _).trans ((l i p m).trans_eq (by rw [abs_of_pos (majorant_pos p), add_mul]))⟩

theorem Prim.below {φ} (h : Prim 𝒯 f φ) (u : 𝒯.Slim U) :
    ∃ δ : ι → ℝ, Negligible R δ ∧ ∀ i, ∀ p ∈ 𝒯.good i, ∀ s ∈ Set.Icc 0 (U i p), ‖(∫ t in 0..s, f i p t) - φ i p s‖ ≤ δ i * majorant p := by
  obtain ⟨⟨δ, d, x⟩, Q, q, y⟩ := And.intro h.near (exists_size u)
  refine ⟨_, d.abs.mul_bounded ((Bounded.const 1).add q), fun i p m s o => (x i p m s o.1).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul (le_abs_self _) (by linarith [o.2, y i p m]) (add_nonneg (majorant_pos p).le o.1) (abs_nonneg _)

theorem Scal.good (h : Scal 𝒯 f) (u : 𝒯.Slim U) : 𝒯.GoodComplex fun i p => ∫ t in 0..max (U i p) 0, f i p t := by
  obtain ⟨φ, k⟩ := h.prim
  obtain ⟨δ, d, l⟩ := k.below u
  replace l (i p m) := l i p m _ ⟨u.nonneg i p m, le_rfl⟩
  refine .congr (w := fun i p => ∫ t in 0..U i p, f i p t) ?_ fun i p m => by rw [max_eq_left (u.nonneg i p m)]
  exact ⟨(k.1.good u).re.near ⟨δ, d, fun i p m => (Complex.abs_re_le_norm _).trans (l i p m)⟩,
    (k.1.good u).im.near ⟨δ, d, fun i p m => (Complex.abs_im_le_norm _).trans (l i p m)⟩⟩

end GaussianTensorProducts.Calculus
