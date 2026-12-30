import Gln.GaussianModel.TensorProducts.LocalCalculus.SmallFactorProducts

noncomputable section
namespace GaussianTensorProducts.Calculus
open Grand.Limit Finset Theory NNReal Filter

variable {I P : Type} {n : I → ℕ} [Fintype I] [Setting I n P] {ι κ : Type} {R : ι → ℝ} (𝒯 : Theory R P)

def Represents (u v : ι → P → ℝ) : Prop := 𝒯.Actual v ∧ 𝒯.Near u v

def Reps : Pred ι ((P → ℂ) × (P → ℂ)) := fun _ e y =>
  Represents (𝒯.comp e) (fun k p => ((y k).1 p).re) (fun k p => ((y k).2 p).re) ∧ Represents (𝒯.comp e) (fun k p => ((y k).1 p).im) fun k p => ((y k).2 p).im

def Prims : Pred ι ((P → ℝ → ℂ) × (P → ℝ → ℂ)) := fun _ e y => Prim (𝒯.comp e) (y · |>.1) (y · |>.2)

def nullDivisors (i : ι) : Submodule ℂ (P → ℂ) := .pi (𝒯.good i) fun _ => ⊥

def nullScalars (i : ι) : Submodule ℂ (P → ℝ → ℂ) := .pi (𝒯.good i) fun _ => .pi (.Ici 0) fun _ => ⊥

abbrev Section := Choice R (nullDivisors 𝒯) (Reps 𝒯) × Choice R (nullScalars 𝒯) (Prims 𝒯)

def late : Filter (Section 𝒯) := atTop ×ˢ atTop

variable {𝒯}

theorem stable_reps : Stable (Reps 𝒯) := fun _ _ _ _ g h => ⟨⟨h.1.1.comp g, h.1.2.comp g⟩, h.2.1.comp g, h.2.2.comp g⟩

theorem closed_reps : Closed R (Reps 𝒯) := ⟨fun a b => ⟨⟨a.1.1.add b.1.1, a.1.2.add b.1.2⟩, a.2.1.add b.2.1, a.2.2.add b.2.2⟩, fun y b a => by
  simp only [Reps, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Complex.re_sum, Complex.im_sum]
  exact ⟨⟨.sum_finset b a.1.1, .sum_finset b a.1.2⟩, .sum_finset b a.2.1, .sum_finset b a.2.2⟩⟩

theorem stable_prims : Stable (Prims 𝒯) := fun _ _ _ _ g h => Prim.comp h g

theorem closed_prims : Closed R (Prims 𝒯) := ⟨Prim.add, fun y b a => by simp only [Prims, Prod.fst_sum, Prod.snd_sum]; exact .sum _ _ b a⟩

instance : (late 𝒯).NeBot := (neBot_choice closed_reps stable_reps ⟨⟨.zero, .refl⟩, .zero, .refl⟩).prod
  (neBot_choice closed_prims stable_prims ⟨.zero, .const (.const 0), _, .zero, by simp⟩)

namespace Section
variable (r : Section 𝒯) (i : ι) (W W' : P → ℝ≥0)

def hom : Poly P →ₐ[ℂ] Cls P := Poly.lift (complexFunctionClass ∘ₗ r.1.map i)

theorem hom_eq_zero {η} (h : Poly.lift (Poly.of ∘ₗ LinearMap.funLeft ℂ ℂ (Subtype.val : 𝒯.good i → P)) η = 0) : r.hom i η = 0 := by
  refine Eq.trans ?_ ((congrArg (Poly.lift (complexFunctionClass ∘ₗ r.1.map i ∘ₗ Function.ExtendByZero.linearMap ℂ Subtype.val)) h).trans (map_zero _))
  clear h
  induction η using Poly.induction with
  | of u =>
    simp only [hom, Poly.lift_of, LinearMap.comp_apply]
    refine congrArg _ (sub_eq_zero.1 ((map_sub ..).symm.trans (r.1.map_eq_zero fun p m => ?_)))
    exact sub_eq_zero.2 (Subtype.val_injective.extend_apply (fun p : 𝒯.good i => u p) _ ⟨p, m⟩).symm
  | _ => simp [*]

theorem exists_ev : ∃ E : Loc P →ₗ[ℂ] Cls P, (∀ X, Loc.pull (Subtype.val : 𝒯.good i → P) X = 0 → E X = 0) ∧
    ∀ f η, E (scal f * poly η) = complexFunctionClass (fun p => r.2.map i f p (W p)) * r.hom i η := by
  classical
  let a : (𝒯.good i × ℝ≥0 → ℂ) →ₗ[ℂ] P → ℝ → ℂ := .pi fun p => .pi fun s => if h : p ∈ 𝒯.good i then .proj (⟨p, h⟩, s.toNNReal) else 0
  let b : (P → ℝ → ℂ) →ₗ[ℂ] P → ℂ := ⟨⟨fun f p => f p (W p), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let c : Loc P →ₗ[ℂ] 𝒯.good i × ℝ≥0 → Cls P := ⟨⟨fun X x => r.hom i (X x.1 x.2), fun _ _ => funext fun _ => map_add ..⟩, fun _ _ => funext fun _ => by simp⟩
  obtain ⟨L, e⟩ := exists_extend (LinearMap.mul ℂ (Cls P) ∘ₗ complexFunctionClass ∘ₗ b ∘ₗ r.2.map i ∘ₗ a)
  refine ⟨L ∘ₗ c, fun X h => (congrArg L (funext fun x => r.hom_eq_zero i (congrFun₂ h x.1 x.2))).trans L.map_zero, fun f η => ?_⟩
  refine ((congrArg L (by ext; simp [c, Algebra.smul_def])).trans (e (fun x => f x.1 x.2) (r.hom i η))).trans ?_
  have : r.2.map i (a fun x => f x.1 x.2) = r.2.map i f := sub_eq_zero.1 <| (map_sub ..).symm.trans <| r.2.map_eq_zero fun p m s (z : 0 ≤ s) => by simp [a, m, z]
  exact congrArg (fun g => complexFunctionClass (b g) * r.hom i η) this

def ev : Loc P →ₗ[ℂ] Cls P := (r.exists_ev i W).choose

theorem ev_eq_zero_of_pull_eq_zero {X} : Loc.pull (Subtype.val : 𝒯.good i → P) X = 0 → r.ev i W X = 0 := (r.exists_ev i W).choose_spec.1 X
theorem ev_scal (f η) : r.ev i W (scal f * poly η) = complexFunctionClass (fun p => r.2.map i f p (W p)) * r.hom i η := (r.exists_ev i W).choose_spec.2 f η

theorem ev_mul {X} (h : Step X) (η) : r.ev i W (X * poly η) = r.ev i W X * r.hom i η := by
  refine h.induction (fun f ζ => ?_) fun _ _ a b => by simp only [add_mul, map_add, a, b]
  rw [mul_assoc, ← map_mul, ev_scal, ev_scal, map_mul, mul_assoc]

theorem exists_ev₂ : ∃ E : (P → ℝ≥0 → Loc P) →+ Cls P, ∀ X Y, Step X → Step Y → E (Loc.tensor X Y) = r.ev i W X * r.ev i W' Y := by
  let a : (P × ℝ≥0 → ℂ) →ₗ[ℂ] P → ℝ → ℂ := .pi fun p => .pi fun s => .proj (p, s.toNNReal)
  obtain ⟨L, e⟩ := exists_extend ((LinearMap.mul ℂ (Cls P)).compl₁₂ (r.ev i W ∘ₗ scal.toLinearMap ∘ₗ a) (r.ev i W'))
  refine ⟨.mk' (fun F => L fun x => F x.1 x.2) fun _ _ => L.map_add .., fun X Y x y => x.induction (fun f η => ?_) fun X X' a b => ?_⟩
  · refine ((congrArg L (by ext; simp [Loc.tensor, Algebra.smul_def]; ring)).trans (e (fun x => f x.1 x.2) (Y * poly η))).trans ?_
    have : scal (a fun x => f x.1 x.2) = scal f * poly 1 := by ext; simp [a]
    simp only [LinearMap.compl₁₂_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, this, LinearMap.mul_apply', ev_scal, r.ev_mul _ _ y]
    rw [map_one]; ring
  rw [map_add, add_mul, ← a, ← b, ← map_add]; congr; ext; simp [Loc.tensor, add_mul]

end Section

variable {e : κ → ι} {ϑ m u v : κ → P → ℝ} {S T : κ → Set P} {η : κ → Poly P} {X : κ → Loc P} (fib : Fibres R e)
include fib

theorem eventually_gen (a : (𝒯.comp e).Actual v) (b : (𝒯.comp e).Near u v) : ∀ᶠ r in late 𝒯, ∀ {ϑ m S T F}, Core (𝒯.comp e) ϑ m S F →
    Core (𝒯.comp e) ϑ m T fun k x => F k x * (r.hom (e k) (gen (u k)) - cl (v k)) := by
  refine (Eventually.prod_inl (eventually_map closed_reps stable_reps (v := fun k p => (u k p : ℂ)) (w := fun k p => (v k p : ℂ)) ?_ ?_ fib ⟨⟨a, b⟩, .zero, .refl⟩) _).mono ?_
  · rintro κ e y c l ⟨⟨a, b⟩, a', b'⟩
    have x : Bounded (fun k => R (e k)) fun k => (c k).re := .of_le_const 1 fun k => (Complex.abs_re_le_norm _).trans (l k)
    have y : Bounded (fun k => R (e k)) fun k => (c k).im := .of_le_const 1 fun k => (Complex.abs_im_le_norm _).trans (l k)
    exact ⟨⟨(a.const_mul x).sub (a'.const_mul y), (b.const_mul x).sub (b'.const_mul y)⟩, (a'.const_mul x).add (a.const_mul y), (b'.const_mul x).add (b.const_mul y)⟩
  · rintro y ⟨⟨a, b⟩, a', b'⟩ h
    replace h (k p m) : (y k).1 p = u k p := sub_eq_zero.1 (h k p m)
    exact ⟨⟨a, .trans (.of_eq fun k p m => by rw [h k p m]) b⟩, a', .trans (.of_eq fun k p m => by rw [h k p m]) b'⟩
  rintro r ⟨⟨x, y⟩, x', y'⟩ ϑ m S T F c
  refine ((c.idle (x.sub a) (y.symm.trans b)).add ((c.idle x' (y'.symm.idle .zero)).smul (.const .I))).congr fun k x => ?_
  simp only [Section.hom, Poly.lift_of, LinearMap.comp_apply, complexClass_apply, cl_sub, Algebra.smul_def]; ring

theorem Scal.eventually {f} (h : Scal (𝒯.comp e) f) : ∀ᶠ r in late 𝒯, Prim (𝒯.comp e) f fun k => r.2.map (e k) (f k) := by
  obtain ⟨φ, a⟩ := h.prim
  refine (eventually_map closed_prims stable_prims (v := f) (w := φ) (fun _ _ _ _ l h => Prim.smul h (.of_le_const 1 l)) ?_ fib a).prod_inr _
  rintro y ⟨a, -, δ, d, l⟩ z
  refine ⟨a, h, δ, d, fun k p m s o => le_of_eq_of_le ?_ (l k p m s o)⟩
  congr 2
  exact intervalIntegral.integral_congr fun t x => (sub_eq_zero.1 (z k p m t ((le_min le_rfl o).trans x.1))).symm

theorem Mono.eventually (h : Mono (𝒯.comp e) m T η) :
    ∀ᶠ r in late 𝒯, ∀ {ϑ S F}, Core (𝒯.comp e) ϑ m S F → Core (𝒯.comp e) ϑ m (fun k => S k ∩ T k) fun k x => F k x * r.hom (e k) (η k) := by
  induction h with
  | one => exact .of_forall fun _ _ _ _ h => by simpa
  | good _ g ih =>
    obtain ⟨v, a, b⟩ := g
    filter_upwards [ih, eventually_gen fib a b] with r x y _ _ _ c
    exact ((y (x c)).add ((x c).fixed a)).congr fun _ _ => by rw [map_mul]; ring
  | pos _ g z ih =>
    obtain ⟨v, a, b⟩ := g
    filter_upwards [ih, eventually_gen fib a b] with r x y _ _ _ c
    simp only [← Set.inter_assoc]
    exact ((y (x c)).add ((x c).pos a b z)).congr fun _ _ => by rw [map_mul]; ring
  | mono _ l ih => exact ih.mono fun _ x _ _ _ c => (x c).mono fun k _ _ h => ⟨h.1, l k h.2⟩

theorem Term.eventually (h : Term (𝒯.comp e) ϑ m S X) (b : (𝒯.comp e).Slim ϑ) : ∀ᶠ r in late 𝒯, ∀ σ, Core (𝒯.comp e) ϑ m S fun k x => r.ev (e k) (x σ) (X k) := by
  obtain ⟨-, d⟩ | @⟨f, η, T, Q, s, a, q, l⟩ := h
  · exact .of_forall fun r σ => (Core.core_of_isBoundedMinCombination .zero .zero (by simp) σ).congr fun k _ => complexFunctionClass.map_zero.trans (r.ev_eq_zero_of_pull_eq_zero _ _ (d k)).symm
  filter_upwards [s.eventually fib, a.eventually fib] with r x y σ
  obtain ⟨δ, d, near⟩ := x.below b
  have : (𝒯.comp e).Below (fun k p => Q k * |m k p| + δ k * majorant p) m :=
    (Below.refl.abs.const_mul q).add (.below_of_isNegligibleAtGoodPlaces ⟨_, d.abs, fun k p _ => by simp [abs_of_pos (majorant_pos p)]⟩)
  refine ((y (Core.core_of_isBoundedMinCombination (S := fun k => {p | p ∈ T k → p ∈ S k}) x.isBoundedMinCombination₂ this (fun k p g h t o => ?_) σ)).mono fun _ _ _ h => h.1 h.2).congr fun _ _ => (r.ev_scal ..).symm
  obtain ⟨h, h'⟩ := Classical.not_imp.1 h
  exact (norm_le_insert _ _).trans (add_le_add ((s.norm_integral_le k p ⟨o.1, le_max_of_le_left o.2⟩).trans (l k p g h h')) (near k p g t o))

theorem Kill.eventually (h : Kill (𝒯.comp e) m η) :
    ∀ᶠ r in late 𝒯, ∀ {ϑ S F}, Core (𝒯.comp e) ϑ m S F → Certified (𝒯.comp e) ϑ S fun k x => F k x * r.hom (e k) (η k) := by
  obtain ⟨h, rfl⟩ | ⟨_, ⟨Y, f, b⟩, rfl⟩ := h
  · exact .of_forall fun _ _ _ _ c => (c.certified h).congr (by simp)
  filter_upwards [eventually_gen fib f.actual b] with r x _ _ _ c
  exact (((x c.forget).certified .zero).add (c.kills (.inr ⟨Y, f, rfl⟩))).congr fun _ _ => by ring

end GaussianTensorProducts.Calculus
