import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.Operators
import Mathlib.LinearAlgebra.PiTensorProduct.Generators

noncomputable section

namespace SteinbergRankThree.Lam

open Maass Half Filter Topology Set Function
open scoped NNReal

variable [Datum] {σ : Scale} {ι : Type} [Fintype ι] {P : ι → Type} [∀ a, Leaf (P a)] {𝕜 : Coef}

def outer (f : ∀ a, P a → Cl) (z : ∀ a, P a) : Cl := ∏ a, f a (z a)

theorem isFn_outer {f : ∀ a, P a → Cl} (h : ∀ a, IsFn 𝕜 (f a)) : IsFn 𝕜 (outer f) := .prod fun a _ => (h a).comp (isFn_apply a)

protected theorem IsMult.outer {f : ∀ a, σ → P a → Cl} (h : ∀ a, IsMult (f a)) : IsMult fun i => outer (f · i) :=
  .prod fun a _ => (h a).comp (isFn_apply (𝕜 := ⊥) a)

@[elab_as_elim] theorem outer_induction {p : ((∀ a, P a) → Cl) → Prop} {f} (h : IsFn 𝕜 f) (pure : ∀ c ∈ 𝕜, ∀ f : ∀ a, P a → Cl, (∀ a, IsFn ⊥ (f a)) → p (c • outer f))
    (add : ∀ f g, IsFn 𝕜 f → IsFn 𝕜 g → p f → p g → p (f + g)) : p f := by
  classical
  have one (a) {u : P a → Cl} (h : IsFn ⊥ u) : ∃ f : ∀ a, P a → Cl, (∀ a, IsFn ⊥ (f a)) ∧ outer f = fun z => u (z a) :=
    ⟨Pi.mulSingle a u, (forall_update_iff _ fun a (u : P a → Cl) => IsFn ⊥ u).2 ⟨h, fun _ _ => isFn_one⟩,
      funext fun z => (Fintype.prod_eq_single a fun b n => by simp [n]).trans (by simp)⟩
  have k {g} (m : g ∈ Submonoid.closure (generators (∀ a, P a))) : ∃ f : ∀ a, P a → Cl, (∀ a, IsFn ⊥ (f a)) ∧ outer f = g := by
    induction m using Submonoid.closure_induction with
    | mem g m =>
      obtain ⟨v, rfl⟩ | ⟨w, m, rfl⟩ := m
      · exact one v.1 (isFn_coord v.2)
      · obtain ⟨a, w, k, rfl⟩ := mem_iUnion.1 m; exact one a (isFn_wall_inv k)
    | one => exact ⟨1, fun _ => isFn_one, by ext; simp [outer]⟩
    | mul _ _ _ _ u v =>
      obtain ⟨f, u, rfl⟩ := u; obtain ⟨g, v, rfl⟩ := v
      exact ⟨f * g, fun a => (u a).mul (v a), funext fun _ => Finset.prod_mul_distrib⟩
  have e {f : (∀ a, P a) → Cl} : IsFn 𝕜 f ↔ f ∈ Submodule.span 𝕜.field (Submonoid.closure (generators (∀ a, P a))) := by
    rw [← Algebra.adjoin_eq_span]; exact mem_Fn.symm
  replace h := e.1 h
  induction h using Submodule.closure_induction with
  | zero => simpa using pure 0 (zero_mem _) 1 fun _ => isFn_one
  | add f g u v x y => exact add f g (e.2 u) (e.2 v) x y
  | smul_mem c g m => obtain ⟨f, k, rfl⟩ := k m; exact pure c c.2 f k

theorem IsLinear.ext_outer {A B : ((∀ a, P a) → Cl) → _} (a : IsLinear 𝕜 A) (b : IsLinear 𝕜 B) (e : ∀ f, (∀ a, IsFn ⊥ (f a)) → A (outer f) = B (outer f))
    {f} (h : IsFn 𝕜 f) : A f = B f :=
  outer_induction (f := f) h (fun c m f k => have h := (isFn_outer k).mono (bot_le (a := 𝕜)); by rw [a.smul m h, b.smul m h, e f k])
    fun f g u v x y => by rw [a.add u v, b.add u v, x, y]

theorem IsOper.ext_outer {A B : σ → ((∀ a, P a) → Cl) → _} (a : IsOper A) (b : IsOper B)
    (e : ∀ᶠ i in σ.𝒰, ∀ f, (∀ a, IsFn ⊥ (f a)) → A i (outer f) = B i (outer f)) : ∀ᶠ i in σ.𝒰, ∀ 𝕜 f, IsFn 𝕜 f → A i f = B i f := by
  obtain ⟨F, a, b⟩ := (a.eventually_linear.and b.eventually_linear).exists
  filter_upwards [a, b, e] with i a b e 𝕜 f h using (a (𝕜 ⊔ F) le_sup_right).ext_outer (b _ le_sup_right) e (h.mono le_sup_left)

variable [DecidableEq ι]

def onFactor (a : ι) (A : (P a → Cl) → P a → Cl) (f : (∀ a, P a) → Cl) (z : ∀ a, P a) : Cl := A (fun y => f (update z a y)) (z a)

def onFactors (A : ∀ a, (P a → Cl) → P a → Cl) (f : (∀ a, P a) → Cl) : (∀ a, P a) → Cl := Finset.univ.toList.foldr (fun a => onFactor a (A a)) f

@[fun_prop] theorem isFn_update {Q : Type} [Leaf Q] {a} {u : Q → ∀ a, P a} {v : Q → P a} (h : IsFn 𝕜 u) (k : IsFn 𝕜 v) :
    IsFn 𝕜 fun s => update (u s) a (v s) := isFn_pi fun b => by
  obtain rfl | n := eq_or_ne b a
  · simpa
  · simpa [n] using (isFn_apply b).comp h

theorem _root_.SteinbergRankThree.Half.IsFn.eventually_slice {f : (∀ a, P a) → Cl} (h : IsFn 𝕜 f) (z a) : ∀ᶠ 𝕜 in atTop, IsFn 𝕜 fun y => f (update z a y) := by
  filter_upwards [eventually_ge_atTop 𝕜, Coef.eventually_has z] with _ l k using (h.mono l).comp (isFn_update (isFn_point k) isFn_id)

theorem update_mem_region {z : ∀ a, P a} {a y R} (h : z ∈ region _ R) (k : y ∈ region (P a) R) : update z a y ∈ region _ R :=
  mem_region_pi.2 ((forall_update_iff z fun b y => y ∈ region (P b) R).2 ⟨k, fun b _ => mem_region_pi.1 h b⟩)

omit [∀ a, Leaf (P a)] in
theorem outer_update (f : ∀ a, P a → Cl) (a u z y) : outer (update f a u) (update z a y) = (∏ b ∈ Finset.univ.erase a, f b (z b)) * u y := by
  rw [outer, ← Finset.prod_erase_mul _ _ (Finset.mem_univ a), update_self, update_self]
  exact congrArg (· * _) (Finset.prod_congr rfl fun b m => by simp [Finset.ne_of_mem_erase m])

omit [∀ a, Leaf (P a)] in
theorem onFactors_induction (A : ∀ a, (P a → Cl) → P a → Cl) {f} (p : Finset ι → ((∀ a, P a) → Cl) → Prop) (h : p ∅ f)
    (k : ∀ s, ∀ a ∉ s, ∀ g, p s g → p (insert a s) (onFactor a (A a) g)) : p .univ (onFactors A f) := by
  suffices ∀ l : List ι, l.Nodup → p l.toFinset (l.foldr (fun a => onFactor a (A a)) f) by simpa [onFactors] using this _ Finset.univ.nodup_toList
  intro l n
  induction l with
  | nil => exact h
  | cons a l e => rw [List.toFinset_cons]; exact k _ a (by simpa using n.notMem) _ (e n.of_cons)

section

variable {a : ι} {A : (P a → Cl) → P a → Cl} {𝕜₀ : Coef} (h : ∀ 𝕜 ≥ 𝕜₀, IsLinear 𝕜 A)
include h

theorem apply_const_mul {f} (k : IsFn 𝕜 f) (c z) : A (fun y => c * f y) z = c * A f z := by
  obtain ⟨F, l, m⟩ := ((eventually_ge_atTop (𝕜₀ ⊔ 𝕜)).and (Coef.eventually_mem c)).exists
  exact congrFun ((h F (le_sup_left.trans l)).smul m (k.mono (le_sup_right.trans l))) z

theorem onFactor_outer {f : ∀ a, P a → Cl} (k : IsFn 𝕜 (f a)) : onFactor a A (outer f) = outer (update f a (A (f a))) := by
  ext z
  have x := outer_update f a (f a) z; have y := outer_update f a (A (f a)) z (z a)
  simp only [update_eq_self] at x y
  simp only [onFactor, x, y, apply_const_mul h k]

theorem onFactor_mul_left {f g : (∀ a, P a) → Cl} (k : IsFn 𝕜 f) (e : ∀ z y, g (update z a y) = g z) : onFactor a A (g * f) = g * onFactor a A f := by
  ext z
  obtain ⟨_, k⟩ := (k.eventually_slice z a).exists
  simp only [onFactor, Pi.mul_apply, e, apply_const_mul h k]

theorem isLinear_onFactor (l : 𝕜₀ ≤ 𝕜) : IsLinear 𝕜 (onFactor a A) := by
  have add {f g : (∀ a, P a) → Cl} (u : IsFn 𝕜 f) (v : IsFn 𝕜 g) : onFactor a A (f + g) = onFactor a A f + onFactor a A g := funext fun z =>
    let ⟨F, l, u, v⟩ := ((eventually_ge_atTop 𝕜₀).and ((u.eventually_slice z a).and (v.eventually_slice z a))).exists
    congrFun ((h F l).add u v) _
  have smul (c : Cl) {𝕜} {f : (∀ a, P a) → Cl} (k : IsFn 𝕜 f) : onFactor a A (c • f) = c • onFactor a A f :=
    onFactor_mul_left h (g := fun _ => c) k fun _ _ => rfl
  refine ⟨fun {f} k => outer_induction (f := f) k (fun c m f k => ?_) fun f g u v x y => add u v ▸ x.add y, add, fun _ => smul _⟩
  rw [smul c (isFn_outer k), onFactor_outer h (k a)]
  exact (isFn_const m).mul (isFn_outer ((forall_update_iff f fun _ u => IsFn 𝕜 u).2 ⟨(h 𝕜 l).isFn ((k a).mono bot_le), fun b _ => (k b).mono bot_le⟩))

end

section

variable {A : ∀ a, (P a → Cl) → P a → Cl} {𝕜₀ : Coef} (h : ∀ a, ∀ 𝕜 ≥ 𝕜₀, IsLinear 𝕜 (A a))
include h

theorem onFactors_outer {f : ∀ a, P a → Cl} (k : ∀ a, IsFn 𝕜 (f a)) : onFactors A (outer f) = outer fun a => A a (f a) := by
  simpa using onFactors_induction A (fun s g => g = outer (s.piecewise (fun a => A a (f a)) f)) (f := outer f) (by simp) fun s a n g e => by
    rw [e, onFactor_outer (h a) (𝕜 := 𝕜) (by simp [n, k]), Finset.piecewise_insert]; simp [n]

theorem onFactors_le {Y Z : ∀ a, Set (P a)} {C : ι → ℝ≥0} (k : ∀ a 𝕜, ∀ f ∈ Sec 𝕜 (Y a) 1, ∀ z ∈ Z a, ‖A a f z‖₊ ≤ C a) {f D}
    (m : f ∈ Sec 𝕜 (univ.pi Y) fun _ => D) {z : ∀ a, P a} (l : ∀ a, z a ∈ Z a) : ‖onFactors A f z‖₊ ≤ (∏ a, ℓ * C a) * D := by
  refine (onFactors_induction A (fun s g => g ∈ Sec (𝕜 ⊔ 𝕜₀) (univ.pi (s.piecewise Z Y)) fun _ => (∏ a ∈ s, ℓ * C a) * D)
    ⟨m.1.mono le_sup_left, by simpa using m.2⟩ fun s a n g m => ⟨(isLinear_onFactor (h a) le_sup_right).isFn m.1, fun z l => ?_⟩).2 z (by simpa)
  obtain ⟨F, u, v⟩ := ((eventually_ge_atTop 𝕜₀).and (m.1.eventually_slice z a)).exists
  rw [Finset.prod_insert n, mul_assoc]
  refine (h a F u).le_mul (fun f m => k a F f m _ (by simpa using l a trivial)) ⟨v, fun y q => m.2 _ fun b _ => ?_⟩
  obtain rfl | e := eq_or_ne b a
  · simpa [n]
  · simpa [e, Finset.piecewise_insert] using l b trivial

end

@[simp] theorem onFactor_id (a : ι) (f : (∀ a, P a) → Cl) : onFactor a (fun f => f) f = f := by ext; simp [onFactor]

theorem onFactor_onFactor (a : ι) (A B) (f : (∀ a, P a) → Cl) : onFactor a A (onFactor a B f) = onFactor a (fun f => A (B f)) f := by
  ext; simp [onFactor]

theorem onFactor_mul (a : ι) (g : P a → Cl) (f : (∀ a, P a) → Cl) : onFactor a (g * ·) f = fun z => g (z a) * f z := by ext; simp [onFactor]

theorem onFactors_single (a : ι) (A) : onFactors (P := P) (update (fun _ f => f) a A) = onFactor a A := funext fun f => by
  simpa using onFactors_induction (update (fun _ f => f) a A) (fun s g => g = if a ∈ s then onFactor a A f else f) (f := f) (by simp) fun s b n g e => by
    obtain rfl | h := eq_or_ne b a
    · simp [e, n]
    · simp [e, h, h.symm]

theorem onFactors_subst (g : ∀ a, P a → Cl) (φ : ∀ a, P a → P a) (f) :
    onFactors (fun a f z => g a z * f (φ a z)) f = fun z => outer g z * f fun a => φ a (z a) := by
  simpa [outer] using onFactors_induction (fun a f z => g a z * f (φ a z))
    (fun s u => u = fun z => (∏ a ∈ s, g a (z a)) * f (s.piecewise (fun a => φ a (z a)) z)) (f := f) (by simp) fun s a n u e => by
    ext z; simp only [onFactor, e, Finset.prod_insert n, mul_assoc]; congr 2
    · exact Finset.prod_congr rfl fun b m => by rw [update_of_ne (ne_of_mem_of_not_mem m n)]
    · congr 1; ext b; obtain rfl | h := eq_or_ne b a <;> simp [Finset.piecewise, *]

namespace IsOper

protected theorem onFactor {a : ι} {A : σ → (P a → Cl) → P a → Cl} (h : IsOper A) : IsOper fun i => onFactor a (A i) := by
  refine ⟨h.linear.imp fun _ h => h.mono fun _ h _ => isLinear_onFactor h, fun R => ?_⟩
  obtain ⟨S, t, h⟩ := h.le R
  refine ⟨R ⊔ S, t, h.mono fun i h 𝕜 f k z m => ?_⟩
  obtain ⟨F, u⟩ := (k.1.eventually_slice z a).exists
  exact h F _ ⟨u, fun y l => k.2 _ (update_mem_region (region_mono le_sup_left m) (region_mono le_sup_right l))⟩ _ (mem_region_pi.1 m a)

theorem onFactor_outer {a : ι} {A : σ → (P a → Cl) → P a → Cl} (h : IsOper A) :
    ∀ᶠ i in σ.𝒰, ∀ 𝕜 (f : ∀ a, P a → Cl), IsFn 𝕜 (f a) → onFactor a (A i) (outer f) = outer (update f a (A i (f a))) :=
  h.linear.elim fun _ h => h.mono fun _ h _ _ => Lam.onFactor_outer h

theorem onFactor_mul {a : ι} {A : σ → (P a → Cl) → P a → Cl} (h : IsOper A) :
    ∀ᶠ i in σ.𝒰, ∀ 𝕜 (f g : (∀ a, P a) → Cl), IsFn 𝕜 f → (∀ z y, g (update z a y) = g z) → onFactor a (A i) (g * f) = g * onFactor a (A i) f :=
  h.linear.elim fun _ h => h.mono fun _ h _ _ _ => onFactor_mul_left h

theorem onFactor_comm {a b : ι} {A : σ → (P a → Cl) → P a → Cl} {B : σ → (P b → Cl) → P b → Cl} (h : IsOper A) (k : IsOper B) (n : a ≠ b) :
    ∀ᶠ i in σ.𝒰, ∀ 𝕜 (f : (∀ a, P a) → Cl), IsFn 𝕜 f → onFactor a (A i) (onFactor b (B i) f) = onFactor b (B i) (onFactor a (A i) f) := by
  refine (h.onFactor.comp k.onFactor).ext_outer (k.onFactor.comp h.onFactor) ?_
  filter_upwards [h.onFactor_outer, k.onFactor_outer] with i h k f u
  rw [k ⊥ f (u b), h ⊥ f (u a), h ⊥ _ (by simp [n, u]), k ⊥ _ (by simp [n.symm, u]), update_of_ne n, update_of_ne n.symm, update_comm n]

variable {A B : ∀ a, σ → (P a → Cl) → P a → Cl}

protected theorem onFactors (h : ∀ a, IsOper (A a)) : IsOper fun i => onFactors (A · i) := by
  unfold onFactors
  induction (Finset.univ : Finset ι).toList with
  | nil => exact .id
  | cons a l k => exact (h a).onFactor.comp k

omit [DecidableEq ι] in
theorem exists_linear_pi (h : ∀ a, IsOper (A a)) : ∃ 𝕜₀, ∀ᶠ i in σ.𝒰, ∀ a, ∀ 𝕜 ≥ 𝕜₀, IsLinear 𝕜 (A a i) :=
  (eventually_all.2 fun a => (h a).eventually_linear).exists.imp fun _ => eventually_all.2

theorem onFactors_outer (h : ∀ a, IsOper (A a)) :
    ∀ᶠ i in σ.𝒰, ∀ 𝕜 (f : ∀ a, P a → Cl), (∀ a, IsFn 𝕜 (f a)) → onFactors (A · i) (outer f) = outer fun a => A a i (f a) :=
  (exists_linear_pi h).elim fun _ h => h.mono fun _ h _ _ => Lam.onFactors_outer h

theorem onFactors_comp (h : ∀ a, IsOper (A a)) (k : ∀ a, IsOper (B a)) :
    ∀ᶠ i in σ.𝒰, ∀ 𝕜 f, IsFn 𝕜 f → onFactors (A · i) (onFactors (B · i) f) = onFactors (fun a f => A a i (B a i f)) f := by
  obtain ⟨F, l⟩ := exists_linear_pi k
  have c (a) := (h a).comp (k a)
  refine ((IsOper.onFactors h).comp (.onFactors k)).ext_outer (.onFactors c) ?_
  filter_upwards [onFactors_outer h, onFactors_outer k, onFactors_outer c, l] with i h k c l f u
  rw [k ⊥ f u, c ⊥ f u, h F _ fun a => (l a F le_rfl).isFn ((u a).mono bot_le)]

end IsOper

omit [∀ a, Leaf (P a)] in
theorem linearIndependent_outer {B : ι → Type} [∀ a, Fintype (B a)] {b : ∀ a, B a → P a → Cl} (h : ∀ a, LinearIndependent Cl (b a)) :
    LinearIndependent Cl fun u : ∀ a, B a => outer fun a => b a (u a) := by
  classical
  refine Fintype.linearIndependent_iff.2 fun c e u => ?_
  have : ∑ v, c v • (MultilinearMap.mkPiAlgebra Cl ι Cl).compLinearMap (fun a => .proj (φ := fun _ => Cl) (v a)) = 0 :=
    MultilinearMap.ext_of_span_eq_top (fun a => span_flip_eq_top_iff_linearIndependent.2 (h a)) fun z => by simpa [outer, flip] using congrFun e z
  simpa [Pi.single_apply, Fintype.prod_boole, ← funext_iff] using DFunLike.congr_fun this fun a => Pi.single (u a) 1

protected theorem IsProjection.onFactors {A : ∀ a, σ → (P a → Cl) → P a → Cl} {r : ι → ℝ} (h : ∀ a, IsProjection (A a) (r a)) :
    IsProjection (fun i => onFactors (A · i)) (∏ a, r a) := by
  obtain ⟨F, l⟩ := IsOper.exists_linear_pi fun a => (h a).isOper
  have o := IsOper.onFactors fun a => (h a).isOper
  refine ⟨o, ?_, ?_⟩
  · choose S t k using fun a => (h a).le
    refine ⟨Finset.univ.sup S, fun R => ⟨∑ a, (t a R + 1), ?_⟩⟩
    filter_upwards [l, eventually_all.2 (k · R), eventually_all.2 fun a => mul_size_le (σ := σ) ℓ (lt_add_one (t a R))] with i l k e 𝕜 f m z q
    grw [onFactors_le l k (D := 1) ⟨m.1, fun z h => m.2 z (mem_region_pi.2 fun a => region_mono (Finset.le_sup (by simp)) (h a trivial))⟩
      (mem_region_pi.1 q), mul_one, size_sum]
    exact Finset.prod_le_prod fun a _ => e a
  choose 𝕜 B _ b t k using fun a => (h a).basis
  obtain ⟨F', o⟩ := o.linear
  refine ⟨Finset.univ.sup 𝕜, fun i => ∀ a, B a i, inferInstance, fun i u => outer fun a => b a i (u a), ?_, ?_⟩
  · simpa [show Fintype.card (Var (∀ a, P a)) = _ from Fintype.card_sigma, Finset.prod_pow_eq_pow_sum] using tendsto_finsetProd .univ fun a _ => t a
  filter_upwards [l, o, eventually_all.2 k] with i l o k
  have u (a v) : IsFn (Finset.univ.sup 𝕜) (b a i v) := ((k a).2.1 v).1.mono (Finset.le_sup (by simp))
  refine ⟨linearIndependent_outer fun a => (k a).1, fun v => ⟨isFn_outer fun a => u a _, ?_⟩, fun 𝕜' f m => ?_⟩
  · rw [onFactors_outer l fun a => u a _]; exact congrArg _ (funext fun a => ((k a).2.1 _).2)
  replace o := o (𝕜' ⊔ F') le_sup_right
  refine outer_induction (f := f) (m.mono (le_sup_left (b := F'))) (fun c m f u => ?_) fun f g u v x y => o.add u v ▸ add_mem x y
  choose w e using fun a => (Submodule.mem_span_range_iff_exists_fun _).1 ((k a).2.2 ⊥ _ (u a))
  rw [o.smul m ((isFn_outer u).mono bot_le), onFactors_outer l u]
  refine Submodule.smul_mem _ _ ((Submodule.mem_span_range_iff_exists_fun _).2 ⟨outer w, ?_⟩)
  ext; simp [outer, ← e, Fintype.prod_sum, Finset.prod_mul_distrib]

macro_rules | `(tactic| ordinary) => `(tactic| ordinary_by IsMult.outer, IsOper.onFactor, IsOper.onFactors)

end SteinbergRankThree.Lam
