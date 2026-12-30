import Gln.GaussianModel.QuaternionForms.Threefold.Algebra.Relations
import Gln.GaussianModel.QuaternionForms.Threefold.Algebra.LargeNumbers

noncomputable section
namespace QuaternionForms.Walls.Circles
open Set Function Filter Topology MeasureTheory
open scoped Quaternion

theorem isCurrent_sum {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X] {H : Set (X → ENNReal)} {κ : Type*}
    (s : Finset κ) {I : κ → (X → ℝ) → Multiset (Form X) → ℝ} (C : ∀ i, IsCurrent H (I i)) : IsCurrent H fun φ c => ∑ i ∈ s, I i φ c where
  measure c := by
    induction s using Finset.cons_induction with
    | empty => exact .zero
    | cons i s _ e => simpa only [Finset.sum_cons] using ((C i).measure c).add e
  mul_comm t := Finset.sum_congr rfl fun i _ => (C i).mul_comm t
  hess_affine t a := Finset.sum_eq_zero fun i _ => (C i).hess_affine t a
  chain t a d e := by
    have h (i) := (C i).chain t a d e
    exact ⟨fun g b => by simp only [(h _).1 g b, Finset.sum_comm (s := s)], by simp only [(h _).2, Finset.sum_add_distrib, Finset.sum_comm (s := s)]⟩

instance : Traced ℍ := ⟨⟨⟨fun q => q.re, fun _ _ => rfl⟩, fun _ _ => rfl⟩, rfl, fun q => by ext <;> simp; ring⟩

@[simp] theorem τ_eq (q : ℍ) : τ q = q.re := rfl

variable {B κ : Type} [NRing B] [Fintype κ] {y : Pt B} {F G : Type*} [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G]

def Finitary (L : (Symbol y → ℝ) →ₗ[ℝ] F) : Prop := ∃ (s : Finset (Symbol y)) (e : s → F), ∀ x, L x = ∑ u : s, x u • e u

theorem Finitary.comp {L : (Symbol y → ℝ) →ₗ[ℝ] F} (h : Finitary L) (T : F →ₗ[ℝ] G) : Finitary (T ∘ₗ L) :=
  let ⟨s, e, k⟩ := h
  ⟨s, fun u => T (e u), by simp [k]⟩

def Cuts (Λ : (Symbol y → ℝ) →ₗ[ℝ] F) (κ : Type) (M : κ → κ → F) : Prop := ∃ (V : Var y) (c φ : _) (f : κ → V.X → ℝ), c.card + 1 = V.dim ∧
  Tests V.H φ c ∧ 0 ≤ φ ∧ IsCut V.H c (tsupport φ) ∧ (∀ a, SmoothOn V.H (f a) (tsupport φ)) ∧ M = fun a b => Λ (circ V c φ (f a) (f b))

def values (Λ : (Symbol y → ℝ) →ₗ[ℝ] F) : Submodule ℝ F := .span ℝ (range fun a : Symbol y => Λ a.circ)

variable (y) in
@[irreducible] def value : (Symbol y → ℝ) →ₗ[ℝ] ℍ := Classical.epsilon fun Λ => IsValue Λ ∧ Finitary Λ ∧ Good (Cuts Λ) ⊤ ∧ ∀ x, Λ x ∈ values Λ

variable [y.IsAnchored]

theorem Finitary.isCurrent {L : (Symbol y → ℝ) →ₗ[ℝ] ℝ} (h : Finitary L) {V : Var y} {I : _ → _ → Symbol y → ℝ}
    (C : ∀ u, IsCurrent V.H (I · · u)) : IsCurrent V.H fun φ c => L (I φ c) := by
  obtain ⟨s, e, k⟩ := h
  simpa only [k, smul_eq_mul, mul_comm] using isCurrent_sum .univ fun u : s => (C u).const_mul (e u)

theorem Finitary.dense {L : (Symbol y → ℝ) →ₗ[ℝ] ℝ} (h : Finitary L) (z : ∀ a : Symbol y, a.c.card + 1 = a.V.dim → 0 ≤ a.φ →
    IsCut a.V.H a.c (tsupport a.φ) → AreHessians a.V.H a.c (tsupport a.φ) → L a.circ = 0) (a : Symbol y) : L a.circ = 0 := by
  by_cases! n : a.c.card + 1 ≠ a.V.dim
  · rw [a.circ_eq_zero n, map_zero]
  obtain ⟨χ, e, t, p, s, C⟩ := exists_current a.testsSymbol.1 a.left a.right
  have := (h.isCurrent C).ext (a.V.rules.const_mul 0) a.testsSymbol fun x _ => ⟨univ, univ_mem, fun K _ k ψ l d c q b w => ?_⟩
  · rwa [e, zero_mul] at this
  have A (f) (m : f ∈ l) (x) (n : x ∈ tsupport (χ * ψ)) : AffineAt a.V.H f x := ⟨K, b x (tsupport_mul_subset_right n), w f m⟩
  have u : IsCut a.V.H (l.map .sq) (tsupport (χ * ψ)) := Multiset.forall_mem_map_iff.2 fun f m x n => ⟨rfl, (A f m x n).smoothAt⟩
  rw [zero_mul]
  exact z ⟨a.V, l.map .sq, χ * ψ, a.f, a.g, ⟨t.mul_continuousOn c.continuousOn, fun q m x n => (u q m x n).smoothAt⟩,
    fun x m => a.left x (s (tsupport_mul_subset_left m)), fun x m => a.right x (s (tsupport_mul_subset_left m))⟩ (by simpa [d] using n) (mul_nonneg p q) u
    (Multiset.forall_mem_map_iff.2 fun f m x n => ⟨A f m x n, A f m x n⟩)

theorem smoothOn_sum {V : Var y} {K} {f : κ → V.X → ℝ} (a : ∀ i, SmoothOn V.H (f i) K) (r : κ → ℝ) : SmoothOn V.H (∑ i, r i • f i) K := fun x m => by
  rw [Finset.sum_fn]
  exact .sum fun i _ => smoothAt_const.mul (a i x m)

theorem IsValue.areCuts {D : Type*} [Ring D] [Algebra ℝ D] [StarRing D] [Traced D] {Λ : (Symbol y → ℝ) →ₗ[ℝ] D} (v : IsValue Λ)
    (sep : ∀ x : D, ∃ L : _ →ₗ[ℝ] ℝ, Finitary L ∧ (∀ a : Symbol y, τ (x * Λ a.circ) = L a.circ) ∧ ((∀ a : Symbol y, L a.circ = 0) → x = 0)) :
    AreCuts (Cuts Λ) := by
  have L {κ : Type} [Fintype κ] {V : Var y} {c φ g} {f : κ → V.X → ℝ} (t : Tests V.H φ c) (r : κ → ℝ) (a : ∀ i, SmoothOn V.H (f i) (tsupport φ))
      (b : SmoothOn V.H g (tsupport φ)) : Λ (circ V c φ (∑ i, r i • f i) g) = ∑ i, r i • Λ (circ V c φ (f i) g) := by simp [circ_sum t r a b]
  have R {κ : Type} [Fintype κ] {V : Var y} {c φ g} {f : κ → V.X → ℝ} (t : Tests V.H φ c) (r : κ → ℝ) (a : ∀ i, SmoothOn V.H (f i) (tsupport φ))
      (b : SmoothOn V.H g (tsupport φ)) : Λ (circ V c φ g (∑ i, r i • f i)) = ∑ i, r i • Λ (circ V c φ g (f i)) := by
    refine (v.star ⟨V, c, φ, _, g, t, smoothOn_sum a r, b⟩).symm.trans ?_
    simp only [Symbol.circ, L t r a b, star_sum, star_smul, star_trivial]
    exact Finset.sum_congr rfl fun i _ => congrArg _ (v.star ⟨V, c, φ, _, g, t, a i, b⟩)
  have E {κ : Type} [Fintype κ] {V : Var y} {c φ} {f : κ → V.X → ℝ} (t : Tests V.H φ c) (r : κ → ℝ) (a : ∀ i, SmoothOn V.H (f i) (tsupport φ)) :
      form (fun a b => Λ (circ V c φ (f a) (f b))) (real r) (real r) = Λ (circ V c φ (∑ i, r i • f i) (∑ i, r i • f i)) := by
    rw [R t r a (smoothOn_sum a r), form_apply, Finset.sum_comm]
    simp [L t r a (a _), real, Finset.smul_sum]
  refine ⟨?_, ?_, ?_, fun x z => ?_⟩
  · rintro κ _ ⟨V, c, φ, f, -, t, -, -, s, rfl⟩ a b
    exact v.star ⟨V, c, φ, _, _, t, s a, s b⟩
  · rintro κ _ _ ⟨V, c, φ, f, -, t, p, k, s, rfl⟩ r
    rw [E t r s]
    exact (V.rules.nonneg t.1 p (Multiset.forall_mem_cons.2 ⟨fun x m => by exact ⟨rfl, smoothOn_sum s r x m⟩, k⟩)).trans_eq
      (v.trace ⟨V, c, φ, _, _, t, smoothOn_sum s r, smoothOn_sum s r⟩).symm
  · rintro κ κ' _ _ _ _ ⟨V, c, φ, f, n, t, o, k, s, rfl⟩ ⟨W, c', φ', f', n', t', o', k', s', rfl⟩ r r'
    obtain ⟨P, p, q, h, -⟩ := exists_pair V W
    have e := smoothOn_sum s r
    have e' := smoothOn_sum s' r'
    have d : SmoothOn P.H ((∑ i, r i • f i) ∘ p - (∑ i, r' i • f' i) ∘ q) (tsupport (φ ∘ p * φ' ∘ q)) := fun x m => (p.left e x m).sub (q.right e' x m)
    refine ⟨P, _, _, Sum.elim (f · ∘ p) (f' · ∘ q), ?_, tmul d d (h.tests_mul_comp t t'), fun x => mul_nonneg (o _) (o' _), ?_,
      Sum.rec (fun a => p.left (s a)) fun a => q.right (s' a), ?_⟩
    · simp [h.dim]; omega
    · simp only [IsCut, Multiset.forall_mem_cons, Multiset.mem_add, or_imp, forall_and, Multiset.forall_mem_map_iff]
      exact ⟨fun x m => ⟨rfl, d x m⟩, fun a i x m => (k a i _ (p.mem_left m)).comap p.pulls, fun a i x m => (k' a i _ (q.mem_right m)).comap q.pulls⟩
    ext (a | a) (b | b) <;> simp only [fibre, Sum.elim_inl, Sum.elim_inr]
    · rw [v.left h t t' e e' n (s a) (s b), E t' r' s']
    · rw [v.mixed h t t' e e' n n' (s a) (s' b), R t r s (s a), L t' r' s' (s' b)]
    · rw [v.mixed' h t t' e e' n n' (s' a) (s b), R t' r' s' (s' a), L t r s (s b)]
    · rw [v.right h t t' e e' n' (s' a) (s' b), E t r s]
  obtain ⟨L, f, e, k⟩ := sep x
  exact k (f.dense fun a n p c _ => (e a).symm.trans (z _ ⟨a.V, a.c, a.φ, (cond · a.g a.f), n, a.testsSymbol, p, c, Bool.rec a.left a.right, rfl⟩))

theorem value_spec : IsValue (value y) ∧ Finitary (value y) ∧ Good (Cuts (value y)) ⊤ ∧ ∀ x, value y x ∈ values (value y) := by
  classical
  unfold value
  refine Classical.epsilon_spec (p := fun Λ : (Symbol y → ℝ) →ₗ[ℝ] ℍ => IsValue Λ ∧ Finitary Λ ∧ Good (Cuts Λ) ⊤ ∧ ∀ x, Λ x ∈ values Λ) ?_
  by_cases! n : ∀ a : Symbol y, a.Γ = 0
  · refine ⟨0, ⟨by simp, by simp, by simp [n]⟩, ⟨∅, 0, by simp⟩, ?_, by simp⟩
    rintro κ _ _ x ⟨V, c, φ, f, -, -, -, -, -, rfl⟩ -
    simp [form_apply]
  obtain ⟨D, _, _, _, _, ι, h⟩ := (isCircles n).exists_algebra
  let m : D →ₗ[ℝ] Symbol y → ℝ := .pi fun u => τ ∘ₗ .mulRight ℝ (ι u)
  have mi (a : Symbol y) : a.circ = m ((-2 : ℝ) • ι a) := by ext u; simp [m, ← h.mul, h.trace, a.circ_apply]; ring
  obtain ⟨Λ, l⟩ := m.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 fun x z e => h.ext (congrFun e))
  have li (a : Symbol y) : Λ a.circ = (-2 : ℝ) • ι a := mi a ▸ LinearMap.congr_fun l _
  have v : IsValue Λ := ⟨fun a b => by simp only [li, h.mul, smul_mul_smul_comm]; module, by simp [li, h.star], fun a => by simp [li, h.trace]; ring⟩
  obtain ⟨A, d, g⟩ := AreCuts.good <| v.areCuts fun x => by
    obtain ⟨r, e⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (h.span x)
    let L : (Symbol y → ℝ) →ₗ[ℝ] ℝ := ∑ u ∈ r.support, r u • .proj u
    have k (a : Symbol y) : τ (x * Λ a.circ) = L a.circ := by
      rw [li, τ_comm, mi, ← e]
      simp [L, m, Finsupp.sum, Finset.mul_sum, mul_left_comm]
    refine ⟨L, ⟨r.support, fun u => r u, fun x => ?_⟩, k, fun z => h.ext fun a => by simpa [z, li] using k a⟩
    rw [Finset.sum_coe_sort _ fun u => x u • r u]
    simp [L, mul_comm]
  obtain ⟨e, r, i, rfl⟩ := d.embed
  have := Module.Finite.of_injective e.toLinearMap i
  obtain ⟨s, k⟩ : ∃ s : Finset (Symbol y), Submodule.span ℝ (ι '' s) = ⊤ := by
    obtain ⟨t, e⟩ := this.fg_top
    obtain ⟨s, m, k⟩ := Submodule.subset_span_finite_of_subset_span (t := t) fun x _ => h.span x
    obtain ⟨s, -, rfl⟩ := Finset.subset_set_image_iff.1 (image_univ ▸ m)
    exact ⟨s, top_unique (by simpa [← e] using Submodule.span_le.2 k)⟩
  let ρ := LinearMap.funLeft ℝ ℝ (Subtype.val : s → _)
  obtain ⟨T, w⟩ := (ρ ∘ₗ m).exists_leftInverse_of_injective <| LinearMap.ker_eq_bot.2 fun x z e => h.ext fun a => LinearMap.congr_fun
    (LinearMap.ext_on (f := τ ∘ₗ .mulLeft ℝ x) (g := τ ∘ₗ .mulLeft ℝ z) k (forall_mem_image.2 fun u n => congrFun e ⟨u, n⟩)) _
  obtain ⟨L, f, o, q⟩ : ∃ L : _ →ₗ[ℝ] ℍ, Finitary L ∧ (∀ x, ∃ z, L x = e z) ∧ ∀ a : Symbol y, L a.circ = e (Λ a.circ) :=
    ⟨_, Finitary.comp (L := T ∘ₗ ρ) ⟨s, _, fun x => T.pi_apply_eq_sum_univ _⟩ e.toLinearMap, fun _ => ⟨_, rfl⟩,
      fun a => congrArg e (by rw [li, mi]; exact LinearMap.congr_fun w _)⟩
  refine ⟨L, ⟨by simp [q, v.mul], fun a => by rw [q, q, ← v.star, map_star_of_re r], by simp [q, r, v.trace]⟩, f, ?_, fun x => ?_⟩
  swap
  · obtain ⟨z, k⟩ := o x
    refine k ▸ (Submodule.span_le (p := (values L).comap e.toLinearMap)).2 (range_subset_iff.2 fun a => ?_) (h.span z)
    exact ((values L).smul_mem_iff (s := (-2 : ℝ)) (by simp)).1 (Submodule.subset_span ⟨a, by simp [q, li]⟩)
  rintro κ _ _ x ⟨V, c, φ, f, n, t, p, k, s, rfl⟩ -
  rw [τ_eq, form_apply]
  convert extend_nonneg e r (fun x => g κ _ x ⟨V, c, φ, f, n, t, p, k, s, rfl⟩ fun _ => trivial) x
  exact q ⟨V, c, φ, _, _, t, s _, s _⟩

end QuaternionForms.Walls.Circles
