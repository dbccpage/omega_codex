import Gln.GaussianModel.QuaternionForms.Statement.Threefold
import Gln.GaussianModel.QuaternionForms.Threefold.OrdinaryLines.Gluing

noncomputable section
namespace QuaternionForms.Threefold.IsHermitian
open Walls Set Filter Topology MeasureTheory
open scoped Quaternion
set_option linter.unusedSectionVars false

variable {X κ : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X] {H : Set (X → ENNReal)} [Boxed H] {U : Set X}
  {Γ : (φ f g : X → ℝ) → ℝ} {Δ : (φ f : X → ℝ) → ℝ} {Ω : (φ f g : X → ℝ) → ℍ} {g : X → ℝ}

theorem measure_neg {L : (X → ℝ) → ℝ} (m : IsMeasureOn L U) : IsMeasureOn (fun φ => ((-L φ : ℝ) : ℍ)) U := m.clm (algebraMapCLM ℝ ℍ ∘L (-1))

theorem measure_sum [Fintype κ] {L : κ → (X → ℝ) → ℍ} (m : ∀ i, IsMeasureOn (L i) U) : IsMeasureOn (∑ i, L i ·) U :=
  Finset.sum_fn .univ L ▸ Finset.sum_induction _ (IsMeasureOn · U) (fun _ _ => .add) .zero fun i _ => m i

theorem measure_green (h : IsHermitian H U Γ Δ Ω) (G : SmoothOn H g U) : IsMeasureOn (fun φ => ((-Δ φ g : ℝ) : ℍ)) U :=
  measure_neg ((h.laplacian g).mono fun x m => ⟨m, G x m⟩)

theorem isAdditive (h : IsHermitian H U Γ Δ Ω) {V} (G : SmoothOn H g V) (s : V ⊆ U := by rfl) : Brackets.IsAdditive H (Ω · · g) V :=
  ⟨fun f => (h.measure f g).mono fun x m => ⟨s m.1, m.2, G x m.1⟩, fun {κ} _ φ f u t a e => by
    let σ := (Fintype.equivFin κ).symm
    rw [h.linear (h := u ∘ σ) (Φ := fun y => ∑ i, y i) ⟨t.1, t.2.trans s⟩ (fun _ => a _) (fun x m => G x (t.2 m)) (by fun_prop)
      fun x m => (e x m).mono fun y e => e.trans (σ.sum_comp (u · y)).symm, ← σ.sum_comp]
    simp [pd, (HasFDerivAt.fun_sum fun i _ => hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin _ => ℝ) i _).fderiv]⟩

theorem glue {V : κ → Set X} {γ : κ → (φ f g : X → ℝ) → ℝ} {δ : κ → (φ f : X → ℝ) → ℝ} {ω : κ → (φ f g : X → ℝ) → ℍ}
    (o : ∀ i, IsRegion H (V i)) (h : ∀ i, IsHermitian H (V i) (γ i) (δ i) (ω i))
    (mΓ : ∀ f g, IsMeasureOn (Γ · f g) {x ∈ ⋃ i, V i | SmoothAt H f x ∧ SmoothAt H g x}) (mΔ : ∀ f, IsMeasureOn (Δ · f) {x ∈ ⋃ i, V i | SmoothAt H f x})
    (eΓ : ∀ i φ f g, Test (V i) φ → Smooth H φ f → Smooth H φ g → Γ φ f g = γ i φ f g) (eΔ : ∀ i φ f, Test (V i) φ → Smooth H φ f → Δ φ f = δ i φ f)
    (agree : ∀ i j f g, ∀ x ∈ V i ∩ V j, SmoothAt H f x → SmoothAt H g x → ∃ W ∈ 𝓝 x, ∀ φ, Brackets.TestOn W φ → ω i φ f g = ω j φ f g) :
    ∃ Ω, IsHermitian H (⋃ i, V i) Γ Δ Ω ∧ ∀ i φ f g, Test (V i) φ → Smooth H φ f → Smooth H φ g → Ω φ f g = ω i φ f g := by
  have := Boxed.locallyCompact H
  choose Ω M e using fun f g => Brackets.exists_glued (l := fun i φ => ω i φ f g)
    (fun i => ((o i).inter ((isRegion_smoothAt (u := f)).inter (isRegion_smoothAt (u := g)))).isOpen) (fun i => (h i).measure f g)
    fun i j x m => agree i j f g x ⟨m.1.1, m.2.1⟩ m.1.2.1 m.1.2.2
  replace M {f g S} (s : S ⊆ ⋃ i, V i) (a : SmoothOn H f S) (b : SmoothOn H g S) : IsMeasureOn (Ω f g) S :=
    (M f g).mono fun x m => mem_iUnion.2 ((mem_iUnion.1 (s m)).imp fun _ k => ⟨k, a x m, b x m⟩)
  replace e {i φ f g S} (t : Brackets.TestOn S φ) (l : tsupport φ ⊆ V i) (a : SmoothOn H f S) (b : SmoothOn H g S) : Ω f g φ = ω i φ f g :=
    e f g i φ ⟨t.1, fun x m => ⟨l m, a x (t.2 m), b x (t.2 m)⟩⟩
  have loc {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {L L' : (X → ℝ) → F} {φ} (t : Test (⋃ i, V i) φ) (m : IsMeasureOn L (tsupport φ))
      (m' : IsMeasureOn L' (tsupport φ)) (k : ∀ i ψ, Brackets.TestOn (tsupport φ) ψ → tsupport ψ ⊆ V i → L ψ = L' ψ) : L φ = L' φ :=
    Brackets.eq_of_near m m' t.1 fun x m => let ⟨i, m⟩ := mem_iUnion.1 (t.2 m); ⟨_, nhds_le_boxes (o i x m), k i⟩
  have S {S ψ f} (u : Brackets.TestOn S ψ) (a : SmoothOn H f S) : Smooth H ψ f := fun x m => a x (u.2 m)
  let re : ℍ →L[ℝ] ℝ := ⟨QuaternionAlgebra.reₗ _ _ _, Quaternion.continuous_re⟩
  refine ⟨fun φ f g => Ω f g φ, ⟨fun f g => M (fun _ m => m.1) (fun _ m => m.2.1) fun _ m => m.2.2, mΔ, fun t a b => ?_, fun t a b => ?_,
    fun {n φ f g u Φ} t a b d k => ?_, fun {n φ f} c t p a => ?_, fun {φ f g} t k b => ?_, fun c u a g b => ?_⟩,
    fun i φ f g t => e (Brackets.testOn_self t.1) t.2⟩
  · refine loc t ((M t.2 a b).clm re) ((mΓ _ _).mono fun x m => ⟨t.2 m, a x m, b x m⟩) fun i ψ u l => ?_
    rw [e u l a b, eΓ i _ _ _ ⟨u.1, l⟩ (S u a) (S u b)]; exact (h i).re ⟨u.1, l⟩ (S u a) (S u b)
  · refine loc t ((M t.2 a b).clm ⟨⟨⟨star, star_add⟩, by simp⟩, continuous_star⟩) (M t.2 b a) fun i ψ u l => ?_
    rw [e u l a b, e u l b a]; exact (h i).conj ⟨u.1, l⟩ (S u a) (S u b)
  · have F : Smooth H φ f := fun x m => ((smoothAt_pi.2 fun i => a i x m).comp d).congr (k x m)
    have c i : ContinuousOn (fun x => pd i Φ (u · x)) (tsupport φ) := ((d.continuous_fderiv (by simp)).clm_apply continuous_const).comp_continuousOn
      (continuousOn_pi.2 fun i => Brackets.continuousOn (a i))
    refine loc t (M t.2 F b) (measure_sum fun i => (M t.2 (a i) b).mul_continuousOn (c i)) fun i ψ u l => ?_
    rw [e u l F b, (h i).linear ⟨u.1, l⟩ (fun i => S u (a i)) (S u b) d fun x m => k x (u.2 m)]
    exact Finset.sum_congr rfl fun j _ => (e (u.mul (c j)) (tsupport_mul_subset_left.trans l) (a j) b).symm
  · refine Brackets.le_of_local .zero ((measure_sum fun i => measure_sum fun j =>
      (M t.2 (a i) (a j)).clm (ContinuousLinearMap.mulLeftRight ℝ ℍ (star (c i)) (c j))).clm re) (Brackets.testOn_self t.1) p fun x m => ?_
    obtain ⟨i, m⟩ := mem_iUnion.1 (t.2 m)
    refine Brackets.small_intro (nhds_le_boxes (o i x m)) fun ψ u l p => ?_
    simp only [e u l (a _) (a _)]; exact (h i).nonneg c ⟨u.1, l⟩ p fun i => S u (a i)
  · have A : Brackets.IsAdditive H (fun φ f => Ω f g φ) (tsupport φ) :=
      ⟨fun f => M (fun _ m => t.2 m.1) (fun _ m => m.2) fun x m => b x m.1, fun {_} _ χ f u w a k => by
        have F : Smooth H χ f := fun x m => .congr (.sum fun i _ => a i x m) (k x m)
        have s := w.2.trans t.2
        refine loc ⟨w.1, s⟩ (M s F (S w b)) (measure_sum fun i => M s (a i) (S w b)) fun i ψ v l => ?_
        simp only [e v l F (S w b), e v l (a _) (S w b)]
        exact ((h i).isAdditive (S v (S w b)) l).sum u (Brackets.testOn_self v.1) (fun i => S v (a i)) fun x m => k x (v.2 m)⟩
    refine A.parts (measure_neg ((mΔ g).mono fun x m => ⟨t.2 m, b x m⟩)) k subset_rfl fun x m => ?_
    obtain ⟨i, m⟩ := mem_iUnion.1 (t.2 m)
    refine ⟨_, o i x m, fun ψ f k l => ?_⟩
    obtain ⟨s, l⟩ := subset_inter_iff.1 l
    replace b := S ⟨k.1, s⟩ b
    rw [e (Brackets.testOn_self k.1) l k.smooth b, (h i).green ⟨k.1, l⟩ k b,
      eΔ i f g ⟨k.isTest_right, k.tsupport_subset.trans l⟩ (S (Brackets.testOn_carries k) b)]
  · obtain ⟨φ, h, k⟩ := Walls.exists_carries c a fun x m => inter_mem
      (let ⟨i, m⟩ := mem_iUnion.1 (u m); mem_of_superset (o i x m) (subset_iUnion V i)) (isRegion_smoothAt x (b x m))
    exact ⟨φ, ⟨k.1, fun x m => (h.tsupport_subset m).1⟩, k, fun x m => (h.tsupport_subset m).2⟩

end QuaternionForms.Threefold.IsHermitian
