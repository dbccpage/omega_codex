import Gln.GaussianModel.QuaternionForms.Walls.Brackets.SecondOrder

namespace QuaternionForms.Walls
open Set Filter Topology MeasureTheory
open scoped ENNReal ContDiff
set_option linter.unusedSectionVars false

variable {X ι : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X] {H : Set (X → ℝ≥0∞)} [Boxed H] {d : ℕ}
  {μ : Multiset (X → ℝ) → Measure X} {I I' : (X → ℝ) → Multiset (Form X) → ℝ} {φ f g : X → ℝ} {c : Multiset (Form X)} {q : Form X} {S : Set X} {x : X}

namespace Brackets

theorem testCondition_mul (t : Tests H φ c) (a : SmoothOn H f (tsupport φ)) (b : SmoothOn H g (tsupport φ)) : Tests H φ (.mul f g ::ₘ c) :=
  tests_cons_iff.2 ⟨fun x h => ⟨a x h, b x h⟩, t⟩

theorem isMeasureOn_of_tests (C : IsCurrent H I) (t : Tests H φ c) : IsMeasureOn (I · c) (tsupport φ) := (C.measure c).mono fun x h q m => t.smooth q m x h

theorem small_chart {n} {h : Fin n → X → ℝ} (a : ∀ i, AffineAt H (h i) x) {P : X → Prop} (e : ∀ᶠ y in boxes H x, P y) (S) :
    ∀ᶠ ψ in small S x, TestOn S ψ ∧ (∀ i, ∀ y ∈ tsupport ψ, AffineAt H (h i) y) ∧ ∀ y ∈ tsupport ψ, ∀ᶠ z in boxes H y, P z :=
  small_intro ((eventually_all.2 fun i => isRegion_affineAt.isOpen.mem_nhds (a i)).and (boxes_nhds e))
    fun _ t s => ⟨t, fun i _ m => (s m).1 i, fun _ m => (s m).2⟩

theorem smoothOn (a : ∀ x ∈ S, AffineAt H f x) : SmoothOn H f S := fun x h => (a x h).smoothAt

theorem continuousOn_chart {n} {h : Fin n → X → ℝ} (a : ∀ i, ∀ x ∈ S, AffineAt H (h i) x) {Φ : _ → ℝ} (D : ContDiff ℝ ∞ Φ) (i) :
    ContinuousOn (fun x => pd i Φ (h · x)) S :=
  continuousOn_comp (fun x m => smoothAt_pi.2 fun i => (a i x m).smoothAt) (Φ := pd i Φ) (contDiff_directionalDeriv D)

section
variable {I : ι → (X → ℝ) → Multiset (Form X) → ℝ} {e : ι → Multiset (Form X)} (C : ∀ i, IsCurrent H (I i)) (M : Submodule ℝ (ι → ℝ))
include C

theorem mem_of_local (t : IsTest φ) (u : ∀ i, Tests H φ (e i)) (h : ∀ x ∈ tsupport φ, ∀ᶠ ψ in small (tsupport φ) x, (fun i => I i ψ (e i)) ∈ M) :
    (fun i => I i φ (e i)) ∈ M := by
  have m i := isMeasureOn_of_tests (C i) (u i)
  refine test_induction t (fun ψ => (fun i => I i ψ (e i)) ∈ M) ?_ (fun _ _ a b c d => ?_) fun x hx => (h x hx).mono fun _ a _ => a
  · simp only [(m _).apply_zero]; exact M.zero_mem
  · simp only [apply_add (m _) a b]; exact M.add_mem c d

theorem mem_mul (t : IsTest φ) (u : ∀ i, Tests H φ (e i)) (a : SmoothOn H f (tsupport φ)) (b : SmoothOn H g (tsupport φ))
    (k : ∀ ψ h, TestOn (tsupport φ) ψ → (∀ x ∈ tsupport ψ, AffineAt H h x) → (fun i => I i ψ (.mul h g ::ₘ e i)) ∈ M) :
    (fun i => I i φ (.mul g f ::ₘ e i)) ∈ M := by
  simp only [(C _).mul_comm (testCondition_mul (u _) b a)]
  refine mem_of_local C M t (fun i => testCondition_mul (u i) a b) fun x hx => ?_
  obtain ⟨n, h, Φ, D, a, E⟩ := a x hx
  filter_upwards [small_chart a E _] with ψ ⟨v, a, E⟩
  convert M.sum_mem (t := .univ) fun j _ => k _ (h j) (((testOn_self v.1).mul (continuousOn_chart a D j)).mono v.2)
    fun x m => a j x (tsupport_mul_subset_left m) with i
  rw [Finset.sum_apply]
  exact ((C i).chain (v.tests_of_testOn_tsupport (u i)) (fun j => smoothOn (a j)) D E).1 g fun x m => b x (v.2 m)

theorem mem_cons (t : IsTest φ) (u : ∀ i, Tests H φ (e i)) (a : ∀ x ∈ tsupport φ, q.SmoothAt H x)
    (k : ∀ ψ h, TestOn (tsupport φ) ψ → (∀ x ∈ tsupport ψ, AffineAt H h x) → (fun i => I i ψ (.sq h ::ₘ e i)) ∈ M) :
    (fun i => I i φ (q ::ₘ e i)) ∈ M := by
  have mul {ψ f g} (v : TestOn (tsupport φ) ψ) (a : SmoothOn H f (tsupport ψ)) (b : SmoothOn H g (tsupport ψ)) :
      (fun i => I i ψ (.mul f g ::ₘ e i)) ∈ M := by
    refine mem_mul C M v.1 (fun i => v.tests_of_testOn_tsupport (u i)) b a fun χ g w b => ?_
    have v := w.mono v.2
    refine mem_mul C M v.1 (fun i => v.tests_of_testOn_tsupport (u i)) (fun x m => a x (w.2 m)) (smoothOn b) fun χ f w a => ?_
    have v := w.mono v.2
    have b x (m : x ∈ tsupport χ) := b x (w.2 m)
    convert M.smul_mem 2⁻¹ (M.sub_mem (M.add_mem (k χ f v a) (k χ g v b)) (k χ (f - g) v fun x m => (a x m).sub (b x m))) with i
    simp [(C i).sq_sub (v.tests_of_testOn_tsupport (u i)) (smoothOn a) (smoothOn b)]
  rcases q with f | ⟨f, g⟩
  swap; exact mul (testOn_self t) (fun x m => (a x m).1) fun x m => (a x m).2
  refine mem_of_local C M t (fun i => tests_cons_iff.2 ⟨a, u i⟩) fun x hx => ?_
  obtain ⟨n, h, Φ, D, a, E⟩ := a x hx
  filter_upwards [small_chart a E _] with ψ ⟨v, a, E⟩
  have w {Φ} D j := (testOn_self v.1).mul (continuousOn_chart a (Φ := Φ) D j)
  have b {f} j x (m : x ∈ tsupport (ψ * f)) := a j x (tsupport_mul_subset_left m)
  convert M.sum_mem (t := .univ) fun j _ => M.sum_mem (t := .univ) fun l _ =>
    mul ((w (Φ := pd l Φ) (contDiff_directionalDeriv D) j).mono v.2) (smoothOn (b j)) (smoothOn (b l)) with i
  simp only [Finset.sum_apply]
  exact ((C i).chain (v.tests_of_testOn_tsupport (u i)) (fun j => smoothOn (a j)) D E).2.trans
    (add_eq_right.2 (Fintype.sum_eq_zero _ fun j => (C i).hess_affine (((w D j).mono v.2).tests_of_testOn_tsupport (u i)) (b j)))

theorem mem_of_squares (t : Tests H φ c) (u : ∀ i, Tests H φ (e i)) (k : ∀ ψ (h : Multiset (X → ℝ)), TestOn (tsupport φ) ψ → h.card = c.card →
    (∀ f ∈ h, ∀ x ∈ tsupport ψ, AffineAt H f x) → (fun i => I i ψ (e i + h.map .sq)) ∈ M) : (fun i => I i φ (e i + c)) ∈ M := by
  induction c using Multiset.induction generalizing φ e with
  | empty => exact k φ 0 (testOn_self t.1) rfl (by simp)
  | cons q c ih =>
    obtain ⟨a, t⟩ := tests_cons_iff.1 t
    simp only [Multiset.add_cons]
    refine mem_cons C M t.1 (fun i => tests_add_iff.2 ⟨u i, t⟩) a fun ψ f v a => ?_
    simp only [← Multiset.cons_add]
    refine ih (v.tests_of_testOn_tsupport t) (fun i => testCondition_mul (v.tests_of_testOn_tsupport (u i)) (smoothOn a) (smoothOn a)) fun χ h w n b => ?_
    simpa using k χ (f ::ₘ h) (w.mono v.2) (by simpa) (Multiset.forall_mem_cons.2 ⟨fun x m => a x (w.2 m), b⟩)

end

theorem eq_of_squares (C : IsCurrent H I) (C' : IsCurrent H I') {e} (t : Tests H φ (e + c)) (k : ∀ ψ (h : Multiset (X → ℝ)), TestOn (tsupport φ) ψ →
    h.card = c.card → (∀ f ∈ h, ∀ x ∈ tsupport ψ, AffineAt H f x) → I ψ (e + h.map .sq) = I' ψ (e + h.map .sq)) : I φ (e + c) = I' φ (e + c) :=
  mem_of_squares (I := (cond · I I')) (Bool.rec C' C) (LinearMap.eqLocus (.proj true) (.proj false)) (tests_add_iff.1 t).2 (fun _ => (tests_add_iff.1 t).1) k

theorem tests_map_sq_of_affineAt {h : Multiset (X → ℝ)} (t : IsTest φ) (a : ∀ f ∈ h, ∀ x ∈ tsupport φ, AffineAt H f x) : Tests H φ (h.map .sq) :=
  ⟨t, Multiset.forall_mem_map_iff.2 fun f m x i => and_self_iff.2 (a f m x i).smoothAt⟩

theorem hess_sq (C : IsCurrent H I) (t : Tests H φ c) (a : ∀ x ∈ tsupport φ, AffineAt H f x) : I φ (.hess (f * f) ::ₘ c) = 2 * I φ (.sq f ::ₘ c) := by
  simp [C.hess_mul t (smoothOn a) (smoothOn a), C.hess_affine (t.mul_smoothOn (smoothOn a)) fun x m => a x (tsupport_mul_subset_left m)]

theorem nonneg_matrix (C : IsCurrent H I) (t : Tests H φ c) (p : 0 ≤ φ) {n} {h : Fin n → X → ℝ} (a : ∀ i, ∀ x ∈ tsupport φ, AffineAt H (h i) x)
    (k : ∀ ψ h, TestOn (tsupport φ) ψ → 0 ≤ ψ → (∀ x ∈ tsupport ψ, AffineAt H h x) → 0 ≤ I ψ (.sq h ::ₘ c)) {M : X → Matrix (Fin n) (Fin n) ℝ}
    (P : ∀ x ∈ tsupport φ, (M x).PosSemidef) (b : ∀ i j, ContinuousOn (M · i j) (tsupport φ)) :
    0 ≤ ∑ i, ∑ j, I (φ * (M · i j)) (.mul (h i) (h j) ::ₘ c) := by
  have m i j := isMeasureOn_of_tests C (testCondition_mul t (smoothOn (a i)) (smoothOn (a j)))
  obtain ⟨N, o, l⟩ := Negligible.sum (s := .univ) fun i => .sum (s := .univ) fun j => negligible_freeze (m i j) t.compact (b i j)
  have m := measure_sum (s := .univ) fun i => measure_sum (s := .univ) fun j => (m i j).mul_continuousOn (b i j)
  refine (nonneg_of_density m o (testOn_self t.1) p :) fun x hx ε ε₀ => ?_
  filter_upwards [l x hx ε ε₀, small_testOn _ x] with ψ l u p
  suffices 0 ≤ ∑ i, ∑ j, M x i j * I ψ (.mul (h i) (h j) ::ₘ c) by
    simp only [Finset.sum_sub_distrib] at l
    linarith [abs_le.1 (l p)]
  obtain ⟨_, v, e⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.1 (P x hx)
  simp only [e, Matrix.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm_cycle]
  refine Finset.sum_nonneg fun r _ => ?_
  have t := u.tests_of_testOn_tsupport t
  have s i : SmoothOn H (h i) (tsupport ψ) := fun x m => (a i x (u.2 m)).smoothAt
  have A x (m : x ∈ tsupport ψ) : AffineAt H (∑ i, v r i • h i) x := Finset.sum_fn _ (fun i => v r i • h i) ▸ .sum fun i _ => (a i x (u.2 m)).const_mul
  have E {g} (b : SmoothOn H g (tsupport ψ)) : I ψ (.mul g (∑ i, v r i • h i) ::ₘ c) = ∑ i, v r i * I ψ (.mul (h i) g ::ₘ c) := by
    rw [C.mul_comm (testCondition_mul t b (smoothOn A)), C.mul_sum t (f := fun i => v r i • h i) (fun i _ x m => smoothAt_const.mul (s i x m)) b]
    simp only [C.mul_smul t (s _) b]
  refine (k ψ _ u p A).trans_eq ?_
  rw [Finset.sum_comm]
  simp [E (smoothOn A), E (s _), Finset.mul_sum, Matrix.vecMulVec_apply, mul_assoc, mul_left_comm]

theorem nonneg_cons (C : IsCurrent H I) (t : Tests H φ c) (p : 0 ≤ φ) (a : ∀ x ∈ tsupport φ, q.PosAt H x)
    (k : ∀ ψ h, TestOn (tsupport φ) ψ → 0 ≤ ψ → (∀ x ∈ tsupport ψ, AffineAt H h x) → 0 ≤ I ψ (.sq h ::ₘ c)) : 0 ≤ I φ (q ::ₘ c) := by
  refine le_of_local .zero (isMeasureOn_of_tests C (tests_cons_iff.2 ⟨fun x m => (a x m).smoothAt, t⟩)) (testOn_self t.1) p fun x hx => ?_
  cases q with
  | hess f =>
    obtain ⟨n, h, Φ, D, a, E⟩ := a x hx
    filter_upwards [small_chart a E _] with ψ ⟨v, a, E⟩ p
    rw [(C.chain (v.tests_of_testOn_tsupport t) (fun j => smoothOn (a j)) D fun x m => (E x m).mono fun _ => And.left).2]
    exact add_nonneg (Finset.sum_nonneg fun j _ => (C.hess_affine (((testOn_self v.1).mul (continuousOn_chart a D j)).tests_of_testOn_tsupport (v.tests_of_testOn_tsupport t))
      fun x m => a j x (tsupport_mul_subset_left m)).ge) (nonneg_matrix C (v.tests_of_testOn_tsupport t) p a (fun χ h w => k χ h (w.mono v.2))
        (fun x m => (mem_of_mem_boxes (E x m)).2) fun i j => continuousOn_chart a (contDiff_directionalDeriv D) i)
  | mul f g =>
    obtain ⟨rfl, n, h, Φ, D, b, E⟩ := a x hx
    filter_upwards [small_chart b E _] with ψ ⟨v, b, E⟩ p
    have F : SmoothOn H f (tsupport ψ) := fun x m => (a x (v.2 m)).2
    refine (nonneg_matrix C (v.tests_of_testOn_tsupport t) p b (fun χ h w => k χ h (w.mono v.2)) (fun x _ => Matrix.posSemidef_vecMulVec_self_star (pd · Φ (h · x)))
      fun i j => (continuousOn_chart b D i).mul (continuousOn_chart b D j)).trans_eq ?_
    rw [(C.chain (v.tests_of_testOn_tsupport t) (fun j => smoothOn (b j)) D E).1 f F, Finset.sum_comm]
    refine Fintype.sum_congr _ _ fun j => ?_
    have w : TestOn _ fun x => ψ x * _ := (testOn_self v.1).mul (continuousOn_chart b D j)
    have s i := smoothOn fun x m => b i x (w.2 m)
    rw [C.mul_comm (testCondition_mul (w.tests_of_testOn_tsupport (v.tests_of_testOn_tsupport t)) (s j) fun x m => F x (w.2 m)), (C.chain (w.tests_of_testOn_tsupport (v.tests_of_testOn_tsupport t)) s D fun x m => E x (w.2 m)).1 _ (s j)]
    congr! 2; ext; simp [Matrix.vecMulVec_apply]; ring

theorem nonneg_of_squares (C : IsCurrent H I) {e} (t : Tests H φ e) (p : 0 ≤ φ) (a : IsCut H c (tsupport φ)) (k : ∀ ψ (h : Multiset (X → ℝ)),
    TestOn (tsupport φ) ψ → 0 ≤ ψ → (∀ f ∈ h, ∀ x ∈ tsupport ψ, AffineAt H f x) → 0 ≤ I ψ (e + h.map .sq)) : 0 ≤ I φ (e + c) := by
  induction c using Multiset.induction generalizing φ e with
  | empty => exact k φ 0 (testOn_self t.1) p (by simp)
  | cons q c ih =>
    obtain ⟨a, b⟩ := Multiset.forall_mem_cons.1 a
    rw [Multiset.add_cons]
    refine nonneg_cons C (tests_add_iff.2 ⟨t, t.1, fun q m x i => (b q m x i).smoothAt⟩) p a fun ψ f v p a => ?_
    rw [← Multiset.cons_add]
    refine ih (testCondition_mul (v.tests_of_testOn_tsupport t) (smoothOn a) (smoothOn a)) p (fun q m x i => b q m x (v.2 i)) fun χ h w p b => ?_
    simpa using k χ (f ::ₘ h) (w.mono v.2) p (Multiset.forall_mem_cons.2 ⟨fun x m => a x (w.2 m), b⟩)

end Brackets
open Brackets

theorem IsBrackets.eq_sq (B : IsBrackets H d μ I) {h : Multiset (X → ℝ)} (t : IsTest φ) (a : ∀ f ∈ h, ∀ x ∈ tsupport φ, AffineAt H f x) :
    I φ (h.map .sq) = ∫ x, φ x ∂μ (h.map fun f x => -f x ^ 2 / 2) := by
  rw [← B.eq t (Multiset.forall_mem_map_iff.2 fun f m x i => ⟨by have := (a f m x i).smoothAt; fun_prop, ?_⟩), Multiset.map_map]
  · suffices ∀ c, Tests H φ c → I φ (c + h.map .sq) = I φ (c + h.map fun f => .hess ((2⁻¹ : ℝ) • (f * f))) by
      have := this 0 (tests_zero_iff_isTest.2 t)
      rw [zero_add, zero_add] at this
      rw [this]; congr! 2; simp [funext_iff]; intro; ring
    induction h using Multiset.induction with
    | empty => simp
    | cons f h ih =>
      obtain ⟨a, b⟩ := Multiset.forall_mem_cons.1 a
      have s : SmoothOn H (f * f) (tsupport φ) := fun x m => (a x m).smoothAt.mul (a x m).smoothAt
      intro c u
      have v := tests_add_iff.2 ⟨u, tests_map_sq_of_affineAt t b⟩
      simpa [B.hess_smul v s, hess_sq B.1 v a] using ih b (.hess ((2⁻¹ : ℝ) • (f * f)) ::ₘ c) (tests_cons_iff.2 ⟨fun x m => smoothAt_const.mul (s x m), u⟩)
  · obtain ⟨K, m, k, a⟩ := exists_compact (affineAt_iff.1 (a f m x i))
    exact ⟨K, m, (concOn_comp k (fun _ : Unit => a) isOpen_univ (concaveOn_quad 0 (C := 2⁻¹) (by simp) 0) (by simp)).congr fun y _ => by simp [quad]; ring⟩

theorem IsCurrent.ext (C : IsCurrent H I) (C' : IsCurrent H I') (t : Tests H φ c)
    (e : ∀ x ∈ tsupport φ, ∃ B ∈ boxes H x, ∀ K ⊆ B, IsCompact K → ∀ (ψ : X → ℝ) (h : Multiset (X → ℝ)), h.card = c.card → Continuous ψ → 0 ≤ ψ →
      (∀ y ∈ tsupport ψ, K ∈ boxes H y) → (∀ f ∈ h, AffineOn H f K) → I ψ (h.map .sq) = I' ψ (h.map .sq)) : I φ c = I' φ c := by
  have := Boxed.locallyCompact H
  rw [← zero_add c]
  refine eq_of_squares C C' (by rwa [zero_add]) fun ψ h u n a => ?_
  rw [zero_add]
  refine (C.measure _).ext (C'.measure _) isRegion_smoothForms.isOpen u.1 (fun x i q m => (tests_map_sq_of_affineAt u.1 a).smooth q m x i) fun x i => ?_
  obtain ⟨B, b, e⟩ := e x (u.2 i)
  obtain ⟨K, m, k, s, a⟩ := exists_compact ((eventually_smallSets_subset.2 b).and (h.finite_toSet.eventually_all.2 fun f m => affineAt_iff.1 (a f m x i)))
  exact ⟨_, boxes_nhds m, fun χ c _ p v => e K s k χ h n c p v a⟩

theorem IsBrackets.unique (B : IsBrackets H d μ I) (B' : IsBrackets H d μ I') (t : Tests H φ c) : I φ c = I' φ c := by
  simpa using eq_of_squares B.1 B'.1 (φ := φ) (c := c) (e := 0) (by rwa [zero_add]) fun ψ h u _ a => by rw [zero_add, B.eq_sq u.1 a, B'.eq_sq u.1 a]

theorem IsBrackets.nonneg (B : IsBrackets H d μ I) (t : IsTest φ) (p : 0 ≤ φ) (a : IsCut H c (tsupport φ)) : 0 ≤ I φ c := by
  simpa using nonneg_of_squares B.1 (tests_zero_iff_isTest.2 t) p a fun ψ h u p a => by rw [zero_add, B.eq_sq u.1 a]; exact integral_nonneg p

end QuaternionForms.Walls
