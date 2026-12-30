import Gln.GaussianModel.QuaternionForms.Threefold.OrdinaryLines.Gluing

noncomputable section
namespace QuaternionForms.Threefold
open Walls Set Filter Topology MeasureTheory

theorem eq_zero_of_small {r C : ℝ} (h : ∀ ε > 0, |r| ≤ ε * C) : r = 0 := abs_nonpos_iff.1 <|
  ge_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) ((continuous_mul_const C).tendsto' 0 0 (zero_mul _))) (eventually_nhdsWithin_of_forall h)

theorem polarise {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X] {H : Set (X → ENNReal)} [Boxed H] {I φ c n}
    (C : IsCurrent H I) (t : Tests H φ c) {f g : Fin n → X → ℝ} (a : ∀ i, SmoothOn H (f i) (tsupport φ)) (b : ∀ i, SmoothOn H (g i) (tsupport φ)) :
    I φ (Finset.univ.val.map (fun i => .mul (f i) (g i)) + c) =
      ∑ s : Fin n → ℤˣ, (∏ i, (s i / 4 : ℝ)) * I φ (Finset.univ.val.map (fun i => .sq (f i + (s i : ℝ) • g i)) + c) := by
  induction n generalizing c with
  | zero => simp
  | succ n h =>
    have e (q : Fin (n + 1) → Form X) : Finset.univ.val.map q = q 0 ::ₘ Finset.univ.val.map fun i : Fin n => q i.succ := by simp
    rw [e, Multiset.cons_add, ← Multiset.add_cons, h (Brackets.testCondition_mul t (a 0) (b 0)) (a ·.succ) (b ·.succ),
      ← (Fin.consEquiv fun _ => ℤˣ).sum_comp, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun s _ => ?_
    have u : Tests H φ (Finset.univ.val.map (fun i : Fin n => .sq (f i.succ + (s i : ℝ) • g i.succ)) + c) := tests_add_iff.2
      ⟨⟨t.1, Multiset.forall_mem_map_iff.2 fun i _ x m => and_self_iff.2 ((a _ x m).add (smoothAt_const.smul (b _ x m)))⟩, t⟩
    simp only [e, Fin.prod_univ_succ, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, Multiset.cons_add, Multiset.add_cons]
    generalize (Finset.univ : Finset (Fin n)).val.map _ + c = d at u
    have k (r : ℝ) : I φ (.sq (f 0 + r • g 0) ::ₘ d) = I φ (.sq (f 0) ::ₘ d) + 2 * r * I φ (.mul (f 0) (g 0) ::ₘ d) + r ^ 2 * I φ (.sq (g 0) ::ₘ d) := by
      have s : SmoothOn H (-r • g 0) (tsupport φ) := fun x m => smoothAt_const.smul (b 0 x m)
      rw [← sub_neg_eq_add, ← neg_smul, C.sq_sub u (a 0) s, C.mul_comm (Brackets.testCondition_mul u (a 0) s), C.mul_smul u (b 0) (a 0), C.mul_smul u (b 0) s,
        C.mul_comm (Brackets.testCondition_mul u (b 0) s), C.mul_smul u (b 0) (b 0), C.mul_comm (Brackets.testCondition_mul u (b 0) (a 0))]
      ring
    simp [k]; ring

variable {J : Type} [Fintype J] {X : J → Type} [∀ j, TopologicalSpace (X j)] [∀ j, MeasurableSpace (X j)] [∀ j, BorelSpace (X j)] [∀ j, T2Space (X j)]
  [MeasurableSpace (∀ j, X j)] [BorelSpace (∀ j, X j)]

theorem isTest_product {φ : ∀ j, X j → ℝ} (t : ∀ j, IsTest (φ j)) :
    IsTest (fun x : ∀ j, X j => ∏ j, φ j (x j)) ∧ tsupport (fun x : ∀ j, X j => ∏ j, φ j (x j)) ⊆ univ.pi fun j => tsupport (φ j) := by
  have K := isCompact_univ_pi fun j => (t j).compact
  have l : tsupport (fun x : ∀ j, X j => ∏ j, φ j (x j)) ⊆ univ.pi fun j => tsupport (φ j) :=
    closure_minimal (fun x n j _ => subset_tsupport _ (Finset.prod_ne_zero_iff.1 n j (by simp))) K.isClosed
  choose C b using fun j => (t j).bounded
  exact ⟨⟨Finset.measurable_prod _ fun j _ => (t j).measurable.comp (continuous_apply j).measurable,
    ⟨∏ j, C j, fun x => by rw [Finset.abs_prod]; gcongr; apply b⟩, K.of_isClosed_subset (isClosed_tsupport _) l⟩, l⟩

theorem eq_of_products [∀ j, LocallyCompactSpace (X j)] {U : ∀ j, Set (X j)}
    (o : ∀ j, IsOpen (U j)) {L L' : ((∀ j, X j) → ℝ) → ℝ} (m : IsMeasureOn L (univ.pi U)) (m' : IsMeasureOn L' (univ.pi U))
    (h : ∀ φ : ∀ j, X j → ℝ, (∀ j, IsTest (φ j) ∧ tsupport (φ j) ⊆ U j) → L (fun x => ∏ j, φ j (x j)) = L' fun x => ∏ j, φ j (x j))
    {Φ} (t : IsTest Φ) (s : tsupport Φ ⊆ univ.pi U) : L Φ = L' Φ := by
  classical
  have O := isOpen_set_pi finite_univ fun j _ => o j
  refine m.ext m' O t s fun x k => ⟨_, O.mem_nhds (s k), fun Ψ c k _ s => ?_⟩
  choose χ one cpt sub le using fun j => exists_continuousMap_one_of_isCompact_subset_isOpen (IsCompact.image k (continuous_apply j)) (o j)
    (image_subset_iff.2 fun x m => s m j trivial)
  let w (x : ∀ j, X j) := ∏ j, χ j (x j)
  have K := isCompact_univ_pi cpt
  have l : tsupport w ⊆ univ.pi fun j => tsupport (χ j) :=
    closure_minimal (fun x n j _ => subset_tsupport _ (Finset.prod_ne_zero_iff.1 n j (by simp))) K.isClosed
  have T (u : C(_, ℝ)) := Brackets.TestOn.mul ⟨.of_continuous (by fun_prop) (K.of_isClosed_subset (isClosed_tsupport _) l), l⟩ u.continuous.continuousOn
  have M := (Brackets.measure_sub m m').mono (pi_mono fun j _ => sub j)
  let S : Submonoid C(∀ j, X j, ℝ) := ⟨⟨{u | ∃ φ : ∀ j, C(X j, ℝ), ∀ x, u x = ∏ j, φ j (x j)},
    fun ⟨φ, a⟩ ⟨ψ, b⟩ => ⟨φ * ψ, by simp [a, b, Finset.prod_mul_distrib]⟩⟩, 1, by simp⟩
  have z (u) (k : u ∈ Algebra.adjoin ℝ (S : Set C(∀ j, X j, ℝ))) : L (w * u) - L' (w * u) = 0 := by
    rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, Submonoid.closure_eq] at k
    induction k using Submodule.span_induction with
    | mem u k =>
      obtain ⟨φ, e⟩ := k
      rw [show w * ⇑u = fun x => ∏ j, (⇑(χ j) * φ j : X j → ℝ) (x j) by ext; simp [w, e, Finset.prod_mul_distrib], sub_eq_zero]
      exact h _ fun j => ⟨.of_continuous ((χ j).2.mul (φ j).2) (HasCompactSupport.mul_right (cpt j)), tsupport_mul_subset_left.trans (sub j)⟩
    | zero => simpa using M.apply_zero
    | add a b _ _ p q => rw [ContinuousMap.coe_add, mul_add, Brackets.apply_add M (T a) (T b), p, q, add_zero]
    | smul r a _ p => rw [ContinuousMap.coe_smul, mul_smul_comm, Brackets.apply_smul M (T a), p, mul_zero]
  obtain ⟨C, bound⟩ := Brackets.exists_norm M K
  refine sub_eq_zero.1 (eq_zero_of_small (C := C) fun ε pos => ?_)
  obtain ⟨u, mem, near⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints (A := Algebra.adjoin ℝ S) (fun x y n => by
    obtain ⟨j, n⟩ := Function.ne_iff.1 n
    obtain ⟨u, a, b, -⟩ := exists_continuous_one_zero_of_isCompact isCompact_singleton isClosed_singleton (disjoint_singleton.2 n)
    exact ⟨_, ⟨⟨fun x => u (x j), by fun_prop⟩, Algebra.subset_adjoin ⟨Pi.mulSingle j u, fun x => by
      rw [Fintype.prod_eq_single j (by simp +contextual)]; simp⟩, rfl⟩, by simp [a rfl, b rfl]⟩) ⟨Ψ, c⟩ K pos
  have := bound _ ε ((T u).diff (T ⟨Ψ, c⟩)) fun x => by
    by_cases m : x ∈ tsupport w
    · simp only [Pi.sub_apply, Pi.mul_apply, ← mul_sub, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) ((abs_of_nonneg (Finset.prod_nonneg fun j _ => (le j _).1)).trans_le
        (Finset.prod_le_one₀ (fun j _ => (le j _).1) fun j _ => (le j _).2))).trans (near x (l m)).le
    · simp [image_eq_zero_of_notMem_tsupport m, pos.le]
  rwa [Brackets.apply_sub M (T u) (T _), z u mem, zero_sub, abs_neg, mul_comm w, ContinuousMap.coe_mk,
    Brackets.mul_eq_of_one (ψ := w) fun x m => Finset.prod_eq_one fun j _ => one j ⟨x, m, rfl⟩] at this

end QuaternionForms.Threefold
