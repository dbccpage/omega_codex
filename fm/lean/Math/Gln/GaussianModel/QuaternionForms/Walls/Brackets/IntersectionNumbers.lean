import Gln.GaussianModel.QuaternionForms.Walls.Brackets.SecondOrder

noncomputable section
namespace QuaternionForms.Walls.Brackets
open Set Filter Topology MeasureTheory
open scoped ENNReal ContDiff
set_option linter.unusedSectionVars false

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X] (H : Set (X → ℝ≥0∞)) [Boxed H]
  (μ : Multiset (X → ℝ) → Measure X)

def Fits : Form X → X → Prop
  | .hess f, x => DiffAt H f x
  | .mul f g, x => SmoothAt H f x ∧ SmoothAt H g x

def op (K : Set X) (q : Form X) : ConcaveProductCombination H 1 := Classical.epsilon fun A : ConcaveProductCombination H 1 => Agree H K (A.act (pair μ)) (form H μ q)

def fill (K : Set X) (c : Multiset (Form X)) (T : Fn X) : Fn X :=
  @Multiset.foldr _ _ (fun q => (op H μ K q).act) ⟨fun _ _ _ => ConcaveProductCombination.act_comm ..⟩ T c

def bracket (φ : X → ℝ) (c : Multiset (Form X)) : ℝ := fill H μ (tsupport φ) c (pair μ) φ 0

variable {H μ} {S K : Set X} {φ f g : X → ℝ} {d n : ℕ} {m : Multiset (X → ℝ)} {q : Form X} {c : Multiset (Form X)} {T : Fn X} {x : X}

theorem fits (a : q.SmoothAt H x) : Fits H q x := by cases q; exacts [diffAt a, a]

@[simp] theorem fill_zero : fill H μ K 0 T = T := rfl
@[simp] theorem fill_cons : fill H μ K (q ::ₘ c) T = (op H μ K q).act (fill H μ K c T) := Quot.inductionOn c fun _ => rfl

variable (H μ K c) in
theorem fill_eq_act : ∃ n, n = c.card ∧ ∃ A : ConcaveProductCombination H n, ∀ T, fill H μ K c T = A.act T := by
  induction c using Multiset.induction with
  | empty => exact ⟨0, rfl, .one, by simp⟩
  | cons q c h => obtain ⟨n, e, A, h⟩ := h; exact ⟨1 + n, by simp [e, add_comm], (op H μ K q).comp A, by simp [h]⟩

variable (W : IsWalls H d μ)
include W

theorem op_agree (k : IsCompact K) (a : ∀ x ∈ K, Fits H q x) : Agree H K ((op H μ K q).act (pair μ)) (form H μ q) := by
  refine Classical.epsilon_spec (?_ : Rep H μ K _)
  cases q with
  | hess f => exact slot_rep W k a
  | mul f g =>
    have r {f g} (a : SmoothOn H f K) (b : SmoothOn H g K) := (slot_rep W k fun x h => diffAt (a x h)).mul k (continuousOn b)
    obtain ⟨a, b⟩ := forall₂_and.1 a
    exact (((slot_rep W k (f := f * g) fun x h => diffAt ((a x h).mul (b x h))).sub W k (r b a)).sub W k (r a b)).const_mul W k _

theorem fill_agree (k : IsCompact K) (l : IsCompact S) (s : S ⊆ K) (a : ∀ q ∈ c, ∀ x ∈ K, Fits H q x) :
    Agree H S (fill H μ S c (pair μ)) (fill H μ K c (pair μ)) := by
  induction c using Multiset.induction with
  | empty => exact fun _ _ _ _ => rfl
  | cons q c h =>
    intro φ m t u
    obtain ⟨a, b⟩ := Multiset.forall_mem_cons.1 a
    obtain ⟨_, -, A, e⟩ := fill_eq_act H μ K c
    rw [fill_cons, fill_cons, (h b).act _ t u, e, ← A.act_comm, ← A.act_comm]
    exact Agree.act (fun _ _ t u => (op_agree W l (fun x h => a x (s h)) t u).trans (op_agree W k a t (u.trans s)).symm) A t u

theorem bracket_cons (k : IsCompact K) (a : ∀ q ∈ c, ∀ x ∈ K, Fits H q x) : ∃ n, ∃ A : ConcaveProductCombination H n, ∀ {φ} q, TestOn K φ → (∀ x ∈ K, Fits H q x) →
    bracket H μ φ (q ::ₘ c) = ∑ i, form H μ q (φ * A.a i) (A.m i) := by
  obtain ⟨n, -, A, e⟩ := fill_eq_act H μ K c
  refine ⟨n, A, fun {φ} q t b => ?_⟩
  have u : TestOn (concaveSet H 0) φ := t.mono (by simp)
  rw [bracket, fill_agree W k t.1.compact t.2 (Multiset.forall_mem_cons.2 ⟨b, a⟩) u subset_rfl, fill_cons, e, ← A.act_comm,
    (op_agree W k b).act A u t.2]
  simp [ConcaveProductCombination.act]

theorem bracket_eq (t : TestOn (concaveSet H m) φ) : bracket H μ φ (m.map fun f => .hess (-f)) = pair μ φ m := by
  suffices h : Agree H (tsupport φ) (fill H μ (tsupport φ) (m.map fun f => .hess (-f)) (pair μ)) fun ψ m' => pair μ ψ (m' + m) by
    simpa [bracket] using h (m := 0) (t.mono (by simp)) subset_rfl
  obtain ⟨t, s⟩ := t
  induction m using Multiset.induction with
  | empty => simp [Agree]
  | cons f m h =>
    intro ψ m' u v
    have a x (i : x ∈ tsupport φ) := mem_concaveSet_cons.1 (s i)
    have b x i : DiffAt H f x := ⟨0, splits_zero (a x i).1⟩
    have w : tsupport ψ ⊆ concaveSet H (m' + m) := fun x i => mem_concaveSet_add.2 ⟨u.2 i, (a x (v i)).2⟩
    have e := op_agree W (q := .hess (-f)) t.compact (fun x i => (b x i).neg) ⟨u.1, w⟩ v
    rw [form, slot_neg W w (testOn_self u.1) fun x i => b x (v i), slot_concave W w (testOn_self u.1) fun x i => (a x (v i)).1] at e
    rw [Multiset.map_cons, fill_cons, (h fun x i => (a x i).2).act _ u v]
    simpa [ConcaveProductCombination.act, add_assoc] using e

theorem bracket_measure (a : ∀ q ∈ c, ∀ x ∈ S, Fits H q x) : IsMeasureOn (bracket H μ · c) S := measure_of_compact fun K s k => by
  obtain ⟨n, -, A, e⟩ := fill_eq_act H μ K c
  exact ⟨_, (A.measure W 0).mono (by simp), fun φ t =>
    e _ ▸ fill_agree W k t.1.compact t.2 (fun q m x h => a q m x (s h)) (t.mono (by simp)) subset_rfl⟩

section
variable (t : TestOn S φ) (a : ∀ q ∈ c, ∀ x ∈ S, Fits H q x)
include t a

theorem bracket_add (F : ∀ x ∈ S, DiffAt H f x) (G : ∀ x ∈ S, DiffAt H g x) :
    bracket H μ φ (.hess (f + g) ::ₘ c) = bracket H μ φ (.hess f ::ₘ c) + bracket H μ φ (.hess g ::ₘ c) := by
  obtain ⟨_, A, e⟩ := bracket_cons W t.1.compact fun q m x h => a q m x (t.2 h)
  have u := testOn_self t.1
  have F x (h : x ∈ tsupport φ) := F x (t.2 h)
  have G x (h : x ∈ tsupport φ) := G x (t.2 h)
  rw [e (.hess f) u F, e (.hess g) u G, e (.hess _) u fun x h => (F x h).add (G x h), ← Finset.sum_add_distrib]
  exact Fintype.sum_congr _ _ fun i => slot_add W (A.ok i t.1).2 (testOn_self (A.ok i t.1).1) (fun x h => F x (tsupport_mul_subset_left h))
    fun x h => G x (tsupport_mul_subset_left h)

theorem bracket_affine (F : ∀ x ∈ S, AffineAt H f x) : bracket H μ φ (.hess f ::ₘ c) = 0 := by
  obtain ⟨_, A, e⟩ := bracket_cons W t.1.compact fun q m x h => a q m x (t.2 h)
  rw [e (.hess f) (testOn_self t.1) fun x h => diffAt (F x (t.2 h)).smoothAt]
  exact Fintype.sum_eq_zero _ fun i => slot_affine W (A.ok i t.1).2 (testOn_self (A.ok i t.1).1) fun x h => F x (t.2 (tsupport_mul_subset_left h))

theorem bracket_mul (F : ∀ x ∈ S, AffineAt H f x) (G : ∀ x ∈ S, AffineAt H g x) :
    bracket H μ φ (.mul f g ::ₘ c) = bracket H μ φ (.hess ((2⁻¹ : ℝ) • (f * g)) ::ₘ c) := by
  obtain ⟨_, A, e⟩ := bracket_cons W t.1.compact fun q m x h => a q m x (t.2 h)
  have P x h := (F x h).smoothAt.mul (G x h).smoothAt
  rw [e (.mul f g) (testOn_self t.1) fun x h => ⟨(F x (t.2 h)).smoothAt, (G x (t.2 h)).smoothAt⟩,
    e (.hess ((2⁻¹ : ℝ) • (f * g))) (testOn_self t.1) fun x h => diffAt (smoothAt_const.mul (P x (t.2 h)))]
  refine Fintype.sum_congr _ _ fun i => ?_
  have s := (A.ok i t.1).2
  have u := testOn_self (A.ok i t.1).1
  have v := (A.testOn t i).2
  have z {f g} (F : ∀ x ∈ S, AffineAt H f x) (G : ∀ x ∈ S, AffineAt H g x) :=
    slot_affine W s (u.mul (continuousOn fun x h => (G x (v h)).smoothAt)) fun x h => F x (v h)
  simp only [form, z F G, z G F, sub_zero, slot_smul W s u (f := f * g) fun x h => diffAt (P x (v h))]

end

theorem isBrackets : IsBrackets H d μ (bracket H μ) where
  measure c := bracket_measure W fun q m _ h => fits (h q m)
  mul_comm {φ c f g} t := by
    obtain ⟨a, t⟩ := tests_cons_iff.1 t
    obtain ⟨_, A, e⟩ := bracket_cons W t.compact fun q m x h => fits (t.smooth q m x h)
    rw [e (.mul f g) (testOn_self t.1) a, e (.mul g f) (testOn_self t.1) fun x h => (a x h).symm]
    exact Fintype.sum_congr _ _ fun i => by simp only [form, mul_comm f g]; ring
  hess_affine t := bracket_affine W (testOn_self t.1) fun q m x h => fits (t.smooth q m x h)
  chain {κ _ _ φ c f h Φ} t a D E := by
    obtain ⟨_, A, e⟩ := bracket_cons W t.compact fun q m x h => fits (t.smooth q m x h)
    have u := testOn_self t.1
    have U : SmoothOn H (fun x a => h a x) (tsupport φ) := fun x j => smoothAt_pi.2 (a · x j)
    have F x j := ((U x j).comp D).congr (E x j)
    have e' {Ψ : (κ → ℝ) → ℝ} (D : ContDiff ℝ ∞ Ψ) q (b : ∀ x ∈ tsupport φ, Fits H q x) :
        bracket H μ (fun x => φ x * Ψ (h · x)) (q ::ₘ c) = ∑ i, form H μ q (φ * A.a i * fun x => Ψ (h · x)) (A.m i) := by
      simp only [mul_right_comm φ (A.a _)]; exact e q (u.mul (continuousOn_comp U D)) b
    have D₁ i : ContDiff ℝ ∞ (pd i Φ) := contDiff_directionalDeriv D
    have D₂ i j : ContDiff ℝ ∞ (pd i (pd j Φ)) := contDiff_directionalDeriv (D₁ j)
    refine ⟨fun g b => ?_, ?_⟩
    · simp only [e (.mul f g) u fun x j => ⟨F x j, b x j⟩, fun i => e' (D₁ i) (.mul (h i) g) fun x j => ⟨a i x j, b x j⟩,
        fun i => chain_mul W (A.ok i t.1) tsupport_mul_subset_left a D E b]
      exact Finset.sum_comm
    · simp only [e (.hess f) u fun x j => diffAt (F x j), fun i => e' (D₁ i) (.hess (h i)) fun x j => diffAt (a i x j),
        fun i k => e' (D₂ i k) (.mul (h i) (h k)) fun x j => ⟨a i x j, a k x j⟩,
        fun i => chain_hess W (A.ok i t.1) tsupport_mul_subset_left a D E, Finset.sum_add_distrib, Finset.sum_comm (γ := A.ι)]
  card {φ c} n := by
    obtain ⟨_, rfl, A, e⟩ := fill_eq_act H μ (tsupport φ) c
    simp [bracket, e, ConcaveProductCombination.act, pair, fun i => W.card ((A.card i).trans_ne n)]
  eq t a := bracket_eq W ⟨t, fun x h f m => (a f m x h).2⟩

end QuaternionForms.Walls.Brackets
