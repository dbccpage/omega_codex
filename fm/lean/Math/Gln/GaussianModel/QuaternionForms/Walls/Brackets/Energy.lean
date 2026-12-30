import Gln.GaussianModel.QuaternionForms.Walls.Brackets.Squares
import Gln.GaussianModel.QuaternionForms.Walls.Brackets.Pushforward

namespace QuaternionForms.Walls
open Set Filter Topology MeasureTheory Brackets
open scoped ENNReal
set_option linter.unusedSectionVars false

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X] {H : Set (X → ℝ≥0∞)} [Boxed H]
  {I : (X → ℝ) → Multiset (Form X) → ℝ} {φ : X → ℝ} {c : Multiset (Form X)}

namespace Brackets
variable {ψ f : X → ℝ} {S : Set X} {L : (X → ℝ) → ℝ} {h : Multiset (X → ℝ)}

theorem tests_of_areHessians (t : IsTest φ) (h : AreHessians H c (tsupport φ)) : Tests H φ c := ⟨t, fun q m x i => (h q m x i).smoothAt⟩
theorem tests_of_isCut (t : IsTest φ) (h : IsCut H c (tsupport φ)) : Tests H φ c := ⟨t, fun q m x i => (h q m x i).smoothAt⟩
theorem testOn_carries (k : Carries H φ f) : TestOn (tsupport φ) f := ⟨k.isTest_right, k.tsupport_subset⟩
theorem isCut_cons (a : SmoothOn H f S) (p : IsCut H c S) : IsCut H (.sq f ::ₘ c) S := Multiset.forall_mem_cons.2 ⟨fun x i => ⟨rfl, a x i⟩, p⟩

theorem isCut_squares (a : AreHessians H (h.map .sq) S) : IsCut H (h.map .sq) S :=
  Multiset.forall_mem_map_iff.2 fun f m x i => ⟨rfl, (a (.sq f) (Multiset.mem_map_of_mem _ m) x i).1.smoothAt⟩

theorem abs_apply_le (m : IsMeasureOn L S) (p : ∀ φ, TestOn S φ → 0 ≤ φ → 0 ≤ L φ) (t : TestOn S φ) (u : TestOn S ψ) {C : ℝ}
    (l : ∀ x, |φ x| ≤ C * ψ x) : |L φ| ≤ C * L ψ := by
  have a := p _ ((u.smul C).diff t) fun x => sub_nonneg.2 (abs_le.1 (l x)).2
  have b := p _ (t.add (u.smul C)) fun x => neg_le_iff_add_nonneg.1 (abs_le.1 (l x)).1
  rw [apply_sub m (u.smul C) t, apply_add m t (u.smul C), apply_smul m u] at *
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem exists_norm (m : IsMeasureOn L S) (k : IsCompact S) : ∃ C, ∀ φ r, TestOn S φ → (∀ x, |φ x| ≤ r) → |L φ| ≤ r * C := by
  obtain ⟨μ, p, -, -, i, e⟩ := m S subset_rfl k
  refine ⟨∫ x, |p x| ∂μ, fun φ r t l => ?_⟩
  rw [e φ t.1 t.2, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (G := ℝ) (i.abs.const_mul r) (.of_forall fun x => by simpa using mul_le_mul_of_nonneg_right (l x) (abs_nonneg (p x)))

theorem exists_cover (t : IsTest φ) (a : ∀ f ∈ h, ∀ x ∈ tsupport φ, AffineAt H f x) (r : IsRegion H S) (s : tsupport φ ⊆ S) :
    ∃ ρ χ C, Carries H χ ρ ∧ IsBump H χ S ∧ AreHessians H (h.map .sq) (tsupport χ) ∧ ∀ c {I}, IsCurrent H I →
      (∀ {φ}, IsTest φ → 0 ≤ φ → IsCut H c (tsupport φ) → 0 ≤ I φ c) → IsCut H c (tsupport χ) → |I φ c| ≤ C * I ρ c := by
  have r := r.inter (isRegion_hessianForms (c := h.map .sq))
  obtain ⟨ρ, b, e⟩ := exists_bump t.compact fun x i => r x ⟨s i, Multiset.forall_mem_map_iff.2 fun f m => and_self_iff.2 (a f m x i)⟩
  obtain ⟨χ, b', k⟩ := exists_carries b.isTest.compact (fun x _ => b.smooth x) fun x i => r x (b.tsupport_subset i)
  obtain ⟨C, l⟩ := t.bounded
  have e x (n : φ x ≠ 0) : ρ x = 1 := (mem_of_mem_boxes (e x (subset_closure n)) :)
  refine ⟨ρ, χ, C, k, ⟨b'.1, b'.2, b'.3.imp fun _ h => ⟨h.1.trans inter_subset_left, h.2⟩⟩, fun q m x i => (b'.tsupport_subset i).2 q m, fun c I D n p =>
    abs_apply_le (isMeasureOn_of_tests D (tests_of_isCut k.1 p)) (fun ψ u z => n u.1 z fun q m x i => p q m x (u.2 i))
      ⟨t, .trans (closure_mono fun x n => by simp [e x n]) k.tsupport_subset⟩ (testOn_carries k) fun x => ?_⟩
  by_cases z : φ x = 0
  · simpa [z] using mul_nonneg ((abs_nonneg _).trans (l x)) (b.mem x).1
  · simpa [e x z] using l x

end Brackets

theorem Rules.energy_le (R : Rules H I) {K} (t : Tests H φ c) (k : ∀ x ∈ tsupport φ, K ∈ boxes H x) :
    ∃ C, ∀ h ε, AffineOn H h K → (∀ x ∈ K, |h x| ≤ ε) → |I φ (.sq h ::ₘ c)| ≤ C * ε ^ 2 := by
  let ι := {p : (X → ℝ) × ℝ // AffineOn H p.1 K ∧ ∀ x ∈ K, |p.1 x| ≤ p.2}
  let M : Submodule ℝ (ι → ℝ) :=
    { carrier := {v | ∃ C, ∀ i, |v i| ≤ C * i.1.2 ^ 2}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun ⟨C, a⟩ ⟨D, b⟩ => ⟨C + D, fun i => (abs_add_le _ _).trans (by linarith [a i, b i])⟩
      smul_mem' := fun r _ ⟨C, a⟩ => ⟨|r| * C, fun i => by grw [Pi.smul_apply, smul_eq_mul, abs_mul, a, mul_assoc]⟩ }
  refine Exists.imp (fun C l h ε a b => by simpa using l ⟨(h, ε), a, b⟩) (mem_of_squares (e := fun i : ι => {.sq i.1.1}) (fun _ => R.1) M t
    (fun i => tests_singleton_iff.2 ⟨fun x m => by exact and_self_iff.2 (AffineAt.smoothAt ⟨K, k x m, i.2.1⟩), t.1⟩) fun ψ h u _ a => ?_)
  obtain ⟨ρ, χ, C, k, b, A, l⟩ := exists_cover u.1 a isRegion_interior fun x i => k x (u.2 i)
  have t := tests_of_areHessians k.1 A
  obtain ⟨D, n⟩ := exists_norm (isMeasureOn_of_tests R.1 (c := .hess ρ ::ₘ _) (tests_cons_iff.2 ⟨k.smooth, t⟩)) k.compact
  refine ⟨|C| * D / 2, fun ⟨(f, ε), F, s⟩ => ?_⟩
  have F x (i : x ∈ tsupport χ) : AffineAt H f x := ⟨K, b.tsupport_subset i, F⟩
  have G : SmoothOn H (f * f) (tsupport χ) := fun x i => (F x i).smoothAt.mul (F x i).smoothAt
  have n := n _ (ε ^ 2) ((testOn_self k.1).mul (continuousOn G)) fun x => by
    by_cases z : χ x = 0
    · simp [z, sq_nonneg]
    calc _ = χ x * |f x| ^ 2 := by simp [abs_of_nonneg (b.mem x).1, _root_.sq]
      _ ≤ _ := by grw [(b.mem x).2, one_mul, show |f x| ≤ ε from s x (mem_of_mem_boxes (b.tsupport_subset (subset_closure z)))]
  rw [← R.parts k G A, hess_sq R.1 ((testOn_carries k).tests_of_testOn_tsupport t) fun x i => F x (k.tsupport_subset i), abs_mul, abs_two] at n
  have l := (l _ R.1 R.nonneg (isCut_cons (smoothOn F) (isCut_squares A))).trans ((le_abs_self _).trans (abs_mul ..).le)
  simp only [Multiset.singleton_add]
  nlinarith [abs_nonneg C]

theorem Rules.mul_eq_zero (R : Rules H I) {f g ψ : X → ℝ} (t : Tests H φ {.mul f g}) (n : 0 ≤ φ) (p : IsCut H c (tsupport φ))
    (e : I φ (.sq f ::ₘ c) = 0) (u : IsTest ψ) (s : ∀ x, φ x = 0 → ψ x = 0) : I ψ (.mul f g ::ₘ c) = 0 := by
  obtain ⟨F, t⟩ := tests_singleton_iff.1 t
  obtain ⟨F, G⟩ := forall₂_and.1 F
  obtain ⟨C, l⟩ := u.bounded
  have u : TestOn (tsupport φ) ψ := ⟨u, closure_mono fun x => mt (s x)⟩
  let χ (k : ℕ) := {x | ψ x * ψ x ≤ k * φ x}.indicator ψ
  have v k : TestOn _ (χ k) := u.indicator (measurableSet_le (u.1.1.mul u.1.1) (t.1.const_mul _))
  have T {f} (F : SmoothOn H f (tsupport φ)) : Tests H φ {.sq f} := testCondition_mul (tests_zero_iff_isTest.2 t) F F
  have z k : I (χ k) (.mul f g ::ₘ c) = 0 := by
    have w := testOn_indicator t.compact
    have a := R.cauchy (c := c) ((v k).tests_of_testOn_tsupport (T F)) (w.tests_of_testOn_tsupport (T G)) fun q m x i => p q m x (union_subset (v k).2 w.2 i)
    have b := abs_apply_le (C := k) (isMeasureOn_of_tests R.1 (tests_of_isCut t (isCut_cons F p)))
      (fun ψ u z => R.nonneg u.1 z fun q m x i => isCut_cons F p q m x (u.2 i)) ((v k).mul_test (v k).1) (testOn_self t) fun x => by
      by_cases h : ψ x * ψ x ≤ k * φ x <;> simp [χ, h, mul_nonneg k.cast_nonneg (n x)]
    rw [e, mul_zero, abs_nonpos_iff] at b
    simpa [b, mul_indicator (v k).2] using a
  refine tendsto_nhds_unique ((isMeasureOn_of_tests R.1 (testCondition_mul (tests_of_isCut t p) F G)).tendsto t.compact (fun k => (v k).1.1) (fun k => (v k).2)
    (fun k x => (norm_indicator_le_norm_self ψ x).trans (l x)) fun x => tendsto_nhds_of_eventually_eq ?_) (by simp [z])
  rcases (n x).eq_or_lt' with h | h
  · simp [χ, s x h]
  · exact ((tendsto_natCast_atTop_atTop.atTop_mul_const h).eventually_ge_atTop (ψ x * ψ x)).mono fun k h => by simp [χ, h]

end QuaternionForms.Walls
