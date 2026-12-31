import Gln.GaussianModel.RationalPoints.Construction.QuadraticForms.InvariantForms
import Gln.GaussianModel.RationalPoints.Construction.QuadraticForms.Mixture

noncomputable section
namespace GaussianFoundations.Points.Construction.Mixture
open Zeros Probe
open scoped NNReal
variable {Z : Flow} {S : Spectrum Z} {E I : Type*} [AddCommGroup E] [Module ℝ E] [ShiftRightModule S E] {P P' : Mixture E}

theorem agree_iff : Agree (forms E) P P' ↔ ∀ g : Form E, P.eval g = P'.eval g := ⟨fun h g => h g g.mem, fun h f m => h ⟨f, m⟩⟩

theorem dirac_add_le (x v : E) : IsSummandOf (forms E) (dirac (x + v)) ((2 : ℝ≥0) • (dirac x + dirac v)) :=
  ⟨dirac (x - v), agree_iff.2 fun g => by simp [g.parallelogram]⟩

theorem dirac_smul (c : ℝ) (x : E) : Agree (forms E) (dirac (c • x)) (‖c‖₊ ^ 2 • dirac x) := agree_iff.2 (by simp)
theorem dirac_neg (x : E) : Agree (forms E) (dirac (-x)) (dirac x) := agree_iff.2 (by simp)
theorem dirac_rot (z : Z) (x : E) : Agree (forms E) (dirac (rot z x)) (dirac x) := agree_iff.2 (by simp)

def range (P : Mixture E) : Submodule ℝ E where
  carrier := {x | ∃ C : ℝ≥0, IsSummandOf (forms E) (dirac x) (C • P)}
  zero_mem' := ⟨0, Agree.le (agree_iff.2 (by simp))⟩
  add_mem' := fun ⟨A, a⟩ ⟨B, b⟩ => ⟨2 * (A + B), (dirac_add_le _ _).trans (by rw [mul_smul, add_smul]; exact (a.add b).smul 2)⟩
  smul_mem' c x := fun ⟨A, a⟩ => ⟨‖c‖₊ ^ 2 * A, (dirac_smul c x).le.trans (by rw [mul_smul]; exact a.smul _)⟩

theorem positive_of_span (h : span (P.support : Set E) = ⊤) : Positive (forms E) P := .of_le fun x => by
  refine span_le (U := P.range) (fun x m => ⟨(P x)⁻¹, ?_⟩) (fun z x ⟨C, l⟩ => P.range.smul_mem _ ⟨C, (dirac_rot z x).le.trans l⟩) (h.ge trivial)
  have : IsSummandOf (forms E) (P x • dirac x) P := ⟨P.erase x, fun f _ => by simp only [dirac, Finsupp.smul_single_one, Finsupp.single_add_erase]⟩
  simpa [Finsupp.mem_support_iff.1 m] using this.smul (P x)⁻¹

theorem positive_sum [Fintype I] {x : I → E} (h : span (Set.range x) = ⊤) : Positive (forms E) (∑ i, dirac (x i)) := by
  refine positive_of_span (top_unique (h.ge.trans (span_le ?_ fun z _ => shift_mem_span z)))
  rintro _ ⟨i, rfl⟩
  refine subset_span ?_
  simpa [dirac] using ⟨i, by simp⟩

variable [FiniteDimensional ℝ E] {n : Form E}

variable (E) in
theorem exists_positive : ∃ P, Positive (forms E) P :=
  ⟨_, positive_sum (top_unique ((Module.finBasis ℝ E).span_eq.ge.trans (Submodule.span_le.2 subset_span)))⟩

theorem _root_.GaussianFoundations.Points.Construction.Form.PosDef.exists_sq_le (p : n.PosDef) (ℓ : E →ₗ[ℝ] ℝ) : ∃ C : ℝ≥0, ∀ x, ℓ x ^ 2 ≤ C * n x := by
  obtain ⟨v, rfl⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := n.bil) Subspace.dual_finrank_eq.symm).1
    ((injective_iff_map_eq_zero _).2 fun x h => by_contra fun k => (p x k).ne' (by rw [← n.bil_self, h]; rfl)) ℓ
  exact ⟨⟨_, p.nonneg v⟩, fun x => n.bil_sq_le v x p.nonneg⟩

theorem Positive.uniform_le (h : Positive (forms E) P) (p : n.PosDef) : ∃ C : ℝ≥0, ∀ x, n x ≤ 1 → IsSummandOf (forms E) (dirac x) (C • P) := by
  let b := Module.finBasis ℝ E
  suffices ∀ s : Finset _, ∃ C : ℝ≥0, ∀ x, n x ≤ 1 → IsSummandOf (forms E) (dirac (∑ i ∈ s, b.repr x i • b i)) (C • P) by simpa using this .univ
  intro s
  induction s using Finset.induction with
  | empty => exact P.range.zero_mem.imp fun _ l _ _ => l
  | insert i s m ih =>
    obtain ⟨A, a⟩ := h.exists_le (dirac (b i))
    obtain ⟨B, k⟩ := p.exists_sq_le (b.coord i)
    obtain ⟨C, c⟩ := ih
    refine ⟨2 * (B * A + C), fun x u => ?_⟩
    rw [Finset.sum_insert m, mul_smul, add_smul, mul_smul]
    refine (dirac_add_le _ _).trans (.smul (.add ((dirac_smul _ _).le.trans (.trans (.of_le ?_) (a.smul B))) (c x u)) 2)
    simpa [← NNReal.coe_le_coe] using (k x).trans (mul_le_of_le_one_right B.2 u)

theorem Positive.uniform (h : Positive (forms E) P) (p : n.PosDef) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ x, n x ≤ 1 → ∃ P', Agree (forms E) P (c • dirac x + P') ∧ P'.eval n ≤ P.eval n := by
  obtain ⟨C, l⟩ := h.uniform_le p
  refine ⟨(C + 1)⁻¹, by positivity, fun x u => ?_⟩
  obtain ⟨P', a⟩ : IsSummandOf (forms E) ((C + 1)⁻¹ • dirac x) P := by simpa using ((l x u).trans (.of_le (le_self_add (b := 1)))).smul (C + 1)⁻¹
  refine ⟨P', a, ?_⟩
  rw [a n n.mem, eval_add]
  exact le_add_of_nonneg_left (eval_nonneg _ p.nonneg)

theorem Positive.uniform_bound (h : Positive (forms E) P) (p : n.PosDef) : ∃ C ≥ 0, ∀ g : Form E, (∀ x, 0 ≤ g x) → ∀ x, g x ≤ C * P.eval g * n x := by
  obtain ⟨C, l⟩ := h.uniform_le p
  refine ⟨C, C.2, fun g q x => ?_⟩
  obtain rfl | k := eq_or_ne x 0
  · simp
  simpa [p.nonneg, inv_mul_le_iff₀' (p x k)] using (l ((√(n x))⁻¹ • x) (by simp [p.nonneg, (p x k).ne'])).eval_le g.mem q

end GaussianFoundations.Points.Construction.Mixture
