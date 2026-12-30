import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.SlopeBound.GenericConditions
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.SlopeBound.LineMultipleSplitting
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.IncrementAndSpread
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.IntegerLineCone
noncomputable section
namespace SteinbergRankThree.Isogeny.Sheaf.Bound
open GaussianFoundations Lin.Sub Filter Topology Code
open scoped UpperHalfPlane
variable {K : Lin} [Ranked K] [Scalars K] {ν ι α : Type} [Fintype ν] [Fintype ι] [Fintype α] {τ : Bool → ℍ}
  {V : ι → Twist τ ν} {A B : Subsheaf K ν ι} {f : Bool} {s w : ν → ℤ} {n : ℤ} {ε : ℝ}

theorem line_nonneg (f) (s : ν → ℝ) : (Cls.line f s).Nonneg := fun e => by
  obtain rfl | n := eq_or_ne e f
  · simpa [Cls.line] using Matrix.posSemidef_vecMulVec_self_star s
  · simpa [Cls.line, n] using .zero

theorem dim_add_exc_value_le {P Q : FunctionSpace K ℂ ι} {t X} (p : IsSpace P) (q : IsSpace Q) (l : Q ≤ P) (m : Q ≤ through t X) : dim Q + exc (value P t) X ≤ dim P := by
  rw [← p.dim_through (fun _ : Unit => t) fun _ => X]
  refine add_le_add (q.dim_mono (p.inf_through ..) (le_inf l (le_iInf fun _ => m))) ((excess_mono₃ (fun v h => ?_) ?_).trans (excess_map_le₃ (.pull ((), ·)) ..))
  · obtain ⟨φ, k, rfl⟩ := p.mem_value.1 h
    exact Lin.Sub.mem_map.2 ⟨_, p.mem_values.2 ⟨φ, k, rfl⟩, by simp⟩
  · exact Lin.Sub.map_le_iff.2 fun v h => by simpa using mem_pi.1 h ()

variable [Complete K]

theorem near_le_gain (a : Algebraic V A) (b : Algebraic V B) (l : A ≤ B) (f s u) (p : 0 < ε) : ∃ δ > 0, ∀ S, Algebraic V S → A ≤ S → exc S B ≤ δ →
    degree V S f s - degree V A f s - u * (rk S - rk A) ≤ gain V A B (.line f fun i => s i) u + ε := by
  have z := line_nonneg f fun i => s i
  obtain ⟨δ, q, h⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 ((b.semicontinuous_line f s (half_pos p)).and
    (((continuous_rk.tendsto B).const_mul u).eventually (le_mem_nhds (sub_lt_self _ (half_pos p)))))
  refine ⟨δ, q, fun S c m e => ?_⟩
  obtain ⟨h₁, h₂⟩ := h (x := S ⊔ B) (by rwa [Metric.mem_closedBall', dist_of_le le_sup_right])
  have h₃ := le_gain (A := A) z ⟨c.inf b, le_inf m l, inf_le_right⟩ u
  rw [← against_apply, map_sub, against_apply, against_apply] at h₃
  rw [c.degree_eq, a.degree_eq]
  linarith [h₁ (c.sup b), c.super b z, congrArg (u * ·) (rk_sup_add_inf S B)]

theorem dim_le_primitive (a : Algebraic V A) (b : Algebraic V B) (l : A ≤ B) (hw : w ⬝ᵥ s = -1) (hn : ∀ i, 0 < (V i).deg f s + n) (c : ℂ) {y : α → ℂ}
    (ap : Apart (τ f) y) (hy : ∀ j, Pulls V A (slide f s (w, y j))) (p : 0 < ε) : ∀ᶠ x in generic (Point ν),
      (∀ j, Good V A (x + ray f s (eval f (w, y j) x))) →
      dim (sectionsInSubAtPoints V A B f s x n (eval f (-n • w, c) x) fun j => eval f (w, y j) x) ≤
        dim (sections V A f s x n (eval f (-n • w, c) x)) + gain V A B (.line f fun i => s i) (Fintype.card α - n - 1) + ε := by
  obtain ⟨δ, q, near⟩ := near_le_gain a b l f s (Fintype.card α - n - 1) (half_pos p)
  obtain ⟨m, h⟩ := dim_through_le V B f s n q
  obtain ⟨z, hz, few⟩ := ((eventually_all.2 fun j : Fin m => (tendsto_generic (φ := fun z : Fin m → ℂ => z j) (by fun_prop)
    (Function.surjective_eval j)).eventually ((pulls_slide b f s w).and (eventually_slide (good b) f s w 0))).and (generic_curry ((tendsto_generic
      (φ := fun z : (Fin m → ℂ) × Point ν => (z.2, fun j => eval f (w, z.1 j) z.2)) (by simp only [eval]; fun_prop)
      fun z => ⟨(fun j => z.2 j - eval f (w, 0) z.1, z.1), by simp [eval]⟩).eventually h))).exists
  simp only [forall_and, add_zero, ← eventually_all] at hz
  let U : α ⊕ Fin m → Subsheaf K ν ι := Sum.elim (fun _ => A) fun _ => B
  let P x := sections V (⊤ : Subsheaf K ν ι) f s x n (eval f (-n • w, c) x) ⊓
    ⨅ j, through (eval f (w, Sum.elim y z j) x) ((U j).at (x + ray f s (eval f (w, Sum.elim y z j) x)))
  have sp x : IsSpace (P x) := isSpace_sections.inf_through ..
  obtain ⟨S, hS, e⟩ : ∃ S : Subsheaf K ν ι, Algebraic V S ∧ ∀ᶠ x in generic (Point ν), S.at x = value (P x) 0 :=
    exists_value hn _ (fun j => (w, Sum.elim y z j)) U (Sum.forall.2 ⟨hy, hz.1⟩)
  have shift x t φ (h : φ ∈ P x) : (fun u => φ (u + t)) ∈ P (x + ray f s t) := by
    refine Submodule.mem_inf.2 ⟨?_, (Submodule.mem_iInf _).2 fun j => ?_⟩
    · convert shift_mem_sections h.1 t using 2
      simp only [eval_ray, rate, ite_true, smul_dotProduct, hw]; simp [add_comm]
    · simpa [eval_ray, rate, hw, ray_plus] using (Submodule.mem_iInf _).1 h.2 j
  have val x t : value (P (x + ray f s t)) 0 = value (P x) t := by
    ext v; simp only [(sp _).mem_value]; constructor <;> rintro ⟨φ, h, rfl⟩
    · have := shift _ (-t) _ h
      rw [ray_plus, show x + ray f s (t + -t) = x by simp [ray]; rfl] at this
      exact ⟨_, this, by simp⟩
    · exact ⟨_, shift _ t _ h, by simp⟩
  have small : exc S B ≤ δ := by
    refine (eventually_const (f := generic (Point ν))).1 ?_
    filter_upwards [eventually_excess_at_eq S B, e, few, good b, sections_le V (le_top (a := B)), hz.2] with x h₁ h₂ h₃ h₄ h₅ h₆
    have := dim_add_exc_value_le (P := sectionsInSubAtPoints V B ⊤ f s x n (eval f (-n • w, c) x) fun j => eval f (w, z j) x) isSpace_held_sections isSpace_sections
      (fun φ h => mem_held_iff.2 ⟨h₅ _ _ _ _ h, fun j => (h₆ j).mem_at h⟩) (h₄.mem f s x 0 _ _ (by simp [ray]; rfl))
    have k : value (P x) 0 ≤ value (sectionsInSubAtPoints V B ⊤ f s x n (eval f (-n • w, c) x) fun j => eval f (w, z j) x) 0 := fun v h => by
      obtain ⟨φ, k, rfl⟩ := (sp x).mem_value.1 h
      exact isSpace_held_sections.mem_value.2 ⟨φ, mem_held_iff.2 ⟨k.1, fun j => (Submodule.mem_iInf _).1 k.2 (.inr j)⟩, rfl⟩
    grw [← h₁, h₂, k]
    exact le_of_add_le_add_left (this.trans (h₃ _))
  replace near := near (S ⊔ A) (hS.sup a) le_sup_right (by linarith [excess_sup_le₂ S A B, excess_eq_zero₂.2 l])
  filter_upwards [dim_le_of_generates (α := α) (hS.sup a) a le_sup_right f s (half_pos p), sections_le V (le_top (a := B)),
    generic_along (ray_differentiable f s) (e.and (at_sup S A)), hz.2] with x h top e h₆ g
  replace e : ∀ᶠ t in generic ℂ, (S ⊔ A).at (x + ray f s t) = value (P x) t ⊔ A.at (x + ray f s t) := e.mono fun t e => by rw [e.2, e.1, val]
  have l₁ : (sectionsInSubAtPoints V A B f s x n (eval f (-n • w, c) x) fun j => eval f (w, y j) x) ≤ P x := fun φ h =>
    ⟨top _ _ _ _ h.1, (Submodule.mem_iInf _).2 (Sum.forall.2 ⟨(mem_held_iff.1 h).2, fun j => (h₆ j).mem_at h.1⟩)⟩
  have l₂ : P x ≤ sectionsInSubAtPoints V A (S ⊔ A) f s x n (eval f (-n • w, c) x) fun j => eval f (w, y j) x :=
    le_inf ((le_sections_iff (sp x)).2 ⟨((le_sections_iff (sp x)).1 inf_le_left).1, e.mono fun t e φ h => by
      rw [e]; exact le_sup_left (a := value (P x) t) ((sp x).mem_value.2 ⟨φ, h, rfl⟩)⟩) (le_iInf fun j => inf_le_right.trans (iInf_le_of_le (.inl j) le_rfl))
  have := h n (eval f (-n • w, c) x) (fun j => eval f (w, y j) x) (fun i j n => by simpa [eval] using ap n) g (e.mono fun t e =>
    e.trans_le (sup_le_sup_right (fun v h => by
      obtain ⟨φ, k, rfl⟩ := (sp x).mem_value.1 h
      exact isSpace_held_sections.mem_value.2 ⟨φ, l₂ k, rfl⟩) _))
  linarith [isSpace_held_sections.dim_mono isSpace_held_sections (l₁.trans l₂)]
