import Gln.GaussianModel.Foundations.Lines.Tangent.Lift
import Gln.GaussianModel.Foundations.Lines.Tangent.Ideal

noncomputable section
namespace GaussianFoundations.Lines.Tangent
open Filter Topology Metric
open Frobenius (lift lift_le_sup lift_grading)
variable {N L : Type} [CompleteLattice L] [Legs (N × Fin 8) L] {r r' : N} {A : Line L r} {B : Line L r'} {Y 𝔟 : L}
  {a : ℕ → A.Point} {b : ℕ → B.Point} {w ε : ℝ} {S : Set (N × Fin 8)} {G : Grading L S (ℝ × ℝ)} {O : Set (ℝ × ℝ)} {γ ν : ℝ × ℝ}

def survivingMonomials (G : Grading L S (ℝ × ℝ)) (𝔟 : L) : Set (ℝ × ℝ) := {p | ∀ δ > 0, ¬G (ball p δ) ≤ 𝔟}

theorem notMem_survivingMonomials : γ ∉ survivingMonomials G 𝔟 ↔ ∃ δ > 0, G (ball γ δ) ≤ 𝔟 := by simp [survivingMonomials]

theorem survivingMonomials_subset (o : IsOpen O) (l : G O ≤ 𝔟) : survivingMonomials G 𝔟 ⊆ Oᶜ := fun p h m =>
  have ⟨δ, hδ, s⟩ := Metric.isOpen_iff.1 o p m
  h δ hδ ((G.mono s).trans l)

theorem isClosed_survivingMonomials : IsClosed (survivingMonomials G 𝔟) := ⟨Metric.isOpen_iff.2 fun _ h =>
  (notMem_survivingMonomials.1 h).imp fun _ h => ⟨h.1, Set.subset_compl_comm.1 (survivingMonomials_subset isOpen_ball h.2)⟩⟩

theorem exists_mem_survivingMonomials (h : ¬plane A B 2 3 (by decide) O ≤ 𝔟) : ∃ p ∈ survivingMonomials (plane A B 2 3) 𝔟, p ∈ O ∧ 0 < p.1 ∧ 0 < p.2 := by
  by_contra n
  refine h ((Graded.plane_mono _ _ _ (W := {p | p ∈ O ∧ 0 < p.1 ∧ 0 < p.2}) fun _ _ a b m => ⟨m, a, b⟩).trans
    (Grading.le_of_nhds _ fun p hp => ?_))
  obtain ⟨δ, hδ, l⟩ := notMem_survivingMonomials.1 fun h => n ⟨p, h, hp⟩
  exact ⟨_, nhdsWithin_le_nhds (ball_mem_nhds p hδ), l⟩

variable [Infinite A.Point] [Infinite B.Point]

theorem exists_lifted {δ : ℝ} (hY : Lies {(r, 0), (r', 1)} Y) (l : Y ≤ (A.tripod 0).deg w ⊓ (B.tripod 1).deg w)
    (ha : ∀ j, a j ≠ 0) (hb : ∀ j, b j ≠ 0) (h𝔟 : Lies {(r, 2), (r', 3)} 𝔟) (hI : ideal a b 2 3 ε ≤ 𝔟) (hδ : 0 < δ) (hε : δ ≤ ε)
    (ν₁ : δ ≤ ν.1) (ν₂ : δ ≤ ν.2) (hγ : (w, w) - γ ∈ (plane A B 0 1).terms Y) (hs : γ + ν ∈ survivingMonomials (plane A B 2 3) 𝔟) :
    ∃ Z, Z ≠ ⊥ ∧ Z ≤ (A.tripod 0).deg w ⊓ (B.tripod 1).deg w ∧ (plane A B 0 1).terms Z ⊆ (plane A B 0 1).terms Y ∧
      (∀ β, (w, w) - β ∈ (plane A B 0 1).terms Z → ¬plane A B 2 3 (by decide) (ball (β + ν) δ) ≤ 𝔟) ∧
      ∀ u v, (∀ j, Y ≤ (a j)⁻¹.step 0 (u + 2 * ε) ⊔ (b j)⁻¹.step 1 (v + 2 * ε)) → Z ≤ (A.tripod 0).m u ⊔ (B.tripod 1).m v := by
  let f := lift (A.tripod 0).1 (A.tripod 2) w (w + ν.1 - δ / 2) δ
  let g := lift (B.tripod 1).1 (B.tripod 3) w (w + ν.2 - δ / 2) δ
  have n₁ : (r, (0 : Fin 8)) ≠ (r, 2) := by legs
  have n₂ : (r', (1 : Fin 8)) ≠ (r', 3) := by legs
  obtain ⟨l₁, l₂⟩ := le_inf_iff.1 l
  have l₃ : f Y ≤ (B.tripod 1).deg w := lift_le_other n₁ l₂
  have key {U V U' V'} (h : Y ≤ U ⊔ V) (h₁ : f U ≤ U') (h₂ : g V ≤ V') (_ : Lies {(r, 0)} U) (_ : Lies {(r', 1)} V)
      (_ : Lies {(r, 0), (r, 2)} U') : g (f Y) ≤ U' ⊔ V' :=
    have h₃ : f Y ≤ f U ⊔ V := lift_le_sup h
    have h₄ : g (f Y) ≤ g V ⊔ U' := lift_le_sup (h₃.trans ((sup_comm ..).trans_le (sup_le_sup_left h₁ _)))
    h₄.trans ((sup_comm ..).trans_le (sup_le_sup_left h₂ _))
  refine ⟨span {(r, 2), (r', 3)} 𝔟 (g (f Y)), fun h => ?_, ?_, fun p h => ?_, fun β h m => ?_, fun u v h => ?_⟩
  ·
    rw [span_eq_bot] at h
    have h₁ : _ ≤ f Y ⊔ _ := inf_le_lift n₁ (a := w - γ.1) (b := γ.1 + ν.1) (by ring) l₁ (by linarith)
    have h₂ : _ ≤ g (f Y) ⊔ _ := inf_le_lift n₂ (a := w - γ.2) (b := γ.2 + ν.2) (by ring) l₃ (by linarith)
    have h₃ := inf_le_inf_right ((B.tripod 3).grading (ball (γ.2 + ν.2) (δ / 4))) h₁
    have : Lies {(r', 3)}ᶜ (f Y) := by unfold f; legs
    rw [Exact.sup_inf {(r', 3)}ᶜ] at h₃
    refine not_or_intro ((mem_terms _ _ _).1 hγ (δ / 4) (by positivity)) (hs (δ / 4) (by positivity))
      ((Exact.inf_le_sup_iff {(r, 0), (r', 1)}).1 ?_)
    rw [plane_ball, ← inf_assoc]
    exact h₃.trans (sup_le (h₂.trans (sup_le (le_sup_of_le_right h) (le_sup_of_le_left le_sup_right)))
      (inf_le_of_left_le (le_sup_of_le_left le_sup_left)))
  · exact span_le (le_sup_of_le_left (le_inf (lift_le_other n₂ lift_le_deg) lift_le_deg))
  ·
    rw [mem_terms] at h ⊢
    exact fun η hη m => h η hη (span_le (le_sup_of_le_left
      (key m (lift_grading n₁ _ measurableSet_ball.compl) (lift_grading n₂ _ measurableSet_ball.compl) (by legs) (by legs) (by legs))))
  · have h₁ : g (f Y) ≤ _ := lift_le_other n₂ (lift_le_ball n₁ (a := w - β.1) (b := β.1 + ν.1) (by ring))
    have h₂ : g (f Y) ≤ _ := lift_le_ball n₂ (a := w - β.2) (b := β.2 + ν.2) (by ring)
    refine (mem_terms _ _ _).1 h (δ / 2) (by positivity) (span_le ((le_inf h₁ h₂).trans ?_))
    rw [Exact.sup_inf {(r, 0), (r, 2)}]
    refine sup_le (inf_le_of_left_le (le_sup_of_le_left le_sup_left)) ?_
    rw [Exact.sup_inf' {(r', 1), (r', 3)}]
    exact sup_le_sup (inf_le_of_right_le le_sup_right) ((plane_ball ..).ge.trans m)
  ·
    refine span_le (le_trans ?_ (sup_le_sup_left hI _))
    rw [ideal, Exact.sup_iInf {(r, 2), (r', 3)}]
    exact le_iInf fun j => (key (h j) (lift_inv (ha j) (by decide) hδ hε) (lift_inv (hb j) (by decide) hδ hε)
      (by legs) (by legs) (by legs)).trans (sup_sup_sup_comm ..).le

namespace Curve
variable (C : Curve A B)

abbrev terms : Set (ℝ × ℝ) := (plane A B 0 1).terms C.Y

omit [Infinite A.Point] [Infinite B.Point] in
theorem isCompact : IsCompact C.terms := Graded.isCompact_terms _ _ _ (le_inf_iff.1 C.le_deg).1 (le_inf_iff.1 C.le_deg).2

def Deep (ε : ℝ) (O : Set (ℝ × ℝ)) : Prop := ∃ Z, Lies {(r, 0), (r', 1)} Z ∧ Z ≠ ⊥ ∧ (plane A B 0 1).terms Z ⊆ C.terms ∩ O ∧
  ∀ u v, C.Y ≤ (A.tripod 0).x (u + 2 * ε) ⊔ (B.tripod 1).x (v + 2 * ε) → Z ≤ (A.tripod 0).m u ⊔ (B.tripod 1).m v

theorem deep (h𝔟 : Lies {(r, 2), (r', 3)} 𝔟) (hε : 0 < ε) (hI : ideal C.a C.b 2 3 ε ≤ 𝔟) (ν₁ : 0 < ν.1) (ν₂ : 0 < ν.2) (hγ : γ ∈ C.terms)
    (hs : γ + ν ∈ survivingMonomials (plane A B 2 3) 𝔟) (o : IsOpen O) (hO : ∀ β ∈ C.terms, β + ν ∈ survivingMonomials (plane A B 2 3) 𝔟 → β ∈ O) :
    C.Deep ε O := by
  have ev : ∀ᶠ δ in 𝓝 0, ∀ β ∈ C.terms \ O, plane A B 2 3 (by decide) (ball (β + ν) δ) ≤ 𝔟 := by
    refine (C.isCompact.diff o).eventually_forall_of_forall_eventually fun β hβ => ?_
    obtain ⟨ρ, hρ, l⟩ := notMem_survivingMonomials.1 (mt (hO β hβ.1) hβ.2)
    have : ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (0, β), z.1 + dist (z.2 + ν) (β + ν) < ρ :=
      ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa)
    exact this.mono fun z h => (Grading.mono _ (ball_subset_ball' h.le)).trans l
  obtain ⟨δ, hδ, dead, δε, δ₁, δ₂⟩ := (ev.and ((eventually_le_nhds hε).and ((eventually_le_nhds ν₁).and (eventually_le_nhds ν₂)))).exists_gt
  obtain ⟨Y, hY, l, tY, zY⟩ := exists_reverse C.le_deg
  obtain ⟨W, ne, l, sub, few, zW⟩ := exists_lifted hY l C.a_ne C.b_ne h𝔟 hI hδ δε δ₁ δ₂ ((tY _).2 (by rwa [sub_sub_cancel])) hs
  obtain ⟨Z, hZ, -, tZ, zZ⟩ := exists_reverse l
  refine ⟨Z, hZ, ?_, fun β h => ?_, fun u v h => ?_⟩
  · obtain ⟨p, hp⟩ := (plane A B 0 1).terms_nonempty.2 ne
    exact (plane A B 0 1).terms_nonempty.1 ⟨(C.w, C.w) - p, (tZ _).2 (by rwa [sub_sub_cancel])⟩
  · rw [tZ] at h
    have m : β ∈ C.terms := by simpa only [sub_sub_cancel] using (tY _).1 (sub h)
    exact ⟨m, by_contra fun n => few β h (dead β ⟨m, n⟩)⟩
  · have := zZ one_ne_zero one_ne_zero (zW u v fun j => zY (C.a_ne j) (C.b_ne j) (C.general h j))
    rwa [inv_one, inv_one] at this

end Curve
end GaussianFoundations.Lines.Tangent
