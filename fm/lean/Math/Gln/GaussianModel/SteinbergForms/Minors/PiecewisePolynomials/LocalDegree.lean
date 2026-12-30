import Gln.GaussianModel.SteinbergForms.Minors.PiecewisePolynomials.RyserFormula
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.Continuity

noncomputable section
namespace SteinbergForms.Minors
open Finset Filter Topology

variable {J T α E F D : Type} [Fintype T] [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] [AddCommGroup D] [Module ℝ D]
  {M : Mesh J T} {a b : ℤ} {φ : Pos J T → ℝ} {p q : Pos J T} {f : Pos J T → E}

variable (J T) in
def affine : Submodule ℝ (Pos J T → ℝ) := .span ℝ (.range fun (s : Option (J × T)) p => p.cone s)

theorem affine_le (M : Mesh J T) : affine J T ≤ M.linear := Submodule.span_le.2 <| by
  rintro _ ⟨_ | s, rfl⟩
  exacts [by simpa [Pos.cone] using! M.one_mem, M.coord_mem _ _]

theorem affine_mix [Fintype α] (h : φ ∈ affine J T) (q : α → Pos J T) (c) : φ (.mix c q) = ∑ a, c a * φ (q a) := by
  induction h using Submodule.span_induction with
  | mem _ h => obtain ⟨_ | s, rfl⟩ := h <;> simp [Pos.cone, Pos.mix_val]
  | zero => simp
  | add _ _ _ _ a b => simp [mul_add, sum_add_distrib, a, b]
  | smul c _ _ a => simp [mul_left_comm _ c, ← mul_sum, a]

def Pos.seg (p q : Pos J T) (t : Set.Icc (0 : ℚ) 1) : Pos J T := .mix ⟨![1 - t, t], by simp [t.2.1, t.2.2], by simp⟩ ![p, q]

@[simp] theorem Pos.seg_val (t j k) : p.seg q t j k = p j k + t * (q j k - p j k) := by simp [seg, mix_val]; ring

theorem IsPiecewiseLinear₃.lipschitz (h : IsPiecewiseLinear₃ (coords J T) φ) (p q : Pos J T) : ∃ C ≥ 0, ∀ s t, |φ (p.seg q s) - φ (p.seg q t)| ≤ C * |(s.1 - t.1 : ℝ)| := by
  induction h with
  | one => exact ⟨0, by simp⟩
  | of_mem h =>
    obtain ⟨⟨j, k⟩, rfl⟩ := h
    exact ⟨|q j k - p j k|, abs_nonneg _, fun s t => le_of_eq (by rw [← abs_mul]; congr 1; simp; ring)⟩
  | smul c _ h => obtain ⟨C, _, h⟩ := h; exact ⟨|(c : ℝ)| * C, by positivity, fun s t => by grw [← mul_sub, abs_mul, h, mul_assoc]⟩
  | add _ _ h k =>
    obtain ⟨C, _, h⟩ := h; obtain ⟨D, _, k⟩ := k
    exact ⟨C + D, by positivity, fun s t => by grw [add_sub_add_comm, abs_add_le, h, k, add_mul]⟩
  | sup _ _ h k =>
    obtain ⟨C, _, h⟩ := h; obtain ⟨D, _, k⟩ := k
    exact ⟨C ⊔ D, by positivity, fun s t => by grw [abs_max_sub_max_le_max, h, k, max_mul_of_nonneg _ _ (abs_nonneg _)]⟩

namespace Mesh

theorem tendsto_seg (h : φ ∈ M.linear) (p q : Pos J T) {l : Filter α} {s t : α → Set.Icc (0 : ℚ) 1}
    (k : Tendsto (fun x => ((s x).1 - (t x).1 : ℝ)) l (𝓝 0)) : Tendsto (fun x => φ (p.seg q (s x)) - φ (p.seg q (t x))) l (𝓝 0) := by
  choose C _ c using fun v => (M.isPiecewiseLinear₂ v).lipschitz p q
  simpa [sub_mul, ← h (p.seg q _)] using tendsto_finsetSum univ fun v _ =>
    (squeeze_zero_norm (fun x => c v (s x) (t x)) (by simpa using k.abs.const_mul (C v))).mul_const (φ (M.pt v))

theorem eq_of_near (h : ∀ p q, M.Near p q → f q = f p) (p q) : f q = f p := by
  let t (n i : ℕ) : Set.Icc (0 : ℚ) 1 := Set.projIcc 0 1 zero_le_one (i / n)
  have d : Tendsto (fun x : ℕ × ℕ => ((t x.1 x.2).1 - (t x.1 (x.2 + 1)).1 : ℝ)) (atTop.comap Prod.fst) (𝓝 0) := by
    refine squeeze_zero_norm (fun x => ?_) (tendsto_one_div_atTop_nhds_zero_nat.comp tendsto_comap)
    have : |(t x.1 x.2).1 - (t x.1 (x.2 + 1)).1| ≤ 1 / x.1 := (Set.abs_projIcc_sub_projIcc _).trans (by simp [← sub_div, abs_div])
    simpa using (Rat.cast_le (K := ℝ)).2 this
  have : Nonempty M.V := (M.hat p).exists_ne_zero.nonempty
  obtain ⟨n, k, z⟩ := ((eventually_comap.1 (eventually_all.2 fun v : M.V => (tendsto_seg (hat_mem v) p q d).eventually_lt_const
    (u := (Fintype.card M.V : ℝ)⁻¹) (by simp [Fintype.card_pos]))).and (eventually_ne_atTop 0)).exists
  have e (i) : f (p.seg q (t n i)) = f p := by
    induction i with
    | zero => congr; ext; simp [t]
    | succ i e =>
      obtain ⟨v, -, l⟩ := exists_le_of_sum_le univ_nonempty (f := fun _ => (Fintype.card M.V : ℝ)⁻¹) (g := fun v => M.hat (p.seg q (t n i)) v) (by simp)
      refine (h _ (M.pt v) (near_pt fun z => ?_)).symm.trans ((h _ _ (near_pt fun z => ?_)).trans e)
      · exact l.not_gt (by simpa [z] using k (n, i) rfl v)
      · simp [z] at l
  rw [← e n]; congr; ext; simp [t, z]

variable (M E) in
def polyAt (p : Pos J T) (a : ℤ) : Submodule ℝ (Pos J T → E) where
  carrier := {f | ∃ g ∈ M.poly E a, ∀ q, M.Near p q → f q = g q}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨_, a, e⟩ ⟨_, b, f⟩ => ⟨_, add_mem a b, by simp +contextual [e, f]⟩
  smul_mem' c _ := fun ⟨_, a, e⟩ => ⟨_, Submodule.smul_mem _ c a, by simp +contextual [e]⟩

theorem poly_le (h : f ∈ M.poly E a) : f ∈ M.polyAt E p a := ⟨f, h, by simp⟩

theorem polyAt_mono (h : f ∈ M.polyAt E p a) (l : a ≤ b := by omega) : f ∈ M.polyAt E p b := h.imp fun _ => .imp_left (poly_mono · l)

theorem polyAt_map₂ (B : E →ₗ[ℝ] F →ₗ[ℝ] D) {g} : f ∈ M.polyAt E p a → g ∈ M.polyAt F p b → (fun p => B (f p) (g p)) ∈ M.polyAt D p (a + b) :=
  fun ⟨_, a, e⟩ ⟨_, b, f⟩ => ⟨_, map₂_mem B a b, by simp +contextual [e, f]⟩

theorem poly_of_local (h : ∀ p, f ∈ M.polyAt E p a) : f ∈ M.poly E a := by
  choose g m e using h
  obtain l | rfl | l := lt_trichotomy a 0
  · convert zero_mem (M.poly E a); ext p; rw [e p p .rfl, eq_zero (m p)]
  · obtain _ | ⟨⟨p⟩⟩ := isEmpty_or_nonempty (Pos J T)
    · exact Subsingleton.elim 0 f ▸ zero_mem _
    convert const_mem (f p) using 2
    exact eq_of_near (M := M) (fun p q n => by rw [e p q n, e p p .rfl, eq_const (m p) le_rfl]) ..
  obtain ⟨k, rfl⟩ := Int.eq_succ_of_zero_lt l
  convert! sum_monomial_mem (k := k + 1) fun x => ryserPolarForm (M.pt ∘ x) f using 2 with p
  rw [sum_ryserPolarForm_congr (e p), sum_ryserPolarForm (m p), e p p .rfl]

variable (M) in
def Generic (p : Pos J T) (φ : Pos J T → ℝ) : Prop := (∃ n : ℤ, n = φ p) → ∀ q, M.Near p q ∨ φ ∈ affine J T → φ q = φ p

theorem exists_generic {Φ : Set (Pos J T → ℝ)} (n : Φ.Finite) (l : Φ ⊆ M.linear) (o : Pos J T) : ∃ p, M.Near p o ∧ ∀ φ ∈ Φ, M.Generic p φ := by
  obtain ⟨p, near, h⟩ := (measure fun p => {φ ∈ Φ | ∃ n : ℤ, n = φ p}.ncard).wf.has_min {p | M.Near p o} ⟨o, Near.rfl⟩
  refine ⟨p, near, fun φ m i q c => ?_⟩
  let t (n : ℕ) : Set.Icc (0 : ℚ) 1 := ⟨(n + 1)⁻¹, by positivity, inv_le_one_of_one_le₀ (by simp)⟩
  have k {φ} (l : φ ∈ M.linear) : Tendsto (fun n => φ (p.seg q (t n))) atTop (𝓝 (φ p)) := by
    rw [← tendsto_sub_nhds_zero_iff]
    convert tendsto_seg l p q (s := t) (t := fun _ => 0) (by simpa [t] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) using 4
    ext; simp
  obtain ⟨j, a, b, d⟩ := ((eventually_all.2 fun v => eventually_imp_distrib_left.2 fun z : M.hat p v ≠ 0 =>
    (k (hat_mem v)).eventually_ne (Rat.cast_ne_zero.2 z)).and <| (n.eventually_all.2 fun φ m => eventually_imp_distrib_left.2 <|
    fun z => (k (l m)).eventually_mem (Int.isClosedEmbedding_coe_real.isClosed_range.isOpen_compl.mem_nhds z)).and
    (Metric.tendsto_nhds.1 (k (l m)) 1 one_pos)).exists
  have e : φ (p.seg q (t j)) = φ p := by
    obtain ⟨-, u, e⟩ := (Set.eq_of_subset_of_ncard_le (by exact fun φ h => ⟨h.1, not_imp_not.1 (b φ h.1) h.2⟩)
      (not_lt.1 (h (p.seg q (t j)) (Near.trans (fun v z => not_imp_not.1 (a v) (by simp [z])) near))) (n.sep _)).ge ⟨m, i⟩
    obtain ⟨v, f⟩ := i
    rw [← e, ← f] at d ⊢
    exact mod_cast sub_eq_zero.1 (Int.abs_lt_one_iff.1 (mod_cast (Real.dist_eq ..).symm.trans_lt d))
  rw [Pos.seg, c.elim (fun c => linear_mix (l m) (q := ![p, q]) (p := p) (by simpa [Near.rfl]) _) (affine_mix · _ _)] at e
  exact mul_left_cancel₀ (a := ((t j).1 : ℝ)) (by simp only [t]; positivity) (by simp at e; linarith)

end Mesh
end SteinbergForms.Minors
