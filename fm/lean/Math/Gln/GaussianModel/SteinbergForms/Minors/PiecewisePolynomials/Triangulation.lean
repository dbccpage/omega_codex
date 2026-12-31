import Gln.GaussianModel.SteinbergForms.Minors.PiecewisePolynomials.PiecewiseLinear

noncomputable section
namespace SteinbergForms.Minors
open Finset Filter
open SteinbergRankThree.Picard.Minors (Conical Fan)

variable {J T α : Type} [Fintype T] [Fintype α] {f g : Pos J T → ℝ} {p q r : Pos J T}

theorem Pos.mix_val (c : Simplex α) (p : α → Pos J T) (j k) : mix c p j k = ∑ a, c a * p a j k := rfl

variable (J T) in
structure Mesh where
  V : Type
  [fintype : Fintype V]
  pt : V → Pos J T
  hat : Pos J T → Simplex V
  isPiecewiseLinear₂ (v) : IsPiecewiseLinear₃ (coords J T) fun p => hat p v
  mix_hat (p : Pos J T) : Pos.mix (hat p) pt = p
  fills (p : Pos J T) (c : Simplex V) : (∀ v, hat p v = 0 → c v = 0) → hat (Pos.mix c pt) = c

attribute [instance] Mesh.fintype

namespace Mesh
variable (M : Mesh J T)

def linear : Submodule ℝ (Pos J T → ℝ) where
  carrier := {f | ∀ p, f p = ∑ v, M.hat p v * f (M.pt v)}
  zero_mem' := by simp
  add_mem' a b p := by simp [mul_add, sum_add_distrib, ← a p, ← b p]
  smul_mem' c _ a p := by simp [mul_left_comm _ c, ← mul_sum, ← a p]

def Near (p q : Pos J T) : Prop := ∀ v, M.hat p v = 0 → M.hat q v = 0

theorem one_mem : 1 ∈ M.linear := fun _ => by simp

theorem coord_mem (j k) : (fun p : Pos J T => (p j k : ℝ)) ∈ M.linear := fun p => by
  have := congr($(M.mix_hat p) j k).symm
  beta_reduce; exact_mod_cast this.trans (Pos.mix_val ..)

variable {M} {v : M.V}

theorem Near.rfl : M.Near p p := fun _ => id

theorem Near.trans (a : M.Near p q) (b : M.Near q r) : M.Near p r := fun v h => b v (a v h)

theorem hat_pt [DecidableEq M.V] (n : M.hat p v ≠ 0) : M.hat (M.pt v) = .vertex v := by
  rw [← M.fills p (.vertex v) (by aesop)]; congr; ext; simp [Pos.mix_val]

theorem near_pt (n : M.hat p v ≠ 0) : M.Near p (M.pt v) := by classical rw [Near, hat_pt n]; aesop

theorem hat_mem (v) : (fun p => (M.hat p v : ℝ)) ∈ M.linear := fun p => by
  classical
  refine (Fintype.sum_ite_eq v fun v => (M.hat p v : ℝ)).symm.trans (sum_congr rfl fun w _ => ?_)
  by_cases n : M.hat p w = 0
  · simp [n]
  · simp [hat_pt n, apply_ite (Rat.cast (K := ℝ))]

theorem hat_mul_le (p : Pos J T) (v j k) : M.hat p v * M.pt v j k ≤ p j k := by
  conv_rhs => rw [← M.mix_hat p, Pos.mix_val]
  exact single_le_sum (f := fun v => M.hat p v * M.pt v j k) (fun _ _ => mul_nonneg (by simp) (by simp)) (mem_univ v)

theorem face_pt (n : M.hat p v ≠ 0) : (M.pt v).face ⊆ p.face := fun s h e =>
  mul_ne_zero n h (le_antisymm (e ▸ hat_mul_le ..) (mul_nonneg (by simp) (by simp)))

theorem hat_mix {q : α → Pos J T} (h : ∀ a, M.Near p (q a)) (c) : M.hat (.mix c q) = c.mix fun a => M.hat (q a) := by
  rw [← M.fills p (c.mix _) fun v e => by simp [h _ v e]]
  congr 1; ext j k
  conv_lhs => rw [← funext fun a => M.mix_hat (q a)]
  simp only [Pos.mix_val, Simplex.mix_val, mul_sum, sum_mul, mul_assoc]; exact sum_comm

theorem near_mix {q : α → Pos J T} (h : ∀ a, M.Near p (q a)) (c) : M.Near p (.mix c q) := fun v e => by simp [hat_mix h, h _ v e]

theorem linear_mix (l : f ∈ M.linear) {q : α → Pos J T} (h : ∀ a, M.Near p (q a)) (c) : f (.mix c q) = ∑ a, c a * f (q a) := by
  rw [l, hat_mix h]; simp only [l (q _), Simplex.mix_val, Rat.cast_sum, Rat.cast_mul, mul_sum, sum_mul, mul_assoc]; exact sum_comm

end Mesh

def Pos.cone (p : Pos J T) (s : Option (J × T)) : ℚ := s.elim 1 fun s => p s.1 s.2

theorem piecewiseLinear_iff_exists_conical : IsPiecewiseLinear₃ (coords J T) f ↔ ∃ g, Conical g ∧ ∀ p, f p = g p.cone := by
  refine ⟨fun h => ?_, fun ⟨g, h, e⟩ => IsPiecewiseLinear₃.congr ?_ fun p => (e p).symm⟩
  · induction h with
    | one => exact ⟨_, .coord none, by simp [Pos.cone]⟩
    | of_mem h => obtain ⟨s, rfl⟩ := h; exact ⟨_, .coord (some s), fun _ => rfl⟩
    | smul c _ h => obtain ⟨_, h, e⟩ := h; exact ⟨_, h.smul c, by simp [e]⟩
    | add _ _ h k => obtain ⟨_, h, e⟩ := h; obtain ⟨_, k, f⟩ := k; exact ⟨_, h.add k, by simp [e, f]⟩
    | sup _ _ h k => obtain ⟨_, h, e⟩ := h; obtain ⟨_, k, f⟩ := k; exact ⟨_, h.sup k, by simp [e, f]⟩
  clear e
  induction h with
  | zero => exact .const 0
  | coord s => cases s; exacts [.const 1, .coord ..]
  | smul c _ h => simpa using h.smul c
  | add _ _ h k => simpa using h.add k
  | sup _ _ h k => simpa using h.sup k

variable (J T) in
def fineTriangulations : Filter (Mesh J T) := ⨅ f : {f // IsPiecewiseLinear₃ (coords J T) f}, 𝓟 {M | f.1 ∈ M.linear}

theorem IsPiecewiseLinear₃.linear (h : IsPiecewiseLinear₃ (coords J T) f) : ∀ᶠ M in fineTriangulations J T, f ∈ M.linear := mem_iInf_of_mem ⟨f, h⟩ (mem_principal_self _)

instance [Finite J] : (fineTriangulations J T).NeBot := by
  classical
  have := Fintype.ofFinite J
  refine (hasBasis_iInf_principal_finite _).neBot_iff.2 fun {F} n => ?_
  choose g con e using fun f : {f // IsPiecewiseLinear₃ (coords J T) f} => piecewiseLinear_iff_exists_conical.1 f.2
  let K := {a : Option (J × T) → ℚ | ∑ s, a s = 1 + Fintype.card J}
  let d (j) (a : Option (J × T) → ℚ) := |∑ k, a (some (j, k)) + -a none|
  obtain ⟨U⟩ := Fan.nonempty (K := K) (N := 1 + Fintype.card J) (by positivity) fun s => Fintype.sum_pi_single' ..
  obtain ⟨U, l⟩ := U.exists_forall_linear (fun a (x : _ = _) b (y : _ = _) s t _ _ e => by
    simp only [K, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, sum_add_distrib, ← smul_sum, x, y, ← add_smul, e, one_smul])
    ((n.image g).union (Set.finite_range d)) (by
      rintro _ (⟨f, -, rfl⟩ | ⟨j, rfl⟩)
      · exact con f
      · have := (Conical.sum univ fun k : T => .coord (some (j, k))).add (Conical.coord none).neg
        exact this.sup this.neg)
  have pos (p : Pos J T) : 0 ≤ p.cone := by rintro (_ | _) <;> simp [Pos.cone]
  let V := (U.finite.subset (t := {a | ∃ p : Pos J T, U.hat p.cone a ≠ 0}) fun _ ⟨_, h⟩ => ⟨_, h⟩).toFinset
  have mem {a} : a ∈ V ↔ ∃ p : Pos J T, U.hat p.cone a ≠ 0 := Set.Finite.mem_toFinset _
  choose pt cone using fun a : V => show ∃ p : Pos J T, p.cone = a.1 by
    obtain ⟨p, n⟩ := mem.1 a.2
    have k (j) : ∑ k, a.1 (some (j, k)) = a.1 none :=
      add_neg_eq_zero.1 (abs_eq_zero.1 ((l (d j) (.inr ⟨j, rfl⟩)).eq_zero (fun _ _ => abs_nonneg _) (pos p) n (by simp [d, Pos.cone])))
    have one : a.1 none = 1 := mul_left_cancel₀ (a := 1 + (Fintype.card J : ℚ)) (by positivity) <| by
      simpa [K, Fintype.sum_prod_type, k, add_mul] using (U.mem n).1
    exact ⟨fun j => ⟨_, fun _ => (U.mem n).2 _, (k j).trans one⟩, funext (Option.rec one.symm fun _ => rfl)⟩
  have sum {g} (h : U.Linear g) (p : Pos J T) : ∑ a : V, U.hat p.cone a * g (pt a).cone = g p.cone := by
    simp only [cone, U.linear_iff.1 h _ (pos p), sum_coe_sort V fun a => U.hat p.cone a * g a]
    exact (sum_subset (fun a m => mem.2 ⟨p, by simpa using m⟩) (by simp +contextual)).symm
  refine ⟨⟨V, pt, fun p => ⟨fun a => U.hat p.cone a, fun _ => U.nonneg (pos p) _, by simpa [Pos.cone] using sum (U.linear_coord none) p⟩,
    fun a => piecewiseLinear_iff_exists_conical.2 ⟨_, U.conical a, fun _ => rfl⟩, fun p => by ext j k; exact sum (U.linear_coord (some (j, k))) p, fun p c h => ?_⟩,
    Set.mem_iInter₂.2 fun f m p => by simp only [e]; exact_mod_cast (sum (l _ (.inl ⟨f, m, rfl⟩)) p).symm⟩
  have k (a : V) : (∑ b : V, Finsupp.single b.1 (c b)) a = c a := by simp [Finsupp.single_apply]
  have := U.fills (c := ∑ b : V, .single b.1 (c b)) (pos p) fun a => by
    by_cases m : a ∈ V
    · rw [k ⟨a, m⟩]; exact ⟨c.nonneg _, h ⟨a, m⟩⟩
    · simp [fun b : V => ne_of_mem_of_not_mem b.2 m]
  ext a
  rw [← k, ← this]; dsimp only; congr 2
  simp only [map_sum, Finsupp.linearCombination_single, id, ← cone]
  ext (_ | s) <;> simp [Pos.cone, Pos.mix_val, -univ_eq_attach]

end SteinbergForms.Minors
