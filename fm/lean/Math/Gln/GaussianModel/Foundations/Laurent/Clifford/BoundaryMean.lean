import Mathlib

namespace GaussianFoundations.Laurent.Clifford
variable {Ω V W X : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W] [NormedAddCommGroup X]

variable (Ω) in
structure Solid where
  set : Submodule ℝ (Ω → ℝ)
  mem {f g : Ω → ℝ} : g ∈ set → (∀ x, 0 ≤ f x) → (∀ x, f x ≤ g x) → f ∈ set

def Solid.NormSqMem (S : Solid Ω) (f : Ω → V) : Prop := (fun x => ‖f x‖ ^ 2) ∈ S.set

namespace Solid.NormSqMem
variable {S : Solid Ω} {f g : Ω → V}

theorem of_le (h : S.NormSqMem f) {g : Ω → W} (C : ℝ) (l : ∀ x, ‖g x‖ ≤ C * ‖f x‖) : S.NormSqMem g :=
  S.mem (S.set.smul_mem (C ^ 2) h) (fun _ => sq_nonneg _) fun x => (pow_le_pow_left₀ (norm_nonneg _) (l x) 2).trans_eq (mul_pow ..)

theorem congr (h : S.NormSqMem f) (e : ∀ x, f x = g x) : S.NormSqMem g := funext e ▸ h

theorem norm (h : S.NormSqMem f) : S.NormSqMem fun x => ‖f x‖ := h.of_le 1 (by simp)

theorem neg (h : S.NormSqMem f) : S.NormSqMem fun x => -f x := h.of_le 1 (by simp)

theorem zero : S.NormSqMem fun _ => (0 : V) := S.mem S.set.zero_mem (by simp) (by simp)

theorem add (h : S.NormSqMem f) (k : S.NormSqMem g) : S.NormSqMem fun x => f x + g x :=
  S.mem (S.set.smul_mem 2 (S.set.add_mem h k)) (fun _ => sq_nonneg _) fun _ => (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le ..) 2).trans add_sq_le

theorem sub (h : S.NormSqMem f) (k : S.NormSqMem g) : S.NormSqMem fun x => f x - g x := (h.add k.neg).congr fun _ => (sub_eq_add_neg ..).symm

theorem sum {ι : Type*} (s : Finset ι) {f : ι → Ω → V} (h : ∀ i, S.NormSqMem (f i)) : S.NormSqMem fun x => ∑ i ∈ s, f i x := by
  induction s using Finset.cons_induction with
  | empty => exact zero
  | cons i s _ k => exact ((h i).add k).congr (by simp)

theorem smul {K : Type*} [NormedField K] [NormedSpace K V] (h : S.NormSqMem f) (c : K) : S.NormSqMem fun x => c • f x := h.of_le ‖c‖ fun _ => norm_smul_le ..

theorem smul_const [NormedSpace ℝ V] {f : Ω → ℝ} (h : S.NormSqMem f) (v : V) : S.NormSqMem fun x => f x • v := h.of_le ‖v‖ fun _ => by rw [norm_smul, mul_comm]

theorem map [NormedSpace ℝ V] [NormedSpace ℝ W] [FiniteDimensional ℝ V] (h : S.NormSqMem f) (l : V →ₗ[ℝ] W) : S.NormSqMem fun x => l (f x) :=
  h.of_le _ fun _ => l.toContinuousLinearMap.le_opNorm _

end Solid.NormSqMem

variable (Ω) in
structure Mean where
  dom : Solid Ω
  E : (Ω → ℝ) →ₗ[ℝ] ℝ
  nonneg {f : Ω → ℝ} : f ∈ dom.set → (∀ x, 0 ≤ f x) → 0 ≤ E f

namespace Mean
variable (M : Mean Ω)

theorem mono {f g : Ω → ℝ} (a : f ∈ M.dom.set) (b : g ∈ M.dom.set) (l : ∀ x, f x ≤ g x) : M.E f ≤ M.E g := by
  simpa using M.nonneg (sub_mem b a) fun x => sub_nonneg.2 (l x)

def null : Solid Ω where
  set := M.dom.set ⊓ LinearMap.ker M.E
  mem h p l :=
    have m := M.dom.mem h.1 p l
    ⟨m, le_antisymm ((M.mono m h.1 l).trans_eq h.2) (M.nonneg m p)⟩

variable {M}

theorem sq_of_null {f : Ω → V} (h : M.null.NormSqMem f) : M.dom.NormSqMem f := h.1

theorem null_of_le {f : Ω → V} {g : Ω → W} (a : M.dom.NormSqMem f) (b : M.null.NormSqMem g) {k : Ω → ℝ} (C : ℝ) (l : ∀ x, |k x| ≤ C * (‖f x‖ * ‖g x‖)) :
    k ∈ M.null.set := by
  have i (t : ℝ) (x) : 2 * t * (‖f x‖ * ‖g x‖) ≤ t ^ 2 * ‖f x‖ ^ 2 + ‖g x‖ ^ 2 := by nlinarith [sq_nonneg (t * ‖f x‖ - ‖g x‖)]
  have d (t : ℝ) := add_mem (M.dom.set.smul_mem (t ^ 2) a) b.1
  have m : (fun x => ‖f x‖ * ‖g x‖) ∈ M.dom.set := M.dom.mem (d (1 / 2)) (fun _ => by positivity) fun x => le_trans (by simp) (i _ x)
  have n : (fun x => ‖f x‖ * ‖g x‖) ∈ M.null.set := by
    refine ⟨m, ?_⟩
    have := discrim_le_zero (a := M.E fun x => ‖f x‖ ^ 2) (b := -2 * M.E fun x => ‖f x‖ * ‖g x‖) (c := 0) fun t => by
      have := M.mono (M.dom.set.smul_mem (2 * t) m) (d t) (i t)
      rw [map_add, map_smul, map_smul, LinearMap.mem_ker.1 b.2, smul_eq_mul, smul_eq_mul] at this
      linarith
    simpa [discrim] using this
  have := M.null.mem (f := k + C • fun x => ‖f x‖ * ‖g x‖) (M.null.set.smul_mem (2 * C) n)
    (fun x => by have := abs_le.1 (l x); simp; linarith) fun x => by have := abs_le.1 (l x); simp; linarith
  simpa using sub_mem this (M.null.set.smul_mem C n)

variable (M) in
def Zero {V : Type*} [AddCommGroup V] [Module ℝ V] (f : Ω → V) : Prop := ∀ l : V →ₗ[ℝ] ℝ, (fun x => l (f x)) ∈ M.null.set

namespace Zero
section
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {f g : Ω → V}

theorem congr (h : M.Zero f) (e : ∀ x, f x = g x) : M.Zero g := funext e ▸ h

theorem add (h : M.Zero f) (k : M.Zero g) : M.Zero fun x => f x + g x := fun l => by simp only [map_add]; exact add_mem (h l) (k l)

theorem sub (h : M.Zero f) (k : M.Zero g) : M.Zero fun x => f x - g x := fun l => by simp only [map_sub]; exact sub_mem (h l) (k l)

theorem smul (h : M.Zero f) (c : ℝ) : M.Zero fun x => c • f x := fun l => by simpa using h (c • l)

theorem sum_eq {ι : Type*} [Fintype ι] {f : ι → Ω → ℝ} {v : ι → V} (h : M.Zero fun x => ∑ i, f i x • v i) : ∑ i, M.E (f i) • v i = 0 := by
  refine (Module.forall_dual_apply_eq_zero_iff ℝ _).1 fun l => Eq.trans ?_ (LinearMap.mem_ker.1 (h l).2)
  rw [show (fun x => l (∑ i, f i x • v i)) = ∑ i, l (v i) • f i by ext; simp [mul_comm]]
  simp [mul_comm]
end

theorem of_le [NormedSpace ℝ X] [FiniteDimensional ℝ X] {f : Ω → V} {g : Ω → W} (a : M.dom.NormSqMem f) (b : M.null.NormSqMem g) {k : Ω → X} (C : ℝ)
    (h : ∀ x, ‖k x‖ ≤ C * (‖f x‖ * ‖g x‖)) : M.Zero k := fun l =>
  null_of_le a b (‖l.toContinuousLinearMap‖ * C) fun x => (l.toContinuousLinearMap.le_opNorm_of_le (h x)).trans_eq (mul_assoc ..).symm

variable {A : Type*} [NormedRing A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] {f g f' g' : Ω → A}

theorem mul_right (a : M.dom.NormSqMem f) (b : M.null.NormSqMem g) : M.Zero fun x => f x * g x := of_le a b 1 fun _ => by simpa using norm_mul_le ..

theorem mul_left (a : M.null.NormSqMem f) (b : M.dom.NormSqMem g) : M.Zero fun x => f x * g x := of_le b a 1 fun _ => (norm_mul_le ..).trans_eq (by ring)

theorem congr_mul (h : M.Zero fun x => f x * g x) (a : M.dom.NormSqMem f) (b : M.dom.NormSqMem g) (c : M.null.NormSqMem fun x => f x - f' x)
    (d : M.null.NormSqMem fun x => g x - g' x) : M.Zero fun x => f' x * g' x :=
  ((h.sub (mul_right a d)).sub (mul_left c (b.sub d.1))).congr fun _ => by noncomm_ring

end Zero

theorem exists_of (U : Submodule ℝ (Ω → ℝ)) {p : Ω → ℝ} (p0 : 0 ≤ p) (h : ∀ u ∈ U, ¬p ≤ u) : ∃ M : Mean Ω, U ≤ M.null.set ∧ p ∈ M.dom.set ∧ M.E p = 1 := by
  let W := U ⊔ ℝ ∙ p
  let D : Submodule ℝ (Ω → ℝ) :=
    { carrier := {f | ∃ a ∈ W, ∃ b ∈ W, a ≤ f ∧ f ≤ b}
      zero_mem' := ⟨0, zero_mem _, 0, zero_mem _, le_rfl, le_rfl⟩
      add_mem' := fun ⟨_, a, _, b, c, d⟩ ⟨_, a', _, b', c', d'⟩ => ⟨_, add_mem a a', _, add_mem b b', add_le_add c c', add_le_add d d'⟩
      smul_mem' := fun t _ ⟨_, a, _, b, c, d⟩ => (le_total 0 t).elim
        (fun s => ⟨_, W.smul_mem t a, _, W.smul_mem t b, smul_le_smul_of_nonneg_left c s, smul_le_smul_of_nonneg_left d s⟩)
        fun s => ⟨_, W.smul_mem t b, _, W.smul_mem t a, smul_le_smul_of_nonpos_left d s, smul_le_smul_of_nonpos_left c s⟩ }
  have wd : W ≤ D := fun f m => ⟨f, m, f, m, le_rfl, le_rfl⟩
  have ud : U ≤ D := le_sup_left.trans wd
  let q : D := ⟨p, wd (Submodule.mem_sup_right (Submodule.mem_span_singleton_self p))⟩
  have q0 : q ≠ 0 := fun e => h 0 (zero_mem _) (congrArg Subtype.val e).le
  let K : PointedCone ℝ D :=
    { carrier := {f | ∃ u ∈ U, u ≤ f.1}
      zero_mem' := ⟨0, zero_mem _, le_rfl⟩
      add_mem' := fun ⟨_, a, c⟩ ⟨_, b, d⟩ => ⟨_, add_mem a b, add_le_add c d⟩
      smul_mem' := fun t _ ⟨_, a, c⟩ => ⟨_, U.smul_mem t.1 a, smul_le_smul_of_nonneg_left c t.2⟩ }
  obtain ⟨g, e, n⟩ := riesz_extension K (LinearPMap.mkSpanSingleton q (1 : ℝ) q0)
    (by
      rintro ⟨_, m⟩ ⟨u, a, l⟩
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 m
      rw [LinearPMap.mkSpanSingleton'_apply]
      by_contra! s
      have s : t < 0 := by simpa using s
      exact h _ (U.smul_mem t⁻¹ a) (by simpa [s.ne, q] using smul_le_smul_of_nonpos_left l (inv_nonpos.2 s.le)))
    (by
      rintro ⟨f, a, m, b, mb, l, lb⟩
      obtain ⟨u, mu, _, k, rfl⟩ := Submodule.mem_sup.1 m
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 k
      exact ⟨⟨-t • q, Submodule.mem_span_singleton.2 ⟨_, rfl⟩⟩, u, mu, fun x => by have := l x; simp [q] at this ⊢; linarith⟩)
  obtain ⟨E, rfl⟩ := g.exists_extend
  refine ⟨⟨⟨D, fun ⟨_, _, b, m, _, l⟩ c d => ⟨0, zero_mem _, b, m, c, le_trans d l⟩⟩, E, fun m l => n ⟨_, m⟩ ⟨0, zero_mem _, l⟩⟩,
    fun u m => ⟨ud m, le_antisymm ?_ (n ⟨u, ud m⟩ ⟨u, m, le_rfl⟩)⟩, q.2, ?_⟩
  · simpa using n ⟨-u, ud (neg_mem m)⟩ ⟨-u, neg_mem m, le_rfl⟩
  · exact (e ⟨q, Submodule.mem_span_singleton_self q⟩).trans (LinearPMap.mkSpanSingleton'_apply_self ..)

end Mean
end GaussianFoundations.Laurent.Clifford
