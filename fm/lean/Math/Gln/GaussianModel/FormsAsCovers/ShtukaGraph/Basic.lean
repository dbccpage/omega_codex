import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.IntersectionNumbers

namespace FormsAsCovers.Graph
open Grand.Limit Filter Topology Set
noncomputable section

section
variable {P : Type} [Divisors P] {u v H : P → ℝ} {ι : Type*} {S T : Set P}

theorem _root_.Grand.Limit.IsConvex.isDivisor (h : IsConvex u) : IsDivisor u := ⟨_, h.dominates⟩

namespace IsDivisor

theorem congr (h : IsDivisor u) (e : ∀ p, u p = v p) : IsDivisor v := funext e ▸ h
theorem of_unit (h : u ∈ units P) : IsDivisor u := (IsConvex.of_unit h).isDivisor
@[fun_prop] protected theorem zero : IsDivisor fun _ : P => (0 : ℝ) := IsConvex.zero.isDivisor
@[fun_prop] protected theorem majorant : IsDivisor (majorant : P → ℝ) := isConvex_majorant.isDivisor
@[fun_prop] protected theorem neg (h : IsDivisor u) : IsDivisor fun p => -u p := h.imp fun _ => .neg
@[fun_prop] protected theorem add : IsDivisor u → IsDivisor v → IsDivisor fun p => u p + v p | ⟨_, a⟩, ⟨_, b⟩ => ⟨_, a.add b⟩
@[fun_prop] protected theorem sub : IsDivisor u → IsDivisor v → IsDivisor fun p => u p - v p | ⟨_, a⟩, ⟨_, b⟩ => ⟨_, a.sub b⟩
@[fun_prop] theorem const_mul (h : IsDivisor u) (c : ℝ) : IsDivisor fun p => c * u p := let ⟨_, a⟩ := h; ⟨_, a.mul le_rfl⟩

@[fun_prop] protected theorem max : IsDivisor u → IsDivisor v → IsDivisor fun p => max (u p) (v p)
  | ⟨_, a⟩, ⟨_, b⟩ => ⟨_, (a.add_convex b.convex).max (a.convex.add_dominates b)⟩

@[fun_prop] protected theorem min : IsDivisor u → IsDivisor v → IsDivisor fun p => min (u p) (v p)
  | ⟨_, a⟩, ⟨_, b⟩ => ⟨_, (a.add_convex b.convex).min (a.convex.add_dominates b)⟩

@[fun_prop] protected theorem abs (h : IsDivisor u) : IsDivisor fun p => |u p| := h.max h.neg
@[fun_prop] protected theorem clip (h : IsDivisor u) (k : IsDivisor v) : IsDivisor fun p => clip (u p) (v p) := h.neg.max (k.min h)

@[fun_prop] protected theorem sum {s : Finset ι} {f : ι → P → ℝ} (h : ∀ i, IsDivisor (f i)) : IsDivisor fun p => ∑ i ∈ s, f i p :=
  ⟨_, .sum fun i _ => (h i).choose_spec⟩

@[fun_prop] protected theorem inf' {s : Finset ι} (n : s.Nonempty) {f : ι → P → ℝ} (h : ∀ i, IsDivisor (f i)) : IsDivisor fun p => s.inf' n (f · p) :=
  (Finset.inf'_induction n f (p := IsDivisor) (fun _ a _ b => a.min b) fun i _ => h i).congr (by simp)

theorem exists_le (h : IsDivisor u) : ∃ M > 0, ∀ p, |u p| ≤ M * majorant p :=
  let ⟨_, a⟩ := h; let ⟨M, b⟩ := a.exists_size; ⟨M + 1, by linarith [b.nonneg], (b.mono (by simp)).abs_le⟩

end IsDivisor

theorem IsPoly.convex : IsPoly H → IsConvex H
  | ⟨_, n, u, e⟩ => (IsConvex.sup' n fun v m => .of_unit (u v m)).congr fun p => (e p).symm

namespace FlatOn

theorem mono : FlatOn S u → T ⊆ S → FlatOn T u | ⟨H, K, a, b, e⟩, l => ⟨H, K, a, b, fun p m => e p (l m)⟩
theorem congr : FlatOn S u → (∀ p ∈ S, u p = v p) → FlatOn S v | ⟨H, K, a, b, e⟩, l => ⟨H, K, a, b, fun p m => l p m ▸ e p m⟩
theorem of_unit (h : u ∈ units P) : FlatOn S u := ⟨u, -u, .of_unit h, .of_unit (neg_mem h), by simp⟩
protected theorem zero : FlatOn S fun _ => 0 := of_unit (zero_mem _)
protected theorem neg : FlatOn S u → FlatOn S fun p => -u p | ⟨H, K, a, b, e⟩ => ⟨K, H, b, a, by grind⟩

protected theorem add : FlatOn S u → FlatOn S v → FlatOn S fun p => u p + v p
  | ⟨_, _, a, b, e⟩, ⟨_, _, a', b', e'⟩ => ⟨_, _, a.add a', b.add b', by grind⟩

protected theorem sub (h : FlatOn S u) (k : FlatOn S v) : FlatOn S fun p => u p - v p := h.add k.neg

theorem const_mul (h : FlatOn S u) (c : ℝ) : FlatOn S fun p => c * u p := by
  wlog l : 0 ≤ c
  · simpa using this h.neg (-c) (by linarith)
  obtain ⟨_, _, a, b, e⟩ := h
  exact ⟨_, _, a.const_mul l, b.const_mul l, by grind⟩

protected theorem sum {s : Finset ι} {f : ι → P → ℝ} (h : ∀ i ∈ s, FlatOn S (f i)) : FlatOn S fun p => ∑ i ∈ s, f i p :=
  (Finset.sum_induction f (FlatOn S) (fun _ _ => .add) .zero h).congr (by simp)

end FlatOn

theorem IsAffine.mono (h : IsAffine S) (l : T ⊆ S) : IsAffine T := fun u m => (h u m).imp fun _ k => ⟨k.1.mono l, fun p m => k.2 p (l m)⟩

theorem IsAffine.poly (h : IsAffine S) : IsPoly H → ∃ U, FlatOn S U ∧ ∀ p ∈ S, H p ≤ U p := by
  rintro ⟨s, n, m, e⟩
  choose! U flat le using h
  refine ⟨_, .sum fun u k => flat u (m u k), fun p k => (e p).trans_le (Finset.sup'_le _ _ fun u i => ?_)⟩
  exact ((le_abs_self _).trans (le u (m u i) p k)).trans (Finset.single_le_sum (f := (U · p)) (fun u i => (abs_nonneg _).trans (le u (m u i) p k)) i)

end

variable {d : ℕ} {P : Type} [Meets d P] {u v w D H : P → ℝ} {x y : Cycle P} {Q : (P → ℝ) → Prop} {ι : Type*}

theorem cl_congr (h : ∀ p, u p = v p) : cl u = cl v := congrArg _ (funext h)
theorem cl_add (u v : P → ℝ) : cl (fun p => u p + v p) = cl u + cl v := map_add cl u v
theorem cl_sub (u v : P → ℝ) : cl (fun p => u p - v p) = cl u - cl v := map_sub cl u v
theorem cl_neg (u : P → ℝ) : cl (fun p => -u p) = -cl u := map_neg cl u
theorem cl_mul (c : ℝ) (u : P → ℝ) : cl (fun p => c * u p) = c • cl u := map_smul cl c u

theorem prod_eq_zero [Fintype ι] {u : ι → P → ℝ} (a : ∀ i, IsDivisor (u i)) (b : ∀ i p, 0 ≤ u i p) (c : ∀ p, ∃ i, u i p = 0) : ∏ i, cl (u i) = 0 :=
  ((Fintype.equivFin ι).symm.prod_comp _).symm.trans
    (Meets.apart (fun _ => a _) (fun _ => b _) fun p => (Fintype.equivFin ι).symm.surjective.exists.1 (c p))

theorem cl_parts (u : P → ℝ) : cl u = cl (fun p => max (u p) 0) - cl fun p => max (-u p) 0 := by rw [← cl_sub]; simp

theorem cl_mul_cl (a : IsDivisor u) (b : IsDivisor v) (h : ∀ p, u p = 0 ∨ v p = 0) : cl u * cl v = 0 := by
  have key {u v : P → ℝ} (a : IsDivisor u) (b : IsDivisor v) (h : ∀ p, u p = 0 ∨ v p = 0) : cl (fun p => max (u p) 0) * cl (fun p => max (v p) 0) = 0 := by
    simpa using prod_eq_zero (u := ![fun p => max (u p) 0, fun p => max (v p) 0]) (by simp [a.max .zero, b.max .zero]) (by simp)
      fun p => by simpa using (h p).imp Eq.le Eq.le
  rw [cl_parts u, cl_parts v]
  linear_combination key a b h - key a.neg b (by simpa) - key a b.neg (by simpa) + key a.neg b.neg (by simpa)

inductive Made (Q : (P → ℝ) → Prop) : Cycle P → Prop
  | one : Made Q 1
  | cons {H : P → ℝ} {x : Cycle P} : Q H → Made Q x → Made Q (cl H * x)

abbrev Nef (x : Cycle P) : Prop := Made IsConvex x

namespace Made

protected theorem mul (a : Made Q x) (b : Made Q y) : Made Q (x * y) := by
  induction a with | one => simpa | cons h _ k => exact mul_assoc (G := Cycle P) .. ▸ k.cons h

protected theorem pow (h : Q H) : ∀ k : ℕ, Made Q (cl H ^ k)
  | 0 => by simpa using one
  | k + 1 => pow_succ' (cl H) k ▸ (Made.pow h k).cons h

protected theorem prod {s : Finset ι} {H : ι → P → ℝ} (h : ∀ i, Q (H i)) : Made Q (∏ i ∈ s, cl (H i)) :=
  Finset.prod_induction _ _ (fun _ _ => .mul) one fun i _ => by simpa using one.cons (h i)

theorem nef (a : Made IsPoly x) : Nef x := by induction a with | one => exact one | cons h _ k => exact k.cons h.convex

theorem cases (a : Made Q x) : (∀ D, deg (cl D * x) = 0) ∨ ∃ H : Fin d → P → ℝ, (∀ i, Q (H i)) ∧ ∏ i, cl (H i) = x := by
  obtain ⟨k, H, q, rfl⟩ : ∃ (k : ℕ) (H : Fin k → P → ℝ), (∀ i, Q (H i)) ∧ ∏ i, cl (H i) = x := by
    induction a with
    | one => exact ⟨0, 0, by simp⟩
    | @cons K _ h _ k => obtain ⟨k, H, q, rfl⟩ := k; exact ⟨k + 1, Fin.cons K H, Fin.cases h q, by simp [Fin.prod_univ_succ]⟩
  obtain rfl | n := eq_or_ne k d
  · exact .inr ⟨H, q, rfl⟩
  · exact .inl fun D => by simpa [Fin.prod_univ_succ] using Meets.graded (Fin.cons D H : Fin (k + 1) → P → ℝ) (by omega)

theorem nonneg (a : Nef x) (h : IsDivisor D) (l : ∀ p, 0 ≤ D p) : 0 ≤ deg (cl D * x) := by
  obtain e | ⟨H, q, rfl⟩ := a.cases
  exacts [(e D).ge, Meets.nonneg h l q]

theorem mono (a : Nef x) (h : IsDivisor u) (k : IsDivisor v) (l : ∀ p, u p ≤ v p) : deg (cl u * x) ≤ deg (cl v * x) := by
  simpa [cl_sub, sub_mul] using a.nonneg (k.sub h) fun p => sub_nonneg.2 (l p)

theorem abs_le {c : ℝ} (a : Nef x) (h : IsDivisor u) (k : IsDivisor v) (l : ∀ p, |u p| ≤ c * v p) : |deg (cl u * x)| ≤ c * deg (cl v * x) :=
  abs_le'.2 ⟨by simpa [cl_mul] using a.mono h (k.const_mul c) fun p => (le_abs_self _).trans (l p),
    by simpa [cl_mul, cl_neg] using a.mono h.neg (k.const_mul c) fun p => (neg_le_abs _).trans (l p)⟩

end Made

@[elab_as_elim] theorem cycle_induction {R : Cycle P → Prop} (nef : ∀ x, Nef x → R x) (add : ∀ x y, R x → R y → R (x + y))
    (smul : ∀ (c : ℝ) x, R x → R (c • x)) (x) : R x := by
  have m : x ∈ Subalgebra.toSubmodule (⊤ : Subalgebra ℝ (Cycle P)) := trivial
  rw [← Meets.span P, Algebra.adjoin_eq_span] at m
  induction m using Submodule.span_induction with
  | mem x m =>
    refine nef _ (Submonoid.closure_induction ?_ .one (fun _ _ _ _ => .mul) m)
    rintro _ ⟨H, h, rfl⟩; simpa using Made.one.cons (Q := IsConvex) h
  | zero => simpa using smul 0 _ (nef _ .one)
  | add _ _ _ _ a b => exact add _ _ a b
  | smul _ _ _ a => exact smul _ _ a

theorem eq_zero_of_nef (Λ : Cycle P →ₗ[ℝ] ℝ) (h : ∀ x, Nef x → Λ (y * x) = 0) (x) : Λ (y * x) = 0 := by
  induction x using cycle_induction <;> simp_all [mul_add]

theorem weak_pos (p : P) : 0 < weak p := (majorant_pos p).trans_le (le_weak p)

theorem IsDivisor.le_weak (h : IsDivisor u) : ∃ M > 0, ∀ p, |u p| ≤ M * weak p :=
  h.exists_le.imp fun _ k => ⟨k.1, fun p => (k.2 p).trans (mul_le_mul_of_nonneg_left (Meets.le_weak p) k.1.le)⟩

theorem exists_bound_two (n : Nef x) : ∃ C ≥ 0, ∀ {D K : P → ℝ} {a b : ℝ}, 0 < a → 0 < b → IsDivisor D → IsConvex K → (∀ p, |D p| ≤ a * weak p) →
    (∀ p, |K p| ≤ b * weak p) → |deg (cl D * (cl K * x))| ≤ C * b * a := by
  have scale {K : P → ℝ} {b : ℝ} (z : 0 < b) (l : ∀ p, |K p| ≤ b * weak p) (p) : |b⁻¹ * K p| ≤ weak p := by
    simpa [abs_of_pos z, inv_mul_le_iff₀ z] using l p
  obtain ⟨t, z, m⟩ : ∃ t > (0 : ℝ), Made (fun H => IsConvex H ∧ ∀ p, |H p| ≤ weak p) (t⁻¹ • x) := by
    induction n with
    | one => exact ⟨1, one_pos, by simpa using .one⟩
    | @cons H x h _ k =>
      obtain ⟨t, z, m⟩ := k
      obtain ⟨M, z', l⟩ := h.isDivisor.le_weak
      exact ⟨M * t, by positivity, by simpa [cl_mul, smul_smul] using m.cons (H := fun p => M⁻¹ * H p) ⟨h.const_mul (by positivity), scale z' l⟩⟩
  obtain ⟨C, h⟩ := Meets.bound P
  refine ⟨|C| * t, by positivity, fun {D K a b} za zb hD hK l l' => ?_⟩
  have key {D : P → ℝ} (hD : IsDivisor D) (l : ∀ p, |D p| ≤ a * weak p) : deg (cl D * (cl K * x)) ≤ |C| * t * b * a := by
    have : deg (cl (fun p => a⁻¹ * D p) * (cl (fun p => b⁻¹ * K p) * t⁻¹ • x)) ≤ |C| := by
      obtain e | ⟨H, q, e⟩ := (m.cons (H := fun p => b⁻¹ * K p) ⟨hK.const_mul (by positivity), scale zb l'⟩).cases
      · rw [e]; positivity
      · exact e ▸ (h _ H (hD.const_mul _) (q · |>.1) (scale za l) (q · |>.2)).trans (le_abs_self _)
    simp only [cl_mul, smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul, inv_mul_le_iff₀ z, inv_mul_le_iff₀ za, inv_mul_le_iff₀ zb] at this
    linarith
  exact abs_le'.2 ⟨key hD l, by simpa [cl_neg] using key hD.neg (by simpa)⟩

theorem exists_bound (x : Cycle P) : ∃ C, ∀ {D : P → ℝ} {a : ℝ}, IsDivisor D → (∀ p, |D p| ≤ a * majorant p) → |deg (cl D * x)| ≤ a * C := by
  induction x using cycle_induction with
  | nef x n => exact ⟨_, fun h l => n.abs_le h .majorant l⟩
  | add x y a b =>
    obtain ⟨⟨A, a⟩, B, b⟩ := a, b
    exact ⟨A + B, fun h l => by grw [mul_add, map_add, abs_add_le, a h l, b h l, mul_add]⟩
  | smul c x a =>
    obtain ⟨A, a⟩ := a
    exact ⟨|c| * A, fun h l => by grw [mul_smul_comm, map_smul, smul_eq_mul, abs_mul, a h l, mul_left_comm]⟩

theorem le_zero_of_small {a C : ℝ} (h : ∀ ε > 0, ε ≤ 1 → a ≤ ε * C) : a ≤ 0 :=
  ge_of_tendsto (x := 𝓝[>] 0) ((Continuous.tendsto' (f := (· * C)) (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds)
    (mem_of_superset (Ioc_mem_nhdsGT one_pos) fun ε m => h ε m.1 m.2)

theorem eq_zero_of_poly (Λ : Cycle P →ₗ[ℝ] ℝ) (h : ∀ x, Made IsPoly x → Λ x = 0)
    (cont : ∀ x H, Nef x → IsConvex H → ∃ C, ∀ ε > 0, ε ≤ 1 → ∀ K, IsConvex K → (∀ p, |H p - K p| ≤ ε ^ 2 * weak p) →
      |Λ (cl (fun p => H p - K p) * x)| ≤ ε * C) (x) : Λ x = 0 := by
  suffices ∀ x, Nef x → ∀ y, Made IsPoly y → Λ (y * x) = 0 by simpa using eq_zero_of_nef Λ (fun x n => this x n 1 .one) x
  intro x n
  induction n with
  | one => simpa
  | @cons H x c n ih =>
    intro y m
    obtain ⟨C, k⟩ := cont _ H (m.nef.mul n) c
    refine abs_nonpos_iff.1 (le_zero_of_small (C := C) fun ε z l => ?_)
    obtain ⟨K, q, near⟩ := Meets.dense c (ε ^ 2) (by positivity)
    have := k ε z l K q.convex near
    rwa [cl_sub, sub_mul, map_sub, ← mul_assoc (cl K), ih _ (m.cons q), sub_zero, mul_left_comm] at this

theorem prod_le_pow [Fintype ι] (Λ : Cycle P →ₗ[ℝ] ℝ) (pos : ∀ x, Nef x → 0 ≤ Λ x) {H : ι → P → ℝ} (c : ∀ i, IsConvex (H i)) :
    Λ (∏ i, cl (H i)) ≤ Λ (cl (fun p => ∑ i, H i p) ^ Fintype.card ι) := by
  classical
  suffices ∀ (s : Finset ι) x, Nef x → Λ ((∏ i ∈ s, cl (H i)) * x) ≤ Λ (cl (fun p => ∑ i, H i p) ^ s.card * x) by simpa using this .univ 1 .one
  intro s
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s _ ih =>
    intro x n
    have e : cl (fun p => ∑ i ∈ Finset.univ.erase i, H i p) = cl (fun p => ∑ i, H i p) - cl (H i) := by simp [cl_sub]
    have := pos _ ((Made.pow (IsConvex.sum (s := .univ) fun i _ => c i) s.card).mul (n.cons (IsConvex.sum (s := Finset.univ.erase i) fun i _ => c i)))
    rw [e, sub_mul, mul_sub, map_sub, sub_nonneg] at this
    rw [Finset.prod_cons, Finset.card_cons, pow_succ, mul_comm (cl (H i)), mul_assoc, mul_assoc]
    exact (ih _ (n.cons (c i))).trans this

end
end FormsAsCovers.Graph
