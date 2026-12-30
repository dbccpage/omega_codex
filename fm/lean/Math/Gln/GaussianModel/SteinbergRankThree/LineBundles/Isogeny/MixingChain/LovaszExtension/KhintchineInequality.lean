import Gln.GaussianModel.MaassForms.HardSubspace.Permutations.SudakovFernique
noncomputable section
namespace SteinbergRankThree.Isogeny.GaussianMixingBounds
open MeasureTheory ProbabilityTheory Finset Function
open Maass.HardSubspace₂.Permutations (gauss)
variable {E F G ν ι : Type*} [Fintype ν] [NormedAddCommGroup E] [MeasurableSpace E] [NormedAddCommGroup F] [MeasurableSpace F]
  [NormedAddCommGroup G] [MeasurableSpace G]

@[fun_prop] structure Modest (f : E → F) : Prop where
  measurable : Measurable f
  growth : ∃ n : ℕ, ∀ x, ‖f x‖ ≤ (2 + ‖x‖) ^ n

namespace Modest
theorem of_le {f : E → F} {g : E → G} (h : Modest g) (m : Measurable f) (l : ∀ x, ‖f x‖ ≤ ‖g x‖) : Modest f :=
  ⟨m, h.2.imp fun _ h x => (l x).trans (h x)⟩

@[fun_prop] protected theorem id : Modest fun x : E => x := ⟨measurable_id, 1, by simp⟩

@[fun_prop] protected theorem const (y : F) : Modest fun _ : E => y :=
  ⟨measurable_const, (pow_unbounded_of_one_lt ‖y‖ one_lt_two).imp fun n h x => h.le.trans (by gcongr; simp)⟩

@[fun_prop] protected theorem mul {f g : E → ℝ} (p : Modest f) (q : Modest g) : Modest fun x => f x * g x := by
  obtain ⟨⟨a, n, p⟩, b, k, q⟩ := And.intro p q
  exact ⟨a.mul b, n + k, fun x => by rw [norm_mul, pow_add]; gcongr; exacts [p x, q x]⟩

@[fun_prop] protected theorem add {f g : E → ℝ} (p : Modest f) (q : Modest g) : Modest fun x => f x + g x := by
  obtain ⟨⟨a, n, p⟩, b, k, q⟩ := And.intro p q
  refine ⟨a.add b, n + k + 1, fun x => (norm_add_le ..).trans ?_⟩
  have o : 1 ≤ 2 + ‖x‖ := by linarith [norm_nonneg x]
  have : 0 ≤ (2 + ‖x‖) ^ (n + k) * ‖x‖ := by positivity
  rw [pow_succ]; linarith [p x, q x, pow_le_pow_right₀ o (n.le_add_right k), pow_le_pow_right₀ o (k.le_add_left n)]

@[fun_prop] protected theorem comp [OpensMeasurableSpace F] {g : F → G} {f : E → F} (q : Modest g) (p : Modest f) : Modest fun x => g (f x) := by
  obtain ⟨n, h⟩ := ((Modest.const 2).add (p.of_le p.1.norm (by simp))).2
  obtain ⟨k, l⟩ := q.2
  exact ⟨q.1.comp p.1, n * k, fun x => (l _).trans (by rw [pow_mul]; gcongr; exact (le_abs_self _).trans (h x))⟩

@[fun_prop] protected theorem apply (k : ν) : Modest fun x : ν → ℝ => x k := Modest.id.of_le (by fun_prop) fun x => norm_le_pi_norm x k

@[fun_prop] protected theorem sum {f : ι → E → ℝ} (s : Finset ι) (h : ∀ i, Modest (f i)) : Modest fun x => ∑ i ∈ s, f i x := by
  induction s using Finset.cons_induction with
  | empty => exact .const 0
  | cons a s n ih => simp only [sum_cons]; exact (h a).add ih

@[fun_prop] protected theorem abs {f : E → ℝ} (p : Modest f) : Modest fun x => |f x| := p.of_le p.1.norm (by simp)
@[fun_prop] protected theorem neg {f : E → ℝ} (p : Modest f) : Modest fun x => -f x := p.of_le p.1.neg (by simp)
@[fun_prop] protected theorem sub {f g : E → ℝ} (p : Modest f) (q : Modest g) : Modest fun x => f x - g x := p.add q.neg
@[fun_prop] protected theorem div {f : E → ℝ} (p : Modest f) (r : ℝ) : Modest fun x => f x / r := p.mul (.const _)

@[fun_prop] protected theorem pi {f : E → ν → ℝ} (h : ∀ k, Modest fun x => f x k) : Modest fun x k => f x k :=
  (Modest.sum univ fun k => (h k).abs).of_le (measurable_pi_iff.2 fun k => (h k).1) fun x => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k =>
    (single_le_sum (f := fun k => |f x k|) (by simp) (mem_univ k)).trans (le_abs_self _)

@[fun_prop] protected theorem prod {f : ι → E → ℝ} (s : Finset ι) (h : ∀ i, Modest (f i)) : Modest fun x => ∏ i ∈ s, f i x := by
  induction s using Finset.cons_induction with
  | empty => exact .const 1
  | cons a s n ih => simp only [prod_cons]; exact (h a).mul ih

@[fun_prop] protected theorem pow {f : E → ℝ} (p : Modest f) (n : ℕ) : Modest fun x => f x ^ n := by
  simpa using Modest.prod (range n) fun _ => p

theorem integrable {f : (ν → ℝ) → ℝ} (p : Modest f) : Integrable f (gauss ν) := by
  obtain ⟨n, h⟩ := p.2
  have : MemLp (fun x : ν → ℝ => x) n (gauss ν) :=
    .of_eval fun k => (memLp_id_gaussianReal n).comp_measurePreserving (measurePreserving_eval (fun _ => gaussianReal 0 1) k)
  refine ((memLp_const (2 : ℝ)).add this.norm).integrable_norm_pow'.mono' p.1.aestronglyMeasurable (.of_forall fun x => (h x).trans ?_)
  gcongr; exact le_abs_self _
end Modest

macro "modest" : tactic => `(tactic| exact Modest.integrable (by fun_prop))

namespace Questions
theorem mean_le {f g : (ν → ℝ) → ℝ} (h : ∀ x, f x ≤ g x) (p : Modest f := by fun_prop) (q : Modest g := by fun_prop) :
    ∫ x, f x ∂gauss ν ≤ ∫ x, g x ∂gauss ν := integral_mono p.integrable q.integrable h

theorem integral_signs (e : ν → ℝ) (h : ∀ k, e k ^ 2 = 1) (f : (ν → ℝ) → ℝ) : ∫ x, f (fun k => e k * x k) ∂gauss ν = ∫ x, f x ∂gauss ν := by
  have p : MeasurePreserving (fun x k => e k * x k) (gauss ν) (gauss ν) := measurePreserving_pi _ _ (f := fun k x => e k * x) fun k =>
    ⟨by fun_prop, by rcases sq_eq_one_iff.1 (h k) with h | h <;> simp [h, gaussianReal_map_neg]⟩
  exact p.integral_comp (MeasurableEquiv.ofInvolutive _ (fun x => by simp [← mul_assoc, ← sq, h]) p.1).measurableEmbedding f

variable [DecidableEq ν]

@[fun_prop] theorem modest_update {f : E → ν → ℝ} {g : E → ℝ} (k : ν) (p : Modest f) (q : Modest g) : Modest fun x => update (f x) k (g x) :=
  .pi fun j => by simp only [update_apply]; split_ifs; exacts [q, (Modest.apply j).comp p]

theorem integral_flip (k : ν) (f : (ν → ℝ) → ℝ) : ∫ x, f (update x k (-x k)) ∂gauss ν = ∫ x, f x ∂gauss ν := by
  rw [← integral_signs (fun j => if j = k then -1 else 1) (by simp) f]; congr! 3; grind

theorem mean_le_of_flip (k : ν) {f g : (ν → ℝ) → ℝ} (p : Modest f) (q : Modest g)
    (h : ∀ x, f x + f (update x k (-x k)) ≤ g x + g (update x k (-x k))) : ∫ x, f x ∂gauss ν ≤ ∫ x, g x ∂gauss ν := by
  have u := modest_update k .id (Modest.apply k).neg
  have := mean_le h (p.add (p.comp u)) (q.add (q.comp u))
  rw [integral_add p.integrable (p.comp u).integrable, integral_add q.integrable (q.comp u).integrable, integral_flip, integral_flip] at this; linarith

theorem contraction {f : (ν → ℝ) → ℝ} {r : ℝ → ℝ} (p : Modest f) (q : Modest r) (odd : ∀ t, r (-t) = -r t)
    (h : ∀ x k t, f (update x k t) + f (update x k (-t)) ≤ f (update x k (r t)) + f (update x k (-r t))) :
    ∫ x, f x ∂gauss ν ≤ ∫ x, f (fun k => r (x k)) ∂gauss ν := by
  have m (s : Finset ν) : Modest fun x : ν → ℝ => f fun k => if k ∈ s then r (x k) else x k := p.comp (.pi fun k => by split_ifs <;> fun_prop)
  suffices ∀ s : Finset ν, ∫ x, f x ∂gauss ν ≤ ∫ x, f (fun k => if k ∈ s then r (x k) else x k) ∂gauss ν by simpa using this univ
  intro s
  induction s using Finset.induction with
  | empty => simp
  | insert a s n ih =>
    refine ih.trans (mean_le_of_flip a (m _) (m _) fun x => ?_)
    have e {u v u' v'} (p : ∀ k, u k = u' k) (q : ∀ k, v k = v' k) : f u + f v = f u' + f v' := by rw [funext p, funext q]
    refine ((e ?_ ?_).trans_le (h (fun k => if k ∈ s then r (x k) else x k) a (x a))).trans_eq (e ?_ ?_)
    all_goals intro k; by_cases c : k = a <;> simp [c, n, odd]

theorem khintchine_inequality [Fintype ι] [DecidableEq ι] (e : ι → ν) {z : ι → (ν → ℝ) → ℝ} (p : ∀ i, Modest (z i))
    (h : ∀ i j x, z j (update x (e i) (-x (e i))) = if j = i then -z j x else z j x) {M : ℝ} (l : ∀ i, ∫ x, z i x ^ 4 ∂gauss ν ≤ M) :
    ∫ x, (∑ i, z i x) ^ 4 ∂gauss ν ≤ 3 * Fintype.card ι ^ 2 * M := by
  let f (s : Finset ι) x := (∑ i ∈ s, z i x) ^ 4 + 6 * (∑ i ∈ s, z i x) ^ 2 * (∑ i, z i x ^ 2 - ∑ i ∈ s, z i x ^ 2) +
    3 * (∑ i, z i x ^ 2 - ∑ i ∈ s, z i x ^ 2) ^ 2
  have m s : Modest (f s) := by fun_prop
  suffices ∀ s, ∫ x, f s x ∂gauss ν ≤ 3 * Fintype.card ι ^ 2 * M by simpa [f] using this univ
  intro s
  induction s using Finset.induction with
  | empty =>
    refine (mean_le (g := fun x => 3 * (Fintype.card ι * ∑ i, z i x ^ 4)) (fun x => ?_) (m _)).trans ?_
    · simpa [f, pow_mul _ 2 2] using sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => z i x ^ 2)
    rw [integral_const_mul, integral_const_mul, integral_finsetSum _ fun _ _ => by modest]
    grw [sum_le_sum fun i _ => l i]; simp; linarith
  | insert a s n ih =>
    refine (mean_le_of_flip (e a) (m _) (m _) fun x => ?_).trans ih
    have u : ∑ i ∈ s, z i (update x (e a) (-x (e a))) = ∑ i ∈ s, z i x := sum_congr rfl (by grind)
    have v i : z i (update x (e a) (-x (e a))) ^ 2 = z i x ^ 2 := by simp [h]
    simp only [f, sum_insert n, u, v]; rw [h, ite_eq_left rfl]; linarith [sq_nonneg (z a x ^ 2)]
