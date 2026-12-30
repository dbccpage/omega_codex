import Gln.GaussianModel.TensorProducts.FibreProductData
import Gln.GaussianModel.AllRanks.Limit.Units
import Gln.GaussianModel.AllRanks.Limit.TameClasses
import Gln.GaussianModel.AllRanks.Limit.ToricClasses.Majorant

noncomputable section
namespace GaussianTensorProducts
open Grand Grand.Limit Finset

variable {n k : ℕ} {P Q : Type}

theorem G_eq_zero {c : Chain n} (h : c.val = 0) : c.G = 0 := by
  obtain ⟨_, _, -, e⟩ := Build.exists_exponent c.dim_ne_zero 0
  ext φ
  obtain ⟨ψ, -, e⟩ := e φ
  rw [e, h]; rfl

section
variable [Limit.Places n Q] {c : P → Chain n} {u v : Q → ℝ}

variable (Q c) in
theorem lift_cases (p) : (∃ q : Q, Limit.chain q = c p ∧ ∀ u, lift c u p = u q) ∨ (¬∃ q : Q, Limit.chain q = c p) ∧ ∀ u : Q → ℝ, lift c u p = 0 :=
  (em _).imp (fun h : ∃ _, _ => h.imp fun _ e => ⟨e, lift_eq e⟩) fun h => ⟨h, fun _ => Function.extend_apply' _ _ _ h⟩

theorem lift_op {ι : Type*} (f : (ι → ℝ) → ℝ) (h : (f fun _ => 0) = 0) (u : ι → Q → ℝ) (p) : lift c (fun q => f (u · q)) p = f fun i => lift c (u i) p := by
  obtain ⟨_, -, e⟩ | ⟨-, e⟩ := lift_cases Q c p <;> simp only [e, h]

theorem lift_add (u v : Q → ℝ) : lift c (u + v) = lift c u + lift c v := funext fun p => by
  obtain ⟨_, -, e⟩ | ⟨-, e⟩ := lift_cases Q c p <;> simp [e]

theorem lift_sub (u v : Q → ℝ) : lift c (u - v) = lift c u - lift c v := eq_sub_of_add_eq (by rw [← lift_add, sub_add_cancel])

theorem lift_smul (a : ℝ) (u : Q → ℝ) : lift c (a • u) = a • lift c u := funext fun p => by
  obtain ⟨_, -, e⟩ | ⟨-, e⟩ := lift_cases Q c p <;> simp [e]

theorem lift_nonneg (h : 0 ≤ u) : 0 ≤ lift c u := fun p => by
  obtain ⟨q, -, e⟩ | ⟨-, e⟩ := lift_cases Q c p
  exacts [(h q).trans_eq (e u).symm, (e u).ge]

namespace IsFactor
variable [Divisors P] (h : IsFactor Q c)
include h

theorem lift_comp (f : Chain n → ℝ) (zero : ∀ c : Chain n, c.G = 0 → f c = 0) : lift c (fun q : Q => f (Limit.chain q)) = fun p => f (c p) := funext fun p => by
  obtain ⟨q, k, e⟩ | ⟨k, e⟩ := lift_cases Q c p
  · rw [e, k]
  · rw [e, zero _ (G_eq_zero (not_not.1 (mt (h.mem p).1 k)))]

theorem lift_z : lift c (Limit.z (P := Q)) = fun p => (c p).z := h.lift_comp (·.z) fun c e => by simp [Chain.z, Chain.anomaly, e]

theorem lift_z' : lift c (Limit.z' (P := Q)) = fun p => (c p).mirror.z := h.lift_comp (·.mirror.z) fun c e => by simp [Chain.z, Chain.anomaly, Chain.mirror_G, e]

theorem dominates (d : Dominates u v) : Dominates (lift c u) (lift c v) :=
  ⟨(h.convex d.1).congr (congrFun (lift_add u v)), (h.convex d.2).congr (congrFun (lift_sub u v))⟩

theorem divisor : IsDivisor u → IsDivisor (lift c u) | ⟨_, d⟩ => ⟨_, h.dominates d⟩

def pull (k : IsChains c) : Cls Q →ₐ[ℂ] Cls P := Cls.lift (.mk' (fun u => cl (lift c u)) fun u v => by rw [lift_add, map_add])
  (fun a u => (congrArg cl (lift_smul a u)).trans (cl_mul ..))
  (fun u m => by
    obtain ⟨φ, rfl⟩ := mem_units.1 m
    exact (congrArg cl (h.lift_comp (·.G φ) fun _ e => by simp [e])).trans (cl_unit (k.unit φ)))
  fun a b e => cl_apart (fun i => h.divisor (a i)) (fun i => lift_nonneg (b i)) fun p => by
    obtain ⟨q, -, k⟩ | ⟨-, k⟩ := lift_cases Q c p
    exacts [(e q).imp fun _ => (k _).trans, (e (Divisors.nonempty Q).some).imp fun _ _ => k _]

@[simp] theorem pull_cl (k : IsChains c) (u : Q → ℝ) : h.pull k (cl u) = cl (lift c u) := Cls.lift_cl ..

end IsFactor
end

theorem grade_le [Divisors P] {V : Submodule ℂ (Cls P)} (h : ∀ H : Fin k → P → ℝ, (∀ i, IsConvex (H i)) → ∏ i, cl (H i) ∈ V) : grade P k ≤ V := by
  induction k generalizing V with
  | zero => exact Submodule.one_le.2 (by simpa using h 0 (·.elim0))
  | succ k ih =>
    rw [grade, pow_succ']
    refine Submodule.mul_le.2 fun x m y b => Submodule.span_le (p := V.comap (.mulRight ℂ y)).2 ?_ m
    have one {K : P → ℝ} (c : IsConvex K) : cl K * y ∈ V := ih (V := V.comap (.mulLeft ℂ (cl K)))
      (fun H a => by simpa [Fin.prod_univ_succ] using h (Fin.cons K H) (Fin.cases c a)) b
    rintro _ ⟨u, ⟨H, d⟩, rfl⟩
    simpa [cl_add, add_mul] using sub_mem (one d.1) (one d.convex)

theorem grade_ext [Divisors P] {M : Type*} [AddCommGroup M] [Module ℂ M] (f g : Cls P →ₗ[ℂ] M) {x} (m : x ∈ grade P k)
    (h : ∀ H : Fin k → P → ℝ, (∀ i, IsConvex (H i)) → f (∏ i, cl (H i)) = g (∏ i, cl (H i))) : f x = g x := grade_le (V := LinearMap.eqLocus f g) h m

theorem IsFactor.pull_mem [Divisors P] [Limit.Places n Q] {c : P → Chain n} (h : IsFactor Q c) (a : IsChains c) {x} (m : x ∈ grade Q k) : h.pull a x ∈ grade P k :=
  grade_le (V := (grade P k).comap (h.pull a).toLinearMap) (fun H c => by simpa using prod_mem_grade (s := univ) fun i _ => h.divisor (c i).isDivisor) m

theorem IsMap.pull_mem_grade [Divisors P] [Divisors Q] {f : P → Q} (h : IsMap f) {x} (m : x ∈ grade Q k) : h.pull x ∈ grade P k :=
  grade_le (V := (grade P k).comap h.pull.toLinearMap) (fun H c => by simpa using prod_mem_grade (s := univ) fun i _ => h.divisor (c i).isDivisor) m

variable [Classes n Q]

theorem tame_of_divisor {u : Q → ℝ} : IsDivisor u → Tame u | ⟨_, d⟩ => by simpa using d.1.tame.sub d.convex.tame

variable (Q) in
theorem exists_toClass : ∃ F : Cls Q →ₐ[ℂ] Class Q, ∀ u, IsDivisor u → F (cl u) = cls u :=
  Cls.exists_lift cls (fun _ _ a b => cls_add (tame_of_divisor a) (tame_of_divisor b)) (fun c u _ => cls_real_mul c u) (fun _ => cls_unit) fun _ _ => prod_cls_eq_zero

def toClass : Cls Q →ₐ[ℂ] Class Q := (exists_toClass Q).choose

theorem toClass_cl {u : Q → ℝ} : IsDivisor u → toClass (cl u) = cls u := (exists_toClass Q).choose_spec u

def factorDegree : Cls Q →ₗ[ℂ] ℂ := num.toLinearMap ∘ₗ toClass.toLinearMap

theorem factorDegree_apply (x : Cls Q) : factorDegree x = num (toClass x) := rfl

end GaussianTensorProducts
