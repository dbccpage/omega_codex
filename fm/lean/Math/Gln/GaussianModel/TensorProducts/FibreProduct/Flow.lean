import Gln.GaussianModel.TensorProducts.FibreProduct.RuzsaInequality
import Gln.GaussianModel.TensorProducts.FibreProduct.InvariantMean
import Gln.GaussianModel.TensorProducts.FibreProduct.Rational
import Gln.GaussianModel.AllRanks.Limit.PlaceSymmetries

noncomputable section
namespace GaussianTensorProducts.Product
open Grand Grand.Limit Finset

attribute [local instance] ratField

variable {P Q : Type} [Divisors P] {n k N : ℕ} {δ : Cls P →ₗ[ℂ] ℂ}

structure IsNumbers (N : ℕ) (δ : Cls P →ₗ[ℂ] ℂ) : Prop where
  real (x : Cls P) : δ (star x) = star (δ x)
  graded {k : ℕ} {x : Cls P} : x ∈ grade P k → k ≠ 2 * N → δ x = 0
  nonneg {k : ℕ} {D : P → ℝ} {H : Fin k → P → ℝ} : IsDivisor D → 0 ≤ D → (∀ a, IsConvex (H a)) → 0 ≤ (δ (cl D * ∏ a, cl (H a))).re
  convex {k : ℕ} {H : Fin k → P → ℝ} : (∀ a, IsConvex (H a)) → 0 ≤ (δ (∏ a, cl (H a))).re
  signed : ∃ c, Signed N c δ

theorem convex_mem {H : Fin k → P → ℝ} (c : ∀ a, IsConvex (H a)) : ∏ a, cl (H a) ∈ grade P k := by
  simpa using prod_mem_grade (s := univ) fun a _ => (c a).isDivisor

theorem IsNumbers.le_pow (h : IsNumbers N δ) {H : Fin k → P → ℝ} {K : P → ℝ} (c : ∀ a, IsConvex (H a)) (b : IsConvex K) (l : ∀ a, H a ≤ K) :
    (δ (∏ a, cl (H a))).re ≤ (δ (cl K ^ k)).re := by
  suffices ∀ j (T : Fin j → P → ℝ), (∀ a, IsConvex (T a)) → (δ ((∏ a, cl (H a)) * ∏ a, cl (T a))).re ≤ (δ (cl K ^ k * ∏ a, cl (T a))).re by
    simpa using this 0 0 (·.elim0)
  induction k with
  | zero => simp
  | succ k ih =>
    intro j T t
    have x := ih (c ·.succ) (l ·.succ) _ (Fin.cons K T) (Fin.cases b t)
    have y := h.nonneg (H := Fin.append (Fin.tail H) T) (b.isDivisor.sub (c 0).isDivisor) (fun p => sub_nonneg.2 (l 0 p)) (Fin.addCases (by simp [Fin.tail, c]) (by simpa))
    simp only [Fin.prod_univ_add (a := k), Fin.append_left, Fin.append_right, Fin.tail, cl_sub, sub_mul, map_sub, Complex.sub_re, sub_nonneg] at y
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, pow_succ', mul_assoc, mul_left_comm _ (cl K)] at x ⊢
    exact y.trans x

theorem signed_of_forall {ι : Type*} {c} {f : ι → Cls P →ₗ[ℂ] ℂ} (pos : 0 < N) (h : ∀ t, Signed N c (f t))
    (mean : ∀ x ∈ grade P (2 * N), (∀ t, 0 ≤ (f t x).re) → 0 ≤ (δ x).re) : Signed N c δ := by
  intro H ξ A _ α D Q w two sum cv m ad e
  have key (g : Cls P →ₗ[ℂ] ℂ) (b : ℝ) (w : A → ℝ) (x : A → Cls P) (y) :
      -∑ i, w i * (g (x i)).re ≤ b * (g y).re ↔ 0 ≤ (g ((b : ℂ) • y + ∑ i, (w i : ℂ) • x i)).re := by
    simp [neg_le_iff_add_nonneg]
  have x : ξ ∈ grade P N := pow_le_pow_left' (Submodule.span_mono (Set.image_mono (t := {u | IsDivisor u}) fun u (d : Dominates H u) => ⟨_, d⟩)) N m
  have y : star ξ ∈ grade P N := grade_le (V := (grade P N).comap (starLinearEquiv ℂ).toLinearMap) (fun H c => by simpa using convex_mem c) x
  refine (key ..).2 (mean _ (add_mem (Submodule.smul_mem _ _ (two_mul N ▸ mul_mem_grade x y))
    (sum_mem fun a _ => Submodule.smul_mem _ _ ?_)) fun t => (key ..).1 (h t two sum cv m ad e))
  exact (by omega : 1 + N + (N - 1) = 2 * N) ▸
    mul_mem_grade (mul_mem_grade (cl_mem_grade ⟨_, (ad a).dominates⟩) (convex_mem fun i => ((ad a).summand i).1)) (cl_pow_mem cv.isDivisor _)

section
variable [NeZero n] [PlacesWithClasses n Q] (t : ℝ)

def factorFlow (q : Q) : Q := (⟨dilation n t, OverRat.linear _⟩ : linearGL n) • q

theorem chain_factorFlow (q : Q) : Limit.chain (factorFlow t q) = dilation n t • Limit.chain q := chain_smul ..

variable (Q) in
theorem isMap_factorFlow : IsMap (factorFlow (Q := Q) t) := ⟨FixedPlaces.convex_act _, fun m => by
  obtain ⟨φ, rfl⟩ := mem_units.1 m
  simp only [chain_factorFlow, Chain.smul_G, ← smul_eq_mul, ← map_smul, ← map_sub]; exact G_mem_units _⟩

variable (Q) in
def Scales : Prop := ∀ h : linearGL n, ∃ T, IsPullback (P := Q) (h • ·) T ∧ ∀ x, num (T x) = ((𝔸.absDet h.1 ^ frank n)⁻¹ : ℝ) * num x

theorem Scales.factorDegree_eq (h : Scales Q) {x} (m : x ∈ grade Q k) : Real.exp (n * t) * factorDegree ((isMap_factorFlow Q t).pull x) = factorDegree x := by
  obtain ⟨T, a, b⟩ := h ⟨dilation n t, OverRat.linear _⟩
  refine grade_ext ((Real.exp (n * t) : ℂ) • factorDegree ∘ₗ (isMap_factorFlow Q t).pull.toLinearMap) factorDegree m fun H c => ?_
  have e (i) : toClass (cl fun q => H i (factorFlow t q)) = T (toClass (cl (H i))) := by
    rw [toClass_cl (c i).isDivisor, a.map_cls (c i).tame]; exact toClass_cl (a.convex (c i)).isDivisor
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, factorDegree_apply, map_prod, IsMap.pull_cl, e, smul_eq_mul]
  rw [← map_prod, b, absDet_dilation (NeZero.ne n), ← Real.exp_nat_mul, Complex.ofReal_inv]; exact mul_inv_cancel_left₀ (by simp) _

theorem Scales.fibre_eq (h : Scales Q) {y} (m : y ∈ grade Q (2 * (n - 1))) :
    Real.exp ((n - 1 : ℕ) * t) * factorDegree (legs Q * (isMap_factorFlow Q t).pull y) = factorDegree (legs Q * y) := by
  rw [← h.factorDegree_eq t (legs_mem m)]
  simp only [legs, map_mul, IsMap.pull_cl, Limit.z, Limit.z', chain_factorFlow, Chain.smul_z, smul_mirror_z, cl_mul, mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul]
  rw [absDet_dilation (NeZero.ne n), Nat.cast_pred (NeZero.pos n), sub_one_mul, Real.exp_sub, div_eq_mul_inv, Complex.ofReal_mul, mul_assoc]

end

variable {J : Type} [Fintype J] {r : J → ℕ} [∀ j, NeZero (r j)] {𝓕 : Parts r P}

variable (𝓕) in
structure Flows where
  flow : ℝ → P → P
  flow_flow (s t : ℝ) (p : P) : flow s (flow t p) = flow (s + t) p
  isMap (t : ℝ) : IsMap (flow t)
  c_flow (j t p) : 𝓕.c j (flow t p) = dilation (r j) t • 𝓕.c j p
  scales (j) : Scales (𝓕.Q j)
  cover : ∃ Δ : ∀ j, 𝓕.Q j → ℝ, (∀ j, IsConvex (Δ j)) ∧ ∀ p, majorant p ≤ ∑ j, lift (𝓕.c j) (Δ j) p

namespace Flows
variable (F : Flows 𝓕) (t : ℝ)

theorem pull_pull (j x) : (F.isMap t).pull (𝓕.pull j x) = 𝓕.pull j ((isMap_factorFlow _ t).pull x) := by
  refine DFunLike.congr_fun (Cls.algHom_ext (f := (F.isMap t).pull.comp (𝓕.pull j)) (g := (𝓕.pull j).comp (isMap_factorFlow _ t).pull) fun u => ?_) x
  simp only [AlgHom.comp_apply, Parts.pull_cl, IsMap.pull_cl]
  refine cl_congr fun p => ?_
  obtain ⟨q, a, b⟩ | ⟨a, b⟩ := lift_cases (𝓕.Q j) (𝓕.c j) p <;> rw [b]
  · exact lift_eq (by rw [chain_factorFlow, a, F.c_flow]) u
  exact Function.extend_apply' _ _ _ fun ⟨q, e⟩ => a ⟨factorFlow (-t) q, by rw [chain_factorFlow, e, F.c_flow, dilation_neg, inv_smul_smul]⟩

include F in
theorem exists_le_pow (h : IsNumbers N δ) {H : Fin k → P → ℝ} (c : ∀ a, IsConvex (H a)) : ∃ Δ : ∀ j, 𝓕.Q j → ℝ, (∀ j, IsConvex (Δ j)) ∧
    ∀ {f : P → P} (m : IsMap f), (δ (m.pull (∏ a, cl (H a)))).re ≤ (δ (m.pull (∑ j, 𝓕.pull j (cl (Δ j))) ^ k)).re := by
  obtain ⟨Δ, d, le⟩ := F.cover
  choose M pos l using fun a => (c a).isDivisor.exists_le
  have z : 0 ≤ ∑ a, M a := sum_nonneg fun a _ => (pos a).le
  refine ⟨_, fun j => (d j).const_mul z, fun {f} m => ?_⟩
  have := h.le_pow (fun a => m.convex (c a)) (m.convex ((IsConvex.sum (s := univ) fun j _ => (𝓕.factor j).convex (d j)).const_mul z)) fun a p =>
    (le_of_abs_le (l a _)).trans (mul_le_mul (single_le_sum (fun a _ => (pos a).le) (mem_univ a)) (le _) (majorant_pos _).le z)
  simpa only [map_prod, map_sum, map_smul, Parts.pull_cl, IsMap.pull_cl, cl_mul, cl_sum, smul_sum] using this

variable (δ) in
def moved : Cls P →ₗ[ℂ] ℂ := (Real.exp (half r * t) : ℂ) • δ ∘ₗ (F.isMap t).pull.toLinearMap

theorem moved_apply (x) : F.moved δ t x = Real.exp (half r * t) * δ ((F.isMap t).pull x) := rfl

theorem moved_pull (s x) : F.moved δ t ((F.isMap s).pull x) = Real.exp (-(half r * s)) * F.moved δ (t + s) x := by
  have : (F.isMap t).pull.comp (F.isMap s).pull = (F.isMap (t + s)).pull := Cls.algHom_ext (by simp [F.flow_flow, add_comm])
  rw [moved_apply, moved_apply, ← this, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]; congr 3; ring

omit [∀ j, NeZero (r j)] in
theorem exp_half : Real.exp (half r * t) = Real.exp t * ∏ j, Real.exp ((r j - 1 : ℕ) * t) := by
  rw [← Real.exp_sum, ← Real.exp_add, ← sum_mul, half]; push_cast; ring_nf

variable [DecidableEq J]

theorem formula {K} (h : 𝓕.Formula δ K) : 𝓕.Formula (F.moved δ t) K := fun j x y a b => by
  simp only [moved_apply, map_mul, map_prod, pull_pull]
  rw [h (IsMap.pull_mem_grade _ a) fun i => IsMap.pull_mem_grade _ (b i), ← (F.scales j).factorDegree_eq t a,
    ← prod_congr rfl fun i _ => (F.scales i).fibre_eq t (b i), prod_mul_distrib, exp_half, ← mul_prod_erase _ _ (mem_univ j), ← mul_assoc (Real.exp t), ← Real.exp_add,
    Nat.cast_pred (NeZero.pos (r j)), sub_one_mul, add_sub_cancel, Complex.ofReal_mul, Complex.ofReal_prod]
  ring

theorem bounded (h : IsNumbers (half r) δ) (ruzsa : 𝓕.Ruzsa δ) {x} (m : x ∈ grade P k) : ∃ C, ∀ t, ‖F.moved δ t x‖ ≤ C := by
  refine grade_le (V := ⟨⟨⟨{x | ∃ C, ∀ t, ‖F.moved δ t x‖ ≤ C}, fun ⟨A, a⟩ ⟨B, b⟩ => ⟨A + B, fun t => map_add (F.moved δ t) .. ▸ norm_add_le_of_le (a t) (b t)⟩⟩, 0, by simp⟩,
    fun c _ ⟨A, a⟩ => ⟨‖c‖ * A, fun t => by simpa using mul_le_mul_of_nonneg_left (a t) (norm_nonneg c)⟩⟩) (fun H c => ?_) m
  obtain ne | rfl := ne_or_eq k (2 * half r)
  · exact ⟨0, fun t => by rw [moved_apply, h.graded (IsMap.pull_mem_grade _ (convex_mem c)) ne]; simp⟩
  obtain ⟨Δ, d, le⟩ := F.exists_le_pow h c
  obtain ⟨A, C, -, l⟩ := ruzsa.exists_le
  generalize (δ (𝓕.Z * 𝓕.Z' * _)).re * C = C at l
  refine ⟨C * ∏ j, (factorDegree ((cl Limit.z + cl Limit.z' + cl (Δ j)) ^ (2 * r j))).re, fun t => ?_⟩
  have real := Complex.conj_eq_iff_re.1 ((h.real ((F.isMap t).pull (∏ a, cl (H a)))).symm.trans (congrArg δ (by simp)))
  have own (j) : (factorDegree ((cl Limit.z + cl Limit.z' + cl (Δ j)) ^ (2 * r j))).re = Real.exp ((r j - 1 : ℕ) * t) *
      ((factorDegree ((cl Limit.z + (((Real.exp t)⁻¹ : ℝ) : ℂ) • cl Limit.z' + cl fun q => Δ j (factorFlow t q)) ^ (2 * r j))).re / (Real.exp t)⁻¹) := by
    rw [← cl_add, ← cl_add, ← (F.scales j).factorDegree_eq t (cl_pow_mem ((isConvex_z.add isConvex_z').add (d j)).isDivisor _)]
    simp only [map_pow, IsMap.pull_cl, Limit.z, Limit.z', chain_factorFlow, Chain.smul_z, smul_mirror_z, absDet_dilation (NeZero.ne (r j))]
    simp only [cl_add, cl_mul, Complex.re_ofReal_mul, Nat.cast_pred (NeZero.pos (r j)), sub_one_mul, Real.exp_sub]; field_simp
  rw [moved_apply, ← real, ← Complex.ofReal_mul, Complex.norm_of_nonneg (mul_nonneg (by positivity) (by simpa using h.convex fun a => (F.isMap t).convex (c a)))]
  grw [le]
  simp only [map_sum, pull_pull, IsMap.pull_cl]
  grw [l (Real.exp t)⁻¹ (by positivity) _ fun j => (isMap_factorFlow _ t).convex (d j)]
  simp only [own, prod_mul_distrib, exp_half]
  exact (by intros; field_simp : ∀ x y, Real.exp t * x * (C * (Real.exp t)⁻¹ * y) = C * (x * y)) _ _ |>.le

theorem exists_mean (h : IsNumbers (half r) δ) (top : 𝓕.Top δ) (ruzsa : 𝓕.Ruzsa δ) {H : P → ℝ} (c : IsConvex H) (big : 0 < (δ (cl H ^ (2 * half r))).re) :
    ∃ δ' : Cls P →ₗ[ℂ] ℂ, IsNumbers (half r) δ' ∧ (∀ t {k x}, x ∈ grade P k → δ' ((F.isMap t).pull x) = Real.exp (-(half r * t)) * δ' x) ∧ ∃ K ≠ 0, 𝓕.Formula δ' K := by
  obtain ⟨Δ, d, le⟩ := F.exists_le_pow h fun _ : Fin (2 * half r) => c
  obtain ⟨K, ne, f⟩ := Parts.exists_formula top ruzsa d (big.trans_le (by simpa [Parts.pull_cl] using le (f := id) ⟨id, id⟩))
  obtain ⟨M⟩ : Nonempty (Mean ℝ) := inferInstance
  have pos {k x} (m : x ∈ grade P k) (l : ∀ t, 0 ≤ (δ ((F.isMap t).pull x)).re) : 0 ≤ (M.lim fun t => F.moved δ t x).re :=
    M.nonneg (F.bounded h ruzsa m) fun t => (mul_nonneg (Real.exp_pos _).le (l t)).trans_eq (Complex.re_ofReal_mul ..).symm
  refine ⟨M.lim ∘ₗ .pi (F.moved δ), ⟨fun x => ?_, fun m ne => ?_, fun a z c => ?_, fun c => ?_, h.signed.imp fun e s => ?_⟩, fun s k x m => ?_, K, ne, fun j x y a b => ?_⟩
  · exact (congrArg M.lim (funext fun t => by simp [moved_apply, IsMap.pull_star, h.real, -Complex.ofReal_exp])).trans (M.lim_star _)
  · exact (congrArg M.lim (funext fun t => mul_eq_zero_of_right _ (h.graded ((F.isMap t).pull_mem_grade m) ne))).trans (M.lim_const 0)
  · exact pos (mul_mem_grade (cl_mem_grade a) (convex_mem c)) fun t => by
      simpa using h.nonneg ((F.isMap t).divisor a) (fun p => z (F.flow t p)) fun a => (F.isMap t).convex (c a)
  · exact pos (convex_mem c) fun t => by simpa using h.convex fun a => (F.isMap t).convex (c a)
  · refine signed_of_forall (f := F.moved δ) (by simp [half]) (fun t H ξ A _ α D Q w two sum cv m ad e => ?_) fun x m => M.nonneg (F.bounded h ruzsa m)
    simp only [moved_apply, Complex.re_ofReal_mul, mul_left_comm _ (Real.exp _), ← mul_sum, ← mul_neg (Real.exp _)]
    exact mul_le_mul_of_nonneg_left (s.pull (F.isMap t) two sum cv m ad e) (Real.exp_pos _).le
  · exact (congrArg M.lim (funext fun t => F.moved_pull t s x)).trans ((M.lim.map_smul _ _).trans (congrArg (_ * ·) (M.shift (F.bounded h ruzsa m) s)))
  · exact (congrArg M.lim (funext fun t => F.formula t f a b)).trans (M.lim_const _)

end Flows
end GaussianTensorProducts.Product
