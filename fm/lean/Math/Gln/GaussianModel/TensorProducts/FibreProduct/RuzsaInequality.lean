import Gln.GaussianModel.TensorProducts.FibreProduct.Lift
import Gln.GaussianModel.AllRanks.Limit.IntersectionPositivity

noncomputable section
namespace GaussianTensorProducts.Product
open Grand Grand.Limit Finset Filter Topology

attribute [local instance] ratField

section
variable {A : Type*} [CommRing A] [Algebra ℂ A] (F : A →ₗ[ℂ] ℂ) (H B : A) (k : ℕ)

theorem tendsto_pow : Tendsto (fun ε : ℝ => (F (((ε : ℂ) • H + B) ^ k)).re) (𝓝[>] 0) (𝓝 (F (B ^ k)).re) := by
  refine (Continuous.tendsto' ?_ 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  simp only [add_pow, smul_pow, smul_mul_assoc, map_sum, map_smul]; fun_prop

theorem tendsto_leading {x y : A} (a b : ℝ) (hx : x ^ 2 = 0) (hy : y ^ 2 = 0) :
    Tendsto (fun ε : ℝ => (F (((ε : ℂ) • H + ((a : ℂ) • x + (b : ℂ) • y)) ^ (k + 2))).re / ε ^ k) (𝓝[>] 0)
      (𝓝 ((k + 2).choose 2 * (2 * a * (F (x * y * H ^ k)).re) * b)) := by
  obtain ⟨B, e⟩ : ∃ B, B = (a : ℂ) • x + (b : ℂ) • y := ⟨_, rfl⟩
  have two : B ^ 2 = ((2 * a * b : ℝ) : ℂ) • (x * y) := by
    simp only [e, add_sq, smul_pow, hx, hy]; simp [Algebra.smul_def, map_ofNat]; ring
  have three : B ^ 3 = 0 := by
    rw [pow_succ, two, e, smul_mul_assoc, mul_add, mul_smul_comm, mul_smul_comm, mul_right_comm x y x, mul_assoc x y, ← sq, ← sq, hx, hy]; simp
  have t : Continuous fun ε : ℝ => (k + 2).choose 2 * (F (B ^ 2 * H ^ k)).re + (k + 2) * ε * (F (B * H ^ (k + 1))).re + ε ^ 2 * (F (H ^ (k + 2))).re := by fun_prop
  refine ((t.tendsto' 0 _ ?_).mono_left nhdsWithin_le_nhds).congr' (eventually_mem_nhdsWithin.mono fun ε (p : 0 < ε) => ?_)
  · rw [two, smul_mul_assoc, map_smul, smul_eq_mul, Complex.re_ofReal_mul]; ring
  have zero (i : ℕ) : B ^ (i + 1 + 1 + 1) = 0 := pow_eq_zero_of_le (by omega) three
  dsimp only
  rw [← e, add_comm _ B, add_pow, sum_range_succ', sum_range_succ', sum_range_succ']
  simp only [zero, zero_mul, sum_const_zero, zero_add, ← nsmul_eq_mul', smul_pow, ← Complex.ofReal_pow, mul_smul_comm, map_add, map_nsmul, map_smul, smul_eq_mul,
    Complex.add_re, Complex.re_nsmul, Complex.re_ofReal_mul]
  simp
  field_simp; ring

end

variable {J : Type} {r : J → ℕ} [∀ j, NeZero (r j)] {P Q : Type} [Divisors P] {n k : ℕ}

theorem cl_pole_sq {u : P → ℝ} (m : u ∈ units P) (a : ℝ) : cl (fun p => max (-u p) 0 / a) ^ 2 = 0 := by
  have d : IsDivisor u := .of_unit m
  have e := sub_eq_zero.1 ((cl_parts u).symm.trans (cl_unit m))
  have := cl_mul_cl (d.max .zero) (d.neg.max .zero) fun p => by simpa using le_total ..
  simp only [div_eq_inv_mul, cl_mul, smul_pow]
  rw [e] at this; rw [sq (cl _), this, smul_zero]

variable (P) in
def homogeneous : Submonoid (Cls P) := ⟨⟨{x | ∃ k, x ∈ grade P k}, fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, mul_mem_grade a b⟩⟩, _, one_mem_grade⟩

theorem cl_pow_mem {u : P → ℝ} (h : IsDivisor u) (k) : cl u ^ k ∈ grade P k := by simpa using prod_mem_grade (s := range k) fun _ _ => h

section
variable (Q) [Limit.Places n Q]

def legs : Cls Q := cl Limit.z * cl Limit.z'

theorem z_sq : cl (Limit.z (P := Q)) ^ 2 = 0 := cl_pole_sq (anomaly_mem_units 2) _
theorem z'_sq : cl (Limit.z' (P := Q)) ^ 2 = 0 := cl_pole_sq (mirror_G_mem_units _) _

variable {Q} in
theorem legs_mem [NeZero n] {y} (h : y ∈ grade Q (2 * (n - 1))) : legs Q * y ∈ grade Q (2 * n) :=
  (by have := NeZero.pos n; omega : 1 + 1 + 2 * (n - 1) = 2 * n) ▸ mul_mem_grade (mul_mem_grade (cl_mem_grade isConvex_z.isDivisor) (cl_mem_grade isConvex_z'.isDivisor)) h

end

variable (r P) in
structure Parts where
  c (j : J) : P → Chain (r j)
  Q : J → Type
  [inst : ∀ j, PlacesWithClasses (r j) (Q j)]
  chains (j : J) : IsChains (c j)
  factor (j : J) : IsFactor (Q j) (c j)
  o : J
  z_eq (j p) : (c j p).z = (c o p).z
  z'_eq (j p) : (c j p).mirror.z = (c o p).mirror.z
  fibre (j : J) : ∃ H : Q j → ℝ, IsConvex H ∧ num (cls (Limit.z (P := Q j)) * cls (Limit.z' (P := Q j)) * cls H ^ (2 * (r j - 1))) ≠ 0

attribute [instance] Parts.inst

namespace Parts
variable (𝓕 : Parts r P) (deg : Cls P →ₗ[ℂ] ℂ)

def pull (j) : Cls (𝓕.Q j) →ₐ[ℂ] Cls P := (𝓕.factor j).pull (𝓕.chains j)
def Z : Cls P := cl fun p => (𝓕.c 𝓕.o p).z
def Z' : Cls P := cl fun p => (𝓕.c 𝓕.o p).mirror.z

theorem pull_cl (j u) : 𝓕.pull j (cl u) = cl (lift (𝓕.c j) u) := IsFactor.pull_cl ..
theorem pull_z (j) : 𝓕.pull j (cl Limit.z) = 𝓕.Z := by simp only [pull_cl, (𝓕.factor j).lift_z, 𝓕.z_eq j, Z]
theorem pull_z' (j) : 𝓕.pull j (cl Limit.z') = 𝓕.Z' := by simp only [pull_cl, (𝓕.factor j).lift_z', 𝓕.z'_eq j, Z']
theorem pull_legs (j) : 𝓕.pull j (legs _) = 𝓕.Z * 𝓕.Z' := by rw [legs, map_mul, pull_z, pull_z']
theorem Z_sq : 𝓕.Z ^ 2 = 0 := by rw [← 𝓕.pull_z 𝓕.o, ← map_pow, z_sq, map_zero]
theorem Z'_sq : 𝓕.Z' ^ 2 = 0 := by rw [← 𝓕.pull_z' 𝓕.o, ← map_pow, z'_sq, map_zero]
theorem pull_mem {j x} (m : x ∈ grade (𝓕.Q j) k) : 𝓕.pull j x ∈ homogeneous P := ⟨_, IsFactor.pull_mem _ _ m⟩

theorem exists_ample (j) : ∃ H : 𝓕.Q j → ℝ, IsConvex H ∧ 0 < (factorDegree (legs _ * cl H ^ (2 * (r j - 1)))).re := (𝓕.fibre j).imp fun H ⟨c, ne⟩ => ⟨c, by
  simp only [factorDegree_apply, legs, map_mul, map_pow, toClass_cl c.isDivisor, toClass_cl (isConvex_z (P := 𝓕.Q j)).isDivisor, toClass_cl (isConvex_z' (P := 𝓕.Q j)).isDivisor]
  have m := mul_mem (mul_mem (isConvex_z (P := 𝓕.Q j)).mem_nef (isConvex_z' (P := 𝓕.Q j)).mem_nef) (pow_mem c.mem_nef (2 * (r j - 1)))
  exact (re_num_nonneg_of_nef m).lt_of_ne' fun e => ne (by rw [← ofReal_re_num (star_of_mem_nef m), e]; rfl)⟩

def Top : Prop := ∀ ⦃j x y t⦄, x ∈ grade (𝓕.Q j) (2 * r j) → y ∈ grade (𝓕.Q j) (2 * r j) → t ∈ homogeneous P →
  deg (𝓕.pull j x * t) * factorDegree y = deg (𝓕.pull j y * t) * factorDegree x

variable [Fintype J]

def Ruzsa : Prop := ∀ ⦃j⦄ ⦃A B : 𝓕.Q j → ℝ⦄ ⦃R : P → ℝ⦄, IsConvex A → IsConvex B → IsConvex R → 0 < (factorDegree (cl A ^ (2 * r j))).re →
  (deg ((𝓕.pull j (cl B) + cl R) ^ (2 * half r))).re ≤
    (deg ((𝓕.pull j (cl A) + cl R) ^ (2 * half r))).re / (factorDegree (cl A ^ (2 * r j))).re * (factorDegree ((cl A + cl B) ^ (2 * r j))).re

variable [DecidableEq J]

def Formula (K : ℂ) : Prop := ∀ ⦃j x⦄ ⦃y : ∀ i, Cls (𝓕.Q i)⦄, x ∈ grade (𝓕.Q j) (2 * r j) → (∀ i, y i ∈ grade (𝓕.Q i) (2 * (r i - 1))) →
  deg (𝓕.pull j x * ∏ i ∈ univ.erase j, 𝓕.pull i (y i)) = K * factorDegree x * ∏ i ∈ univ.erase j, factorDegree (legs _ * y i)

variable {𝓕 deg}

theorem Top.exists_formula (top : 𝓕.Top deg) : ∃ K, 𝓕.Formula deg K ∧ (K = 0 → ∀ H : ∀ j, 𝓕.Q j → ℝ, (∀ j, IsConvex (H j)) →
    deg (𝓕.Z * 𝓕.Z' * (∑ j, 𝓕.pull j (cl (H j))) ^ ∑ j, 2 * (r j - 1)) = 0) := by
  have this (j) : ∃ b ∈ grade (𝓕.Q j) (2 * (r j - 1)), factorDegree (legs _ * b) = 1 := by
    obtain ⟨H, c, p⟩ := 𝓕.exists_ample j
    refine ⟨_, Submodule.smul_mem _ (factorDegree (legs _ * cl H ^ (2 * (r j - 1))))⁻¹ (cl_pow_mem c.isDivisor _), ?_⟩
    rw [mul_smul_comm, map_smul]; exact inv_mul_cancel₀ (Complex.ne_zero_of_re_pos p)
  choose b mem one using this
  have step {j x t} (m : x ∈ grade (𝓕.Q j) (2 * r j)) (h : t ∈ homogeneous P) : deg (𝓕.pull j x * t) = deg (𝓕.Z * 𝓕.Z' * 𝓕.pull j (b j) * t) * factorDegree x := by
    simpa only [one, mul_one, map_mul, pull_legs] using top m (legs_mem (mem j)) h
  have all {y : ∀ i, Cls (𝓕.Q i)} (m : ∀ i, y i ∈ grade (𝓕.Q i) (2 * (r i - 1))) (s : Finset J) : ∀ t ∈ homogeneous P,
      deg (𝓕.Z * 𝓕.Z' * t * ∏ i ∈ s, 𝓕.pull i (y i)) = deg (𝓕.Z * 𝓕.Z' * t * ∏ i ∈ s, 𝓕.pull i (b i)) * ∏ i ∈ s, factorDegree (legs _ * y i) := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons j s _ ih =>
      intro t h
      have a := step (legs_mem (m j)) (mul_mem h (prod_mem (t := s) fun i _ => 𝓕.pull_mem (m i)))
      have b := ih _ (mul_mem (𝓕.pull_mem (mem j)) h)
      simp only [prod_cons, map_mul, pull_legs, mul_assoc, mul_left_comm t] at a b ⊢
      rw [a, b]; ring
  have formula : 𝓕.Formula deg (deg (𝓕.Z * 𝓕.Z' * ∏ i, 𝓕.pull i (b i))) := fun j x y a m => by
    rw [step a (prod_mem fun i _ => 𝓕.pull_mem (m i)), all m _ _ (𝓕.pull_mem (mem j)), mul_assoc (𝓕.Z * _), mul_prod_erase _ (fun i => 𝓕.pull i (b i)) (mem_univ j)]; ring
  refine ⟨_, formula, fun zero H c => ?_⟩
  have m (j k) := cl_pow_mem (c j).isDivisor k
  rw [sum_pow_eq_sum_piAntidiag, mul_sum, map_sum]
  refine sum_eq_zero fun a h => ?_
  rw [mul_left_comm, ← nsmul_eq_mul, map_nsmul]
  refine smul_eq_zero_of_right _ ?_
  simp only [← map_pow]
  by_cases! le : ∀ j, a j ≤ 2 * (r j - 1)
  · obtain rfl : a = _ := funext fun j => (sum_eq_sum_iff_of_le fun j _ => le j).1 (mem_piAntidiag.1 h).1 j (mem_univ j)
    rw [← mul_prod_erase _ _ (mem_univ 𝓕.o), ← mul_assoc, ← 𝓕.pull_legs 𝓕.o, ← map_mul, formula (legs_mem (m ..)) fun _ => m .., zero, zero_mul, zero_mul]
  obtain ⟨j, lt⟩ := le
  obtain ⟨k, e⟩ := Nat.exists_eq_add_of_le (show 2 * r j - 1 ≤ a j by omega)
  have := step ((by have := NeZero.pos (r j); omega : 1 + (2 * r j - 1) = 2 * r j) ▸ mul_mem_grade (cl_mem_grade (isConvex_z' (P := 𝓕.Q j)).isDivisor) (m j _))
    (mul_mem (𝓕.pull_mem (cl_mem_grade (isConvex_z (P := 𝓕.Q j)).isDivisor)) (mul_mem (𝓕.pull_mem (m j k)) (prod_mem (t := univ.erase j) fun i _ => 𝓕.pull_mem (m i (a i)))))
  have null (x y) : 𝓕.Z * 𝓕.Z' * x * (𝓕.Z * y) = 0 := by linear_combination 𝓕.Z' * x * y * 𝓕.Z_sq
  rw [pull_z, null, map_zero, zero_mul, map_mul (𝓕.pull j), pull_z'] at this
  rw [← mul_prod_erase _ _ (mem_univ j), e, pow_add, map_mul (𝓕.pull j), ← this]; congr 1; ring

theorem Ruzsa.many (h : 𝓕.Ruzsa deg) {A B : ∀ j, 𝓕.Q j → ℝ} (a : ∀ j, IsConvex (A j)) (b : ∀ j, IsConvex (B j)) (pos : ∀ j, 0 < (factorDegree (cl (A j) ^ (2 * r j))).re)
    (s : Finset J) {R : P → ℝ} (c : IsConvex R) : (deg ((∑ j ∈ s, 𝓕.pull j (cl (B j)) + cl R) ^ (2 * half r))).re ≤
      (deg ((∑ j ∈ s, 𝓕.pull j (cl (A j)) + cl R) ^ (2 * half r))).re * ∏ j ∈ s, (factorDegree ((cl (A j) + cl (B j)) ^ (2 * r j))).re / (factorDegree (cl (A j) ^ (2 * r j))).re := by
  induction s using Finset.cons_induction generalizing R with
  | empty => simp
  | cons j s _ ih =>
    have x := h (a j) (b j) ((IsConvex.sum (s := s) fun i _ => (𝓕.factor i).convex (b i)).add c) (pos j)
    have y := ih (((𝓕.factor j).convex (a j)).add c)
    have p : 0 ≤ (factorDegree ((cl (A j) + cl (B j)) ^ (2 * r j))).re := by
      rw [← cl_add, factorDegree_apply, map_pow, toClass_cl ((a j).add (b j)).isDivisor]
      exact re_num_nonneg_of_nef (pow_mem ((a j).add (b j)).mem_nef _)
    simp only [cl_add, cl_sum, ← pull_cl, add_left_comm _ (𝓕.pull j (cl (A j)))] at x y
    simp only [sum_cons, prod_cons, add_assoc]
    exact x.trans ((mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right y (pos j).le) p).trans_eq (by ring))

theorem Ruzsa.exists_le (h : 𝓕.Ruzsa deg) : ∃ (H : ∀ j, 𝓕.Q j → ℝ) (C : ℝ), (∀ j, IsConvex (H j)) ∧ ∀ b > (0 : ℝ), ∀ Δ : ∀ j, 𝓕.Q j → ℝ, (∀ j, IsConvex (Δ j)) →
    (deg ((∑ j, 𝓕.pull j (cl (Δ j))) ^ (2 * half r))).re ≤ (deg (𝓕.Z * 𝓕.Z' * (∑ j, 𝓕.pull j (cl (H j))) ^ ∑ j, 2 * (r j - 1))).re * C * b *
      ∏ j, (factorDegree ((cl Limit.z + (b : ℂ) • cl Limit.z' + cl (Δ j)) ^ (2 * r j))).re / b := by
  choose H c pos using 𝓕.exists_ample
  have two (j) : 2 * (r j - 1) + 2 = 2 * r j := by have := NeZero.pos (r j); omega
  have total : ∑ j, 2 * (r j - 1) + 2 = 2 * half r := by rw [← mul_sum, half]; ring
  refine ⟨H, (2 * half r).choose 2 * 2 * Fintype.card J ^ 2 / ∏ j, (2 * r j).choose 2 * (2 * (factorDegree (legs _ * cl (H j) ^ (2 * (r j - 1)))).re), c, fun b p Δ d => ?_⟩
  have x := tendsto_leading deg (∑ j, 𝓕.pull j (cl (H j))) (∑ j, 2 * (r j - 1)) (Fintype.card J) (Fintype.card J * b) 𝓕.Z_sq 𝓕.Z'_sq
  have y (j) := tendsto_leading factorDegree (cl (H j)) (2 * (r j - 1)) 1 b (z_sq (𝓕.Q j)) (z'_sq (𝓕.Q j))
  simp only [two, total, Complex.ofReal_one, one_smul, mul_one, ← legs.eq_1] at x y
  have q (j) : 0 < (2 * r j).choose 2 * (2 * (factorDegree (legs _ * cl (H j) ^ (2 * (r j - 1)))).re) * b := by
    have := pos j; have := Nat.choose_pos (two j ▸ le_add_self : 2 ≤ 2 * r j); positivity
  have t := x.mul (tendsto_finsetProd univ fun j _ => (tendsto_pow factorDegree (cl (H j)) (cl Limit.z + (b : ℂ) • cl Limit.z' + cl (Δ j)) (2 * r j)).div (y j) (q j).ne')
  refine (ge_of_tendsto t ?_).trans_eq (by simp only [prod_div_distrib, prod_mul_distrib]; ring)
  filter_upwards [eventually_mem_nhdsWithin, eventually_all.2 fun j => (y j).eventually_const_lt (q j)] with ε (e : 0 < ε) big
  have := h.many (fun j => ((c j).const_mul e.le).add (isConvex_z.add (isConvex_z'.const_mul p.le))) d
    (fun j => by simpa only [cl_add, cl_mul] using (div_pos_iff_of_pos_right (pow_pos e _)).1 (big j)) univ .zero
  simp only [cl_zero, add_zero, cl_add, cl_mul, map_add, map_smul, pull_z, pull_z', sum_add_distrib, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    add_assoc] at this
  refine this.trans_eq ?_
  simp only [Pi.div_apply, prod_div_distrib, prod_pow_eq_pow_sum, ← smul_sum, Complex.ofReal_mul, Complex.ofReal_natCast, add_assoc]
  field_simp

theorem exists_formula (top : 𝓕.Top deg) (h : 𝓕.Ruzsa deg) {Δ : ∀ j, 𝓕.Q j → ℝ} (d : ∀ j, IsConvex (Δ j))
    (big : 0 < (deg ((∑ j, 𝓕.pull j (cl (Δ j))) ^ (2 * half r))).re) : ∃ K ≠ 0, 𝓕.Formula deg K :=
  let ⟨H, _, c, l⟩ := h.exists_le
  top.exists_formula.imp fun _ ⟨f, z⟩ => ⟨fun e => big.not_ge ((l 1 one_pos Δ d).trans_eq (by simp [z e H c])), f⟩

end Parts
end GaussianTensorProducts.Product
