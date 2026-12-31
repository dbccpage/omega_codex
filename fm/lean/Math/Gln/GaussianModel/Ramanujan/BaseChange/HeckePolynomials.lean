import Gln.GaussianModel.Ramanujan.Automorphic.HeckeLatticeSums

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Change
open MvPolynomial RamanujanBound.Lat
variable {n d e j : ℕ}

abbrev Hecke (n : ℕ) := MvPolynomial (Fin n) ℂ

def value (α : Fin n → ℂ) : Hecke n →ₐ[ℂ] ℂ := aeval fun j => esym α (j.1 + 1)

abbrev HasDegree (d : ℕ) (h : Hecke n) : Prop := IsWeightedHomogeneous (fun j : Fin n => j.1 + 1) h d

structure Small (d : ℕ) (h : Hecke n) : Prop where
  degree : HasDegree d h
  le (α : Fin n → ℂ) : (∀ i, ‖α i‖ = 1) → ‖value α h‖ ≤ 1

variable {h h' : Hecke n} {α : Fin n → ℂ}

theorem Small.mul (s : Small d h) (t : Small e h') : Small (d + e) (h * h') :=
  ⟨s.1.mul t.1, fun α u => by rw [map_mul, norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (s.2 α u)).trans (t.2 α u)⟩

theorem Small.pow (s : Small d h) (k : ℕ) : Small (d * k) (h ^ k) := by
  induction k with
  | zero => exact ⟨isWeightedHomogeneous_one .., by simp⟩
  | succ k ih => exact ih.mul s

variable (n) in
def gen : ℕ → Hecke n
  | 0 => 1
  | j + 1 => if l : j < n then X ⟨j, l⟩ else 0

theorem gen_succ (j : Fin n) : gen n (j + 1) = X j := by simp [gen]

@[simp] theorem value_gen : value α (gen n j) = esym α j := by
  rcases j with _ | j
  · simp [gen, esym]
  by_cases l : j < n
  · simp [gen, l, value]
  · rw [esym, Finset.powersetCard_eq_empty.2 (by simp; omega)]; simp [gen, l]

theorem degree_gen : HasDegree j (gen n j) := by
  rcases j with _ | j
  · exact isWeightedHomogeneous_one ..
  rw [gen]; split_ifs with l
  exacts [isWeightedHomogeneous_X ℂ _ (⟨j, l⟩ : Fin n), isWeightedHomogeneous_zero ..]

def square : Hecke n →ₐ[ℂ] Hecke n := aeval fun j =>
  ∑ i ∈ .range (2 * (j.1 + 1) + 1), C ((-1) ^ (j.1 + 1 + i)) * (gen n i * gen n (2 * (j.1 + 1) - i))

section
variable (O : Type) {K : Type} [CommRing O] [Field K] [Algebra O K] [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K]
  [Finite (IsLocalRing.ResidueField O)]

def step (j : ℕ) : Module.End ℂ (Lat O K n → ℂ) :=
  ((√(residues O : ℝ) : ℝ) ^ (j * (n - j)) : ℂ)⁻¹ • LinearMap.pi fun A => ∑ B ∈ down j A, LinearMap.proj B

theorem step_apply (f : Lat O K n → ℂ) (A) : step O j f A = ((√(residues O : ℝ) : ℝ) ^ (j * (n - j)) : ℂ)⁻¹ * ∑ B ∈ down j A, f B := by
  simp [step]

theorem sum_down_comm (f : Lat O K n → ℂ) (i j A) : ∑ B ∈ down i A, ∑ C ∈ down j B, f C = ∑ B ∈ down j A, ∑ C ∈ down i B, f C := by
  by_cases h : n < i ∨ n < j
  · obtain h | h := h <;> simp [down_of_lt h]
  have key {i j} (p : i ≤ n) (q : j ≤ n) : ∑ B ∈ down i A, ∑ C ∈ down j B, f C =
      ∑ B ∈ up (n - i) ((A.scale 1).scale 1), ∑ C ∈ up (n - j) B, f C := by
    simp only [down_eq_up (Nat.add_sub_of_le p), down_eq_up (Nat.add_sub_of_le q)]
    exact Finset.sum_bijective (scale 1) (MulAction.bijective _) (fun _ => smul_mem_up.symm) fun _ _ => rfl
  rw [key, key, sum_up_comm] <;> omega

open scoped IsMulCommutative in
variable (K n) in
theorem exists_act : ∃ a : Hecke n →ₐ[ℂ] Module.End ℂ (Lat O K n → ℂ), ∀ j, a (X j) = step O (j.1 + 1) := by
  have := Algebra.isMulCommutative_adjoin ℂ (s := .range (step O (K := K) (n := n))) (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ -
    refine LinearMap.ext fun f => funext fun A => ?_
    simp only [Module.End.mul_apply, step_apply, ← Finset.mul_sum]
    rw [sum_down_comm, mul_left_comm])
  exact ⟨(Algebra.adjoin ℂ (.range (step O (K := K) (n := n)))).val.comp (aeval fun j => ⟨_, Algebra.subset_adjoin ⟨j.1 + 1, rfl⟩⟩), by simp⟩

def act : Hecke n →ₐ[ℂ] Module.End ℂ (Lat O K n → ℂ) := (exists_act n O K).choose

@[simp] theorem act_X (j : Fin n) : act O (K := K) (X j) = step O (j.1 + 1) := (exists_act n O K).choose_spec j

@[simp] theorem act_gen : act O (K := K) (gen n j) = step O j := by
  rcases j with _ | j
  · exact LinearMap.ext fun f => funext fun A => by simp [gen, step_apply]
  rw [gen]; split_ifs with l
  · simp
  · exact LinearMap.ext fun f => funext fun A => by simp [step_apply, down_of_lt (show n < j + 1 by omega)]

def atOne (h : Hecke n) (m : ℤ) : (GL (Fin n) K → ℂ) →ₗ[ℂ] ℂ :=
  LinearMap.proj ((std O K n).scale (-m)) ∘ₗ act O h ∘ₗ LinearMap.funLeft ℂ ℂ Lat.rep

def Spherical (f : GL (Fin n) K → ℂ) : Prop := ∀ k : GL (Fin n) K, k • std O K n = std O K n → ∀ g, f (g * k) = f g

end

open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp in
def hecke {E : Type} [Field E] [NumberField E] (v : Place E) (h : Hecke n) (m : ℤ) (φ : GA n E → ℂ) (g : GA n E) : ℂ :=
  atOne (v.adicCompletionIntegers E) h m fun x => φ (g * matrixAt v x)

end RamanujanBound.Change
