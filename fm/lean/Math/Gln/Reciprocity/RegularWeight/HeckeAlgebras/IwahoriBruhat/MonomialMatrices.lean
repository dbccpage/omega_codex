import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.RelationsAndIntertwiners
import Gln.Reciprocity.RegularWeight.Adeles.UnitaryGroup.FixedPoints
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Data.Finset.Image
import Mathlib.Algebra.Group.Subgroup.Defs
section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace MonomialMatrixDichotomy
open EichlerShimuraIwahori.IwahoriHeckeStatements EichlerShimuraIwahori.KernelConvolutionRepresentatives EichlerShimuraIwahori.IwahoriSubgroupMembership EichlerShimuraIwahori.ResidueClassRepresentatives EichlerShimuraIwahori.DiagonalConjugationEntries EichlerShimuraIwahori.ElementaryUnipotentIwahori EichlerShimuraIwahori.SimpleReflectionDoubleCoset
variable {K : Type} [Field K] {L : DiscretelyValuedFieldData K} {m : ℕ}

theorem permMatrixGL_val_apply (σ : Equiv.Perm (Fin m)) (a b : Fin m) :
    ((permutationElementGL (K := K) m σ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) a b = if σ⁻¹ a = b then 1 else 0 := by
  rw [← mul_one ((permutationElementGL (K := K) m σ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K), permMatrixGL_mul_apply, Matrix.one_apply]

theorem permMatrixGL_mul₂ (σ τ : Equiv.Perm (Fin m)) : permutationElementGL (K := K) m σ * permutationElementGL m τ = permutationElementGL m (σ * τ) := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  rw [Units.val_mul, permMatrixGL_mul_apply, permMatrixGL_val_apply, permMatrixGL_val_apply, mul_inv_rev, Equiv.Perm.mul_apply]

theorem permMatrixGL_one₂ : permutationElementGL (K := K) m 1 = 1 := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  rw [permMatrixGL_val_apply, Units.val_one, Matrix.one_apply, inv_one, Equiv.Perm.one_apply]

theorem diagG_mul_permMatrix (d : Fin m → Kˣ) (σ : Equiv.Perm (Fin m)) :
    diagonalUnitGL m d * permutationElementGL m σ = permutationElementGL m σ * diagonalUnitGL m (fun a => d (σ a)) := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  rw [Units.val_mul, Units.val_mul, permMatrixGL_mul_apply, diagonalUnitGL_val, diagonalUnitGL_val, Matrix.diagonal_mul, permMatrixGL_val_apply,
    Matrix.diagonal_apply]
  by_cases h : σ⁻¹ a = b
  · subst h; simp
  · rw [if_neg h, if_neg h, mul_zero]

theorem conj_val {i : ℕ} (hi : i + 1 < m) (π : Equiv.Perm (Fin m)) (d : Fin m → Kˣ) (c : K) (a b : Fin m) :
    (((permutationElementGL m π * diagonalUnitGL m d * simpleRootUnipotent i c * (permutationElementGL m π * diagonalUnitGL m d)⁻¹ : GL (Fin m) K)) : Matrix (Fin m) (Fin m) K) a b =
      (1 : Matrix (Fin m) (Fin m) K) a b +
        if π⁻¹ a = iF hi ∧ π⁻¹ b = succIndex hi then (d (iF hi) : K) * c * ((d (succIndex hi))⁻¹ : Kˣ) else 0 := by
  have e : permutationElementGL m π * diagonalUnitGL m d * simpleRootUnipotent i c * (permutationElementGL m π * diagonalUnitGL m d)⁻¹ =
      permutationElementGL m π * (diagonalUnitGL m d⁻¹⁻¹ * simpleRootUnipotent i c * diagonalUnitGL m d⁻¹) * permutationElementGL m π⁻¹ := by
    rw [mul_inv_rev, diagonalUnitGL_inv, permMatrixGL_inv, inv_inv]; group
  rw [e, Units.val_mul, Units.val_mul, mul_permMatrix_apply, permMatrixGL_mul_apply, Units.val_mul, Units.val_mul,
    diag_conj_val (d⁻¹) ((simpleRootUnipotent i c : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) (π⁻¹ a) (π⁻¹ b), simpleRootUnipotent, blockUnipotent_val,
    Matrix.add_apply, upperRightBlock_simpleRoot_apply]
  by_cases hab : a = b
  · subst hab
    have : ¬ ((π⁻¹ a : ℕ) = i ∧ (π⁻¹ a : ℕ) = i + 1) := fun h => by omega
    rw [if_neg this, Matrix.one_apply_eq, Matrix.one_apply_eq, if_neg fun h => by
      have := congrArg Fin.val (h.1.symm.trans h.2); simp [iF, succIndex] at this]
    simp
  · have hab' : π⁻¹ a ≠ π⁻¹ b := fun h => hab (by simpa using congrArg π h)
    rw [Matrix.one_apply_ne hab', Matrix.one_apply_ne hab, zero_add, zero_add]
    by_cases h : (π⁻¹ a : ℕ) = i ∧ (π⁻¹ b : ℕ) = i + 1
    · have h' : π⁻¹ a = iF hi ∧ π⁻¹ b = succIndex hi := ⟨Fin.ext h.1, Fin.ext h.2⟩
      rw [if_pos h, if_pos h', h'.1, h'.2]
      simp [Units.val_inv_eq_inv_val]
    · have h' : ¬ (π⁻¹ a = iF hi ∧ π⁻¹ b = succIndex hi) := fun h2 => h ⟨congrArg Fin.val h2.1, congrArg Fin.val h2.2⟩
      rw [if_neg h, if_neg h']; simp


variable (L) in
theorem conj_mem {i : ℕ} (hi : i + 1 < m) (π : Equiv.Perm (Fin m)) (d : Fin m → Kˣ) {c : K} (hc : c ∈ L.O)
    (h1 : (d (iF hi) : K) * ((d (succIndex hi))⁻¹ : Kˣ) ∈ L.O)
    (h2 : π (succIndex hi) < π (iF hi) → PiD L ((d (iF hi) : K) * ((d (succIndex hi))⁻¹ : Kˣ))) :
    permutationElementGL m π * diagonalUnitGL m d * simpleRootUnipotent i c * (permutationElementGL m π * diagonalUnitGL m d)⁻¹ ∈ iwahoriSubgroup L m := by
  have hinv : (permutationElementGL m π * diagonalUnitGL m d * simpleRootUnipotent i c * (permutationElementGL m π * diagonalUnitGL m d)⁻¹)⁻¹ =
      permutationElementGL m π * diagonalUnitGL m d * simpleRootUnipotent i (-c) * (permutationElementGL m π * diagonalUnitGL m d)⁻¹ := by
    rw [← simpleRootUnipotent_inv]; group
  have key : ∀ c' ∈ L.O, (d (iF hi) : K) * c' * ((d (succIndex hi))⁻¹ : Kˣ) ∈ L.O := fun c' hc' => by
    rw [mul_right_comm]; exact Subring.mul_mem _ h1 hc'
  refine mem_iwahoriSubgroup_of_inv_integral _ (fun a b => ?_) (fun a b => ?_) (fun a b hab => ?_)
  · rw [conj_val hi]
    refine Subring.add_mem _ (one_int a b) ?_
    split_ifs
    · exact key c hc
    · exact Subring.zero_mem _
  · rw [hinv, conj_val hi]
    refine Subring.add_mem _ (one_int a b) ?_
    split_ifs
    · exact key (-c) (Subring.neg_mem _ hc)
    · exact Subring.zero_mem _
  · show PiD L _
    rw [conj_val hi, Matrix.one_apply_ne (ne_of_lt hab).symm, zero_add]
    split_ifs with h
    · have ha : a = π (iF hi) := by rw [← h.1]; simp
      have hb : b = π (succIndex hi) := by rw [← h.2]; simp
      rw [ha, hb] at hab
      rw [mul_right_comm]; exact uniformizer_dvd_mul_right hc (h2 hab)
    · exact uniformizer_dvd_zero

theorem zmem {n : ℤ} (hn : 0 ≤ n) {u : Kˣ} (hu : (u : K) ∈ L.O) : ((L.ϖ ^ n * u : Kˣ) : K) ∈ L.O := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  rw [Units.val_mul, zpow_natCast, Units.val_pow_eq_pow_val]
  exact Subring.mul_mem _ (Subring.pow_mem _ L.ϖ_mem _) hu

theorem piD_zpow_mul_unit {n : ℤ} (hn : 1 ≤ n) {u : Kˣ} (hu : (u : K) ∈ L.O) : PiD L ((L.ϖ ^ n * u : Kˣ) : K) := by
  unfold PiD
  have : ((L.ϖ ^ n * u : Kˣ) : K) * ((L.ϖ⁻¹ : Kˣ) : K) = ((L.ϖ ^ (n - 1) * u : Kˣ) : K) := by
    rw [← Units.val_mul, zpow_sub_one, mul_right_comm]
  rw [this]; exact zmem (by omega) hu

variable (L) in
theorem mem_integers_or_inv_mem_integers (r : Kˣ) (b : Prop) :
    ((r : K) ∈ L.O ∧ (b → PiD L (r : K))) ∨ (((r⁻¹ : Kˣ) : K) ∈ L.O ∧ (¬ b → PiD L ((r⁻¹ : Kˣ) : K))) := by
  obtain ⟨n, u, hu, hu', e⟩ := L.val (r : K) r.ne_zero
  have er : r = L.ϖ ^ n * u := Units.ext (by rw [Units.val_mul]; exact e)
  have er' : r⁻¹ = L.ϖ ^ (-n) * u⁻¹ := by rw [er, mul_inv, zpow_neg, mul_comm]
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · right; rw [er']
    exact ⟨zmem (by omega) hu', fun _ => piD_zpow_mul_unit (by omega) hu'⟩
  · by_cases hb : b
    · right; rw [er']; exact ⟨zmem (by omega) hu', fun h => absurd hb h⟩
    · left; rw [er]; exact ⟨zmem (by omega) hu, fun h => absurd h hb⟩
  · left; rw [er]; exact ⟨zmem (by omega) hu, fun _ => piD_zpow_mul_unit (by omega) hu⟩

theorem monomial_mul_simpleReflectionGL {i : ℕ} (hi : i + 1 < m) (π : Equiv.Perm (Fin m)) (d : Fin m → Kˣ) :
    permutationElementGL m π * diagonalUnitGL m d * simpleReflectionGL (K := K) m i = permutationElementGL m (π * sig hi) * diagonalUnitGL m (fun a => d (sig hi a)) := by
  rw [simpleReflectionGL_eq hi, mul_assoc, diagG_mul_permMatrix, ← mul_assoc, permMatrixGL_mul₂]

variable (L) in
theorem monomial_conj_mem_iwahori_dichotomy {i : ℕ} (hi : i + 1 < m) (π : Equiv.Perm (Fin m)) (d : Fin m → Kˣ) :
    (∀ c ∈ L.O, permutationElementGL m π * diagonalUnitGL m d * simpleRootUnipotent i c * (permutationElementGL m π * diagonalUnitGL m d)⁻¹ ∈ iwahoriSubgroup L m) ∨
    ∀ c ∈ L.O, (permutationElementGL m π * diagonalUnitGL m d * simpleReflectionGL m i) * simpleRootUnipotent i c * (permutationElementGL m π * diagonalUnitGL m d * simpleReflectionGL m i)⁻¹ ∈ iwahoriSubgroup L m := by
  have e1 : sig hi (iF hi) = succIndex hi := Equiv.swap_apply_left _ _
  have e2 : sig hi (succIndex hi) = iF hi := Equiv.swap_apply_right _ _
  rcases mem_integers_or_inv_mem_integers L (d (iF hi) * (d (succIndex hi))⁻¹) (π (succIndex hi) < π (iF hi)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; intro c hc
    rw [Units.val_mul] at h1 h2
    exact conj_mem L hi π d hc h1 h2
  · right; intro c hc
    rw [monomial_mul_simpleReflectionGL hi]
    have e3 : (((d (iF hi) * (d (succIndex hi))⁻¹)⁻¹ : Kˣ) : K) = (d (succIndex hi) : K) * ((d (iF hi))⁻¹ : Kˣ) := by
      rw [mul_inv, inv_inv, Units.val_mul, mul_comm]
    rw [e3] at h1 h2
    refine conj_mem L hi _ _ hc (by rw [e1, e2]; exact h1) fun h => ?_
    rw [e1, e2]
    simp only [Equiv.Perm.mul_apply, e1, e2] at h
    exact h2 (lt_asymm h)

end MonomialMatrixDichotomy
end Classicality
end
end
section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Classicality
namespace MonomialConjugationNormalizer
open EichlerShimuraIwahori.IwahoriHeckeStatements EichlerShimuraIwahori.KernelConvolutionRepresentatives EichlerShimuraIwahori.IwahoriSubgroupMembership EichlerShimuraIwahori.ResidueClassRepresentatives EichlerShimuraIwahori.DiagonalConjugationEntries EichlerShimuraIwahori.ElementaryUnipotentIwahori EichlerShimuraIwahori.SimpleReflectionDoubleCoset MonomialMatrixDichotomy
variable {K : Type} [Field K] {L : DiscretelyValuedFieldData K} {m : ℕ}

theorem mono_conj_val (e : Fin m → Kˣ) (ρ : Equiv.Perm (Fin m)) (g : GL (Fin m) K) (a b : Fin m) :
    ((diagonalUnitGL m e * permutationElementGL m ρ * g * (diagonalUnitGL m e * permutationElementGL m ρ)⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) a b =
      (e a : K) * (g : Matrix (Fin m) (Fin m) K) (ρ⁻¹ a) (ρ⁻¹ b) * ((e b)⁻¹ : Kˣ) := by
  have h : diagonalUnitGL m e * permutationElementGL m ρ * g * (diagonalUnitGL m e * permutationElementGL m ρ)⁻¹ =
      diagonalUnitGL m e⁻¹⁻¹ * (permutationElementGL m ρ * g * permutationElementGL m ρ⁻¹) * diagonalUnitGL m e⁻¹ := by
    rw [mul_inv_rev, diagonalUnitGL_inv, permMatrixGL_inv, inv_inv]; group
  rw [h, Units.val_mul, Units.val_mul, diag_conj_val, Units.val_mul, Units.val_mul, mul_permMatrix_apply, permMatrixGL_mul_apply]
  simp

theorem zO {k : ℤ} (hk : 0 ≤ k) : ((L.ϖ ^ k : Kˣ) : K) ∈ L.O := by
  simpa using zmem (L := L) hk (u := 1) (by simpa using Subring.one_mem L.O)

theorem uniformizer_zpow_divisible {k : ℤ} (hk : 1 ≤ k) : PiD L ((L.ϖ ^ k : Kˣ) : K) := by
  simpa using piD_zpow_mul_unit (L := L) hk (u := 1) (by simpa using Subring.one_mem L.O)

theorem uniformizer_zpow_mul_inv (k k' : ℤ) : ((L.ϖ ^ k : Kˣ) : K) * (((L.ϖ ^ k')⁻¹ : Kˣ) : K) = ((L.ϖ ^ (k - k') : Kˣ) : K) := by
  rw [← Units.val_mul, zpow_sub]

variable (L) in
theorem nrm (k : Fin m → ℤ) (ρ : Equiv.Perm (Fin m))
    (h1 : ∀ a b, ¬ ρ⁻¹ b < ρ⁻¹ a → 0 ≤ k a - k b ∧ (b < a → 1 ≤ k a - k b))
    (h2 : ∀ a b, ρ⁻¹ b < ρ⁻¹ a → 0 ≤ k a - k b + 1 ∧ (b < a → 0 ≤ k a - k b))
    {g : GL (Fin m) K} (hg : g ∈ iwahoriSubgroup L m) :
    diagonalUnitGL m (fun a => L.ϖ ^ k a) * permutationElementGL m ρ * g * (diagonalUnitGL m (fun a => L.ϖ ^ k a) * permutationElementGL m ρ)⁻¹ ∈ iwahoriSubgroup L m := by
  have hint : ∀ g ∈ iwahoriSubgroup L m, hasIntegralEntries₂ L m ((diagonalUnitGL m (fun a => L.ϖ ^ k a) * permutationElementGL m ρ * g *
      (diagonalUnitGL m (fun a => L.ϖ ^ k a) * permutationElementGL m ρ)⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) := fun g hg a b => by
    rw [mono_conj_val, mul_right_comm, uniformizer_zpow_mul_inv]
    by_cases hab : ρ⁻¹ b < ρ⁻¹ a
    · have e2 : ((L.ϖ ^ (k a - k b) : Kˣ) : K) * (g : Matrix (Fin m) (Fin m) K) (ρ⁻¹ a) (ρ⁻¹ b) =
          ((L.ϖ ^ (k a - k b + 1) : Kˣ) : K) * ((g : Matrix (Fin m) (Fin m) K) (ρ⁻¹ a) (ρ⁻¹ b) * ((L.ϖ⁻¹ : Kˣ) : K)) := by
        rw [zpow_add_one, Units.val_mul, mul_mul_mul_comm, Units.mul_inv, mul_one]
      rw [e2]; exact Subring.mul_mem _ (zO (h2 a b hab).1) (mem_low hg _ _ hab)
    · exact Subring.mul_mem _ (zO (h1 a b hab).1) (mem_int hg _ _)
  refine mem_iwahoriSubgroup_of_inv_integral _ (hint g hg) ?_ fun a b hba => ?_
  · have : (diagonalUnitGL m (fun a => L.ϖ ^ k a) * permutationElementGL m ρ * g * (diagonalUnitGL m (fun a => L.ϖ ^ k a) * permutationElementGL m ρ)⁻¹)⁻¹ =
        diagonalUnitGL m (fun a => L.ϖ ^ k a) * permutationElementGL m ρ * g⁻¹ * (diagonalUnitGL m (fun a => L.ϖ ^ k a) * permutationElementGL m ρ)⁻¹ := by group
    rw [this]; exact hint _ ((iwahoriSubgroup L m).inv_mem hg)
  · show PiD L _
    rw [mono_conj_val, mul_right_comm, uniformizer_zpow_mul_inv]
    by_cases hab : ρ⁻¹ b < ρ⁻¹ a
    · exact uniformizer_dvd_mul_left (zO ((h2 a b hab).2 hba)) (mem_low hg _ _ hab)
    · exact uniformizer_dvd_mul_right (mem_int hg _ _) (uniformizer_zpow_divisible ((h1 a b hab).2 hba))

variable {n : ℕ}

theorem fr_val (i : Fin (n + 1)) : (finRotate (n + 1) i : ℕ) = if (i : ℕ) = n then 0 else (i : ℕ) + 1 := by
  rw [coe_finRotate]
  by_cases h : i = Fin.last n
  · subst h; simp
  · have : (i : ℕ) ≠ n := fun e => h (Fin.ext (by simpa using e))
    rw [if_neg h, if_neg this]

def rho (n : ℕ) : Equiv.Perm (Fin (n + 1)) := (finRotate (n + 1)).symm

theorem rho_inv : (rho n)⁻¹ = finRotate (n + 1) := by
  rw [rho, Equiv.Perm.inv_def, Equiv.symm_symm]

theorem rho_val (i : Fin (n + 1)) : (rho n i : ℕ) = if (i : ℕ) = 0 then n else (i : ℕ) - 1 := by
  have h := fr_val (rho n i)
  rw [rho, Equiv.apply_symm_apply] at h
  have h2 := ((finRotate (n + 1)).symm i).isLt
  rw [rho]
  split_ifs at h with h3 <;> split_ifs with h4 <;> omega

def lastCoordinateExponent (n : ℕ) : Fin (n + 1) → ℤ := fun a => if (a : ℕ) = n then 1 else 0
def kT' (n : ℕ) : Fin (n + 1) → ℤ := fun a => if (a : ℕ) = 0 then -1 else 0

variable (L) in
def tau (n : ℕ) : GL (Fin (n + 1)) K := diagonalUnitGL (n + 1) (fun a => L.ϖ ^ lastCoordinateExponent n a) * permutationElementGL (n + 1) (rho n)

theorem tau_inv : (tau L n)⁻¹ = diagonalUnitGL (n + 1) (fun a => L.ϖ ^ kT' n a) * permutationElementGL (n + 1) (rho n)⁻¹ := by
  rw [tau, mul_inv_rev, permMatrixGL_inv, diagonalUnitGL_inv, diagG_mul_permMatrix]
  congr 2
  funext a
  simp only [Pi.inv_apply, rho_inv, kT', lastCoordinateExponent, fr_val, ← zpow_neg]
  congr 1
  split_ifs <;> omega

variable (L) in
theorem tau_nrm {g : GL (Fin (n + 1)) K} (hg : g ∈ iwahoriSubgroup L (n + 1)) : tau L n * g * (tau L n)⁻¹ ∈ iwahoriSubgroup L (n + 1) := by
  refine nrm L _ _ (fun a b hab => ?_) (fun a b hab => ?_) hg
  · rw [rho_inv, Fin.lt_def, fr_val, fr_val] at hab
    have hb := b.isLt; have ha := a.isLt
    simp only [lastCoordinateExponent, Fin.lt_def]
    split_ifs at hab ⊢ <;> omega
  · rw [rho_inv, Fin.lt_def, fr_val, fr_val] at hab
    have hb := b.isLt; have ha := a.isLt
    simp only [lastCoordinateExponent, Fin.lt_def]
    split_ifs at hab ⊢ <;> omega

variable (L) in
theorem tau_nrm' {g : GL (Fin (n + 1)) K} (hg : g ∈ iwahoriSubgroup L (n + 1)) : (tau L n)⁻¹ * g * tau L n ∈ iwahoriSubgroup L (n + 1) := by
  have e : (tau L n)⁻¹ * g * tau L n = (diagonalUnitGL (n + 1) (fun a => L.ϖ ^ kT' n a) * permutationElementGL (n + 1) (rho n)⁻¹) * g *
      (diagonalUnitGL (n + 1) (fun a => L.ϖ ^ kT' n a) * permutationElementGL (n + 1) (rho n)⁻¹)⁻¹ := by rw [← tau_inv, inv_inv]
  rw [e]
  refine nrm L _ _ (fun a b hab => ?_) (fun a b hab => ?_) hg
  · rw [inv_inv, Fin.lt_def, rho_val, rho_val] at hab
    have hb := b.isLt; have ha := a.isLt
    simp only [kT', Fin.lt_def]
    split_ifs at hab ⊢ <;> omega
  · rw [inv_inv, Fin.lt_def, rho_val, rho_val] at hab
    have hb := b.isLt; have ha := a.isLt
    simp only [kT', Fin.lt_def]
    split_ifs at hab ⊢ <;> omega

end MonomialConjugationNormalizer
end Classicality
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open IwahoriModel (Rank)
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality
namespace BlockSwapUnitary
variable [Rank]

def swp {n : ℕ} : UnitaryLift.EvenUnitaryIndex n ≃ UnitaryLift.EvenUnitaryIndex n := Equiv.sumComm _ _

theorem ix4_swp_eq_rev (a : UnitaryLift.EvenUnitaryIndex Rank.r) : IwahoriModel.VH.ix4 (swp a) = (IwahoriModel.VH.ix4 a).rev := by
  rcases a with k | k <;> refine Fin.ext ?_ <;>
    simp [swp, IwahoriModel.VH.ix4, Fin.val_rev, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right] <;> omega

theorem indexEquiv_symm_rev_eq_swap (i : Fin (2 * Rank.r)) : IwahoriModel.VH.ix4.symm i.rev = swp (IwahoriModel.VH.ix4.symm i) := by
  apply IwahoriModel.VH.ix4.injective
  rw [Equiv.apply_symm_apply, ix4_swp_eq_rev, Equiv.apply_symm_apply]

theorem swapMatrix_mul_mul_swapMatrix_apply {n : ℕ} {A : Type} [CommRing A] (N : Matrix (UnitaryLift.EvenUnitaryIndex n) (UnitaryLift.EvenUnitaryIndex n) A) (a b : UnitaryLift.EvenUnitaryIndex n) :
    (UnitaryLift.EvenFormMatrix n A * N * UnitaryLift.EvenFormMatrix n A) a b = N (swp a) (swp b) := by
  rcases a with a | a <;> rcases b with b | b <;>
    simp [UnitaryLift.EvenFormMatrix, swp, mul_apply, Fintype.sum_sum_type, one_apply]

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem ext_of_forall_component_eq (x y : IwahoriModel.VH.UUa E) (h : ∀ w, IwahoriModel.VH.unitaryLocalComponent w x = IwahoriModel.VH.unitaryLocalComponent w y) : x = y :=
  Subtype.ext (IwahoriModel.VC.UnitaryInvolutionComparison.gl_ext fun w => IwahoriModel.VH.reindexGL₃.injective (h w))

theorem cmpUU_val_eq_conj_inv_rev (x : IwahoriModel.VH.UUa E) (w u : Pl E) (h : UnitaryLift.cP u = w) (i j : Fin (2 * Rank.r)) :
    (IwahoriModel.VH.unitaryLocalComponent w x).val i j = UnitaryLift.cL h ((IwahoriModel.VH.unitaryLocalComponent u x⁻¹).val j.rev i.rev) := by
  have e : u = UnitaryLift.cP w := by rw [← h]; exact (AutomorphyLiftingStatement.cPl_cPl u).symm
  subst e
  have hx : IwahoriModel.VC.UnitaryInvolutionComparison.tw x.1 = x.1 := (IwahoriModel.VC.UnitaryInvolutionComparison.mem_iff x.1).1 x.2
  have key := IwahoriModel.VC.UnitaryInvolutionComparison.cmp_tw w x.1
  rw [hx] at key
  show (ArithmeticGroupCohomology.localComponentGL w x.1).val (IwahoriModel.VH.ix4.symm i) (IwahoriModel.VH.ix4.symm j) =
    UnitaryLift.cL h ((ArithmeticGroupCohomology.localComponentGL (UnitaryLift.cP w) x.1⁻¹).val (IwahoriModel.VH.ix4.symm j.rev) (IwahoriModel.VH.ix4.symm i.rev))
  rw [key, swapMatrix_mul_mul_swapMatrix_apply, indexEquiv_symm_rev_eq_swap, indexEquiv_symm_rev_eq_swap, map_inv]
  rfl

end BlockSwapUnitary
end IntegralDuality
end
end
section

open scoped Classical

noncomputable section
namespace IntegralDuality
namespace FiniteProductRepresentatives
variable {ι : Type} [DecidableEq ι] {G : ι → Type} [∀ i, Group (G i)]

def CoordinateProductFamily (T : ∀ i, Finset (G i)) : List ι → Finset (∀ i, G i)
  | [] => {1}
  | j :: l => (T j).biUnion fun t => (CoordinateProductFamily T l).image fun y => Function.update y j t

theorem prodFinset_apply_eq_one {T : ∀ i, Finset (G i)} {l : List ι} {y : ∀ i, G i} (hy : y ∈ CoordinateProductFamily T l) (i : ι) (hi : i ∉ l) : y i = 1 := by
  induction l generalizing y with
  | nil => simp [CoordinateProductFamily] at hy; rw [hy]; rfl
  | cons j l ih =>
    simp only [CoordinateProductFamily, Finset.mem_biUnion, Finset.mem_image] at hy
    obtain ⟨t, -, y', hy', rfl⟩ := hy
    simp only [List.mem_cons, not_or] at hi
    rw [Function.update_of_ne hi.1]
    exact ih hy' hi.2

theorem mem_piFinsetList_of_forall {T : ∀ i, Finset (G i)} {l : List ι} (hl : l.Nodup) {y : ∀ i, G i} (hy : ∀ i ∈ l, y i ∈ T i)
    (h1 : ∀ i ∉ l, y i = 1) : y ∈ CoordinateProductFamily T l := by
  induction l generalizing y with
  | nil => simp only [CoordinateProductFamily, Finset.mem_singleton]; funext i; exact h1 i (by simp)
  | cons j l ih =>
    rw [List.nodup_cons] at hl
    simp only [CoordinateProductFamily, Finset.mem_biUnion, Finset.mem_image]
    refine ⟨y j, hy j (by simp), Function.update y j 1, ih hl.2 (fun i hi => ?_) (fun i hi => ?_), ?_⟩
    · rw [Function.update_of_ne (by rintro rfl; exact hl.1 hi)]; exact hy i (by simp [hi])
    · by_cases e : i = j
      · subst e; simp
      · rw [Function.update_of_ne e]; exact h1 i (by simp [e, hi])
    · funext i; by_cases e : i = j
      · subst e; simp
      · simp [Function.update_of_ne e]

theorem apply_mem_of_mem_piFinsetList {T : ∀ i, Finset (G i)} {l : List ι} {y : ∀ i, G i} (hy : y ∈ CoordinateProductFamily T l) : ∀ i ∈ l, y i ∈ T i := by
  induction l generalizing y with
  | nil => simp
  | cons j l ih =>
    simp only [CoordinateProductFamily, Finset.mem_biUnion, Finset.mem_image] at hy
    obtain ⟨t, ht, y', hy', rfl⟩ := hy
    intro i hi
    by_cases e : i = j
    · subst e; simpa using ht
    · rw [Function.update_of_ne e]; exact ih hy' i (by simpa [e] using hi)

theorem piFinsetList_congr {T T' : ∀ i, Finset (G i)} {l : List ι} (h : ∀ i ∈ l, T i = T' i) : CoordinateProductFamily T l = CoordinateProductFamily T' l := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [CoordinateProductFamily]
    rw [h j (by simp), ih fun i hi => h i (by simp [hi])]

theorem update_eq_mul {y : ∀ i, G i} {j : ι} (hj : y j = 1) (t : G j) : Function.update y j t = y * Pi.mulSingle j t := by
  funext i; by_cases e : i = j
  · subst e; simp [hj]
  · simp [Function.update_of_ne e, Pi.mulSingle_eq_of_ne e]

theorem sum_piFinsetList_cons {V : Type} [AddCommMonoid V] (T : ∀ i, Finset (G i)) {j : ι} {l : List ι} (hj : j ∉ l)
    (f : (∀ i, G i) → V) : ∑ y ∈ CoordinateProductFamily T (j :: l), f y = ∑ t ∈ T j, ∑ y ∈ CoordinateProductFamily T l, f (Function.update y j t) := by
  simp only [CoordinateProductFamily]
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_image]
    intro y hy y' hy' e
    funext i
    by_cases h : i = j
    · subst h; rw [prodFinset_apply_eq_one hy i hj, prodFinset_apply_eq_one hy' i hj]
    · have := congrFun e i; simpa [Function.update_of_ne h] using this
  · intro t _ t' _ htt'
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro y h1 h2
    simp only [Finset.mem_image] at h1 h2
    obtain ⟨y1, -, rfl⟩ := h1
    obtain ⟨y2, -, e⟩ := h2
    have := congrFun e j
    simp at this
    exact htt' this.symm
end FiniteProductRepresentatives

section stepC
open FiniteProductRepresentatives
variable {ι : Type} [DecidableEq ι] {G P W : ι → Type} [∀ i, Group (G i)] [∀ i, Group (P i)] [∀ i, Group (W i)]

theorem FiniteProductRepresentatives.comm_single {y : ∀ i, G i} {j : ι} (hj : y j = 1) (t : G j) : y * Pi.mulSingle j t = Pi.mulSingle j t * y := by
  funext i; by_cases e : i = j
  · subst e; simp [hj]
  · simp [Pi.mulSingle_eq_of_ne e]

theorem FiniteProductRepresentatives.global_sum_identity_of_local {V : Type} [AddCommGroup V] (bk : ∀ i, P i →* G i) (K1 : ∀ i, Subgroup (G i)) (N : ∀ i, Set (G i))
    (YK : ∀ i, Finset (G i)) (Yab : ∀ i, Finset (P i)) (C : ∀ i, Finset (W i)) (Yc : ∀ i, W i → Finset (G i))
    (hloc : ∀ i (φ : G i → V), (∀ u, ∀ k ∈ K1 i, φ (u * k) = φ u) → (∀ u, ∀ n ∈ N i, φ (n * u) = φ u) →
      ∑ t ∈ YK i, φ t = ∑ p ∈ Yab i, ∑ c ∈ C i, ∑ h ∈ Yc i c, φ (bk i p * h))
    (Φ : (∀ i, G i) → V) (hK : ∀ u i, ∀ k ∈ K1 i, Φ (u * Pi.mulSingle i k) = Φ u)
    (hN : ∀ u i, ∀ n ∈ N i, Φ (Pi.mulSingle i n * u) = Φ u) (l : List ι) (hl : l.Nodup) (y₀ : ∀ i, G i)
    (h₀ : ∀ i ∈ l, y₀ i = 1) :
    ∑ y ∈ CoordinateProductFamily YK l, Φ (y₀ * y) =
      ∑ p ∈ CoordinateProductFamily Yab l, ∑ c ∈ CoordinateProductFamily C l, ∑ h ∈ CoordinateProductFamily (fun i => Yc i (c i)) l, Φ (y₀ * ((fun i => bk i (p i)) * h)) := by
  induction l generalizing y₀ with
  | nil =>
    simp only [CoordinateProductFamily, Finset.sum_singleton]
    congr 1
    funext i; simp
  | cons j l ih =>
    rw [List.nodup_cons] at hl
    have hj0 : y₀ j = 1 := h₀ j (by simp)
    rw [sum_piFinsetList_cons _ hl.1]
    have e1 : ∀ t, ∑ y ∈ CoordinateProductFamily YK l, Φ (y₀ * Function.update y j t) = ∑ y ∈ CoordinateProductFamily YK l, Φ ((y₀ * Pi.mulSingle j t) * y) :=
      fun t => Finset.sum_congr rfl fun y hy => by
        rw [update_eq_mul (prodFinset_apply_eq_one hy j hl.1), comm_single (prodFinset_apply_eq_one hy j hl.1), mul_assoc]
    simp only [e1]
    have h₀' : ∀ t : G j, ∀ i ∈ l, (y₀ * Pi.mulSingle j t : ∀ i, G i) i = 1 := fun t i hi => by
      have hij : i ≠ j := by rintro rfl; exact hl.1 hi
      rw [Pi.mul_apply, Pi.mulSingle_eq_of_ne hij, h₀ i (by simp [hi]), mul_one]
    simp only [fun t => ih hl.2 (y₀ * Pi.mulSingle j t) (h₀' t)]
    have L1 : ∑ t ∈ YK j, ∑ p ∈ CoordinateProductFamily Yab l, ∑ c ∈ CoordinateProductFamily C l, ∑ h ∈ CoordinateProductFamily (fun i => Yc i (c i)) l,
          Φ (y₀ * Pi.mulSingle j t * ((fun i => bk i (p i)) * h)) =
        ∑ p ∈ CoordinateProductFamily Yab l, ∑ c ∈ CoordinateProductFamily C l, ∑ h ∈ CoordinateProductFamily (fun i => Yc i (c i)) l, ∑ p' ∈ Yab j, ∑ c' ∈ C j, ∑ h' ∈ Yc j c',
          Φ (y₀ * ((fun i => bk i (p i)) * h) * Pi.mulSingle j (bk j p' * h')) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c hc => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun h hh => ?_
      have hBj : ((fun i => bk i (p i)) * h : ∀ i, G i) j = 1 := by
        rw [Pi.mul_apply, prodFinset_apply_eq_one hp j hl.1, prodFinset_apply_eq_one hh j hl.1, map_one, mul_one]
      have hyB : (y₀ * ((fun i => bk i (p i)) * h) : ∀ i, G i) j = 1 := by rw [Pi.mul_apply, hj0, hBj, mul_one]
      have e2 : ∀ t, Φ (y₀ * Pi.mulSingle j t * ((fun i => bk i (p i)) * h)) =
          Φ (y₀ * ((fun i => bk i (p i)) * h) * Pi.mulSingle j t) := fun t => by
        rw [mul_assoc, mul_assoc, ← comm_single hBj]
      simp only [e2]
      exact hloc j (fun t => Φ (y₀ * ((fun i => bk i (p i)) * h) * Pi.mulSingle j t))
        (fun u k hk => by rw [Pi.mulSingle_mul, ← mul_assoc]; exact hK _ j k hk)
        (fun u n hn => by
          rw [Pi.mulSingle_mul, ← mul_assoc, comm_single hyB, mul_assoc]
          exact hN _ j n hn)
    rw [L1]
    have hs : ∀ (β : ι → Type) [∀ i, Group (β i)] (T : ∀ i, Finset (β i)) (f : (∀ i, β i) → V),
        ∑ y ∈ CoordinateProductFamily T (j :: l), f y = ∑ t ∈ T j, ∑ y ∈ CoordinateProductFamily T l, f (Function.update y j t) :=
      fun β _ T f => sum_piFinsetList_cons T hl.1 f
    have hc : ∀ (c : ∀ i, W i) (c' : W j), CoordinateProductFamily (fun i => Yc i (Function.update c j c' i)) l = CoordinateProductFamily (fun i => Yc i (c i)) l :=
      fun c c' => piFinsetList_congr fun i hi => by rw [Function.update_of_ne (by rintro rfl; exact hl.1 hi)]
    simp only [hs, hc, Function.update_self]
    symm
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p hp => ?_
    refine (Finset.sum_congr rfl fun p' _ => Finset.sum_comm).trans ?_
    refine (Finset.sum_congr rfl fun p' _ => Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ =>
      Finset.sum_comm).trans ?_
    refine (Finset.sum_congr rfl fun p' _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm).trans ?_
    refine Finset.sum_comm.trans ?_
    refine Finset.sum_congr rfl fun c hc => ?_
    refine Finset.sum_comm.trans ?_
    refine Finset.sum_congr rfl fun h hh => ?_
    refine Finset.sum_congr rfl fun p' _ => Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun h' _ => ?_
    congr 1
    rw [mul_assoc]
    congr 1
    funext i
    by_cases e : i = j
    · subst e
      simp [prodFinset_apply_eq_one hp i hl.1, prodFinset_apply_eq_one hh i hl.1]
    · simp [Function.update_of_ne e, Pi.mulSingle_eq_of_ne e]
end stepC
end IntegralDuality
end
end
