import Gln.Reciprocity.RegularWeight.Algebra.Patching.Ultrapatching
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.PatchedHeckeAlgebra
section

open scoped Classical NumberField
open IsDedekindDomain
open TameTaylorWilesSystems (Fv Gv IwahoriSubgroup₃ Kx Mon uniformiserDiagonal₂ diagonalPowerOnSet firstS)

noncomputable section
namespace NormFunctor.DiagonalPermutationIdentities

section one
variable {K : Type} [Field K] {m : ℕ}

theorem mon_diag (x : GL (Fin m) K) (d : Fin m → K) (h : x.val = Matrix.diagonal d) :
    ∃ π : Equiv.Perm (Fin m), ∀ i j, i ≠ π j → x.val i j = 0 :=
  ⟨1, fun i j hij => by rw [h]; exact Matrix.diagonal_apply_ne _ hij⟩

theorem comm_diag (x y : GL (Fin m) K) (d d' : Fin m → K) (h : x.val = Matrix.diagonal d)
    (h' : y.val = Matrix.diagonal d') : x * y = y * x := by
  ext1
  simp only [Units.val_mul, h, h', Matrix.diagonal_mul_diagonal, mul_comm]

theorem perm_diag (σ : Equiv.Perm (Fin m)) (d : Fin m → K) :
    σ⁻¹.permMatrix K * Matrix.diagonal d = Matrix.diagonal (fun k => d (σ⁻¹ k)) * σ⁻¹.permMatrix K := by
  ext i j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
  split_ifs with h
  · subst h; simp
  · simp
end one

variable {F : Type} [Field F] [NumberField F] {m : ℕ}

theorem diagonalElement_val {v : HeightOneSpectrum (𝓞 F)} (c : (Fv v)ˣ) (n : Fin m → ℤ) :
    (uniformiserDiagonal₂ c n).val = Matrix.diagonal fun i => ((c ^ n i : (Fv v)ˣ) : Fv v) := rfl

theorem diagonalPow_zero {v : HeightOneSpectrum (𝓞 F)} (c : (Fv v)ˣ) : uniformiserDiagonal₂ c (0 : Fin m → ℤ) = 1 := by
  ext1; rw [diagonalElement_val]; simp [Matrix.diagonal_one]

theorem diagonalPow_mul {v : HeightOneSpectrum (𝓞 F)} (c : (Fv v)ˣ) (n n' : Fin m → ℤ) :
    uniformiserDiagonal₂ c n * uniformiserDiagonal₂ c n' = uniformiserDiagonal₂ c (n + n') := by
  ext1; simp only [Units.val_mul, diagonalElement_val, Matrix.diagonal_mul_diagonal, Pi.add_apply, zpow_add, Units.val_mul]

theorem permutationElement_val {v : HeightOneSpectrum (𝓞 F)} (σ : Equiv.Perm (Fin m)) :
    (permutationElement₂ v σ).val = σ⁻¹.permMatrix (Fv v) := rfl

theorem monomial_permutationElement {v : HeightOneSpectrum (𝓞 F)} (σ : Equiv.Perm (Fin m)) : Mon (permutationElement₂ v σ) := by
  refine ⟨σ, fun i j hij => ?_⟩
  rw [permutationElement_val]
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def,
    Option.some.injEq]
  rw [if_neg]
  intro h; apply hij; rw [← h]; simp

theorem permutationElement_mul {v : HeightOneSpectrum (𝓞 F)} (σ τ : Equiv.Perm (Fin m)) : permutationElement₂ v (σ * τ) = permutationElement₂ v σ * permutationElement₂ v τ := by
  ext1
  simp only [permutationElement_val, Units.val_mul, mul_inv_rev, Matrix.permMatrix_mul]

theorem permutationElement_one {v : HeightOneSpectrum (𝓞 F)} : permutationElement₂ v (1 : Equiv.Perm (Fin m)) = 1 := by
  ext1; simp [permutationElement_val]

theorem prm_mul_diS {v : HeightOneSpectrum (𝓞 F)} (σ : Equiv.Perm (Fin m)) (c : (Fv v)ˣ) (S : Finset (Fin m)) :
    permutationElement₂ v σ * diagonalPowerOnSet c S = diagonalPowerOnSet c (S.map σ.toEmbedding) * permutationElement₂ v σ := by
  ext1
  simp only [Units.val_mul, permutationElement_val, diagonalPowerOnSet, diagonalElement_val]
  rw [perm_diag]
  congr 2
  funext k
  simp only [Finset.mem_map_equiv, Equiv.Perm.inv_def]

def IsDiagonalPi {q : ℕ} {w : Fin q → HeightOneSpectrum (𝓞 F)} (g : GQ w m) : Prop :=
  ∀ i, ∃ d : Fin m → Fv (w i), (g i).val = Matrix.diagonal d

variable {q : ℕ} {w : Fin q → HeightOneSpectrum (𝓞 F)}

theorem IsDiagonalPi.mon {g : GQ w m} (h : IsDiagonalPi g) : ∀ i, Mon (g i) := fun i => by
  obtain ⟨d, hd⟩ := h i; exact mon_diag _ d hd

theorem IsDiagonalPi.comm {g h : GQ w m} (hg : IsDiagonalPi g) (hh : IsDiagonalPi h) : g * h = h * g := by
  funext i
  obtain ⟨d, hd⟩ := hg i
  obtain ⟨d', hd'⟩ := hh i
  exact comm_diag _ _ d d' hd hd'

theorem IsDiagonalPi.inv {g : GQ w m} (h : IsDiagonalPi g) : IsDiagonalPi g⁻¹ := fun i => by
  obtain ⟨d, hd⟩ := h i
  refine ⟨fun k => (d k)⁻¹, ?_⟩
  have hu : (g i).val * Matrix.diagonal (fun k => (d k)⁻¹) = 1 := by
    rw [hd, Matrix.diagonal_mul_diagonal]
    have hne : ∀ k, d k ≠ 0 := by
      intro k hk
      have := congrArg Matrix.det (g i).val_inv
      rw [hd, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_eq_zero (Finset.mem_univ k) hk, zero_mul,
        Matrix.det_one] at this
      exact zero_ne_one this
    rw [← Matrix.diagonal_one]; congr 1; funext k; exact mul_inv_cancel₀ (hne k)
  show ((g i)⁻¹).val = _
  have := congrArg (fun A => (((g i)⁻¹ : GL (Fin m) (Fv (w i))).val) * A) hu
  simp only [← mul_assoc, Units.inv_mul, one_mul, mul_one] at this
  exact this.symm

theorem IsDiagonalPi.mul {g h : GQ w m} (hg : IsDiagonalPi g) (hh : IsDiagonalPi h) : IsDiagonalPi (g * h) := fun i => by
  obtain ⟨d, hd⟩ := hg i
  obtain ⟨d', hd'⟩ := hh i
  exact ⟨d * d', by simp only [Pi.mul_apply, Units.val_mul, hd, hd', Matrix.diagonal_mul_diagonal]; rfl⟩

theorem diag_mulSingle (i : Fin q) (x : Gv (w i) m) (d : Fin m → Fv (w i)) (h : x.val = Matrix.diagonal d) :
    IsDiagonalPi (Pi.mulSingle (M := fun i => Gv (w i) m) i x) := fun i' => by
  by_cases hi : i' = i
  · subst hi; exact ⟨d, by simp [h]⟩
  · exact ⟨1, by simp [Pi.mulSingle_eq_of_ne hi, Matrix.diagonal_one]⟩

theorem isDiagonalPi_diamondElementPi (u : ∀ i, (Fv (w i))ˣ) (z : Fin q × Fin m) : IsDiagonalPi (diamondElementPi u z) :=
  diag_mulSingle _ _ _ (diagonalElement_val _ _)

theorem isDiagonalPi_uniformizerElement (ϖ : ∀ i, (Fv (w i))ˣ) (i : Fin q) (S : Finset (Fin m)) : IsDiagonalPi (piQ ϖ i S) :=
  diag_mulSingle _ _ _ (diagonalElement_val _ _)

theorem diagQ_dia (ϖ : ∀ i, (Fv (w i))ˣ) (a : Fin q → Fin m → ℤ) : IsDiagonalPi (fun i => uniformiserDiagonal₂ (ϖ i) (a i)) :=
  fun i => ⟨_, diagonalElement_val _ _⟩

theorem mon_permElementPi (σ : WQ q m) : ∀ i, Mon (permElementPi (w := w) σ i) := fun i => monomial_permutationElement _

theorem permElementPi_mul (σ τ : WQ q m) : permElementPi (w := w) (σ * τ) = permElementPi σ * permElementPi τ := by
  funext i; exact permutationElement_mul _ _

theorem permElementPi_one : permElementPi (w := w) (1 : WQ q m) = 1 := by
  funext i; exact permutationElement_one

def expo (i : Fin q) (S : Finset (Fin m)) : Fin q → Fin m → ℤ :=
  fun i' k => if i' = i ∧ k ∈ S then 1 else 0

theorem uniformizerElement_eq_diagonalPow (ϖ : ∀ i, (Fv (w i))ˣ) (i : Fin q) (S : Finset (Fin m)) :
    piQ ϖ i S = fun i' => uniformiserDiagonal₂ (ϖ i') (expo i S i') := by
  funext i'
  by_cases hi : i' = i
  · subst hi; simp only [piQ, diagonalPowerOnSet, Pi.mulSingle_eq_same]
    congr 1; funext k; simp [expo]
  · rw [show expo i S i' = 0 from funext fun k => by simp [expo, hi]]
    simp only [piQ, Pi.mulSingle_eq_of_ne hi]
    exact (diagonalPow_zero _).symm

theorem antitone_expo (i : Fin q) (j : ℕ) : ∀ i', Antitone (expo (m := m) i (firstS m j) i') := by
  intro i' a b hab
  simp only [expo, firstS, Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs with h1 h2 <;> first | omega | skip

theorem uniformizerElement_insert (ϖ : ∀ i, (Fv (w i))ˣ) (i : Fin q) (j : Fin m) (S : Finset (Fin m)) (hj : j ∉ S) :
    piQ ϖ i {j} * piQ ϖ i S = piQ ϖ i (insert j S) := by
  simp only [piQ, ← Pi.mulSingle_mul, diagonalPowerOnSet, diagonalPow_mul]
  congr 2
  funext k
  simp only [Pi.add_apply, Finset.mem_singleton, Finset.mem_insert]
  by_cases h1 : k = j <;> by_cases h2 : k ∈ S <;> simp_all

theorem uniformizerElement_empty (ϖ : ∀ i, (Fv (w i))ˣ) (i : Fin q) : piQ ϖ i (∅ : Finset (Fin m)) = 1 := by
  simp only [piQ, diagonalPowerOnSet, Finset.notMem_empty, if_false]
  rw [show (fun _ : Fin m => (0 : ℤ)) = 0 from rfl, diagonalPow_zero, Pi.mulSingle_one]

theorem firstS_succ (j : ℕ) (hj : j < m) : firstS m (j + 1) = insert ⟨j, hj⟩ (firstS m j) := by
  ext k; simp [firstS, Fin.ext_iff]; omega

theorem notMem_firstS (j : ℕ) (hj : j < m) : (⟨j, hj⟩ : Fin m) ∉ firstS m j := by
  simp [firstS]

theorem permElementPi_diQ (σ : WQ q m) (u : ∀ i, (Fv (w i))ˣ) (z : Fin q × Fin m) :
    permElementPi σ * diamondElementPi u z = diamondElementPi u (z.1, σ z.1 z.2) * permElementPi σ := by
  funext i
  simp only [Pi.mul_apply, permElementPi, diamondElementPi]
  by_cases hi : i = z.1
  · subst hi
    simp only [Pi.mulSingle_eq_same, NormFunctor.diagonalUnitAt]
    rw [prm_mul_diS]; simp
  · simp [Pi.mulSingle_eq_of_ne hi]

theorem permElementPi_piQ₂ (σ : WQ q m) (ϖ : ∀ i, (Fv (w i))ˣ) (i : Fin q) (j : Fin m) :
    permElementPi σ * piQ ϖ i {j} = piQ ϖ i {σ i j} * permElementPi σ := by
  funext i'
  simp only [Pi.mul_apply, permElementPi, piQ]
  by_cases hi : i' = i
  · subst hi
    simp only [Pi.mulSingle_eq_same]
    rw [prm_mul_diS]; simp
  · simp [Pi.mulSingle_eq_of_ne hi]

theorem iwahori_le_maximalCompactAtQ : IwQ w m ≤ MaximalCompactAtQ w m := by
  intro g hg i _
  have := hg i (Set.mem_univ i)
  refine (Subgroup.closure_mono ?_) this
  intro x hx
  exact ⟨hx.1, fun a b h => absurd h (Nat.not_lt_zero _)⟩
end NormFunctor.DiagonalPermutationIdentities
end
end
section

open scoped Classical NumberField
open IsDedekindDomain
open TameTaylorWilesSystems (Fv Gv IwahoriSubgroup₃ Kx Mon uniformiserDiagonal₂ diagonalPowerOnSet firstS)

noncomputable section
namespace NormFunctor.IwahoriPowerInvariants

variable {F : Type} [Field F] [NumberField F] {q m : ℕ} {w : Fin q → HeightOneSpectrum (𝓞 F)}
  {T N : Type} [CommRing T] [AddCommGroup N] [Module T N]

structure IwahoriLevelHypotheses (ρ : Representation T (GQ w m) N) (M : ℕ) (ϖ u : ∀ i, (Fv (w i))ˣ) : Prop where
  many : ∀ g g' : GQ w m, (∀ i, Mon (g i)) → (∀ i, Mon (g' i)) →
    ∀ x ∈ fixedVectors₂ ρ (IwahoriPowerSubgroupPi w m M), hkG ρ (IwahoriPowerSubgroupPi w m M) (IwahoriPowerSubgroupPi w m M) g (hkG ρ (IwahoriPowerSubgroupPi w m M) (IwahoriPowerSubgroupPi w m M) g' x) -
      hkG ρ (IwahoriPowerSubgroupPi w m M) (IwahoriPowerSubgroupPi w m M) (g * g') x ∈ ratioNormSpan ρ (IwahoriPowerSubgroupPi w m M) M (diamondElementPi u)
  exact : (∀ J ∈ ({MaximalCompactAtQ w m, IwQ w m, IwahoriPowerSubgroupPi w m M} : Set _), ∀ J' ∈ ({MaximalCompactAtQ w m, IwQ w m, IwahoriPowerSubgroupPi w m M} : Set _), ∀ g,
    Finite (J ⧸ TameTaylorWilesSystems.cap J J' g) ∧ ∀ x ∈ fixedVectors₂ ρ J', hkG ρ J J' g x ∈ fixedVectors₂ ρ J) ∧
    (∀ z : Fin q × Fin m, diamondElementPi u z ^ M ∈ IwahoriPowerSubgroupPi w m M ∧ diamondElementPi u z ∈ IwQ w m) ∧
    ∀ x ∈ fixedVectors₂ ρ (IwahoriPowerSubgroupPi w m M), hkG ρ (IwahoriPowerSubgroupPi w m M) (IwahoriPowerSubgroupPi w m M) 1 x = x ∧
    (∀ z, hkG ρ (IwahoriPowerSubgroupPi w m M) (IwahoriPowerSubgroupPi w m M) (diamondElementPi u z) x = ρ (diamondElementPi u z) x) ∧
    (∀ g z, ρ (diamondElementPi u z) (hkG ρ (IwahoriPowerSubgroupPi w m M) (IwahoriPowerSubgroupPi w m M) g x) = hkG ρ (IwahoriPowerSubgroupPi w m M) (IwahoriPowerSubgroupPi w m M) (diamondElementPi u z * g) x ∧
      hkG ρ (IwahoriPowerSubgroupPi w m M) (IwahoriPowerSubgroupPi w m M) g (ρ (diamondElementPi u z) x) = hkG ρ (IwahoriPowerSubgroupPi w m M) (IwahoriPowerSubgroupPi w m M) (g * diamondElementPi u z) x) ∧
    ∀ a b : Fin q → Fin m → ℤ, (∀ i, Antitone (a i)) → (∀ i, Antitone (b i)) →
      hkG ρ (IwahoriPowerSubgroupPi w m M) (IwahoriPowerSubgroupPi w m M) (fun i => uniformiserDiagonal₂ (ϖ i) (a i))
        (hkG ρ (IwahoriPowerSubgroupPi w m M) (IwahoriPowerSubgroupPi w m M) (fun i => uniformiserDiagonal₂ (ϖ i) (b i)) x) =
      hkG ρ (IwahoriPowerSubgroupPi w m M) (IwahoriPowerSubgroupPi w m M) (fun i => uniformiserDiagonal₂ (ϖ i) (a i + b i)) x
  level : (∀ x ∈ fixedVectors₂ ρ (IwahoriPowerSubgroupPi w m M), (∀ g : GQ w m, (∀ i, Mon (g i)) →
      hkG ρ (IwQ w m) (IwahoriPowerSubgroupPi w m M) 1 (hkG ρ (IwahoriPowerSubgroupPi w m M) (IwahoriPowerSubgroupPi w m M) g x) =
        hkG ρ (IwQ w m) (IwQ w m) g (hkG ρ (IwQ w m) (IwahoriPowerSubgroupPi w m M) 1 x)) ∧
    hkG ρ (MaximalCompactAtQ w m) (IwahoriPowerSubgroupPi w m M) 1 x = ∑ σ : WQ q m, hkG ρ (IwQ w m) (IwQ w m) (permElementPi σ) (hkG ρ (IwQ w m) (IwahoriPowerSubgroupPi w m M) 1 x)) ∧
    ((∀ i, (Ideal.absNorm (w i).asIdeal : T) = 1) → ∀ y ∈ fixedVectors₂ ρ (MaximalCompactAtQ w m), ∀ i, ∀ k ≤ m,
    hkG ρ (MaximalCompactAtQ w m) (MaximalCompactAtQ w m) (piQ ϖ i (firstS m k)) y =
      ∑ S ∈ Finset.univ.powersetCard k, hkG ρ (IwQ w m) (IwQ w m) (piQ ϖ i S) y)
  zero : (M : T) = 0
  posM : 0 < M
  norm1 : ∀ i, (Ideal.absNorm (w i).asIdeal : T) = 1

variable {ρ : Representation T (GQ w m) N} {M : ℕ} {ϖ u : ∀ i, (Fv (w i))ˣ} (H : IwahoriLevelHypotheses ρ M ϖ u)
include H

abbrev IwahoriPowerFixed (ρ : Representation T (GQ w m) N) (M : ℕ) : Submodule T N := fixedVectors₂ ρ (IwahoriPowerSubgroupPi w m M)

theorem hk_mem (J J' : Subgroup (GQ w m)) (hJ : J ∈ ({MaximalCompactAtQ w m, IwQ w m, IwahoriPowerSubgroupPi w m M} : Set _))
    (hJ' : J' ∈ ({MaximalCompactAtQ w m, IwQ w m, IwahoriPowerSubgroupPi w m M} : Set _)) (g : GQ w m) : ∀ x ∈ fixedVectors₂ ρ J', hkG ρ J J' g x ∈ fixedVectors₂ ρ J :=
  (H.exact.1 J hJ J' hJ' g).2

def iwahoriPowerHeckeOp (g : GQ w m) : Module.End T (IwahoriPowerFixed ρ M) :=
  (hkG ρ (IwahoriPowerSubgroupPi w m M) (IwahoriPowerSubgroupPi w m M) g).restrict (hk_mem H _ _ (by simp) (by simp) g)

theorem op_apply (g : GQ w m) (x : IwahoriPowerFixed ρ M) : (iwahoriPowerHeckeOp H g x : N) = hkG ρ (IwahoriPowerSubgroupPi w m M) (IwahoriPowerSubgroupPi w m M) g x := rfl

theorem op_one : iwahoriPowerHeckeOp H 1 = 1 := by
  ext x; exact (H.exact.2.2 x x.2).1

def diamondOperator (z : Fin q × Fin m) : Module.End T (IwahoriPowerFixed ρ M) := iwahoriPowerHeckeOp H (diamondElementPi u z)

theorem diamondOperator_apply (z : Fin q × Fin m) (x : IwahoriPowerFixed ρ M) : (diamondOperator H z x : N) = ρ (diamondElementPi u z) x :=
  (H.exact.2.2 x x.2).2.1 z

theorem diamondOperator_mul_iwahoriPowerHeckeOp (z : Fin q × Fin m) (g : GQ w m) : diamondOperator H z * iwahoriPowerHeckeOp H g = iwahoriPowerHeckeOp H (diamondElementPi u z * g) := by
  ext x
  show (diamondOperator H z (iwahoriPowerHeckeOp H g x) : N) = _
  rw [diamondOperator_apply, op_apply, op_apply]
  exact ((H.exact.2.2 x x.2).2.2.1 g z).1

theorem iwahoriPowerHeckeOp_mul_diamondOperator (z : Fin q × Fin m) (g : GQ w m) : iwahoriPowerHeckeOp H g * diamondOperator H z = iwahoriPowerHeckeOp H (g * diamondElementPi u z) := by
  ext x
  show (iwahoriPowerHeckeOp H g (diamondOperator H z x) : N) = _
  rw [op_apply, op_apply]
  have : (diamondOperator H z x : N) = ρ (diamondElementPi u z) x := diamondOperator_apply H z x
  rw [this]
  exact ((H.exact.2.2 x x.2).2.2.1 g z).2

theorem iwahoriPowerHeckeOp_diagonal_mul (a b : Fin q → Fin m → ℤ) (ha : ∀ i, Antitone (a i)) (hb : ∀ i, Antitone (b i)) :
    iwahoriPowerHeckeOp H (fun i => uniformiserDiagonal₂ (ϖ i) (a i)) * iwahoriPowerHeckeOp H (fun i => uniformiserDiagonal₂ (ϖ i) (b i)) = iwahoriPowerHeckeOp H (fun i => uniformiserDiagonal₂ (ϖ i) (a i + b i)) := by
  ext x
  exact (H.exact.2.2 x x.2).2.2.2 a b ha hb

theorem diamondOperator_pow_apply (z : Fin q × Fin m) (k : ℕ) (x : IwahoriPowerFixed ρ M) : ((diamondOperator H z ^ k) x : N) = ρ (diamondElementPi u z ^ k) x := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Module.End.mul_apply, diamondOperator_apply, ih, pow_succ', map_mul]; rfl

theorem diamondElementPi_pow_apply_eq_self (z : Fin q × Fin m) (x : IwahoriPowerFixed ρ M) : ρ (diamondElementPi u z ^ M) x = x := by
  have hx := x.2
  simp only [IwahoriPowerFixed, fixedVectors₂, Submodule.mem_iInf, LinearMap.mem_ker] at hx
  have := hx _ (H.exact.2.1 z).1
  rw [LinearMap.sub_apply, sub_eq_zero] at this
  exact this

theorem diamondOperator_pow_eq_one (z : Fin q × Fin m) : diamondOperator H z ^ M = 1 := by
  ext x
  show ((diamondOperator H z ^ M) x : N) = x
  rw [diamondOperator_pow_apply]
  have hx := x.2
  simp only [IwahoriPowerFixed, fixedVectors₂, Submodule.mem_iInf, LinearMap.mem_ker] at hx
  have := hx _ (H.exact.2.1 z).1
  rw [LinearMap.sub_apply, sub_eq_zero] at this
  exact this

theorem diamondOperator_comm (z z' : Fin q × Fin m) : diamondOperator H z * diamondOperator H z' = diamondOperator H z' * diamondOperator H z := by
  show diamondOperator H z * iwahoriPowerHeckeOp H (diamondElementPi u z') = diamondOperator H z' * iwahoriPowerHeckeOp H (diamondElementPi u z)
  rw [diamondOperator_mul_iwahoriPowerHeckeOp, diamondOperator_mul_iwahoriPowerHeckeOp, DiagonalPermutationIdentities.IsDiagonalPi.comm (DiagonalPermutationIdentities.isDiagonalPi_diamondElementPi u z) (DiagonalPermutationIdentities.isDiagonalPi_diamondElementPi u z')]

def diamondNormOperator (l l' : Fin q × Fin m) : Module.End T (IwahoriPowerFixed ρ M) :=
  ∑ i ∈ Finset.range M, (diamondOperator H l * diamondOperator H l' ^ (M - 1)) ^ i

def diamondNormRange : Submodule T (IwahoriPowerFixed ρ M) := ⨆ l, ⨆ l', LinearMap.range (diamondNormOperator H l l')

theorem rho_inv (z : Fin q × Fin m) (x : IwahoriPowerFixed ρ M) : ρ (diamondElementPi u z)⁻¹ x = ((diamondOperator H z ^ (M - 1)) x : N) := by
  rw [diamondOperator_pow_apply]
  conv_lhs => rw [← diamondElementPi_pow_apply_eq_self H z x]
  rw [← Module.End.mul_apply, ← map_mul]
  congr 2
  obtain ⟨k, hk⟩ : ∃ k, M = k + 1 := ⟨M - 1, by have := H.posM; omega⟩
  rw [hk, pow_succ', inv_mul_cancel_left, Nat.add_sub_cancel]

theorem rho_quot (l l' : Fin q × Fin m) (i : ℕ) (x : IwahoriPowerFixed ρ M) :
    ρ ((diamondElementPi u l * (diamondElementPi u l')⁻¹) ^ i) x = (((diamondOperator H l * diamondOperator H l' ^ (M - 1)) ^ i) x : N) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', map_mul, Module.End.mul_apply, ih, pow_succ', Module.End.mul_apply, Module.End.mul_apply,
      map_mul, Module.End.mul_apply, rho_inv, diamondOperator_apply]

theorem mem_diamondNormRange_of_mem : ∀ x : IwahoriPowerFixed ρ M, (x : N) ∈ ratioNormSpan ρ (IwahoriPowerSubgroupPi w m M) M (diamondElementPi u) → x ∈ diamondNormRange H := by
  have hle : ratioNormSpan ρ (IwahoriPowerSubgroupPi w m M) M (diamondElementPi u) ≤ (diamondNormRange H).map (IwahoriPowerFixed ρ M).subtype := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨l, l', y, hy, rfl⟩
    refine ⟨diamondNormOperator H l l' ⟨y, hy⟩, Submodule.mem_iSup_of_mem l (Submodule.mem_iSup_of_mem l'
      (LinearMap.mem_range_self _ _)), ?_⟩
    simp only [Submodule.subtype_apply, diamondNormOperator, LinearMap.sum_apply, Submodule.coe_sum]
    exact Finset.sum_congr rfl fun i _ => (rho_quot H l l' i ⟨y, hy⟩).symm
  intro x hx
  obtain ⟨x', hx', e⟩ := hle hx
  rwa [show x = x' from Subtype.ext e.symm]

theorem many_op (g g' : GQ w m) (hg : ∀ i, Mon (g i)) (hg' : ∀ i, Mon (g' i)) (x : IwahoriPowerFixed ρ M) :
    iwahoriPowerHeckeOp H g (iwahoriPowerHeckeOp H g' x) - iwahoriPowerHeckeOp H (g * g') x ∈ diamondNormRange H :=
  mem_diamondNormRange_of_mem H _ (H.many g g' hg hg' x x.2)
end NormFunctor.IwahoriPowerInvariants
end
end
section

open scoped Classical NumberField
open IsDedekindDomain
open TameTaylorWilesSystems (Fv Gv IwahoriSubgroup₃ Kx Mon uniformiserDiagonal₂ diagonalPowerOnSet firstS)

noncomputable section
namespace NormFunctor.GeometricSumUnitOperators
open IwahoriPowerInvariants

variable {F : Type} [Field F] [NumberField F] {q m : ℕ} {w : Fin q → HeightOneSpectrum (𝓞 F)}
  {T N : Type} [CommRing T] [AddCommGroup N] [Module T N]
  {ρ : Representation T (GQ w m) N} {M : ℕ} {ϖ u : ∀ i, (Fv (w i))ˣ} (H : IwahoriLevelHypotheses ρ M ϖ u)

theorem geom_mul {A : Type} [Ring A] (x : A) (n : ℕ) (hx : x ^ n = 1) :
    (∑ i ∈ Finset.range n, x ^ i) * x = ∑ i ∈ Finset.range n, x ^ i := by
  have := geom_sum_mul x n
  rw [hx, sub_self, mul_sub, mul_one, sub_eq_zero] at this
  exact this

theorem geom_sq {A : Type} [Ring A] (x : A) (n : ℕ) (hx : x ^ n = 1) :
    (∑ i ∈ Finset.range n, x ^ i) * (∑ i ∈ Finset.range n, x ^ i) = n • ∑ i ∈ Finset.range n, x ^ i := by
  have hp : ∀ k : ℕ, (∑ i ∈ Finset.range n, x ^ i) * x ^ k = ∑ i ∈ Finset.range n, x ^ i := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← mul_assoc, ih, geom_mul x n hx]
  rw [Finset.mul_sum]
  simp only [hp, Finset.sum_const, Finset.card_range]

theorem unit_of {A : Type} [Monoid A] (U U' : A) (h1 : IsUnit (U * U')) (h2 : IsUnit (U' * U)) : IsUnit U := by
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  have hL : ((b⁻¹ : Aˣ) : A) * U' * U = 1 := by rw [mul_assoc, ← hb]; exact a.inv_mul |>.symm ▸ b.inv_mul
  have hR : U * (U' * ((a⁻¹ : Aˣ) : A)) = 1 := by rw [← mul_assoc, ← ha]; exact a.mul_inv
  have e : U' * ((a⁻¹ : Aˣ) : A) = ((b⁻¹ : Aˣ) : A) * U' := by
    calc U' * ((a⁻¹ : Aˣ) : A) = ((b⁻¹ : Aˣ) : A) * U' * U * (U' * ((a⁻¹ : Aˣ) : A)) := by rw [hL, one_mul]
      _ = ((b⁻¹ : Aˣ) : A) * U' := by rw [mul_assoc _ U, hR, mul_one]
  exact ⟨⟨U, U' * ((a⁻¹ : Aˣ) : A), hR, by rw [e, hL]⟩, rfl⟩

include H

theorem diamondNormOperator_mem_adjoin (l l' : Fin q × Fin m) : diamondNormOperator H l l' ∈ Algebra.adjoin T (Set.range (diamondOperator H)) := by
  unfold diamondNormOperator
  refine Subalgebra.sum_mem _ fun i _ => Subalgebra.pow_mem _ (Subalgebra.mul_mem _ ?_ (Subalgebra.pow_mem _ ?_ _)) _
  · exact Algebra.subset_adjoin ⟨l, rfl⟩
  · exact Algebra.subset_adjoin ⟨l', rfl⟩

theorem diamondNormOperator_mul_self (l l' : Fin q × Fin m) : diamondNormOperator H l l' * diamondNormOperator H l l' = 0 := by
  have hx : (diamondOperator H l * diamondOperator H l' ^ (M - 1)) ^ M = 1 := by
    rw [(Commute.pow_right (diamondOperator_comm H l l') _).mul_pow, diamondOperator_pow_eq_one, one_mul, ← pow_mul, mul_comm, pow_mul, diamondOperator_pow_eq_one,
      one_pow]
  unfold diamondNormOperator
  rw [geom_sq _ _ hx]
  ext v
  simp only [LinearMap.smul_apply, LinearMap.zero_apply]
  rw [← Nat.cast_smul_eq_nsmul T, H.zero, zero_smul]

def DiamondAlgebra : Type := Algebra.adjoin T (Set.range (diamondOperator H))

instance : CommRing (DiamondAlgebra H) := Algebra.adjoinCommRingOfComm T (by
  rintro _ ⟨z, rfl⟩ _ ⟨z', rfl⟩ -; exact diamondOperator_comm H z z')

def diamondAlgebraAction : DiamondAlgebra H →+* Module.End T (IwahoriPowerFixed ρ M) where
  toFun c := (c : Algebra.adjoin T (Set.range (diamondOperator H))).val
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

instance : Module (DiamondAlgebra H) (IwahoriPowerFixed ρ M) := Module.compHom _ (diamondAlgebraAction H)

theorem nilp (X : Module.End T (IwahoriPowerFixed ρ M)) (hX : ∀ z, Commute X (diamondOperator H z)) (hr : ∀ x, X x ∈ diamondNormRange H) :
    IsNilpotent X := by
  let P : (Fin q × Fin m) × (Fin q × Fin m) → DiamondAlgebra H := fun p => (⟨diamondNormOperator H p.1 p.2, diamondNormOperator_mem_adjoin H p.1 p.2⟩ :
    Algebra.adjoin T (Set.range (diamondOperator H)))
  let I : Ideal (DiamondAlgebra H) := Ideal.span (Set.range P)
  have hnil : IsNilpotent I := by
    refine (Ideal.FG.isNilpotent_iff_le_nilradical ⟨(Set.finite_range P).toFinset, by simp [I]⟩).2 ?_
    refine Ideal.span_le.2 ?_
    rintro _ ⟨p, rfl⟩
    refine ⟨2, ?_⟩
    rw [pow_two]
    exact Subtype.ext (diamondNormOperator_mul_self H p.1 p.2)
  obtain ⟨n, hn⟩ := hnil
  have hcomm : ∀ c : DiamondAlgebra H, Commute X (diamondAlgebraAction H c) := fun c =>
    Algebra.commute_of_mem_adjoin_of_forall_mem_commute (c : Algebra.adjoin T (Set.range (diamondOperator H))).2
      (by rintro _ ⟨z, rfl⟩; exact hX z)
  let Xc : IwahoriPowerFixed ρ M →ₗ[DiamondAlgebra H] IwahoriPowerFixed ρ M :=
    { toFun := X
      map_add' := X.map_add
      map_smul' := fun c v => by
        show X (diamondAlgebraAction H c v) = diamondAlgebraAction H c (X v)
        rw [← Module.End.mul_apply, ← Module.End.mul_apply, (hcomm c).eq] }
  have hr' : ∀ v, X v ∈ (I • ⊤ : Submodule (DiamondAlgebra H) (IwahoriPowerFixed ρ M)) := by
    intro v
    have h := hr v
    refine Submodule.iSup_induction _ (motive := fun x => x ∈ (I • ⊤ : Submodule (DiamondAlgebra H) (IwahoriPowerFixed ρ M))) h ?_ (Submodule.zero_mem _)
      (fun _ _ => Submodule.add_mem _)
    intro l x hx
    refine Submodule.iSup_induction _ (motive := fun x => x ∈ (I • ⊤ : Submodule (DiamondAlgebra H) (IwahoriPowerFixed ρ M))) hx ?_
      (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _)
    rintro l' _ ⟨y, rfl⟩
    show P (l, l') • y ∈ _
    exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_range_self (l, l'))) Submodule.mem_top
  have hk : ∀ k : ℕ, ∀ v, (X ^ (k + 1)) v ∈ (I ^ (k + 1) • ⊤ : Submodule (DiamondAlgebra H) (IwahoriPowerFixed ρ M)) := by
    intro k
    induction k with
    | zero => intro v; simpa using hr' v
    | succ k ih =>
      intro v
      rw [pow_succ' X, Module.End.mul_apply]
      have h2 : Xc ((X ^ (k + 1)) v) ∈ (I ^ (k + 1) • ⊤ : Submodule (DiamondAlgebra H) _).map Xc :=
        Submodule.mem_map_of_mem (ih v)
      rw [Submodule.map_smul''] at h2
      have h3 : (⊤ : Submodule (DiamondAlgebra H) (IwahoriPowerFixed ρ M)).map Xc ≤ I • ⊤ := by
        rintro _ ⟨y, _, rfl⟩; exact hr' y
      have := Submodule.smul_mono (le_refl (I ^ (k + 1))) h3 h2
      rwa [← Submodule.mul_smul, ← pow_succ] at this
  refine ⟨n + 1, ?_⟩
  ext v
  have := hk n v
  rw [pow_succ, hn, zero_mul, Submodule.zero_eq_bot, Submodule.bot_smul, Submodule.mem_bot] at this
  rw [this]; rfl

theorem commute_iwahoriPowerHeckeOp_diamondOperator (g : GQ w m) (hg : DiagonalPermutationIdentities.IsDiagonalPi g) (z : Fin q × Fin m) : Commute (iwahoriPowerHeckeOp H g) (diamondOperator H z) := by
  show iwahoriPowerHeckeOp H g * diamondOperator H z = diamondOperator H z * iwahoriPowerHeckeOp H g
  rw [iwahoriPowerHeckeOp_mul_diamondOperator, diamondOperator_mul_iwahoriPowerHeckeOp, DiagonalPermutationIdentities.IsDiagonalPi.comm hg (DiagonalPermutationIdentities.isDiagonalPi_diamondElementPi u z)]

theorem isUnit_op (g : GQ w m) (hg : DiagonalPermutationIdentities.IsDiagonalPi g) : IsUnit (iwahoriPowerHeckeOp H g) := by
  have key : ∀ g g' : GQ w m, DiagonalPermutationIdentities.IsDiagonalPi g → DiagonalPermutationIdentities.IsDiagonalPi g' → g * g' = 1 → IsUnit (iwahoriPowerHeckeOp H g * iwahoriPowerHeckeOp H g') := by
    intro g g' hg hg' e
    have : iwahoriPowerHeckeOp H g * iwahoriPowerHeckeOp H g' = 1 + (iwahoriPowerHeckeOp H g * iwahoriPowerHeckeOp H g' - 1) := by abel
    rw [this]
    refine (nilp H _ (fun z => ?_) (fun x => ?_)).isUnit_one_add
    · exact ((commute_iwahoriPowerHeckeOp_diamondOperator H g hg z).mul_left (commute_iwahoriPowerHeckeOp_diamondOperator H g' hg' z)).sub_left (Commute.one_left _)
    · have := many_op H g g' hg.mon hg'.mon x
      rw [e, op_one] at this
      exact this
  exact unit_of _ _ (key g g⁻¹ hg hg.inv (mul_inv_cancel g)) (key g⁻¹ g hg.inv hg (inv_mul_cancel g))
end NormFunctor.GeometricSumUnitOperators
end
end
section

open scoped Classical NumberField
open IsDedekindDomain
open TameTaylorWilesSystems (Fv Gv IwahoriSubgroup₃ Kx Mon uniformiserDiagonal₂ diagonalPowerOnSet firstS)

noncomputable section
namespace NormFunctor.UnitOperatorAction
open IwahoriPowerInvariants GeometricSumUnitOperators DiamondLaurentRing

variable {F : Type} [Field F] [NumberField F] {q m : ℕ} {w : Fin q → HeightOneSpectrum (𝓞 F)}
  {T N : Type} [CommRing T] [AddCommGroup N] [Module T N]
  {ρ : Representation T (GQ w m) N} {M : ℕ} {ϖ u : ∀ i, (Fv (w i))ˣ} (H : IwahoriLevelHypotheses ρ M ϖ u)
include H

def uUnit (i : Fin q) (j : ℕ) : (Module.End T (IwahoriPowerFixed ρ M))ˣ :=
  (isUnit_op H (piQ ϖ i (firstS m j)) (DiagonalPermutationIdentities.isDiagonalPi_uniformizerElement ϖ i _)).unit

theorem uUnit_val (i : Fin q) (j : ℕ) : (uUnit H i j : Module.End T (IwahoriPowerFixed ρ M)) = iwahoriPowerHeckeOp H (piQ ϖ i (firstS m j)) := rfl

theorem uUnit_commute (i i' : Fin q) (j j' : ℕ) :
    Commute (uUnit H i j : Module.End T (IwahoriPowerFixed ρ M)) (uUnit H i' j') := by
  show iwahoriPowerHeckeOp H _ * iwahoriPowerHeckeOp H _ = iwahoriPowerHeckeOp H _ * iwahoriPowerHeckeOp H _
  rw [DiagonalPermutationIdentities.uniformizerElement_eq_diagonalPow, DiagonalPermutationIdentities.uniformizerElement_eq_diagonalPow, iwahoriPowerHeckeOp_diagonal_mul H _ _ (DiagonalPermutationIdentities.antitone_expo i j) (DiagonalPermutationIdentities.antitone_expo i' j'),
    iwahoriPowerHeckeOp_diagonal_mul H _ _ (DiagonalPermutationIdentities.antitone_expo i' j') (DiagonalPermutationIdentities.antitone_expo i j)]
  congr 1; funext i''; congr 1; exact add_comm _ _

theorem commute_diamondOperator_uUnit (z : Fin q × Fin m) (i : Fin q) (j : ℕ) : Commute (diamondOperator H z) (uUnit H i j : Module.End T (IwahoriPowerFixed ρ M)) :=
  (commute_iwahoriPowerHeckeOp_diamondOperator H _ (DiagonalPermutationIdentities.isDiagonalPi_uniformizerElement ϖ i _) z).symm

def gens : Set (Module.End T (IwahoriPowerFixed ρ M)) :=
  Set.range (diamondOperator H) ∪ Set.range (fun p : Fin q × ℕ => (uUnit H p.1 p.2 : Module.End T (IwahoriPowerFixed ρ M))) ∪
    Set.range (fun p : Fin q × ℕ => ((uUnit H p.1 p.2)⁻¹ : (Module.End T (IwahoriPowerFixed ρ M))ˣ).val)

theorem gens_comm : ∀ a ∈ gens H, ∀ b ∈ gens H, a * b = b * a := by
  have h1 : ∀ a ∈ gens H, ∀ z, Commute a (diamondOperator H z) := by
    rintro a ((⟨z', rfl⟩ | ⟨p, rfl⟩) | ⟨p, rfl⟩) z
    · exact diamondOperator_comm H z' z
    · exact (commute_diamondOperator_uUnit H z p.1 p.2).symm
    · exact ((commute_diamondOperator_uUnit H z p.1 p.2).units_inv_right).symm
  have h2 : ∀ a ∈ gens H, ∀ i j, Commute a (uUnit H i j : Module.End T (IwahoriPowerFixed ρ M)) := by
    rintro a ((⟨z', rfl⟩ | ⟨p, rfl⟩) | ⟨p, rfl⟩) i j
    · exact commute_diamondOperator_uUnit H z' i j
    · exact uUnit_commute H _ _ _ _
    · exact (uUnit_commute H i p.1 j p.2).units_inv_right.symm
  intro a ha b hb
  rcases hb with ((⟨z, rfl⟩ | ⟨p, rfl⟩) | ⟨p, rfl⟩)
  · exact h1 a ha z
  · exact h2 a ha p.1 p.2
  · exact (h2 a ha p.1 p.2).units_inv_right

def CcAlg : Type := Algebra.adjoin T (gens H)

instance : CommRing (CcAlg H) := Algebra.adjoinCommRingOfComm T (fun a_ ha_ b_ hb_ _ => ((gens_comm H)) a_ ha_ b_ hb_)

def commHeckeAlgebraAction : CcAlg H →+* Module.End T (IwahoriPowerFixed ρ M) where
  toFun c := (c : Algebra.adjoin T (gens H)).val
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def commHeckeAlgebraScalars : T →+* CcAlg H where
  toFun c := (⟨algebraMap T _ c, Subalgebra.algebraMap_mem _ c⟩ : Algebra.adjoin T (gens H))
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul (algebraMap T (Module.End T (IwahoriPowerFixed ρ M))) a b)
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add (algebraMap T (Module.End T (IwahoriPowerFixed ρ M))) a b)

theorem mem_d (z : Fin q × Fin m) : diamondOperator H z ∈ Algebra.adjoin T (gens H) :=
  Algebra.subset_adjoin (Or.inl (Or.inl ⟨z, rfl⟩))

theorem mem_u (i : Fin q) (j : ℕ) : (uUnit H i j : Module.End T (IwahoriPowerFixed ρ M)) ∈ Algebra.adjoin T (gens H) :=
  Algebra.subset_adjoin (Or.inl (Or.inr ⟨(i, j), rfl⟩))

theorem uUnit_inv_mem_adjoin (i : Fin q) (j : ℕ) : ((uUnit H i j)⁻¹ : (Module.End T (IwahoriPowerFixed ρ M))ˣ).val ∈ Algebra.adjoin T (gens H) :=
  Algebra.subset_adjoin (Or.inr ⟨(i, j), rfl⟩)

def commHeckeDiamondUnit (z : Fin q × Fin m) : (CcAlg H)ˣ where
  val := (⟨diamondOperator H z, mem_d H z⟩ : Algebra.adjoin T (gens H))
  inv := (⟨diamondOperator H z ^ (M - 1), Subalgebra.pow_mem _ (mem_d H z) _⟩ : Algebra.adjoin T (gens H))
  val_inv := Subtype.ext (show diamondOperator H z * diamondOperator H z ^ (M - 1) = 1 by
    rw [← pow_succ', Nat.sub_add_cancel H.posM, diamondOperator_pow_eq_one])
  inv_val := Subtype.ext (show diamondOperator H z ^ (M - 1) * diamondOperator H z = 1 by
    rw [← pow_succ, Nat.sub_add_cancel H.posM, diamondOperator_pow_eq_one])

def tEnd (z : Fin q × Fin m) : (Module.End T (IwahoriPowerFixed ρ M))ˣ := uUnit H z.1 (z.2.val + 1) * (uUnit H z.1 z.2.val)⁻¹

theorem tEnd_mem_adjoin (z : Fin q × Fin m) : (tEnd H z : Module.End T (IwahoriPowerFixed ρ M)) ∈ Algebra.adjoin T (gens H) :=
  Subalgebra.mul_mem _ (mem_u H _ _) (uUnit_inv_mem_adjoin H _ _)

theorem tEnd_inv_mem_adjoin (z : Fin q × Fin m) : ((tEnd H z)⁻¹ : (Module.End T (IwahoriPowerFixed ρ M))ˣ).val ∈ Algebra.adjoin T (gens H) := by
  rw [tEnd, mul_inv_rev, inv_inv, Units.val_mul]
  exact Subalgebra.mul_mem _ (mem_u H _ _) (uUnit_inv_mem_adjoin H _ _)

def commHeckeTranslationUnit (z : Fin q × Fin m) : (CcAlg H)ˣ where
  val := (⟨tEnd H z, tEnd_mem_adjoin H z⟩ : Algebra.adjoin T (gens H))
  inv := (⟨((tEnd H z)⁻¹ : (Module.End T (IwahoriPowerFixed ρ M))ˣ).val, tEnd_inv_mem_adjoin H z⟩ : Algebra.adjoin T (gens H))
  val_inv := Subtype.ext (tEnd H z).mul_inv
  inv_val := Subtype.ext (tEnd H z).inv_mul

theorem pow_val {G : Type} [Monoid G] (x : G) (hx : x ^ M = 1) (k : ℕ) : x ^ (k % M) = x ^ k := by
  conv_rhs => rw [← Nat.mod_add_div k M, pow_add, pow_mul, hx, one_pow, mul_one]

theorem commHeckeDiamondUnit_pow (z : Fin q × Fin m) : commHeckeDiamondUnit H z ^ M = 1 := by
  ext1
  show (⟨diamondOperator H z ^ M, _⟩ : Algebra.adjoin T (gens H)) = 1
  exact Subtype.ext (diamondOperator_pow_eq_one H z)

def exponentToCommHeckeUnits : Multiplicative (DiamondLaurentExponent (Fin q × Fin m) M) →* (CcAlg H)ˣ where
  toFun p := (∏ z, commHeckeDiamondUnit H z ^ ((Multiplicative.toAdd p).1 z).val) * ∏ z, commHeckeTranslationUnit H z ^ ((Multiplicative.toAdd p).2 z)
  map_one' := by simp
  map_mul' p p' := by
    haveI : NeZero M := ⟨H.posM.ne'⟩
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]
    have : ∀ z, commHeckeDiamondUnit H z ^ ((Multiplicative.toAdd p).1 z + (Multiplicative.toAdd p').1 z).val =
        commHeckeDiamondUnit H z ^ ((Multiplicative.toAdd p).1 z).val * commHeckeDiamondUnit H z ^ ((Multiplicative.toAdd p').1 z).val := by
      intro z
      rw [ZMod.val_add, pow_val H _ (commHeckeDiamondUnit_pow H z), pow_add]
    simp only [this, Finset.prod_mul_distrib]
    exact mul_mul_mul_comm _ _ _ _

def diamondLaurentAction : DiamondLaurentAlgebra T (Fin q × Fin m) M →+* Module.End T (IwahoriPowerFixed ρ M) :=
  (commHeckeAlgebraAction H).comp (AddMonoidAlgebra.liftNCRingHom (commHeckeAlgebraScalars H) ((Units.coeHom (CcAlg H)).comp (exponentToCommHeckeUnits H))
    (fun _ _ => Commute.all _ _))

theorem phi_single (p : DiamondLaurentExponent (Fin q × Fin m) M) (c : T) :
    diamondLaurentAction H (AddMonoidAlgebra.single p c) = commHeckeAlgebraAction H (commHeckeAlgebraScalars H c * (exponentToCommHeckeUnits H (Multiplicative.ofAdd p) : CcAlg H)) := by
  simp [diamondLaurentAction, AddMonoidAlgebra.liftNCRingHom, AddMonoidAlgebra.liftNC_single]

theorem phi_alg (c : T) : diamondLaurentAction H (algebraMap T _ c) = algebraMap T _ c := by
  rw [show algebraMap T (DiamondLaurentAlgebra T (Fin q × Fin m) M) c = AddMonoidAlgebra.single 0 c from rfl, phi_single, ofAdd_zero,
    map_one, Units.val_one, mul_one]
  rfl

theorem chi_del [DecidableEq (Fin q × Fin m)] (z : Fin q × Fin m) :
    exponentToCommHeckeUnits H (Multiplicative.ofAdd ((Pi.single z 1, 0) : DiamondLaurentExponent (Fin q × Fin m) M)) = commHeckeDiamondUnit H z := by
  simp only [exponentToCommHeckeUnits, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, Pi.zero_apply, zpow_zero, Finset.prod_const_one,
    mul_one]
  rw [Finset.prod_eq_single z (fun z' _ hz' => by simp [Pi.single_eq_of_ne hz']) (by simp)]
  rw [Pi.single_eq_same, ZMod.val_one_eq_one_mod, pow_val H _ (commHeckeDiamondUnit_pow H z), pow_one]

theorem chi_t [DecidableEq (Fin q × Fin m)] (z : Fin q × Fin m) (k : ℤ) :
    exponentToCommHeckeUnits H (Multiplicative.ofAdd ((0, Pi.single z k) : DiamondLaurentExponent (Fin q × Fin m) M)) = commHeckeTranslationUnit H z ^ k := by
  simp only [exponentToCommHeckeUnits, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, Pi.zero_apply, ZMod.val_zero, pow_zero,
    Finset.prod_const_one, one_mul]
  rw [Finset.prod_eq_single z (fun z' _ hz' => by simp [Pi.single_eq_of_ne hz']) (by simp)]
  rw [Pi.single_eq_same]

theorem phi_del (z : Fin q × Fin m) : diamondLaurentAction H (diamondLaurentDeltaUnit z : (DiamondLaurentAlgebra T (Fin q × Fin m) M)ˣ) = diamondOperator H z := by
  show diamondLaurentAction H (AddMonoidAlgebra.single _ 1) = _
  rw [phi_single, chi_del, map_one, one_mul]
  rfl

theorem phi_t (z : Fin q × Fin m) : diamondLaurentAction H (tUnit z : (DiamondLaurentAlgebra T (Fin q × Fin m) M)ˣ) = tEnd H z := by
  show diamondLaurentAction H (AddMonoidAlgebra.single _ 1) = _
  rw [phi_single, chi_t, zpow_one, map_one, one_mul]
  rfl

theorem diamondLaurentAction_tUnit_inv (z : Fin q × Fin m) :
    diamondLaurentAction H ((tUnit z)⁻¹ : (DiamondLaurentAlgebra T (Fin q × Fin m) M)ˣ).val = ((tEnd H z)⁻¹ : (Module.End T (IwahoriPowerFixed ρ M))ˣ).val := by
  rw [show ((tUnit z)⁻¹ : (DiamondLaurentAlgebra T (Fin q × Fin m) M)ˣ).val = (tUnit z).inv from rfl]
  simp only [tUnit]
  rw [← @Pi.single_neg (Fin q × Fin m) (fun _ => ℤ) (fun a b => Classical.propDecidable (a = b)) _ z 1, phi_single,
    chi_t, zpow_neg_one, map_one, one_mul]
  rfl

end NormFunctor.UnitOperatorAction
end
end
section

open scoped Classical NumberField
open IsDedekindDomain
open TameTaylorWilesSystems (Fv Gv IwahoriSubgroup₃ Kx Mon uniformiserDiagonal₂ diagonalPowerOnSet firstS)

noncomputable section
namespace NormFunctor.WeylOperatorCongruence
open IwahoriPowerInvariants GeometricSumUnitOperators DiamondLaurentRing UnitOperatorAction

variable {F : Type} [Field F] [NumberField F] {q m : ℕ} {w : Fin q → HeightOneSpectrum (𝓞 F)}
  {T N : Type} [CommRing T] [AddCommGroup N] [Module T N]
  {ρ : Representation T (GQ w m) N} {M : ℕ} {ϖ u : ∀ i, (Fv (w i))ˣ} (H : IwahoriLevelHypotheses ρ M ϖ u)
include H

theorem commute_diamondNormOperator (X : Module.End T (IwahoriPowerFixed ρ M)) (hX : ∀ z, Commute X (diamondOperator H z)) (l l' : Fin q × Fin m) :
    Commute X (diamondNormOperator H l l') :=
  Commute.sum_right _ _ _ fun i _ => ((hX l).mul_right ((hX l').pow_right _)).pow_right _

theorem pres (X : Module.End T (IwahoriPowerFixed ρ M)) (h : ∀ l l' v, X (diamondNormOperator H l l' v) ∈ diamondNormRange H) :
    ∀ v ∈ diamondNormRange H, X v ∈ diamondNormRange H := by
  intro v hv
  refine Submodule.iSup_induction _ (motive := fun x => X x ∈ diamondNormRange H) hv ?_ (by simp) (fun a b ha hb => by
    rw [map_add]; exact Submodule.add_mem _ ha hb)
  intro l x hx
  refine Submodule.iSup_induction _ (motive := fun x => X x ∈ diamondNormRange H) hx ?_ (by simp) (fun a b ha hb => by
    rw [map_add]; exact Submodule.add_mem _ ha hb)
  rintro l' _ ⟨y, rfl⟩
  exact h l l' y

theorem diamondNormOperator_apply_mem_range (l l' : Fin q × Fin m) (v : IwahoriPowerFixed ρ M) : diamondNormOperator H l l' v ∈ diamondNormRange H :=
  Submodule.mem_iSup_of_mem l (Submodule.mem_iSup_of_mem l' (LinearMap.mem_range_self _ _))

theorem comm_pres (X : Module.End T (IwahoriPowerFixed ρ M)) (hX : ∀ z, Commute X (diamondOperator H z)) : ∀ v ∈ diamondNormRange H, X v ∈ diamondNormRange H :=
  pres H X fun l l' v => by
    rw [← Module.End.mul_apply, (commute_diamondNormOperator H X hX l l').eq, Module.End.mul_apply]
    exact diamondNormOperator_apply_mem_range H _ _ _

theorem phi_comm (r : DiamondLaurentAlgebra T (Fin q × Fin m) M) (z : Fin q × Fin m) : Commute (diamondLaurentAction H r) (diamondOperator H z) := by
  rw [← phi_del H z]
  exact Commute.map (Commute.all _ _) _

def weylOperator₂ (σ : WQ q m) : Module.End T (IwahoriPowerFixed ρ M) := iwahoriPowerHeckeOp H (permElementPi σ)

theorem weylOperator_mul_diamondOperator (σ : WQ q m) (z : Fin q × Fin m) : weylOperator₂ H σ * diamondOperator H z = diamondOperator H (z.1, σ z.1 z.2) * weylOperator₂ H σ := by
  rw [weylOperator₂, iwahoriPowerHeckeOp_mul_diamondOperator, diamondOperator_mul_iwahoriPowerHeckeOp, DiagonalPermutationIdentities.permElementPi_diQ]

theorem weylOperator_mul_diamondNormOperator (σ : WQ q m) (l l' : Fin q × Fin m) :
    weylOperator₂ H σ * diamondNormOperator H l l' = diamondNormOperator H (l.1, σ l.1 l.2) (l'.1, σ l'.1 l'.2) * weylOperator₂ H σ := by
  unfold diamondNormOperator
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : ∀ (a b : Module.End T (IwahoriPowerFixed ρ M)) (k : ℕ), weylOperator₂ H σ * a = b * weylOperator₂ H σ → weylOperator₂ H σ * a ^ k = b ^ k * weylOperator₂ H σ := by
    intro a b k hab
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, hab, ← mul_assoc, ← pow_succ]
  apply h1
  rw [← mul_assoc, weylOperator_mul_diamondOperator, mul_assoc, h1 _ _ _ (weylOperator_mul_diamondOperator H σ l'), mul_assoc]

theorem weylOperator_mem_diamondNormRange (σ : WQ q m) : ∀ v ∈ diamondNormRange H, weylOperator₂ H σ v ∈ diamondNormRange H :=
  pres H _ fun l l' v => by
    rw [← Module.End.mul_apply, weylOperator_mul_diamondNormOperator, Module.End.mul_apply]
    exact diamondNormOperator_apply_mem_range H _ _ _

theorem weylOperator_mul_sub_mem_diamondNormRange (σ τ : WQ q m) (x : IwahoriPowerFixed ρ M) : weylOperator₂ H σ (weylOperator₂ H τ x) - weylOperator₂ H (σ * τ) x ∈ diamondNormRange H := by
  rw [weylOperator₂, weylOperator₂, weylOperator₂, DiagonalPermutationIdentities.permElementPi_mul]
  exact many_op H _ _ (DiagonalPermutationIdentities.mon_permElementPi σ) (DiagonalPermutationIdentities.mon_permElementPi τ) x

theorem weylOperator_one_apply (x : IwahoriPowerFixed ρ M) : weylOperator₂ H 1 x = x := by
  rw [weylOperator₂, DiagonalPermutationIdentities.permElementPi_one, op_one]; rfl

theorem tEnd_sub_heckeOp_mem_diamondNormRange (z : Fin q × Fin m) (x : IwahoriPowerFixed ρ M) :
    (tEnd H z : Module.End T (IwahoriPowerFixed ρ M)) x - iwahoriPowerHeckeOp H (piQ ϖ z.1 {z.2}) x ∈ diamondNormRange H := by
  obtain ⟨i, j⟩ := z
  set g0 := piQ ϖ i (firstS m j.val) with hg0
  set g1 := piQ ϖ i (firstS m (j.val + 1)) with hg1
  have hd0 : DiagonalPermutationIdentities.IsDiagonalPi g0 := DiagonalPermutationIdentities.isDiagonalPi_uniformizerElement ϖ i _
  have hd1 : DiagonalPermutationIdentities.IsDiagonalPi g1 := DiagonalPermutationIdentities.isDiagonalPi_uniformizerElement ϖ i _
  have e : g1 * g0⁻¹ = piQ ϖ i {j} := by
    rw [mul_inv_eq_iff_eq_mul, hg1, hg0, DiagonalPermutationIdentities.firstS_succ _ j.isLt,
      ← DiagonalPermutationIdentities.uniformizerElement_insert _ _ _ _ (DiagonalPermutationIdentities.notMem_firstS _ j.isLt)]
  set v0 : Module.End T (IwahoriPowerFixed ρ M) := ((uUnit H i j.val)⁻¹ : (Module.End T (IwahoriPowerFixed ρ M))ˣ).val with hv0
  have hinv : ∀ y, v0 (iwahoriPowerHeckeOp H g0 y) = y := by
    intro y
    rw [hv0, ← uUnit_val, ← Module.End.mul_apply, Units.inv_mul]; rfl
  have hA : iwahoriPowerHeckeOp H g0⁻¹ x - v0 x ∈ diamondNormRange H := by
    have h1 := many_op H g0 g0⁻¹ hd0.mon hd0.inv.mon x
    rw [mul_inv_cancel, op_one] at h1
    have h2 := comm_pres H v0 (fun z => ((commute_diamondOperator_uUnit H z i j.val).units_inv_right).symm) _ h1
    rwa [map_sub, hinv] at h2
  have key : (tEnd H (i, j) : Module.End T (IwahoriPowerFixed ρ M)) x - iwahoriPowerHeckeOp H (piQ ϖ i {j}) x =
      -(iwahoriPowerHeckeOp H g1 (iwahoriPowerHeckeOp H g0⁻¹ x - v0 x)) + (iwahoriPowerHeckeOp H g1 (iwahoriPowerHeckeOp H g0⁻¹ x) - iwahoriPowerHeckeOp H (g1 * g0⁻¹) x) := by
    rw [e, map_sub]
    simp only [tEnd, Units.val_mul, Module.End.mul_apply, uUnit_val, hv0]
    abel
  rw [key]
  refine Submodule.add_mem _ (Submodule.neg_mem _ ?_) (many_op H _ _ hd1.mon hd0.inv.mon x)
  exact comm_pres H _ (fun z => commute_iwahoriPowerHeckeOp_diamondOperator H _ hd1 z) _ hA

theorem prod_cong (i : Fin q) (S : Finset (Fin m)) (x : IwahoriPowerFixed ρ M) :
    diamondLaurentAction H (∏ k ∈ S, ((tUnit (i, k) : (DiamondLaurentAlgebra T (Fin q × Fin m) M)ˣ) : DiamondLaurentAlgebra T (Fin q × Fin m) M)) x -
      iwahoriPowerHeckeOp H (piQ ϖ i S) x ∈ diamondNormRange H := by
  induction S using Finset.induction_on generalizing x with
  | empty => simp [DiagonalPermutationIdentities.uniformizerElement_empty, op_one]
  | insert k S hk ih =>
    rw [Finset.prod_insert hk, map_mul, Module.End.mul_apply, ← DiagonalPermutationIdentities.uniformizerElement_insert ϖ i k S hk, phi_t]
    set P := diamondLaurentAction H (∏ k ∈ S, ((tUnit (i, k) : (DiamondLaurentAlgebra T (Fin q × Fin m) M)ˣ) : DiamondLaurentAlgebra T (Fin q × Fin m) M))
    have a1 := tEnd_sub_heckeOp_mem_diamondNormRange H (i, k) (P x)
    have a2 := comm_pres H (iwahoriPowerHeckeOp H (piQ ϖ i {k})) (fun z => commute_iwahoriPowerHeckeOp_diamondOperator H _ (DiagonalPermutationIdentities.isDiagonalPi_uniformizerElement ϖ i _) z) _ (ih x)
    have a3 := many_op H _ _ (DiagonalPermutationIdentities.isDiagonalPi_uniformizerElement ϖ i {k}).mon (DiagonalPermutationIdentities.isDiagonalPi_uniformizerElement ϖ i S).mon x
    rw [map_sub] at a2
    have key : (tEnd H (i, k) : Module.End T (IwahoriPowerFixed ρ M)) (P x) - iwahoriPowerHeckeOp H (piQ ϖ i {k} * piQ ϖ i S) x =
        ((tEnd H (i, k) : Module.End T (IwahoriPowerFixed ρ M)) (P x) - iwahoriPowerHeckeOp H (piQ ϖ i {k}) (P x)) +
        (iwahoriPowerHeckeOp H (piQ ϖ i {k}) (P x) - iwahoriPowerHeckeOp H (piQ ϖ i {k}) (iwahoriPowerHeckeOp H (piQ ϖ i S) x)) +
        (iwahoriPowerHeckeOp H (piQ ϖ i {k}) (iwahoriPowerHeckeOp H (piQ ϖ i S) x) - iwahoriPowerHeckeOp H (piQ ϖ i {k} * piQ ϖ i S) x) := by abel
    rw [key]
    exact Submodule.add_mem _ (Submodule.add_mem _ a1 a2) a3
theorem s_tprodCongr (σ : WQ q m) (z : Fin q × Fin m) (x : IwahoriPowerFixed ρ M) :
    weylOperator₂ H σ ((tEnd H z : Module.End T (IwahoriPowerFixed ρ M)) x) - (tEnd H (z.1, σ z.1 z.2) : Module.End T (IwahoriPowerFixed ρ M)) (weylOperator₂ H σ x) ∈
      diamondNormRange H := by
  have e : permElementPi σ * piQ ϖ z.1 {z.2} = piQ ϖ z.1 {σ z.1 z.2} * permElementPi σ := DiagonalPermutationIdentities.permElementPi_piQ₂ σ ϖ z.1 z.2
  have a1 := weylOperator_mem_diamondNormRange H σ _ (tEnd_sub_heckeOp_mem_diamondNormRange H z x)
  have a2 := many_op H _ _ (DiagonalPermutationIdentities.mon_permElementPi σ) (DiagonalPermutationIdentities.isDiagonalPi_uniformizerElement ϖ z.1 {z.2}).mon x
  have a3 := many_op H _ _ (DiagonalPermutationIdentities.isDiagonalPi_uniformizerElement ϖ z.1 {σ z.1 z.2}).mon (DiagonalPermutationIdentities.mon_permElementPi σ) x
  have a4 := tEnd_sub_heckeOp_mem_diamondNormRange H (z.1, σ z.1 z.2) (weylOperator₂ H σ x)
  rw [map_sub] at a1
  rw [e] at a2
  have key : weylOperator₂ H σ ((tEnd H z : Module.End T (IwahoriPowerFixed ρ M)) x) - (tEnd H (z.1, σ z.1 z.2) : Module.End T (IwahoriPowerFixed ρ M)) (weylOperator₂ H σ x) =
      (weylOperator₂ H σ ((tEnd H z : Module.End T (IwahoriPowerFixed ρ M)) x) - weylOperator₂ H σ (iwahoriPowerHeckeOp H (piQ ϖ z.1 {z.2}) x)) +
      (iwahoriPowerHeckeOp H (permElementPi σ) (iwahoriPowerHeckeOp H (piQ ϖ z.1 {z.2}) x) - iwahoriPowerHeckeOp H (piQ ϖ z.1 {σ z.1 z.2} * permElementPi σ) x) -
      (iwahoriPowerHeckeOp H (piQ ϖ z.1 {σ z.1 z.2}) (iwahoriPowerHeckeOp H (permElementPi σ) x) - iwahoriPowerHeckeOp H (piQ ϖ z.1 {σ z.1 z.2} * permElementPi σ) x) -
      ((tEnd H (z.1, σ z.1 z.2) : Module.End T (IwahoriPowerFixed ρ M)) (weylOperator₂ H σ x) - iwahoriPowerHeckeOp H (piQ ϖ z.1 {σ z.1 z.2}) (weylOperator₂ H σ x)) := by
    simp only [weylOperator₂]; abel
  rw [key]
  exact Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.add_mem _ a1 a2) a3) a4

attribute [local instance] DiamondLaurentRing.weylPositionAction DiamondLaurentRing.rAct

theorem s_phi (σ : WQ q m) (r : DiamondLaurentAlgebra T (Fin q × Fin m) M) (x : IwahoriPowerFixed ρ M) :
    weylOperator₂ H σ (diamondLaurentAction H r x) - diamondLaurentAction H (σ • r) (weylOperator₂ H σ x) ∈ diamondNormRange H := by
  haveI : NeZero M := ⟨H.posM.ne'⟩
  let S : Subalgebra T (DiamondLaurentAlgebra T (Fin q × Fin m) M) :=
    { carrier := {r | ∀ x, weylOperator₂ H σ (diamondLaurentAction H r x) - diamondLaurentAction H (σ • r) (weylOperator₂ H σ x) ∈ diamondNormRange H}
      mul_mem' := fun {a b} ha hb x => by
        have h2 := comm_pres H (diamondLaurentAction H (σ • a)) (phi_comm H _) _ (hb x)
        rw [map_sub] at h2
        have key : weylOperator₂ H σ (diamondLaurentAction H (a * b) x) - diamondLaurentAction H (σ • (a * b)) (weylOperator₂ H σ x) =
            (weylOperator₂ H σ (diamondLaurentAction H a (diamondLaurentAction H b x)) - diamondLaurentAction H (σ • a) (weylOperator₂ H σ (diamondLaurentAction H b x))) +
            (diamondLaurentAction H (σ • a) (weylOperator₂ H σ (diamondLaurentAction H b x)) - diamondLaurentAction H (σ • a) (diamondLaurentAction H (σ • b) (weylOperator₂ H σ x))) := by
          rw [smul_mul', map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]; abel
        rw [key]
        exact Submodule.add_mem _ (ha _) h2
      add_mem' := fun {a b} ha hb x => by
        have key : weylOperator₂ H σ (diamondLaurentAction H (a + b) x) - diamondLaurentAction H (σ • (a + b)) (weylOperator₂ H σ x) =
            (weylOperator₂ H σ (diamondLaurentAction H a x) - diamondLaurentAction H (σ • a) (weylOperator₂ H σ x)) + (weylOperator₂ H σ (diamondLaurentAction H b x) - diamondLaurentAction H (σ • b) (weylOperator₂ H σ x)) := by
          rw [smul_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add]; abel
        rw [key]
        exact Submodule.add_mem _ (ha x) (hb x)
      algebraMap_mem' := fun c x => by
        show weylOperator₂ H σ (diamondLaurentAction H (algebraMap T _ c) x) - diamondLaurentAction H (σ • algebraMap T _ c) (weylOperator₂ H σ x) ∈ diamondNormRange H
        rw [smul_alg, phi_alg, Module.algebraMap_end_apply, Module.algebraMap_end_apply, map_smul, sub_self]
        exact Submodule.zero_mem _ }
  have hd : ∀ z, ((diamondLaurentDeltaUnit z : (DiamondLaurentAlgebra T (Fin q × Fin m) M)ˣ) : DiamondLaurentAlgebra T (Fin q × Fin m) M) ∈ S := by
    intro z x
    show weylOperator₂ H σ (diamondLaurentAction H _ x) - diamondLaurentAction H (σ • _) (weylOperator₂ H σ x) ∈ diamondNormRange H
    rw [smul_del, show σ • z = (z.1, σ z.1 z.2) from rfl, phi_del, phi_del, ← Module.End.mul_apply,
      ← Module.End.mul_apply, weylOperator_mul_diamondOperator, sub_self]
    exact Submodule.zero_mem _
  have ht : ∀ z, ((tUnit z : (DiamondLaurentAlgebra T (Fin q × Fin m) M)ˣ) : DiamondLaurentAlgebra T (Fin q × Fin m) M) ∈ S := by
    intro z x
    show weylOperator₂ H σ (diamondLaurentAction H _ x) - diamondLaurentAction H (σ • _) (weylOperator₂ H σ x) ∈ diamondNormRange H
    rw [smul_t, phi_t, phi_t]
    exact s_tprodCongr H σ z x
  have hi : ∀ z, ((tUnit z)⁻¹ : (DiamondLaurentAlgebra T (Fin q × Fin m) M)ˣ).val ∈ S := by
    intro z x
    show weylOperator₂ H σ (diamondLaurentAction H _ x) - diamondLaurentAction H (σ • _) (weylOperator₂ H σ x) ∈ diamondNormRange H
    have hs : σ • ((tUnit z)⁻¹ : (DiamondLaurentAlgebra T (Fin q × Fin m) M)ˣ).val = ((tUnit (σ • z))⁻¹ : (DiamondLaurentAlgebra T (Fin q × Fin m) M)ˣ).val := by
      apply Units.eq_inv_of_mul_eq_one_left
      rw [← smul_t, ← smul_mul', Units.mul_inv, smul_one]
    rw [hs, diamondLaurentAction_tUnit_inv, diamondLaurentAction_tUnit_inv]
    set y := ((tEnd H z)⁻¹ : (Module.End T (IwahoriPowerFixed ρ M))ˣ).val x
    have h1 := s_tprodCongr H σ z y
    have hy : (tEnd H z : Module.End T (IwahoriPowerFixed ρ M)) y = x := by
      simp only [y]; rw [← Module.End.mul_apply, Units.mul_inv]; rfl
    rw [hy] at h1
    have hc : ∀ z', Commute ((tEnd H (z.1, σ z.1 z.2))⁻¹ : (Module.End T (IwahoriPowerFixed ρ M))ˣ).val (diamondOperator H z') := by
      intro z'; rw [← diamondLaurentAction_tUnit_inv]; exact phi_comm H _ z'
    have h2 := comm_pres H _ hc _ h1
    rw [map_sub] at h2
    have e2 : ((tEnd H (z.1, σ z.1 z.2))⁻¹ : (Module.End T (IwahoriPowerFixed ρ M))ˣ).val
        ((tEnd H (z.1, σ z.1 z.2) : Module.End T (IwahoriPowerFixed ρ M)) (weylOperator₂ H σ y)) = weylOperator₂ H σ y := by
      rw [← Module.End.mul_apply, Units.inv_mul]; rfl
    rw [e2] at h2
    have := Submodule.neg_mem _ h2
    rwa [neg_sub] at this
  have htop := sub_top S hd ht hi
  have hr : r ∈ S := htop ▸ Algebra.mem_top
  exact hr x
end NormFunctor.WeylOperatorCongruence
end
end
section

open scoped Classical NumberField
open IsDedekindDomain
open TameTaylorWilesSystems (Fv Gv IwahoriSubgroup₃ Kx Mon uniformiserDiagonal₂ diagonalPowerOnSet firstS)

noncomputable section
namespace NormFunctor.DeepLevelModule
open IwahoriPowerInvariants GeometricSumUnitOperators DiamondLaurentRing UnitOperatorAction WeylOperatorCongruence

variable {F : Type} [Field F] [NumberField F] {q m : ℕ} {w : Fin q → HeightOneSpectrum (𝓞 F)}
  {T N : Type} [CommRing T] [AddCommGroup N] [Module T N]
  {ρ : Representation T (GQ w m) N} {M : ℕ} {ϖ u : ∀ i, (Fv (w i))ˣ}

structure CoinductionHypotheses (ρ : Representation T (GQ w m) N) (M : ℕ) (u : ∀ i, (Fv (w i))ˣ) {A : Type} [CommRing A]
    (a : A →+* T) : Prop where
  surjOnIwahori : ∀ y ∈ fixedVectors₂ ρ (IwQ w m), ∃ x ∈ fixedVectors₂ ρ (IwahoriPowerSubgroupPi w m M), hkG ρ (IwQ w m) (IwahoriPowerSubgroupPi w m M) 1 x = y
  onKl : ∀ y ∈ fixedVectors₂ ρ (MaximalCompactAtQ w m), ∃ x ∈ fixedVectors₂ ρ (IwahoriPowerSubgroupPi w m M), hkG ρ (MaximalCompactAtQ w m) (IwahoriPowerSubgroupPi w m M) 1 x = y
  kerT : ∀ (𝔠 : Ideal A), ∀ x ∈ fixedVectors₂ ρ (IwahoriPowerSubgroupPi w m M), hkG ρ (IwQ w m) (IwahoriPowerSubgroupPi w m M) 1 x ∈ 𝔠.map a • fixedVectors₂ ρ (IwQ w m) ↔
    x ∈ 𝔠.map a • fixedVectors₂ ρ (IwahoriPowerSubgroupPi w m M) ⊔ ⨆ z, (fixedVectors₂ ρ (IwahoriPowerSubgroupPi w m M)).map (ρ (diamondElementPi u z) - 1)
  satK : ∀ (𝔠 : Ideal A), ∀ y ∈ fixedVectors₂ ρ (MaximalCompactAtQ w m), y ∈ 𝔠.map a • fixedVectors₂ ρ (IwQ w m) → y ∈ 𝔠.map a • fixedVectors₂ ρ (MaximalCompactAtQ w m)
  invK : ∀ (𝔠 𝔠' : Ideal A), (∀ c, 2 * c ∈ 𝔠 → c ∈ 𝔠') → ∀ x ∈ fixedVectors₂ ρ (IwQ w m),
    (∀ σ : WQ q m, hkG ρ (IwQ w m) (IwQ w m) (permElementPi σ) x - x ∈ 𝔠.map a • fixedVectors₂ ρ (IwQ w m)) →
    ∃ y ∈ fixedVectors₂ ρ (MaximalCompactAtQ w m), x - y ∈ 𝔠'.map a • fixedVectors₂ ρ (IwQ w m)

variable (H : IwahoriLevelHypotheses ρ M ϖ u)

def IwahoriPowerModule (H : IwahoriLevelHypotheses ρ M ϖ u) : Type := IwahoriPowerFixed ρ M

instance : AddCommGroup (IwahoriPowerModule H) := inferInstanceAs (AddCommGroup (IwahoriPowerFixed ρ M))

instance : Module (DiamondLaurentAlgebra T (Fin q × Fin m) M) (IwahoriPowerModule H) := Module.compHom (IwahoriPowerFixed ρ M) (diamondLaurentAction H)

def iwahoriPowerModuleEquiv : IwahoriPowerModule H ≃+ IwahoriPowerFixed ρ M := AddEquiv.refl _

theorem iwahoriPowerModuleEquiv_smul (r : DiamondLaurentAlgebra T (Fin q × Fin m) M) (x : IwahoriPowerModule H) : iwahoriPowerModuleEquiv H (r • x) = diamondLaurentAction H r (iwahoriPowerModuleEquiv H x) := rfl

include H

def traceToIwahori : IwahoriPowerFixed ρ M →ₗ[T] N := (hkG ρ (IwQ w m) (IwahoriPowerSubgroupPi w m M) 1).comp (IwahoriPowerFixed ρ M).subtype

theorem tr_mem (x : IwahoriPowerFixed ρ M) : traceToIwahori x ∈ fixedVectors₂ ρ (IwQ w m) := hk_mem H _ _ (by simp) (by simp) 1 x x.2

def kerS (ρ : Representation T (GQ w m) N) (M : ℕ) (u : ∀ i, (Fv (w i))ˣ) : Submodule T N := ⨆ z, (fixedVectors₂ ρ (IwahoriPowerSubgroupPi w m M)).map (ρ (diamondElementPi u z) - 1)

theorem phi_inv_del (z : Fin q × Fin m) :
    diamondLaurentAction H (((diamondLaurentDeltaUnit z)⁻¹ : (DiamondLaurentAlgebra T (Fin q × Fin m) M)ˣ) : DiamondLaurentAlgebra T (Fin q × Fin m) M) = diamondOperator H z ^ (M - 1) := by
  have h1 : diamondLaurentAction H (((diamondLaurentDeltaUnit z)⁻¹ : (DiamondLaurentAlgebra T (Fin q × Fin m) M)ˣ) : DiamondLaurentAlgebra T (Fin q × Fin m) M) * diamondOperator H z = 1 := by
    rw [← phi_del, ← map_mul, Units.inv_mul, map_one]
  calc _ = diamondLaurentAction H (((diamondLaurentDeltaUnit z)⁻¹ : (DiamondLaurentAlgebra T (Fin q × Fin m) M)ˣ) : DiamondLaurentAlgebra T (Fin q × Fin m) M) * diamondOperator H z ^ M := by
        rw [diamondOperator_pow_eq_one, mul_one]
    _ = diamondOperator H z ^ (M - 1) := by
        have e : diamondOperator H z ^ M = diamondOperator H z * diamondOperator H z ^ (M - 1) := by rw [← pow_succ', Nat.sub_add_cancel H.posM]
        rw [e, ← mul_assoc, h1, one_mul]

theorem nrm_le (x : IwahoriPowerFixed ρ M) (hx : x ∈ diamondNormRange H) :
    ((iwahoriPowerModuleEquiv H).symm x) ∈ (ratioNormIdeal M (diamondLaurentDeltaUnit (T := T) (ι := Fin q × Fin m) (M := M)) • ⊤ : Submodule (DiamondLaurentAlgebra T (Fin q × Fin m) M) (IwahoriPowerModule H)) := by
  refine Submodule.iSup_induction _ (motive := fun v => (iwahoriPowerModuleEquiv H).symm v ∈
    (ratioNormIdeal M (diamondLaurentDeltaUnit (T := T) (ι := Fin q × Fin m) (M := M)) • ⊤ : Submodule (DiamondLaurentAlgebra T (Fin q × Fin m) M) (IwahoriPowerModule H))) hx ?_
    (by simp) (fun a b ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
  intro l v hv
  refine Submodule.iSup_induction _ (motive := fun v => (iwahoriPowerModuleEquiv H).symm v ∈
    (ratioNormIdeal M (diamondLaurentDeltaUnit (T := T) (ι := Fin q × Fin m) (M := M)) • ⊤ : Submodule (DiamondLaurentAlgebra T (Fin q × Fin m) M) (IwahoriPowerModule H))) hv ?_
    (by simp) (fun a b ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
  rintro l' _ ⟨y, rfl⟩
  have e : (iwahoriPowerModuleEquiv H).symm (diamondNormOperator H l l' y) = (∑ i ∈ Finset.range M,
      (((diamondLaurentDeltaUnit l * (diamondLaurentDeltaUnit l')⁻¹ : (DiamondLaurentAlgebra T (Fin q × Fin m) M)ˣ)) : DiamondLaurentAlgebra T (Fin q × Fin m) M) ^ i) • (iwahoriPowerModuleEquiv H).symm y := by
    apply (iwahoriPowerModuleEquiv H).injective
    rw [iwahoriPowerModuleEquiv_smul, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    simp only [map_sum, map_pow, map_mul, Units.val_mul, phi_del, phi_inv_del H, diamondNormOperator]
  rw [e]
  exact Submodule.smul_mem_smul (Ideal.subset_span ⟨l, l', rfl⟩) Submodule.mem_top

theorem M_zero : ((M : ℕ) : DiamondLaurentAlgebra T (Fin q × Fin m) M) = 0 := by
  rw [← map_natCast (algebraMap T (DiamondLaurentAlgebra T (Fin q × Fin m) M)), H.zero, map_zero]

theorem kerS_le : kerS ρ M u ≤ IwahoriPowerFixed ρ M := by
  refine iSup_le fun z => ?_
  rintro _ ⟨v, hv, rfl⟩
  have : (ρ (diamondElementPi u z) - 1) v = ((diamondOperator H z ⟨v, hv⟩ - ⟨v, hv⟩ : IwahoriPowerFixed ρ M) : N) := by
    rw [Submodule.coe_sub, diamondOperator_apply]; rfl
  rw [this]; exact Submodule.coe_mem _

theorem gen_mem (z : Fin q × Fin m) (v : IwahoriPowerFixed ρ M) : ((diamondOperator H z v - v : IwahoriPowerFixed ρ M) : N) ∈ kerS ρ M u := by
  refine Submodule.mem_iSup_of_mem z ⟨v, v.2, ?_⟩
  rw [Submodule.coe_sub, diamondOperator_apply]; rfl

theorem kerS_phi (r : DiamondLaurentAlgebra T (Fin q × Fin m) M) (v : IwahoriPowerFixed ρ M) (hv : (v : N) ∈ kerS ρ M u) :
    (diamondLaurentAction H r v : N) ∈ kerS ρ M u := by
  let S' : Submodule T (IwahoriPowerFixed ρ M) := (kerS ρ M u).comap ((IwahoriPowerFixed ρ M).subtype ∘ₗ diamondLaurentAction H r)
  have hle : kerS ρ M u ≤ S'.map (IwahoriPowerFixed ρ M).subtype := by
    refine iSup_le fun z => ?_
    rintro _ ⟨v', hv', rfl⟩
    refine ⟨diamondOperator H z ⟨v', hv'⟩ - ⟨v', hv'⟩, ?_, ?_⟩
    · show (diamondLaurentAction H r (diamondOperator H z ⟨v', hv'⟩ - ⟨v', hv'⟩) : N) ∈ kerS ρ M u
      rw [map_sub, ← Module.End.mul_apply, (phi_comm H r z).eq, Module.End.mul_apply]
      exact gen_mem H z _
    · show ((diamondOperator H z ⟨v', hv'⟩ - ⟨v', hv'⟩ : IwahoriPowerFixed ρ M) : N) = _
      rw [Submodule.coe_sub, diamondOperator_apply]; rfl
  obtain ⟨v', hv', e⟩ := hle hv
  rw [show v = v' from Subtype.ext e.symm]
  exact hv'

def dSub : Submodule (DiamondLaurentAlgebra T (Fin q × Fin m) M) (IwahoriPowerModule H) := diamondAugmentationIdeal (diamondLaurentDeltaUnit (T := T) (ι := Fin q × Fin m) (M := M)) • ⊤

theorem gen_mem' (z : Fin q × Fin m) (v : IwahoriPowerFixed ρ M) : (ρ (diamondElementPi u z) - 1) (v : N) ∈ kerS ρ M u :=
  Submodule.mem_iSup_of_mem z ⟨v, v.2, rfl⟩

theorem diamondOperator_sub_mem_dSub (z : Fin q × Fin m) (v : IwahoriPowerFixed ρ M) : (iwahoriPowerModuleEquiv H).symm (diamondOperator H z v - v) ∈ dSub H := by
  have e : (iwahoriPowerModuleEquiv H).symm (diamondOperator H z v - v) =
      (((diamondLaurentDeltaUnit z : (DiamondLaurentAlgebra T (Fin q × Fin m) M)ˣ) : DiamondLaurentAlgebra T (Fin q × Fin m) M) - 1) • (iwahoriPowerModuleEquiv H).symm v := by
    apply (iwahoriPowerModuleEquiv H).injective
    rw [iwahoriPowerModuleEquiv_smul]
    simp only [AddEquiv.apply_symm_apply]
    rw [map_sub (diamondLaurentAction H), phi_del, map_one, LinearMap.sub_apply, Module.End.one_apply]
  rw [e]
  exact Submodule.smul_mem_smul (Ideal.subset_span ⟨z, rfl⟩) Submodule.mem_top

theorem ker_iff {A : Type} [CommRing A] {a : A →+* T} (HC : CoinductionHypotheses ρ M u a) (x : IwahoriPowerModule H) :
    x ∈ dSub H ↔ traceToIwahori (iwahoriPowerModuleEquiv H x) = 0 := by
  have h0 : ∀ v : IwahoriPowerFixed ρ M, traceToIwahori v = 0 ↔ (v : N) ∈ kerS ρ M u := by
    intro v
    have := HC.kerT ⊥ v v.2
    rw [Ideal.map_bot, Submodule.bot_smul, Submodule.bot_smul, bot_sup_eq, Submodule.mem_bot] at this
    exact this
  rw [h0]
  constructor
  · intro hx
    let KS : Submodule (DiamondLaurentAlgebra T (Fin q × Fin m) M) (IwahoriPowerModule H) :=
      { carrier := {x | (iwahoriPowerModuleEquiv H x : N) ∈ kerS ρ M u}
        add_mem' := fun {a b} ha hb => by
          simp only [Set.mem_ofPred_eq, map_add, Submodule.coe_add] at ha hb ⊢
          exact Submodule.add_mem _ ha hb
        zero_mem' := by simp
        smul_mem' := fun r x hx => kerS_phi H r _ hx }
    have hle : dSub H ≤ KS := by
      refine Submodule.smul_le.2 fun r hr n _ => ?_
      induction hr using Submodule.span_induction with
      | mem r hr =>
        obtain ⟨z, rfl⟩ := hr
        show (iwahoriPowerModuleEquiv H (_ • n) : N) ∈ kerS ρ M u
        rw [iwahoriPowerModuleEquiv_smul, map_sub, phi_del, map_one, LinearMap.sub_apply, Module.End.one_apply]
        exact gen_mem H z _
      | zero => rw [zero_smul]; exact KS.zero_mem
      | add r s _ _ hr hs => rw [add_smul]; exact KS.add_mem hr hs
      | smul c r _ hr => rw [smul_eq_mul, mul_smul]; exact KS.smul_mem c hr
    exact hle hx
  · intro hx
    have key : ∀ y ∈ kerS ρ M u, ∃ h : y ∈ IwahoriPowerFixed ρ M, (iwahoriPowerModuleEquiv H).symm ⟨y, h⟩ ∈ dSub H := by
      intro y hy
      refine Submodule.iSup_induction _ (motive := fun y => ∃ h : y ∈ IwahoriPowerFixed ρ M, (iwahoriPowerModuleEquiv H).symm ⟨y, h⟩ ∈ dSub H) hy ?_
        ⟨Submodule.zero_mem _, by rw [show (⟨0, Submodule.zero_mem _⟩ : IwahoriPowerFixed ρ M) = 0 from rfl, map_zero]; exact (dSub H).zero_mem⟩ ?_
      · rintro z _ ⟨v', hv', rfl⟩
        refine ⟨kerS_le H (gen_mem' H z ⟨v', hv'⟩), ?_⟩
        have := diamondOperator_sub_mem_dSub H z ⟨v', hv'⟩
        convert this using 2
        apply Subtype.ext
        rw [Submodule.coe_sub, diamondOperator_apply]; rfl
      · rintro y1 y2 ⟨h1, e1⟩ ⟨h2, e2⟩
        refine ⟨Submodule.add_mem _ h1 h2, ?_⟩
        have := (dSub H).add_mem e1 e2
        rw [← map_add] at this
        exact this
    obtain ⟨h, e⟩ := key _ hx
    have : x = (iwahoriPowerModuleEquiv H).symm ⟨_, h⟩ := by
      apply (iwahoriPowerModuleEquiv H).injective; rw [AddEquiv.apply_symm_apply]
    rw [this]; exact e
end NormFunctor.DeepLevelModule
end
end
section

open scoped Classical NumberField
open IsDedekindDomain MvPolynomial
open TameTaylorWilesSystems (Fv Gv IwahoriSubgroup₃ Kx Mon uniformiserDiagonal₂ diagonalPowerOnSet firstS)

noncomputable section
namespace NormFunctor.TraceToIwahoriLevel
open IwahoriPowerInvariants GeometricSumUnitOperators DiamondLaurentRing UnitOperatorAction WeylOperatorCongruence DeepLevelModule

variable {F : Type} [Field F] [NumberField F] {q m : ℕ} {w : Fin q → HeightOneSpectrum (𝓞 F)}
  {T N : Type} [CommRing T] [AddCommGroup N] [Module T N]
  {ρ : Representation T (GQ w m) N} {M : ℕ} {ϖ u : ∀ i, (Fv (w i))ˣ} (H : IwahoriLevelHypotheses ρ M ϖ u)
  {A : Type} [CommRing A] {a : A →+* T} (HC : CoinductionHypotheses ρ M u a)
include H HC

theorem tr_nrm (x : IwahoriPowerFixed ρ M) (hx : x ∈ diamondNormRange H) : traceToIwahori x = 0 := by
  have h1 := nrm_le H x hx
  have h2 : (iwahoriPowerModuleEquiv H).symm x ∈ dSub H :=
    Submodule.smul_mono_left (normIdeal_le_diamondAugmentationIdeal M _ (M_zero H)) h1
  have := (ker_iff H HC _).1 h2
  simpa using this

theorem tr_cong (x y : IwahoriPowerFixed ρ M) (h : x - y ∈ diamondNormRange H) : traceToIwahori x = traceToIwahori y := by
  have := tr_nrm H HC _ h
  rwa [map_sub, sub_eq_zero] at this

omit HC in
theorem tr_op (g : GQ w m) (hg : ∀ i, Mon (g i)) (x : IwahoriPowerFixed ρ M) :
    traceToIwahori (iwahoriPowerHeckeOp H g x) = hkG ρ (IwQ w m) (IwQ w m) g (traceToIwahori x) :=
  (H.level.1 x x.2).1 g hg

theorem tr_prod (i : Fin q) (S : Finset (Fin m)) (x : IwahoriPowerFixed ρ M) :
    traceToIwahori (diamondLaurentAction H (∏ k ∈ S, ((tUnit (i, k) : (DiamondLaurentAlgebra T (Fin q × Fin m) M)ˣ) : DiamondLaurentAlgebra T (Fin q × Fin m) M)) x) =
      hkG ρ (IwQ w m) (IwQ w m) (piQ ϖ i S) (traceToIwahori x) := by
  rw [tr_cong H HC _ _ (prod_cong H i S x), tr_op H _ (DiagonalPermutationIdentities.isDiagonalPi_uniformizerElement ϖ i S).mon]

theorem trIw_phiR_alpha (z : Fin q × Fin m) (x : IwahoriPowerFixed ρ M) (hx : traceToIwahori x ∈ fixedVectors₂ ρ (MaximalCompactAtQ w m)) :
    traceToIwahori (diamondLaurentAction H (alpha (T := T) (M := M) q m (X z)) x) =
      hkG ρ (MaximalCompactAtQ w m) (MaximalCompactAtQ w m) (piQ ϖ z.1 (firstS m (z.2.val + 1))) (traceToIwahori x) := by
  rw [H.level.2 H.norm1 _ hx z.1 (z.2.val + 1) z.2.isLt, alpha_X]
  unfold elementarySymmetricValue
  rw [map_sum, LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun S _ => tr_prod H HC z.1 S x

def sphericalOperator (z : Fin q × Fin m) : Module.End T (fixedVectors₂ ρ (MaximalCompactAtQ w m)) :=
  (hkG ρ (MaximalCompactAtQ w m) (MaximalCompactAtQ w m) (piQ ϖ z.1 (firstS m (z.2.val + 1)))).restrict
    (hk_mem H _ _ (by simp) (by simp) _)

theorem mem_fixed_iwahori_of_maximalCompact (y : fixedVectors₂ ρ (MaximalCompactAtQ w m)) : (y : N) ∈ fixedVectors₂ ρ (IwQ w m) := by
  have := y.2
  simp only [fixedVectors₂, Submodule.mem_iInf] at this ⊢
  exact fun g hg => this g (DiagonalPermutationIdentities.iwahori_le_maximalCompactAtQ hg)

theorem sphericalOperator_comm₂ (z z' : Fin q × Fin m) : sphericalOperator H z * sphericalOperator H z' = sphericalOperator H z' * sphericalOperator H z := by
  ext y
  obtain ⟨x, hx, e⟩ := HC.surjOnIwahori y (mem_fixed_iwahori_of_maximalCompact H HC y)
  have hy : traceToIwahori (⟨x, hx⟩ : IwahoriPowerFixed ρ M) = y := e
  have key : ∀ z z' : Fin q × Fin m, ((sphericalOperator H z * sphericalOperator H z') y : N) =
      traceToIwahori (diamondLaurentAction H (alpha (T := T) (M := M) q m (X z) * alpha q m (X z')) ⟨x, hx⟩) := by
    intro z z'
    have h1 : traceToIwahori (diamondLaurentAction H (alpha (T := T) (M := M) q m (X z')) ⟨x, hx⟩) = (sphericalOperator H z' y : N) := by
      rw [trIw_phiR_alpha H HC z' _ (hy ▸ y.2), hy]; rfl
    rw [map_mul, show (diamondLaurentAction H (alpha (T := T) (M := M) q m (X z)) * diamondLaurentAction H (alpha q m (X z'))) ⟨x, hx⟩ =
      diamondLaurentAction H (alpha (T := T) (M := M) q m (X z)) (diamondLaurentAction H (alpha q m (X z')) ⟨x, hx⟩) from rfl,
      trIw_phiR_alpha H HC z _ (h1 ▸ (sphericalOperator H z' y).2), h1]
    rfl
  rw [key, key, mul_comm]
omit HC in
def SphericalOperatorAlgebra (H : IwahoriLevelHypotheses ρ M ϖ u) (HC : CoinductionHypotheses ρ M u a) : Type := Algebra.adjoin T (Set.range (sphericalOperator H))

instance : CommRing (SphericalOperatorAlgebra H HC) := Algebra.adjoinCommRingOfComm T (by
  rintro _ ⟨z, rfl⟩ _ ⟨z', rfl⟩ -; exact sphericalOperator_comm₂ H HC z z')

def sphericalAlgebraAction : SphericalOperatorAlgebra H HC →+* Module.End T (fixedVectors₂ ρ (MaximalCompactAtQ w m)) where
  toFun c := (c : Algebra.adjoin T (Set.range (sphericalOperator H))).val
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def sphericalAlgebraScalars : T →+* SphericalOperatorAlgebra H HC where
  toFun c := (⟨algebraMap T _ c, Subalgebra.algebraMap_mem _ c⟩ : Algebra.adjoin T (Set.range (sphericalOperator H)))
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul (algebraMap T (Module.End T (fixedVectors₂ ρ (MaximalCompactAtQ w m)))) a b)
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add (algebraMap T (Module.End T (fixedVectors₂ ρ (MaximalCompactAtQ w m)))) a b)

def sphericalPolynomialAction : MvPolynomial (Fin q × Fin m) T →+* Module.End T (fixedVectors₂ ρ (MaximalCompactAtQ w m)) :=
  (sphericalAlgebraAction H HC).comp (eval₂Hom (sphericalAlgebraScalars H HC)
    fun z => (⟨sphericalOperator H z, Algebra.subset_adjoin ⟨z, rfl⟩⟩ : Algebra.adjoin T (Set.range (sphericalOperator H))))

theorem psi_C (c : T) : sphericalPolynomialAction H HC (C c) = algebraMap T _ c := by
  simp only [sphericalPolynomialAction, RingHom.comp_apply]
  erw [MvPolynomial.eval₂Hom_C]; rfl

theorem psi_X (z : Fin q × Fin m) : sphericalPolynomialAction H HC (X z) = sphericalOperator H z := by
  simp only [sphericalPolynomialAction, RingHom.comp_apply]
  erw [MvPolynomial.eval₂Hom_X']; rfl

theorem tr_alpha (f : MvPolynomial (Fin q × Fin m) T) (x : IwahoriPowerFixed ρ M) (hx : traceToIwahori x ∈ fixedVectors₂ ρ (MaximalCompactAtQ w m)) :
    traceToIwahori (diamondLaurentAction H (alpha (T := T) (M := M) q m f) x) = (sphericalPolynomialAction H HC f ⟨traceToIwahori x, hx⟩ : N) := by
  induction f using MvPolynomial.induction_on generalizing x with
  | C c =>
    rw [alpha_C, phi_alg, psi_C, Module.algebraMap_end_apply, Module.algebraMap_end_apply, map_smul]; rfl
  | add p p' hp hp' =>
    rw [map_add, map_add, LinearMap.add_apply, map_add, hp x hx, hp' x hx, map_add, LinearMap.add_apply]; rfl
  | mul_X p z ih =>
    have h1 : traceToIwahori (diamondLaurentAction H (alpha (T := T) (M := M) q m (X z)) x) = (sphericalOperator H z ⟨traceToIwahori x, hx⟩ : N) := by
      rw [trIw_phiR_alpha H HC z x hx]; rfl
    rw [map_mul, map_mul, show (diamondLaurentAction H (alpha (T := T) (M := M) q m p) * diamondLaurentAction H (alpha q m (X z))) x =
      diamondLaurentAction H (alpha (T := T) (M := M) q m p) (diamondLaurentAction H (alpha q m (X z)) x) from rfl,
      ih _ (h1 ▸ (sphericalOperator H z ⟨traceToIwahori x, hx⟩).2), map_mul, Module.End.mul_apply, psi_X]
    congr 2
    exact Subtype.ext h1
end NormFunctor.TraceToIwahoriLevel
end
end
section

open scoped Classical NumberField
open IsDedekindDomain MvPolynomial
open TameTaylorWilesSystems (Fv Gv IwahoriSubgroup₃ Kx Mon uniformiserDiagonal₂ diagonalPowerOnSet firstS)

noncomputable section
namespace NormFunctor.SphericalLevelModule
open IwahoriPowerInvariants GeometricSumUnitOperators DiamondLaurentRing UnitOperatorAction WeylOperatorCongruence DeepLevelModule TraceToIwahoriLevel

variable {F : Type} [Field F] [NumberField F] {q m : ℕ} {w : Fin q → HeightOneSpectrum (𝓞 F)}
  {T N : Type} [CommRing T] [AddCommGroup N] [Module T N]
  {ρ : Representation T (GQ w m) N} {M : ℕ} {ϖ u : ∀ i, (Fv (w i))ˣ} (H : IwahoriLevelHypotheses ρ M ϖ u)
  {A : Type} [CommRing A] {a : A →+* T} (HC : CoinductionHypotheses ρ M u a)

def SphericalModule (H : IwahoriLevelHypotheses ρ M ϖ u) (HC : CoinductionHypotheses ρ M u a) : Type := fixedVectors₂ ρ (MaximalCompactAtQ w m)

instance : AddCommGroup (SphericalModule H HC) := inferInstanceAs (AddCommGroup (fixedVectors₂ ρ (MaximalCompactAtQ w m)))

instance : Module (MvPolynomial (Fin q × Fin m) T) (SphericalModule H HC) := Module.compHom (fixedVectors₂ ρ (MaximalCompactAtQ w m)) (sphericalPolynomialAction H HC)

def sphericalModuleEquiv : SphericalModule H HC ≃+ fixedVectors₂ ρ (MaximalCompactAtQ w m) := AddEquiv.refl _

theorem sphericalModuleEquiv_smul (f : MvPolynomial (Fin q × Fin m) T) (y : SphericalModule H HC) : sphericalModuleEquiv H HC (f • y) = sphericalPolynomialAction H HC f (sphericalModuleEquiv H HC y) :=
  rfl

abbrev IwahoriLevelQuotient (H : IwahoriLevelHypotheses ρ M ϖ u) : Type := IwahoriPowerModule H ⧸ dSub H

include H HC

theorem quotient_mk_eq_iff_trace_eq (x x' : IwahoriPowerModule H) :
    (Submodule.Quotient.mk x : IwahoriLevelQuotient H) = Submodule.Quotient.mk x' ↔ traceToIwahori (iwahoriPowerModuleEquiv H x) = traceToIwahori (iwahoriPowerModuleEquiv H x') := by
  rw [Submodule.Quotient.eq, ker_iff H HC, map_sub, map_sub, sub_eq_zero]

theorem ex_pre (y : SphericalModule H HC) : ∃ x : IwahoriPowerModule H, traceToIwahori (iwahoriPowerModuleEquiv H x) = (sphericalModuleEquiv H HC y : N) := by
  obtain ⟨x, hx, e⟩ := HC.surjOnIwahori _ (mem_fixed_iwahori_of_maximalCompact H HC (sphericalModuleEquiv H HC y))
  exact ⟨(iwahoriPowerModuleEquiv H).symm ⟨x, hx⟩, e⟩

def sphericalToIwahoriQuotientFun (y : SphericalModule H HC) : IwahoriLevelQuotient H := Submodule.Quotient.mk (ex_pre H HC y).choose

theorem inc_spec (y : SphericalModule H HC) (x : IwahoriPowerModule H) :
    sphericalToIwahoriQuotientFun H HC y = Submodule.Quotient.mk x ↔ traceToIwahori (iwahoriPowerModuleEquiv H x) = (sphericalModuleEquiv H HC y : N) := by
  rw [sphericalToIwahoriQuotientFun, quotient_mk_eq_iff_trace_eq H HC, (ex_pre H HC y).choose_spec, eq_comm]

def sphericalToIwahoriQuotient : SphericalModule H HC →+ IwahoriLevelQuotient H where
  toFun := sphericalToIwahoriQuotientFun H HC
  map_zero' := by
    rw [← Submodule.Quotient.mk_zero, inc_spec]
    simp
  map_add' y y' := by
    obtain ⟨x, hx⟩ := ex_pre H HC y
    obtain ⟨x', hx'⟩ := ex_pre H HC y'
    rw [(inc_spec H HC y x).2 hx, (inc_spec H HC y' x').2 hx', ← Submodule.Quotient.mk_add, inc_spec, map_add,
      map_add, hx, hx', map_add, Submodule.coe_add]

theorem inc_mk (y : SphericalModule H HC) (x : IwahoriPowerModule H) (h : traceToIwahori (iwahoriPowerModuleEquiv H x) = (sphericalModuleEquiv H HC y : N)) :
    sphericalToIwahoriQuotient H HC y = Submodule.Quotient.mk x := (inc_spec H HC y x).2 h

theorem inc_smul (f : MvPolynomial (Fin q × Fin m) T) (y : SphericalModule H HC) :
    sphericalToIwahoriQuotient H HC (f • y) = alpha (T := T) (M := M) q m f • sphericalToIwahoriQuotient H HC y := by
  obtain ⟨x, hx⟩ := ex_pre H HC y
  rw [inc_mk H HC y x hx, ← Submodule.Quotient.mk_smul]
  apply inc_mk
  rw [iwahoriPowerModuleEquiv_smul, tr_alpha H HC f _ (hx ▸ (sphericalModuleEquiv H HC y).2), sphericalModuleEquiv_smul]
  congr 2
  exact Subtype.ext hx

def traceToSpherical : IwahoriPowerModule H →+ SphericalModule H HC where
  toFun x := (sphericalModuleEquiv H HC).symm ⟨hkG ρ (MaximalCompactAtQ w m) (IwahoriPowerSubgroupPi w m M) 1 (iwahoriPowerModuleEquiv H x),
    hk_mem H _ _ (by simp) (by simp) 1 _ (iwahoriPowerModuleEquiv H x).2⟩
  map_zero' := by
    apply (sphericalModuleEquiv H HC).injective; apply Subtype.ext
    simp
  map_add' x x' := by
    apply (sphericalModuleEquiv H HC).injective; apply Subtype.ext
    simp

theorem traceToSpherical_surjective : Function.Surjective (traceToSpherical H HC) := by
  intro y
  obtain ⟨x, hx, e⟩ := HC.onKl _ (sphericalModuleEquiv H HC y).2
  refine ⟨(iwahoriPowerModuleEquiv H).symm ⟨x, hx⟩, ?_⟩
  apply (sphericalModuleEquiv H HC).injective; apply Subtype.ext
  exact e

omit HC in
def sMap (σ : WQ q m) : IwahoriPowerModule H →+ IwahoriPowerModule H :=
  ((iwahoriPowerModuleEquiv H).symm.toAddMonoidHom.comp (weylOperator₂ H σ).toAddMonoidHom).comp (iwahoriPowerModuleEquiv H).toAddMonoidHom

theorem sphericalToIwahoriQuotient_traceToSpherical (x : IwahoriPowerModule H) :
    sphericalToIwahoriQuotient H HC (traceToSpherical H HC x) = Submodule.Quotient.mk (∑ σ : WQ q m, sMap H σ x) := by
  apply inc_mk
  rw [map_sum, map_sum]
  have : ∀ σ : WQ q m, traceToIwahori (iwahoriPowerModuleEquiv H (sMap H σ x)) = hkG ρ (IwQ w m) (IwQ w m) (permElementPi σ) (traceToIwahori (iwahoriPowerModuleEquiv H x)) :=
    fun σ => tr_op H _ (DiagonalPermutationIdentities.mon_permElementPi σ) _
  simp only [this]
  exact ((H.level.1 _ (iwahoriPowerModuleEquiv H x).2).2).symm
end NormFunctor.SphericalLevelModule
end
end
section

open scoped Classical NumberField
open IsDedekindDomain MvPolynomial
open TameTaylorWilesSystems (Fv Gv IwahoriSubgroup₃ Kx Mon uniformiserDiagonal₂ diagonalPowerOnSet firstS)

noncomputable section
namespace NormFunctor.LevelModuleComparison
open IwahoriPowerInvariants GeometricSumUnitOperators DiamondLaurentRing UnitOperatorAction WeylOperatorCongruence DeepLevelModule TraceToIwahoriLevel SphericalLevelModule

variable {F : Type} [Field F] [NumberField F] {q m : ℕ} {w : Fin q → HeightOneSpectrum (𝓞 F)}
  {T N : Type} [CommRing T] [AddCommGroup N] [Module T N]
  {ρ : Representation T (GQ w m) N} {M : ℕ} {ϖ u : ∀ i, (Fv (w i))ˣ} (H : IwahoriLevelHypotheses ρ M ϖ u)
  {A : Type} [CommRing A] {a : A →+* T} (HC : CoinductionHypotheses ρ M u a)

theorem mem_sub {S : Submodule T N} (I : Ideal T) (v : S) (hv : (v : N) ∈ I • S) : v ∈ I • (⊤ : Submodule T S) := by
  have e : (I • (⊤ : Submodule T S)).map S.subtype = I • S := by
    rw [Submodule.map_smul'', Submodule.map_subtype_top]
  rw [← e] at hv
  obtain ⟨v', hv', e'⟩ := hv
  rwa [show v = v' from Subtype.ext e'.symm]

abbrev cRid (𝔠 : Ideal A) : Ideal (DiamondLaurentAlgebra T (Fin q × Fin m) M) := 𝔠.map ((alpha (T := T) (M := M) q m).comp (C.comp a))

theorem algebraMap_mem_extendedIdeal (𝔠 : Ideal A) (c : A) (hc : c ∈ 𝔠) :
    algebraMap T (DiamondLaurentAlgebra T (Fin q × Fin m) M) (a c) ∈ cRid (M := M) (q := q) (m := m) (a := a) 𝔠 := by
  have := Ideal.mem_map_of_mem ((alpha (T := T) (M := M) q m).comp (C.comp a)) hc
  simpa [alpha_C] using this

include H

theorem traceToSpherical_mem_of_mem_extendedIdeal_smul (𝔠 : Ideal A) (x : IwahoriPowerModule H) (hx : x ∈ (cRid (M := M) (q := q) (m := m) (a := a) 𝔠 • ⊤ :
    Submodule (DiamondLaurentAlgebra T (Fin q × Fin m) M) (IwahoriPowerModule H))) : traceToIwahori (iwahoriPowerModuleEquiv H x) ∈ 𝔠.map a • fixedVectors₂ ρ (IwQ w m) := by
  let Q' : Submodule (DiamondLaurentAlgebra T (Fin q × Fin m) M) (IwahoriPowerModule H) :=
    { carrier := {x | iwahoriPowerModuleEquiv H x ∈ (𝔠.map a • ⊤ : Submodule T (IwahoriPowerFixed ρ M))}
      add_mem' := fun {x y} hx hy => by
        simp only [Set.mem_ofPred_eq, map_add] at hx hy ⊢; exact Submodule.add_mem _ hx hy
      zero_mem' := by simp
      smul_mem' := fun r x hx => by
        have hx' : iwahoriPowerModuleEquiv H x ∈ (𝔠.map a • ⊤ : Submodule T (IwahoriPowerFixed ρ M)) := hx
        show iwahoriPowerModuleEquiv H (r • x) ∈ (𝔠.map a • ⊤ : Submodule T (IwahoriPowerFixed ρ M))
        rw [iwahoriPowerModuleEquiv_smul]
        have h := Submodule.mem_map_of_mem (f := diamondLaurentAction H r) hx'
        rw [Submodule.map_smul''] at h
        exact Submodule.smul_mono le_rfl le_top h }
  have hle : (cRid (M := M) (q := q) (m := m) (a := a) 𝔠 • ⊤ : Submodule (DiamondLaurentAlgebra T (Fin q × Fin m) M) (IwahoriPowerModule H)) ≤ Q' := by
    refine Submodule.smul_le.2 fun r hr n _ => ?_
    induction hr using Submodule.span_induction with
    | mem r hr =>
      obtain ⟨c, hc, rfl⟩ := hr
      change iwahoriPowerModuleEquiv H ((((alpha (T := T) (M := M) q m).comp (C.comp a)) c) • n) ∈ (𝔠.map a • ⊤ : Submodule T (IwahoriPowerFixed ρ M))
      rw [iwahoriPowerModuleEquiv_smul]
      simp only [RingHom.comp_apply, alpha_C, phi_alg, Module.algebraMap_end_apply]
      exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem a hc) Submodule.mem_top
    | zero => rw [zero_smul]; exact Q'.zero_mem
    | add r s _ _ hr hs => rw [add_smul]; exact Q'.add_mem hr hs
    | smul c r _ hr => rw [smul_eq_mul, mul_smul]; exact Q'.smul_mem c hr
  have h1 : iwahoriPowerModuleEquiv H x ∈ (𝔠.map a • ⊤ : Submodule T (IwahoriPowerFixed ρ M)) := hle hx
  have h2 := Submodule.mem_map_of_mem (f := (traceToIwahori : IwahoriPowerFixed ρ M →ₗ[T] N)) h1
  rw [Submodule.map_smul''] at h2
  refine Submodule.smul_mono le_rfl ?_ h2
  rintro _ ⟨v, _, rfl⟩
  exact tr_mem H v

theorem iwahoriPowerModuleEquiv_symm_smul (c : T) (v : IwahoriPowerFixed ρ M) :
    (iwahoriPowerModuleEquiv H).symm (c • v) = algebraMap T (DiamondLaurentAlgebra T (Fin q × Fin m) M) c • (iwahoriPowerModuleEquiv H).symm v := by
  apply (iwahoriPowerModuleEquiv H).injective
  rw [iwahoriPowerModuleEquiv_smul, phi_alg, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, Module.algebraMap_end_apply]

theorem iwahoriPowerModuleEquiv_symm_mem_of_mem_smul (𝔠 : Ideal A) (v : IwahoriPowerFixed ρ M) (hv : (v : N) ∈ 𝔠.map a • fixedVectors₂ ρ (IwahoriPowerSubgroupPi w m M)) :
    (iwahoriPowerModuleEquiv H).symm v ∈ (cRid (M := M) (q := q) (m := m) (a := a) 𝔠 • ⊤ : Submodule (DiamondLaurentAlgebra T (Fin q × Fin m) M) (IwahoriPowerModule H)) := by
  have h1 := mem_sub (𝔠.map a) v hv
  refine Submodule.smul_induction_on (p := fun v => (iwahoriPowerModuleEquiv H).symm v ∈ (cRid (M := M) (q := q) (m := m) (a := a) 𝔠 • ⊤ :
    Submodule (DiamondLaurentAlgebra T (Fin q × Fin m) M) (IwahoriPowerModule H))) h1 ?_ ?_
  · intro r hr n _
    induction hr using Submodule.span_induction with
    | mem r hr =>
      obtain ⟨c, hc, rfl⟩ := hr
      rw [iwahoriPowerModuleEquiv_symm_smul]
      exact Submodule.smul_mem_smul (algebraMap_mem_extendedIdeal 𝔠 c hc) Submodule.mem_top
    | zero => rw [zero_smul, map_zero]; exact Submodule.zero_mem _
    | add r s _ _ hr hs => rw [add_smul, map_add]; exact Submodule.add_mem _ hr hs
    | smul c r _ hr => rw [smul_eq_mul, mul_smul, iwahoriPowerModuleEquiv_symm_smul]; exact Submodule.smul_mem _ _ hr
  · intro x y hx hy
    rw [map_add]; exact Submodule.add_mem _ hx hy
end NormFunctor.LevelModuleComparison
end
end
