import Gln.Reciprocity.RegularWeight.Statements.WeightChange.WeightedSubstitution
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.Data.Finsupp.Interval
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.AdicCompletion.Basic
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Matrices.UnitriangularElimination
import Gln.Reciprocity.RegularWeight.Families.DistributionModules.AdicSums
import Gln.Reciprocity.RegularWeight.Families.DistributionModules.KernelDefs
section

noncomputable section
namespace PhiModuleTheory.TorusConjugation
open ChangeOfWeight

theorem claimT : ChangeOfWeight.T.ClaimT := by
  intro O _ m ϖ s e he n₀ hn hn1
  refine Matrix.ext fun i j => ?_
  rw [Matrix.mul_diagonal, Matrix.mul_assoc, Matrix.diagonal_mul]
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply]
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hik : i ≤ k
  · by_cases hkj : k ≤ j
    · rw [if_pos hik]
      have hek : e k ≤ e i := he hik
      have hej : e j ≤ e k := he hkj
      rcases eq_or_lt_of_le hkj with h | h
      · subst h
        simp only [uS, if_true]
        have h1 : ϖ ^ e i = ϖ ^ (e i - e k) * ϖ ^ e k := by rw [pow_sub_mul_pow _ hek]
        rw [h1]; simp only [map_mul]; ring
      · have hne : k ≠ j := ne_of_lt h
        simp only [uS, if_neg hne, dif_pos h]
        have h1 : ϖ ^ e i = ϖ ^ (e i - e k) * ϖ ^ (e k - e j) * ϖ ^ e j := by
          rw [mul_assoc, pow_sub_mul_pow _ hej, pow_sub_mul_pow _ hek]
        rw [h1]; simp only [map_mul, ← MvPowerSeries.c_eq_algebraMap]; ring
    · have h0 : ∀ (y : PositiveRoot m → MvPowerSeries (PositiveRoot m) O), uS ϖ s y k j = 0 := fun y => by
        have hne : k ≠ j := fun h => hkj (le_of_eq h)
        have hlt : ¬ k < j := fun h => hkj (le_of_lt h)
        simp only [uS, if_neg hne, dif_neg hlt]
      rw [h0, h0]; simp
  · have h0 : n₀ i k = 0 := hn (lt_of_not_ge hik)
    rw [if_neg hik, h0]; simp

end PhiModuleTheory.TorusConjugation
end
end
section

noncomputable section
namespace PhiModuleTheory.WeightedDegreeMembership
open ChangeOfWeight

variable {A : Type} [CommRing A] {ι : Type}

theorem memIff (ϖ x : A) (n : ℕ) : x ∈ Ideal.span {ϖ ^ n} ↔ ϖ ^ n ∣ x := Ideal.mem_span_singleton

theorem memMono {ϖ x : A} {m n : ℕ} (h : m ≤ n) (hx : x ∈ Ideal.span {ϖ ^ n}) :
    x ∈ Ideal.span {ϖ ^ m} := by
  rw [memIff] at *; exact (pow_dvd_pow ϖ h).trans hx

theorem memMul {ϖ x y : A} {m n : ℕ} (hx : x ∈ Ideal.span {ϖ ^ m}) (hy : y ∈ Ideal.span {ϖ ^ n}) :
    x * y ∈ Ideal.span {ϖ ^ (m + n)} := by
  rw [memIff] at *; rw [pow_add]; exact mul_dvd_mul hx hy

theorem weightedDegree_add (w : ι → ℕ) (j k : ι →₀ ℕ) : weightedDegree w (j + k) = weightedDegree w j + weightedDegree w k := by
  unfold weightedDegree
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)

theorem weightedDegree_zero (w : ι → ℕ) : weightedDegree w 0 = 0 := by simp [weightedDegree]

theorem weightBound_mono {ϖ : A} {w : ι → ℕ} {d e : ℕ} {f : MvPowerSeries ι A} (h : d ≤ e) (hf : HasWeightedBound ϖ w d f) :
    HasWeightedBound ϖ w e f := fun j => memMono (by omega) (hf j)

theorem weightBound_add {ϖ : A} {w : ι → ℕ} {d : ℕ} {f g : MvPowerSeries ι A} (hf : HasWeightedBound ϖ w d f)
    (hg : HasWeightedBound ϖ w d g) : HasWeightedBound ϖ w d (f + g) := fun j => by
  rw [map_add]; exact Ideal.add_mem _ (hf j) (hg j)

theorem weightBound_C (ϖ : A) (w : ι → ℕ) (d : ℕ) (a : A) : HasWeightedBound ϖ w d (MvPowerSeries.C a) := fun j => by
  classical
  rw [MvPowerSeries.coeff_C]
  split_ifs with h
  · subst h; rw [weightedDegree_zero]; simp
  · exact Ideal.zero_mem _

theorem weightBound_mul {ϖ : A} {w : ι → ℕ} {d e : ℕ} {f g : MvPowerSeries ι A} (hf : HasWeightedBound ϖ w d f)
    (hg : HasWeightedBound ϖ w e g) : HasWeightedBound ϖ w (d + e) (f * g) := fun l => by
  classical
  rw [MvPowerSeries.coeff_mul]
  refine Ideal.sum_mem _ fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have h1 := memMul (hf p.1) (hg p.2)
  have h2 : weightedDegree w l = weightedDegree w p.1 + weightedDegree w p.2 := by rw [← hp, weightedDegree_add]
  exact memMono (by omega) h1

theorem weightBound_pow {ϖ : A} {w : ι → ℕ} {d : ℕ} {f : MvPowerSeries ι A} (hf : HasWeightedBound ϖ w d f) (k : ℕ) :
    HasWeightedBound ϖ w (k * d) (f ^ k) := by
  induction k with
  | zero => simpa using weightBound_C ϖ w 0 (1 : A)
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact weightBound_mul ih hf

theorem weightBound_prod {ϖ : A} {w : ι → ℕ} {κ : Type} (s : Finset κ) (e : κ → ℕ)
    (F : κ → MvPowerSeries ι A) (h : ∀ i ∈ s, HasWeightedBound ϖ w (e i) (F i)) :
    HasWeightedBound ϖ w (∑ i ∈ s, e i) (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using weightBound_C ϖ w 0 (1 : A)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact weightBound_mul (h i (Finset.mem_insert_self i s))
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem prodBound (ϖ : A) (w : ι → ℕ) (a : ι → A) (y : ι → MvPowerSeries ι A)
    (hy : ∀ i, HasWeightedBound ϖ w (w i) (y i)) (j : ι →₀ ℕ) :
    HasWeightedBound ϖ w (weightedDegree w j) (j.prod fun i k => (MvPowerSeries.C (a i) + y i) ^ k) := by
  have h := weightBound_prod j.support (fun i => j i * w i) (fun i => (MvPowerSeries.C (a i) + y i) ^ (j i))
    (fun i _ => weightBound_pow (weightBound_add (weightBound_C ϖ w (w i) (a i)) (hy i)) (j i))
  have he : weightedDegree w j = ∑ i ∈ j.support, j i * w i := by
    unfold weightedDegree Finsupp.sum; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [he]; exact h

theorem termBoundL {ϖ : A} {w : ι → ℕ} {d : ℕ} {f : MvPowerSeries ι A} (a : ι → A)
    {y : ι → MvPowerSeries ι A} (hf : HasWeightedBound ϖ w d f) (hy : ∀ i, HasWeightedBound ϖ w (w i) (y i)) (j l : ι →₀ ℕ) :
    MvPowerSeries.coeff l (MvPowerSeries.C (MvPowerSeries.coeff j f) *
      j.prod fun i k => (MvPowerSeries.C (a i) + y i) ^ k) ∈ Ideal.span {ϖ ^ (weightedDegree w l - d)} := by
  rw [MvPowerSeries.coeff_C_mul]
  exact memMono (by omega) (memMul (hf j) (prodBound ϖ w a y hy j l))

theorem termBoundJ {ϖ : A} {w : ι → ℕ} {d : ℕ} {f : MvPowerSeries ι A} (a : ι → A)
    (y : ι → MvPowerSeries ι A) (hf : HasWeightedBound ϖ w d f) (j l : ι →₀ ℕ) :
    MvPowerSeries.coeff l (MvPowerSeries.C (MvPowerSeries.coeff j f) *
      j.prod fun i k => (MvPowerSeries.C (a i) + y i) ^ k) ∈ Ideal.span {ϖ ^ (weightedDegree w j - d)} := by
  rw [MvPowerSeries.coeff_C_mul]
  exact Ideal.mul_mem_right _ _ (hf j)

theorem psubBound {ϖ : A} {w : ι → ℕ} {d : ℕ} {f : MvPowerSeries ι A} (a : ι → A)
    {y : ι → MvPowerSeries ι A} (hf : HasWeightedBound ϖ w d f) (hy : ∀ i, HasWeightedBound ϖ w (w i) (y i))
    (S : Finset (ι →₀ ℕ)) (l : ι →₀ ℕ) :
    MvPowerSeries.coeff l (psub f a y S) ∈ Ideal.span {ϖ ^ (weightedDegree w l - d)} := by
  unfold psub; rw [map_sum]
  exact Ideal.sum_mem _ fun j _ => termBoundL a hf hy j l

theorem psubDiff {ϖ : A} {w : ι → ℕ} {d : ℕ} {f : MvPowerSeries ι A} (a : ι → A)
    (y : ι → MvPowerSeries ι A) (hf : HasWeightedBound ϖ w d f) (M : ℕ) (S T : Finset (ι →₀ ℕ))
    (hS : ∀ j, weightedDegree w j ≤ M → j ∈ S) (hT : ∀ j, weightedDegree w j ≤ M → j ∈ T) (l : ι →₀ ℕ) :
    MvPowerSeries.coeff l (psub f a y S) - MvPowerSeries.coeff l (psub f a y T) ∈
      Ideal.span {ϖ ^ (M + 1 - d)} := by
  classical
  unfold psub; rw [map_sum, map_sum, ← Finset.sum_sdiff_sub_sum_sdiff]
  refine Ideal.sub_mem _ (Ideal.sum_mem _ fun j hj => ?_) (Ideal.sum_mem _ fun j hj => ?_)
  · rw [Finset.mem_sdiff] at hj
    have : ¬ weightedDegree w j ≤ M := fun h => hj.2 (hT j h)
    exact memMono (by omega) (termBoundJ a y hf j l)
  · rw [Finset.mem_sdiff] at hj
    have : ¬ weightedDegree w j ≤ M := fun h => hj.2 (hS j h)
    exact memMono (by omega) (termBoundJ a y hf j l)

end PhiModuleTheory.WeightedDegreeMembership
end
end
section

noncomputable section
namespace PhiModuleTheory.WeightBoundEstimates
open ChangeOfWeight PhiModuleTheory.WeightedDegreeMembership

variable {A : Type} [CommRing A] {ι : Type}

theorem keyEst {ϖ : A} {w : ι → ℕ} {a b c k : ℕ} {f g : MvPowerSeries ι A} (hf : HasWeightedBound ϖ w a f)
    (hg : HasWeightedBound ϖ w b g) (h : a + b ≤ c + k) : HasWeightedBound ϖ w c (MvPowerSeries.C (ϖ ^ k) * (f * g)) := fun l => by
  rw [MvPowerSeries.coeff_C_mul]
  have h1 := memMul (Ideal.subset_span (Set.mem_singleton (ϖ ^ k))) (weightBound_mul hf hg l)
  exact memMono (by omega) h1

theorem weightBound_mul_of_bound_zero {ϖ : A} {w : ι → ℕ} {f g : MvPowerSeries ι A} (hf : HasWeightedBound ϖ w 0 f)
    (hg : HasWeightedBound ϖ w 0 g) : HasWeightedBound ϖ w 0 (f * g) := by
  simpa using weightBound_mul hf hg

theorem weightBound_neg {ϖ : A} {w : ι → ℕ} {d : ℕ} {f : MvPowerSeries ι A} (hf : HasWeightedBound ϖ w d f) :
    HasWeightedBound ϖ w d (-f) := fun j => by
  rw [map_neg]; exact neg_mem (hf j)

theorem weightBound_sub {ϖ : A} {w : ι → ℕ} {d : ℕ} {f g : MvPowerSeries ι A} (hf : HasWeightedBound ϖ w d f)
    (hg : HasWeightedBound ϖ w d g) : HasWeightedBound ϖ w d (f - g) := by
  rw [sub_eq_add_neg]; exact weightBound_add hf (weightBound_neg hg)

theorem weightBound_X (ϖ : A) (w : ι → ℕ) (a : ι) : HasWeightedBound ϖ w (w a) (MvPowerSeries.X a) := fun l => by
  classical
  rw [MvPowerSeries.coeff_X]
  split_ifs with h
  · subst h
    have : weightedDegree w (Finsupp.single a 1) = w a := by
      unfold weightedDegree; rw [Finsupp.sum_single_index] <;> simp
    rw [this, Nat.sub_self, pow_zero, Ideal.span_singleton_one]; exact Submodule.mem_top
  · exact Ideal.zero_mem _

theorem weightBound_C_pow_mul_C_mul_X {ϖ : A} {w : ι → ℕ} {d k : ℕ} (c : A) (a : ι) (h : w a ≤ d + k) :
    HasWeightedBound ϖ w d (MvPowerSeries.C (ϖ ^ k) * (MvPowerSeries.C c * MvPowerSeries.X a)) :=
  keyEst (weightBound_C ϖ w 0 c) (weightBound_X ϖ w a) (by omega)

theorem coefMulR {I : Ideal A} {f g : MvPowerSeries ι A} (hg : ∀ j, MvPowerSeries.coeff j g ∈ I) :
    ∀ j, MvPowerSeries.coeff j (f * g) ∈ I := fun j => by
  classical
  rw [MvPowerSeries.coeff_mul]
  exact Ideal.sum_mem _ fun p _ => Ideal.mul_mem_left _ _ (hg p.2)

theorem coefMulL {I : Ideal A} {f g : MvPowerSeries ι A} (hf : ∀ j, MvPowerSeries.coeff j f ∈ I) :
    ∀ j, MvPowerSeries.coeff j (f * g) ∈ I := fun j => by
  rw [mul_comm]; exact coefMulR hf j

theorem coeff_C_mul_mem₂ {I : Ideal A} {x : A} (hx : x ∈ I) (f : MvPowerSeries ι A) :
    ∀ j, MvPowerSeries.coeff j (MvPowerSeries.C x * f) ∈ I := fun j => by
  rw [MvPowerSeries.coeff_C_mul]; exact Ideal.mul_mem_right _ _ hx

theorem coefAdd {I : Ideal A} {f g : MvPowerSeries ι A} (hf : ∀ j, MvPowerSeries.coeff j f ∈ I)
    (hg : ∀ j, MvPowerSeries.coeff j g ∈ I) : ∀ j, MvPowerSeries.coeff j (f + g) ∈ I := fun j => by
  rw [map_add]; exact Ideal.add_mem _ (hf j) (hg j)

theorem coefSub {I : Ideal A} {f g : MvPowerSeries ι A} (hf : ∀ j, MvPowerSeries.coeff j f ∈ I)
    (hg : ∀ j, MvPowerSeries.coeff j g ∈ I) : ∀ j, MvPowerSeries.coeff j (f - g) ∈ I := fun j => by
  rw [map_sub]; exact Ideal.sub_mem _ (hf j) (hg j)

theorem coefZero (I : Ideal A) : ∀ j, MvPowerSeries.coeff j (0 : MvPowerSeries ι A) ∈ I := fun j => by
  rw [map_zero]; exact Ideal.zero_mem _

theorem weightBound_zero (ϖ : A) (w : ι → ℕ) (d : ℕ) : HasWeightedBound ϖ w d (0 : MvPowerSeries ι A) := fun j => by
  rw [map_zero]; exact Ideal.zero_mem _

theorem weightBound_sum {ϖ : A} {w : ι → ℕ} {d : ℕ} {κ : Type} (s : Finset κ) (f : κ → MvPowerSeries ι A)
    (hf : ∀ k ∈ s, HasWeightedBound ϖ w d (f k)) : HasWeightedBound ϖ w d (∑ k ∈ s, f k) := fun j => by
  rw [map_sum]; exact Ideal.sum_mem _ fun k hk => hf k hk j

theorem coefSum {I : Ideal A} {κ : Type} (s : Finset κ) (f : κ → MvPowerSeries ι A)
    (hf : ∀ k ∈ s, ∀ j, MvPowerSeries.coeff j (f k) ∈ I) :
    ∀ j, MvPowerSeries.coeff j (∑ k ∈ s, f k) ∈ I := fun j => by
  rw [map_sum]; exact Ideal.sum_mem _ fun k hk => hf k hk j

end PhiModuleTheory.WeightBoundEstimates
end
end
section

noncomputable section
namespace PhiModuleTheory.MatrixClassSchur
open ChangeOfWeight PhiModuleTheory.WeightedDegreeMembership PhiModuleTheory.WeightBoundEstimates

variable {A : Type} [CommRing A] {ι : Type}

def ClsAt (ϖ : A) (w : ι → ℕ) (s : ℕ) {n : ℕ} (X : Matrix (Fin n) (Fin n) (MvPowerSeries ι A))
    (F : Fin n → Fin n → MvPowerSeries ι A) (u : Fin n → Aˣ) : Prop :=
  ∀ i j : Fin n,
    (i < j → X i j = MvPowerSeries.C (ϖ ^ (s * ((j : ℕ) - i))) * F i j ∧
      HasWeightedBound ϖ w ((j : ℕ) - i) (F i j) ∧ MvPowerSeries.constantCoeff (F i j) = 0) ∧
    (i = j → X i j = MvPowerSeries.C (u i : A) + F i j ∧ HasWeightedBound ϖ w 0 (F i j) ∧
      MvPowerSeries.constantCoeff (F i j) = 0 ∧ ∀ l, MvPowerSeries.coeff l (F i j) ∈ Ideal.span {ϖ ^ s}) ∧
    (j < i → HasWeightedBound ϖ w ((s - 1) * ((i : ℕ) - j)) (X i j)) ∧
    HasWeightedBound ϖ (fun a => s * w a) 0 (X i j)

def InCls (ϖ : A) (w : ι → ℕ) (s : ℕ) {n : ℕ} (X : Matrix (Fin n) (Fin n) (MvPowerSeries ι A)) : Prop :=
  ∃ F u, ClsAt ϖ w s X F u

theorem sub_add_mul_le_of_le {s n i j : ℕ} (hs : 1 ≤ s) (hij : i ≤ j) (hjn : j ≤ n) :
    (n - i) + (0 + (s - 1) * (n - j)) ≤ (j - i) + s * (n - j) := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  have h : n - i = (j - i) + (n - j) := by omega
  rw [h, Nat.add_sub_cancel]
  exact Nat.le_of_eq (by ring)

theorem sub_add_mul_le_of_ge {s n i j : ℕ} (hs : 1 ≤ s) (hji : j ≤ i) (hin : i ≤ n) :
    (n - i) + (0 + (s - 1) * (n - j)) ≤ (s - 1) * (i - j) + s * (n - i) := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  have h : n - j = (i - j) + (n - i) := by omega
  rw [h, Nat.add_sub_cancel]
  exact Nat.le_of_eq (by ring)

theorem powMem {ϖ : A} {s k : ℕ} (hk : 1 ≤ k) : ϖ ^ (s * k) ∈ Ideal.span {ϖ ^ s} :=
  memMono (Nat.le_mul_of_pos_right s hk) (Ideal.subset_span (Set.mem_singleton _))

theorem schur {ϖ : A} {w : ι → ℕ} {s n : ℕ} (hs : 1 ≤ s)
    {X : Matrix (Fin (n + 1)) (Fin (n + 1)) (MvPowerSeries ι A)} {F : Fin (n + 1) → Fin (n + 1) → MvPowerSeries ι A}
    {u : Fin (n + 1) → Aˣ} (hX : ClsAt ϖ w s X F u) {dinv : MvPowerSeries ι A} (hd : HasWeightedBound ϖ w 0 dinv)
    (hd' : HasWeightedBound ϖ (fun a => s * w a) 0 dinv) :
    InCls ϖ w s (fun i j : Fin n => X i.castSucc j.castSucc -
      X i.castSucc (Fin.last n) * dinv * X (Fin.last n) j.castSucc) := by
  refine ⟨fun i j => F i.castSucc j.castSucc - MvPowerSeries.C (ϖ ^ (s * (n - (j : ℕ)))) *
    (F i.castSucc (Fin.last n) * (dinv * X (Fin.last n) j.castSucc)), fun i => u i.castSucc, ?_⟩
  intro i j
  beta_reduce
  have hiL := (hX i.castSucc (Fin.last n)).1 (Fin.castSucc_lt_last i)
  have hLj := (hX (Fin.last n) j.castSucc).2.2.1 (Fin.castSucc_lt_last j)
  simp only [Fin.val_last, Fin.val_castSucc] at hiL hLj
  have hin : (i : ℕ) < n := i.2
  have hjn : (j : ℕ) < n := j.2
  have hprod : X i.castSucc (Fin.last n) * dinv * X (Fin.last n) j.castSucc =
      MvPowerSeries.C (ϖ ^ (s * (n - (i : ℕ)))) * (F i.castSucc (Fin.last n) * (dinv * X (Fin.last n) j.castSucc)) := by
    rw [hiL.1]; ring
  have hdX : HasWeightedBound ϖ w (0 + (s - 1) * (n - (j : ℕ))) (dinv * X (Fin.last n) j.castSucc) := weightBound_mul hd hLj
  refine ⟨fun hij => ?_, fun hij => ?_, fun hji => ?_,
    weightBound_sub (hX _ _).2.2.2 (weightBound_mul_of_bound_zero (weightBound_mul_of_bound_zero (hX _ _).2.2.2 hd') (hX _ _).2.2.2)⟩
  · have hij' : (i : ℕ) < j := hij
    have hc := (hX i.castSucc j.castSucc).1 (Fin.castSucc_lt_castSucc_iff.mpr hij)
    simp only [Fin.val_castSucc] at hc
    refine ⟨?_, weightBound_sub hc.2.1 (keyEst hiL.2.1 hdX (sub_add_mul_le_of_le hs hij'.le hjn.le)), ?_⟩
    · have he : s * (n - (i : ℕ)) = s * ((j : ℕ) - i) + s * (n - j) := by
        rw [← mul_add]; congr 1; omega
      rw [hprod, hc.1, he, pow_add, map_mul]; ring
    · simp [hc.2.2, hiL.2.2]
  · subst hij
    have hc := (hX i.castSucc i.castSucc).2.1 rfl
    refine ⟨?_, weightBound_sub hc.2.1 (keyEst hiL.2.1 hdX ?_), ?_, coefSub hc.2.2.2 (coeff_C_mul_mem₂ (powMem (by omega)) _)⟩
    · rw [hprod, hc.1]; ring
    · have := sub_add_mul_le_of_le (i := (i : ℕ)) hs le_rfl hin.le
      simpa using this
    · simp [hc.2.2.1, hiL.2.2]
  · have hji' : (j : ℕ) < i := hji
    have hc := (hX i.castSucc j.castSucc).2.2.1 (Fin.castSucc_lt_castSucc_iff.mpr hji)
    simp only [Fin.val_castSucc] at hc
    rw [hprod]
    exact weightBound_sub hc (keyEst hiL.2.1 hdX (sub_add_mul_le_of_ge hs hji'.le hin.le))

end PhiModuleTheory.MatrixClassSchur
end
end
section

noncomputable section
namespace PhiModuleTheory.FixedPointBounds
open ChangeOfWeight PhiModuleTheory.WeightedDegreeMembership

variable {A : Type} [CommRing A] {ι : Type}

theorem unitConst {ϖ : A} (hA : IsAdicComplete (Ideal.span {ϖ}) A) (u₀ : Aˣ) {c : A}
    (hc : c ∈ Ideal.span {ϖ}) : IsUnit ((u₀ : A) + c) := by
  have hj := IsAdicComplete.le_jacobson_bot (I := Ideal.span {ϖ}) hc
  rw [Ideal.mem_jacobson_bot] at hj
  have h2 : (u₀ : A) + c = u₀ * (c * ((u₀⁻¹ : Aˣ) : A) + 1) := by
    rw [mul_add, mul_one, mul_comm c, ← mul_assoc, Units.mul_inv, one_mul, add_comm]
  rw [h2]; exact (Units.isUnit u₀).mul (hj _)

theorem fixEq (u₀ : Aˣ) (v u' : MvPowerSeries ι A)
    (h1 : (MvPowerSeries.C (u₀ : A) + v) * (MvPowerSeries.C ((u₀⁻¹ : Aˣ) : A) + u') = 1) :
    u' = -(MvPowerSeries.C ((u₀⁻¹ : Aˣ) : A) *
      (v * MvPowerSeries.C ((u₀⁻¹ : Aˣ) : A) + v * u')) := by
  have hub : MvPowerSeries.C (u₀ : A) * MvPowerSeries.C ((u₀⁻¹ : Aˣ) : A) =
      (1 : MvPowerSeries ι A) := by
    rw [← map_mul, Units.mul_inv, map_one]
  linear_combination (MvPowerSeries.C ((u₀⁻¹ : Aˣ) : A)) * h1 -
    (u' + MvPowerSeries.C ((u₀⁻¹ : Aˣ) : A)) * hub

theorem boundStep {ϖ : A} {w : ι → ℕ} (u₀ : Aˣ) (v u' : MvPowerSeries ι A)
    (hv : ∀ j, MvPowerSeries.coeff j v ∈ Ideal.span {ϖ ^ max (weightedDegree w j) 1})
    (hfix : u' = -(MvPowerSeries.C ((u₀⁻¹ : Aˣ) : A) *
      (v * MvPowerSeries.C ((u₀⁻¹ : Aˣ) : A) + v * u'))) (n : ℕ) :
    ∀ l, MvPowerSeries.coeff l u' ∈ Ideal.span {ϖ ^ min n (max (weightedDegree w l) 1)} := by
  classical
  induction n with
  | zero => intro l; simp
  | succ n ih =>
    intro l
    rw [hfix, map_neg, MvPowerSeries.coeff_C_mul, map_add, MvPowerSeries.coeff_mul_C,
      MvPowerSeries.coeff_mul]
    refine neg_mem (Ideal.mul_mem_left _ _ (Ideal.add_mem _ ?_ ?_))
    · exact Ideal.mul_mem_right _ _ (memMono (by omega) (hv l))
    · refine Ideal.sum_mem _ fun p hp => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      have h2 : weightedDegree w l = weightedDegree w p.1 + weightedDegree w p.2 := by rw [← hp, weightedDegree_add]
      exact memMono (by omega) (memMul (hv p.1) (ih p.2))

theorem boundsOf {ϖ : A} {w : ι → ℕ} (u₀ : Aˣ) (v u' : MvPowerSeries ι A) (hv : HasWeightedBound ϖ w 0 v)
    (hv1 : ∀ j, MvPowerSeries.coeff j v ∈ Ideal.span {ϖ})
    (h1 : (MvPowerSeries.C (u₀ : A) + v) * (MvPowerSeries.C ((u₀⁻¹ : Aˣ) : A) + u') = 1) :
    HasWeightedBound ϖ w 0 u' ∧ ∀ j, MvPowerSeries.coeff j u' ∈ Ideal.span {ϖ} := by
  have hvt : ∀ j, MvPowerSeries.coeff j v ∈ Ideal.span {ϖ ^ max (weightedDegree w j) 1} := by
    intro j
    rcases Nat.eq_zero_or_pos (weightedDegree w j) with h | h
    · rw [h]; simpa using hv1 j
    · rw [max_eq_left h]; simpa using hv j
  have hb := fun l => boundStep u₀ v u' hvt (fixEq u₀ v u' h1) (max (weightedDegree w l) 1) l
  refine ⟨fun l => memMono (by omega) (hb l), fun l => ?_⟩
  have := memMono (m := 1) (by omega) (hb l)
  simpa using this

theorem invMain : ChangeOfWeight.T.WtInv := by
  intro A _ ι _ ϖ w u₀ v hA hv hv1
  obtain ⟨U, hU⟩ := unitConst hA u₀ (hv1 0)
  have hφ : MvPowerSeries.constantCoeff (MvPowerSeries.C (u₀ : A) + v) = (U : A) := by
    rw [hU, map_add, MvPowerSeries.constantCoeff_C, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  have h1 : (MvPowerSeries.C (u₀ : A) + v) * (MvPowerSeries.C ((u₀⁻¹ : Aˣ) : A) +
      (MvPowerSeries.invOfUnit (MvPowerSeries.C (u₀ : A) + v) U -
        MvPowerSeries.C ((u₀⁻¹ : Aˣ) : A))) = 1 := by
    rw [add_sub_cancel]; exact MvPowerSeries.mul_invOfUnit _ U hφ
  exact ⟨_, h1, boundsOf u₀ v _ hv hv1 h1⟩

end PhiModuleTheory.FixedPointBounds
end
end
section

noncomputable section
namespace PhiModuleTheory.WMain
open ChangeOfWeight PhiModuleTheory.WeightedDegreeMembership

def expBox (ι : Type) [Fintype ι] [DecidableEq ι] (M : ℕ) : Finset (ι →₀ ℕ) :=
  Finset.Icc 0 (Finsupp.equivFunOnFinite.symm fun _ => M)

theorem entryLe {ι : Type} (w : ι → ℕ) (hw : ∀ i, 0 < w i) (j : ι →₀ ℕ) (i : ι) :
    j i ≤ weightedDegree w j := by
  have h : w i * j i ≤ weightedDegree w j := by
    unfold weightedDegree Finsupp.sum
    by_cases hi : i ∈ j.support
    · exact Finset.single_le_sum (f := fun k => w k * j k) (fun _ _ => Nat.zero_le _) hi
    · rw [Finsupp.notMem_support_iff.mp hi]; simp
  exact le_trans (Nat.le_mul_of_pos_left _ (hw i)) h

theorem memBox {ι : Type} [Fintype ι] [DecidableEq ι] (w : ι → ℕ) (hw : ∀ i, 0 < w i) (M : ℕ)
    (j : ι →₀ ℕ) (hj : weightedDegree w j ≤ M) : j ∈ expBox ι M := by
  unfold expBox
  rw [Finset.mem_Icc]
  refine ⟨zero_le, Finsupp.le_def.2 fun i => ?_⟩
  simpa using le_trans (entryLe w hw j i) hj

theorem memSmod {A : Type} [CommRing A] (ϖ x : A) (n : ℕ) :
    x ∈ ((Ideal.span {ϖ}) ^ n • ⊤ : Submodule A A) ↔ x ∈ Ideal.span {ϖ ^ n} := by
  rw [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow]

theorem substMain : ChangeOfWeight.T.WtSubst := by
  intro A _ ι _ ϖ w d f a y hA hw hf hy
  classical
  have hyB : ∀ i, HasWeightedBound ϖ w (w i) (y i) := fun i => (hy i).1
  have hcauchy : ∀ l : ι →₀ ℕ, ∀ {m n : ℕ}, m ≤ n →
      MvPowerSeries.coeff l (psub f a y (expBox ι (m + d))) ≡
        MvPowerSeries.coeff l (psub f a y (expBox ι (n + d)))
        [SMOD ((Ideal.span {ϖ}) ^ m • ⊤ : Submodule A A)] := by
    intro l m n hmn
    rw [SModEq.sub_mem, memSmod]
    exact memMono (by omega) (psubDiff a y hf (m + d) _ _ (memBox w hw _)
      (fun j hj => memBox w hw _ j (by omega)) l)
  choose L hL using fun l => hA.toIsPrecomplete.prec (hcauchy l)
  have hL' : ∀ l n, MvPowerSeries.coeff l (psub f a y (expBox ι (n + d))) - L l ∈
      Ideal.span {ϖ ^ n} := fun l n => by
    have := hL l n
    rwa [SModEq.sub_mem, memSmod] at this
  let g : MvPowerSeries ι A := fun l => L l
  have hcg : ∀ l, MvPowerSeries.coeff l g = L l := fun l => rfl
  refine ⟨g, fun l => ?_, fun N => ⟨N + d, fun S hS l => ?_⟩⟩
  · rw [hcg]
    have h1 := psubBound a hf hyB (expBox ι (weightedDegree w l - d + d)) l
    have h2 := hL' l (weightedDegree w l - d)
    have : L l = MvPowerSeries.coeff l (psub f a y (expBox ι (weightedDegree w l - d + d))) -
        (MvPowerSeries.coeff l (psub f a y (expBox ι (weightedDegree w l - d + d))) - L l) := by ring
    rw [this]
    exact Ideal.sub_mem _ h1 h2
  · rw [hcg]
    have h1 := hL' l N
    have h2 := memMono (m := N) (by omega)
      (psubDiff a y hf (N + d) _ S (memBox w hw _) hS l)
    have : L l - MvPowerSeries.coeff l (psub f a y S) =
        -(MvPowerSeries.coeff l (psub f a y (expBox ι (N + d))) - L l) +
        (MvPowerSeries.coeff l (psub f a y (expBox ι (N + d))) -
          MvPowerSeries.coeff l (psub f a y S)) := by ring
    rw [this]
    exact Ideal.add_mem _ (neg_mem h1) h2

end PhiModuleTheory.WMain

namespace ChangeOfWeight

theorem wtSubstHolds : ChangeOfWeight.T.WtSubst := PhiModuleTheory.WMain.substMain

theorem wtInvHolds : ChangeOfWeight.T.WtInv := PhiModuleTheory.FixedPointBounds.invMain

end ChangeOfWeight
end
end
section

noncomputable section
namespace PhiModuleTheory.WeightBoundDecomposition
open ChangeOfWeight PhiModuleTheory.WeightedDegreeMembership PhiModuleTheory.WeightBoundEstimates PhiModuleTheory.MatrixClassSchur PhiModuleTheory.UnitriangularExtension

variable {A : Type} [CommRing A] {ι : Type}

def Decomp (ϖ : A) (w : ι → ℕ) (s : ℕ) {n : ℕ} (X : Matrix (Fin n) (Fin n) (MvPowerSeries ι A)) : Prop :=
  ∃ (Z : Fin n → Fin n → MvPowerSeries ι A) (b : Matrix (Fin n) (Fin n) (MvPowerSeries ι A))
    (u : Fin n → Aˣ) (v : Fin n → MvPowerSeries ι A),
    (∀ i j : Fin n, i < j → HasWeightedBound ϖ w ((j : ℕ) - i) (Z i j) ∧ MvPowerSeries.constantCoeff (Z i j) = 0) ∧
    b.IsLowerTriangular ∧ (∀ i, b i i = MvPowerSeries.C (u i : A) * (1 + v i)) ∧
    (∀ i, MvPowerSeries.constantCoeff (v i) = 0 ∧ HasWeightedBound ϖ (fun a => s * w a) 0 (v i)) ∧
    X = UpMat ϖ s Z * b

theorem invUniq {R : Type} [CommRing R] {x d₁ d₂ : R} (h₁ : x * d₁ = 1) (h₂ : x * d₂ = 1) : d₁ = d₂ := by
  calc d₁ = d₁ * (x * d₂) := by rw [h₂, mul_one]
    _ = (x * d₁) * d₂ := by ring
    _ = d₂ := by rw [h₁, one_mul]

theorem decomp [Fintype ι] {ϖ : A} {w : ι → ℕ} {s : ℕ} (hA : IsAdicComplete (Ideal.span {ϖ}) A)
    (hs : 1 ≤ s) : ∀ (n : ℕ) (X : Matrix (Fin n) (Fin n) (MvPowerSeries ι A)), InCls ϖ w s X → Decomp ϖ w s X := by
  intro n
  induction n with
  | zero =>
    intro X _
    exact ⟨fun _ _ => 0, 0, fun i => i.elim0, fun _ => 0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, Subsingleton.elim _ _⟩
  | succ n ih =>
    rintro X ⟨F, u, hX⟩
    have hLL := (hX (Fin.last n) (Fin.last n)).2.1 rfl
    have hcoef : ∀ l, MvPowerSeries.coeff l (F (Fin.last n) (Fin.last n)) ∈ Ideal.span {ϖ} := fun l => by
      simpa using memMono hs (hLL.2.2.2 l)
    have hFe : F (Fin.last n) (Fin.last n) = X (Fin.last n) (Fin.last n) - MvPowerSeries.C (u (Fin.last n) : A) := by
      rw [hLL.1]; ring
    have hres : HasWeightedBound ϖ (fun a => s * w a) 0 (F (Fin.last n) (Fin.last n)) := by
      rw [hFe]; exact weightBound_sub (hX _ _).2.2.2 (weightBound_C _ _ _ _)
    obtain ⟨d₁, hd₁, hw₁, -⟩ := wtInvHolds A ι ϖ w (u (Fin.last n)) _ hA hLL.2.1 hcoef
    obtain ⟨d₂, hd₂, hw₂, -⟩ := wtInvHolds A ι ϖ (fun a => s * w a) (u (Fin.last n)) _ hA hres hcoef
    have heq := invUniq hd₁ hd₂
    have hinv : X (Fin.last n) (Fin.last n) * (MvPowerSeries.C (((u (Fin.last n))⁻¹ : Aˣ) : A) + d₁) = 1 := by
      rw [hLL.1]; exact hd₁
    have hdw : HasWeightedBound ϖ w 0 (MvPowerSeries.C (((u (Fin.last n))⁻¹ : Aˣ) : A) + d₁) := weightBound_add (weightBound_C _ _ _ _) hw₁
    have hdw' : HasWeightedBound ϖ (fun a => s * w a) 0 (MvPowerSeries.C (((u (Fin.last n))⁻¹ : Aˣ) : A) + d₁) := by
      rw [heq]; exact weightBound_add (weightBound_C _ _ _ _) hw₂
    obtain ⟨Z', b', u', v', hZ', hb', hbd', hv', hS⟩ := ih _ (schur hs hX hdw hdw')
    have hF : ∀ i : Fin n, X i.castSucc (Fin.last n) =
        MvPowerSeries.C (ϖ ^ (s * (n - (i : ℕ)))) * F i.castSucc (Fin.last n) := fun i => by
      have := ((hX i.castSucc (Fin.last n)).1 (Fin.castSucc_lt_last i)).1
      simpa only [Fin.val_last, Fin.val_castSucc] using this
    refine ⟨extendByLastColumn Z' (fun i => F i.castSucc (Fin.last n) * (MvPowerSeries.C (((u (Fin.last n))⁻¹ : Aˣ) : A) + d₁)),
      extB b' (fun j => X (Fin.last n) j), Fin.snoc (α := fun _ => Aˣ) u' (u (Fin.last n)),
      Fin.snoc (α := fun _ => MvPowerSeries ι A) v'
        (MvPowerSeries.C (((u (Fin.last n))⁻¹ : Aˣ) : A) * F (Fin.last n) (Fin.last n)),
      ?_, ?_, ?_, ?_, prodExt ϖ s X Z' b' _ _ hF hinv hS⟩
    · intro i j hij
      induction j using Fin.lastCases with
      | last =>
        induction i using Fin.lastCases with
        | last => exact absurd hij (lt_irrefl _)
        | cast i =>
          have hc := (hX i.castSucc (Fin.last n)).1 (Fin.castSucc_lt_last i)
          rw [extZ_castSucc_last]
          refine ⟨by simpa using weightBound_mul hc.2.1 hdw, by simp [hc.2.2]⟩
      | cast j =>
        induction i using Fin.lastCases with
        | last => exact absurd hij (not_lt.mpr (Fin.castSucc_lt_last j).le)
        | cast i =>
          rw [extZ_castSucc_castSucc]
          simpa only [Fin.val_castSucc] using hZ' i j (Fin.castSucc_lt_castSucc_iff.mp hij)
    · intro i j hij
      induction i using Fin.lastCases with
      | last => exact absurd hij (not_lt.mpr (Fin.le_last j))
      | cast i =>
        induction j using Fin.lastCases with
        | last => exact extB_castSucc_last _ _ _
        | cast j => rw [extB_castSucc_castSucc]; exact hb' (Fin.castSucc_lt_castSucc_iff.mp hij)
    · intro i
      induction i using Fin.lastCases with
      | last =>
        rw [extB_last, Fin.snoc_last, Fin.snoc_last, hLL.1, mul_add, ← mul_assoc, ← map_mul, Units.mul_inv,
          map_one]
        ring
      | cast i => rw [extB_castSucc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hbd' i
    · intro i
      induction i using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last]
        exact ⟨by simp [hLL.2.2.1], weightBound_mul_of_bound_zero (weightBound_C _ _ _ _) hres⟩
      | cast i => rw [Fin.snoc_castSucc]; exact hv' i

end PhiModuleTheory.WeightBoundDecomposition
end
end
section

noncomputable section
namespace PhiModuleTheory.D.KernelModuleAction
open ChangeOfWeight ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D.AdicLimitSum

variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {ϖ : A} {𝔪 : Ideal A} {B : Type} [CommRing B]
  [Algebra A B] {J : Type} {deg : J → ℕ} {K : Δ → J → J → B}

theorem wt_pow (hK : Ker A Δ ϖ 𝔪 B J deg K) (δ : Δ) (j l : J) :
    K δ j l ∈ Ideal.span {algebraMap A B ϖ} ^ (deg l - deg j) := by
  rw [Ideal.span_singleton_pow]
  exact hK.wt δ j l

theorem row_null (hK : Ker A Δ ϖ 𝔪 B J deg K) (δ : Δ) (j : J) (μ : J → B) :
    IsNull (Ideal.span {algebraMap A B ϖ}) (fun l => K δ j l * μ l) := fun n =>
  (hK.lev (n + deg j)).subset fun l hl => by
    by_contra h
    simp only [Set.mem_ofPred_eq, not_le] at h
    exact hl (Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right (by omega) (wt_pow hK δ j l)))

def distributionAction (hK : Ker A Δ ϖ 𝔪 B J deg K) (δ : Δ) : Module.End A (J → B) where
  toFun μ j := pair ϖ (K δ j) μ
  map_add' μ ν := funext fun j => by
    have := hK.cpl
    show adicSum₂ (Ideal.span {algebraMap A B ϖ}) (fun l => K δ j l * (μ + ν) l) =
      adicSum₂ _ (fun l => K δ j l * μ l) + adicSum₂ _ (fun l => K δ j l * ν l)
    rw [← nsum_add_of_isNull (row_null hK δ j μ) (row_null hK δ j ν)]
    congr 1
    funext l
    simp [mul_add]
  map_smul' a μ := funext fun j => by
    have := hK.cpl
    show adicSum₂ _ (fun l => K δ j l * (a • μ) l) = a • adicSum₂ _ (fun l => K δ j l * μ l)
    rw [Algebra.smul_def a (adicSum₂ _ _), ← nsum_mul_left_of_isNull (row_null hK δ j μ)]
    congr 1
    funext l
    rw [Pi.smul_apply, Algebra.smul_def]
    ring

theorem distributionAction_apply (hK : Ker A Δ ϖ 𝔪 B J deg K) (δ : Δ) (μ : J → B) (j : J) :
    distributionAction hK δ μ j = pair ϖ (K δ j) μ := rfl

theorem pair_kernel_one (hK : Ker A Δ ϖ 𝔪 B J deg K) (μ : J → B) (j : J) : pair ϖ (K 1 j) μ = μ j := by
  have := hK.cpl
  unfold pair
  rw [nsum_eq_sum_of_support_subset {j} fun l hl => by
    rw [(hK.one j l).2 (fun h => hl (by subst h; simp)), zero_mul]]
  rw [Finset.sum_singleton, (hK.one j j).1 rfl, one_mul]

theorem pair_kernel_mul (hK : Ker A Δ ϖ 𝔪 B J deg K) (δ δ' : Δ) (μ : J → B) (j : J) :
    pair ϖ (K (δ * δ') j) μ = pair ϖ (K δ j) (fun k => pair ϖ (K δ' k) μ) := by
  have := hK.cpl
  set d : J × J → B := fun p => K δ j p.1 * (K δ' p.1 p.2 * μ p.2) with hd_def
  have hd : IsNull (Ideal.span {algebraMap A B ϖ}) d := fun n =>
    ((hK.lev (n + deg j)).prod (hK.lev (n + deg j))).subset fun p hp => by
      by_contra h
      have hm : d p ∈ Ideal.span {algebraMap A B ϖ} ^ ((deg p.1 - deg j) + (deg p.2 - deg p.1)) := by
        rw [pow_add]
        exact Ideal.mul_mem_mul (wt_pow hK δ j p.1) (Ideal.mul_mem_right _ _ (wt_pow hK δ' p.1 p.2))
      simp only [Set.mem_prod, Set.mem_ofPred_eq, not_and_or, not_le] at h
      exact hp (Ideal.pow_le_pow_right (by omega) hm)
  have hr : IsLimSum (Ideal.span {algebraMap A B ϖ}) (fun k => K δ j k * pair ϖ (K δ' k) μ) (adicSum₂ _ d) :=
    isLimSum_row_sums hd fun k => (isLimSum_nsum (row_null hK δ' k μ)).mul_left (K δ j k)
  have hc : IsLimSum (Ideal.span {algebraMap A B ϖ}) (fun l => K (δ * δ') j l * μ l) (adicSum₂ _ d) :=
    isLimSum_col_sums hd fun l => by
      have := isLimSum_mul_right₂ (hK.mul δ δ' j l) (μ l)
      simpa only [hd_def, mul_assoc] using this
  show adicSum₂ _ (fun l => K (δ * δ') j l * μ l) = adicSum₂ _ (fun k => K δ j k * pair ϖ (K δ' k) μ)
  rw [nsum_eq_of_isNull_of_isLimSum (isNull_of_isLimSum hc) hc, nsum_eq_of_isNull_of_isLimSum (isNull_of_isLimSum hr) hr]

def distributionActionHom (hK : Ker A Δ ϖ 𝔪 B J deg K) : Δ →* Module.End A (J → B) where
  toFun := distributionAction hK
  map_one' := LinearMap.ext fun μ => funext fun j => pair_kernel_one hK μ j
  map_mul' δ δ' := LinearMap.ext fun μ => funext fun j => pair_kernel_mul hK δ δ' μ j

theorem distributionActionHom_apply (hK : Ker A Δ ϖ 𝔪 B J deg K) (δ : Δ) (μ : J → B) (j : J) :
    distributionActionHom hK δ μ j = pair ϖ (K δ j) μ := rfl

end PhiModuleTheory.D.KernelModuleAction
end
end
