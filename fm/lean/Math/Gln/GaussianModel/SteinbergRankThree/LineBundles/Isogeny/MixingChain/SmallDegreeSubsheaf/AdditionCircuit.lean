import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.GenericPoints
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.TateCurve.ComplexPoints
import Mathlib.Algebra.MvPolynomial.CommRing
noncomputable section
namespace SteinbergRankThree.Isogeny.GaussianMixingBounds.Place.Test
open MvPolynomial Finset
open scoped UpperHalfPlane
variable {σ ν : Type} [Fintype ν]

def Low (d : ℕ) (P : Pt (MvPolynomial σ ℤ)) : Prop := P.x₀.totalDegree ≤ d ∧ P.x₁.totalDegree ≤ d ∧ P.η.totalDegree ≤ d

theorem Low.add {d} {P Q : Pt (MvPolynomial σ ℤ)} {t : MvPolynomial σ ℤ} (h : Low d P) (k : Low d Q) (l : t.totalDegree ≤ d) : Low (9 * d) (P.add t Q) := by
  obtain ⟨h₀, h₁, h₂⟩ := h
  obtain ⟨k₀, k₁, k₂⟩ := k
  have two : (2 : MvPolynomial σ ℤ).totalDegree ≤ 0 := (totalDegree_C (2 : ℤ)).le
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Pt.add]
  all_goals
    repeat first | grw [totalDegree_add] | grw [totalDegree_sub] | grw [totalDegree_mul] | grw [totalDegree_pow]
    omega

theorem exists_split (a b : ℕ) (u : ν → ℤ) (h : ∑ i, (u i).natAbs ≤ a + b) :
    ∃ v w : ν → ℤ, ∑ i, (v i).natAbs ≤ a ∧ ∑ i, (w i).natAbs ≤ b ∧ u = v + w := by
  classical
  induction a generalizing b with
  | zero => exact ⟨0, u, by simpa using h⟩
  | succ a ih =>
    obtain ⟨v, w, hv, hw, rfl⟩ := ih (b + 1) (by omega)
    by_cases! z : ∀ i, w i = 0
    · exact ⟨v, w, by omega, by simp [z], rfl⟩
    obtain ⟨j, z⟩ := z
    let e : ν → ℤ := fun i => if i = j then if 0 < w i then 1 else -1 else 0
    have p : ∑ i, ((v + e) i).natAbs ≤ ∑ i, ((v i).natAbs + if i = j then 1 else 0) := sum_le_sum fun i _ => by simp only [e, Pi.add_apply]; grind
    have q : ∑ i, (((w - e) i).natAbs + if i = j then 1 else 0) ≤ ∑ i, (w i).natAbs := sum_le_sum fun i _ => by simp only [e, Pi.sub_apply]; grind
    simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true] at p q
    exact ⟨v + e, w - e, by omega, by omega, by abel⟩

def coords (τ : Bool → ℍ) (x : Bool → ν → ℂ) : Bool × Option (ν × Fin 3) → ℂ
  | (f, none) => parameter (τ f)
  | (f, some (i, k)) => letI P := jacobi (τ f) (x f i); ![P.x₀, P.x₁, P.η] k

theorem exists_circuit (τ : Bool → ℍ) (f : Bool) (k : ℕ) (u : ν → ℤ) (h : ∑ i, (u i).natAbs ≤ 2 ^ k) : ∃ P, Low (9 ^ k) P ∧
    ∀ᶠ x in generic (Bool → ν → ℂ), ∃ c ≠ 0, P.map (aeval (coords τ x)) = (jacobi (τ f) (∑ i, u i * x f i)).scale c := by
  induction k generalizing u with
  | zero =>
    by_cases! z : ∀ i, u i = 0
    · exact ⟨⟨1, 0, 1⟩, by simp [Low], .of_forall fun x => ⟨1, one_ne_zero, by simp [z, jacobi_zero, Pt.map]⟩⟩
    obtain ⟨j, z⟩ := z
    have one := (single_le_sum (f := fun i => (u i).natAbs) (by simp) (mem_univ j)).trans h
    have e (x : ν → ℂ) : ∑ i, u i * x i = u j * x j := Fintype.sum_eq_single j fun i n => by
      have := (add_le_sum (f := fun i => (u i).natAbs) (by simp) (mem_univ i) (mem_univ j) n).trans h
      simp [show u i = 0 by omega]
    let y k : MvPolynomial (Bool × Option (ν × Fin 3)) ℤ := X (f, some (j, k))
    obtain s | s : u j = 1 ∨ u j = -1 := by omega
    · exact ⟨⟨y 0, y 1, y 2⟩, by simp [Low, y], .of_forall fun x => ⟨1, one_ne_zero, by simp [e, s, Pt.map, y, coords]⟩⟩
    · refine ⟨⟨y 0, -y 1, y 2⟩, by simp [Low, y], .of_forall fun x => ?_⟩
      have n : drift (τ f) (-x f j) ≠ 0 := Complex.exp_ne_zero _
      exact ⟨_, inv_ne_zero n, by simp [e, s, Pt.map, y, coords, jacobi_neg, Pt.scale_scale, n, Pt.turn]⟩
  | succ k ih =>
    obtain ⟨v, w, hv, hw, rfl⟩ := exists_split (2 ^ k) (2 ^ k) u (by omega)
    obtain ⟨P, lp, p⟩ := ih v hv
    obtain ⟨Q, lq, q⟩ := ih w hw
    refine ⟨P.add (X (f, none)) Q, pow_succ' 9 k ▸ lp.add lq (by simp [Nat.one_le_pow]), ?_⟩
    have n := generic_ne_zero (f := fun x : Bool → ν → ℂ => (jacobi (τ f) (∑ i, v i * x f i - ∑ i, w i * x f i)).x 0)
      ((jacobi_x_mem (τ f) 0).1.comp (by fun_prop)) fun e => by simpa [jacobi_zero] using congrFun e 0
    filter_upwards [p, q, n] with x ⟨c, c0, p⟩ ⟨d, d0, q⟩ n
    rw [Pt.add_map, p, q, Pt.add_scale, aeval_X, coords, jacobi_add, Pt.scale_scale]
    simp only [Pi.add_apply, Int.cast_add, add_mul, sum_add_distrib]
    exact ⟨_, by simpa [c0, d0, drift] using n, rfl⟩
