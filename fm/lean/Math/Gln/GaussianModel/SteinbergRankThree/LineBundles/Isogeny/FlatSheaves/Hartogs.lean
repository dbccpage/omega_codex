import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.FlatSheaves.SurfaceSections
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.FlatSheaves.ModuleLength.LineDivision
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.ThetaFunctions.CurvePower
namespace SteinbergRankThree.Isogeny.Layers.Sheaf
open Matrix
open scoped UpperHalfPlane
variable {S M ι : Type} [Ring S] [Algebra ℂ S] [AddCommGroup M] [Module S M] [Module ℂ M] [IsScalarTower ℂ S M] [Fintype ι] {b d d' : ℤ} {c c' : ℂ}
  {Φ : ℂ → ℂ → M} {f : Bool} {s t : ι → ℤ} {τ : Bool → ℍ} (F : Sheaf S M ι τ)

theorem diagonal_mem (h : Compatible f s f t) (z : s + t ≠ 0) (m : Φ ∈ plane (F.Γ f s d c) (F.Γ f t d' c')) :
    (fun y => Φ y y) ∈ F.Γ f (s + t) (d + d') (c + c') := by
  have a := F.flat f h.left
  obtain l | l := le_total d 0
  · convert Submodule.zero_mem _ with y; exact congrFun (a.eq_zero_of_nonpos (m.1 y) l) y
  lift d to ℕ using l
  obtain ⟨y, ap, -⟩ := exists_apart (τ f) (Fin d) Set.countable_empty
  choose b p q g k e using a.exists_lagrange_eq_smul c y
  convert sum_mem fun j (_ : j ∈ Finset.univ) => Line.cast (d' := d + d') (c' := c + c')
    ((F.flat f z).mul (k j) (F.shear_mem h (F.T_comp_mem h (m.2 (y j)) (p j) (q j)) (b j))) (by simp; ring) (by ring) with x
  simpa [e] using a.eq_sum_lagrangeBasis (m.1 x) ap (by simp) x

theorem cross_mem (h : Compatible f s f t) (z : s + t ≠ 0) (m : ∀ z, (Φ · z) ∈ F.Γ f s d (c + b * z)) (m' : ∀ y, Φ y ∈ F.Γ f t d' (c' + b * y)) :
    (fun y => Φ y y) ∈ F.Γ f (s + t) (d + d' + 2 * b) (c + c') := by
  obtain ⟨ε, n, e, rfl⟩ : ∃ (ε : ℤ) (n : ℕ), ε ^ 2 = 1 ∧ b = ε * n := by
    obtain ⟨n, e | e⟩ := b.eq_nat_or_neg
    exacts [⟨1, n, rfl, by simpa⟩, ⟨-1, n, rfl, by simpa⟩]
  obtain ⟨p, k⟩ := exists_notMem_of_countable (countable_periods (τ f))
  refine (F.flat f z).of_forall_mul fun x => ?_
  let a := p - (1 - ε : ℤ) * x
  refine ⟨_, _, _, Sec.pow (sigma_affine_mem _ (1 - ε) a) n, by simp [a, sigma_ne_zero k], ?_⟩
  have : (fun y z => sigma (τ f) (y - ε * z + a) ^ n • Φ y z) ∈ plane (F.Γ f s (d + n) (c + n * a)) (F.Γ f t (d' + n) (c' - ε * n * a)) := by
    refine ⟨fun z => ?_, fun y => ?_⟩
    · convert (F.flat f h.left).mul (Sec.pow (sigma_add_mem _ (a - ε * z)) n) (m z) using 2 <;> push_cast <;> ring_nf
    · convert (F.flat f h.right).mul (Sec.pow (sigma_affine_mem _ (-ε) (y + a)) n) (m' y) using 2 <;> simp [e] <;> ring_nf
  convert F.diagonal_mem h z this using 2
  · linear_combination n * e
  all_goals push_cast; ring_nf

theorem hartogs [DecidableEq ι] {Q : Matrix ι ι ℤ} {c : ι → ℂ} {Φ : (ι → ℂ) → M} (h : Q.IsSymm)
    (m : ∀ (x : ι → ℂ) i, (fun y : ℂ => Φ (x + Pi.single i y)) ∈ F.Γ f (Pi.single i 1) (Q i i) (∑ j, Q i j * x j + c i)) (z : s ≠ 0) (x : ι → ℂ) :
    (fun y : ℂ => Φ (x + fun i => s i * y)) ∈ F.Γ f s (s ⬝ᵥ Q *ᵥ s) (lineTwist Q c x s) := by
  let P (s : ι → ℤ) := ∀ x, (fun y : ℂ => Φ (x + fun i => s i * y)) ∈ F.Γ f s (s ⬝ᵥ Q *ᵥ s) (lineTwist Q c x s)
  have one (i) {n : ℤ} (z : n ≠ 0) : P (Pi.single i n) := fun x => by
    convert F.scale (by simp) z (m x i) using 2
    · ext j; simp [Pi.single_apply]
    · simp; ring
    · simp [lineTwist, Pi.single_apply]
    · congr 2; ext j; simp [Pi.single_apply]
  have move (x s) (t : ι → ℤ) (y : ℂ) : lineTwist Q c (x + fun i => t i * y) s = lineTwist Q c x s + (s ⬝ᵥ Q *ᵥ t : ℤ) * y := by
    simp [lineTwist, dotProduct, mulVec, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc]; ring
  have add {s t} (k : Compatible f s f t) (z : s + t ≠ 0) (a : P s) (b : P t) : P (s + t) := fun x => by
    have e : t ⬝ᵥ Q *ᵥ s = s ⬝ᵥ Q *ᵥ t := by rw [dotProduct_mulVec, ← mulVec_transpose, h.eq, dotProduct_comm]
    convert F.cross_mem (Φ := fun y z => Φ (x + (fun i => s i * y) + fun i => t i * z)) (d := s ⬝ᵥ Q *ᵥ s) (d' := t ⬝ᵥ Q *ᵥ t) (b := s ⬝ᵥ Q *ᵥ t)
      (c := lineTwist Q c x s) (c' := lineTwist Q c x t) k z (fun z => by simpa only [move, add_right_comm x] using a (x + fun i => t i * z))
      (fun y => by simpa only [move, e] using b (x + fun i => s i * y)) using 2
    · simp [mulVec_add, e]; ring
    · simp [lineTwist, add_mul, Finset.sum_add_distrib]
    · congr 1; ext; simp; ring
  suffices ∀ A : Finset ι, ∀ s ≠ 0, (∀ i ∉ A, s i = 0) → P s from this .univ s z (by simp) x
  intro A
  induction A using Finset.induction with
  | empty => exact fun s z e => (z (funext (by simpa using e))).elim
  | insert i A _ k =>
    intro s z e
    by_cases a : s i = 0
    · exact k s z (by grind)
    by_cases b : s - Pi.single i (s i) = 0
    · rw [sub_eq_zero.1 b]; exact one i a
    simpa using add (.of_dot (v := Pi.single i 1) b (by simp) (by simpa)) (by simpa) (k _ b (by simp [Pi.single_apply]; grind)) (one i a)
