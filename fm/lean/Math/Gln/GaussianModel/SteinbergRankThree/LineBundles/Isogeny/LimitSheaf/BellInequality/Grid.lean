import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.BellInequality.Defs
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.ThetaFunctions.RiemannRoch
noncomputable section
namespace SteinbergRankThree.Isogeny.Limit.Bell
open Function Finset Matrix
open scoped UpperHalfPlane
variable {ι Pt : Type} [DecidableEq ι] (e : Bool ↪ ι) (y : Bool → Pt → ℂ) (x : Bool → ι → ℂ) {P : Submodule ℚ ℂ}

def point (s : Finset (Bool × Bool)) (p : Bool × Bool → Pt) : Bool → ι → ℂ := x + ∑ q ∈ s, along q.1 (Pi.single (e q.2) 1) (y q.1 (p q))

@[simp] theorem point_update (q p j) : point e y x {q}ᶜ (update p q j) = point e y x {q}ᶜ p :=
  congrArg (x + ·) (sum_congr rfl fun _ m => by rw [update_of_ne (by simpa using m)])

theorem point_add (f k p j) : point e y x {(f, k)}ᶜ p + along f (Pi.single (e k) 1) (y f j) = point e y x univ (update p (f, k) j) := by
  rw [← point_update e y x _ p j, point, point, Fintype.sum_eq_sum_compl_add (f, k), add_assoc, update_self]

theorem lineTwist_point [Fintype ι] {M : Matrix ι ι ℤ} (h : M.IsSymm) (c f k p) : lineTwist M c (point e y x {(f, k)}ᶜ p f) (Pi.single (e k) 1) =
    lineTwist M c (x f) (Pi.single (e k) 1) + M (e true) (e false) * y f (p (f, !k)) := by
  have : point e y x {(f, k)}ᶜ p f = x f + fun i => (Pi.single (e !k) 1 : ι → ℤ) i * y f (p (f, !k)) := by
    rw [point, Pi.add_apply, Finset.sum_apply, sum_eq_single_of_mem (f, !k) (by simp)]
    · simp [along]
    · rintro ⟨f', k'⟩ m n
      exact Pi.single_eq_of_ne (by revert m n; cases k <;> cases k' <;> simp [eq_comm]) _
  rw [this, lineTwist_shift]
  cases k <;> simp [h.apply (e true) (e false)]

omit [DecidableEq ι] in
variable {x} in
theorem over_add (hx : Over P x) {z : ℂ} (hz : z ∈ P) (f s) : Over P (x + along f s z) := fun f' i => add_mem (hx _ _) <| by
  obtain rfl | n := eq_or_ne f' f
  · simpa [along] using zsmul_mem hz (s i)
  · simp [along, n]

variable {x y} in
theorem over_point (hx : Over P x) (hy : ∀ f j, y f j ∈ P) (s p) : Over P (point e y x s p) := by
  induction s using Finset.induction with
  | empty => simpa [point]
  | insert q s n h =>
    rw [point, sum_insert n, add_comm (along _ _ _), ← add_assoc]
    exact over_add h (hy _ _) _ _

theorem exists_factor [Finite Pt] (τ : Bool → ℍ) {w : Bool → ℤ} {d : Bool → Bool → ℤ} (c : Bool → Bool → ℂ) (hw : ∀ f, 2 ≤ w f) (hd : ∀ f k, w f + 2 ≤ d f k) :
    ∃ m : (Bool × Bool → Pt) → ℂ, (∀ p, m p ≠ 0) ∧
      ∀ f k p, ∃ g ∈ Sec (τ f) (d f k) (c f k + w f * y f (p (f, !k))), ∀ j, m (update p (f, k) j) = g (y f j) := by
  choose g mg ng using fun f k => Sec.exists_avoid (τ f) (d := d f k - w f) (by linarith [hd f k]) (c f k) (Set.countable_range (y f))
  choose h mh nh using fun f => Sec.exists_avoid (τ f) (hw f) 0 (Set.countable_range fun p : Pt × Pt => y f p.1 + y f p.2)
  let m (f) (p : Bool × Bool → Pt) := g f true (y f (p (f, true))) * g f false (y f (p (f, false))) * h f (y f (p (f, true)) + y f (p (f, false)))
  refine ⟨fun p => ∏ f, m f p, fun p => prod_ne_zero_iff.2 fun f _ =>
    mul_ne_zero (mul_ne_zero (ng _ _ _ ⟨_, rfl⟩) (ng _ _ _ ⟨_, rfl⟩)) (nh _ _ ⟨(_, _), rfl⟩), fun f k p => ?_⟩
  refine ⟨_, Sec.cast (Sec.mul (Sec.const (m (!f) p * g f (!k) (y f (p (f, !k))))) (Sec.mul (mg f k) (Sec.shift (mh f) (y f (p (f, !k))))))
    (by ring) (by ring), fun j => ?_⟩
  cases f <;> cases k <;> simp [m, add_comm _ (y _ j)] <;> ring
