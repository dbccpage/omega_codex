import Gln.GaussianModel.RationalPoints.Elliptic.GroupLaw.GaussianMultiplication
import Gln.GaussianModel.RationalPoints.Elliptic.Algebra.Forms

noncomputable section
namespace GaussianFoundations.Points.M
variable {k V : Type} [Field k] [Ground k] [AddCommGroup V] (p q : M k)

def pencilProducts₂ (z : Fin 4 → Fin 4 → V) : Fin 2 → Fin 2 → V :=
  ![![z 2 0 - 2 • z 1 1 + z 0 2, z 2 1 + z 1 2 - z 1 0 - z 0 1 - 2 • z 3 3], ![z 2 1 + z 1 2 - z 1 0 - z 0 1 + 2 • z 3 3, z 2 2 + 2 • z 1 1 + z 0 0]]

def half (z : Fin 4 → Fin 4 → Fin 4 → V) : Fin 2 → V :=
  ![z 0 2 2 + 2 • z 1 1 2 - 3 • z 2 0 2 - 3 • z 0 0 2 + 2 • z 1 0 1 + z 2 0 0, z 2 2 2 - 2 • z 1 1 2 - 3 • z 2 0 2 - 3 • z 0 0 2 - 2 • z 1 0 1 + z 0 0 0]

def addLaw (b : Fin 2) : Mat ((Fin 4 × Fin 4) × Fin 4 × Fin 4) (Fin 4) :=
  .of (fun z => let e a a' := pencilProducts₂ (fun i j => pencilProducts₂ (fun i' j' => z ((i, i'), j, j')) b a') b a
    ![e 0 0, e 0 1, e 1 1, half (fun i j l => z ((3, i), j, l)) b + half (fun i j l => z ((j, l), 3, i)) b])
    fun g z a => by fin_cases a <;> fin_cases b <;> simp [pencilProducts₂, half]

def pencilProductsAt : Fin 2 → Fin 2 → k := pencilProducts₂ fun i j => coord p i * coord q j
def halfAt : Fin 2 → k := half fun i j l => coord p 3 * coord p i * (coord q j * coord q l)

theorem exists_factor (b) : ∃ c, (∀ a, pencilProductsAt p q b a = c * pen (p + q) a) ∧ halfAt p q b + halfAt q p b = c ^ 2 * coord (p + q) 3 := by
  revert b
  cases p using M.cases with
  | zero => cases q using M.cases <;> simp [pencilProductsAt, halfAt, pencilProducts₂, half, sq, mul_comm]
  | mk x y h => ?_
  cases q using M.cases with
  | zero => simp [pencilProductsAt, halfAt, pencilProducts₂, half, sq, mul_comm]
  | mk x' y' h' => ?_
  obtain ⟨rfl, rfl⟩ | ⟨l, e, e'⟩ := exists_slope h h'
  · rw [← neg_mk h, add_neg_cancel]; simp [pencilProductsAt, halfAt, pencilProducts₂, half]; grind
  · rw [mk_add_mk h h' l e e']; simp [pencilProductsAt, halfAt, pencilProducts₂, half]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> grind

theorem pencilProductsAt_ne_zero : pencilProductsAt p q ≠ 0 := by
  have t := Ground.two_ne (k := k)
  cases p using M.cases <;> cases q using M.cases <;> simp [pencilProductsAt, pencilProducts₂, funext_iff]
  rename_i x y h x' y' h'
  clear h h'
  intro a b c d
  obtain rfl : x = x' := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination a))
  have e : x ^ 2 + 1 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination d)
  exact pow_ne_zero 3 t (by linear_combination x * (b + c) + (8 - 4 * x ^ 2) * e)

theorem pencilProductsAt_eq : ∃ c ≠ 0, ∀ b a, pencilProductsAt p q b a = c * pen (p - q) b * pen (p + q) a := by
  choose c h _ using exists_factor p q
  obtain ⟨a, o⟩ := exists_pencil_eq_one (p + q)
  obtain ⟨d, h', -⟩ := exists_factor p (-q) a
  have s : ∀ a b, pencilProductsAt p (-q) a b = pencilProductsAt p q b a := by simp [pencilProductsAt, pencilProducts₂, coord_neg, sub_eq_add_neg]
  simp only [s, h, o, mul_one, ← sub_eq_add_neg] at h'
  exact ⟨d, fun z => pencilProductsAt_ne_zero p q (by ext; simp [h, h', z]), by simp only [h, h', implies_true]⟩

theorem addLaw_eq : ∃ c ≠ (0 : k), ∀ b, ((addLaw b).app fun m => coord p m.1.1 * coord p m.1.2 * (coord q m.2.1 * coord q m.2.2)) =
    (c * pen (p - q) b) ^ 2 • coord (p + q) := by
  obtain ⟨c, n, h⟩ := pencilProductsAt_eq p q
  refine ⟨c, n, fun b => ?_⟩
  obtain ⟨d, h', y⟩ := exists_factor p q b
  obtain ⟨a, o⟩ := exists_pencil_eq_one (p + q)
  obtain rfl : c * pen (p - q) b = d := by simpa [h, o] using h' a
  have l (z : Fin 4 → Fin 4 → k) (t a) : pencilProducts₂ (fun i j => z i j * t) b a = pencilProducts₂ z b a * t := by
    fin_cases b <;> fin_cases a <;> simp [pencilProducts₂] <;> ring
  have e a a' : pencilProducts₂ (fun i j => pencilProducts₂ (fun i' j' => coord p i * coord p i' * (coord q j * coord q j')) b a') b a = pencilProductsAt p q b a * pencilProductsAt p q b a' := by
    refine .trans ?_ (l ..); congr; ext i j
    refine .trans ?_ ((l ..).trans (mul_comm ..)); congr; ext; ring
  obtain ⟨e₀, e₁, e₂⟩ := coord_eq_pencil_mul (p + q)
  simp only [addLaw, Mat.of_app, e, h]
  ext a; fin_cases a
  iterate 3 simp [e₀, e₁, e₂]; ring
  refine .trans (congrArg (_ + half · b) ?_) y
  ext; ring

def branch : Fin 4 → Fin 2 → k := ![![1, 0], ![0, 1], ![-1, 1], ![1, 1]]

def graph : Fin 4 → Fin 2 → Fin 2 → k := ![![![0, 1], ![-1, 0]], ![![1, 0], ![0, 1]], ![![-1, -1], ![-1, 1]], ![![-1, 1], ![1, 1]]]

def branchAt (α : Fin 4) : k := ∑ a, branch α a * pen p a
def graphAt (α : Fin 4) : k := ∑ a, ∑ b, graph α a b * (pen p a * pen q b)

@[simp] theorem branchAt_neg : branchAt (-p) = branchAt p := by ext; simp [branchAt]

theorem graphAt_sq : ∃ c ≠ 0, ∀ α, graphAt p q α ^ 2 = c * (branchAt (p + q) α * branchAt (p - q) α) := by
  obtain ⟨c, n, h⟩ := pencilProductsAt_eq p q
  refine ⟨c, n, fun α => .trans (b := ∑ b, ∑ a, branch α b * branch α a * pencilProductsAt p q b a) ?_ (by simp [h, branchAt]; ring)⟩
  fin_cases α <;> simp [graphAt, graph, branch, pencilProductsAt, pencilProducts₂, coord_eq_pencil_mul] <;> ring

theorem exists_branchAt (r : M k) : ∃ α, branchAt p α ≠ 0 ∧ branchAt q α ≠ 0 ∧ branchAt r α ≠ 0 := by
  have h (p : M k) : ∃ β, ∀ α, branchAt p α = 0 → α = β := by
    have t := Ground.two_ne (k := k)
    cases p using M.cases <;> simp [Fin.exists_fin_succ, Fin.forall_fin_succ, branchAt, branch]
    rename_i h; clear h; grind
  choose β h using h
  have : ∀ a b c : Fin 4, ∃ α, α ≠ a ∧ α ≠ b ∧ α ≠ c := by decide
  obtain ⟨α, a, b, c⟩ := this (β p) (β q) (β r)
  exact ⟨α, mt (h _ _) a, mt (h _ _) b, mt (h _ _) c⟩

theorem cube_sq (r : M k) : (∃ α, branchAt (p + q) α * graphAt (p + r) (q + r) α ≠ 0) ∧
    ∃ c ≠ 0, ∀ α, (graphAt p q α * graphAt r (p + q + r) α) ^ 2 = (c * (branchAt (p + q) α * graphAt (p + r) (q + r) α)) ^ 2 := by
  obtain ⟨a, na, ha⟩ := graphAt_sq p q
  obtain ⟨b, nb, hb⟩ := graphAt_sq r (p + q + r)
  obtain ⟨c, nc, hc⟩ := graphAt_sq (p + r) (q + r)
  rw [add_sub_add_right_eq_sub] at hc
  rw [sub_add_cancel_right, branchAt_neg, show r + (p + q + r) = p + r + (q + r) by abel] at hb
  obtain ⟨d, e⟩ := IsAlgClosed.exists_pow_nat_eq (a * b / c) two_pos
  obtain ⟨α, h⟩ := exists_branchAt (p + q) (p + r + (q + r)) (p - q)
  refine ⟨⟨α, mul_ne_zero h.1 (ne_zero_pow two_ne_zero (by simp [hc, nc, h]))⟩, d, ne_zero_pow two_ne_zero (by simp [e, na, nb, nc]), fun α => ?_⟩
  simp only [mul_pow, ha, hb, hc, e]; field_simp

end GaussianFoundations.Points.M
