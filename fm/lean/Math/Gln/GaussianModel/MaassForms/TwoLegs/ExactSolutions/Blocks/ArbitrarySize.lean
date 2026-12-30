import Gln.GaussianModel.Foundations.ChargedBits.LargeMatrices

noncomputable section
namespace Maass.Legs.Blocks
open GaussianFoundations NumberField IsDedekindDomain Filter
variable {K : Type} [Field K] [NumberField K] {ι κ μ : ℕ → Type}

@[irreducible] def size (n : ℕ) : ℕ := n + 1

scoped notation:10000 n "!" => size n

theorem size_eq (n : ℕ) : size n = n + 1 := by unfold size; rfl
theorem size_pos (n : ℕ) : 0 < size n := by simp [size_eq]

def Admissible (a : ∀ n, Matrix (ι n) (κ n) K) : Prop := ∃ D : Spot K →₀ ℝ, ∀ v n i j, Spot.abs v (a n i j) ≤ Real.exp (D v * n !)

namespace Admissible
variable {a b : ∀ n, Matrix (ι n) (κ n) K}

theorem of_zero_one (h : ∀ n i j, a n i j = 0 ∨ a n i j = 1) : Admissible a :=
  ⟨0, fun v n i j => by obtain h | h := h n i j <;> simp [h]⟩

theorem neg (h : Admissible a) : Admissible (-a) := by simpa [Admissible] using h

theorem add (ha : Admissible a) (hb : Admissible b) : Admissible (a + b) := by
  obtain ⟨⟨D, hD⟩, E, hE⟩ := And.intro ha hb
  refine ⟨.single none (Module.finrank ℚ K) + D ⊔ E, fun v n i j => ?_⟩
  have : (1 : ℝ) ≤ n ! := mod_cast size_pos n
  simpa [add_mul] using v.abs_sum_le .univ ![a n i j, b n i j] (c := n !) (d := (D ⊔ E) v * n !)
    (by simp; linarith [Real.add_one_le_exp n !])
    (by simpa using ⟨(hD v n i j).trans (by gcongr; simp), (hE v n i j).trans (by gcongr; simp)⟩)

theorem mul [∀ n, Fintype (κ n)] {b : ∀ n, Matrix (κ n) (μ n) K} (ha : Admissible a) (hb : Admissible b) (c : ℝ)
    (h : ∀ n, Fintype.card (κ n) ≤ Real.exp (c * n !)) : Admissible fun n => a n * b n := by
  obtain ⟨⟨D, hD⟩, E, hE⟩ := And.intro ha hb
  refine ⟨c • .single none (Module.finrank ℚ K) + (D + E), fun v n i j => ?_⟩
  refine (v.abs_sum_le .univ _ (h n) (d := D v * n ! + E v * n !) fun k _ => (v.abs_mul_le _ _).trans ?_).trans (le_of_eq ?_)
  · rw [Real.exp_add]; exact mul_le_mul (hD ..) (hE ..) (v.abs_nonneg _) (Real.exp_nonneg _)
  · simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]; ring_nf

end Admissible

variable (K)

def Large : Subring (∀ n, Matrix (Fin n !) (Fin n !) K) where
  carrier := {a | Admissible a}
  zero_mem' := .of_zero_one (by simp)
  one_mem' := .of_zero_one fun n i j => by rw [Pi.one_apply, Matrix.one_apply]; split <;> simp
  neg_mem' := .neg
  add_mem' := .add
  mul_mem' ha hb := ha.mul hb 1 fun n => by simp; linarith [Real.add_one_le_exp n !]

structure _root_.Maass.Legs.Blocks (L : Lin) [Sited L] [Degrees L] where
  div : Spot K → L.Div
  div_nonneg (p) : 0 ≤ div p
  scale : ℝ
  scale_pos : 0 < scale
  divisorDegree_div (p) : ddeg (div p) = scale
  div_inf {p q} : p ≠ q → div p ⊓ div q = 0
  sites : Set Site
  act : Large K →+* AddMonoid.End L.M
  graph : Large K → L.Sub (Unit ⊕ Unit)
  mem_graph (a x) : x ∈ graph a ↔ act a (x (.inl ())) = x (.inr ())
  on_graph (a) : On sites (graph a)
  bdl_graph (a) : Bdl (graph a)
  deg_graph {a : Large K} {D : Spot K →₀ ℝ} : (∀ v n i j, Spot.abs v (a.1 n i j) ≤ Real.exp (D v * n !)) →
    deg (Sum.elim (fun _ => 0) fun _ => Finsupp.linearCombination ℝ div D) (graph a) = 0

variable {K} {L : Lin} [Sited L] [Degrees L] (𝓜 : Blocks K L)

theorem smul_inf_smul {D E : L.Div} {c : ℝ} (p : 0 ≤ c) (h : D ⊓ E = 0) : c • D ⊓ c • E = 0 := Subtype.ext <| funext fun x =>
  (mul_min_of_nonneg _ _ p).symm.trans (mul_eq_zero_of_right c congr($h.1 x))

def toPrimeDivisors : PrimeDivisors L (Spot K) where
  div p := 𝓜.scale⁻¹ • 𝓜.div p
  div_nonneg p x := mul_nonneg (inv_pos.2 𝓜.scale_pos).le (𝓜.div_nonneg p x)
  divisorDegree_div p := by simp [𝓜.divisorDegree_div, 𝓜.scale_pos.ne']
  div_inf h := smul_inf_smul (inv_pos.2 𝓜.scale_pos).le (𝓜.div_inf h)

theorem smul_div (Δ : ℝ) (p) : Δ • 𝓜.div p = (Δ * 𝓜.scale) • 𝓜.toPrimeDivisors.div p := by
  simp [toPrimeDivisors, smul_smul, 𝓜.scale_pos.ne']

end Maass.Legs.Blocks
