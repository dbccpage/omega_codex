import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.Classes
noncomputable section
namespace SteinbergRankThree.Isogeny.Sheaf
open GaussianFoundations Lin.Sub MeasureTheory
open scoped UpperHalfPlane
variable {K : Lin} [Ranked K] [Scalars K] {ν ι : Type} [Fintype ν] [Fintype ι] {τ : Bool → ℍ} {V : ι → Twist τ ν}

variable (K V) in
structure Chain where
  n : ℕ
  U : Fin (n + 1) → Subsheaf K ν ι
  mono : Monotone U
  zero : U 0 = ⊥
  last : U (.last n) = ⊤
  algebraic (i) : Algebraic V (U i)

namespace Chain
variable (C : Chain K V) (i : Fin C.n) (Z : Cls ν)

instance : Preorder (Chain K V) := .lift fun C => Set.range C.U

def bot : Subsheaf K ν ι := C.U i.castSucc

def top : Subsheaf K ν ι := C.U i.succ

def size : ℝ := rk (C.top i) - rk (C.bot i)

def slope : Cls ν := (C.size i)⁻¹ • (cls V (C.top i) - cls V (C.bot i))

def gr (S : Subsheaf K ν ι) : Subsheaf K ν ι := S ⊓ C.top i ⊔ C.bot i

theorem bot_le_top : C.bot i ≤ C.top i := C.mono i.castSucc_le_succ

theorem alg_bot : Algebraic V (C.bot i) := C.algebraic _

theorem alg_top : Algebraic V (C.top i) := C.algebraic _

theorem size_nonneg : 0 ≤ C.size i := sub_nonneg.2 (rk_mono (C.bot_le_top i))

theorem sum_sub {G : Type} [AddCommGroup G] (F : Subsheaf K ν ι → G) : ∑ i, (F (C.top i) - F (C.bot i)) = F ⊤ - F ⊥ := by
  rw [Finset.sum_sub_distrib, sub_eq_sub_iff_add_eq_add, ← C.zero, ← C.last, add_comm, add_comm (F (C.U (.last _)))]
  exact (Fin.sum_univ_succ (F ∘ C.U)).symm.trans (Fin.sum_univ_castSucc _)

theorem sum_size : ∑ i, C.size i = Fintype.card ι := (C.sum_sub rk).trans (by simp [rk_bot])

def g [Nonempty ι] : Law (Cls ν) := ⟨Fin C.n, fun i => C.size i / Fintype.card ι, C.slope,
  fun i => div_nonneg (C.size_nonneg i) (Nat.cast_nonneg _), by simp [← Finset.sum_div, sum_size]⟩

def spread : ENNReal := ∑ i, Sheaf.spread V (C.bot i) (C.top i) Z

def σ₀ : ℝ := √((C.spread Z).toReal / Fintype.card ι)

def σ [Nonempty ι] : ℝ := √(C.σ₀ Z ^ 2 + C.g.form Z Z)

def mixing (a b : ι → ℝ) : ℝ :=
  (∫ u : ℝ, ∑ i, (rk (C.gr i (summand {j | u ≤ a j}) ⊓ C.gr i (summand {j | -u ≤ b j})) - rk (C.bot i))) / Fintype.card ι

def part (a : ι → ℝ) (u : ℝ) : ℝ := rk (C.gr i (summand {j | u ≤ a j})) - rk (C.gr i (summand {j | u < a j}))

def gap : ℝ := √((∑ i, ∑ u ∈ Finset.univ.image fun j => (V j).cls.deg Z,
  C.part i (fun j => (V j).cls.deg Z) u * ((C.slope i).deg Z - u) ^ 2) / Fintype.card ι)

def Tempered : Prop := ∀ Z : Cls ν, Z.Nonneg → C.spread Z ≠ ⊤

end Chain

variable (K V) in
def chains [Nonempty ι] : Chains ν where
  M := ⟨ι, fun _ => (Fintype.card ι : ℝ)⁻¹, fun j => (V j).cls, fun _ => by positivity, by simp⟩
  Chain := {C : Chain K V // C.Tempered}
  g C := C.1.g
  σ C Z := C.1.σ Z
  σ₀ C := C.1.σ₀
  gap C f s := C.1.gap (.line f s)
  mix C s := C.1.mixing (fun j => (V j).cls.deg (.line true s)) fun j => (V j).cls.deg (.line false s)
