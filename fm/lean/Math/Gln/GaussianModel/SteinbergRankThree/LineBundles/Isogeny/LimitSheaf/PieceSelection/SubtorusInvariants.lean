import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.MixtureChain
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.Chain
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.IncrementAndSpread
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.IntegerLineCone
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.AbstractChains.ConvexCone
noncomputable section
namespace SteinbergRankThree.Isogeny.Limit
open GaussianFoundations Finset Matrix
open scoped UpperHalfPlane
variable {K : Lin} [Ranked K] [Scalars K] {ν α ι : Type} [Fintype ν] [Fintype α] [Fintype ι] {τ : Bool → ℍ} {V : α → Sheaf.Twist τ ν}

@[simps] def pullCls (R : Matrix ν ι ℝ) : Cls ν →ₗ[ℝ] Cls ι where
  toFun M f := Rᵀ * M f * R
  map_add' _ _ := funext fun _ => by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := funext fun _ => by simp

theorem deg_pullCls (R : Matrix ν ι ℝ) (M : Cls ν) (Z) : (pullCls R M).deg Z = M.deg (.push R Z) := sum_congr rfl fun f _ => by
  simp only [pullCls_apply, Cls.push, Matrix.mul_assoc]; rw [trace_mul_comm]; simp only [Matrix.mul_assoc]

theorem entry_self (g : Cls ι) (f) (s : ι → ℤ) : entry (g f) s s = g.deg (.line f fun j => s j) := by
  rw [Sheaf.deg_line_eq]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [Fintype ν] in
theorem cast_mulVec (A : Matrix ν ι ℤ) (s : ι → ℤ) : (fun j => ((A *ᵥ s) j : ℝ)) = A.map (↑) *ᵥ fun j => (s j : ℝ) := by
  ext; simp [mulVec, dotProduct]

theorem sum_succ_sub {G : Type} [AddCommGroup G] {n} (u : Fin (n + 1) → G) : ∑ i : Fin n, (u i.succ - u i.castSucc) = u (.last n) - u 0 := by
  rw [sum_sub_distrib, sub_eq_sub_iff_add_eq_add, add_comm, ← Fin.sum_univ_succ, Fin.sum_univ_castSucc, add_comm]

variable (C : Sheaf.Chain K V) (A : Matrix ν ι ℤ) (i : Fin C.n) {Z : Cls ν}

theorem bot_le_top : C.bot i ≤ C.top i := C.mono i.castSucc_le_succ

theorem zero_le_size : 0 ≤ C.size i := sub_nonneg.2 (rk_mono (bot_le_top C i))

theorem sum_sizes : ∑ i, C.size i = Fintype.card α :=
  (sum_succ_sub fun i => rk (C.U i)).trans (by simp [C.last, C.zero, rk_top])

theorem size_smul_slope : C.size i • C.slope i = Sheaf.cls V (C.top i) - Sheaf.cls V (C.bot i) := by
  by_cases h : C.size i = 0
  · rw [h, zero_smul, eq_of_le_of_rk_le (bot_le_top C i) (sub_eq_zero.1 h).le, sub_self]
  · exact smul_inv_smul₀ h _

def gainAtMeanSlope (Z : Cls ν) : ℝ := Sheaf.gain V (C.bot i) (C.top i) Z ((C.slope i).deg Z)

variable [Complete K]

theorem gainAtMeanSlope_nonneg (z : Z.Nonneg) : 0 ≤ gainAtMeanSlope C i Z := Sheaf.gain_nonneg (C.algebraic _) (bot_le_top C i) z _

theorem gain_le_gainAtMeanSlope (z : Z.Nonneg) (v : ℝ) :
    Sheaf.gain V (C.bot i) (C.top i) Z v ≤ C.size i * max ((C.slope i).deg Z - v) 0 + gainAtMeanSlope C i Z := by
  obtain h | h := le_total v ((C.slope i).deg Z)
  · rw [max_eq_left (sub_nonneg.2 h), mul_comm, add_comm]; exact Sheaf.gain_le_add (C.algebraic _) (bot_le_top C i) z h
  · rw [max_eq_right (sub_nonpos.2 h), mul_zero, zero_add]; exact Sheaf.antitone_gain (C.algebraic _) (bot_le_top C i) z h

@[reducible] def numbers : Numbers ι where
  Idx := α
  M a f := Aᵀ * (V a).M f * A
  n := C.n
  r := C.size
  g i := pullCls (A.map (↑)) (C.slope i)
  e i f s := gainAtMeanSlope C i (.line f fun j => (A *ᵥ s) j) + 8 * (A *ᵥ s ⬝ᵥ A *ᵥ s : ℤ) * C.size i
  r_nonneg := zero_le_size C
  e_nonneg i f s := add_nonneg (gainAtMeanSlope_nonneg C i (Cls.nonneg_line _ _)) <|
    mul_nonneg (mul_nonneg (by norm_num) (Int.cast_nonneg (sum_nonneg fun _ _ => mul_self_nonneg _))) (zero_le_size C i)
  symm i f := by
    have : (C.slope i f)ᵀ = C.slope i f := by simp [Sheaf.Chain.slope, (Sheaf.isSymm_cls f).eq]
    simp [Matrix.IsSymm, this, Matrix.mul_assoc]
  sum_r := sum_sizes C
  sum_g f j k := by
    have : ∑ i, C.size i • C.slope i = ∑ a, (V a).cls := by
      simp only [size_smul_slope]; exact (sum_succ_sub fun i => Sheaf.cls V (C.U i)).trans (by simp [C.last, C.zero])
    have := congr(pullCls (A.map (↑)) $this f j k)
    simp only [map_sum, map_smul, Finset.sum_apply, Matrix.sum_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul] at this
    rw [this]; simp [Matrix.mul_apply, Sheaf.Twist.cls]

theorem numbers_M (a : α) : (fun f => ((numbers C A).M a f).map (↑)) = pullCls (A.map (↑)) (V a).cls := by
  ext; simp [Matrix.mul_apply, Sheaf.Twist.cls]

theorem entry_numbers (f) (s : ι → ℤ) : entry ((numbers C A).g i f) s s = (C.slope i).deg (.line f fun j => (A *ᵥ s) j) := by
  rw [entry_self, deg_pullCls, Cls.push_line, cast_mulVec]

theorem size_mul_entry (f) (s : ι → ℤ) :
    C.size i * entry ((numbers C A).g i f) s s = Sheaf.degree V (C.top i) f (A *ᵥ s) - Sheaf.degree V (C.bot i) f (A *ᵥ s) := by
  have := congr(Sheaf.against (.line f fun j => (A *ᵥ s) j) $(size_smul_slope C i))
  rw [map_smul, map_sub] at this
  rw [entry_numbers, Sheaf.Algebraic.degree_eq (U := C.top i) (C.algebraic _), Sheaf.Algebraic.degree_eq (U := C.bot i) (C.algebraic _)]; exact this

theorem gain_le_numbers (f) (s : ι → ℤ) (d a : ℝ) :
    Sheaf.gain V (C.bot i) (C.top i) (.line f fun j => (A *ᵥ s) j) (a - d - 8 * (A *ᵥ s ⬝ᵥ A *ᵥ s : ℤ)) ≤
      (numbers C A).r i * max (d + entry ((numbers C A).g i f) s s - a) 0 + (numbers C A).e i f s := by
  refine (gain_le_gainAtMeanSlope C i (Cls.nonneg_line _ _) _).trans ?_
  have p : (0 : ℝ) ≤ (A *ᵥ s ⬝ᵥ A *ᵥ s : ℤ) := Int.cast_nonneg (sum_nonneg fun _ _ => mul_self_nonneg _)
  rw [entry_numbers]; dsimp only
  generalize (C.slope i).deg _ = μ
  have : max (μ - (a - d - 8 * (A *ᵥ s ⬝ᵥ A *ᵥ s : ℤ))) 0 ≤ max (d + μ - a) 0 + 8 * (A *ᵥ s ⬝ᵥ A *ᵥ s : ℤ) :=
    max_le (by linarith [le_max_left (d + μ - a) 0]) (by linarith [le_max_right (d + μ - a) 0])
  linarith [mul_le_mul_of_nonneg_left this (zero_le_size C i)]
