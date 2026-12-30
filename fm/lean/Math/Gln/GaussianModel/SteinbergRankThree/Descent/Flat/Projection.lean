import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Defs
import Gln.GaussianModel.SteinbergRankThree.Descent.BaseChange.NefAdjoint

noncomputable section

namespace SteinbergRankThree.Hodge
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Variety

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω}

theorem Variety.exists_isometry {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [LorentzAxis E] (f : Sys Ω → E)
    (h : ∀ X Y, V.Finite X → V.Finite Y → f X ⬝ f Y = V.cls X ⬝ V.cls Y) :
    ∃ j : V.Cl →L[ℝ] E, (∀ a b, j a ⬝ j b = a ⬝ b) ∧ ∀ X, V.Finite X → j (V.cls X) = f X := by
  classical
  obtain ⟨Z, _, z, p, -⟩ := V.exists_timelike
  replace z : V.Finite Z := .of_width z
  let i := Finsupp.linearCombination ℝ V.cls
  let j := Finsupp.linearCombination ℝ fun X => if V.Finite X then f X else 0
  have e (a b) : j a ⬝ j b = i a ⬝ i b := by
    simp only [i, j, Finsupp.linearCombination_apply, Finsupp.sum, sum_dot, dot_sum]
    congr! 2 with Y - X -
    by_cases x : V.Finite X <;> by_cases y : V.Finite Y <;> simp [x, y, h, cls_of_not]
  have d : DenseRange i := by simpa only [← Finsupp.range_linearCombination] using! dense_cls (V := V)
  obtain ⟨C, q, k⟩ : ∃ C > 0, ∀ a : E, ‖a‖ ^ 2 ≤ C * (2 * (f Z ⬝ a) ^ 2 - (f Z ⬝ f Z) * (a ⬝ a)) := by
    rw [← h Z Z z z] at p
    obtain l | l := lt_or_gt_of_ne fun e : axis ⬝ f Z = 0 => p.not_ge (by rw [dot_self, e]; simp)
    exacts [by simpa using Timelike.exists_norm_le (h := -f Z) ⟨by simpa, by simpa⟩, Timelike.exists_norm_le ⟨p, l⟩]
  have b : ∃ C, ∀ a, ‖j a‖ ≤ C * ‖i a‖ := ⟨√(3 * C * ‖V.cls Z‖ ^ 2), fun a => by
    refine abs_norm (j a) ▸ abs_le_of_sq_le_sq ((k _).trans ?_) (by positivity)
    have u : f Z ⬝ j a = V.cls Z ⬝ i a := by simpa [i, j, z] using e (.single Z 1) a
    have : 2 * (V.cls Z ⬝ i a) ^ 2 - V.cls Z ⬝ V.cls Z * (i a ⬝ i a) ≤ 3 * ‖V.cls Z‖ ^ 2 * ‖i a‖ ^ 2 := by
      grw [sub_eq_add_neg, neg_le_abs, abs_mul, ← sq_abs, abs_dot_le, abs_dot_le, abs_dot_le]; linarith
    rw [u, e, h Z Z z z, mul_pow √_, Real.sq_sqrt (by positivity)]
    linarith [mul_le_mul_of_nonneg_left this q.le]⟩
  have f := LinearMap.extendOfNorm_eq d b
  exact ⟨j.extendOfNorm i, d.induction_on₂ (isClosed_eq (by fun_prop) (by fun_prop)) fun a b => by rw [f, f, e],
    fun X x => by simpa [i, j, x] using f (.single X 1)⟩

namespace Family

variable (𝓕 : Family V) {X X' : ℕ → Sys Ω} {Y Y' : Sys Ω} {a : V.Cl}

omit [Complete Ω] in
theorem line_mul (Y Y') : 𝓕.line (Y * Y') = 𝓕.line Y * 𝓕.line Y' := funext fun _ => mul_pow ..

theorem pure_line (y : V.Finite Y) : 𝓕.Pure (𝓕.line Y) ∧ 𝓕.vol (𝓕.line Y) = V.cls Y ⬝ V.cls Y := by
  simpa using! pure_pow (𝓕 := 𝓕) y (hasVolume y) (tendsto_nat_ceil_div_atTop.comp 𝓕.large)

theorem rational_line (y : V.Finite Y) : 𝓕.Rational (𝓕.line Y) := (𝓕.pure_line y).1.rational

theorem inter_line (y : V.Finite Y) (y' : V.Finite Y') : 𝓕.inter (𝓕.line Y) (𝓕.line Y') = V.cls Y ⬝ V.cls Y' := by
  have e := vol_mul (𝓕.rational_line y) (𝓕.rational_line y')
  rw [← line_mul, (𝓕.pure_line (y.mul y')).2, (𝓕.pure_line y).2, (𝓕.pure_line y').2, Variety.cls_mul y y'] at e
  simp only [add_dot, dot_add, dot_comm (V.cls Y') (V.cls Y)] at e; linarith

structure Space where
  E : Type
  [group : NormedAddCommGroup E]
  [space : InnerProductSpace ℝ E]
  [complete : CompleteSpace E]
  [lorentz : LorentzAxis E]
  cls : (ℕ → Sys Ω) → E
  fixed : V.Cl →L[ℝ] E
  dot_cls {X X' : ℕ → Sys Ω} : 𝓕.Rational X → 𝓕.Rational X' → cls X ⬝ cls X' = 𝓕.inter X X'
  dot_fixed (a b : V.Cl) : fixed a ⬝ fixed b = a ⬝ b
  fixed_cls (Y : Sys Ω) : V.Finite Y → fixed (V.cls Y) = cls (𝓕.line Y)

theorem nonempty_space : Nonempty 𝓕.Space := by
  classical
  let M : Submonoid (ℕ → Sys Ω) := ⟨⟨{X | 𝓕.Rational X}, Rational.mul⟩, Rational.one⟩
  let I : Fixed.Pairing M := ⟨fun X Y => 𝓕.inter X Y, fun X Y => inter_comm X.2 Y.2, fun X Y Z => inter_mul X.2 Y.2 Z.2,
    fun X Y => by rw [inter_self X.2, inter_self Y.2]; exact vol_mul_vol_le X.2 Y.2⟩
  obtain ⟨Z, _, z, p, -⟩ := V.exists_timelike
  replace z : V.Finite Z := .of_width z
  obtain ⟨E, _, _, _, _, f, h, -⟩ := I.exists_space (H := ⟨_, 𝓕.rational_line z⟩) (p.trans_eq (𝓕.inter_line z z).symm) fun X Y => inter_nonneg X.2 Y.2
  let c (X) := if x : 𝓕.Rational X then f ⟨X, x⟩ else 0
  have e {X Y} (x : 𝓕.Rational X) (y : 𝓕.Rational Y) : c X ⬝ c Y = 𝓕.inter X Y := by simp only [c, dif_pos x, dif_pos y, h, I]
  obtain ⟨j, a, b⟩ := V.exists_isometry (fun Y => c (𝓕.line Y)) fun _ _ x y => (e (𝓕.rational_line x) (𝓕.rational_line y)).trans (𝓕.inter_line x y)
  exact ⟨E, c, j, e, a, b⟩

@[irreducible] def space : 𝓕.Space := 𝓕.nonempty_space.some

def SequenceClass : Type := 𝓕.space.E

instance : NormedAddCommGroup 𝓕.SequenceClass := 𝓕.space.group
instance : InnerProductSpace ℝ 𝓕.SequenceClass := 𝓕.space.space
instance : CompleteSpace 𝓕.SequenceClass := 𝓕.space.complete
instance : LorentzAxis 𝓕.SequenceClass := 𝓕.space.lorentz

protected def cls : (ℕ → Sys Ω) → 𝓕.SequenceClass := 𝓕.space.cls

def fixed : V.Cl →L[ℝ] 𝓕.SequenceClass := 𝓕.space.fixed

@[simp] theorem dot_fixed (a b : V.Cl) : 𝓕.fixed a ⬝ 𝓕.fixed b = a ⬝ b := 𝓕.space.dot_fixed a b
theorem fixed_cls (y : V.Finite Y) : 𝓕.fixed (V.cls Y) = 𝓕.cls (𝓕.line Y) := 𝓕.space.fixed_cls _ y

variable {𝓕}

theorem dot_cls (x : 𝓕.Rational X) (x' : 𝓕.Rational X') : 𝓕.cls X ⬝ 𝓕.cls X' = 𝓕.inter X X' := 𝓕.space.dot_cls x x'

theorem cls_dot_proj (x : 𝓕.Rational X) (y : V.Finite Y) : V.cls Y ⬝ 𝓕.proj X = 𝓕.inter (𝓕.line Y) X := by
  obtain ⟨d, e⟩ := V.exists_dual
  refine Classical.epsilon_spec (p := fun ξ => ∀ Y, V.Finite Y → V.cls Y ⬝ ξ = 𝓕.inter (𝓕.line Y) X) ⟨d ((form (𝓕.cls X)).comp 𝓕.fixed), fun Y y => ?_⟩ Y y
  rw [dot_comm, e, ← dot_cls (𝓕.rational_line y) x, ← 𝓕.fixed_cls y, dot_comm]; rfl

theorem dot_proj (x : 𝓕.Rational X) (a) : a ⬝ 𝓕.proj X = 𝓕.fixed a ⬝ 𝓕.cls X :=
  DFunLike.congr_fun (ext_cls (f := form.flip (𝓕.proj X)) (g := (form.flip (𝓕.cls X)).comp 𝓕.fixed) fun Y y =>
    show V.cls Y ⬝ _ = 𝓕.fixed _ ⬝ _ by rw [cls_dot_proj x y, 𝓕.fixed_cls y, dot_cls (𝓕.rational_line y) x]) a

theorem proj_eq (x : 𝓕.Rational X) (h : ∀ Y, V.Finite Y → 𝓕.inter (𝓕.line Y) X = V.cls Y ⬝ a) : 𝓕.proj X = a := ext_dot fun Y => by
  by_cases y : V.Finite Y
  · rw [dot_comm, cls_dot_proj x y, h Y y, dot_comm]
  · simp [cls_of_not y]

theorem proj_line (y : V.Finite Y) : 𝓕.proj (𝓕.line Y) = V.cls Y := proj_eq (𝓕.rational_line y) fun _ x => 𝓕.inter_line x y

theorem proj_mul (x : 𝓕.Rational X) (x' : 𝓕.Rational X') : 𝓕.proj (X * X') = 𝓕.proj X + 𝓕.proj X' :=
  proj_eq (x.mul x') fun _ y => by rw [inter_mul (𝓕.rational_line y) x x', dot_add, cls_dot_proj x y, cls_dot_proj x' y]

theorem Null.proj_eq (x : 𝓕.Null X) : 𝓕.proj X = 0 := Family.proj_eq x.rational fun _ y => by simp [x.inter_eq (𝓕.rational_line y)]

theorem Covers.proj_le (h : 𝓕.Covers X X') (x : 𝓕.Rational X) (o : 𝓕.Over X') : 𝓕.proj X' ≤ 𝓕.proj X := fun Y => by
  by_cases y : V.Finite Y
  · simpa only [dot_comm _ (V.cls Y), cls_dot_proj x y, cls_dot_proj (h.rational x o) y] using h.inter_le (𝓕.rational_line y) x o
  · simp [cls_of_not y]

theorem Covers.proj_eq (h : 𝓕.Covers X X') (h' : 𝓕.Covers X' X) (x : 𝓕.Rational X) (o : 𝓕.Over X') : 𝓕.proj X' = 𝓕.proj X :=
  (h.proj_le x o).antisymm (h'.proj_le (h.rational x o) x.over)

theorem proj_nonneg (x : 𝓕.Rational X) : 0 ≤ 𝓕.proj X := fun Y => by
  by_cases y : V.Finite Y
  · simpa only [dot_comm _ (V.cls Y), cls_dot_proj x y, dot_zero] using inter_nonneg (𝓕.rational_line y) x
  · simp [cls_of_not y]

end Family
end SteinbergRankThree.Hodge
