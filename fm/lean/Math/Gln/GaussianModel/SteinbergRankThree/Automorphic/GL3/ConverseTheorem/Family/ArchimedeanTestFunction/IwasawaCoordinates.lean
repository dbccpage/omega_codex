import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.AdelicGroup

noncomputable section
namespace AutomorphicGLn.Family.Ground
open AutomorphicGLn.Statement.Adelic ComplexConjugate
open scoped ContDiff

variable {n : ℕ} {g b b' κ κ' : Lie n} {x x' : Fin n → ℝ}

structure IsIwasawaDecomposition (g : Lie n) (x : Fin n → ℝ) (b κ : Lie n) : Prop where
  eq : g = b * κ
  tri : b.BlockTriangular id
  diag (i) : b i i = Real.exp (x i)
  uni : κ ∈ Matrix.unitaryGroup (Fin n) ℂ

theorem exists_isIwasawaDecomposition (h : g.det ≠ 0) : ∃ x b κ, IsIwasawaDecomposition g x b κ := by
  obtain ⟨u, hu, t, κ, hκ, e, pos⟩ := iwasawa (atInfinity (.mkOfDetNeZero g h) : G ℚ n)
  have e' := congrArg (fun g => (infPart g).1) e
  rw [infPart_atInfinity, map_mul] at e'
  refine ⟨fun i => Real.log ‖(t i).1.1‖, (infPart (u * torus t)).1, _, e', fun i j lt => ?_, fun i => ?_, hκ.1⟩
  · rw [infPart_apply, mul_torus_apply, hu i j (le_of_lt lt)]; simp [(show j < i from lt).ne']
  · rw [infPart_apply, mul_torus_apply, hu i i le_rfl,
      Real.exp_log (x := ‖(t i).1.1‖) (norm_pos_iff.2 ((t i).isUnit.map (RingHom.fst _ _)).ne_zero)]
    simpa using pos i

def schmidt (g κ : Lie n) (i l : Fin n) : ℂ := g i l - ∑ j ∈ Finset.Ioi i, (∑ l, g i l * conj (κ j l)) * κ j l

theorem IsIwasawaDecomposition.b_eq (h : IsIwasawaDecomposition g x b κ) : b = g * star κ := by rw [h.eq, Matrix.mul_assoc, h.uni.2, Matrix.mul_one]

theorem IsIwasawaDecomposition.schmidt_eq (h : IsIwasawaDecomposition g x b κ) (i l) : schmidt g κ i l = Real.exp (x i) * κ i l := by
  have e (j) : ∑ l, g i l * conj (κ j l) = b i j := by rw [h.b_eq]; rfl
  simp only [schmidt, e]
  rw [h.eq, Matrix.mul_apply, ← Finset.sum_subset (Finset.Ici i).subset_univ fun j _ hj => by
    rw [h.tri (by simpa using hj), zero_mul], Finset.Ici_eq_cons_Ioi, Finset.sum_cons, h.diag]; ring

theorem IsIwasawaDecomposition.sum_sq (h : IsIwasawaDecomposition g x b κ) (i) : ∑ l, ‖schmidt g κ i l‖ ^ 2 = Real.exp (x i) ^ 2 := by
  have e := congrFun₂ h.uni.2 i i
  simp only [Matrix.mul_apply, Matrix.star_apply, Complex.star_def, Complex.mul_conj', Matrix.one_apply_eq] at e
  have e' : ∑ l, ‖κ i l‖ ^ 2 = 1 := by exact_mod_cast e
  simp [h.schmidt_eq, mul_pow, ← Finset.mul_sum, e']

theorem IsIwasawaDecomposition.row (h : IsIwasawaDecomposition g x b κ) (i l) : κ i l = (√(∑ l, ‖schmidt g κ i l‖ ^ 2))⁻¹ • schmidt g κ i l := by
  rw [h.sum_sq, Real.sqrt_sq (Real.exp_pos _).le, h.schmidt_eq]; simp

def kap (g : Lie n) : Lie n := Classical.epsilon fun κ => ∃ x b, IsIwasawaDecomposition g x b κ

def borel₂ (g : Lie n) : Lie n := g * star (kap g)

def height (g : Lie n) (i : Fin n) : ℝ := Real.log (borel₂ g i i).re

theorem IsIwasawaDecomposition.kap_eq (h : IsIwasawaDecomposition g x b κ) : kap g = κ := by
  obtain ⟨x', b', h'⟩ : ∃ x b, IsIwasawaDecomposition g x b (kap g) := Classical.epsilon_spec (p := fun κ => ∃ x b, IsIwasawaDecomposition g x b κ) ⟨κ, x, b, h⟩
  refine Matrix.ext fun i => ?_
  induction i using WellFoundedGT.induction with | _ i ih
  have : schmidt g (kap g) i = schmidt g κ i := funext fun l => by
    unfold schmidt; congr 1
    exact Finset.sum_congr rfl fun j hj => by simp only [ih j (Finset.mem_Ioi.1 hj)]
  intro l
  rw [h.row, h'.row, this]

theorem IsIwasawaDecomposition.borelPart_eq (h : IsIwasawaDecomposition g x b κ) : borel₂ g = b := by rw [borel₂, h.kap_eq, ← h.b_eq]

theorem IsIwasawaDecomposition.height_eq (h : IsIwasawaDecomposition g x b κ) : height g = x := funext fun i => by
  rw [height, h.borelPart_eq, h.diag, Complex.ofReal_re, Real.log_exp]

theorem isIwasawaDecomposition_of_det_ne_zero (h : g.det ≠ 0) : IsIwasawaDecomposition g (height g) (borel₂ g) (kap g) := by
  obtain ⟨x, b, κ, h⟩ := exists_isIwasawaDecomposition h
  rwa [h.height_eq, h.borelPart_eq, h.kap_eq]

abbrev SmoothOnGL {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (Φ : Lie n → E) : Prop :=
  ContDiffOn ℝ ∞ (fun a : Fin n → Fin n → ℂ => Φ (.of a)) {a | (Matrix.of a).det ≠ 0}

theorem smoothOnGL_entry (i j : Fin n) : SmoothOnGL fun g => g i j := (contDiff_apply_apply ℝ ℂ i j).contDiffOn

theorem SmoothOnGL.conj {Φ : Lie n → ℂ} (h : SmoothOnGL Φ) : SmoothOnGL fun g => conj (Φ g) := Complex.conjCLE.contDiff.comp_contDiffOn h

theorem smoothOnGL_compactPart (i l : Fin n) : SmoothOnGL fun g => kap g i l := by
  induction i using WellFoundedGT.induction generalizing l with | _ i ih
  have h (l) : SmoothOnGL fun g => schmidt g (kap g) i l :=
    (smoothOnGL_entry i l).sub (.sum fun j hj => .mul (.sum fun l _ => (smoothOnGL_entry i l).mul (ih j (Finset.mem_Ioi.1 hj) l).conj)
      (ih j (Finset.mem_Ioi.1 hj) l))
  have h' : SmoothOnGL fun g => ∑ l, ‖schmidt g (kap g) i l‖ ^ 2 := .sum fun l _ => (h l).norm_sq ℝ
  refine (((h'.sqrt fun a ha => ?_).inv fun a ha => ?_).smul (h l)).congr fun a ha => (isIwasawaDecomposition_of_det_ne_zero ha).row i l <;>
    simp only [(isIwasawaDecomposition_of_det_ne_zero ha).sum_sq] <;> positivity

theorem onGL_borelPart (i j : Fin n) : SmoothOnGL fun g => borel₂ g i j :=
  ContDiffOn.sum (s := .univ) fun l _ => (smoothOnGL_entry i l).mul (smoothOnGL_compactPart j l).conj

theorem smoothOnGL_height : SmoothOnGL (height (n := n)) := contDiffOn_pi.2 fun i =>
  (Complex.reCLM.contDiff.comp_contDiffOn (onGL_borelPart i i)).log fun a ha => by
    simp only [Function.comp, (isIwasawaDecomposition_of_det_ne_zero ha).diag, Complex.reCLM_apply, Complex.ofReal_re]; positivity

theorem diag_mul (h : b.BlockTriangular id) (h' : b'.BlockTriangular id) (i) : (b * b') i i = b i i * b' i i := by
  rw [Matrix.mul_apply]
  refine Fintype.sum_eq_single i fun j ne => ?_
  rcases ne.lt_or_gt with lt | lt
  · simp [h lt]
  · simp [h' lt]

theorem next_mul (h : b.BlockTriangular id) (h' : b'.BlockTriangular id) {i j : Fin n} (e : i.1 + 1 = j.1) :
    (b * b') i j = b i i * b' i j + b i j * b' j j :=
  Fintype.sum_eq_add i j (by omega) fun l ne => by
    rcases (by omega : l < i ∨ j < l) with lt | lt
    · simp [h lt]
    · simp [h' lt]

def phase (b : Lie n) : ℂ := ∑ i : Fin n, ∑ j : Fin n with i.1 + 1 = j.1, b i j * (b j j)⁻¹

theorem IsIwasawaDecomposition.ne (h : IsIwasawaDecomposition g x b κ) (i) : b i i ≠ 0 := by simp [h.diag]

theorem phase_mul (h : b.BlockTriangular id) (h' : b'.BlockTriangular id) (ne : ∀ i, b' i i ≠ 0) :
    phase (b * b') = phase b + ∑ i : Fin n, ∑ j : Fin n with i.1 + 1 = j.1, b i i / b j j * (b' i j * (b' j j)⁻¹) := by
  simp only [phase, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
  rw [next_mul h h' (Finset.mem_filter.1 hj).2, diag_mul h h', mul_inv]
  linear_combination b i j * (b j j)⁻¹ * mul_inv_cancel₀ (ne j)

def additiveChar (c : ℝ) (z : ℂ) : ℂ := Complex.exp ((c * z.im : ℝ) * Complex.I)

theorem additiveChar_add₂ (c : ℝ) (z w : ℂ) : additiveChar c (z + w) = additiveChar c z * additiveChar c w := by
  simp [additiveChar, mul_add, add_mul, Complex.exp_add]

theorem norm_additiveChar₃ (c : ℝ) (z : ℂ) : ‖additiveChar c z‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem onGL_wave_phase_borelPart (c : ℝ) : SmoothOnGL fun g : Lie n => additiveChar c (phase (borel₂ g)) := by
  have h : SmoothOnGL fun g : Lie n => phase (borel₂ g) :=
    .sum fun i _ => .sum fun j _ => (onGL_borelPart i j).mul ((onGL_borelPart j j).inv fun a ha => (isIwasawaDecomposition_of_det_ne_zero ha).ne j)
  have h' : ContDiff ℝ ∞ (additiveChar c) :=
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul Complex.imCLM.contDiff)).mul contDiff_const).cexp
  exact h'.comp_contDiffOn h

end AutomorphicGLn.Family.Ground
