import Gln.GaussianModel.SteinbergRankThree.Coordinates.Laminations
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Interpolation.RationalMatrices
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Analytic.Cauchy

noncomputable section

namespace SteinbergRankThree.Coordinates.Theta
open Half
open scoped NNReal

variable [Datum] {𝕜 : Coef} {f f' : AffineLeaf → Cl} {q : Hs → Pol Cl} {P : Type} [Leaf P]

@[simps] def slide (a : Matrix (Fin 3) (Fin 3) ℚ_[ℓ]) (y : AffineLeaf) : AffineLeaf := (y.1, site y.1.vec a + y.2)

@[simp] theorem slide_zero (y) : slide 0 y = y := by simp [slide]

@[simp] theorem slide_slide (a b y) : slide a (slide b y) = slide (a + b) y := by simp [slide, add_assoc]

theorem ofShift_smul (a : D) (y : AffineLeaf) : Aff.ofShift a • y = slide (matL a) y := by simp [Aff.smul_affineLeaf, slide]

theorem ofShift_smul_affineTransversal (a : D) (x : AffineTransversal) : Aff.ofShift a • x = (x.1, addr a * x.1.1 + x.2) := by simp [Aff.smul_affineTransversal]

theorem ofLin_smul (γ : Γ) (y : AffineLeaf) : Aff.ofLin γ • y = (γ • y.1, (Hs.factor (unitMat γ.1) y.1)⁻¹ • y.2) := by simp [Aff.smul_affineLeaf]

theorem ofLin_smul_affineTransversal (γ : Γ) (x : AffineTransversal) : Aff.ofLin γ • x = (γ • x.1, x.2) := by simp [Aff.smul_affineTransversal]

theorem ofShift_inv (a : D) : (Aff.ofShift a)⁻¹ = .ofShift (-a) := Aff.ext (by simp) (by simp)

@[fun_prop] theorem isFn_slide (a) : IsFn 𝕜 (slide a) := .prodMk isFn_fst <| isFn_pi fun j => (Hs.isFn_form isFn_fst (a j)).add ((isFn_apply j).comp isFn_snd)

@[irreducible] def fibrePol (f : AffineLeaf → Cl) (z : Hs) : Pol Cl := Classical.epsilon fun p => ∀ ζ, p.eval ζ = f (z, ζ)

def fibreCoeff (e : Fin 3 →₀ ℕ) (f : AffineLeaf → Cl) (z : Hs) : Cl := (fibrePol f z).coeff e

theorem fibrePol_eq {z} {p : Pol Cl} (h : ∀ ζ, p.eval ζ = f (z, ζ)) : fibrePol f z = p := by
  rw [fibrePol]; exact MvPolynomial.funext fun ζ => (Classical.epsilon_spec (p := fun p : Pol Cl => ∀ ζ, p.eval ζ = f (z, ζ)) ⟨p, h⟩ ζ).trans (h ζ).symm

@[simp] theorem fibrePol_eval (q : Hs → Pol Cl) : (fibrePol fun y => (q y.1).eval y.2) = q := funext fun _ => fibrePol_eq fun _ => rfl

theorem isFn_eval (h : IsFnPol 𝕜 q) : IsFn 𝕜 fun y : AffineLeaf => (q y.1).eval y.2 := by
  obtain ⟨u, e⟩ := h
  simp only [e, MvPolynomial.eval_map, MvPolynomial.eval₂_eq']
  exact .sum fun d _ => ((mem_Fn.1 (u.coeff d).2).comp isFn_fst).mul (by is_fn)

theorem exists_isFnPol (h : IsFn 𝕜 f) : ∃ q : Hs → Pol Cl, IsFnPol 𝕜 q ∧ f = fun y => (q y.1).eval y.2 := by
  induction h using IsFn.induction with
  | const c h => exact ⟨_, .C (isFn_const h), by simp⟩
  | coord i => obtain i | i := i; exacts [⟨_, .C (isFn_coord i), by simp; rfl⟩, ⟨_, .X i.1, by simp; rfl⟩]
  | wall a h =>
    obtain ⟨a, h, rfl⟩ | ⟨_, ⟨_, ⟨_, rfl⟩, _, ⟨⟩, _⟩, _⟩ := h
    exact ⟨_, .C (isFn_wall_inv h), by simp; rfl⟩
  | add _ _ _ _ u v => obtain ⟨⟨_, a, rfl⟩, _, b, rfl⟩ := And.intro u v; exact ⟨_, a.add b, by simp⟩
  | mul _ _ _ _ u v => obtain ⟨⟨_, a, rfl⟩, _, b, rfl⟩ := And.intro u v; exact ⟨_, a.mul b, by simp⟩

theorem isFnPol_fibrePol (h : IsFn 𝕜 f) : IsFnPol 𝕜 (fibrePol f) := by obtain ⟨q, k, rfl⟩ := exists_isFnPol h; simpa

theorem eval_fibrePol (h : IsFn 𝕜 f) (z ζ) : (fibrePol f z).eval ζ = f (z, ζ) := by obtain ⟨q, k, rfl⟩ := exists_isFnPol h; simp

theorem isFn_fibreCoeff (h : IsFn 𝕜 f) (e) : IsFn 𝕜 (fibreCoeff e f) := (isFnPol_fibrePol h).coeff e

theorem fibrePol_add (h : IsFn 𝕜 f) (k : IsFn 𝕜 f') (z) : fibrePol (f + f') z = fibrePol f z + fibrePol f' z := fibrePol_eq (by simp [eval_fibrePol h, eval_fibrePol k])

theorem fibrePol_sub (h : IsFn 𝕜 f) (k : IsFn 𝕜 f') (z) : fibrePol (f - f') z = fibrePol f z - fibrePol f' z := fibrePol_eq (by simp [eval_fibrePol h, eval_fibrePol k])

theorem fibrePol_mul (h : IsFn 𝕜 f) (k : IsFn 𝕜 f') (z) : fibrePol (f * f') z = fibrePol f z * fibrePol f' z := fibrePol_eq (by simp [eval_fibrePol h, eval_fibrePol k])

theorem fibrePol_smul (h : IsFn 𝕜 f) (c : Cl) (z) : fibrePol (c • f) z = c • fibrePol f z := fibrePol_eq (by simp [eval_fibrePol h])

theorem fibrePol_base (g : Hs → Cl) (z) : fibrePol (fun y => g y.1) z = .C (g z) := fibrePol_eq (by simp)

theorem fibrePol_slide (h : IsFn 𝕜 f) (a z) : fibrePol (fun y => f (slide a y)) z = shifted (site z.vec a) (fibrePol f z) :=
  fibrePol_eq (by simp [eval_shifted, eval_fibrePol h, slide, add_comm])

theorem fibreCoeff_sum (F : Finset (Fin 3 →₀ ℕ)) (g : _ → Hs → Cl) (e) :
    (fibreCoeff e fun y => ∑ e ∈ F, g e y.1 * ∏ j, y.2 j ^ e j) = if e ∈ F then g e else 0 := by
  ext z
  rw [fibreCoeff, fibrePol_eq (p := ∑ e ∈ F, .monomial e (g e z)) (by simp [MvPolynomial.eval_monomial])]
  simp [MvPolynomial.coeff_sum, ite_apply]

theorem exists_expansion (h : IsFn 𝕜 f) : ∃ (F : Finset (Fin 3 →₀ ℕ)) (g : _ → Hs → Cl), (∀ e, IsFn 𝕜 (g e)) ∧
    f = fun y => ∑ e ∈ F, g e y.1 * ∏ j, y.2 j ^ e j := by
  obtain ⟨q, ⟨u, e⟩, rfl⟩ := exists_isFnPol h
  exact ⟨u.support, fun d => (u.coeff d).1, fun d => mem_Fn.1 (u.coeff d).2, by simp only [e, MvPolynomial.eval_map, MvPolynomial.eval₂_eq']; rfl⟩

theorem fibreCoeff_le_iff (h : IsFn 𝕜 f) (z) {ρ B : ℝ≥0} : (∀ e, ‖fibreCoeff e f z‖₊ * ρ ^ e.degree ≤ B) ↔ ∀ ζ, ‖ζ‖₊ ≤ ρ → ‖f (z, ζ)‖₊ ≤ B := by
  simp only [← eval_fibrePol h, pi_nnnorm_le_iff]
  refine ⟨fun l ζ m => ?_, fun l => cauchy_of_sums (F := (fibrePol f z : MvPowerSeries (Fin 3) Cl)) fun ζ m => ⟨_, ?_, l ζ m⟩⟩ <;> rw [MvPolynomial.eval_eq']
  · exact IsUltrametricDist.nnnorm_sum_le_of_forall_le fun e _ => (nnnorm_monomial_le m ..).trans (l e)
  · exact hasSum_sum_of_ne_finset_zero (by simp +contextual)

theorem mem_region_aff {R} {y : AffineLeaf} : y ∈ region AffineLeaf R ↔ y.1 ∈ region Hs R ∧ ‖y.2‖₊ ≤ ℓ ^ R := by
  simp [pi_nnnorm_le_iff]

end SteinbergRankThree.Coordinates.Theta
