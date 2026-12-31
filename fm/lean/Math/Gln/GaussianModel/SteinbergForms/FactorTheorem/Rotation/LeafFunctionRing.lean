import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.TaylorPolynomials
import Mathlib.RingTheory.Localization.Basic

namespace SteinbergForms.Rotation
open SteinbergRankThree.Half SteinbergRankThree.Lam Filter Finset MvPolynomial
open SteinbergRankThree (ℓ)
open scoped NNReal

noncomputable section
variable [SteinbergRankThree.Datum] {P Q τ Λ : Type} [Leaf P] [Leaf Q] [CommRing Λ] [Algebra Cl Λ] {𝕜 : Coef} {B : ℝ≥0}

def IsReg (φ : P → Q) : Prop := ∀ᶠ 𝕜 in atTop, IsFn 𝕜 φ

theorem _root_.SteinbergRankThree.Half.IsFn.isReg {φ : P → Q} (h : IsFn 𝕜 φ) : IsReg φ := (eventually_ge_atTop 𝕜).mono fun _ => h.mono
theorem isReg_const (y : Q) : IsReg fun _ : P => y := (Coef.eventually_has y).mono fun _ => isFn_point
theorem IsReg.comp {S : Type} [Leaf S] {f : Q → S} {φ : P → Q} (a : IsReg f) (b : IsReg φ) : IsReg fun z => f (φ z) :=
  (Eventually.and a b).mono fun _ h => h.1.comp h.2

variable (P) in
def Reg : Subalgebra Cl (P → Cl) where
  carrier := {f | IsReg f}
  mul_mem' a b := (Eventually.and a b).mono fun _ h => h.1.mul h.2
  add_mem' a b := (Eventually.and a b).mono fun _ h => h.1.add h.2
  algebraMap_mem' := isReg_const

theorem const_mem (c : Cl) : (fun _ => c) ∈ Reg P := isReg_const c

theorem isReg_of_coord {φ : P → Q} (w : walls (P := Q) = ∅) (h : ∀ v, (fun z => coord (φ z) v) ∈ Reg P) : IsReg φ :=
  (eventually_all.2 h).mono fun _ h => isFn_iff.2 ⟨h, by simp [w]⟩

def IsReg.pull {φ : Q → P} (h : IsReg φ) : Reg P →ₐ[Cl] Reg Q :=
  ⟨⟨⟨⟨fun f => ⟨fun z => f.1 (φ z), IsReg.comp f.2 h⟩, rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩, fun _ => rfl⟩

@[simp] theorem IsReg.pull_apply {φ : Q → P} (h : IsReg φ) (f z) : (h.pull f).1 z = f.1 (φ z) := rfl

@[simps] def co (v : Var P) : Reg P := ⟨(coord · v), (isFn_coord (𝕜 := ⊥) v).isReg⟩

@[simp] theorem aeval_co (p : MvPolynomial (Var P) Cl) (z : P) : (aeval co p).1 z = eval (coord z) p := by
  induction p using MvPolynomial.induction_on <;> simp [*]

theorem eval_mem {x : P → τ → Cl} (h : ∀ v, (x · v) ∈ Reg P) (p) : (fun z => eval (x z) p) ∈ Reg P := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa using! isReg_const c
  | add p q a b => simpa using! add_mem a b
  | mul_X p v a => simpa using! mul_mem a (h v)

variable (P) in
def wallPolys : Submonoid (MvPolynomial (Var P) Cl) := .closure {q | (eval · q) ∈ walls (P := P)}

local instance : Algebra (MvPolynomial (Var P) Cl) (Reg P) := (aeval co).toAlgebra
local instance : IsScalarTower Cl (MvPolynomial (Var P) Cl) (Reg P) := .of_algHom (aeval co)

theorem isLocalization : IsLocalization (wallPolys P) (Reg P) := by
  refine (isLocalization_iff ..).2 ⟨fun q => ?_, fun f => ?_, fun {p q} e => ⟨1, ?_⟩⟩
  · refine (Submonoid.closure_le (S := (IsUnit.submonoid (Reg P)).comap (aeval (R := Cl) co))).2 (fun q w => ?_) q.2
    exact IsUnit.of_mul_eq_one ⟨_, (isFn_wall_inv (𝕜 := ⊥) w).isReg⟩ (by ext z; simpa using mul_inv_cancel₀ (wall_ne_zero w z))
  · obtain ⟨𝕜, h⟩ := Eventually.exists f.2
    obtain ⟨p, s, e⟩ := isFn_iff_quotient.1 h
    choose q k using fun a : walls (P := P) => (Leaf.isWall _ a.2).exists_poly
    refine ⟨(p.map (algebraMap _ _), ⟨(s.map q).prod, multiset_prod_mem _ (Multiset.forall_mem_map_iff.2 fun a _ => Submonoid.subset_closure ?_)⟩), ?_⟩
    · rw [Set.mem_ofPred, ← k]; exact a.2
    ext z
    change f.1 z * (aeval co _ : Reg P).1 z = (aeval co _ : Reg P).1 z
    rw [aeval_co, aeval_co, eval_map, ← aeval_def, ← e, map_multiset_prod, Multiset.map_map]
    exact congrArg (_ * Multiset.prod ·) (Multiset.map_congr rfl fun a _ => (congrFun (k a) _).symm)
  · obtain ⟨z⟩ := Leaf.nonempty (P := P)
    exact congrArg _ (poly_ext z one_pos fun y _ => by rw [← aeval_co, ← aeval_co]; exact congr($(e).1 y))

theorem hom_ext {φ ψ : Reg P →ₐ[Cl] Λ} (h : ∀ v, φ (co v) = ψ (co v)) : φ = ψ :=
  have := isLocalization (P := P)
  IsLocalization.algHom_ext (wallPolys P) (show φ.comp (aeval co) = ψ.comp (aeval co) by ext; simp [h])

theorem exists_hom (x : Var P → Λ) (h : ∀ q, (eval · q) ∈ walls (P := P) → IsUnit (aeval x q)) : ∃ φ : Reg P →ₐ[Cl] Λ, ∀ v, φ (co v) = x v := by
  have := isLocalization (P := P)
  have u (q : wallPolys P) : IsUnit (aeval x q.1) := (Submonoid.closure_le (S := (IsUnit.submonoid Λ).comap (aeval (R := Cl) x))).2 h q.2
  refine ⟨IsLocalization.liftAlgHom u, fun v => ?_⟩
  rw [← aeval_X (R := Cl) co v]; exact (IsLocalization.lift_eq u _).trans (aeval_X x v)

theorem coeff_le [Fintype τ] {p : MvPolynomial τ Cl} (π : τ → Cl) (h : ∀ x : τ → Cl, (∀ v, ‖x v‖₊ ≤ ‖π v‖₊) → ‖eval x p‖₊ ≤ B) (d) :
    ‖p.coeff d‖₊ * ∏ v, ‖π v‖₊ ^ d v ≤ B := by
  have := cauchy_of_sums (F := fun d => p.coeff d * ∏ v, π v ^ d v) (r := 1) (fun x l => ⟨_, ?_, h (π * x) fun v => by
    simpa using mul_le_of_le_one_right' (l v)⟩) d
  · change ‖p.coeff d * ∏ v, π v ^ d v‖₊ * _ ≤ _ at this; simpa using this
  rw [eval_eq']; simp only [Pi.mul_apply, mul_pow, prod_mul_distrib, ← mul_assoc]
  exact hasSum_sum_of_ne_finset_zero fun d n => show p.coeff d * _ * _ = _ by simp [notMem_support_iff.1 n]

def polys (D : ℕ) : Submodule Cl (Cl → Cl) where
  carrier := {g | ∃ p : Polynomial Cl, p.natDegree ≤ D ∧ ∀ c, g c = p.eval c}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨p, a, b⟩ ⟨q, c, d⟩ => ⟨p + q, Polynomial.natDegree_add_le_of_degree_le a c, by simp [b, d]⟩
  smul_mem' c _ := fun ⟨p, a, b⟩ => ⟨c • p, (p.natDegree_smul_le c).trans a, by simp [b]⟩

variable {D E : ℕ} {f g : Cl → Cl}

theorem polys_mono (l : D ≤ E) : polys D ≤ polys E := fun _ ⟨p, a, b⟩ => ⟨p, a.trans l, b⟩
theorem const_mem_polys (c : Cl) : (fun _ => c) ∈ polys D := ⟨.C c, by simp⟩
theorem mul_mem_polys : f ∈ polys D → g ∈ polys E → f * g ∈ polys (D + E)
  | ⟨p, a, b⟩, ⟨q, c, d⟩ => ⟨p * q, Polynomial.natDegree_mul_le_of_le a c, by simp [b, d]⟩

theorem bernstein (h : g ∈ polys D) (J : ℕ) (l : ∀ c, ‖c‖₊ ≤ (ℓ : ℝ≥0)⁻¹ ^ J → ‖g c‖₊ ≤ B) : ‖g 1‖₊ ≤ B * (ℓ ^ J) ^ D := by
  obtain ⟨p, a, b⟩ := h
  simp only [b, p.eval_eq_sum_range' (Nat.lt_add_one_of_le a)] at l ⊢
  refine IsUltrametricDist.nnnorm_sum_le_of_forall_le fun n m => ?_
  have := coeff_le (p := ∑ n ∈ range (D + 1), monomial (.single () n) (p.coeff n)) (B := B) (fun _ => ℓ ^ J)
    (fun x k => by simpa [eval_monomial] using l (x ()) (by simpa using k ())) (.single () n)
  have pos := ell_pos
  replace : ‖p.coeff n‖₊ * ((ℓ ^ J : ℝ≥0) ^ n)⁻¹ ≤ B := by simpa [coeff_sum, coeff_monomial, Finsupp.single_injective _ |>.eq_iff, mem_range_succ_iff.1 m] using this
  grw [one_pow, mul_one, (mul_inv_le_iff₀ (by positivity)).1 this, pow_le_pow_right₀ (one_le_pow₀ one_lt_ell.le) (mem_range_succ_iff.1 m)]

end
end SteinbergForms.Rotation
