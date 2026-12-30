import Gln.Motives.WeilConjectures.Dwork.SplittingFunction
import Gln.Motives.WeilConjectures.Cohomology.Eigenvalues

open Module Classical CategoryTheory

noncomputable section
namespace Weil
variable {K σ : Type} [NontriviallyNormedField K] [Fintype σ] {F : Type*} [Field F]
  [L : Lifting K F] {W : Box σ} {P Q : MvPolynomial σ K} {r s : ℕ}

variable (W P Q r s) in
def Lifting.φ : End K (Form K σ) :=
  let m := Nat.card F ^ r
  let n := Nat.card F ^ s
  cut K W * twist (n / m : K) (kernel m n (exponential L.π (P.expand m - Q.expand n)))

namespace Lifting.Lifts
variable {G : MvPolynomial σ F} (hP : L.Lifts P G) (hQ : L.Lifts Q G)

variable (W r s) in
abbrev hom : dwork L.growth W Q ⟶ dwork L.growth W P :=
  subcomplexMap (L.φ W P Q r s) fun _ x hx ↦ by
    have hΘ := hP.isExp r s hQ
    use hΘ.filtered.cut_mem hx fun I ↦
      cut_apply_mem (Submodule.smul_mem _ _ (hΘ.mem_robba (mem_forms.1 hx I).1))
    simp only [φ, End.mul_apply, Filtered.cut_mul (hT := hΘ.filtered) hx, le_refl,
      hΘ.filtered.cut_mul hx]
    rw [koszul_twist fun v I ↦ ?_]
    rw [div_eq_inv_mul, mul_smul, eq_inv_smul_iff₀ (NeZero.ne _),
      hΘ.nabla_kernel _ _ _ _ Q (mem_forms.1 hx I).1, hΘ.horizontal]
    simp

@[simp] theorem hom_comp {R s'} (hR : L.Lifts R G) :
    hQ.hom W 0 s' hR ≫ hP.hom W r s hQ = hP.hom W r (s + s') hR := by
  have hPQ := hP.isExp r s hQ
  have hQR := hQ.isExp 0 s' hR
  have cancel (S n n') :
      S - Q.expand n + (Q.expand 1 - R.expand n').expand n = S - R.expand (n * n') := by
    simp [MvPolynomial.expand_mul]
  ext j x : 3
  refine Subtype.ext <| (hPQ.filtered.cut_mul (hT := hQR.filtered) x.2 le_rfl).trans
    (congrArg _ (funext fun I ↦ ?_))
  simp only [twist_apply, map_smul, pow_zero] at hQR ⊢
  rw [hPQ.kernel_kernel hQR.1 (mem_forms.1 x.2 I).1, ← (hPQ.kernel _ hQR).exponential_eq, cancel]
  simp [pow_add, smul_smul, mul_div_right_comm, mul_pow]

@[simp] theorem hom_self : hP.hom W r r hP = 𝟙 _ := by
  have one : exponential L.π (0 : MvPolynomial σ K) = Pi.single 0 1 :=
    IsExp.exponential_eq isExp_one
  ext j x : 3
  simp +contextual [forms_ext, φ, one, kernel_one, cut_apply]

theorem ψ_φ : hP.hom W 0 1 hP ≫ hP.hom W 1 0 hP = 𝟙 _ := by simp

instance : IsIso (hP.hom W 0 0 hQ) := ⟨hQ.hom W 0 0 hP, by simp⟩

variable (W G) in
def _root_.Weil.Lifting.eigenvalues (a : Line) : Mult (Multiplicative ℤ × Kˣ) :=
  have h := L.lifts G
  fun x ↦ mult (h.hom W (a.pick 0 1) (a.pick 1 0) h) (x.1, a.pick x.2 x.2⁻¹)

include hP

theorem eigenvalues_eq : L.eigenvalues W G 𝔸 = mult (hP.hom W 0 1 hP) :=
  mult_congr (asIso (hP.hom W 0 0 (L.lifts G))) (by simp)

theorem eigenvalues_eq_zero {a} (acyclic : (dwork L.growth W P).Acyclic) :
    L.eigenvalues W G a = 0 := by
  rw [eigenvalues, mult_eq_zero fun j ↦ (acyclic j).of_iso (asIso ((L.lifts G).hom W 0 0 hP))]
  rfl

end Weil.Lifting.Lifts
