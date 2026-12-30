import Gln.GaussianModel.RankTwo.Automorphic.Covers.Characters
import Gln.GaussianModel.Foundations.Hecke.Characters

noncomputable section
namespace Automorphic
open GaussianFoundations GaussianFoundations.Zeros Matrix MeasureTheory
open Complex (I exp)
variable {G ι : Type} [Group G] [Fintype ι] [DecidableEq ι]

open Classical in
def ind {H : Subgroup G} (f : H → ℂ) (z : G) : ℂ := ∑ᶠ c : G ⧸ H, if h : c.out⁻¹ * z * c.out ∈ H then f ⟨_, h⟩ else 0

namespace Curve

def Schur (ρ : G →* Matrix ι ι ℂ) : Prop := ∀ M, (∀ g, Commute M (ρ g)) → ∃ c : ℂ, M = c • 1

theorem exists_hermitian [e : Nonempty ι] {ρ : G →* Matrix ι ι ℂ} (u : ∀ g, ρ g⁻¹ = star (ρ g)) (n : ¬Schur ρ) :
    ∃ (H : Matrix ι ι ℂ) (h : H.IsHermitian), (∀ z, Commute H (ρ z)) ∧ ∃ i j, h.eigenvalues i ≠ h.eigenvalues j := by
  contrapose! n
  have key (M) (c : ∀ z, Commute M (ρ z)) : ∃ a : ℂ, M + Mᴴ = a • 1 := by
    have h := isHermitian_add_transpose_self M
    have k := n _ h fun z => (c z).add_left (by simpa [← u, ← star_eq_conjTranspose] using (c z⁻¹).star_star)
    refine ⟨h.eigenvalues e.some, h.spectral_theorem.trans ?_⟩
    rw [show diagonal (RCLike.ofReal ∘ h.eigenvalues) = (h.eigenvalues e.some : ℂ) • (1 : Matrix ι ι ℂ) by
      ext i j; simp [diagonal_apply, one_apply, k i e.some], map_smul, map_one]
  intro M c
  obtain ⟨a, p⟩ := key M c
  obtain ⟨b, q⟩ := key (I • M) fun z => (c z).smul_left _
  refine ⟨2⁻¹ * (a - I * b), ?_⟩
  rw [mul_smul, sub_smul, mul_smul, ← p, ← q]; simp [smul_smul]; module

theorem char_induction [TopologicalSpace G] {P : ℕ → (G → ℂ) → Prop} {d f} (h : IsChar d f) (zero : P 0 0)
    (add : ∀ {d e f g}, IsChar d f → IsChar e g → P d f → P e g → P (d + e) (f + g))
    (irr : ∀ {d} (ρ : G →* Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ), Continuous ρ → (∀ g, ρ g⁻¹ = star (ρ g)) → Schur ρ → P (d + 1) fun g => (ρ g).trace) :
    P d f := by
  classical
  induction d using Nat.strong_induction_on generalizing f with | _ d ih
  obtain ⟨ρ, k, un, t⟩ := h
  obtain rfl := funext t
  have inv g : ρ g⁻¹ = star (ρ g) := (left_inv_eq_right_inv (un g).1 (by simp [← map_mul])).symm
  rcases d with _ | d
  · simpa using! zero
  by_cases n : Schur ρ
  · exact irr ρ k inv n
  obtain ⟨H, h, c, i, j, n⟩ := exists_hermitian inv n
  let p (x : ℝ) : Bool := x = h.eigenvalues j
  let V (b : Bool) : Matrix _ {a // p (h.eigenvalues a) = b} ℂ := h.eigenvectorUnitary.1.submatrix id Subtype.val
  have u (b) : (V b)ᴴ * V b = 1 := by
    ext x y; exact congr($(h.eigenvectorUnitary.2.1) x y).trans (by simp only [one_apply, Subtype.ext_iff])
  have v (b) : V b * (V b)ᴴ = h.eigenvectorUnitary.1 * diagonal (fun a => if p (h.eigenvalues a) = b then 1 else 0) * star h.eigenvectorUnitary.1 := by
    ext x y
    rw [mul_apply, mul_apply]
    simp only [mul_diagonal, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, ← Finset.sum_filter]
    exact (Finset.sum_subtype _ (by simp) fun a => h.eigenvectorUnitary.1 x a * star h.eigenvectorUnitary.1 a y).symm
  have comm (b z) : Commute (V b * (V b)ᴴ) (ρ z) := by
    convert (c z).cfc_real fun x => if p x = b then 1 else 0 using 1
    simp [v, h.cfc_eq, IsHermitian.cfc, Function.comp_def, apply_ite]
  have one : ∑ b, V b * (V b)ᴴ = 1 := by
    have (b : Bool) : ((if b = true then 1 else 0) + if b = false then 1 else 0) = (1 : ℂ) := by cases b <;> simp
    simp [v, ← Matrix.add_mul, ← Matrix.mul_add, this]
  let σ b : G →* Matrix _ _ ℂ := ⟨⟨fun z => (V b)ᴴ * ρ z * V b, by simpa using u b⟩, fun z w => by
    simpa [Matrix.mul_assoc, u] using congr((V b)ᴴ * ρ z * $((comm b w).eq.symm) * V b)⟩
  have part b := isChar_trace (σ b) (by fun_prop : Continuous fun z => (V b)ᴴ * ρ z * V b) fun g => by
    rw [mem_unitaryGroup_iff, show star (σ b g) = σ b g⁻¹ by simp [σ, inv, star_eq_conjTranspose, Matrix.mul_assoc], ← map_mul, mul_inv_cancel, map_one]
  have sum g : (σ true g).trace + (σ false g).trace = (ρ g).trace := by simpa [σ, trace_mul_cycle _ (ρ g), add_mul] using congr(($one * ρ g).trace)
  convert add (part true) (part false) (ih _ ((Fintype.card_subtype_lt (x := i) (by simpa [p])).trans_eq (Fintype.card_fin _)) (part true))
    (ih _ ((Fintype.card_subtype_lt (x := j) (by simp [p])).trans_eq (Fintype.card_fin _)) (part false)) using 1
  · have := (sum 1).symm
    simp only [map_one, trace_one, Fintype.card_fin] at this
    exact_mod_cast this
  · exact funext fun g => (sum g).symm

variable {Z : Flow} {H : Subgroup Z} (o : IsOpen (H : Set Z))
include o

theorem real_mem (t) : Z.real t ∈ H :=
  Set.eq_univ_iff_forall.1 ((IsClopen.preimage ⟨H.isClosed_of_isOpen o, o⟩ Z.continuous_real).eq_univ ⟨0, by simp⟩) t

theorem finite_cosets : Finite (Z ⧸ H) := by
  have := QuotientGroup.discreteTopology o
  refine Set.finite_univ_iff.1 ((Z.isCompact_ker.image (QuotientGroup.continuous_mk (N := H))).finite_of_discrete.subset fun c _ => ⟨Z.phase c.out, by simp, ?_⟩)
  rw [Z.phase_apply, Z.real_comm, QuotientGroup.mk_mul_of_mem _ (real_mem o _), QuotientGroup.out_eq']

variable (ρ : H →* Matrix ι ι ℂ) (c : Continuous ρ) (u : ∀ g, ρ g⁻¹ = star (ρ g))
include c u

theorem exists_induced (triv : ∀ t, ρ ⟨_, real_mem o t⟩ = 1) : ∃ σ : URep Z, σ.dim = H.index * Fintype.card ι ∧ σ.char = ind (fun g => (ρ g).trace) ∧
    (∫ g, σ.char g ∂haar Z ≠ 0 → ∃ v ≠ 0, ∀ g, ρ g *ᵥ v = v) := by
  classical
  have := finite_cosets o
  have := Fintype.ofFinite (Z ⧸ H)
  obtain ⟨B, eq⟩ : ∃ B : Z → Matrix ι ι ℂ, ∀ z, B z = if m : z ∈ H then ρ ⟨z, m⟩ else 0 := ⟨_, fun _ => rfl⟩
  have mul {z w} (m : w ∈ H) : B (z * w) = B z * B w := by by_cases n : z ∈ H <;> simp [eq, mul_mem_cancel_right m, m, n, ← map_mul]
  have inv z : B z⁻¹ = star (B z) := by by_cases n : z ∈ H <;> simp [eq, n, ← u]; rfl
  have out {z} {a b : Z ⧸ H} (n : a ≠ (z * b.out : Z)) : B (a.out⁻¹ * z * b.out) = 0 := by
    rw [eq, dite_eq_right]; rwa [mul_assoc, ← QuotientGroup.eq, QuotientGroup.out_eq']
  have cont : Continuous B := continuous_iff_continuousAt.2 fun z => by
    by_cases m : z ∈ H
    · exact (o.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨z, m⟩)).1 (c.congr fun g => by simp [eq]).continuousAt
    · exact Filter.EventuallyEq.continuousAt (y := 0) (Filter.mem_of_superset ((H.isClosed_of_isOpen o).compl_mem_nhds m) fun _ n => (eq _).trans (dite_eq_right n))
  let f z : Matrix ((Z ⧸ H) × ι) ((Z ⧸ H) × ι) ℂ := .of fun a b => B (a.1.out⁻¹ * z * b.1.out) a.2 b.2
  have real t : f (Z.real t) = 1 := by
    ext ⟨a, i⟩ ⟨b, j⟩
    by_cases e : a = b
    · simp [f, e, ← Z.real_comm, eq, real_mem o, triv, one_apply]
    · simp [f, e, out (z := Z.real t) (a := a) (b := b) (by rwa [Z.real_comm, QuotientGroup.mk_mul_of_mem _ (real_mem o t), QuotientGroup.out_eq'])]
  let σ : URep Z := ⟨(Z ⧸ H) × ι, ⟨⟨f, by simpa using real 0⟩, fun z w => by
    ext a b
    simp only [f, mul_apply, of_apply, Fintype.sum_prod_type]
    simp only [← mul_apply]
    rw [Fintype.sum_eq_single ((w * b.1.out : Z) : Z ⧸ H) fun c n => by simp [out n], ← mul (by rw [mul_assoc, ← QuotientGroup.eq, QuotientGroup.out_eq'])]
    simp [mul_assoc]⟩, continuous_matrix fun a b => (cont.comp (by fun_prop)).matrix_elem _ _,
    fun z => by ext a b; simpa [f, mul_assoc] using congrFun₂ (inv (b.1.out⁻¹ * z * a.1.out)) a.2 b.2, real⟩
  refine ⟨σ, by simp [σ, URep.dim, Subgroup.index], funext fun z => ?_, fun n => ?_⟩
  · rw [ind, finsum_eq_sum_of_fintype]
    refine (Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun a _ => ?_)
    change (B (a.out⁻¹ * z * a.out)).trace = _
    rw [eq]; split_ifs <;> simp
  rw [σ.integral_char] at n
  obtain ⟨v, m, n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (mt Submodule.finrank_eq_zero.2 (Nat.cast_ne_zero.1 n))
  obtain ⟨⟨a, i⟩, n⟩ := Function.ne_iff.1 n
  have fix z : f z *ᵥ v = v := show σ.hom z *ᵥ v = v by simpa [sub_eq_zero] using (Submodule.mem_iInf _).1 m (toKer Z z)
  refine ⟨fun i => v (a, i), Function.ne_iff.2 ⟨i, n⟩, fun g => funext fun i => .trans ?_ (congrFun (fix (a.out * g * a.out⁻¹)) (a, i))⟩
  simp only [mulVec, dotProduct, Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single a fun b n => by 
    simp [f, mul_assoc, eq, mul_mem_cancel_left g.2, show a.out⁻¹ * b.out ∉ H by simpa [← QuotientGroup.eq] using n.symm]]
  simp [f, mul_assoc, eq]

theorem exists_frequency [e : Nonempty ι] (irr : Schur ρ) : ∃ τ : ℝ, ∀ t, ρ ⟨_, real_mem o t⟩ = exp (τ * t * I) • 1 := by
  obtain ⟨i⟩ := e
  choose a e using fun t => irr (ρ ⟨_, real_mem o t⟩) fun z => Commute.map (Subtype.ext (Z.real_comm t z)) ρ
  have entry t : a t = ρ ⟨_, real_mem o t⟩ i i := by simp [e]
  have add s t : a (s + t) = a s * a t := by simpa [← Z.real_add, e, mul_comm] using congr($(map_mul ρ ⟨_, real_mem o s⟩ ⟨_, real_mem o t⟩) i i)
  have zero : a 0 = 1 := by rw [entry, show (⟨_, real_mem o 0⟩ : H) = 1 by simp]; simp
  have norm t : ‖a t‖ = 1 := by
    have k := congr(‖$(map_mul ρ ⟨_, real_mem o t⟩ ⟨_, real_mem o t⟩⁻¹) i i‖)
    rw [mul_inv_cancel, u, e] at k
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by simpa [sq] using k.symm)
  obtain ⟨l, h⟩ := HeckeCharacters₂.exists_linear ⟨fun t => ⟨a t, mem_sphere_zero_iff_norm.2 (norm t)⟩, Subtype.ext zero, fun s t => Subtype.ext (add s t)⟩
    (.subtype_mk (((c.comp (Z.continuous_real.subtype_mk (real_mem o))).matrix_elem i i).congr (entry · |>.symm)) _)
  refine ⟨l 1, fun t => ?_⟩
  rw [e, show a t = exp (l t * I) from congrArg Subtype.val (h t), ← Complex.ofReal_mul, mul_comm _ t, ← smul_eq_mul t, ← map_smul, smul_eq_mul, mul_one]

theorem exists_untwisted [Nonempty ι] (irr : Schur ρ) : ∃ (σ : URep Z) (τ : ℝ), σ.dim = H.index * Fintype.card ι ∧
    (∀ z, ind (fun g => (ρ g).trace) z = σ.char z * exp (τ * Z.pos z * I)) ∧
      (∫ g, σ.char g ∂haar Z ≠ 0 → ∀ g, (ρ g).trace = Fintype.card ι * exp (τ * Z.pos g * I)) := by
  obtain ⟨τ, e⟩ := exists_frequency o ρ c u irr
  let q : H →* H := (Z.phase.comp H.subtype).codRestrict H fun g => mul_mem (real_mem o _) g.2
  have twist g : ρ g = exp (τ * Z.pos g * I) • ρ (q g) := by
    rw [← smul_one_mul, ← e, ← map_mul]; exact congrArg ρ (Subtype.ext (Z.real_mul_phase g).symm)
  obtain ⟨σ, dim, char, pole⟩ := exists_induced o (ρ.comp q) (c.comp ((Z.continuous_phase.comp continuous_subtype_val).subtype_mk _)) (by simp [u])
    fun t => (congrArg ρ (Subtype.ext (show Z.phase (Z.real t) = 1 by simp [Z.phase_apply, Z.real_neg]))).trans ρ.map_one
  refine ⟨σ, τ, dim, fun z => ?_, fun n g => ?_⟩
  · rw [char, ind, ind, finsum_mul]
    refine finsum_congr fun a => ?_
    split_ifs
    · rw [twist]; simp [mul_comm]
    · simp
  obtain ⟨v, n, fix⟩ := pole n
  obtain ⟨i, n⟩ := Function.ne_iff.1 n
  have left g : ρ (q g) * vecMulVec v (star v) = vecMulVec v (star v) := by rw [mul_vecMulVec]; exact congrArg (vecMulVec · _) (fix g)
  obtain ⟨x, k⟩ := irr (vecMulVec v (star v)) fun g => by
    rw [twist]
    refine .smul_right (Eq.trans ?_ (left g).symm) _
    simpa [u, star_eq_conjTranspose] using congrArg star (left g⁻¹)
  have : x ≠ 0 := by rintro rfl; exact n (by simpa [vecMulVec_apply] using congr($k i i))
  rw [twist, show ρ (q g) = 1 by simpa [k, this] using left g]; simp [mul_comm]

end Curve
end Automorphic
