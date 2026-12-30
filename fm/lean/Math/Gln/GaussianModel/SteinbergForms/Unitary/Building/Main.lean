import Gln.GaussianModel.SteinbergForms.Unitary.Building.Diagonal

noncomputable section

namespace SteinbergForms.Unitary

open Minors Filter Topology MeasureTheory

namespace Building

theorem sum_tmul_eq {Q E E' : Type} [Fintype Q] [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E'] {x y : Q → E} {u v : Q → E'}
    (h : ∀ L : Module.Dual ℝ E', ∑ q, L (u q) • x q = ∑ q, L (v q) • y q) : ∑ q, x q ⊗ₜ[ℝ] u q = ∑ q, y q ⊗ₜ[ℝ] v q := by
  classical
  have B := Module.Basis.ofVectorSpace ℝ E'
  exact (TensorProduct.equivFinsuppOfBasisRight B).injective (Finsupp.ext fun i => by simpa using h (B.coord i))

variable [Datum] {ι : Type} [Fintype ι] [DecidableEq ι] {a b : ι} {f : ℕ → LeafGroup → ℝ} {K : LeafGroup × LeafGroup → ℝ}

omit [Fintype ι] [DecidableEq ι] in
theorem IsForm.smul_eq {φ : Form ι} (h : IsForm φ) (δ : ι → Γ) (g) : φ 1 (δ • g) = φ (mats δ)⁻¹ g := by simpa using h.smul δ (mats δ)⁻¹ g

@[reducible] def IsPair.coeffs (h : IsPair a b f K) : Coeffs ι where
  N := h.form.range
  val := .proj 1 ∘ₗ Submodule.subtype _
  e j k := h.isModule.op (j, k - 1)
  hecke := h.isHecke
  comm _ _ ne := h.isModule.op_comm fun _ _ => Pi.mulSingle_commute ne ..
  tame φ := ⟨(h.isForm φ).continuous.measurable, h.bounded φ⟩
  invariant {_ S φ} _ e δ p g := ((h.isForm φ).smul_eq δ g).trans <| by
    simpa using congrFun (le_periods (S := S) (h.isForm φ).level (fun s z => by simpa using congrArg Subtype.val (e _ z)) (inv_mem (x := mats δ) p) 1) g
  mem_units {_ S u} sub aff e g := by
    let w (x) : affine (ι × Fin 2) (Fin n) := ⟨fun p => (u p).1 x g, aff ⟨⟨fun φ => φ.1 x g, fun _ _ => rfl⟩, fun _ _ => rfl⟩⟩
    refine (exists_unit sub (w := w) (fun y k x => Subtype.ext (funext fun p => congrFun ((h.isForm _).level k x) g)) fun s z x => Subtype.ext (funext fun p => ?_)).imp
      fun _ => .imp_right fun k δ p => funext fun q => ((h.isForm _).smul_eq δ g).trans ?_
    · simpa [w, mean_apply, -Fintype.sum_option] using congr($(e _ z p).1 x g)
    · simpa using congr($(k _ (inv_mem (x := mats δ) p)).1 q)

theorem IsPair.theta_eq (h : IsPair a b f K) (g v p) : theta a b K.curry g v p =
    ∑ d : values a b, h.form (cell a b d) 1 g * ∏ i, ExteriorAlgebra.algebraMapInv (d.1 i (p ∘ halves a b i) [v ∘ halves a b i]) := by
  let ν (d : Fin 2 → Diagonal) := ∏ i, ExteriorAlgebra.algebraMapInv (d i (p ∘ halves a b i) [v ∘ halves a b i])
  have val (γ) := (sum_cell a b ν (fun d i e => Finset.prod_eq_zero (Finset.mem_univ i) (by simp [e])) _).trans (graphClass_eq a b h.ne γ p v).symm
  obtain ⟨_, -, mem⟩ := Minors.exists_cosets.choose_spec
  have k := congrFun (h.form_one (∑ d : values a b, ν d • cell a b d) (t := cosets) fun γ z => (@mem ι a b γ fun e => z (by rw [val, e]; simp)).1) g
  simp only [val, map_sum, map_smul, Finset.sum_apply] at k
  exact (theta_apply ..).trans (k.symm.trans (Finset.sum_congr rfl fun _ _ => mul_comm ..))

theorem IsPair.mem_balanced (h : IsPair a b f K) {i j} (μ : Diagonal → ℝ) (p : Pos Bool (Fin n)) (l) (z : i ≠ j) :
    ∑ d : values a b, (μ (d.1 j) • h.form.rangeRestrict (cell a b d)) ⊗ₜ[ℝ] d.1 i p l ∈ balanced ℓ (h.coeffs.e ∘ halves a b i) (p.face ∪ hull l) := by
  refine (Submodule.mem_iInf _).2 fun s => (Submodule.mem_iInf _).2 fun out => LinearMap.mem_eqLocus.2 ?_
  simp only [map_sum, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
  refine sum_tmul_eq fun L => Subtype.ext ?_
  have k := congrArg h.form (mean_cell a b h.ne z μ (p := p) (l := l) (s := (s.1, s.2 - 1)) (by simpa [next] using out) L)
  simp only [map_sum, map_smul, h.form_mean, mul_smul, next, sub_add_cancel] at k
  simp only [map_smul, Submodule.coe_sum]; exact k

end Building

open Building

variable [Datum] {ι : Type} [Fintype ι] [DecidableEq ι] {a b : ι} {f : ℕ → LeafGroup → ℝ} {K : LeafGroup × LeafGroup → ℝ}

theorem nonempty_expansion (ne : a ≠ b) (all : ∀ i, i = a ∨ i = b) (rank : K ∈ finiteRank) (bump : ∀ i, Continuous (f i) ∧ HasCompactSupport (f i))
    (zero : Tendsto (fun i => ∫ u, f i u) atTop (𝓝 0)) (lim : TendstoUniformly (fun i g => kernel (f i) g.1 g.2) K atTop) :
    Nonempty (Expansion a b K.curry) := by
  have h : IsPair a b f K := ⟨⟨rank, bump, zero, lim⟩, ne, all⟩
  choose x e using fun d : values a b => d.2.1
  replace e (d i) : diagonal id (x d ∘ halves a b i) = d.1 i := congrFun (e d) i
  refine ⟨⟨h.coeffs, values a b, fun d => h.form.rangeRestrict (cell a b d), fun d i => x d ∘ halves a b i, ?_, ?_⟩⟩ <;> simp only [e]
  exacts [h.theta_eq, h.mem_balanced]

end SteinbergForms.Unitary
