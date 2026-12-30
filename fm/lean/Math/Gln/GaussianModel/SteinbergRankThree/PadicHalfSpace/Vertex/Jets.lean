import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Vertex.GaussLemma
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Taylor
import Mathlib.RingTheory.MvPowerSeries.Order

noncomputable section
namespace SteinbergRankThree.Half.Vertex
open scoped NNReal
open Function MvPowerSeries

variable [Datum] {𝕜 : Coef} {f : Hs → Cl} (χ : Plane →ₐ[κ] κ)

def lift : region Hs 0 := surjInv ev_surjective χ

@[simp] theorem ev_lift : ev (lift χ) = χ := surjInv_eq ..

def constant : MvPowerSeries (Fin 2) κ →ₐ[κ] κ := { constantCoeff with commutes' _ := rfl }

@[simp] theorem constant_apply (F) : constant F = constantCoeff F := rfl

theorem exists_jet : ∃ j : Plane →ₐ[κ] MvPowerSeries (Fin 2) κ, ∀ i, j (xy i) = C (χ (xy i)) + X i := exists_lift fun a h => by
  rw [isUnit_iff_constantCoeff, ← constant_apply, MvPolynomial.comp_aeval_apply]
  simpa [MvPolynomial.comp_aeval_apply] using (isUnit_line h).map χ

def jet : Plane →ₐ[κ] MvPowerSeries (Fin 2) κ := (exists_jet χ).choose

@[simp] theorem jet_xy (i) : jet χ (xy i) = C (χ (xy i)) + X i := (exists_jet χ).choose_spec i

theorem constantCoeff_jet (φ) : constantCoeff (jet χ φ) = χ φ := congr($(point_ext (φ := constant.comp (jet χ)) (ψ := χ) fun _ => by simp) φ)

theorem coeff_jet_eq {χ} {φ ψ : Plane} {n} (h : φ - ψ ∈ RingHom.ker χ ^ n) {α : Fin 2 →₀ ℕ} (l : α.degree < n) : coeff α (jet χ φ) = coeff α (jet χ ψ) := by
  rw [← sub_eq_zero, ← map_sub, ← map_sub]
  refine coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.2 l) ?_)
  generalize φ - ψ = θ at h; clear l
  induction n generalizing θ with
  | zero => simp
  | succ n i =>
    refine Submodule.mul_induction_on h (fun a p b q => ?_) fun a b p q => by rw [map_add]; exact (le_min p q).trans min_order_le_add
    rw [map_mul, Nat.cast_succ]
    exact (add_le_add (i a p) (one_le_order_iff_constCoeff_eq_zero.2 ((constantCoeff_jet χ b).trans q))).trans le_order_mul

theorem jet_surjective (Z : Finset (Plane →ₐ[κ] κ)) (n : ℕ) (a : Z × {α : Fin 2 →₀ ℕ | α.degree < n} → κ) :
    ∃ φ, ∀ i, coeff i.2.1 (jet i.1.1 φ) = a i := by
  have := (Finsupp.finite_of_degree_lt (σ := Fin 2) n).fintype
  obtain ⟨φ, h⟩ := Ideal.exists_forall_sub_mem_ideal (I := fun χ : Z => RingHom.ker χ.1 ^ n) (fun χ ψ n => by
    obtain ⟨φ, h⟩ := DFunLike.ne_iff.1 (Subtype.coe_ne_coe.2 n.symm)
    refine IsCoprime.pow (Ideal.isCoprime_iff_exists.2 ⟨(ψ.1 φ - χ.1 φ)⁻¹ • (φ - algebraMap _ _ (χ.1 φ)), by simp, _, ?_, add_sub_cancel _ _⟩)
    simp [sub_ne_zero.2 h]) fun χ => ∑ α, a (χ, α) • α.1.prod fun i k => (xy i - algebraMap _ _ (χ.1 (xy i))) ^ k
  refine ⟨φ, fun ⟨χ, α⟩ => (coeff_jet_eq (h χ) α.2).trans ?_⟩
  simp only [map_sum, map_smul, map_finsuppProd, map_pow, map_sub, jet_xy, AlgHom.commutes, ← c_eq_algebraMap, add_sub_cancel_left, ← monomial_one_eq,
    coeff_monomial, Subtype.coe_inj]
  simp

theorem isUnit_of_resHom {c : 𝕜.int} (h : resHom 𝕜 c ≠ 0) : IsUnit c :=
  have n := res_ne_zero.1 h
  .of_mul_eq_one ⟨c.1⁻¹, by simp, by simp [n]⟩ (Subtype.ext (mul_inv_cancel₀ (nnnorm_ne_zero_iff.1 (n.trans_ne one_ne_zero))))

theorem taylor_bar {z : region Hs 0} (m : 𝕜.Has z.1) (P : MvPolynomial (Fin 2) 𝕜.int) : IsFn 𝕜 (fun y : Hs => P.aeval (coord y)) ∧
    ∃ F, map 𝕜.int.subtype F = taylor z.1 (fun y => P.aeval (coord y)) ∧ map (resHom 𝕜) F = jet (ev z) (bar P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.aeval_C]; exact ⟨isFn_int c, C c, by simp; rfl, by simp [bar_apply, ← c_eq_algebraMap]⟩
  | add _ _ p q =>
    obtain ⟨⟨a, F, b, c⟩, d, G, e, f⟩ := And.intro p q
    simp only [map_add]
    exact ⟨a.add d, F + G, by rw [map_add, b, e]; exact (a.taylor_add d _).symm, by rw [map_add, c, f]⟩
  | mul_X _ i p =>
    obtain ⟨a, F, b, c⟩ := p
    simp only [map_mul, MvPolynomial.aeval_X]
    exact ⟨a.mul (isFn_coord _), F * (C ⟨_, m i, coord_le z.2 i⟩ + X i), .trans (by simp [b]) (a.taylor_mul (isFn_coord (P := Hs) i) _).symm,
      by simp [c, bar_apply, resHom_apply]⟩

theorem taylor_red (h : f ∈ Sec 𝕜 (region Hs 0) 1) {z : region Hs 0} (m : 𝕜.Has z.1) :
    ∃ F, map 𝕜.int.subtype F = taylor z.1 f ∧ map (resHom 𝕜) F = jet (ev z) (red f) := by
  obtain ⟨P, Q, u, r, k⟩ := red_frac h
  obtain ⟨⟨-, F, b, c⟩, d, G, e, g⟩ := And.intro (taylor_bar m P) (taylor_bar m Q)
  have v : IsUnit G := by
    rw [isUnit_iff_constantCoeff]; refine isUnit_of_resHom ?_
    rw [← constantCoeff_map, g, constantCoeff_jet]; exact (u.map _).ne_zero
  obtain ⟨F, rfl⟩ := v.dvd (a := F)
  refine ⟨F, (v.map (map 𝕜.int.subtype)).mul_left_cancel ?_, (v.map (map (resHom 𝕜))).mul_left_cancel ?_⟩
  · rw [← map_mul, b, e, mul_comm, ← h.1.taylor_mul d]; exact congrArg _ (funext k).symm
  · rw [← map_mul, c, g, ← r, map_mul, mul_comm]

theorem exists_jets {M : Submodule 𝕜.int (Hs → Cl)} (l : M ≤ Sec 𝕜 (region Hs 0) 1) {Z : Finset (Plane →ₐ[κ] κ)} (m : ∀ χ ∈ Z, 𝕜.Has (lift χ).1) {n : ℕ}
    (h : ∀ φ, ∃ ψ ∈ Red M, φ - ψ ∈ vanish Z ^ n) (a : (Plane →ₐ[κ] κ) → (Fin 2 →₀ ℕ) → 𝕜.int) :
    ∃ f ∈ M, ∀ χ ∈ Z, ∀ α : Fin 2 →₀ ℕ, α.degree < n → coeff α (taylor (lift χ).1 f) = a χ α := by
  classical
  have := (Finsupp.finite_of_degree_lt (σ := Fin 2) n).fintype
  let ι := Z × {α : Fin 2 →₀ ℕ | α.degree < n}
  let J : Plane →ₗ[κ] ι → κ := .pi fun i => coeff i.2.1 ∘ₗ (jet i.1.1).toLinearMap
  have top : ⊤ ≤ Submodule.span κ (J '' (red '' M)) := fun v _ => by
    obtain ⟨φ, e⟩ := jet_surjective Z n v
    obtain ⟨ψ, p, q⟩ := h φ
    rw [Submodule.span_image]
    exact ⟨ψ, p, funext fun i => (coeff_jet_eq (Ideal.pow_right_mono (iInf₂_le _ i.1.2) n q) i.2.2).symm.trans (e i)⟩
  obtain ⟨f, k, ind⟩ : ∃ f : ι → Hs → Cl, (∀ i, f i ∈ M) ∧ LinearIndependent κ fun i => J (red (f i)) := by
    rw [Set.image_image] at top
    let b := Module.Basis.ofSpan top
    let e := (Pi.basisFun κ ι).indexEquiv b
    choose f p q using fun i => Module.Basis.ofSpan_subset top ⟨e i, rfl⟩
    exact ⟨f, p, by simp only [q]; exact b.linearIndependent.comp _ e.injective⟩
  choose F p q using fun i (χ : Z) => taylor_red (l (k i)) (m χ χ.2)
  let A : Matrix ι ι 𝕜.int := .of fun i j => coeff j.2.1 (F i j.1)
  have u : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det]; refine isUnit_of_resHom (IsUnit.ne_zero ?_)
    rw [RingHom.map_det, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_rows_iff_isUnit]
    convert ind using 1; ext i j; simpa [A, J] using congr(coeff j.2.1 $(q i j.1))
  obtain ⟨c, e⟩ := Matrix.vecMul_surjective_iff_isUnit.2 u fun i => a i.1 i.2
  refine ⟨∑ i, c i • f i, sum_mem fun i _ => M.smul_mem _ (k i), fun χ m α d => ?_⟩
  refine Eq.trans ?_ (congrArg Subtype.val (congrFun e (⟨χ, m⟩, ⟨α, d⟩)))
  refine (Finset.sum_hom_rel (r := fun g (b : 𝕜.int) => g ∈ M ∧ coeff α (taylor (lift χ).1 g) = b) ⟨zero_mem _, by simp [Pi.zero_def]⟩ fun i g b h => ?_).2
  have s := M.smul_mem (c i) (k i)
  rw [(l s).1.taylor_add (l h.1).1, map_add, h.2, show taylor _ (c i • f i) = _ from (isFn_int (c i)).taylor_mul (l (k i)).1 _, ← p i ⟨χ, m⟩]
  exact ⟨add_mem s h.1, by simp [A]⟩

theorem nnnorm_lift_sub {χ ψ : Plane →ₐ[κ] κ} (n : χ ≠ ψ) : ‖(lift χ).1.vec - (lift ψ).1.vec‖₊ = 1 := by
  have l (z : region Hs 0) : ‖z.1.vec‖₊ ≤ 1 := pi_nnnorm_le_iff.2 (Fin.lastCases (by simp) (coord_le z.2))
  refine le_antisymm ?_ (le_of_not_gt fun h => n (point_ext fun i => ?_))
  · rw [sub_eq_add_neg]; exact (IsUltrametricDist.nnnorm_add_le_max ..).trans (by simp [l])
  have h : ‖coord (lift χ).1 i - coord (lift ψ).1 i‖₊ < 1 := (nnnorm_le_pi_nnnorm ((lift χ).1.vec - (lift ψ).1.vec) i.castSucc).trans_lt h
  rw [← ev_lift χ, ← ev_lift ψ, ev_xy, ev_xy]
  simpa [(res_eq_zero h.le).2 h] using res_add h.le (coord_le (lift ψ).2 i)

end SteinbergRankThree.Half.Vertex
