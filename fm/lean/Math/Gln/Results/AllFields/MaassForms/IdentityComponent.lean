import Gln.Results.AllFields.ClassicalForms.Steps
import Gln.Results.AllFields.MaassForms.LiftWeight

set_option autoImplicit false

open NumberField Filter Matrix Complex
open NumberField.mixedEmbedding (normAtPlace mixedSpaceOfRealSpace)
open scoped Classical ComplexConjugate

noncomputable section
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
namespace MainClauses.ArithmeticGeometry.Congruence
open RamanujanSelberg (G lie uni blockScalarDiagonal Blk emb)
open AutomorphicRepresentation (InfiniteAdeleSpace jArch finiteAdelicInclusion SmFin UnitaryMatrices height rt)
open FlathDecomposition (RealPlace ComplexPlace realPlaceEmbedding₂ complexPlaceAdelicEmbedding)
open GeneralLinearForms.MainStatements₂.Spectrum (infPart IsSmooth)

namespace Geo
variable {F : Type} [Field F] [NumberField F]

section
variable {𝕜 H : Type} [RCLike 𝕜] [Group H] {n : ℕ} (j : GL (Fin n) 𝕜 →* H) {e : H → ℂ}
theorem lie_mul (he : ∀ g h, e (g * (h * h)) = e g) (X : Matrix (Fin n) (Fin n) 𝕜) (φ : H → ℂ) : lie j X (e * φ) = e * lie j X φ := by
  funext g
  have s (Y : Matrix (Fin n) (Fin n) 𝕜) : (Matrix.isUnit_exp Y).unit = (Matrix.isUnit_exp ((2 : 𝕜)⁻¹ • Y)).unit * (Matrix.isUnit_exp ((2 : 𝕜)⁻¹ • Y)).unit := by
    refine Units.ext ?_
    rw [Units.val_mul, IsUnit.unit_spec, IsUnit.unit_spec, ← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul, ← two_mul, mul_inv_cancel₀ two_ne_zero, one_smul]
  have t (Y : Matrix (Fin n) (Fin n) 𝕜) : e (g * j (Matrix.isUnit_exp Y).unit) = e g := by rw [s, map_mul, he]
  simp only [lie, Pi.mul_apply, t]
  exact deriv_const_mul_field _
theorem laplacian_mul (he : ∀ g h, e (g * (h * h)) = e g) (φ : H → ℂ) : laplacian j (e * φ) = e * laplacian j φ := by
  funext g
  simp only [laplacian, lie_mul j he, Pi.mul_apply, ← mul_sub, ← Finset.mul_sum]
  ring
end

theorem eigen_mul {n : ℕ} {e φ : G F n → ℂ} (he : ∀ g h, e (g * (h * h)) = e g) {μ : InfinitePlace F → ℂ} (h : Eigen μ φ) : Eigen μ (e * φ) :=
  ⟨fun w => by rw [laplacian_mul _ he, h.1, mul_smul_comm], fun w => by rw [laplacian_mul _ he, h.2, mul_smul_comm]⟩
theorem laplaceFinite {n : ℕ} {φ : G F n → ℂ} {μ : InfinitePlace F → ℂ} (h : Eigen μ φ) : LaplaceFinite φ := by
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ {φ}) (Submodule.span_le.2 ?_)
  rintro _ ⟨m, rfl⟩
  induction m with
  | zero => exact Submodule.mem_span_singleton_self φ
  | succ m ih =>
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 ih
    have E : Eigen μ (c • φ) := eigen_mul (e := fun _ => c) (fun _ _ => rfl) h
    rw [hc] at E
    show total^[m + 1] φ ∈ Submodule.span ℂ {φ}
    rw [Function.iterate_succ_apply', total]
    exact add_mem (sum_mem fun w _ => (E.1 w).symm ▸ Submodule.smul_mem _ _ ih) (sum_mem fun w _ => (E.2 w).symm ▸ Submodule.smul_mem _ _ ih)

omit [NumberField F] in
theorem uni_det (x : Blk 2 1 → InfiniteAdeleSpace F) : (uni x : GL (Fin 2) (InfiniteAdeleSpace F)).val.det = 1 := by
  show det (1 + RamanujanSelberg.blk x) = 1
  simp [det_fin_two, RamanujanSelberg.blk]
omit [NumberField F] in
theorem arch_det (γ : GL (Fin 2) F) : (arch γ).val.det = mixedEmbedding F γ.val.det := ((mixedEmbedding F).map_det γ.val).symm
omit [NumberField F] in
theorem arch_pos {γ : GL (Fin 2) F} (h : γ.val.det = 1) : Positive (arch γ) := pos_of_det (by rw [arch_det, h, map_one])
omit [NumberField F] in
theorem pos_uni (g h : GL (Fin 2) (InfiniteAdeleSpace F)) (x : Blk 2 1 → InfiniteAdeleSpace F) : Positive (g * uni x * h) ↔ Positive (g * h) :=
  forall_congr' fun w => by rw [det_mul_re, det_mul_re, det_mul_re, uni_det]; simp

theorem cut_finite (b : Basic F 2) {χ : GL (Fin 2) (InfiniteAdeleSpace F) → ℂ} (h : SmFin (up χ)) : SmFin (up fun g => if Positive g then χ g else 0) := by
  refine ⟨openLevel b _, fun g => ?_, ?_⟩
  · obtain ⟨Φ, sm, eq⟩ := h.smooth g
    let d (w : RealPlace F) (x : Fin 2 → Fin 2 → InfiniteAdeleSpace F) : ℝ := (infPart g).val.det.1 w * (Matrix.of x).det.1 w
    have cd (w) : Continuous (d w) := by
      simp only [d, det_fin_two, of_apply, Prod.fst_sub, Prod.fst_mul, Pi.sub_apply, Pi.mul_apply]
      fun_prop
    refine ⟨fun x => if ∀ w, 0 < d w x then Φ x else 0, fun x hx => ?_, fun y => ?_⟩
    · by_cases p : ∀ w, 0 < d w x
      · refine (sm x hx).congr_of_eventuallyEq (mem_nhdsWithin_of_mem_nhds ?_) (ite_eq_left p)
        filter_upwards [eventually_all.2 fun w => (cd w).continuousAt.eventually (lt_mem_nhds (p w))] with y hy using ite_eq_left hy
      · refine (contDiffWithinAt_const (c := (0 : ℂ))).congr_of_eventuallyEq (mem_nhdsWithin_of_mem_nhds ?_) (ite_eq_right p)
        obtain ⟨w, hw⟩ := not_forall.1 p
        have n : d w x < 0 := lt_of_le_of_ne (not_lt.1 hw) (mul_ne_zero (det_ne w _) (unit_re (IsUnit.unit hx) w))
        filter_upwards [(cd w).continuousAt.eventually (gt_mem_nhds n)] with y hy using ite_eq_right fun q => (q w).not_gt hy
    · rw [up_mul b, ← up_mul b χ, eq]
      exact if_congr (forall_congr' fun w => by rw [det_mul_re]; rfl) rfl rfl
  · have := h.compactFinite
    let e (S : Set (RealPlace F)) (g : G F 2) : ℂ := if ∀ w, 0 < (infPart g).val.det.1 w ↔ w ∈ S then 1 else 0
    refine Submodule.finiteDimensional_of_le (S₂ := ⨆ S, (Submodule.span ℂ {ψ | ∃ κ ∈ UnitaryMatrices 2 (InfiniteAdeleSpace F), ψ = rt (jArch κ) (up χ)}).map (LinearMap.mulLeft ℂ (e S)))
      (Submodule.span_le.2 ?_)
    rintro _ ⟨κ, m, rfl⟩
    refine Submodule.mem_iSup_of_mem {w | 0 < κ.val.det.1 w} ⟨_, Submodule.subset_span ⟨κ, m, rfl⟩, funext fun g => ?_⟩
    show e _ g * up χ (g * jArch κ) = up _ (g * jArch κ)
    rw [up_mul b, up_mul b, boole_mul]
    refine if_congr (forall_congr' fun w => ?_) rfl rfl
    rw [det_mul_re, mul_pos_iff, Set.mem_ofPred_eq]
    rcases lt_or_gt_of_ne (det_ne w (infPart g)) with p | p <;> rcases lt_or_gt_of_ne (det_ne w κ) with q | q <;> simp [p, q, p.not_gt, q.not_gt]

theorem cut (m : St_mean) (b : Basic F 2) (χ : GL (Fin 2) (InfiniteAdeleSpace F) → ℂ) (μ : InfinitePlace F → ℂ) (h : IsCuspForm χ) (E : Eigen μ (up χ)) :
    IsCuspForm (fun g => if Positive g then χ g else 0) ∧ Eigen μ (up fun g => if Positive g then χ g else 0) := by
  have E' : Eigen μ (up fun g => if Positive g then χ g else 0) := by
    have := eigen_mul (e := fun g => if Positive (infPart g) then 1 else 0) (fun g y => if_congr (by rw [map_mul, map_mul, pos_right (pos_sq _)]) rfl rfl) E
    convert this using 1
    exact funext fun g => (boole_mul _ _).symm
  obtain ⟨N, n, l⟩ := h.level
  obtain ⟨ω, c, o⟩ := h.central
  obtain ⟨C, r, gr⟩ := h.growth
  refine ⟨⟨cut_finite b h.finite, laplaceFinite E', ⟨N, n, fun γ hγ g => if_congr (pos_left (arch_pos hγ.1) g) (l γ hγ g) rfl⟩, ⟨ω, fun z g => ?_, o⟩,
    ⟨C, r, fun g => le_trans ?_ (gr g)⟩, fun σ i i0 i2 g => ?_⟩, E'⟩
  · rw [mul_ite, mul_zero]
    exact if_congr (pos_left (positive_diagonal_two z) g) (c z g) rfl
  · split_ifs <;> simp
  · obtain rfl : i = 1 := by omega
    by_cases p : Positive (arch σ * g)
    · simpa only [pos_uni, p, ite_true] using h.cusp σ 1 i0 i2 g
    · simp only [pos_uni, p, ite_false]
      exact (m F _).1
end Geo
open Geo

theorem s_geometry (m : St_mean) (b : St_basic) : St_geometry := fun F _ _ k =>
  have B := b F 2 two_pos
  { action := fun f => ⟨slash_one k f, fun g h hh p hp => ⟨(act_upper h p).2 hp, slash_mul k f g hh hp⟩⟩
    off := act_upper
    sections := fun p hp => ⟨⟨_, sec_section p hp⟩, fun _ hs => ⟨section_pos hp hs, fun f _ hg => lift_section k f hp hs hg⟩⟩
    left := fun f _ h hg => lift_left k f hg h
    weighted := fun f => ⟨weighted k f B, central k f, lift_scalar_mul k f⟩
    descend := descend k B
    finite := kFinite_of_weighted k
    cut := cut m B }

end MainClauses.ArithmeticGeometry.Congruence
