import Gln.GaussianModel.SteinbergForms.Unitary.Building.Hecke
import Gln.GaussianModel.SteinbergForms.Minors.Currents.LeafTiling
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.HoweMoore.Main

noncomputable section

namespace SteinbergForms.Unitary.Building

open Minors Finset Filter Topology MeasureTheory Function
open IsLattice (Periodic prob)
open scoped MatrixGroups

variable [Datum] {ι : Type}

variable (ι) in
abbrev Form := ChamberTranslates (ι × Fin 2) → (ι → LeafGroup) → ℝ

structure IsForm (φ : Form ι) : Prop where
  level : faceStabiliser .univ ≤ periods φ
  smul (δ : ι → Γ) (h g) : φ (mats δ * h) (δ • g) = φ h g
  continuous : Continuous (φ 1)

theorem integrable_prob {f : AllPlacesGroup → ℝ} (h : Continuous f) : Integrable f (prob Γ.diag) :=
  Integrable.smul_measure ((h.continuousOn.integrableOn_compact (Howe.domain_spec Γ.diag).2.1).mono_set subset_closure)
    (ENNReal.inv_ne_top.2 ((IsLattice.isFundamentalDomain Γ.diag).measure_ne_zero (NeZero.ne _)))

def slice [DecidableEq ι] (c : ι) (g : ι → LeafGroup) (φ : Form ι) (x : AllPlacesGroup) : ℝ := φ (fun j => if j.1 = c then x.2 j.2 else 1) (update g c (G.toGc x.1))

theorem slice_base [DecidableEq ι] (c : ι) (g φ y) : slice c g φ (y, 1) = φ 1 (update g c (G.toGc y)) := by simp [slice]; rfl

theorem slice_mul [DecidableEq ι] (c : ι) (g φ x i y) :
    slice c g φ (x * (1, Pi.mulSingle i y)) = slice c g (fun h => φ (h * Pi.mulSingle (c, i) y)) x := by
  refine congrArg₂ φ (funext fun (a, j) => ?_) (by simp)
  by_cases p : a = c <;> simp [p, Pi.mulSingle_apply]

variable [Fintype ι] {φ ψ : Form ι}

theorem exists_mats (h : ChamberTranslates (ι × Fin 2)) : ∃ δ, mats δ * h ∈ faceStabiliser .univ :=
  (DenseRange.piMap fun _ : ι => Γ.denseRange_toSL).exists_mem_open
    ((isOpen_stabs .univ).preimage (f := fun x : ι → LocalSL => (fun j : ι × Fin 2 => x j.1 j.2) * h) (by fun_prop))
    ⟨curry h⁻¹, show h⁻¹ * h ∈ faceStabiliser _ by simp⟩

namespace IsForm

theorem eq (p : IsForm φ) {δ h} (e : mats δ * h ∈ faceStabiliser .univ) (g) : φ h g = φ 1 (δ • g) := by rw [← p.smul δ, ← p.level e 1, one_mul]

theorem eq_zero (p : IsForm φ) (z : ∀ g, φ 1 g = 0) : φ = 0 := funext₂ fun h g => (p.eq (exists_mats h).choose_spec g).trans (z _)

theorem joint (p : IsForm φ) : Continuous (uncurry φ) := continuous_iff_continuousAt.2 fun x => by
  obtain ⟨δ, e⟩ := exists_mats x.1
  have c : Continuous fun g : ι → LeafGroup => δ • g := continuous_const_mul fun i => Γ.toGc (δ i)
  exact (p.continuous.comp (c.comp continuous_snd)).continuousAt.congr <| eventually_of_mem
    (((isOpen_stabs _).preimage (continuous_const.mul continuous_fst)).mem_nhds e) fun y e => (p.eq e _).symm

variable [DecidableEq ι] (c : ι) (g : ι → LeafGroup)

theorem continuous_slice (p : IsForm φ) : Continuous (slice c g φ) :=
  p.joint.comp₂ (continuous_pi fun j => .if_const (j.1 = c) (by fun_prop) continuous_const) (continuous_const.update c (G.continuous_toGc.comp continuous_fst))

omit [Fintype ι] in
theorem periodic (p : IsForm φ) : Periodic Γ.diag (slice c g φ) := fun γ x => by
  refine (congrArg₂ φ (funext fun j => ?_) (funext fun a => ?_)).trans (p.smul (Pi.mulSingle c γ) ..)
  · by_cases e : j.1 = c <;> simp [e, mats_apply]
  · obtain rfl | e := eq_or_ne a c <;> simp [*, SteinbergForms.Lam.smul_G]

theorem integral_mean (p : IsForm φ) (q : IsForm ψ) {i k} (h : ∀ t, step ((c, i), k) t ∈ periods φ) :
    ∫ x, slice c g φ x * slice c g (mean ((c, i), k) ψ) x ∂prob Γ.diag = ∫ x, slice c g φ x * slice c g ψ x ∂prob Γ.diag := by
  have per : Periodic Γ.diag (slice c g φ * slice c g ψ) := fun γ x => congr($(p.periodic c g γ x) * $(q.periodic c g γ x))
  have e (x) : slice c g φ x * slice c g (mean ((c, i), k) ψ) x = (ℓ + 1 : ℝ)⁻¹ • ∑ t, (slice c g φ * slice c g ψ) (x * (1, Pi.mulSingle i (wallChamber k t))) := by
    have h (t x) : φ (x * Pi.mulSingle (c, i) (wallChamber k t)) = φ x := h t x
    simp only [Pi.mul_apply, slice_mul, h, ← mul_sum]
    simp only [slice, mean_apply, Pi.smul_apply, Finset.sum_apply, step, mul_smul_comm]
  simp only [e]
  rw [integral_smul, integral_finsetSum]
  · simp only [per.integral_mul_right, sum_option_zmod_const]; exact inv_smul_smul₀ (by positivity) _
  · exact fun _ _ => integrable_prob (((p.continuous_slice c g).mul (q.continuous_slice c g)).comp (continuous_mul_const _))

theorem const (p : IsForm φ) {i} (h : ∀ k, mean ((c, i), k) φ = φ) (y) : φ 1 (update g c y) = slice c g φ 1 := by
  have le := le_periods (S := {s | s.1 ≠ (c, i)}) p.level fun (_, k) e => by cases not_not.1 e; exact h k
  have e (x : AllPlacesGroup) : slice c g φ (x.1, fun _ => x.2 (i + 1)) = slice c g φ x := by
    refine .trans (congrArg _ ?_) ((slice_mul c g φ x i ((x.2 i)⁻¹ * x.2 (i + 1))).trans (congrFun (le (single_mem (by simp)) _) _))
    refine Prod.ext (by simp) (funext fun j => ?_)
    obtain rfl | rfl : j = i ∨ j = i + 1 := by omega
    all_goals simp
  have k := (Γ.denseRange_toG_toSL (i + 1)).equalizer (g := fun x => slice c g φ (x.1, fun _ => x.2)) ((p.continuous_slice c g).comp (by fun_prop))
    (continuous_const (y := slice c g φ 1)) (funext fun γ => (e (Γ.diag γ)).trans (by rw [← p.periodic c g γ 1, mul_one]; rfl))
  obtain ⟨y, rfl⟩ := G.toGc_surjective y
  exact (slice_base ..).symm.trans (congrFun k (y, 1))

end IsForm

theorem IsModule.exists_inner [DecidableEq ι] {N : Submodule ℝ (Form ι)} (h : IsModule N) (form : ∀ φ : N, IsForm φ.1) (c i) (φ : N) (z : φ ≠ 0) :
    ∃ B, IsInner (fun k => h.op ((c, i), k)) B ∧ B φ φ ≠ 0 := by
  obtain ⟨g, z⟩ := not_forall.1 fun e => z (Subtype.ext ((form φ).eq_zero e))
  have int (φ ψ : N) := integrable_prob (((form φ).continuous_slice c g).mul ((form ψ).continuous_slice c g))
  let B (φ ψ : N) := ∫ x, slice c g φ.1 x * slice c g ψ.1 x ∂prob Γ.diag
  have symm (φ ψ) : B φ ψ = B ψ φ := congrArg _ (funext fun _ => mul_comm ..)
  have add (φ χ ψ) : B (φ + χ) ψ = B φ ψ + B χ ψ := (congrArg _ (funext fun _ => add_mul ..)).trans (integral_add (int φ ψ) (int χ ψ))
  have smul (r : ℝ) (φ ψ) : B (r • φ) ψ = r • B φ ψ := (congrArg _ (funext fun _ => mul_assoc ..)).trans (integral_const_mul r _)
  have adj (k φ ψ) : B (h.op ((c, i), k) φ) (h.op ((c, i), k) ψ) = B (h.op ((c, i), k) φ) ψ :=
    (form _).integral_mean c g (form ψ) (step_mem_periods (form φ).level _)
  refine ⟨.mk₂ ℝ B add smul (fun φ _ _ => by simp only [symm φ, add]) (fun _ φ _ => by simp only [symm φ, smul]),
    ⟨symm, fun _ => integral_nonneg fun _ => mul_self_nonneg _, fun k φ ψ => show B _ _ = B _ _ by rw [← adj, symm, adj, symm]⟩, fun e => z ?_⟩
  have k := (((form φ).continuous_slice c g).ae_eq_iff_eq volume continuous_zero).1 <| Howe.ae_eq_of_prob ((form φ).periodic c g) (fun _ _ => rfl)
    (((integral_eq_zero_iff_of_nonneg (fun _ => mul_self_nonneg _) (int φ φ)).1 e).mono fun _ => mul_self_eq_zero.1)
  obtain ⟨y, e⟩ := G.toGc_surjective (g c)
  simpa [slice_base, e] using congrFun k (y, 1)

end SteinbergForms.Unitary.Building
