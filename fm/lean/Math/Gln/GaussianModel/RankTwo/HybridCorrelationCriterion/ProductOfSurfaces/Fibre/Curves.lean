import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.ProductOfSurfaces.Fibre.Basic
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.ProductOfSurfaces.ProjectionFormula

noncomputable section
namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass Surf Filter Topology Multi
variable {A B C : Multi} {n : ℕ} {u : ℕ → ℕ} {X : ℕ → Sys (MultiSurfaceFunctions n A.k)} {j : Fin n} {α : (A.S j).SystemClass₂}

namespace Fibre

theorem sys_comp (g : B.Hom C) (f : A.Hom B) (Z : Sys (MultiSurfaceFunctions n A.k)) : (g.comp f).sys Z = g.sys (f.sys Z) := by
  obtain ⟨N, M, rfl⟩ := Z.exists_rep; simp [MultiSurfaceFunctions.map_map]

theorem sys_value (f : A.Hom B) (j : Fin n) (Z) : f.sys ((Fun.value A.k j).sysMap Z) = (Fun.value B.k j).sysMap ((Fun.map f.emb).sysMap Z) := by
  obtain ⟨N, M, rfl⟩ := Z.exists_rep; simp

theorem add_pow_of_cube {R : Type*} [CommRing R] {z : R} (h : z ^ 3 = 0) (y : R) (e : ℕ) :
    (y + z) ^ (e + 2) = y ^ (e + 2) + (e + 2) • (y ^ (e + 1) * z) + (e + 2).choose 2 • (y ^ e * z ^ 2) := by
  induction e with
  | zero => simp; ring
  | succ e k => rw [pow_succ, k, Nat.choose_succ_succ (e + 2) 1, Nat.choose_one_right]; simp only [nsmul_eq_mul]; push_cast; linear_combination (e + 2).choose 2 * y ^ e * h

theorem points_mem [NeZero n] (p : ∀ i, 0 < u i) (s : Finset (Fin n)) {e} {Y : Sys (MultiSurfaceFunctions n A.k)} (y : A.Fixed Y) (d : e + 2 * s.card = 2 * n - 1) :
    (fun t : A.Test n => letI 𝓕 := t.B.scaled u n; 𝓕.inter ((t.B.line u (t.f.sys Y)).toChow ^ e * ((𝓕.cls t.X).toChow * ∏ j ∈ s, ∏ i, (𝓕.ruling (j, i)).toChow))) ∈ A.curves u n := by
  induction s using Finset.induction_on generalizing e Y with
  | empty => exact subset_closure (Submodule.subset_span ⟨Y, y, by simp [← d]⟩)
  | insert j s o ih =>
    obtain ⟨Z, z, pos⟩ : ∃ Z, (A.S j).Fixed Z ∧ 0 < dot ((A.S j).cls Z) ((A.S j).cls Z) := by
      obtain ⟨Z, z, t⟩ := ((A.S j).nef_rulings zero_le_one).exists_tendsto
      exact ⟨_, z _, ((t.dot t).eventually_const_lt (by simp)).exists.choose_spec⟩
    set c := (e + 2).choose 2 * dot ((A.S j).cls Z) ((A.S j).cls Z)
    have c0 : 0 < c := mul_pos (mod_cast Nat.choose_pos (by omega)) pos
    refine isClosed_closure.mem_of_tendsto (b := atTop) (tendsto_pi_nhds.2 fun ⟨B, f, X⟩ => ?_) (.of_forall fun m : ℕ =>
      (A.curves u n).smul_mem ⟨(c * m ^ 2)⁻¹, by positivity⟩ (ih (e := e + 2) (Y := Y * (Fun.value A.k j).sysMap Z ^ m) (Varieties.Rational.mul y (.pow (fixed_value z) m)) (by grind)))
    let 𝓕 := B.scaled u n
    let a := (B.line u (f.sys Y)).toChow
    let b := (B.line u (f.sys ((Fun.value A.k j).sysMap Z))).toChow
    let r := (𝓕.cls X).toChow * ∏ j ∈ s, ∏ i, (𝓕.ruling (j, i)).toChow
    have z' := fixed_map (f.change j) z
    have k : (B.pull u j).chow (Varieties.cls _ fun i => (Fun.map f.emb).sysMap Z ^ u i).toChow = num _ b := by simp [rational_line z' u, b, sys_value]
    have sq := (B.pull u j).chow_pow (m := 2) (Varieties.cls _ fun i => (Fun.map f.emb).sysMap Z ^ u i) rfl
    rw [k, pow_two (Varieties.Cl.toChow _), (isLine_cls p z').inter, (isLine_cls p z').eq, cls_map (f.change j) z, IsChange.dot_cl] at sq
    have sum (m : ℕ) : (B.line u (f.sys (Y * (Fun.value A.k j).sysMap Z ^ m))).toChow = a + (m : ℝ) • b := by
      have h := rational_line ((fixed_value z).map f) u
      rw [← Varieties.Cl.coe_smul, ← Varieties.Cl.coe_add, ← Varieties.cls_pow h, ← Varieties.cls_mul (rational_line (y.map f) u) (h.pow m)]
      simp only [line, map_mul, map_pow, mul_pow, pow_right_comm _ m]; rfl
    have t := tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
    have := (((t.pow 2).mul_const (𝓕.inter (a ^ (e + 2) * r) / c)).add (t.mul_const ((e + 2) * 𝓕.inter (a ^ (e + 1) * b * r) / c))).add_const
      (𝓕.inter (a ^ e * (∏ i, (𝓕.ruling (j, i)).toChow) * r))
    refine (this.congr' ((eventually_gt_atTop 0).mono fun m m0 => ?_)).trans_eq (congrArg _ ?_)
    swap; simp only [Finset.prod_insert o, zero_pow two_ne_zero, zero_mul, zero_add, r]; congr 1; ring
    have v : 𝓕.inter ((a + (m : ℝ) • b) ^ (e + 2) * r) = 𝓕.inter ((a ^ (e + 2) + ((e + 2) * m : ℝ) • (a ^ (e + 1) * b) + (c * m ^ 2) • (a ^ e * ∏ i, (𝓕.ruling (j, i)).toChow)) * r) := by
      refine inter_congr ?_
      simp only [map_mul, map_pow, map_add, map_smul]
      rw [add_pow_of_cube (by rw [smul_pow, ← k, (B.pull u j).chow_pow_eq_zero _ (by simp), smul_zero]), smul_pow, sq]
      congr 1; simp only [mul_smul_comm, c]; module
    change _ = (c * m ^ 2)⁻¹ * 𝓕.inter (_ ^ _ * r)
    rw [sum, v]; simp only [add_mul _ _ r, smul_mul_assoc, map_add, map_smul, smul_eq_mul]
    field_simp

end Fibre

namespace Multi
open Fibre

theorem Hom.curve_mem (g : A.Hom B) {Γ} (h : Γ ∈ A.curves u n) [NeZero n] : g.curve Γ ∈ B.curves u n := by
  refine Submodule.topologicalClosure_minimal _ (t := (B.curves u n).comap (.funLeft _ ℝ fun t : B.Test n => (⟨t.B, t.f.comp g, t.X⟩ : A.Test n))) (Submodule.span_le.2 ?_)
    (isClosed_closure.preimage (continuous_pi fun _ => continuous_apply _)) h
  rintro _ ⟨Z, z, rfl⟩
  exact subset_closure (Submodule.subset_span ⟨_, Fixed.map z g, funext fun t => by simp only [LinearMap.funLeft_apply, Fibre.sys_comp]⟩)

theorem curve_map {Γ} (h : Γ ∈ C.curves u n) [NeZero n] (g : C.Hom A) (f : A.Hom B) (x : (A.scaled u n).Rational X) : Γ ⟨B, f.comp g, fun i => f.sys (X i)⟩ = Γ ⟨A, g, X⟩ := by
  refine Submodule.topologicalClosure_minimal _ (t := LinearMap.eqLocus (LinearMap.proj (φ := fun _ : C.Test n => ℝ) ⟨B, f.comp g, fun i => f.sys (X i)⟩) (.proj ⟨A, g, X⟩))
    (Submodule.span_le.2 ?_) (isClosed_eq (continuous_apply _) (continuous_apply _)) h
  rintro _ ⟨Z, z, rfl⟩
  refine Eq.trans (by rw [rest_id, mul_one]; rfl) (((f.arrow u n).inter (c := (A.line u (g.sys Z)).toChow ^ (2 * n - 1) * (Varieties.cls _ X).toChow)
    (c' := (B.line u ((f.comp g).sys Z)).toChow ^ (2 * n - 1) * (Varieties.cls _ fun i => f.sys (X i)).toChow) ?_).trans (by rw [rest_id, mul_one]; rfl))
  simp only [map_mul, map_pow, Arrow.chow_cls _ x, Arrow.chow_cls _ (rational_line (Fixed.map z g) u), Fibre.sys_comp]

@[simp] theorem Hom.curve_slot (g : A.Hom B) (j : Fin n) (α) : g.curve (slot u j α) = slot u j (g.cl j α) :=
  funext fun t => congrArg (dot · _) (Ground.Hom.cl_comp (t.f.ground j) (g.ground j) α)

theorem slot_mem (p : ∀ i, 0 < u i) (a : Nef α) : slot u j α ∈ A.curves u n := by
  have : NeZero n := j.neZero
  refine a.induction (isClosed_closure.preimage (f := slot u j) (continuous_pi fun t => by unfold slot; fun_prop)) fun Y y => ?_
  convert points_mem p {j}ᶜ (e := 1) (fixed_value y) (by have := j.pos; simp [Finset.card_compl]; omega) using 1
  ext t
  rw [slot, ← cls_map _ y, dot_cls_fibre p (fixed_map (t.f.change j) y), rest_slice, Fibre.sys_value, pow_one, mul_assoc, ← Finset.prod_product']
  congr 4; ext; simp

end Multi
end RankTwoForms.Hybrid
