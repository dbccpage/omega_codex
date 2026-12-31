import Gln.GaussianModel.TensorProducts.CuspForms.Whittaker
import Gln.GaussianModel.TensorProducts.CuspForms.Shalika

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianTensorProducts.Cusp
open Grand Grand.𝔸 Matrix
open FormsAsCovers.Boundary.Whittaker (per pinned)

variable {n N : ℕ}

variable (n) in
theorem exists_domain : ∃ D : Set (GL (Fin n) 𝔸), ∀ h, ∃! γ, γ ∈ unipotents n ℚ ∧ h * ratGL γ ∈ D := by
  refine ⟨{h | (h : _ ⧸ (unipotents n ℚ).map ratGL).out = h}, fun h => ?_⟩
  obtain ⟨⟨_, γ, m, rfl⟩, e⟩ := QuotientGroup.mk_out_eq_mul ((unipotents n ℚ).map ratGL) h
  have o {γ} (m : γ ∈ unipotents n ℚ) := (congrArg Quotient.out (QuotientGroup.mk_mul_of_mem h (Subgroup.mem_map_of_mem ratGL m))).trans e
  exact ⟨γ, ⟨m, o m⟩, fun δ k => Units.ext (Matrix.map_injective (algebraMap ℚ 𝔸).injective (congrArg Units.val (mul_left_cancel (k.2.symm.trans (o k.1))) :))⟩

theorem exists_summand {W : GL (Fin n) 𝔸 → ℂ} (right : ∀ h, ∀ γ ∈ unipotents n ℚ, W (h * ratGL γ) = W h)
    (s : ∀ h, Summable fun c : _ ⧸ unipotents n ℚ => W (h * ratGL c.out)) :
    ∃ w : _ → ℂ, (∀ h, ∑' γ : pinned n ℚ 0, w (h * ratGL γ.1⁻¹) = W h) ∧ ∀ h, HasSum (fun γ => w (h * ratGL γ⁻¹)) (poincare W h) := by
  obtain ⟨D, ex⟩ := exists_domain n
  choose γ m one using ex
  have e (h) : D.indicator W (h * ratGL (γ h)) = W h := (Set.indicator_of_mem (m h).2 _).trans (right _ _ (m h).1)
  refine ⟨D.indicator W, fun h => ?_, fun h => (Equiv.inv _).hasSum_iff (f := fun γ => D.indicator W (h * ratGL γ)).2 ?_⟩
  · obtain ⟨y, o⟩ := exists_upper (m h).1
    rw [tsum_eq_single ⟨(γ h)⁻¹, inv_mem (o ▸ FormsAsCovers.Boundary.Whittaker.upper_mem_pinned y)⟩, inv_inv, e]
    refine fun δ ne => Set.indicator_of_notMem (fun k => ne (Subtype.ext (inv_eq_iff_eq_inv.1 (one h _ ⟨inv_mem ?_, k⟩)))) _
    obtain ⟨y, o⟩ := FormsAsCovers.Boundary.Whittaker.exists_upper δ.2
    exact o ▸ upper_mem y
  have back (c : _ ⧸ unipotents n ℚ) : QuotientGroup.mk (c.out * γ (h * ratGL c.out)) = c := (QuotientGroup.mk_mul_of_mem _ (m _).1).trans c.out_eq
  refine ((Function.LeftInverse.injective back).hasSum_iff fun δ no => Set.indicator_of_notMem (fun k => no ⟨δ, ?_⟩) _).1 ?_
  · refine eq_inv_mul_iff_mul_eq.1 (one _ _ ⟨QuotientGroup.eq.1 (Quotient.out_eq _), ?_⟩).symm
    rwa [mul_assoc, ← map_mul, mul_inv_cancel_left]
  simpa only [Function.comp_def, map_mul, ← mul_assoc, e, poincare] using (s h).hasSum

theorem _root_.GaussianTensorProducts.IsVector.poincare_eq {α} {F : GL (Fin (n + 1)) 𝔸 → ℂ} (v : IsVector N α F) {Φ : (Fin (n + 1) → 𝔸) → ℂ} (z : Φ 0 = 0)
    (s : ∀ h, Summable fun c : _ ⧸ unipotents (n + 1) ℚ => Φ (last (h * ratGL c.out)) * whittakerFunction₂ F (h * ratGL c.out)) (h) :
    poincare (fun h => Φ (last h) * whittakerFunction₂ F h) h = (∑' l, Φ (rat l ᵥ* h⁻¹.1)) * F h := by
  obtain ⟨w, a, b⟩ := exists_summand (W := fun h => Φ (last h) * whittakerFunction₂ F h)
    (fun h γ m => by rw [last_mul h (u := ratGL γ) (map_mem _ m), (twists_whittaker_of_isCusp v.cusp).rational h m]) s
  have e (γ g) : old w (RamanujanBound.Cusp.global γ * g) = w ((toGL.symm g)⁻¹ * ratGL γ⁻¹) := by
    rw [show RamanujanBound.Cusp.global γ = _ from (toGL_rationalGL γ).symm]; simp [old]
  have key := tsum_eq_mul (w := old w) (Φ := fun x => Φ fun j => toAdele.symm (x j)) v.cusp
    (fun o => v.ne_zero (funext fun h => by simpa [old] using congrFun o (toGL h⁻¹)))
    (fun g => by simpa only [e] using (b _).summable)
    (fun g => by simp only [per, e, a, last, whittakerFunction₂, inv_inv, ContinuousMulEquiv.apply_symm_apply]; rfl) (by simpa using! z) (toGL h⁻¹)
  simp only [e] at key
  simp only [(b _).tsum_eq, old, ContinuousMulEquiv.symm_apply_apply, inv_inv] at key
  refine key.trans (congrArg (· * _) (tsum_congr fun l => congrArg Φ (funext fun j => toAdele.symm_apply_eq.2 ?_)))
  simp only [vecMul, dotProduct, map_sum, map_mul, rat_apply, toAdele_algebraMap]; rfl

end GaussianTensorProducts.Cusp
