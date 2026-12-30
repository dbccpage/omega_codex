import Gln.GaussianModel.SteinbergRankThree.LineBundles.CellDecomposition.FineSets
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LocallyIntegrable

noncomputable section
namespace SteinbergRankThree.Bundles
open Set Filter MeasureTheory Function Topology
open scoped Pointwise

variable {H : Type} [TopologicalSpace H] {Λ Λ' : (H → ℝ) → ℝ} {f f' : H → ℝ} {K K' : Set H}

structure IsCharge (Λ : (H → ℝ) → ℝ) : Prop where
  add {f f' : H → ℝ} : HasCompactSupport f → HasCompactSupport f' → Λ (f + f') = Λ f + Λ f'
  smul (c : ℝ) (f : H → ℝ) : Λ (c • f) = c * Λ f
  le {K : Set H} : IsCompact K → ∃ C, ∀ f M, 0 ≤ M → (∀ g ∉ K, f g = 0) → (∀ g, |f g| ≤ M) → |Λ f| ≤ C * M

namespace IsCharge
variable (h : IsCharge Λ)
include h

theorem sub_mul (k : IsCharge Λ') (A : ℝ) : IsCharge fun f => Λ f - A * Λ' f where
  add a b := by rw [h.add a b, k.add a b]; ring
  smul _ _ := by rw [h.smul, k.smul]; ring
  le c := let ⟨C, a⟩ := h.le c; let ⟨D, b⟩ := k.le c
    ⟨C + |A| * D, fun f M p s l => by grw [abs_sub, abs_mul, a f M p s l, b f M p s l, add_mul, mul_assoc]⟩

variable [T2Space H]

theorem exists_clm (c : IsCompact K) : ∃ T : C(K, ℝ) →L[ℝ] ℝ, ∀ f (u : C(K, ℝ)), (∀ g ∉ K, f g = 0) → (∀ x, u x = f x) → Λ f = T u := by
  classical
  have := isCompact_iff_compactSpace.1 c
  obtain ⟨C, l⟩ := h.le c
  let e (u : C(K, ℝ)) (g) := if m : g ∈ K then u ⟨g, m⟩ else 0
  have s (u) : ∀ g ∉ K, e u g = 0 := fun _ m => dite_eq_right m
  refine ⟨LinearMap.mkContinuous ⟨⟨fun u => Λ (e u), fun u v => ?_⟩, fun a u => ?_⟩ C fun u => l _ _ (norm_nonneg _) (s u) fun g => ?_,
    fun f u a b => congrArg Λ (funext fun g => ?_)⟩
  · rw [← h.add (.intro c (s u)) (.intro c (s v))]; congr 1; ext g; by_cases g ∈ K <;> simp [e, *]
  · refine .trans ?_ (h.smul a (e u)); refine congrArg Λ ?_; ext g; by_cases g ∈ K <;> simp [e, *]
  · by_cases m : g ∈ K
    · simpa [e, m] using u.norm_coe_le_norm _
    · simp [e, m]
  · by_cases m : g ∈ K <;> simp [e, m, a, b]

variable [MeasurableSpace H] [BorelSpace H]

theorem eq_zero (e : ∀ᶠ Z in fine H, MeasurableSet Z → IsCompact (closure Z) → Λ (Z.indicator 1) = 0) (c : Continuous f)
    (s : HasCompactSupport f) : Λ f = 0 := by
  obtain ⟨C, l⟩ := h.le s
  suffices ∀ ε > 0, |Λ f| ≤ C * ε from abs_nonpos_iff.1 (ge_of_tendsto (x := 𝓝[>] 0)
    (((continuous_const_mul C).tendsto' 0 0 (mul_zero _)).mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall this))
  intro ε p
  obtain ⟨n, Z, d, u, k⟩ := exists_fine_partition (e.and (fine_dist c p)) s subset_rfl s.measurableSet
  have i (j) : Z j ⊆ tsupport f := u ▸ subset_iUnion Z j
  choose x m using fun j => (k j).2.1
  let f' : H → ℝ := ∑ j, f (x j) • (Z j).indicator 1
  have a : HasCompactSupport f' ∧ Λ f' = 0 := Finset.sum_induction _ (fun f => HasCompactSupport f ∧ Λ f = 0)
    (fun _ _ a b => ⟨a.1.add b.1, by rw [h.add a.1 b.1, a.2, b.2, add_zero]⟩) ⟨.zero, by simpa using h.smul 0 0⟩ fun j _ =>
    ⟨.intro s fun g o => by simp [mt (@i j g) o], by rw [h.smul, (k j).2.2.1 (k j).1 (s.closure_of_subset (i j)), mul_zero]⟩
  have z (g) (o : g ∉ tsupport f) : (f - f') g = 0 := by simp [f', image_eq_zero_of_notMem_tsupport o, fun j => mt (@i j g) o]
  rw [← sub_add_cancel f f', h.add (s.sub a.1) a.1, a.2, add_zero]
  refine l _ _ p.le z fun g => ?_
  by_cases o : g ∈ tsupport f
  · obtain ⟨j, o⟩ := mem_iUnion.1 (u ▸ o)
    rw [Pi.sub_apply, show f' g = _ from Finset.sum_apply .., Fintype.sum_eq_single j fun j' n => by simp [disjoint_right.1 (d n) o]]
    simpa [o] using (k j).2.2.2 g o _ (m j)
  · rw [z g o]; simpa using p.le

variable (μ : Measure H) [IsFiniteMeasureOnCompacts μ]

theorem integral {Φ : H → H → ℝ} (c : Continuous (uncurry Φ)) (k : IsCompact K) (k' : IsCompact K') (s : ∀ y x, Φ y x ≠ 0 → x ∈ K ∧ y ∈ K') :
    Continuous (fun y => Λ (Φ y)) ∧ ∫ y, Λ (Φ y) ∂μ = Λ fun x => ∫ y, Φ y x ∂μ := by
  have := isCompact_iff_compactSpace.1 k
  obtain ⟨T, e⟩ := h.exists_clm k
  let u : C(H, C(K, ℝ)) := .curry ⟨fun p => Φ p.1 p.2, c.comp (continuous_id.prodMap continuous_subtype_val)⟩
  have z (y x) (o : x ∉ K) : Φ y x = 0 := by grind
  have i : Integrable u μ := u.2.integrable_of_hasCompactSupport (.intro k' fun y o => ContinuousMap.ext fun x => show Φ y x = 0 by grind)
  simp only [fun y => e (Φ y) (u y) (z y) fun _ => rfl]
  exact ⟨T.continuous.comp u.2, (T.integral_comp_comm i).trans (e _ _ (fun x o => by simp [z _ x o]) (ContinuousMap.integral_apply i)).symm⟩

theorem exists_eq_integral [Group H] [IsTopologicalGroup H] [LocallyCompactSpace H] [μ.IsMulRightInvariant] [μ.IsInvInvariant] [μ.IsOpenPosMeasure]
    {α : Type*} {j : α → H} (d : DenseRange j) (e : ∀ a f, Continuous f → HasCompactSupport f → Λ (fun x => f (j a * x)) = Λ f) :
    ∃ c, ∀ f, Continuous f → HasCompactSupport f → Λ f = c * ∫ x, f x ∂μ := by
  obtain ⟨ψ, t, p, n⟩ := exists_continuous_nonneg_pos (1 : H)
  replace p : 0 < ∫ x, ψ x ∂μ := ψ.2.integral_pos_of_hasCompactSupport_nonneg_nonzero t p n
  refine ⟨Λ ψ / ∫ x, ψ x ∂μ, fun f c s => ?_⟩
  have m {x y} (n : f x * ψ y ≠ 0) : x ∈ tsupport f ∧ y ∈ tsupport ψ ∧ y / x ∈ tsupport ψ * (tsupport f)⁻¹ :=
    have a := subset_tsupport f (left_ne_zero_of_mul n); have b := subset_tsupport ψ (right_ne_zero_of_mul n)
    ⟨a, b, y, b, x⁻¹, by simpa, (div_eq_mul_inv ..).symm⟩
  have k := IsCompact.mul t (IsCompact.inv s)
  have a := h.integral μ (Φ := fun y x => f x * ψ (y * x)) (by fun_prop) s k fun y x n => ⟨(m n).1, by simpa using (m n).2.2⟩
  have b := h.integral μ (Φ := fun y x => f (y⁻¹ * x) * ψ x) (by fun_prop) t k fun y x n => by simpa [div_eq_mul_inv] using (m n).2
  have q := d.equalizer a.1 b.1 (funext fun a => by simpa using e a (fun x => f ((j a)⁻¹ * x) * ψ x) (by fun_prop) t.mul_left)
  replace q := a.2.symm.trans ((congrArg (MeasureTheory.integral μ) q).trans b.2)
  have r (x) : ∫ y, f (y⁻¹ * x) ∂μ = ∫ y, f y ∂μ := (integral_inv_eq_self (fun y => f (y * x)) μ).trans (integral_mul_right_eq_self ..)
  simp only [integral_const_mul, integral_mul_const, r, integral_mul_right_eq_self] at q
  simp only [mul_comm (f _)] at q
  replace q := (h.smul _ f).symm.trans (q.trans (h.smul _ ψ))
  field_simp; linarith

end IsCharge
end SteinbergRankThree.Bundles
