import Gln.GaussianModel.SteinbergRankThree.LineBundles.IntersectionForm.HaarMeasure.TopFormsOnFineSets
import Gln.GaussianModel.SteinbergRankThree.LineBundles.IntersectionForm.HaarMeasure.PoincareSeries

noncomputable section
namespace SteinbergRankThree.Bundles
open Half Lam Set Filter MeasureTheory
open scoped MatrixGroups

variable [Datum]

namespace Corner
open Vertex

variable {s : SL(3, ℚ_[ℓ])} {z : Hs}

def parahoric (k : Fin 3) : Subgroup SL(3, ℚ_[ℓ]) := (MulAction.stabilizer (GL (Fin 3) ℚ_[ℓ]) (corner 1 k)).comap Matrix.SpecialLinearGroup.toGL

theorem mem_parahoric {k} : s ∈ parahoric k ↔ corner s.toGL k = corner 1 k := by simp [parahoric, smul_corner]

theorem isOpen_parahoric (k) : IsOpen (parahoric k : Set SL(3, ℚ_[ℓ])) := (isOpen_stabilizer _).preimage Matrix.SpecialLinearGroup.continuous_toGL

theorem isCompact_parahoric (k) : IsCompact (parahoric k : Set SL(3, ℚ_[ℓ])) := by
  obtain ⟨R, r⟩ := (isBump_hat (corner 1 k)).3
  obtain ⟨S, c, h⟩ := exists_isCompact R
  have p : 0 < hat (corner 1 k) (corner 1 k).pt := by simp [hat_pt]
  exact c.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ (isOpen_parahoric k)) fun s m =>
    h s _ (r _ p) (r _ (by rwa [← hat_corner_smul s, mem_parahoric.1 m] at p))

theorem hat_eq (h : s⁻¹ • z ∈ chamber) (k) : hat (corner 1 k) z = typeHat k.1 z * (parahoric k : Set _).indicator 1 s := by
  simp [hat_corner_one h, indicator, mem_parahoric]

theorem bump_eq (h : s⁻¹ • z ∈ chamber) : bump (corner 1) z = centreHat z * (↑(parahoric 0 ⊓ parahoric 1 ⊓ parahoric 2) : Set _).indicator 1 s := by
  by_cases m : s ∈ parahoric 0 ⊓ parahoric 1 ⊓ parahoric 2
  · obtain ⟨⟨a, b⟩, c⟩ := m
    simp_all [bump, hat_eq h, centreHat]
  · rw [indicator_of_notMem m, mul_zero]
    refine le_antisymm (not_lt.1 fun p => m ?_) ((isBump_bump _).2 z)
    have e {k} (p : 0 < hat (corner 1 k) z) : s ∈ parahoric k := mem_of_indicator_ne_zero (right_ne_zero_of_mul (hat_eq h k ▸ p.ne'))
    simp only [bump, Pi.inf_apply, lt_inf_iff] at p
    exact ⟨⟨e p.1.1, e p.1.2⟩, e p.2⟩

theorem exists_barycentre : ∃ z, centreHat z ≠ 0 ∧ ∀ s ∈ parahoric 0 ⊓ parahoric 1 ⊓ parahoric 2, s⁻¹ • z ∈ chamber := by
  obtain ⟨z, e⟩ := exists_hat_eq 1 (a := fun _ => 3⁻¹) (fun _ => by simp) (by simp)
  obtain ⟨t, h⟩ := inv_surjective.exists.1 (exists_smul_mem_chamber z)
  have n : bump (corner 1) z ≠ 0 := by simp [bump, e]
  rw [bump_eq h] at n
  have k (s) (m : s ∈ parahoric 0 ⊓ parahoric 1 ⊓ parahoric 2) : corner s.toGL = corner 1 := funext fun k => mem_parahoric.1 (by
    fin_cases k; exacts [m.1.1, m.1.2, m.2])
  refine ⟨z, left_ne_zero_of_mul n, fun s m => ?_⟩
  rw [Hs.sl_smul, map_inv, smul_mem_chamber_iff] at h ⊢
  rwa [k s m, ← k t (mem_of_indicator_ne_zero (right_ne_zero_of_mul n))]

theorem box_eq {a b : Hs → ℝ} {I : Subgroup SL(3, ℚ_[ℓ])} (e : ∀ (s : SL(3, ℚ_[ℓ])) z, s⁻¹ • z ∈ chamber → b z = a z * (I : Set _).indicator 1 s)
    (i : ∀ (s : SL(3, ℚ_[ℓ])) z, a (s • z) = a z) (h : s⁻¹ • z ∈ chamber) (f g) : box f b g z = a z * Γ.poincareSeries₅ (Γ.onLevel I f) (g, s) := by
  refine (finsum_congr fun γ => ?_).trans (mul_finsum ..).symm
  rw [Γ.smul_Hs, e (Γ.toSL γ * s) _ (by simpa [mul_smul]), i]
  exact mul_left_comm ..

theorem exists_sum_box : ∃ f : Fin 3 → G → ℝ, (∀ k, Continuous (f k)) ∧ (∀ k, HasCompactSupport (f k)) ∧ ∑ k, box (f k) (hat (corner 1 k)) = 1 := by
  choose f c s e using fun k => Γ.exists_poincareSeries₅ (isOpen_parahoric k) (isCompact_parahoric k) continuous_one (fun _ _ => rfl) fun _ _ _ => rfl
  refine ⟨f, c, s, funext₂ fun g z => ?_⟩
  obtain ⟨t, h⟩ := inv_surjective.exists.1 (exists_smul_mem_chamber z)
  simp only [Finset.sum_apply, fun k => box_eq (fun _ _ h => hat_eq h k) (typeHat_smul · _) h, e, typeHat_eq h]
  rw [Hs.sl_smul, map_inv] at h
  simpa using (affine_eq h fun _ => 1).symm

end Corner

open Corner in
theorem exists_corner_mean : ∃ κ : ℝ, ∀ (B : (G → Hs → ℝ) → Line Hs Γ G → Line Hs Γ G → ℝ) (L C), IsTopForm polarisation univ B → NormLe univ L C →
    (∀ δ, IsVertical Γ δ → L δ = cornerForm B (fun _ => typeHat 0) (fun _ => typeHat 1) (fun _ => typeHat 2) δ) →
    ∀ (F : AllPlacesGroup₂ → ℝ) (φ : G → Hs → ℝ), Continuous F → Γ.Periodic F →
      (∀ (g) (s : SL(3, ℚ_[ℓ])) (z), s⁻¹ • z ∈ chamber → φ g z = centreHat z * F (g, s)) →
        κ * L φ = B 1 (polarisation.line G) (polarisation.line G) * ∫ x, F x ∂Γ.prob := by
  let I := parahoric 0 ⊓ parahoric 1 ⊓ parahoric 2
  have o : IsOpen (I : Set SL(3, ℚ_[ℓ])) := ((isOpen_parahoric 0).inter (isOpen_parahoric 1)).inter (isOpen_parahoric 2)
  have k := (isCompact_parahoric 2).of_isClosed_subset (I.isClosed_of_isOpen o) inter_subset_right
  obtain ⟨a, i⟩ := Γ.exists_integral_onLevel o k
  obtain ⟨ρ, u, v, w⟩ := exists_sum_box
  choose A d using exists_degree
  refine ⟨(∑ k, A (.corner 1 k) * ∫ g, ρ k g) * a, fun B L C h n l F φ b p e => ?_⟩
  let X : Cornered := ⟨B, L, C, h, n, l⟩
  obtain ⟨m, q⟩ := X.isCharge.exists_eq_integral volume Γ.denseRange_toG fun γ _ => X.charge_smul γ
  obtain ⟨f, c, s, rfl⟩ := Γ.exists_poincareSeries₅ o k b p fun g s m =>
    let ⟨z, n, h⟩ := exists_barycentre; mul_left_cancel₀ n ((e g s z (h s m)).symm.trans (e g 1 z (h 1 I.one_mem)))
  obtain rfl : φ = box f (bump (Vertex.corner 1)) := funext₂ fun g z =>
    let ⟨t, h⟩ := inv_surjective.exists.1 (exists_smul_mem_chamber z)
    (e g t z h).trans (box_eq (fun _ _ => bump_eq) (by simp [centreHat, typeHat_smul]) h f g).symm
  have t : (polarisation.line G).Tame polarisation := tame_of_mem_powers (line_mem_powers _)
  obtain ⟨L', C', n', l'⟩ := h.exists_linear t t
  rw [i f c s, ← l' 1 .one, ← w, map_sum, show L _ = _ from q f c s]
  simp only [Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by rw [d _ X L' C' n' l' _ (u k) (v k), q _ (u k) (v k)]; ring

end SteinbergRankThree.Bundles
